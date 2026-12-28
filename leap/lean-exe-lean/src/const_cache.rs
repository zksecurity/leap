//! `Lean.ImportedConsts` lookup cache externs (`const_cache.cpp` equivalent).
//!
//! Uses a registered `External` class with a proper `foreach` (for MT/persistent promotion of cached
//! `Option (α × Nat)` values) and single finalization on drop.

use lean_rt::capi::lean_register_external_class;
use lean_rt::obj::{O, Obj, Ref, bx, mark_mt, mark_persistent};
use rustc_hash::FxHashMap;
use std::ffi::c_void;
use std::sync::{LazyLock, Mutex, OnceLock};

unsafe extern "C" {
    fn lean_imported_consts_find_entry_core(t: O, n: O) -> O;
    fn lean_imported_extra_consts_find_entry_core(t: O, n: O) -> O;
    fn lean_apply_1(f: O, a: O) -> O;
}

/// Owned Lean object stored inside a thread-safe lookup cache.
struct CachedVal(O);
unsafe impl Send for CachedVal {}
unsafe impl Sync for CachedVal {}

impl CachedVal {
    fn from_obj(o: Obj) -> Self {
        let raw = o.into_raw();
        mark_mt(raw);
        Self(raw)
    }
    fn clone_obj(&self) -> Obj {
        unsafe { Ref::from_word(self.0 as u64) }.to_owned()
    }
}

impl Drop for CachedVal {
    fn drop(&mut self) {
        let _ = unsafe { Obj::from_word(self.0 as u64) };
    }
}

/// Keyed by structural `Name` bytes/hash or exact `Name` equality (we retain owned `Name` keys
/// so pointer addresses cannot be reused while in the cache, and compare by Lean `Name` equality).
#[derive(Clone, PartialEq, Eq, Hash)]
struct NameKey(Vec<u8>);

fn encode_name_key(n: Ref<'_>) -> NameKey {
    let mut parts: Vec<Ref<'_>> = Vec::new();
    let mut cur = n;
    while !cur.is_scalar() {
        parts.push(cur);
        cur = cur.field(0);
    }
    let mut out = Vec::new();
    for p in parts.into_iter().rev() {
        let tag = p.obj_tag() as u8;
        out.push(tag);
        if tag == 1 {
            let b = p.field(1).bytes();
            out.extend_from_slice(&(b.len() as u32).to_le_bytes());
            out.extend_from_slice(b);
        } else {
            let num = p.field(1);
            if num.is_scalar() {
                out.push(0);
                out.extend_from_slice(&(num.unbox() as u64).to_le_bytes());
            } else if let Some(bi) = num.big_number() {
                let (_, bytes) = bi.to_bytes_le();
                out.push(1);
                out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                out.extend_from_slice(&bytes);
            }
        }
    }
    NameKey(out)
}

struct LookupCacheInner {
    map: Mutex<FxHashMap<NameKey, CachedVal>>,
}

unsafe extern "C" fn cache_finalize(data: *mut c_void) {
    if !data.is_null() {
        let _ = unsafe { Box::from_raw(data.cast::<LookupCacheInner>()) };
    }
}

unsafe extern "C" fn cache_foreach(data: *mut c_void, f: O) {
    if data.is_null() {
        return;
    }
    let inner = unsafe { &*data.cast::<LookupCacheInner>() };
    if let Ok(map) = inner.map.lock() {
        for v in map.values() {
            let f_own = unsafe { Ref::from_word(f as u64) }.to_owned().into_raw();
            let v_own = v.clone_obj().into_raw();
            let _ = unsafe { Obj::from_word(lean_apply_1(f_own, v_own) as u64) };
        }
    }
}

fn cache_class() -> usize {
    static CLS: OnceLock<usize> = OnceLock::new();
    *CLS.get_or_init(|| lean_register_external_class(cache_finalize, cache_foreach) as usize)
}

/// Process-global fallback table for `ImportedConsts` without an attached `LookupCache`,
/// matching stock `const_cache.cpp` (`keeps t alive` via `mark_persistent`).
static GLOBAL_CACHE: LazyLock<Mutex<FxHashMap<usize, Box<LookupCacheInner>>>> =
    LazyLock::new(|| Mutex::new(FxHashMap::default()));

fn lookup_cached(
    cache_opt: Ref<'_>,
    t: Ref<'_>,
    n: Ref<'_>,
    fallback: unsafe extern "C" fn(O, O) -> O,
) -> Obj {
    let key = encode_name_key(n);
    if !cache_opt.is_scalar() {
        let ext = cache_opt.field(0);
        if let Some((kind, data)) = ext.external_word()
            && kind == cache_class()
            && data != 0
        {
            // SAFETY: `kind == cache_class()` guarantees `data` is a live `LookupCacheInner` kept
            // alive by borrowed `cache_opt`.
            let inner = unsafe { &*(data as *const LookupCacheInner) };
            if let Some(hit) = inner.map.lock().unwrap().get(&key) {
                return hit.clone_obj();
            }
            let t_own = t.to_owned().into_raw();
            let n_own = n.to_owned().into_raw();
            let res = unsafe { Obj::from_word(fallback(t_own, n_own) as u64) };
            let ret = res.borrow().to_owned();
            inner.map.lock().unwrap().insert(key, CachedVal::from_obj(res));
            return ret;
        }
    }
    // No attached cache: process-global table keyed by `t` pointer (kept alive).
    let t_addr = t.addr();
    {
        let g = GLOBAL_CACHE.lock().unwrap();
        if let Some(inner) = g.get(&t_addr) {
            if let Some(hit) = inner.map.lock().unwrap().get(&key) {
                return hit.clone_obj();
            }
        }
    }
    let t_own = t.to_owned().into_raw();
    let n_own = n.to_owned().into_raw();
    let res = unsafe { Obj::from_word(fallback(t_own, n_own) as u64) };
    let ret = res.borrow().to_owned();
    let mut g = GLOBAL_CACHE.lock().unwrap();
    let inner = g.entry(t_addr).or_insert_with(|| {
        let raw = t.to_owned().into_raw();
        mark_persistent(raw);
        Box::new(LookupCacheInner { map: Mutex::new(FxHashMap::default()) })
    });
    inner.map.lock().unwrap().insert(key, CachedVal::from_obj(res));
    ret
}

fn mod_idx_plus_one(entry_opt: Obj) -> O {
    let r = entry_opt.borrow();
    if r.is_scalar() {
        return bx(0);
    }
    // `some (val, modIdx)`
    let pair = r.field(0);
    let mod_idx = pair.field(1);
    if mod_idx.is_scalar() {
        let idx = mod_idx.unbox();
        if let Some(plus1) = idx.checked_add(1) {
            return crate::expr::nat_obj(plus1).into_raw();
        }
    }
    // Fallback for big Nat (unreachable for module indices, but sound).
    let n = mod_idx.big_number().expect("Nat") + 1u32;
    Obj::big_int(n).into_raw()
}

/// `@[extern "lean_imported_consts_cache_new"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_imported_consts_cache_new() -> O {
    let inner = Box::new(LookupCacheInner { map: Mutex::new(FxHashMap::default()) });
    Obj::external_word(cache_class(), Box::into_raw(inner) as usize).into_raw()
}

/// `@[extern "lean_imported_consts_find_entry_cached"]`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_imported_consts_find_entry_cached(cache_opt: O, t: O, n: O) -> O {
    let (cache_opt, t, n) = unsafe { (Ref::from_word(cache_opt as u64), Ref::from_word(t as u64), Ref::from_word(n as u64)) };
    lookup_cached(cache_opt, t, n, lean_imported_consts_find_entry_core).into_raw()
}

/// `@[extern "lean_imported_consts_find_mod_idx_cached"]`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_imported_consts_find_mod_idx_cached(cache_opt: O, t: O, n: O) -> O {
    let (cache_opt, t, n) = unsafe { (Ref::from_word(cache_opt as u64), Ref::from_word(t as u64), Ref::from_word(n as u64)) };
    let entry = lookup_cached(cache_opt, t, n, lean_imported_consts_find_entry_core);
    mod_idx_plus_one(entry)
}

/// `@[extern "lean_imported_extra_consts_find_entry_cached"]`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_imported_extra_consts_find_entry_cached(cache_opt: O, t: O, n: O) -> O {
    let (cache_opt, t, n) = unsafe { (Ref::from_word(cache_opt as u64), Ref::from_word(t as u64), Ref::from_word(n as u64)) };
    lookup_cached(cache_opt, t, n, lean_imported_extra_consts_find_entry_core).into_raw()
}

/// `@[extern "lean_imported_extra_consts_find_mod_idx_cached"]`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_imported_extra_consts_find_mod_idx_cached(cache_opt: O, t: O, n: O) -> O {
    let (cache_opt, t, n) = unsafe { (Ref::from_word(cache_opt as u64), Ref::from_word(t as u64), Ref::from_word(n as u64)) };
    let entry = lookup_cached(cache_opt, t, n, lean_imported_extra_consts_find_entry_core);
    mod_idx_plus_one(entry)
}
