//! Native code compiled from IR ahead of time (`lean-native`), loaded next to the interpreter.
//!
//! A built library is a shared object holding the native code of modules, each described by a [`Desc`]. Native code
//! keeps the object model and calling conventions of `INTERFACE.md`: every value is a word, a function takes its
//! arguments as its IR declaration says. It reaches the runtime through a [`NativeCtx`] it is passed as its first
//! argument: the entry points of the runtime it needs out of line (calls of functions without native code, closure
//! application, allocation, release, external objects), and per module a table, made when the module's code first
//! runs:
//!
//! - for each callee (a slot), the native code to call (the callee's own, or the module's stub for slot `k`, which
//!   calls it through [`Rt::call`]), its function id, and a constant's cached value (or for a stub, whether it ran:
//!   the externs native code calls are those it reaches, `Rt::externs_reached`). A slot starts pointing at its stub,
//!   and is resolved on its first use from the callee name the code passes;
//! - the module's string and big-number literals, as persistent objects.
//!
//! A function gets native code only when it runs from its IR (not a primitive, not replaced by the host) and its
//! signature is the one compiled, and only from a module whose image is the one compiled. A trap in native code
//! (a failure of the runtime, never a Lean exception) sets `trapped`; native code returns at once after any call
//! that set it, and the interpreter's entry turns it back into the [`Trap`].
use crate::interp::{Host, Kind, Rt, Trap};
use crate::name::Comp;
use crate::obj::*;
use std::hash::BuildHasher;

mod abi;
pub use abi::*;

/// Have the kernel read the pages of the library holding `addr` only as they are touched: a build runs a small part of
/// a library's code, scattered over it, and read-around would bring most of the file into the page cache.
unsafe fn read_on_touch(addr: *const u8) {
    unsafe extern "C" fn each(info: *mut libc::dl_phdr_info, _: usize, addr: *mut libc::c_void) -> libc::c_int {
        unsafe {
            let info = &*info;
            let phdrs = std::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum as usize);
            let at = addr as usize;
            let loads = || phdrs.iter().filter(|h| h.p_type == libc::PT_LOAD);
            if !loads().any(|h| (info.dlpi_addr as usize + h.p_vaddr as usize..info.dlpi_addr as usize + (h.p_vaddr + h.p_memsz) as usize).contains(&at)) {
                return 0;
            }
            for h in loads() {
                let begin = (info.dlpi_addr as usize + h.p_vaddr as usize) & !4095;
                let end = info.dlpi_addr as usize + (h.p_vaddr + h.p_memsz) as usize;
                libc::madvise(begin as *mut libc::c_void, end - begin, libc::MADV_RANDOM);
            }
            1
        }
    }
    unsafe { libc::dl_iterate_phdr(Some(each), addr as *mut libc::c_void) };
}

/// The most modules native code is loaded for in one process.
const MAX_MODULES: usize = 1 << 14;

/// The bytes of a descriptor's name, in the format of [`encode_name`].
unsafe fn encoded_name_bytes<'a>(p: *const u8) -> &'a [u8] {
    unsafe {
        let end = encoded_components(p).1;
        std::slice::from_raw_parts(p, end.offset_from(p) as usize)
    }
}

/// [`decode_name`] as an ordinary (owned, releasable) object, for lookups.
pub(crate) unsafe fn decode_name_temp(p: *const u8) -> O {
    let mut n = bx(0);
    for c in unsafe { encoded_components(p) }.0 {
        n = match c {
            Comp::Str(s) => crate::name::mk_name_str(n, s),
            Comp::Num(k) => crate::name::mk_name_num(n, k as usize),
        };
    }
    n
}

/// Whether [`encode_name`]'s bytes at `p` are `name`. Components arrive in root-first order, while Lean names link
/// toward the root: they are compared in Lean's order.
pub(crate) unsafe fn encoded_is(p: *const u8, mut name: Ref<'_, crate::views::Name>) -> bool {
    use crate::views::NameView;
    // SAFETY: the caller's: `p` holds encoded bytes.
    let components = unsafe { encoded_components(p).0 };
    for component in components.iter().rev() {
        name = match (component, name.view()) {
            (Comp::Str(text), NameView::Str(x)) if x.str().bytes() == text.as_bytes() => x.pre(),
            (Comp::Num(number), NameView::Num(x)) if x.i().to_machine::<u64>() == Some(*number) => x.pre(),
            _ => return false,
        };
    }
    name.is_scalar()
}

/// The hash of a module's IR image: its `.ir` and `.ir.sig`, or its `.olean` for a module outside the module system
/// (`path` without extension, as [`crate::images::Module::path`]).
pub fn image_hash(path: &std::path::Path) -> std::io::Result<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
    for ext in parts {
        h.update_reader(std::fs::File::open(path.with_extension(ext))?)?;
    }
    Ok(*h.finalize().as_bytes())
}

/// Image hashes by the identity of their files, kept in a file so that a process hashes only the images that changed.
pub struct HashCache {
    file: std::path::PathBuf,
    known: rustc_hash::FxHashMap<String, (String, [u8; 32])>,
    added: bool,
}

impl HashCache {
    pub fn open(file: std::path::PathBuf) -> HashCache {
        let mut known = rustc_hash::FxHashMap::default();
        for l in std::fs::read_to_string(&file).unwrap_or_default().lines() {
            let mut it = l.splitn(3, ' ');
            if let (Some(id), Some(h), Some(p)) = (it.next(), it.next(), it.next())
                && let Some(h) = unhex(h)
            {
                known.insert(p.to_string(), (id.to_string(), h));
            }
        }
        HashCache { file, known, added: false }
    }

    /// [`image_hash`] of the image at `path`.
    pub fn hash(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
        let mut id = String::new();
        for ext in parts {
            let m = std::fs::metadata(path.with_extension(ext))?;
            id += &hex(&crate::region::file_identity(&m));
        }
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let h = image_hash(path)?;
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// The hash of the content of the file at `path`, such as an executable's.
    pub fn file(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let id = hex(&crate::region::file_identity(&std::fs::metadata(path)?));
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let mut h = blake3::Hasher::new();
        h.update_reader(std::fs::File::open(path)?)?;
        let h = *h.finalize().as_bytes();
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// Write the hashes computed, replacing the file.
    pub fn save(&self) {
        if !self.added { return; }
        let mut out = String::new();
        for (p, (id, h)) in &self.known {
            out += &format!("{id} {} {p}\n", hex(h));
        }
        let tmp = self.file.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, out).is_ok() {
            let _ = std::fs::rename(&tmp, &self.file);
        }
    }
}

/// `b` in lowercase hexadecimal.
pub fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = Vec::with_capacity(2 * b.len());
    for &x in b {
        s.push(DIGITS[(x >> 4) as usize]);
        s.push(DIGITS[(x & 15) as usize]);
    }
    String::from_utf8(s).unwrap()
}

fn unhex(s: &str) -> Option<[u8; 32]> {
    let mut h = [0u8; 32];
    if s.len() != 64 { return None; }
    for (i, b) in h.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(h)
}

/// The process's dense module indices, by immutable library descriptor address.
static MODULES: std::sync::Mutex<rustc_hash::FxHashMap<usize, u64>> =
    std::sync::Mutex::new(rustc_hash::FxHashMap::with_hasher(rustc_hash::FxBuildHasher));

fn module_index(d: *const Desc) -> u64 {
    let mut modules = MODULES.lock().unwrap();
    let next = modules.len();
    *modules.entry(d as usize).or_insert_with(|| {
        assert!(next < MAX_MODULES, "too many native modules");
        let index = next as u64;
        unsafe { *(*d).index = index };
        index
    })
}

/// A loaded module: its descriptor, where its IR image is mapped, its table (made when the module loads, so native code
/// reads it without a check), and its library and position in the library's index.
struct Module {
    desc: *const Desc,
    begin: usize,
    table: Box<[u64]>,
    library: usize,
    position: usize,
}

/// A loaded library and the callees of its slots that earlier runs under the same function directory resolved to
/// imported functions (`Rt::directory_key`), by module position: each slot's function plus one, 0 for none. A module's
/// table starts with them resolved, so that a run looks up only the slots no earlier run used.
struct Library {
    path: std::path::PathBuf,
    /// The number of slots of each of its modules, by position.
    nslots: Vec<usize>,
    resolved: Vec<Box<[u32]>>,
}

/// Where the slots of library `lib` resolved under function directory `key` are kept.
fn resolved_path(lib: &std::path::Path, key: &blake3::Hash) -> std::path::PathBuf {
    let mut name = lib.file_name().expect("a library file").to_os_string();
    name.push(format!(".slots-{}", hex(&key.as_bytes()[..16])));
    lib.with_file_name(name)
}

/// The resolved slots kept at `path`, when they are intact and of a library with modules of `nslots` slots (none kept
/// for a module whose list is empty).
fn read_resolved(path: &std::path::Path, nslots: &[usize]) -> Option<Vec<Box<[u32]>>> {
    let bytes = std::fs::read(path).ok()?;
    let (checksum, payload) = bytes.split_at_checked(32)?;
    if checksum != blake3::hash(payload).as_bytes() { return None; }
    let resolved: Vec<Box<[u32]>> = bincode::deserialize(payload).ok()?;
    (resolved.len() == nslots.len() && resolved.iter().zip(nslots).all(|(r, &n)| r.is_empty() || r.len() == n)).then_some(resolved)
}

/// A runtime's native code: the context, the modules' tables and the trap native code raised.
pub struct State {
    pub ctx: Box<NativeCtx>,
    tables: Box<[*mut u64]>,
    /// The loaded libraries and modules, and the modules' position by module index.
    libraries: Vec<Library>,
    modules: Vec<Module>,
    by_index: rustc_hash::FxHashMap<u64, usize>,
    /// The modules by the address of their table, for the module of a slot.
    by_table: std::collections::BTreeMap<usize, usize>,
    pub trap: Option<Trap>,
    /// Native code of declarations the runtime has not added yet (a build module's, added on their first call), by
    /// the declaration's address: installed when `Rt::add_decl` adds it.
    pending: rustc_hash::FxHashMap<usize, (NativeFn, bool)>,
    /// The native code of a module compiled from its declarations whose function has no declaration yet, by function.
    pending_named: rustc_hash::FxHashMap<u32, (NativeFn, bool)>,
    /// The functions that run from IR, by the address of their declaration: a library's function is found from the
    /// declaration compiled, without reading the image. Seeded from the runtime's functions when the first library
    /// loads, then kept by `Rt::add_decl`; a function leaves it when it gets native code.
    by_decl: rustc_hash::FxHashMap<usize, u32>,
    /// Slots resolved during this process (`(slot_address, fn_id + 1)`), so `save_resolved_slots`
    /// only inspects newly resolved slots instead of scanning every loaded module's table.
    newly_resolved: Vec<(usize, u32)>,
}

impl State {
    fn new<H: Host>() -> Box<State> {
        let mut tables = vec![std::ptr::null_mut(); MAX_MODULES].into_boxed_slice();
        let ctx = Box::new(NativeCtx {
            trapped: 0,
            rt: std::ptr::null_mut(),
            tables: tables.as_mut_ptr(),
            call: n_call::<H>,
            apply: n_apply::<H>,
            constant: n_constant::<H>,
            pap: n_pap::<H>,
            alloc_ctor: n_alloc_ctor,
            free: n_free,
            free_cell: n_free_cell,
            ext_tag: n_ext_tag::<H>,
            ext_proj: n_ext_proj::<H>,
            ext_sproj: n_ext_sproj::<H>,
            trap: n_trap::<H>,
            first: n_first::<H>,
            name_node: n_name_node,
            name_cmp: n_name_cmp,
            app_data: n_app_data,
            heads: small_lists().0,
            beats: small_lists().1,
            expr_app: n_expr_app::<H>,
            live: n_live,
            name_eq: n_name_eq,
            pop_check: n_pop_check,
            cell_context: &ESCAPED_CONTEXT,
        });
        Box::new(State { ctx, tables, libraries: Vec::new(), modules: Vec::new(), by_index: Default::default(), by_table: Default::default(), trap: None, pending: Default::default(), pending_named: Default::default(), by_decl: Default::default(), newly_resolved: Vec::new() })
    }
}

/// A module's IR image as the runtime loaded it: the hash of its files ([`image_hash`]) and where it is mapped.
pub struct Image {
    pub hash: [u8; 32],
    pub begin: usize,
}

/// Where a library's module comes from, as the host knows it: an IR image (its native code matched by the image's
/// hash and its declarations' offsets), or the declarations of a module the host built, which the library was
/// chosen for (its native code matched by function name).
pub enum ModuleSource {
    Image(Image),
    Declarations,
}

/// The process's resident bytes.
pub fn resident() -> usize {
    std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(0) * 4096
}

/// The resident bytes of the mappings of the file `lib` (native code and data the run touched).
pub fn mapped_resident(lib: &std::path::Path) -> usize {
    let name = lib.canonicalize().unwrap_or(lib.to_path_buf()).display().to_string();
    let smaps = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
    let mut ours = false;
    let mut kb = 0;
    for l in smaps.lines() {
        if let Some(first) = l.split_whitespace().next() && first.contains('-') && !first.ends_with(':') {
            ours = l.ends_with(&name);
        } else if ours && let Some(v) = l.strip_prefix("Rss:") {
            kb += v.trim().trim_end_matches(" kB").trim().parse::<usize>().unwrap_or(0);
        }
    }
    kb * 1024
}

/// What [`Rt::load_native`] did.
#[derive(Debug, Default)]
pub struct Loaded {
    pub modules: usize,
    pub functions: usize,
    /// Resident bytes the process gained mapping the library, before installing its code.
    pub resident_open: usize,
    /// Modules whose image is not the one compiled, or not loaded.
    pub stale: Vec<String>,
}

unsafe fn rt<'a, H: Host>(ctx: *mut NativeCtx) -> &'a mut Rt<H> {
    unsafe { &mut *((*ctx).rt as *mut Rt<H>) }
}

#[cold]
#[inline(never)]
unsafe fn raise<H: Host>(ctx: *mut NativeCtx, t: Trap) -> u64 {
    unsafe {
        let st = rt::<H>(ctx).native.as_mut().expect("native state");
        if st.trap.is_none() { st.trap = Some(t); }
        (*ctx).trapped = 1;
    }
    0
}

/// The word native code gets from a runtime call: its value, or 0 after raising its trap. A call with an object result
/// (never 0) shows a trap by its result alone, so a value never comes with the trap flag set.
unsafe fn ok<H: Host>(ctx: *mut NativeCtx, r: Result<u64, Trap>) -> u64 {
    match r {
        Ok(v) => {
            assert_eq!(unsafe { (*ctx).trapped }, 0, "a runtime call's value with a trap raised");
            v
        }
        Err(t) => unsafe { raise::<H>(ctx, t) },
    }
}

unsafe extern "C" fn n_call<H: Host>(ctx: *mut NativeCtx, f: u64, args: *const u64, n: u64) -> u64 {
    unsafe {
        let a = std::slice::from_raw_parts(args, n as usize);
        let r = rt::<H>(ctx).call_from_native(f as u32, a);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_apply<H: Host>(ctx: *mut NativeCtx, c: Obj, args: *const Obj, n: u64) -> u64 {
    unsafe {
        // Rt::apply takes the closure and the arguments over.
        let a = std::slice::from_raw_parts(args as *const O, n as usize);
        let r = rt::<H>(ctx).apply(c.into_raw(), a).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_constant<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    unsafe {
        let rt = rt::<H>(ctx);
        let f = rt.resolve_slot(slot, name);
        let r = rt.call(f, &[]);
        if let Ok(v) = r
            && rt.is_constant(f)
        {
            *slot.add(2) = v;
            *slot.add(3) = 1;
        }
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_pap<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8, args: *const Obj, n: u64) -> u64 {
    unsafe {
        // The closure takes the arguments over.
        let a = std::slice::from_raw_parts(args as *const u64, n as usize);
        let rt = rt::<H>(ctx);
        let f = rt.resolve_slot(slot, name);
        let r = rt.partial_application(f, a);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_alloc_ctor(tag: u64, objs: u64, scalars: u64) -> Obj {
    unsafe { Obj::from_raw(alloc_ctor(tag as u8, objs as usize, scalars as usize)) }
}

unsafe extern "C" fn n_free(o: Obj) {
    drop(o)
}

unsafe extern "C" fn n_live(o: Ref<'_>) {
    check_live(o.raw(), "native code's use")
}

unsafe extern "C" fn n_pop_check(cell: u64, class: u64) {
    #[cfg(feature = "heap-check")]
    unsafe { crate::obj::heap_check::taking(cell as *mut u8, class as usize) }
    #[cfg(not(feature = "heap-check"))]
    let _ = (cell, class);
}

unsafe extern "C" fn n_free_cell(o: u64) {
    unsafe { free_cell(o as O) }
}

unsafe extern "C" fn n_ext_tag<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>) -> u64 {
    unsafe {
        let r = H::ext_tag(rt::<H>(ctx), o.raw()).map(|t| t as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_proj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, i: u64) -> u64 {
    unsafe {
        let r = H::ext_proj(rt::<H>(ctx), o.raw(), i as usize).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_expr_app<H: Host>(ctx: *mut NativeCtx, f: Obj, a: Obj) -> u64 {
    unsafe {
        // Rt::expr_app takes both arguments over.
        let r = rt::<H>(ctx).expr_app(f.into_raw(), a.into_raw()).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_sproj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, n: u64, off: u64) -> u64 {
    unsafe {
        let r = H::ext_sproj(rt::<H>(ctx), o.raw(), n as usize, off as usize);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_trap<H: Host>(ctx: *mut NativeCtx, msg: *const u8, len: u64) {
    unsafe {
        let m = String::from_utf8_lossy(std::slice::from_raw_parts(msg, len as usize)).into_owned();
        raise::<H>(ctx, Trap(m));
    }
}

unsafe extern "C" fn n_first<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    let rt = unsafe { rt::<H>(ctx) };
    let f = unsafe { rt.resolve_slot(slot, name) };
    let fun = &rt.fns[f as usize];
    if matches!(fun.kind, Kind::Prim(..)) {
        if fun.head.as_ref().is_some_and(|h| h.ext.is_some()) {
            rt.externs_reached.insert(f);
        }
        unsafe { *slot.add(1) |= PRIM_BIT };
    }
    f as u64
}

unsafe extern "C" fn n_name_node(p: Obj, c: Obj, kind: u64) -> Obj {
    // name_node takes the prefix and the component over.
    unsafe { Obj::from_raw(crate::name::name_node(p.into_raw(), c.into_raw(), kind as u8)) }
}

unsafe extern "C" fn n_name_cmp(a: Ref<'_>, b: Ref<'_>) -> u64 {
    // SAFETY: the native code passes two names.
    let (a, b) = unsafe { (a.cast(), b.cast()) };
    match crate::name::quick_cmp(a, b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

unsafe extern "C" fn n_name_eq(a: Ref<'_>, b: Ref<'_>) -> u64 {
    u64::from(crate::name::name_eq(a, b))
}

unsafe extern "C" fn n_app_data(f: u64, a: u64) -> u64 {
    crate::prog::expr_app_data(f, a)
}

/// The table of a module of descriptor `d` mapped at `begin`, its slots starting at their stubs or at the callees an
/// earlier run under the same function directory resolved them to (`resolved`).
fn make_table<H: Host>(rt: &Rt<H>, d: &Desc, begin: usize, resolved: Option<&[u32]>) -> Box<[u64]> {
    let ns = d.nslots as usize;
    let mut table = vec![0u64; SLOT_WORDS * ns + d.nlits as usize].into_boxed_slice();
    for k in 0..ns {
        let stub = unsafe { rel(d.slot_stubs.add(k)) } as u64;
        table[SLOT_WORDS * k] = stub;
        // Resolved as on its first use, which still marks a primitive's slot (`n_first`) when it reaches the stub.
        if let Some(&w) = resolved.and_then(|r| r.get(k)) && w != 0 {
            table[SLOT_WORDS * k] = rt.fns[w as usize - 1].native.map_or(stub, |n| n.direct as u64);
            table[SLOT_WORDS * k + 1] = w as u64;
        }
    }
    for j in 0..d.nlits as usize {
        let l = unsafe { &*d.lits.add(j) };
        table[SLOT_WORDS * ns + j] = if l.kind == 2 {
            (begin + l.len as usize) as u64
        } else {
            let bytes = unsafe { std::slice::from_raw_parts(rel(&l.bytes), l.len as usize) };
            let s = std::str::from_utf8(bytes).expect("UTF-8 literal");
            if l.kind == 0 {
                mk_cached_string(s) as u64
            } else {
                let o = alloc_mpz(s.parse().expect("a numeral"));
                mark_persistent(o);
                o as u64
            }
        };
    }
    table
}

impl<H: Host> Rt<H> {
    /// Run native code through its adapter on `args`, as the interpreter calls a function. Native code reaches the
    /// runtime through `ctx.rt`, which holds a pointer derived from this call's `&mut self` while it runs and the outer
    /// native call's again once it returns: the callbacks of native code always use the innermost live reference.
    #[inline]
    pub(crate) fn call_native(&mut self, n: NativeFn, args: &[u64]) -> Result<u64, Trap> {
        let context = H::cell_context(self) as *const usize;
        let me = self as *mut Rt<H> as *mut ();
        let st = self.native.as_mut().expect("native state");
        let ctx = &mut *st.ctx as *mut NativeCtx;
        unsafe {
            let outer = std::mem::replace(&mut (*ctx).rt, me);
            let outer_context = std::mem::replace(&mut (*ctx).cell_context, context);
            let r = (n.adapter)(ctx, n.direct, args.as_ptr());
            (*ctx).rt = outer;
            (*ctx).cell_context = outer_context;
            if (*ctx).trapped != 0 {
                (*ctx).trapped = 0;
                let st = self.native.as_mut().expect("native state");
                return Err(st.trap.take().unwrap_or_else(|| Trap("trap in native code".into())));
            }
            Ok(r)
        }
    }

    /// Load the native code of the library at `lib` for the functions of modules whose IR image `image` gives as the
    /// one compiled. Call after the IR is added and the host's replacements are registered.
    pub fn load_native(&mut self, lib: &std::path::Path, source: &mut dyn FnMut(Ref<'_, crate::views::Name>) -> Option<ModuleSource>) -> Result<Loaded, String> {
        if self.native.is_none() {
            let mut st = State::new::<H>();
            st.by_decl.reserve(self.fns.len());
            st.by_decl.extend(self.fns.iter().enumerate()
                .filter(|(_, fun)| matches!(fun.kind, Kind::Ir) && !fun.host && fun.native.is_none())
                .filter_map(|(f, fun)| Some((fun.head.as_ref()?.source() as usize, f as u32))));
            self.native = Some(st);
        }
        let path = std::ffi::CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        let before = resident();
        let index = unsafe {
            let h = libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
            if h.is_null() {
                let e = std::ffi::CStr::from_ptr(libc::dlerror()).to_string_lossy().into_owned();
                return Err(format!("loading {}: {e}", lib.display()));
            }
            let sym = std::ffi::CString::new(INDEX_SYMBOL).unwrap();
            let p = libc::dlsym(h, sym.as_ptr()) as *const Index;
            if !p.is_null() { read_on_touch(p as *const u8); }
            if p.is_null() {
                return Err(format!("{} has no {INDEX_SYMBOL}", lib.display()));
            }
            &*p
        };
        if index.version != VERSION {
            return Err(format!("{} is of native version {}, not {VERSION}", lib.display(), index.version));
        }
        let mut loaded = Loaded { resident_open: resident().saturating_sub(before), ..Loaded::default() };
        let mut found = Vec::new();
        for i in 0..index.n as usize {
            let d = unsafe { &**index.modules.add(i) };
            let name = unsafe { decode_name_temp(d.name) };
            let src = source(unsafe { Ref::from_raw(name).cast() });
            let module = crate::name::name_string(name);
            dec(name);
            match src {
                Some(ModuleSource::Image(im)) if im.hash == unsafe { *d.image_hash } => found.push((d, Some(im), i)),
                Some(ModuleSource::Declarations) => found.push((d, None, i)),
                _ => loaded.stale.push(module),
            }
        }
        let library = self.native.as_ref().unwrap().libraries.len();
        let nslots: Vec<usize> = (0..index.n as usize).map(|i| unsafe { (**index.modules.add(i)).nslots } as usize).collect();
        let resolved = self.directory_key.as_ref().and_then(|key| read_resolved(&resolved_path(lib, key), &nslots));
        self.native.as_mut().unwrap().libraries.push(Library { path: lib.to_path_buf(), nslots, resolved: resolved.unwrap_or_default() });
        let mut checked_prims = rustc_hash::FxHashSet::default();
        for (d, im, position) in found {
            self.check_prims(d, &mut checked_prims)?;
            let mi = module_index(d);
            for k in 0..d.nfuns as usize {
                let fd = unsafe { &*d.funs.add(k) };
                let (direct, adapter) = unsafe { (rel32(&fd.direct) as *const (), rel32(&fd.adapter)) };
                let n = NativeFn { direct, adapter: unsafe { std::mem::transmute::<*const u8, Adapter>(adapter) } };
                let Some(im) = &im else {
                    // A module compiled from its declarations: its functions by name, now or when they are added.
                    let name = unsafe { decode_name_temp(rel32(&fd.name)) };
                    let f = self.fun_id(name);
                    dec(name);
                    let fun = &self.fns[f as usize];
                    if fun.head.is_some() && matches!(fun.kind, Kind::Ir) && !fun.host {
                        self.set_native(f, n, fd.nparams > 0);
                        loaded.functions += 1;
                    } else {
                        self.native.as_mut().unwrap().pending_named.insert(f, (n, fd.nparams > 0));
                    }
                    continue;
                };
                let decl = im.begin + fd.decl as usize;
                match self.native.as_mut().unwrap().by_decl.remove(&decl) {
                    // A declaration replaced since (`Rt::replace_decl`) runs other code.
                    Some(f) if self.fns[f as usize].head.as_ref().is_some_and(|h| h.source() as usize == decl) => {
                        self.set_native(f, n, fd.nparams > 0);
                        loaded.functions += 1;
                    }
                    _ => { self.native.as_mut().unwrap().pending.insert(decl, (n, fd.nparams > 0)); }
                }
            }
            if !self.native.as_ref().unwrap().by_index.contains_key(&mi) {
                let begin = im.as_ref().map_or(0, |im| im.begin);
                let st = self.native.as_ref().unwrap();
                let resolved = st.libraries[library].resolved.get(position).filter(|r| !r.is_empty()).map(|r| &r[..]);
                let mut table = make_table(self, d, begin, resolved);
                let st = self.native.as_mut().unwrap();
                st.tables[mi as usize] = table.as_mut_ptr();
                st.by_table.insert(table.as_ptr() as usize, st.modules.len());
                st.by_index.insert(mi, st.modules.len());
                st.modules.push(Module { desc: d, begin, table, library, position });
            }
            loaded.modules += 1;
        }
        let by_decl = &mut self.native.as_mut().unwrap().by_decl;
        if by_decl.len() < by_decl.capacity() / 4 {
            by_decl.shrink_to_fit();
        }
        // Slots resolved before point at stubs, which reach the new native code too; linking them skips the stub.
        if loaded.functions > 0 {
            self.link_native();
        }
        Ok(loaded)
    }

    /// Install the native code of `f`, whose declaration `d` was just added, if a library has some for it.
    pub(crate) fn native_for_added(&mut self, f: u32, d: O) {
        let Some(st) = self.native.as_mut() else { return };
        let fun = &self.fns[f as usize];
        if !matches!(fun.kind, Kind::Ir) || fun.host {
            return;
        }
        if let Some((n, params)) = st.pending_named.remove(&f) {
            self.set_native(f, n, params);
            return;
        }
        let Some((n, params)) = st.pending.remove(&(d as usize)) else {
            st.by_decl.insert(d as usize, f);
            return;
        };
        // Slots resolved to `f` before keep calling it through their stubs, which reach its native code too.
        self.set_native(f, n, params);
    }

    /// The functions with an IR declaration that the runtime does not run from it (primitives, host replacements,
    /// expansions of replaced functions), by name, sorted: native code calls them through its module's table.
    pub fn not_from_ir(&self) -> Vec<String> {
        let mut v: Vec<String> = self.fns.iter().filter(|f| f.head.is_some() && (f.host || !matches!(f.kind, Kind::Ir)))
            .map(|f| f.name.to_string()).collect();
        v.sort_unstable();
        v
    }

    /// Whether the runtime runs the function named `name` from its IR declaration (see [`Rt::not_from_ir`]).
    pub fn runs_from_ir(&mut self, name: O) -> bool {
        match self.find(name) {
            Some(f) => {
                let f = &self.fns[f as usize];
                !f.host && matches!(f.kind, Kind::Ir)
            }
            // Not registered yet: as it would be once its declaration is added.
            None => {
                let (kind, host) = self.registered_kind(crate::interp::name_of(name));
                !host && !matches!(kind, Kind::Prim(..))
            }
        }
    }

    /// The functions that ran from their IR in this run (the interpreter prepared their code), by name, with the address
    /// of their declaration and whether they have native code now (installed after they ran).
    pub fn ran_from_ir(&self) -> Vec<(String, usize, bool)> {
        self.fns.iter().filter(|f| f.code.is_some() && matches!(f.kind, Kind::Ir) && !f.host)
            .map(|f| (f.name.to_string(), f.head.as_ref().map_or(0, |h| h.source() as usize), f.native.is_some())).collect()
    }


    /// The function of a slot, resolving it on its first use from its callee's encoded `name`: the callee is registered
    /// if new, and the slot points at the callee's native code if it has any.
    pub(crate) unsafe fn resolve_slot(&mut self, slot: *mut u64, name: *const u8) -> u32 {
        unsafe {
            let w = *slot.add(1);
            if w != 0 {
                return ((w & !PRIM_BIT) - 1) as u32;
            }
            let f = self.slot_fun(slot, name);
            *slot.add(1) = f as u64 + 1;
            if let Some(n) = self.fns[f as usize].native {
                *slot = n.direct as u64;
            }
            if let Some(st) = self.native.as_mut() {
                st.newly_resolved.push((slot as usize, f + 1));
            }
            f
        }
    }

    /// The function named `name` (borrowed, in memory that may be unmapped later), registered under a copy of the name
    /// if it is new.
    pub(crate) fn fun_of_name_in_region(&mut self, name: O) -> u32 {
        match self.find(name) {
            Some(f) => f,
            None => {
                let encoded = encode_raw_name(name);
                self.fun_id(unsafe { decode_name(encoded.as_ptr()) })
            }
        }
    }

    /// The function named by the name at `p` of slot `slot` ([`encode_slot_name`]), registered if it is new.
    fn slot_fun(&mut self, slot: *mut u64, p: *const u8) -> u32 {
        if unsafe { *p } == 0 {
            let offset = u64::from_le(unsafe { p.add(1).cast::<u64>().read_unaligned() }) as usize;
            let st = self.native.as_ref().expect("native state");
            let (&at, &m) = st.by_table.range(..=slot as usize).next_back().expect("a slot of a module's table");
            debug_assert!((slot as usize) < at + 8 * st.modules[m].table.len());
            let name = (st.modules[m].begin + offset) as O;
            return self.fun_of_name_in_region(name);
        }
        let p = unsafe { p.add(1) };
        let lean_hash = u64::from_le(unsafe { p.cast::<u64>().read_unaligned() });
        let name = unsafe { p.add(8) };
        let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
        self.find_hashed(hash, |candidate| unsafe { encoded_is(name, candidate) })
            .unwrap_or_else(|| self.fun_id(unsafe { decode_name(name) }))
    }

    /// Check each distinct name and inline rule once per library load. Installing native code
    /// leaves the linked function's kind and signature unchanged.
    fn check_prims<'a>(&self, d: &'a Desc, checked: &mut rustc_hash::FxHashSet<(&'a [u8], &'a [u8])>) -> Result<(), String> {
        for k in 0..d.nprims as usize {
            let p = unsafe { &*d.prims.add(k) };
            let name = unsafe { encoded_name_bytes(rel(&p.name)) };
            let rule = unsafe { std::ffi::CStr::from_ptr(rel(&p.rule) as *const std::ffi::c_char) }.to_bytes();
            if !checked.insert((name, rule)) {
                continue;
            }
            let n = unsafe { decode_name_temp(name.as_ptr()) };
            let f = self.find(n);
            dec(n);
            let Some(f) = f else { continue };
            // A host form: the function must be one the interpreter runs the same form for.
            if let Some(form) = rule.strip_prefix(b"H:") {
                if self.builtin(f).map(|b| format!("{b:?}")).as_deref().map(str::as_bytes) != Some(form) {
                    return Err(format!("native code runs {} as {}, which this runtime does not", self.name_of(f), String::from_utf8_lossy(form)));
                }
                continue;
            }
            // How the primitive takes its arguments: its typed signature, or, for one not typed yet, its declaration's.
            use crate::typed::Pass;
            let passes: Vec<Pass> = match self.signature(f) {
                Some(sig) => sig.params.to_vec(),
                None => {
                    let Some(h) = &self.fns[f as usize].head else { continue };
                    h.params.iter().map(Pass::of).collect()
                }
            };
            let ok = if rule == b"B" {
                passes.iter().all(|p| *p != Pass::Owned)
            } else {
                rule.len() <= passes.len() && rule.iter().zip(&passes).all(|(r, p)| match r {
                    b'b' => *p != Pass::Owned,
                    b'o' => *p == Pass::Owned,
                    _ => true,
                })
            };
            if !ok {
                return Err(format!("native code runs {} inline, which here does not take its arguments as {}", self.name_of(f), String::from_utf8_lossy(rule)));
            }
        }
        Ok(())
    }

    /// The functions of a profiling build's library that ran, by name.
    pub fn native_ran(&self) -> Vec<String> {
        let Some(st) = self.native.as_ref() else { return Vec::new() };
        let mut out = Vec::new();
        for m in &st.modules {
            let d = unsafe { &*m.desc };
            if d.hits.is_null() { continue; }
            for k in 0..d.nfuns as usize {
                if unsafe { *d.hits.add(k) } != 0 {
                    let decl = (m.begin + unsafe { (*d.funs.add(k)).decl } as usize) as O;
                    out.push(crate::name::name_string(unsafe { ctor_get(decl, 0) }));
                }
            }
        }
        out
    }

    /// Keep the slots this run resolved to imported functions for the next runs under the same function directory, with
    /// those kept before (see [`Library`]): for each library with a slot resolved anew, merged into what the file holds
    /// now (the build's other processes keep theirs too), written only when that gains a slot.
    pub fn save_resolved_slots(&self) {
        let (Some(st), Some(key)) = (self.native.as_ref(), self.directory_key.as_ref()) else { return };
        if st.newly_resolved.is_empty() { return; }
        let imported = self.fns.imported_len() as u64;
        // By library: each slot resolved anew, as its module's position, the slot and its function plus one.
        let mut anew: Vec<Vec<(usize, usize, u32)>> = vec![Vec::new(); st.libraries.len()];
        for &(slot_addr, w) in &st.newly_resolved {
            if w == 0 || (w as u64) > imported { continue; }
            let Some((&at, &m_idx)) = st.by_table.range(..=slot_addr).next_back() else { continue };
            let m = &st.modules[m_idx];
            let k = (slot_addr - at) / (8 * SLOT_WORDS);
            let lib = &st.libraries[m.library];
            if k >= lib.nslots[m.position] { continue; }
            let kept = lib.resolved.get(m.position).and_then(|r| r.get(k)).copied().unwrap_or(0);
            if kept != w { anew[m.library].push((m.position, k, w)); }
        }
        for (lib, anew) in st.libraries.iter().zip(anew) {
            if anew.is_empty() { continue; }
            let path = resolved_path(&lib.path, key);
            let mut resolved = read_resolved(&path, &lib.nslots).unwrap_or_else(|| vec![Box::default(); lib.nslots.len()]);
            let mut gained = false;
            for (position, k, w) in anew {
                let r = &mut resolved[position];
                if r.is_empty() { *r = vec![0; lib.nslots[position]].into_boxed_slice(); }
                if r[k] != w { r[k] = w; gained = true; }
            }
            if !gained { continue; }
            let payload = bincode::serialize(&resolved).expect("encode resolved slots");
            let tmp = path.with_extension(format!("tmp{}", std::process::id()));
            let mut bytes = blake3::hash(&payload).as_bytes().to_vec();
            bytes.extend(payload);
            if std::fs::write(&tmp, bytes).is_ok() { let _ = std::fs::rename(&tmp, &path); }
        }
    }

    /// The slots resolved so far in this process, of [`Rt::learned_slots`]'s count.
    pub(crate) fn resolved_count(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.newly_resolved.len())
    }

    /// The slots this process resolved to imported functions since [`Rt::begin_learning`], for the process it was
    /// forked from ([`Rt::absorb_slots`]): an imported function has the same id in both.
    pub fn learned_slots(&self) -> Vec<(usize, u32)> {
        let (Some(st), Some(l)) = (self.native.as_ref(), self.learning.as_ref()) else { return Vec::new() };
        let imported = self.fns.imported_len() as u64;
        st.newly_resolved[l.slots_at_fork..].iter().copied().filter(|&(_, w)| w != 0 && (w as u64) <= imported).collect()
    }

    /// Resolve in this process's tables the slots that processes forked from it resolved ([`Rt::learned_slots`]), so
    /// that the processes forked next inherit them, and keep them for [`Rt::save_resolved_slots`]. A slot outside the
    /// tables this process loaded, or resolved here already, is left. Returns the slots resolved.
    pub fn absorb_slots(&mut self, slots: &[(usize, u32)]) -> usize {
        let Some(st) = self.native.as_mut() else { return 0 };
        let imported = self.fns.imported_len() as u64;
        let mut resolved = 0;
        for &(slot_addr, w) in slots {
            if w == 0 || (w as u64) > imported { continue; }
            let Some((&at, &m_idx)) = st.by_table.range(..=slot_addr).next_back() else { continue };
            let m = &mut st.modules[m_idx];
            let offset = slot_addr - at;
            let k = offset / (8 * SLOT_WORDS);
            if offset % (8 * SLOT_WORDS) != 0 || k >= st.libraries[m.library].nslots[m.position] { continue; }
            if m.table[SLOT_WORDS * k + 1] != 0 { continue; }
            m.table[SLOT_WORDS * k + 1] = w as u64;
            if let Some(n) = self.fns[w as usize - 1].native {
                m.table[SLOT_WORDS * k] = n.direct as u64;
            }
            st.newly_resolved.push((slot_addr, w));
            resolved += 1;
        }
        resolved
    }

    /// Point every resolved slot at its callee's native code, or at the slot's stub.
    pub(crate) fn link_native(&mut self) {
        let Some(st) = self.native.as_mut() else { return };
        for m in &mut st.modules {
            let d = unsafe { &*m.desc };
            let table = &mut m.table;
            for k in 0..d.nslots as usize {
                let w = table[SLOT_WORDS * k + 1] & !PRIM_BIT;
                if w == 0 { continue; }
                let stub = unsafe { rel(d.slot_stubs.add(k)) };
                table[SLOT_WORDS * k] = self.fns[w as usize - 1].native.map_or(stub as u64, |n| n.direct as u64);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{eq, hash, mk_num, mk_str};
    use crate::views::Name;

    #[test]
    fn encoded_lookup_matches_decoded_name() {
        let anonymous = Obj::<Name>::anonymous_impl();
        let mut name = Obj::<Name>::anonymous_impl();
        for i in 0..10 {
            name = mk_num(mk_str(name, "α.name"), i);
        }
        let other = mk_num(mk_str(Obj::<Name>::anonymous_impl(), "α.name"), 9);
        // One component, the number u64::MAX: its LEB128 bytes.
        let mut encoded_number = vec![1, 0];
        encoded_number.extend([0xff; 9]);
        encoded_number.push(1);
        for bytes in [encode_name(anonymous.borrow()), encode_name(name.borrow()), encode_name(other.borrow()), encoded_number] {
            // SAFETY: encoded bytes, decoded to a name the test owns.
            let decoded: Obj<Name> = unsafe { Obj::from_raw(decode_name_temp(bytes.as_ptr())).cast() };
            let slot = encode_slot_name(decoded.borrow().raw());
            assert_eq!(u64::from_le_bytes(slot[1..9].try_into().unwrap()), hash(decoded.borrow()));
            for candidate in [anonymous.borrow(), name.borrow(), other.borrow(), decoded.borrow()] {
                assert_eq!(unsafe { encoded_is(bytes.as_ptr(), candidate) }, eq(decoded.borrow(), candidate));
            }
        }
    }
}
