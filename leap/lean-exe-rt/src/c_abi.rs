//! Complete single-provider `lean.h` runtime C ABI surface for standalone direct-LLVM executables.
//!
//! Together with `lean-rt`'s `capi.rs` and `lib.rs`, this module supplies the `LEAN_EXPORT` runtime
//! symbols declared in stock `lean.h` (plus `lean_setup_args`, `lean_initialize_runtime_module`,
//! `lean_initialize`, and `lean_run_main`), while leaving the 25 `Init/System/IOError.lean`
//! `lean_mk_io_*` exports solely to `libInit.a`.

use crate::{invoke_prim_by_sym, with_rt};
use lean_rt::capi::lean_internal_panic_out_of_memory;
use lean_rt::layout;
use lean_rt::obj::{ARRAY, CLOSURE, O, Obj, Ref, SCALAR_ARRAY, STRING, bx, mark_persistent};
use lean_rt::prims::{io, num, string, sys};
use lean_rt::view::{Array, Str};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::ffi::{CStr, c_char, c_int, c_void};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};

const ARRAY_SIZE_OFF: usize = layout::ARRAY_SIZE as usize;
const ARRAY_CAP_OFF: usize = layout::ARRAY_CAPACITY as usize;
const ARRAY_DATA_OFF: usize = layout::ARRAY_DATA as usize;
const STR_LEN_OFF: usize = layout::STRING_LENGTH as usize;
const STR_DATA_OFF: usize = layout::STRING_DATA as usize;
const CLOSURE_ARGS_OFF: usize = layout::CLOSURE_ARGS as usize;

#[inline]
unsafe fn write_header(o: O, rc: i32, cs_sz: u16, other: u8, tag: u8) {
    // SAFETY: caller owns freshly allocated 8-byte aligned object `o`.
    unsafe { *(o as *mut u64) = layout::header_word(rc, cs_sz, other, tag) };
}

unsafe extern "C" {
    fn mi_malloc(size: usize) -> *mut c_void;
    fn mi_free_size(p: *mut c_void, size: usize);
    fn ldexp(x: f64, exp: c_int) -> f64;
    fn ldexpf(x: f32, exp: c_int) -> f32;
    fn lean_io_error_to_string(err: O) -> O;
    fn lean_mk_io_user_error(s: O) -> O;
}

#[inline]
fn prim_obj(sym: &str, args: &[u64]) -> O {
    std::ptr::with_exposed_provenance_mut(invoke_prim_by_sym(sym, args) as usize)
}

#[inline]
unsafe fn nat_ref(o: O) -> BigInt {
    num::big(unsafe { Ref::from_word(o as u64) })
}

#[inline]
unsafe fn int_ref(o: O) -> BigInt {
    num::int_big(unsafe { Ref::from_word(o as u64) })
}

#[inline]
unsafe fn big_int_low_u64(a: O) -> u64 {
    let v = unsafe { int_ref(a) };
    let (sign, digits) = v.to_u64_digits();
    let mag = digits.first().copied().unwrap_or(0);
    if sign == Sign::Minus { mag.wrapping_neg() } else { mag }
}

/// Declarative export table for single-line C-ABI wrappers around `lean-rt` primitives or helpers.
macro_rules! def_c_exports {
    ($( $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($($arg : $ty),*) -> $ret {
                $body
            }
        )*
    };
}

// ============================================================================
// 1. Allocator & object byte sizes (`object.cpp:215-378`)
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn lean_alloc_memory(sz: usize) -> *mut c_void {
    // SAFETY: delegates directly to the unified mimalloc allocator.
    let p = unsafe { mi_malloc(sz) };
    if p.is_null() {
        lean_internal_panic_out_of_memory();
    }
    p
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_dealloc(o: *mut c_void, sz: usize) {
    // SAFETY: caller passes an allocation obtained from mimalloc with size `sz`.
    unsafe { mi_free_size(o, sz) };
}

fn object_byte_size(o: O, data_only: bool) -> usize {
    // SAFETY: `o` is a live borrowed heap object.
    let (r, cap) = unsafe {
        (
            Ref::from_word(o as u64),
            *(o as *const u8).add(ARRAY_CAP_OFF).cast::<usize>(),
        )
    };
    match r.tag() {
        ARRAY => ARRAY_DATA_OFF + if data_only { r.array_size() } else { cap } * size_of::<usize>(),
        SCALAR_ARRAY => {
            let (esz, bytes) = r.scalar_array();
            ARRAY_DATA_OFF + if data_only { bytes.len() } else { esz * cap }
        }
        STRING => STR_DATA_OFF + if data_only { r.str().len() + 1 } else { cap },
        CLOSURE => CLOSURE_ARGS_OFF + r.closure_info_ptr().expect("closure").2 * size_of::<usize>(),
        _ => r.cell_size(),
    }
}

def_c_exports! {
    lean_object_byte_size(o: O) -> usize => object_byte_size(o, false);
    lean_object_data_byte_size(o: O) -> usize => object_byte_size(o, true);
}

// ============================================================================
// 2. Panic & assertion controls (`object.cpp:119-206`)
// ============================================================================

def_c_exports! {
    lean_set_exit_on_panic(flag: bool) -> () => sys::set_exit_on_panic_flag(flag);
    lean_set_panic_messages(flag: bool) -> () => sys::set_panic_messages(flag);
    lean_array_get_panic(def_val: O) -> O => {
        lean_panic_fn(def_val, string::mk_string_from_bytes(b"Error: index out of bounds"))
    };
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_panic(msg: *const c_char, force_stderr: bool) {
    let text = if msg.is_null() {
        String::new()
    } else {
        // SAFETY: non-null NUL-terminated C string from C caller.
        unsafe { CStr::from_ptr(msg) }.to_string_lossy().into_owned()
    };
    with_rt(|rt| sys::panic_impl(rt, &text, force_stderr));
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_panic_fn(default_val: O, msg: O) -> O {
    // SAFETY: `msg` is an owned Lean `String` object.
    let msg_obj = unsafe { Obj::from_word(msg as u64) };
    let text = msg_obj.borrow().str().to_owned();
    with_rt(|rt| sys::panic_impl(rt, &text, false));
    drop(msg_obj);
    default_val
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_panic_fn_borrowed(default_val: O, msg: O) -> O {
    // SAFETY: `default_val` is a borrowed Lean value; clone to owned before passing to `lean_panic_fn`.
    let owned = unsafe { Ref::from_word(default_val as u64).to_owned().into_raw() };
    lean_panic_fn(owned, msg)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_array_set_panic(a: O, v: O) -> O {
    // SAFETY: `v` is an owned Lean value dropped on out-of-bounds array set panic.
    drop(unsafe { Obj::from_word(v as u64) });
    lean_panic_fn(a, string::mk_string_from_bytes(b"Error: index out of bounds"))
}

// ============================================================================
// 3. Once cells (`lean.h:3812-3885`, `object.cpp:2985-3080`)
// ============================================================================

#[repr(C)]
pub struct LeanOnceCell {
    pub state: AtomicI32,
    pub lock: AtomicI32,
}

#[inline]
fn lock_once(tok: &LeanOnceCell) {
    while tok
        .lock
        .compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        while tok.lock.load(Ordering::Relaxed) != 0 {
            std::thread::yield_now();
        }
    }
}

#[inline]
fn unlock_once(tok: &LeanOnceCell) {
    tok.lock.store(0, Ordering::Release);
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_obj_once_cold(
    loc: *mut O,
    tok: *mut LeanOnceCell,
    init: extern "C" fn() -> O,
) -> O {
    // SAFETY: `loc` and `tok` point to a static once-cell pair initialized by `lean.h`.
    let tok = unsafe { &*tok };
    lock_once(tok);
    if tok.state.load(Ordering::Acquire) != 1 {
        let val = init();
        mark_persistent(val);
        unsafe { *loc = val };
        tok.state.store(1, Ordering::Release);
    }
    let res = unsafe { *loc };
    unlock_once(tok);
    res
}

macro_rules! def_scalar_once_cold {
    ($( ($name:ident, $ty:ty) ),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name(
                loc: *mut $ty,
                tok: *mut LeanOnceCell,
                init: extern "C" fn() -> $ty,
            ) -> $ty {
                // SAFETY: `loc` and `tok` point to a static once-cell pair initialized by `lean.h`.
                let tok = unsafe { &*tok };
                lock_once(tok);
                if tok.state.load(Ordering::Acquire) != 1 {
                    let val = init();
                    unsafe { *loc = val };
                    tok.state.store(1, Ordering::Release);
                }
                let res = unsafe { *loc };
                unlock_once(tok);
                res
            }
        )*
    };
}

def_scalar_once_cold! {
    (lean_uint8_once_cold, u8),
    (lean_uint16_once_cold, u16),
    (lean_uint32_once_cold, u32),
    (lean_uint64_once_cold, u64),
    (lean_usize_once_cold, usize),
    (lean_float32_once_cold, f32),
    (lean_float_once_cold, f64),
}

// ============================================================================
// 4. Arrays, Scalar Arrays, ByteArray, FloatArray
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn lean_array_mk(l: O) -> O {
    let mut items: Vec<Obj> = Vec::new();
    // SAFETY: `l` is an owned Lean `List`.
    let list_obj = unsafe { Obj::from_word(l as u64) };
    let mut cur = list_obj.borrow();
    while !cur.is_scalar() && cur.tag() == 1 {
        items.push(cur.field(0).to_owned());
        cur = cur.field(1);
    }
    drop(list_obj);
    Obj::<Array<lean_rt::obj::Any>>::array_of(items.into_iter()).into_raw()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_array_to_list(a: O) -> O {
    // SAFETY: `a` is an owned Lean `Array`.
    let arr = unsafe { Obj::from_word(a as u64) };
    let n = arr.borrow().array_size();
    let mut list = Obj::scalar(0);
    for i in (0..n).rev() {
        let elem = arr.borrow().array_get(i).to_owned();
        list = Obj::ctor::<2>(1, [elem, list], 0);
    }
    drop(arr);
    list.into_raw()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_copy_expand_array(a: O, expand: bool) -> O {
    // SAFETY: `a` is an owned Lean `Array` heap object.
    let arr = unsafe { Obj::from_word(a as u64) };
    let sz = arr.borrow().array_size();
    let mut cap = unsafe { *(a as *const u8).add(ARRAY_CAP_OFF).cast::<usize>() };
    if expand {
        cap = (cap + 1) * 2;
    }
    let cap = cap.max(sz);
    let r = unsafe { lean_rt::capi::lean_alloc_object(ARRAY_DATA_OFF + cap * size_of::<usize>()) };
    unsafe {
        write_header(r, 1, 0, 0, ARRAY);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        let dst = (r as *mut u8).add(ARRAY_DATA_OFF).cast::<O>();
        for i in 0..sz {
            *dst.add(i) = arr.borrow().array_get(i).to_owned().into_raw();
        }
    }
    drop(arr);
    r
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_copy_sarray(a: O, cap: usize) -> O {
    // SAFETY: `a` is an owned Lean `SCALAR_ARRAY` heap object.
    let (esz, sz) = unsafe { ((*a).other as usize, *(a as *const u8).add(ARRAY_SIZE_OFF).cast::<usize>()) };
    let cap = cap.max(sz);
    let r = unsafe { lean_rt::capi::lean_alloc_object(ARRAY_DATA_OFF + esz * cap) };
    unsafe {
        write_header(r, 1, 0, esz as u8, SCALAR_ARRAY);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        std::ptr::copy_nonoverlapping(
            (a as *const u8).add(ARRAY_DATA_OFF),
            (r as *mut u8).add(ARRAY_DATA_OFF),
            esz * sz,
        );
        drop(Obj::from_word(a as u64));
    }
    r
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_sarray_eq_cold(a1: O, a2: O) -> bool {
    // SAFETY: `a1` and `a2` are borrowed `SCALAR_ARRAY` objects of equal size and elem size.
    let (s1, s2) = unsafe {
        let len = ((*a1).other as usize) * (*(a1 as *const u8).add(ARRAY_SIZE_OFF).cast::<usize>());
        (
            std::slice::from_raw_parts((a1 as *const u8).add(ARRAY_DATA_OFF), len),
            std::slice::from_raw_parts((a2 as *const u8).add(ARRAY_DATA_OFF), len),
        )
    };
    s1 == s2
}

def_c_exports! {
    lean_mk_array(n: O, v: O) -> O => prim_obj("lean_mk_array", &[bx(0) as u64, n as u64, v as u64]);
    lean_copy_expand_array_nonlinear(a: O, expand: bool) -> O => lean_copy_expand_array(a, expand);
    lean_copy_sarray_nonlinear(a: O, cap: usize) -> O => lean_copy_sarray(a, cap);
    lean_byte_array_mk(a: O) -> O => prim_obj("lean_byte_array_mk", &[a as u64]);
    lean_byte_array_data(a: O) -> O => prim_obj("lean_byte_array_data", &[a as u64]);
    lean_byte_array_hash(a: O) -> u64 => invoke_prim_by_sym("lean_byte_array_hash", &[a as u64]);
    lean_byte_array_push(a: O, b: u8) -> O => prim_obj("lean_byte_array_push", &[a as u64, b as u64]);
    lean_byte_array_lt(s1: O, s2: O) -> bool => invoke_prim_by_sym("lean_byte_array_dec_lt", &[s1 as u64, s2 as u64]) != 0;
    lean_byte_array_compare(s1: O, s2: O) -> u8 => invoke_prim_by_sym("lean_byte_array_compare", &[s1 as u64, s2 as u64]) as u8;
    lean_float_array_mk(a: O) -> O => prim_obj("lean_float_array_mk", &[a as u64]);
    lean_float_array_data(a: O) -> O => prim_obj("lean_float_array_data", &[a as u64]);
    lean_float_array_push(a: O, d: f64) -> O => prim_obj("lean_float_array_push", &[a as u64, d.to_bits()]);
}

// ============================================================================
// 5. Strings, Slices, Names
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn lean_utf8_n_strlen(s: *const c_char, n: usize) -> usize {
    if n == 0 || s.is_null() {
        return 0;
    }
    // SAFETY: caller passes `n` readable bytes at `s`.
    let bytes = unsafe { std::slice::from_raw_parts(s as *const u8, n) };
    bytes.iter().filter(|&&b| (b & 0xc0) != 0x80).count()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_mk_string_unchecked(s: *const c_char, sz: usize, len: usize) -> O {
    let cap = sz + 1;
    // SAFETY: allocates a `STRING` object and copies `sz` bytes plus NUL terminator.
    unsafe {
        let r = lean_rt::capi::lean_alloc_object(STR_DATA_OFF + cap);
        write_header(r, 1, 0, 0, STRING);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz + 1;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        *(r as *mut u8).add(STR_LEN_OFF).cast::<usize>() = len;
        let dst = (r as *mut u8).add(STR_DATA_OFF);
        if sz > 0 {
            std::ptr::copy_nonoverlapping(s as *const u8, dst, sz);
        }
        *dst.add(sz) = 0;
        r
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_mk_ascii_string_unchecked(s: *const c_char) -> O {
    // SAFETY: `s` is a NUL-terminated ASCII C string.
    let sz = unsafe { libc::strlen(s) };
    lean_mk_string_unchecked(s, sz, sz)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_copy_string(s: O, cap: usize) -> O {
    // SAFETY: `s` is an owned Lean `STRING` heap object.
    unsafe {
        let sz = *(s as *const u8).add(ARRAY_SIZE_OFF).cast::<usize>();
        let len = *(s as *const u8).add(STR_LEN_OFF).cast::<usize>();
        let cap = cap.max(sz);
        let r = lean_rt::capi::lean_alloc_object(STR_DATA_OFF + cap);
        write_header(r, 1, 0, 0, STRING);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        *(r as *mut u8).add(STR_LEN_OFF).cast::<usize>() = len;
        std::ptr::copy_nonoverlapping(
            (s as *const u8).add(STR_DATA_OFF),
            (r as *mut u8).add(STR_DATA_OFF),
            sz,
        );
        drop(Obj::from_word(s as u64));
        r
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_string_mk(cs: O) -> O {
    // SAFETY: `cs` is an owned `List Char`.
    let list_obj = unsafe { Obj::from_word(cs as u64) };
    let mut out = String::new();
    let mut cur = list_obj.borrow();
    while !cur.is_scalar() && cur.tag() == 1 {
        let ch_val = cur.field(0).unbox() as u32;
        out.push(char::from_u32(ch_val).unwrap_or('\u{fffd}'));
        cur = cur.field(1);
    }
    drop(list_obj);
    string::mk_string_from_bytes(out.as_bytes())
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_string_utf8_get_fast_cold(
    str_ptr: *const c_char,
    i: usize,
    size: usize,
    c: u8,
) -> u32 {
    // SAFETY: `str_ptr` points to `size` bytes of a live Lean string.
    let s = unsafe { std::slice::from_raw_parts(str_ptr as *const u8, size) };
    if (c & 0xe0) == 0xc0 && i + 1 < size {
        let res = (((c & 0x1f) as u32) << 6) | ((s[i + 1] as u32) & 0x3f);
        if res >= 0x80 {
            return res;
        }
    }
    if (c & 0xf0) == 0xe0 && i + 2 < size {
        let res = (((c & 0x0f) as u32) << 12) | (((s[i + 1] as u32) & 0x3f) << 6) | ((s[i + 2] as u32) & 0x3f);
        if res >= 0x800 && !(0xD800..=0xDFFF).contains(&res) {
            return res;
        }
    }
    if (c & 0xf8) == 0xf0 && i + 3 < size {
        let res = (((c & 0x07) as u32) << 18)
            | (((s[i + 1] as u32) & 0x3f) << 12)
            | (((s[i + 2] as u32) & 0x3f) << 6)
            | ((s[i + 3] as u32) & 0x3f);
        if (0x10000..=0x10FFFF).contains(&res) {
            return res;
        }
    }
    0xFFFD
}

#[inline]
fn str_cmp(s1: O, s2: O) -> std::cmp::Ordering {
    // SAFETY: `s1` and `s2` are borrowed Lean `String` objects.
    let (a, b) = unsafe { (Ref::from_word(s1 as u64).cast::<Str>().bytes(), Ref::from_word(s2 as u64).cast::<Str>().bytes()) };
    a.cmp(b)
}

#[inline]
fn string_memcmp_slice(s1: O, s2: O, lstart: O, rstart: O, len: O) -> std::cmp::Ordering {
    // SAFETY: `s1`, `s2` are borrowed `String` objects; `lstart`, `rstart`, `len` are borrowed `Nat`s.
    let (b1, b2, l, r, n) = unsafe {
        (
            Ref::from_word(s1 as u64).cast::<Str>().bytes(),
            Ref::from_word(s2 as u64).cast::<Str>().bytes(),
            num::nat_u64(Ref::from_word(lstart as u64)) as usize,
            num::nat_u64(Ref::from_word(rstart as u64)) as usize,
            num::nat_u64(Ref::from_word(len as u64)) as usize,
        )
    };
    let sl1 = b1.get(l..l.saturating_add(n)).unwrap_or(&[]);
    let sl2 = b2.get(r..r.saturating_add(n)).unwrap_or(&[]);
    sl1.cmp(sl2)
}

#[inline]
fn ord_to_lean(ord: std::cmp::Ordering) -> u8 {
    match ord {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

def_c_exports! {
    lean_mk_string_from_bytes_unchecked(s: *const c_char, sz: usize) -> O => lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz));
    lean_copy_string_nonlinear(s: O, cap: usize) -> O => lean_copy_string(s, cap);
    lean_string_utf8_get(s: O, i: O) -> u32 => invoke_prim_by_sym("lean_string_utf8_get", &[s as u64, i as u64]) as u32;
    lean_string_utf8_next(s: O, i: O) -> O => prim_obj("lean_string_utf8_next", &[s as u64, i as u64]);
    lean_string_utf8_next_fast_cold(i: usize, c: u8) -> O => {
        if (c & 0xe0) == 0xc0 { bx(i + 2) }
        else if (c & 0xf0) == 0xe0 { bx(i + 3) }
        else if (c & 0xf8) == 0xf0 { bx(i + 4) }
        else { bx(i + 1) }
    };
    lean_string_utf8_prev(s: O, i: O) -> O => prim_obj("lean_string_utf8_prev", &[s as u64, i as u64]);
    lean_string_utf8_set(s: O, i: O, c: u32) -> O => prim_obj("lean_string_utf8_set", &[s as u64, i as u64, c as u64]);
    lean_string_utf8_extract(s: O, b: O, e: O) -> O => prim_obj("lean_string_utf8_extract", &[s as u64, b as u64, e as u64]);
    lean_string_eq_cold(s1: O, s2: O) -> bool => str_cmp(s1, s2) == std::cmp::Ordering::Equal;
    lean_string_lt(s1: O, s2: O) -> bool => str_cmp(s1, s2) == std::cmp::Ordering::Less;
    lean_string_compare(s1: O, s2: O) -> u8 => ord_to_lean(str_cmp(s1, s2));
    lean_string_hash(s: O) -> u64 => invoke_prim_by_sym("lean_string_hash", &[s as u64]);
    lean_string_of_usize(n: usize) -> O => string::mk_string_from_bytes(n.to_string().as_bytes());
    lean_string_memcmp(s1: O, s2: O, lstart: O, rstart: O, len: O) -> u8 => {
        (string_memcmp_slice(s1, s2, lstart, rstart, len) == std::cmp::Ordering::Equal) as u8
    };
    lean_string_memcmp_lt(s1: O, s2: O, lstart: O, rstart: O, len: O) -> u8 => {
        (string_memcmp_slice(s1, s2, lstart, rstart, len) == std::cmp::Ordering::Less) as u8
    };
    lean_string_memcmp_compare(s1: O, s2: O, lstart: O, rstart: O, len: O) -> u8 => {
        ord_to_lean(string_memcmp_slice(s1, s2, lstart, rstart, len))
    };
    lean_slice_hash(slice: O) -> u64 => invoke_prim_by_sym("lean_slice_hash", &[slice as u64]);
    lean_name_eq(n1: O, n2: O) -> u8 => invoke_prim_by_sym("lean_name_eq", &[n1 as u64, n2 as u64]) as u8;
}

// ============================================================================
// 6. Nat & Int BigInt C ABI
// ============================================================================

macro_rules! def_nat_unary {
    ($( $name:ident ($a:ident) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($a: O) -> $ret {
                // SAFETY: caller passes a live borrowed `Nat`.
                let $a = unsafe { nat_ref($a) };
                $body
            }
        )*
    };
}

macro_rules! def_nat_binary {
    ($( $name:ident ($a1:ident, $a2:ident) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($a1: O, $a2: O) -> $ret {
                // SAFETY: caller passes live borrowed `Nat`s.
                let ($a1, $a2) = unsafe { (nat_ref($a1), nat_ref($a2)) };
                $body
            }
        )*
    };
}

macro_rules! def_int_binary {
    ($( $name:ident ($a1:ident, $a2:ident) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($a1: O, $a2: O) -> $ret {
                // SAFETY: caller passes live borrowed `Int`s.
                let ($a1, $a2) = unsafe { (int_ref($a1), int_ref($a2)) };
                $body
            }
        )*
    };
}

macro_rules! def_int_narrow {
    ($( $name:ident -> $ty:ty );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name(a: O) -> $ty {
                // SAFETY: caller passes a live borrowed `Int`.
                unsafe { big_int_low_u64(a) as $ty }
            }
        )*
    };
}

def_nat_unary! {
    lean_nat_big_succ(a) -> O => num::mk_nat(a + BigInt::one());
    lean_nat_trailing_zeros(a) -> O => a.trailing_zeros().map_or_else(|| bx(0), num::mk_nat_u64);
    lean_nat_size_in_bytes(a) -> usize => if a.is_zero() { 0 } else { a.to_bytes_le().1.len() };
}

def_nat_binary! {
    lean_nat_big_add(a1, a2) -> O => num::mk_nat(a1 + a2);
    lean_nat_big_sub(a1, a2) -> O => { let r = a1 - a2; if r.is_negative() { bx(0) } else { num::mk_nat(r) } };
    lean_nat_big_mul(a1, a2) -> O => num::mk_nat(a1 * a2);
    lean_nat_big_div(a1, a2) -> O => if a2.is_zero() { bx(0) } else { num::mk_nat(a1 / a2) };
    lean_nat_big_mod(a1, a2) -> O => if a2.is_zero() { num::mk_nat(a1) } else { num::mk_nat(a1 % a2) };
    lean_nat_big_eq(a1, a2) -> bool => a1 == a2;
    lean_nat_big_le(a1, a2) -> bool => a1 <= a2;
    lean_nat_big_lt(a1, a2) -> bool => a1 < a2;
    lean_nat_big_land(a1, a2) -> O => num::mk_nat(a1 & a2);
    lean_nat_big_lor(a1, a2) -> O => num::mk_nat(a1 | a2);
    lean_nat_big_xor(a1, a2) -> O => num::mk_nat(a1 ^ a2);
}

def_int_binary! {
    lean_int_big_add(a1, a2) -> O => num::mk_int(a1 + a2);
    lean_int_big_sub(a1, a2) -> O => num::mk_int(a1 - a2);
    lean_int_big_mul(a1, a2) -> O => num::mk_int(a1 * a2);
    lean_int_big_div(a1, a2) -> O => if a2.is_zero() { bx(0) } else { num::mk_int(a1 / a2) };
    lean_int_big_mod(a1, a2) -> O => if a2.is_zero() { num::mk_int(a1) } else { num::mk_int(a1 % a2) };
    lean_int_big_eq(a1, a2) -> bool => a1 == a2;
    lean_int_big_le(a1, a2) -> bool => a1 <= a2;
    lean_int_big_lt(a1, a2) -> bool => a1 < a2;
}

def_int_narrow! {
    lean_int8_of_big_int -> i8;
    lean_int16_of_big_int -> i16;
    lean_int32_of_big_int -> i32;
    lean_int64_of_big_int -> i64;
    lean_isize_of_big_int -> isize;
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_nat_powmod(b: O, e: O, m: O) -> O {
    // SAFETY: `b`, `e`, `m` are live borrowed `Nat`s.
    let (b, e, m) = unsafe { (nat_ref(b), nat_ref(e), nat_ref(m)) };
    if m.is_zero() { bx(0) } else { num::mk_nat(b.modpow(&e, &m)) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_nat_big_hash(a: O) -> u64 {
    // SAFETY: `a` is a live borrowed `Nat`.
    num::nat_hash_val(unsafe { Ref::from_word(a as u64).cast() })
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_int_big_neg(a: O) -> O {
    // SAFETY: `a` is a live borrowed `Int`.
    num::mk_int(-unsafe { int_ref(a) })
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_int_trailing_zeros(a: O) -> O {
    // SAFETY: `a` is a live borrowed `Int`.
    unsafe { int_ref(a) }.abs().trailing_zeros().map_or_else(|| bx(0), num::mk_nat_u64)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_int_big_nonneg(a: O) -> bool {
    // SAFETY: `a` is a live borrowed `Int`.
    !unsafe { int_ref(a) }.is_negative()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_int_to_nat(a: O) -> O {
    // SAFETY: `a` is an owned `Int` consumed by `lean_big_int_to_nat`.
    let v = unsafe { int_ref(a) };
    drop(unsafe { Obj::from_word(a as u64) });
    if v.is_negative() { bx(0) } else { num::mk_nat(v) }
}

#[inline]
fn big_nat_u64(a: O) -> u64 {
    // SAFETY: `a` is a live borrowed `Nat`.
    num::nat_u64(unsafe { Ref::from_word(a as u64) })
}

def_c_exports! {
    lean_nat_overflow_mul(a1: usize, a2: usize) -> O => num::mk_nat(BigInt::from(a1) * BigInt::from(a2));
    lean_nat_big_div_exact(a1: O, a2: O) -> O => lean_nat_big_div(a1, a2);
    lean_nat_big_shiftl(a1: O, a2: O) -> O => prim_obj("lean_nat_shiftl", &[a1 as u64, a2 as u64]);
    lean_nat_big_shiftr(a1: O, a2: O) -> O => prim_obj("lean_nat_shiftr", &[a1 as u64, a2 as u64]);
    lean_nat_pow(a1: O, a2: O) -> O => prim_obj("lean_nat_pow", &[a1 as u64, a2 as u64]);
    lean_nat_gcd(a1: O, a2: O) -> O => prim_obj("lean_nat_gcd", &[a1 as u64, a2 as u64]);
    lean_nat_extended_gcd(a1: O, a2: O) -> O => prim_obj("lean_nat_extended_gcd", &[a1 as u64, a2 as u64]);
    lean_nat_log2(a: O) -> O => prim_obj("lean_nat_log2", &[a as u64]);
    lean_int_big_div_exact(a1: O, a2: O) -> O => lean_int_big_div(a1, a2);
    lean_int_big_ediv(a1: O, a2: O) -> O => prim_obj("lean_int_ediv", &[a1 as u64, a2 as u64]);
    lean_int_big_emod(a1: O, a2: O) -> O => prim_obj("lean_int_emod", &[a1 as u64, a2 as u64]);
    lean_big_size_t_to_int(n: usize) -> O => num::mk_int(BigInt::from(n));
    lean_uint8_of_big_nat(a: O) -> u8 => big_nat_u64(a) as u8;
    lean_uint16_of_big_nat(a: O) -> u16 => big_nat_u64(a) as u16;
}

// ============================================================================
// 7. Float & Float32
// ============================================================================

#[inline]
fn clamp_scaleb_exp(b: O) -> c_int {
    // SAFETY: `b` is a live borrowed `Int`.
    let v = unsafe { int_ref(b) };
    v.to_i32().unwrap_or(if v.is_negative() { i32::MIN / 2 } else { i32::MAX / 2 })
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_float_scaleb(a: f64, b: O) -> f64 {
    unsafe { ldexp(a, clamp_scaleb_exp(b)) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_float32_scaleb(a: f32, b: O) -> f32 {
    unsafe { ldexpf(a, clamp_scaleb_exp(b)) }
}

def_c_exports! {
    lean_float_to_string(a: f64) -> O => prim_obj("lean_float_to_string", &[a.to_bits()]);
    lean_float_isnan(a: f64) -> u8 => a.is_nan() as u8;
    lean_float_isfinite(a: f64) -> u8 => a.is_finite() as u8;
    lean_float_isinf(a: f64) -> u8 => a.is_infinite() as u8;
    lean_float_frexp(a: f64) -> O => prim_obj("lean_float_frexp", &[a.to_bits()]);
    lean_float_of_bits(u: u64) -> f64 => f64::from_bits(u);
    lean_float_to_bits(d: f64) -> u64 => d.to_bits();
    lean_float32_to_string(a: f32) -> O => prim_obj("lean_float32_to_string", &[a.to_bits() as u64]);
    lean_float32_isnan(a: f32) -> u8 => a.is_nan() as u8;
    lean_float32_isfinite(a: f32) -> u8 => a.is_finite() as u8;
    lean_float32_isinf(a: f32) -> u8 => a.is_infinite() as u8;
    lean_float32_frexp(a: f32) -> O => prim_obj("lean_float32_frexp", &[a.to_bits() as u64]);
    lean_float32_of_bits(u: u32) -> f32 => f32::from_bits(u);
    lean_float32_to_bits(d: f32) -> u32 => d.to_bits();
}

// ============================================================================
// 8. ST.Ref, Thunk, Dbg, IO, CompactedRegion, Runtime init & Main
// ============================================================================

def_c_exports! {
    lean_st_mk_ref(v: O) -> O => prim_obj("lean_st_mk_ref", &[bx(0) as u64, bx(0) as u64, v as u64, bx(0) as u64]);
    lean_st_ref_get(r: O) -> O => prim_obj("lean_st_ref_get", &[bx(0) as u64, bx(0) as u64, r as u64, bx(0) as u64]);
    lean_st_ref_put(r: O, v: O) -> O => prim_obj("lean_st_ref_put", &[bx(0) as u64, bx(0) as u64, r as u64, v as u64, bx(0) as u64]);
    lean_st_ref_take(r: O) -> O => prim_obj("lean_st_ref_take", &[bx(0) as u64, bx(0) as u64, r as u64, bx(0) as u64]);
    lean_st_ref_swap(r: O, v: O) -> O => prim_obj("lean_st_ref_swap", &[bx(0) as u64, bx(0) as u64, r as u64, v as u64, bx(0) as u64]);
    lean_dbg_trace(s: O, f: O) -> O => prim_obj("lean_dbg_trace", &[bx(0) as u64, s as u64, f as u64]);
    lean_dbg_trace_if_shared(s: O, a: O) -> O => prim_obj("lean_dbg_trace_if_shared", &[bx(0) as u64, s as u64, a as u64]);
    lean_io_initializing() -> u8 => is_initializing() as u8;
    lean_io_mark_end_initialization() -> () => INITIALIZATION_DONE.store(true, Ordering::Release);
    lean_setup_args(_argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char => argv;
    lean_initialize_runtime_module() -> () => crate::install_stack_overflow_handler();
    lean_initialize() -> () => crate::install_stack_overflow_handler();
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_thunk_get_core(t: O) -> O {
    // Returns a borrowed pointer to the forced thunk's value (`object.cpp:542`).
    let val = with_rt(|rt| sys::thunk_force(rt, unsafe { Ref::from_word(t as u64) }));
    let raw = std::ptr::with_exposed_provenance_mut(val.borrow().addr());
    drop(val);
    raw
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_dbg_sleep(ms: u32, f: O) -> O {
    std::thread::sleep(std::time::Duration::from_millis(ms as u64));
    std::ptr::with_exposed_provenance_mut(crate::lean_apply_1(f as u64, bx(0) as u64) as usize)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_decode_io_error(errnum: c_int, fname: O) -> O {
    // SAFETY: `fname` is a borrowed `Option String`.
    let file = unsafe { Ref::from_word(fname as u64) };
    let file_opt = if file.is_scalar() { None } else { Some(file.field(0)) };
    io::io_error(errnum, file_opt).into_raw()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_decode_uv_error(errnum: c_int, fname: O) -> O {
    // SAFETY: `fname` is a borrowed `Option String`.
    let file = unsafe { Ref::from_word(fname as u64) };
    let file_opt = if file.is_scalar() { None } else { Some(file.field(0)) };
    io::uv_error(errnum, -errnum, file_opt).into_raw()
}

/// Format an `IO.Error` object using Lean's own `@[export lean_io_error_to_string]` (`Init/System/IOError.lean`).
pub(crate) fn format_io_error(err: Ref<'_>) -> String {
    let owned = err.to_owned();
    // SAFETY: `lean_io_error_to_string` is provided by `libInit.a` (`Init/System/IOError.lean`).
    let s_raw = unsafe { lean_io_error_to_string(owned.into_raw()) };
    let s_obj = unsafe { Obj::from_word(s_raw as u64) };
    unsafe { s_obj.borrow().cast::<Str>() }.as_str().to_owned()
}

#[inline]
fn io_ok_raw(val: O) -> O {
    Obj::ctor(0, [unsafe { Obj::from_word(val as u64) }], 0).into_raw()
}

#[inline]
fn io_error_str(msg: &str) -> O {
    let s = string::mk_string_from_bytes(msg.as_bytes());
    let err = unsafe { lean_mk_io_user_error(s) };
    Obj::ctor(1, [unsafe { Obj::from_word(err as u64) }], 0).into_raw()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_io_result_show_error(r: O) {
    // SAFETY: `r` is a borrowed `EStateM.Result IO.Error α`.
    let res = unsafe { Ref::from_word(r as u64) };
    if !res.is_scalar() && res.tag() == 1 {
        eprintln!("uncaught exception: {}", format_io_error(res.field(0)));
    }
}

// ============================================================================
// CompactedRegion (`Lean.CompactedRegion.{save,read,free}`)
// ============================================================================

struct StandaloneCompactor(std::cell::RefCell<lean_rt::region::Compactor>);

impl lean_rt::containers::ExternalKind for StandaloneCompactor {
    const KIND: usize = 205;
}

fn compacted_dep_regions(deps: Ref<'_>) -> Vec<lean_rt::region::Region> {
    (0..deps.array_size())
        .map(|i| lean_rt::region::CompactedMapping::of_object(deps.array_get(i)).dependency())
        .collect()
}

fn closure_ptr_to_name(fun: usize) -> Ref<'static> {
    use std::sync::{LazyLock, Mutex};
    static CACHE: LazyLock<Mutex<rustc_hash::FxHashMap<usize, usize>>> =
        LazyLock::new(|| Mutex::new(rustc_hash::FxHashMap::default()));
    let mut map = CACHE.lock().unwrap();
    if let Some(&word) = map.get(&fun) {
        return unsafe { Ref::from_word(word as u64) };
    }
    let (lib_path, offset) = unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(fun as *const c_void, &mut info) != 0 && !info.dli_fbase.is_null() {
            let fname = if info.dli_fname.is_null() {
                ""
            } else {
                CStr::from_ptr(info.dli_fname).to_str().unwrap_or("")
            };
            (fname.to_owned(), fun.wrapping_sub(info.dli_fbase as usize))
        } else {
            (String::new(), fun)
        }
    };
    let p = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), &lib_path);
    let n = lean_rt::name::mk_num(p, offset as u64).persist();
    let word = n.addr();
    map.insert(fun, word);
    n.erase()
}

fn name_to_closure_ptr(name: Ref<'_, lean_rt::views::Name>) -> usize {
    let raw = name.erase();
    if raw.is_scalar() || raw.tag() != 2 {
        return 0;
    }
    let parent = raw.field(0);
    let offset = num::nat_u64(raw.field(1)) as usize;
    let lib_path = if !parent.is_scalar() && parent.tag() == 1 {
        unsafe { parent.field(1).cast::<Str>() }.as_str()
    } else {
        ""
    };
    let self_base = unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(lean_compacted_region_read as *const c_void, &mut info) != 0
            && !info.dli_fbase.is_null()
        {
            let self_name = if info.dli_fname.is_null() {
                ""
            } else {
                CStr::from_ptr(info.dli_fname).to_str().unwrap_or("")
            };
            if lib_path.is_empty() || lib_path == self_name {
                return (info.dli_fbase as usize).wrapping_add(offset);
            }
            Some(info.dli_fbase as usize)
        } else {
            None
        }
    };
    #[cfg(target_os = "linux")]
    {
        struct Search<'a> {
            target: &'a str,
            found: Option<usize>,
        }
        unsafe extern "C" fn cb(
            info: *mut libc::dl_phdr_info,
            _size: libc::size_t,
            data: *mut c_void,
        ) -> c_int {
            let st = unsafe { &mut *(data as *mut Search<'_>) };
            let name_ptr = unsafe { (*info).dlpi_name };
            if !name_ptr.is_null() {
                if let Ok(s) = unsafe { CStr::from_ptr(name_ptr) }.to_str() {
                    if s == st.target {
                        st.found = Some(unsafe { (*info).dlpi_addr as usize });
                        return 1;
                    }
                }
            }
            0
        }
        let mut st = Search { target: lib_path, found: None };
        unsafe { libc::dl_iterate_phdr(Some(cb), &mut st as *mut Search<'_> as *mut c_void) };
        if let Some(base) = st.found {
            return base.wrapping_add(offset);
        }
    }
    self_base.unwrap_or(0).wrapping_add(offset)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_compacted_region_save(
    fname: O,
    key: O,
    data: O,
    deps: O,
    prev: O,
    allow_closures: u8,
) -> O {
    const ALIGN: usize = 1 << 16;
    // SAFETY: `fname`, `key`, `data`, `deps` are borrowed; `prev` is owned.
    let (fname_ref, key_ref, data_ref, deps_ref, prev_obj) = unsafe {
        (
            Ref::from_word(fname as u64),
            Ref::from_word(key as u64),
            Ref::from_word(data as u64),
            Ref::from_word(deps as u64),
            Obj::from_word(prev as u64),
        )
    };
    let path_str = unsafe { fname_ref.cast::<Str>() }.as_str();
    let path = std::path::Path::new(path_str);

    let compactor: Obj<lean_rt::containers::External<StandaloneCompactor>> =
        if prev_obj.borrow().is_scalar() {
            let Ok(key_name) = key_ref.downcast::<lean_rt::views::Name>() else {
                return io_error_str("invalid compactor key");
            };
            let base = ((lean_rt::name::hash(key_name) as usize) % 0x7f00_0000_0000) & !(ALIGN - 1);
            Obj::<lean_rt::containers::External<StandaloneCompactor>>::new(StandaloneCompactor(
                std::cell::RefCell::new(lean_rt::region::Compactor::new(
                    base,
                    compacted_dep_regions(deps_ref),
                )),
            ))
        } else {
            let inner = prev_obj.borrow().field(0);
            let Some(ext) = inner.external::<StandaloneCompactor>() else {
                return io_error_str("expected a Compactor object");
            };
            ext.to_owned()
        };
    drop(prev_obj);

    let mut c = compactor.borrow().get().0.borrow_mut();
    let mut name_of = closure_ptr_to_name;
    let closures: Option<&mut dyn FnMut(usize) -> Ref<'static>> =
        if allow_closures != 0 { Some(&mut name_of) } else { None };
    let r = c.save(
        path,
        data_ref,
        &mut |_| Err("external objects cannot be compacted".to_owned()),
        closures,
    );
    drop(c);
    match r {
        Ok(_) => io_ok_raw(compactor.erase().into_raw()),
        Err(e) => io_error_str(&format!("failed to write '{path_str}': {e}")),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_compacted_region_read(fname: O, deps: O) -> O {
    // SAFETY: `fname` and `deps` are borrowed Lean values.
    let (fname_ref, deps_ref) = unsafe { (Ref::from_word(fname as u64), Ref::from_word(deps as u64)) };
    let path_str = unsafe { fname_ref.cast::<Str>() }.as_str();
    let r = match lean_rt::region::CompactedMapping::read(
        std::path::Path::new(path_str),
        &compacted_dep_regions(deps_ref),
        name_to_closure_ptr,
    ) {
        Ok(r) => r,
        Err(e) => return io_error_str(&format!("failed to read '{path_str}': {e}")),
    };
    let (size, base, offset) = r.layout();
    let mut region = Obj::ctor(0, [fname_ref.to_owned(), r.root().to_owned()], 25);
    region.set_scalar_field(2, 0, size);
    region.set_scalar_field(2, 8, base);
    region.set_scalar_field(2, 16, offset);
    region.set_scalar_field(2, 24, 1u8);
    let pair = Obj::ctor(0, [r.root().to_owned(), region], 0);
    io_ok_raw(pair.into_raw())
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_compacted_region_free(region: O) -> O {
    // SAFETY: `region` is an owned `CompactedRegion`.
    let reg_obj = unsafe { Obj::from_word(region as u64) };
    lean_rt::region::CompactedMapping::of_object(reg_obj.borrow()).free(reg_obj.borrow());
    drop(reg_obj);
    io_ok_raw(bx(0))
}

static INITIALIZATION_DONE: AtomicBool = AtomicBool::new(false);

pub(crate) fn is_initializing() -> bool {
    !INITIALIZATION_DONE.load(Ordering::Acquire)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_run_main(
    main_fn: extern "C" fn(c_int, *mut *mut c_char) -> O,
    argc: c_int,
    argv: *mut *mut c_char,
) -> O {
    let fn_addr = main_fn as usize;
    let argv_addr = argv as usize;
    let stack_bytes = crate::configured_stack_size(64 * 1024 * 1024);
    let handle = std::thread::Builder::new()
        .name("lean-main".into())
        .stack_size(stack_bytes)
        .spawn(move || -> usize {
            crate::install_stack_overflow_handler();
            let f: extern "C" fn(c_int, *mut *mut c_char) -> O = unsafe { std::mem::transmute(fn_addr) };
            f(argc, argv_addr as *mut *mut c_char) as usize
        });
    match handle {
        Ok(h) => std::ptr::with_exposed_provenance_mut(h.join().unwrap_or(bx(0) as usize)),
        Err(_) => {
            crate::install_stack_overflow_handler();
            main_fn(argc, argv)
        }
    }
}
