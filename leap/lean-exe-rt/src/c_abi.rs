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
unsafe fn prim_obj(sym: &str, args: &[u64]) -> O {
    // SAFETY: caller guarantees `args` satisfies `sym`'s Lean ABI and ownership contract.
    unsafe { invoke_prim_by_sym(sym, args) as O }
}

#[inline]
fn big_int_low_u64(r: Ref<'_>) -> u64 {
    let v = num::int_big(r);
    let (sign, digits) = v.to_u64_digits();
    let mag = digits.first().copied().unwrap_or(0);
    if sign == Sign::Minus { mag.wrapping_neg() } else { mag }
}

/// Safe C-ABI exports whose parameters carry no raw-pointer or Lean-object preconditions.
macro_rules! def_safe_c_exports {
    ($( $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($($arg : $ty),*) -> $ret {
                $body
            }
        )*
    };
}

/// C-ABI parameter type for each boundary conversion kind in [`def_c_abi!`].
macro_rules! c_arg_ty {
    (b) => { O };
    (b_str) => { O };
    (own) => { O };
    (nat) => { O };
    (int) => { O };
    ($ty:ty) => { $ty };
}

/// Convert one C-ABI argument at the FFI boundary into a safe typed Rust value (`Ref`, `Obj`,
/// `BigInt`, or scalar). Only the boundary conversion is `unsafe`; the function body stays safe.
macro_rules! c_arg_conv {
    (b, $arg:ident) => { unsafe { Ref::from_word($arg as u64) } };
    (b_str, $arg:ident) => { unsafe { Ref::from_word($arg as u64).cast::<Str>() } };
    (own, $arg:ident) => { unsafe { Obj::from_word($arg as u64) } };
    (nat, $arg:ident) => { num::big(unsafe { Ref::from_word($arg as u64) }) };
    (int, $arg:ident) => { num::int_big(unsafe { Ref::from_word($arg as u64) }) };
    ($ty:ty, $arg:ident) => { $arg };
}

/// Unsafe C-ABI export whose Lean object parameters are converted to typed `Ref`/`Obj`/`BigInt`
/// values at the boundary so the body is compiler-checked safe Rust. Any FFI call inside a body
/// still requires its own explicit `unsafe` block.
macro_rules! def_c_abi {
    ($( $name:ident ( $($arg:ident : $kind:tt),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg : c_arg_ty!($kind)),*) -> $ret {
                $( let $arg = c_arg_conv!($kind, $arg); )*
                $body
            }
        )*
    };
}

// ============================================================================
// 1. Allocator & object byte sizes (`object.cpp:215-378`)
// ============================================================================

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_alloc_memory(sz: usize) -> *mut c_void {
    // SAFETY: delegates directly to the unified mimalloc allocator.
    let p = unsafe { mi_malloc(sz) };
    if p.is_null() {
        lean_internal_panic_out_of_memory();
    }
    p
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_dealloc(o: *mut c_void, sz: usize) {
    // SAFETY: caller passes an allocation obtained from mimalloc with size `sz`.
    unsafe { mi_free_size(o, sz) };
}

fn object_byte_size(r: Ref<'_>, data_only: bool) -> usize {
    let cap = || {
        // SAFETY: `r` is a live `ARRAY`/`SCALAR_ARRAY`/`STRING` whose capacity word lives at `ARRAY_CAP_OFF`.
        unsafe { *(r.addr() as *const u8).add(ARRAY_CAP_OFF).cast::<usize>() }
    };
    match r.tag() {
        ARRAY => ARRAY_DATA_OFF + if data_only { r.array_size() } else { cap() } * size_of::<usize>(),
        SCALAR_ARRAY => {
            let (esz, bytes) = r.scalar_array();
            ARRAY_DATA_OFF + if data_only { bytes.len() } else { esz * cap() }
        }
        STRING => STR_DATA_OFF + if data_only { r.str().len() + 1 } else { cap() },
        CLOSURE => CLOSURE_ARGS_OFF + r.closure_info_ptr().expect("closure").2 * size_of::<usize>(),
        _ => r.cell_size(),
    }
}

def_c_abi! {
    lean_object_byte_size(o: b) -> usize => object_byte_size(o, false);
    lean_object_data_byte_size(o: b) -> usize => object_byte_size(o, true);
}

// ============================================================================
// 2. Panic & assertion controls (`object.cpp:119-206`)
// ============================================================================

def_safe_c_exports! {
    lean_set_exit_on_panic(flag: bool) -> () => sys::set_exit_on_panic_flag(flag);
    lean_set_panic_messages(flag: bool) -> () => sys::set_panic_messages(flag);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_panic(msg: *const c_char, force_stderr: bool) {
    let text = if msg.is_null() {
        String::new()
    } else {
        // SAFETY: non-null NUL-terminated C string from C caller.
        unsafe { CStr::from_ptr(msg) }.to_string_lossy().into_owned()
    };
    with_rt(|rt| sys::panic_impl(rt, &text, force_stderr));
}

def_c_abi! {
    lean_panic_fn(default_val: own, msg: own) -> O => {
        let text = msg.borrow().str().to_owned();
        with_rt(|rt| sys::panic_impl(rt, &text, false));
        drop(msg);
        default_val.into_raw()
    };
    lean_panic_fn_borrowed(default_val: b, msg: own) -> O => {
        let text = msg.borrow().str().to_owned();
        with_rt(|rt| sys::panic_impl(rt, &text, false));
        drop(msg);
        default_val.to_owned().into_raw()
    };
    lean_array_get_panic(def_val: own) -> O => {
        with_rt(|rt| sys::panic_impl(rt, "Error: index out of bounds", false));
        def_val.into_raw()
    };
    lean_array_set_panic(a: own, v: own) -> O => {
        drop(v);
        with_rt(|rt| sys::panic_impl(rt, "Error: index out of bounds", false));
        a.into_raw()
    };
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
pub unsafe extern "C" fn lean_obj_once_cold(
    loc: *mut O,
    tok: *mut LeanOnceCell,
    init: extern "C" fn() -> O,
) -> O {
    // SAFETY: `loc` and `tok` point to a static once-cell pair initialized by `lean.h`.
    unsafe {
        let tok = &*tok;
        lock_once(tok);
        if tok.state.load(Ordering::Acquire) != 1 {
            let val = init();
            mark_persistent(val);
            *loc = val;
            tok.state.store(1, Ordering::Release);
        }
        let res = *loc;
        unlock_once(tok);
        res
    }
}

macro_rules! def_scalar_once_cold {
    ($( ($name:ident, $ty:ty) ),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(
                loc: *mut $ty,
                tok: *mut LeanOnceCell,
                init: extern "C" fn() -> $ty,
            ) -> $ty {
                // SAFETY: `loc` and `tok` point to a static once-cell pair initialized by `lean.h`.
                unsafe {
                    let tok = &*tok;
                    lock_once(tok);
                    if tok.state.load(Ordering::Acquire) != 1 {
                        *loc = init();
                        tok.state.store(1, Ordering::Release);
                    }
                    let res = *loc;
                    unlock_once(tok);
                    res
                }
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

def_c_abi! {
    lean_array_mk(l: own) -> O => {
        let mut items: Vec<Obj> = Vec::new();
        let mut cur = l.borrow();
        while !cur.is_scalar() && cur.tag() == 1 {
            items.push(cur.field(0).to_owned());
            cur = cur.field(1);
        }
        drop(l);
        Obj::<Array<lean_rt::obj::Any>>::array_of(items.into_iter()).into_raw()
    };
    lean_array_to_list(a: own) -> O => {
        let n = a.borrow().array_size();
        let mut list = Obj::scalar(0);
        for i in (0..n).rev() {
            list = Obj::ctor::<2>(1, [a.borrow().array_get(i).to_owned(), list], 0);
        }
        drop(a);
        list.into_raw()
    };
    lean_sarray_eq_cold(a1: b, a2: b) -> bool => a1.scalar_array().1 == a2.scalar_array().1;
    lean_mk_array(n: O, v: O) -> O => unsafe { prim_obj("lean_mk_array", &[bx(0) as u64, n as u64, v as u64]) };
    lean_copy_expand_array_nonlinear(a: O, expand: bool) -> O => unsafe { lean_copy_expand_array(a, expand) };
    lean_copy_sarray_nonlinear(a: O, cap: usize) -> O => unsafe { lean_copy_sarray(a, cap) };
    lean_byte_array_mk(a: O) -> O => unsafe { prim_obj("lean_byte_array_mk", &[a as u64]) };
    lean_byte_array_data(a: O) -> O => unsafe { prim_obj("lean_byte_array_data", &[a as u64]) };
    lean_byte_array_hash(a: O) -> u64 => unsafe { invoke_prim_by_sym("lean_byte_array_hash", &[a as u64]) };
    lean_byte_array_push(a: O, b: u8) -> O => unsafe { prim_obj("lean_byte_array_push", &[a as u64, b as u64]) };
    lean_byte_array_lt(s1: O, s2: O) -> bool => unsafe { invoke_prim_by_sym("lean_byte_array_dec_lt", &[s1 as u64, s2 as u64]) != 0 };
    lean_byte_array_compare(s1: O, s2: O) -> u8 => unsafe { invoke_prim_by_sym("lean_byte_array_compare", &[s1 as u64, s2 as u64]) as u8 };
    lean_float_array_mk(a: O) -> O => unsafe { prim_obj("lean_float_array_mk", &[a as u64]) };
    lean_float_array_data(a: O) -> O => unsafe { prim_obj("lean_float_array_data", &[a as u64]) };
    lean_float_array_push(a: O, d: f64) -> O => unsafe { prim_obj("lean_float_array_push", &[a as u64, d.to_bits()]) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_copy_expand_array(a: O, expand: bool) -> O {
    // SAFETY: `a` is an owned Lean `Array` heap object.
    unsafe {
        let arr = Obj::from_word(a as u64);
        let sz = arr.borrow().array_size();
        let mut cap = *(a as *const u8).add(ARRAY_CAP_OFF).cast::<usize>();
        if expand {
            cap = (cap + 1) * 2;
        }
        let cap = cap.max(sz);
        let r = lean_rt::capi::lean_alloc_object(ARRAY_DATA_OFF + cap * size_of::<usize>());
        write_header(r, 1, 0, 0, ARRAY);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        let dst = (r as *mut u8).add(ARRAY_DATA_OFF).cast::<O>();
        for i in 0..sz {
            *dst.add(i) = arr.borrow().array_get(i).to_owned().into_raw();
        }
        drop(arr);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_copy_sarray(a: O, cap: usize) -> O {
    // SAFETY: `a` is an owned Lean `SCALAR_ARRAY` heap object.
    unsafe {
        let esz = (*a).other as usize;
        let sz = *(a as *const u8).add(ARRAY_SIZE_OFF).cast::<usize>();
        let cap = cap.max(sz);
        let r = lean_rt::capi::lean_alloc_object(ARRAY_DATA_OFF + esz * cap);
        write_header(r, 1, 0, esz as u8, SCALAR_ARRAY);
        *(r as *mut u8).add(ARRAY_SIZE_OFF).cast::<usize>() = sz;
        *(r as *mut u8).add(ARRAY_CAP_OFF).cast::<usize>() = cap;
        std::ptr::copy_nonoverlapping(
            (a as *const u8).add(ARRAY_DATA_OFF),
            (r as *mut u8).add(ARRAY_DATA_OFF),
            esz * sz,
        );
        drop(Obj::from_word(a as u64));
        r
    }
}

// ============================================================================
// 5. Strings, Slices, Names
// ============================================================================

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_utf8_n_strlen(s: *const c_char, n: usize) -> usize {
    if n == 0 || s.is_null() {
        return 0;
    }
    // SAFETY: caller passes `n` readable bytes at `s`.
    let bytes = unsafe { std::slice::from_raw_parts(s as *const u8, n) };
    bytes.iter().filter(|&&b| (b & 0xc0) != 0x80).count()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string_unchecked(s: *const c_char, sz: usize, len: usize) -> O {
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
pub unsafe extern "C" fn lean_copy_string(s: O, cap: usize) -> O {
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
pub unsafe extern "C" fn lean_string_utf8_get_fast_cold(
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
fn string_memcmp_slice(s1: Ref<'_, Str>, s2: Ref<'_, Str>, lstart: Ref<'_>, rstart: Ref<'_>, len: Ref<'_>) -> std::cmp::Ordering {
    let l = num::nat_u64(lstart) as usize;
    let r = num::nat_u64(rstart) as usize;
    let n = num::nat_u64(len) as usize;
    let sl1 = s1.bytes().get(l..l.saturating_add(n)).unwrap_or(&[]);
    let sl2 = s2.bytes().get(r..r.saturating_add(n)).unwrap_or(&[]);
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

def_safe_c_exports! {
    lean_string_utf8_next_fast_cold(i: usize, c: u8) -> O => {
        if (c & 0xe0) == 0xc0 { bx(i + 2) }
        else if (c & 0xf0) == 0xe0 { bx(i + 3) }
        else if (c & 0xf8) == 0xf0 { bx(i + 4) }
        else { bx(i + 1) }
    };
    lean_string_of_usize(n: usize) -> O => string::mk_string_from_bytes(n.to_string().as_bytes());
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string_from_bytes_unchecked(s: *const c_char, sz: usize) -> O {
    // SAFETY: `s` has `sz` valid UTF-8 bytes.
    unsafe { lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_ascii_string_unchecked(s: *const c_char) -> O {
    // SAFETY: `s` is a NUL-terminated ASCII C string.
    unsafe {
        let sz = libc::strlen(s);
        lean_mk_string_unchecked(s, sz, sz)
    }
}

def_c_abi! {
    lean_string_mk(cs: own) -> O => {
        let mut out = String::new();
        let mut cur = cs.borrow();
        while !cur.is_scalar() && cur.tag() == 1 {
            let ch_val = cur.field(0).unbox() as u32;
            out.push(char::from_u32(ch_val).unwrap_or('\u{fffd}'));
            cur = cur.field(1);
        }
        drop(cs);
        string::mk_string_from_bytes(out.as_bytes())
    };
    lean_string_eq_cold(s1: b_str, s2: b_str) -> bool => s1.bytes() == s2.bytes();
    lean_string_lt(s1: b_str, s2: b_str) -> bool => s1.bytes() < s2.bytes();
    lean_string_compare(s1: b_str, s2: b_str) -> u8 => ord_to_lean(s1.bytes().cmp(s2.bytes()));
    lean_string_memcmp(s1: b_str, s2: b_str, lstart: b, rstart: b, len: b) -> u8 => {
        (string_memcmp_slice(s1, s2, lstart, rstart, len) == std::cmp::Ordering::Equal) as u8
    };
    lean_string_memcmp_lt(s1: b_str, s2: b_str, lstart: b, rstart: b, len: b) -> u8 => {
        (string_memcmp_slice(s1, s2, lstart, rstart, len) == std::cmp::Ordering::Less) as u8
    };
    lean_string_memcmp_compare(s1: b_str, s2: b_str, lstart: b, rstart: b, len: b) -> u8 => {
        ord_to_lean(string_memcmp_slice(s1, s2, lstart, rstart, len))
    };
    lean_copy_string_nonlinear(s: O, cap: usize) -> O => unsafe { lean_copy_string(s, cap) };
    lean_string_utf8_get(s: O, i: O) -> u32 => unsafe { invoke_prim_by_sym("lean_string_utf8_get", &[s as u64, i as u64]) as u32 };
    lean_string_utf8_next(s: O, i: O) -> O => unsafe { prim_obj("lean_string_utf8_next", &[s as u64, i as u64]) };
    lean_string_utf8_prev(s: O, i: O) -> O => unsafe { prim_obj("lean_string_utf8_prev", &[s as u64, i as u64]) };
    lean_string_utf8_set(s: O, i: O, c: u32) -> O => unsafe { prim_obj("lean_string_utf8_set", &[s as u64, i as u64, c as u64]) };
    lean_string_utf8_extract(s: O, b: O, e: O) -> O => unsafe { prim_obj("lean_string_utf8_extract", &[s as u64, b as u64, e as u64]) };
    lean_string_hash(s: O) -> u64 => unsafe { invoke_prim_by_sym("lean_string_hash", &[s as u64]) };
    lean_slice_hash(slice: O) -> u64 => unsafe { invoke_prim_by_sym("lean_slice_hash", &[slice as u64]) };
    lean_name_eq(n1: O, n2: O) -> u8 => unsafe { invoke_prim_by_sym("lean_name_eq", &[n1 as u64, n2 as u64]) as u8 };
}

// ============================================================================
// 6. Nat & Int BigInt C ABI
// ============================================================================

def_safe_c_exports! {
    lean_nat_overflow_mul(a1: usize, a2: usize) -> O => num::mk_nat(BigInt::from(a1) * BigInt::from(a2));
    lean_big_size_t_to_int(n: usize) -> O => num::mk_int(BigInt::from(n));
}

def_c_abi! {
    lean_nat_big_succ(a: nat) -> O => num::mk_nat(a + BigInt::one());
    lean_nat_trailing_zeros(a: nat) -> O => a.trailing_zeros().map_or_else(|| bx(0), num::mk_nat_u64);
    lean_nat_size_in_bytes(a: nat) -> usize => if a.is_zero() { 0 } else { a.to_bytes_le().1.len() };
    lean_nat_big_add(a1: nat, a2: nat) -> O => num::mk_nat(a1 + a2);
    lean_nat_big_sub(a1: nat, a2: nat) -> O => { let r = a1 - a2; if r.is_negative() { bx(0) } else { num::mk_nat(r) } };
    lean_nat_big_mul(a1: nat, a2: nat) -> O => num::mk_nat(a1 * a2);
    lean_nat_big_div(a1: nat, a2: nat) -> O => if a2.is_zero() { bx(0) } else { num::mk_nat(a1 / a2) };
    lean_nat_big_div_exact(a1: nat, a2: nat) -> O => if a2.is_zero() { bx(0) } else { num::mk_nat(a1 / a2) };
    lean_nat_big_mod(a1: nat, a2: nat) -> O => if a2.is_zero() { num::mk_nat(a1) } else { num::mk_nat(a1 % a2) };
    lean_nat_big_eq(a1: nat, a2: nat) -> bool => a1 == a2;
    lean_nat_big_le(a1: nat, a2: nat) -> bool => a1 <= a2;
    lean_nat_big_lt(a1: nat, a2: nat) -> bool => a1 < a2;
    lean_nat_big_land(a1: nat, a2: nat) -> O => num::mk_nat(a1 & a2);
    lean_nat_big_lor(a1: nat, a2: nat) -> O => num::mk_nat(a1 | a2);
    lean_nat_big_xor(a1: nat, a2: nat) -> O => num::mk_nat(a1 ^ a2);
    lean_nat_powmod(b: nat, e: nat, m: nat) -> O => if m.is_zero() { bx(0) } else { num::mk_nat(b.modpow(&e, &m)) };
    lean_nat_big_hash(a: b) -> u64 => num::nat_hash_val(unsafe { a.cast() });
    lean_nat_big_shiftl(a1: O, a2: O) -> O => unsafe { prim_obj("lean_nat_shiftl", &[a1 as u64, a2 as u64]) };
    lean_nat_big_shiftr(a1: O, a2: O) -> O => unsafe { prim_obj("lean_nat_shiftr", &[a1 as u64, a2 as u64]) };
    lean_nat_pow(a1: O, a2: O) -> O => unsafe { prim_obj("lean_nat_pow", &[a1 as u64, a2 as u64]) };
    lean_nat_gcd(a1: O, a2: O) -> O => unsafe { prim_obj("lean_nat_gcd", &[a1 as u64, a2 as u64]) };
    lean_nat_extended_gcd(a1: O, a2: O) -> O => unsafe { prim_obj("lean_nat_extended_gcd", &[a1 as u64, a2 as u64]) };
    lean_nat_log2(a: O) -> O => unsafe { prim_obj("lean_nat_log2", &[a as u64]) };

    lean_int_big_neg(a: int) -> O => num::mk_int(-a);
    lean_int_big_add(a1: int, a2: int) -> O => num::mk_int(a1 + a2);
    lean_int_big_sub(a1: int, a2: int) -> O => num::mk_int(a1 - a2);
    lean_int_big_mul(a1: int, a2: int) -> O => num::mk_int(a1 * a2);
    lean_int_big_div(a1: int, a2: int) -> O => if a2.is_zero() { bx(0) } else { num::mk_int(a1 / a2) };
    lean_int_big_div_exact(a1: int, a2: int) -> O => if a2.is_zero() { bx(0) } else { num::mk_int(a1 / a2) };
    lean_int_big_mod(a1: int, a2: int) -> O => if a2.is_zero() { num::mk_int(a1) } else { num::mk_int(a1 % a2) };
    lean_int_big_eq(a1: int, a2: int) -> bool => a1 == a2;
    lean_int_big_le(a1: int, a2: int) -> bool => a1 <= a2;
    lean_int_big_lt(a1: int, a2: int) -> bool => a1 < a2;
    lean_int_big_nonneg(a: int) -> bool => !a.is_negative();
    lean_int_trailing_zeros(a: int) -> O => a.abs().trailing_zeros().map_or_else(|| bx(0), num::mk_nat_u64);
    lean_big_int_to_nat(a: own) -> O => {
        let v = num::int_big(a.borrow());
        drop(a);
        if v.is_negative() { bx(0) } else { num::mk_nat(v) }
    };
    lean_int_big_ediv(a1: O, a2: O) -> O => unsafe { prim_obj("lean_int_ediv", &[a1 as u64, a2 as u64]) };
    lean_int_big_emod(a1: O, a2: O) -> O => unsafe { prim_obj("lean_int_emod", &[a1 as u64, a2 as u64]) };

    lean_uint8_of_big_nat(a: b) -> u8 => num::nat_u64(a) as u8;
    lean_uint16_of_big_nat(a: b) -> u16 => num::nat_u64(a) as u16;
    lean_int8_of_big_int(a: b) -> i8 => big_int_low_u64(a) as i8;
    lean_int16_of_big_int(a: b) -> i16 => big_int_low_u64(a) as i16;
    lean_int32_of_big_int(a: b) -> i32 => big_int_low_u64(a) as i32;
    lean_int64_of_big_int(a: b) -> i64 => big_int_low_u64(a) as i64;
    lean_isize_of_big_int(a: b) -> isize => big_int_low_u64(a) as isize;
}

// ============================================================================
// 7. Float & Float32
// ============================================================================

#[inline]
fn clamp_scaleb_exp(v: BigInt) -> c_int {
    v.to_i32().unwrap_or(if v.is_negative() { i32::MIN / 2 } else { i32::MAX / 2 })
}

def_c_abi! {
    lean_float_scaleb(a: f64, b: int) -> f64 => unsafe { ldexp(a, clamp_scaleb_exp(b)) };
    lean_float32_scaleb(a: f32, b: int) -> f32 => unsafe { ldexpf(a, clamp_scaleb_exp(b)) };
}

def_safe_c_exports! {
    lean_float_to_string(a: f64) -> O => unsafe { prim_obj("lean_float_to_string", &[a.to_bits()]) };
    lean_float_frexp(a: f64) -> O => unsafe { prim_obj("lean_float_frexp", &[a.to_bits()]) };
    lean_float_isnan(a: f64) -> u8 => a.is_nan() as u8;
    lean_float_isfinite(a: f64) -> u8 => a.is_finite() as u8;
    lean_float_isinf(a: f64) -> u8 => a.is_infinite() as u8;
    lean_float_of_bits(u: u64) -> f64 => f64::from_bits(u);
    lean_float_to_bits(d: f64) -> u64 => d.to_bits();
    lean_float32_to_string(a: f32) -> O => unsafe { prim_obj("lean_float32_to_string", &[a.to_bits() as u64]) };
    lean_float32_frexp(a: f32) -> O => unsafe { prim_obj("lean_float32_frexp", &[a.to_bits() as u64]) };
    lean_float32_isnan(a: f32) -> u8 => a.is_nan() as u8;
    lean_float32_isfinite(a: f32) -> u8 => a.is_finite() as u8;
    lean_float32_isinf(a: f32) -> u8 => a.is_infinite() as u8;
    lean_float32_of_bits(u: u32) -> f32 => f32::from_bits(u);
    lean_float32_to_bits(d: f32) -> u32 => d.to_bits();
}

// ============================================================================
// 8. ST.Ref, Thunk, Dbg, IO, CompactedRegion, Runtime init & Main
// ============================================================================

def_safe_c_exports! {
    lean_io_initializing() -> u8 => is_initializing() as u8;
    lean_io_mark_end_initialization() -> () => INITIALIZATION_DONE.store(true, Ordering::Release);
    lean_setup_args(_argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char => argv;
    lean_initialize_runtime_module() -> () => crate::install_stack_overflow_handler();
    lean_initialize() -> () => crate::install_stack_overflow_handler();
}

def_c_abi! {
    lean_st_mk_ref(v: O) -> O => unsafe { prim_obj("lean_st_mk_ref", &[bx(0) as u64, bx(0) as u64, v as u64, bx(0) as u64]) };
    lean_st_ref_get(r: O) -> O => unsafe { prim_obj("lean_st_ref_get", &[bx(0) as u64, bx(0) as u64, r as u64, bx(0) as u64]) };
    lean_st_ref_put(r: O, v: O) -> O => unsafe { prim_obj("lean_st_ref_put", &[bx(0) as u64, bx(0) as u64, r as u64, v as u64, bx(0) as u64]) };
    lean_st_ref_take(r: O) -> O => unsafe { prim_obj("lean_st_ref_take", &[bx(0) as u64, bx(0) as u64, r as u64, bx(0) as u64]) };
    lean_st_ref_swap(r: O, v: O) -> O => unsafe { prim_obj("lean_st_ref_swap", &[bx(0) as u64, bx(0) as u64, r as u64, v as u64, bx(0) as u64]) };
    lean_dbg_trace(s: O, f: O) -> O => unsafe { prim_obj("lean_dbg_trace", &[bx(0) as u64, s as u64, f as u64]) };
    lean_dbg_trace_if_shared(s: O, a: O) -> O => unsafe { prim_obj("lean_dbg_trace_if_shared", &[bx(0) as u64, s as u64, a as u64]) };
    lean_thunk_get_core(t: b) -> O => {
        // Returns a borrowed pointer to the forced thunk's value (`object.cpp:542`).
        let val = with_rt(|rt| sys::thunk_force(rt, t));
        let raw = val.borrow().addr() as O;
        drop(val);
        raw
    };
    lean_dbg_sleep(ms: u32, f: O) -> O => {
        std::thread::sleep(std::time::Duration::from_millis(ms as u64));
        unsafe { crate::lean_apply_1(f as u64, bx(0) as u64) as O }
    };
    lean_decode_io_error(errnum: c_int, fname: b) -> O => {
        io::io_error(errnum, (!fname.is_scalar()).then(|| fname.field(0))).into_raw()
    };
    lean_decode_uv_error(errnum: c_int, fname: b) -> O => {
        io::uv_error(errnum, -errnum, (!fname.is_scalar()).then(|| fname.field(0))).into_raw()
    };
    lean_io_result_show_error(r: b) -> () => {
        if !r.is_scalar() && r.tag() == 1 {
            // SAFETY: `r` is a Lean `EStateM.Result IO.Error α`, so tag 1 field 0 is an `IO.Error`.
            eprintln!("uncaught exception: {}", unsafe { format_io_error(r.field(0)) });
        }
    };
    lean_compacted_region_free(region: own) -> O => {
        lean_rt::region::CompactedMapping::of_object(region.borrow()).free(region.borrow());
        drop(region);
        io_ok(Obj::scalar(0))
    };
}

/// Format an `IO.Error` object using Lean's own `@[export lean_io_error_to_string]` (`Init/System/IOError.lean`).
///
/// # Safety
/// `err` must be a valid Lean `IO.Error` object.
pub(crate) unsafe fn format_io_error(err: Ref<'_>) -> String {
    let owned = err.to_owned();
    // SAFETY: `lean_io_error_to_string` is provided by `libInit.a` (`Init/System/IOError.lean`) and returns an owned `String`.
    unsafe {
        let s_raw = lean_io_error_to_string(owned.into_raw());
        let s_obj = Obj::from_word(s_raw as u64);
        s_obj.borrow().cast::<Str>().as_str().to_owned()
    }
}

#[inline]
fn io_ok(val: Obj) -> O {
    Obj::ctor(0, [val], 0).into_raw()
}

#[inline]
fn io_error_str(msg: &str) -> O {
    let s = string::mk_string_from_bytes(msg.as_bytes());
    // SAFETY: `lean_mk_io_user_error` is provided by `libInit.a` and returns an owned `IO.Error`.
    let err = unsafe { Obj::from_word(lean_mk_io_user_error(s) as u64) };
    Obj::ctor(1, [err], 0).into_raw()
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

/// Encode a native closure function pointer as `(dli_fname, fun - dli_fbase)` so `CompactedRegion.read`
/// can relocate it only within the matching executable/shared library (matching stock Lean's
/// `Lean/CompactedRegion.lean:83-85` requirement that saving and loading use identical binaries).
fn closure_ptr_to_name(fun: usize) -> Ref<'static> {
    use std::sync::{LazyLock, Mutex};
    static CACHE: LazyLock<Mutex<rustc_hash::FxHashMap<usize, usize>>> =
        LazyLock::new(|| Mutex::new(rustc_hash::FxHashMap::default()));
    let mut map = CACHE.lock().unwrap();
    if let Some(&word) = map.get(&fun) {
        // SAFETY: `word` was persisted into `CACHE` via `.persist()` below.
        return unsafe { Ref::from_word(word as u64) };
    }
    let resolved = unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(fun as *const c_void, &mut info) != 0
            && !info.dli_fbase.is_null()
            && !info.dli_fname.is_null()
        {
            let fname = CStr::from_ptr(info.dli_fname).to_str().unwrap_or("");
            if !fname.is_empty() {
                Some((fname.to_owned(), fun.wrapping_sub(info.dli_fbase as usize)))
            } else {
                None
            }
        } else {
            None
        }
    };
    let n = match resolved {
        Some((lib_path, offset)) => {
            let p = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), &lib_path);
            lean_rt::name::mk_num(p, offset as u64).persist()
        }
        None => lean_rt::name::anonymous().to_owned().persist(),
    };
    let word = n.addr();
    map.insert(fun, word);
    n.erase()
}

/// Resolve a compacted closure `(lib_path, offset)` strictly against the matching loaded executable
/// or shared library. Refuses with `Err` if `lib_path` is missing or not loaded (never falls back
/// to this binary's base address).
pub(crate) fn name_to_closure_ptr(name: Ref<'_, lean_rt::views::Name>) -> Result<usize, String> {
    let raw = name.erase();
    if raw.is_scalar() || raw.tag() != 2 {
        return Err("compacted closure has no library/offset metadata".into());
    }
    let parent = raw.field(0);
    let offset = num::nat_u64(raw.field(1)) as usize;
    let lib_path = if !parent.is_scalar() && parent.tag() == 1 {
        // SAFETY: field 1 of `Name.str` is a Lean `String`.
        unsafe { parent.field(1).cast::<Str>() }.as_str()
    } else {
        ""
    };
    if lib_path.is_empty() {
        return Err("compacted closure has empty library path".into());
    }
    let matched_self = unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(lean_compacted_region_read as *const c_void, &mut info) != 0
            && !info.dli_fbase.is_null()
            && !info.dli_fname.is_null()
        {
            let self_name = CStr::from_ptr(info.dli_fname).to_str().unwrap_or("");
            if lib_path == self_name {
                Some((info.dli_fbase as usize).wrapping_add(offset))
            } else {
                None
            }
        } else {
            None
        }
    };
    if let Some(addr) = matched_self {
        return Ok(addr);
    }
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
            unsafe {
                let st = &mut *(data as *mut Search<'_>);
                let name_ptr = (*info).dlpi_name;
                if !name_ptr.is_null()
                    && let Ok(s) = CStr::from_ptr(name_ptr).to_str()
                    && s == st.target
                {
                    st.found = Some((*info).dlpi_addr as usize);
                    return 1;
                }
            }
            0
        }
        let mut st = Search { target: lib_path, found: None };
        unsafe { libc::dl_iterate_phdr(Some(cb), &mut st as *mut Search<'_> as *mut c_void) };
        if let Some(base) = st.found {
            return Ok(base.wrapping_add(offset));
        }
    }
    Err(format!("compacted closure library '{lib_path}' is not loaded in this executable"))
}

def_c_abi! {
    lean_compacted_region_save(fname: b_str, key: b, data: b, deps: b, prev: own, allow_closures: u8) -> O => {
        const ALIGN: usize = 1 << 16;
        let path_str = fname.as_str();
        let path = std::path::Path::new(path_str);

        let compactor: Obj<lean_rt::containers::External<StandaloneCompactor>> =
            if prev.borrow().is_scalar() {
                let Ok(key_name) = key.downcast::<lean_rt::views::Name>() else {
                    return io_error_str("invalid compactor key");
                };
                let base = ((lean_rt::name::hash(key_name) as usize) % 0x7f00_0000_0000) & !(ALIGN - 1);
                Obj::<lean_rt::containers::External<StandaloneCompactor>>::new(StandaloneCompactor(
                    std::cell::RefCell::new(lean_rt::region::Compactor::new(
                        base,
                        compacted_dep_regions(deps),
                    )),
                ))
            } else {
                let inner = prev.borrow().field(0);
                let Some(ext) = inner.external::<StandaloneCompactor>() else {
                    return io_error_str("expected a Compactor object");
                };
                ext.to_owned()
            };
        drop(prev);

        let mut c = compactor.borrow().get().0.borrow_mut();
        let mut name_of = closure_ptr_to_name;
        let closures: Option<&mut dyn FnMut(usize) -> Ref<'static>> =
            if allow_closures != 0 { Some(&mut name_of) } else { None };
        let r = c.save(
            path,
            data,
            &mut |_| Err("external objects cannot be compacted".to_owned()),
            closures,
        );
        drop(c);
        match r {
            Ok(_) => io_ok(compactor.erase()),
            Err(e) => io_error_str(&format!("failed to write '{path_str}': {e}")),
        }
    };
    lean_compacted_region_read(fname: b_str, deps: b) -> O => {
        let path_str = fname.as_str();
        let mut closure_err: Option<String> = None;
        let r = match lean_rt::region::CompactedMapping::read(
            std::path::Path::new(path_str),
            &compacted_dep_regions(deps),
            |name| match name_to_closure_ptr(name) {
                Ok(addr) => addr,
                Err(e) => {
                    if closure_err.is_none() {
                        closure_err = Some(e);
                    }
                    0
                }
            },
        ) {
            Ok(r) => r,
            Err(e) => return io_error_str(&format!("failed to read '{path_str}': {e}")),
        };
        let (size, base, offset) = r.layout();
        let mut region = Obj::ctor(0, [fname.erase().to_owned(), r.root().to_owned()], 25);
        region.set_scalar_field(2, 0, size);
        region.set_scalar_field(2, 8, base);
        region.set_scalar_field(2, 16, offset);
        region.set_scalar_field(2, 24, 1u8);
        if let Some(err) = closure_err {
            lean_rt::region::CompactedMapping::of_object(region.borrow()).free(region.borrow());
            drop(region);
            return io_error_str(&format!("failed to read '{path_str}': {err}"));
        }
        let pair = Obj::ctor(0, [r.root().to_owned(), region], 0);
        io_ok(pair)
    };
}

static INITIALIZATION_DONE: AtomicBool = AtomicBool::new(false);

pub(crate) fn is_initializing() -> bool {
    !INITIALIZATION_DONE.load(Ordering::Acquire)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_run_main(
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
            // SAFETY: `fn_addr` is `main_fn` and `argv_addr` is valid for the duration of `join()`.
            let f: extern "C" fn(c_int, *mut *mut c_char) -> O = unsafe { std::mem::transmute(fn_addr) };
            f(argc, argv_addr as *mut *mut c_char) as usize
        });
    match handle {
        Ok(h) => h.join().unwrap_or(bx(0) as usize) as O,
        Err(_) => {
            crate::install_stack_overflow_handler();
            main_fn(argc, argv)
        }
    }
}
