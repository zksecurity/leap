//! The C ABI of Lean's runtime (`lean.h`) for C code compiled against stock's header and linked into a build's native
//! library: every callable `LEAN_EXPORT` function in `lean.h`. lean-rt's objects are `lean.h`'s ([`crate::layout`]), so
//! the inline functions read and write them as they are. The executable exports these, and mimalloc's `mi_malloc` and
//! `mi_free`, which `lean.h` calls inline, for the library to resolve when it is loaded.
//!
//! All implementation logic lives in [`crate::capi_impl`] (`#![forbid(unsafe_code)]`); this file is a thin,
//! declarative C-ABI ownership bridge audited against `lean.h` by `bench/gate/lean-h-abi.py`.
use crate::capi_impl::{self as imp, RtOp};
use crate::obj::*;
use crate::prims::{num, string};
use num_bigint::BigInt;
use std::ffi::{c_char, c_int, c_void, CStr};
use std::sync::atomic::{AtomicI32, Ordering};

pub type FinalizeFn = unsafe extern "C" fn(*mut c_void);
pub type ForeachFn = unsafe extern "C" fn(*mut c_void, O);

/// `lean_external_class`: the finalizer and the traversal of a C external object's data.
#[repr(C)]
pub struct ExternalClass {
    pub finalize: FinalizeFn,
    pub foreach: ForeachFn,
}

/// `lean_once_cell_t`: atomic state (`0` uninitialized, `1` initialized) and spin lock (`0` unlocked, `1` locked).
#[repr(C)]
pub struct OnceCell {
    state: AtomicI32,
    lock: AtomicI32,
}

/// The registered C classes, at most [`CLASS_SLOTS`]: a C external object's kind is a slot's address, which tells it
/// from a host's kind word (an index below 256, or a handle's word of `lean_meta`, whose low byte is no multiple of 8).
static CLASSES: [std::sync::OnceLock<ExternalClass>; CLASS_SLOTS] = [const { std::sync::OnceLock::new() }; CLASS_SLOTS];
const CLASS_SLOTS: usize = 256;

/// The C class registered at kind address `kind`, if any.
pub fn c_class(kind: usize) -> Option<&'static ExternalClass> {
    let base = CLASSES.as_ptr() as usize;
    let end = base + size_of_val(&CLASSES);
    if kind < base || kind >= end {
        return None;
    }
    let i = (kind - base) / size_of::<std::sync::OnceLock<ExternalClass>>();
    CLASSES[i].get().filter(|c| (*c as *const ExternalClass as usize) == kind)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_register_external_class(finalize: FinalizeFn, foreach: ForeachFn) -> *const ExternalClass {
    static CLAIMED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let i = CLAIMED.fetch_add(1, Ordering::Relaxed);
    assert!(i < CLASS_SLOTS, "more than {CLASS_SLOTS} C external classes");
    CLASSES[i].get_or_init(|| ExternalClass { finalize, foreach }) as *const ExternalClass
}

// Low-level allocation, refcount, and panic entrypoints.

#[unsafe(no_mangle)]
pub extern "C" fn lean_alloc_memory(sz: usize) -> *mut c_void {
    raw_alloc(sz.max(8)).cast()
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_inc_heartbeat() {
    crate::obj::count_object();
}

fn internal_panic(msg: &str) -> ! {
    eprintln!("INTERNAL PANIC: {msg}");
    leap_sys::process::exit_now(1)
}

/// Convert a C-ABI object word back to an `O` pointer.
#[inline(always)]
fn word_to_o(w: u64) -> O {
    w as usize as *mut Header
}

/// Safe conversion helper for `capi_unsafe!`: `lean_obj_arg` -> owned [`Obj<T>`].
#[inline(always)]
unsafe fn own<T>(o: O) -> Obj<T> {
    unsafe { Obj::from_word(o as u64).cast() }
}
/// Safe conversion helper for `capi_unsafe!`: `b_lean_obj_arg` -> borrowed [`Ref<T>`].
#[inline(always)]
unsafe fn bor<'a, T>(o: O) -> Ref<'a, T> {
    unsafe { Ref::from_word(o as u64).cast() }
}
/// Optional borrowed object (`NULL` or scalar `Option.none` -> `None`).
#[inline(always)]
unsafe fn opt_bor<'a>(o: O) -> Option<Ref<'a>> {
    if o.is_null() || is_scalar(o) { None } else { Some(unsafe { Ref::from_word(o as u64) }) }
}
/// NUL-terminated C string bytes.
#[inline(always)]
unsafe fn cbytes<'a>(s: *const c_char) -> &'a [u8] {
    unsafe { CStr::from_ptr(s) }.to_bytes()
}
/// Sized C byte buffer.
#[inline(always)]
unsafe fn slice_bytes<'a>(s: *const c_char, n: usize) -> &'a [u8] {
    if n == 0 { &[] } else { unsafe { std::slice::from_raw_parts(s as *const u8, n) } }
}
/// Parse a NUL-terminated decimal C string into a [`BigInt`].
unsafe fn parse_decimal(s: *const c_char) -> BigInt {
    let s = unsafe { CStr::from_ptr(s) }.to_str().expect("a decimal numeral");
    s.parse().unwrap_or_else(|_| panic!("not a decimal numeral: {s}"))
}

// Declarative C-ABI export macros (each generates `#[unsafe(no_mangle)] pub [unsafe] extern "C" fn`).

macro_rules! capi_safe {
    ($( $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($($arg: $ty),*) -> $ret { $body }
        )*
    };
}

macro_rules! capi_unsafe {
    ($( $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg: $ty),*) -> $ret {
                unsafe { $body }
            }
        )*
    };
}

/// Guard releasing `OnceCell::lock` on drop (including unwind if `init` panics).
struct OnceUnlock<'a>(&'a AtomicI32);
impl Drop for OnceUnlock<'_> {
    fn drop(&mut self) {
        self.0.store(0, Ordering::Release);
    }
}

macro_rules! capi_once_cold {
    ($( $name:ident ( $ty:ty, $persist:expr ) );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(loc: *mut $ty, tok: *mut OnceCell, init: extern "C" fn() -> $ty) -> $ty {
                // SAFETY: `loc` and `tok` point to valid static storage matching `lean_once_cell_t`.
                unsafe {
                    let cell = &*tok;
                    if cell.state.load(Ordering::Acquire) == 1 {
                        return *loc;
                    }
                    while cell.lock.compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
                        std::thread::yield_now();
                    }
                    let _guard = OnceUnlock(&cell.lock);
                    if cell.state.load(Ordering::Acquire) == 1 {
                        return *loc;
                    }
                    let val = init();
                    $persist(val);
                    *loc = val;
                    cell.state.store(1, Ordering::Release);
                    val
                }
            }
        )*
    };
}

macro_rules! lean_apply_fns {
    ($( $name:ident ( $($arg:ident),+ ) );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(f: O, $($arg: O),+) -> O {
                word_to_o(unsafe { dispatch(HostReq::Apply(f, &[$($arg),+])) })
            }
        )*
    };
}

// --- Declarative `lean.h` export tables ---

capi_safe! {
    // Internal panics
    lean_internal_panic_out_of_memory() -> ! => internal_panic("out of memory");
    lean_internal_panic_unreachable() -> ! => internal_panic("unreachable code has been reached");
    lean_internal_panic_rc_overflow() -> ! => internal_panic("reference counter overflowed");
    lean_internal_panic_overflow() -> ! => internal_panic("integer overflow in runtime computation");
    // Panic flags & task cancel check
    lean_set_exit_on_panic(flag: bool) -> () => imp::set_exit_on_panic(flag);
    lean_set_panic_messages(flag: bool) -> () => imp::set_panic_messages(flag);
    lean_io_check_canceled_core() -> bool => try_dispatch_op(RtOp::IoCheckCanceled).is_some_and(|w| w != 0);
    // Pure scalar -> scalar
    lean_float_isnan(a: f64) -> u8 => imp::float_isnan(a);
    lean_float_isfinite(a: f64) -> u8 => imp::float_isfinite(a);
    lean_float_isinf(a: f64) -> u8 => imp::float_isinf(a);
    lean_float_to_bits(a: f64) -> u64 => imp::float_to_bits(a);
    lean_float_of_bits(u: u64) -> f64 => imp::float_of_bits(u);
    lean_float32_isnan(a: f32) -> u8 => imp::float32_isnan(a);
    lean_float32_isfinite(a: f32) -> u8 => imp::float32_isfinite(a);
    lean_float32_isinf(a: f32) -> u8 => imp::float32_isinf(a);
    lean_float32_to_bits(a: f32) -> u32 => imp::float32_to_bits(a);
    lean_float32_of_bits(u: u32) -> f32 => imp::float32_of_bits(u);
    // Pure scalar -> lean_obj_res
    lean_big_usize_to_nat(n: usize) -> O => imp::big_usize_to_nat(n).into_raw();
    lean_big_uint64_to_nat(n: u64) -> O => imp::big_uint64_to_nat(n).into_raw();
    lean_big_int_to_int(n: i32) -> O => imp::big_int_to_int(n).into_raw();
    lean_big_size_t_to_int(n: usize) -> O => imp::big_size_t_to_int(n).into_raw();
    lean_big_int64_to_int(n: i64) -> O => imp::big_int64_to_int(n).into_raw();
    lean_nat_overflow_mul(a1: usize, a2: usize) -> O => imp::nat_overflow_mul(a1, a2).into_raw();
    lean_string_of_usize(n: usize) -> O => imp::string_of_usize(n).into_raw();
    lean_string_utf8_next_fast_cold(i: usize, c: u8) -> O => imp::string_utf8_next_fast_cold(i, c).into_raw();
    lean_float_to_string(a: f64) -> O => imp::float_to_string(a).into_raw();
    lean_float_frexp(a: f64) -> O => imp::float_frexp(a).into_raw();
    lean_float32_to_string(a: f32) -> O => imp::float32_to_string(a).into_raw();
    lean_float32_frexp(a: f32) -> O => imp::float32_frexp(a).into_raw();
}

capi_unsafe! {
    // Low-level memory, refcount, assertions, panics
    lean_dealloc(o: *mut c_void, sz: usize) -> () => if !o.is_null() { raw_free(o.cast(), sz.max(8), None); };
    lean_alloc_object(sz: usize) -> O => {
        let sz = sz.next_multiple_of(8);
        let o = raw_alloc(sz);
        (*o).cs_sz = std::sync::atomic::AtomicU16::new(u16::try_from(sz).unwrap_or(0));
        o
    };
    lean_alloc_small_object_core(sz: u32) -> O => { crate::obj::count_object(); lean_alloc_object(sz as usize) };
    lean_free_object(o: O) -> () => free_cell(o);
    lean_dec_ref_cold(o: O) -> () => drop(own::<Any>(o));
    lean_inc_ref_huge_n(o: O, n: usize) -> () => {
        let count = bor::<Any>(o).ref_count().unsigned_abs() as u64;
        match u32::try_from(n) {
            Ok(n) if count + n as u64 <= i32::MAX as u64 => inc_n(o, n),
            _ => lean_internal_panic_rc_overflow(),
        }
    };
    lean_internal_panic(msg: *const c_char) -> ! => internal_panic(&CStr::from_ptr(msg).to_string_lossy());
    lean_panic(msg: *const c_char, force_stderr: bool) -> () => imp::panic_msg(&CStr::from_ptr(msg).to_string_lossy(), force_stderr);
    lean_notify_assert(file: *const c_char, line: i32, condition: *const c_char) -> () => {
        panic!("{}:{line}: assertion violation: {}", CStr::from_ptr(file).to_string_lossy(), CStr::from_ptr(condition).to_string_lossy());
    };
    lean_array_get_panic(d: O) -> O => imp::array_get_panic(own(d)).into_raw();
    lean_array_set_panic(a: O, v: O) -> O => imp::array_set_panic(own(a), own(v)).into_raw();
    lean_panic_fn(default_val: O, msg: O) -> O => imp::panic_fn(own(default_val), own(msg)).into_raw();
    lean_panic_fn_borrowed(default_val: O, msg: O) -> O => imp::panic_fn_borrowed(bor(default_val), own(msg)).into_raw();
    // Object marking, metadata, Name
    lean_mark_mt(o: O) -> () => imp::mark_mt(bor(o));
    lean_mark_persistent(o: O) -> () => imp::mark_persistent(bor(o));
    lean_object_byte_size(o: O) -> usize => imp::object_byte_size(bor(o));
    lean_object_data_byte_size(o: O) -> usize => imp::object_data_byte_size(bor(o));
    lean_name_eq(n1: O, n2: O) -> u8 => imp::name_eq(bor(n1), bor(n2));
    // Arrays, ScalarArrays, ByteArrays, FloatArrays
    lean_array_push(a: O, v: O) -> O => imp::array_push(own(a), own(v)).into_raw();
    lean_array_mk(l: O) -> O => imp::array_mk(own(l)).into_raw();
    lean_array_to_list(a: O) -> O => imp::array_to_list(own(a)).into_raw();
    lean_mk_array(n: O, v: O) -> O => imp::mk_array(own(n), own(v)).into_raw();
    lean_copy_expand_array(a: O, expand: bool) -> O => imp::copy_expand_array(own(a), expand).into_raw();
    lean_copy_expand_array_nonlinear(a: O, expand: bool) -> O => imp::copy_expand_array_nonlinear(own(a), expand).into_raw();
    lean_copy_sarray(a: O, cap: usize) -> O => imp::copy_sarray(own(a), cap).into_raw();
    lean_copy_sarray_nonlinear(a: O, cap: usize) -> O => imp::copy_sarray_nonlinear(own(a), cap).into_raw();
    lean_sarray_eq_cold(a1: O, a2: O) -> u8 => imp::sarray_eq_cold(bor(a1), bor(a2));
    lean_byte_array_mk(a: O) -> O => imp::byte_array_mk(own(a)).into_raw();
    lean_byte_array_data(a: O) -> O => imp::byte_array_data(own(a)).into_raw();
    lean_byte_array_push(a: O, b: u8) -> O => imp::byte_array_push(own(a), b).into_raw();
    lean_byte_array_lt(a: O, b: O) -> u8 => imp::byte_array_lt(bor(a), bor(b));
    lean_byte_array_compare(a: O, b: O) -> u8 => imp::byte_array_compare(bor(a), bor(b));
    lean_byte_array_hash(a: O) -> u64 => imp::byte_array_hash(bor(a));
    lean_float_array_mk(a: O) -> O => imp::float_array_mk(own(a)).into_raw();
    lean_float_array_data(a: O) -> O => imp::float_array_data(own(a)).into_raw();
    lean_float_array_push(a: O, d: f64) -> O => imp::float_array_push(own(a), d).into_raw();
    // Strings & Slices
    lean_mk_string(s: *const c_char) -> O => string::mk_string_from_bytes(cbytes(s));
    lean_mk_string_from_bytes(s: *const c_char, n: usize) -> O => string::mk_string_from_bytes(slice_bytes(s, n));
    lean_mk_string_from_bytes_unchecked(s: *const c_char, sz: usize) -> O => imp::mk_string_from_bytes_unchecked(slice_bytes(s, sz)).into_raw();
    lean_mk_string_unchecked(s: *const c_char, sz: usize, len: usize) -> O => imp::mk_string_unchecked(slice_bytes(s, sz), len).into_raw();
    lean_mk_ascii_string_unchecked(s: *const c_char) -> O => imp::mk_ascii_string_unchecked(cbytes(s)).into_raw();
    lean_utf8_n_strlen(s: *const c_char, n: usize) -> usize => imp::utf8_n_strlen(slice_bytes(s, n));
    lean_copy_string(s: O, cap: usize) -> O => imp::copy_string(own(s), cap).into_raw();
    lean_copy_string_nonlinear(s: O, cap: usize) -> O => imp::copy_string_nonlinear(own(s), cap).into_raw();
    lean_string_append(s: O, t: O) -> O => imp::string_append(own(s), bor(t)).into_raw();
    lean_string_push_cold(s: O, c: u32) -> O => imp::string_push_cold(own(s), c).into_raw();
    lean_string_mk(cs: O) -> O => imp::string_mk(own(cs)).into_raw();
    lean_string_utf8_get(s: O, i: O) -> u32 => imp::string_utf8_get(bor(s), bor(i));
    lean_string_utf8_get_fast_cold(s: *const c_char, i: usize, size: usize, c: u8) -> u32 => imp::string_utf8_get_fast_cold(slice_bytes(s, size), i, c);
    lean_string_utf8_next(s: O, i: O) -> O => imp::string_utf8_next(bor(s), bor(i)).into_raw();
    lean_string_utf8_prev(s: O, i: O) -> O => imp::string_utf8_prev(bor(s), bor(i)).into_raw();
    lean_string_utf8_set(s: O, i: O, c: u32) -> O => imp::string_utf8_set(own(s), bor(i), c).into_raw();
    lean_string_utf8_extract(s: O, b: O, e: O) -> O => imp::string_utf8_extract(bor(s), bor(b), bor(e)).into_raw();
    lean_string_eq_cold(s1: O, s2: O) -> u8 => imp::string_eq_cold(bor(s1), bor(s2));
    lean_string_lt(s1: O, s2: O) -> u8 => imp::string_lt(bor(s1), bor(s2));
    lean_string_compare(s1: O, s2: O) -> u8 => imp::string_compare(bor(s1), bor(s2));
    lean_string_hash(s: O) -> u64 => imp::string_hash(bor(s));
    lean_string_memcmp(x: O, y: O, l: O, r: O, n: O) -> u8 => imp::string_memcmp(bor(x), bor(y), bor(l), bor(r), bor(n));
    lean_string_memcmp_lt(x: O, y: O, l: O, r: O, n: O) -> u8 => imp::string_memcmp_lt(bor(x), bor(y), bor(l), bor(r), bor(n));
    lean_string_memcmp_compare(x: O, y: O, l: O, r: O, n: O) -> u8 => imp::string_memcmp_compare(bor(x), bor(y), bor(l), bor(r), bor(n));
    lean_slice_hash(s: O) -> u64 => imp::slice_hash(bor(s));
    // Nat
    lean_cstr_to_nat(s: *const c_char) -> O => num::mk_nat(parse_decimal(s));
    lean_nat_big_succ(a: O) -> O => imp::nat_big_succ(bor(a)).into_raw();
    lean_nat_big_add(a: O, b: O) -> O => imp::nat_big_add(bor(a), bor(b)).into_raw();
    lean_nat_big_sub(a: O, b: O) -> O => imp::nat_big_sub(bor(a), bor(b)).into_raw();
    lean_nat_big_mul(a: O, b: O) -> O => imp::nat_big_mul(bor(a), bor(b)).into_raw();
    lean_nat_big_div(a: O, b: O) -> O => imp::nat_big_div(bor(a), bor(b)).into_raw();
    lean_nat_big_div_exact(a: O, b: O) -> O => imp::nat_big_div_exact(bor(a), bor(b)).into_raw();
    lean_nat_big_mod(a: O, b: O) -> O => imp::nat_big_mod(bor(a), bor(b)).into_raw();
    lean_nat_big_eq(a: O, b: O) -> u8 => imp::nat_big_eq(bor(a), bor(b));
    lean_nat_big_le(a: O, b: O) -> u8 => imp::nat_big_le(bor(a), bor(b));
    lean_nat_big_lt(a: O, b: O) -> u8 => imp::nat_big_lt(bor(a), bor(b));
    lean_nat_big_land(a: O, b: O) -> O => imp::nat_big_land(bor(a), bor(b)).into_raw();
    lean_nat_big_lor(a: O, b: O) -> O => imp::nat_big_lor(bor(a), bor(b)).into_raw();
    lean_nat_big_xor(a: O, b: O) -> O => imp::nat_big_xor(bor(a), bor(b)).into_raw();
    lean_nat_big_shiftl(a: O, b: O) -> O => imp::nat_big_shiftl(bor(a), bor(b)).into_raw();
    lean_nat_big_shiftr(a: O, b: O) -> O => imp::nat_big_shiftr(bor(a), bor(b)).into_raw();
    lean_nat_gcd(a: O, b: O) -> O => imp::nat_gcd(bor(a), bor(b)).into_raw();
    lean_nat_extended_gcd(a: O, b: O) -> O => imp::nat_extended_gcd(bor(a), bor(b)).into_raw();
    lean_nat_log2(a: O) -> O => imp::nat_log2(bor(a)).into_raw();
    lean_nat_pow(a: O, b: O) -> O => imp::nat_pow(bor(a), bor(b)).into_raw();
    lean_nat_powmod(b: O, e: O, m: O) -> O => imp::nat_powmod(bor(b), bor(e), bor(m)).into_raw();
    lean_nat_trailing_zeros(a: O) -> O => imp::nat_trailing_zeros(bor(a)).into_raw();
    lean_nat_size_in_bytes(a: O) -> usize => imp::nat_size_in_bytes(bor(a));
    lean_nat_big_hash(a: O) -> u64 => imp::nat_big_hash(bor(a));
    lean_usize_of_big_nat(o: O) -> usize => imp::usize_of_big_nat(bor(o));
    lean_uint64_of_big_nat(o: O) -> u64 => imp::uint64_of_big_nat(bor(o));
    lean_uint32_of_big_nat(o: O) -> u32 => imp::uint32_of_big_nat(bor(o));
    lean_uint16_of_big_nat(o: O) -> u16 => imp::uint16_of_big_nat(bor(o));
    lean_uint8_of_big_nat(o: O) -> u8 => imp::uint8_of_big_nat(bor(o));
    // Int
    lean_cstr_to_int(s: *const c_char) -> O => num::mk_int(parse_decimal(s));
    lean_int_big_neg(a: O) -> O => imp::int_big_neg(bor(a)).into_raw();
    lean_int_big_add(a: O, b: O) -> O => imp::int_big_add(bor(a), bor(b)).into_raw();
    lean_int_big_sub(a: O, b: O) -> O => imp::int_big_sub(bor(a), bor(b)).into_raw();
    lean_int_big_mul(a: O, b: O) -> O => imp::int_big_mul(bor(a), bor(b)).into_raw();
    lean_int_big_div(a: O, b: O) -> O => imp::int_big_div(bor(a), bor(b)).into_raw();
    lean_int_big_div_exact(a: O, b: O) -> O => imp::int_big_div_exact(bor(a), bor(b)).into_raw();
    lean_int_big_mod(a: O, b: O) -> O => imp::int_big_mod(bor(a), bor(b)).into_raw();
    lean_int_big_ediv(a: O, b: O) -> O => imp::int_big_ediv(bor(a), bor(b)).into_raw();
    lean_int_big_emod(a: O, b: O) -> O => imp::int_big_emod(bor(a), bor(b)).into_raw();
    lean_int_big_eq(a: O, b: O) -> u8 => imp::int_big_eq(bor(a), bor(b));
    lean_int_big_le(a: O, b: O) -> u8 => imp::int_big_le(bor(a), bor(b));
    lean_int_big_lt(a: O, b: O) -> u8 => imp::int_big_lt(bor(a), bor(b));
    lean_int_big_nonneg(a: O) -> u8 => imp::int_big_nonneg(bor(a));
    lean_int_trailing_zeros(a: O) -> O => imp::int_trailing_zeros(bor(a)).into_raw();
    lean_big_int_to_nat(a: O) -> O => imp::big_int_to_nat(own(a)).into_raw();
    lean_int8_of_big_int(a: O) -> i8 => imp::int8_of_big_int(bor(a));
    lean_int16_of_big_int(a: O) -> i16 => imp::int16_of_big_int(bor(a));
    lean_int32_of_big_int(a: O) -> i32 => imp::int32_of_big_int(bor(a));
    lean_int64_of_big_int(a: O) -> i64 => imp::int64_of_big_int(bor(a));
    lean_isize_of_big_int(a: O) -> isize => imp::isize_of_big_int(bor(a));
    // Float scaleb
    lean_float_scaleb(a: f64, b: O) -> f64 => imp::float_scaleb(a, bor(b));
    lean_float32_scaleb(a: f32, b: O) -> f32 => imp::float32_scaleb(a, bor(b));
    // IO Errors
    lean_decode_io_error(errnum: c_int, fname: O) -> O => imp::decode_io_error(errnum, opt_bor(fname)).into_raw();
    lean_decode_uv_error(errnum: c_int, fname: O) -> O => imp::decode_uv_error(errnum, opt_bor(fname)).into_raw();
    lean_mk_io_error_eof(u: O) -> O => imp::mk_io_error_eof(own(u)).into_raw();
    lean_mk_io_user_error(msg: O) -> O => imp::mk_io_user_error(own(msg)).into_raw();
    lean_mk_io_error_other_error(code: u32, d: O) -> O => imp::mk_io_error_code(1, code, own(d)).into_raw();
    lean_mk_io_error_resource_busy(code: u32, d: O) -> O => imp::mk_io_error_code(2, code, own(d)).into_raw();
    lean_mk_io_error_resource_vanished(code: u32, d: O) -> O => imp::mk_io_error_code(3, code, own(d)).into_raw();
    lean_mk_io_error_unsupported_operation(code: u32, d: O) -> O => imp::mk_io_error_code(4, code, own(d)).into_raw();
    lean_mk_io_error_hardware_fault(code: u32, d: O) -> O => imp::mk_io_error_code(5, code, own(d)).into_raw();
    lean_mk_io_error_unsatisfied_constraints(code: u32, d: O) -> O => imp::mk_io_error_code(6, code, own(d)).into_raw();
    lean_mk_io_error_illegal_operation(code: u32, d: O) -> O => imp::mk_io_error_code(7, code, own(d)).into_raw();
    lean_mk_io_error_protocol_error(code: u32, d: O) -> O => imp::mk_io_error_code(8, code, own(d)).into_raw();
    lean_mk_io_error_time_expired(code: u32, d: O) -> O => imp::mk_io_error_code(9, code, own(d)).into_raw();
    lean_mk_io_error_already_exists(code: u32, d: O) -> O => imp::mk_io_error_opt_none(0, code, own(d)).into_raw();
    lean_mk_io_error_invalid_argument(code: u32, d: O) -> O => imp::mk_io_error_opt_none(12, code, own(d)).into_raw();
    lean_mk_io_error_permission_denied(code: u32, d: O) -> O => imp::mk_io_error_opt_none(13, code, own(d)).into_raw();
    lean_mk_io_error_resource_exhausted(code: u32, d: O) -> O => imp::mk_io_error_opt_none(14, code, own(d)).into_raw();
    lean_mk_io_error_inappropriate_type(code: u32, d: O) -> O => imp::mk_io_error_opt_none(15, code, own(d)).into_raw();
    lean_mk_io_error_no_such_thing(code: u32, d: O) -> O => imp::mk_io_error_opt_none(16, code, own(d)).into_raw();
    lean_mk_io_error_already_exists_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(0, own(f), code, own(d)).into_raw();
    lean_mk_io_error_invalid_argument_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(12, own(f), code, own(d)).into_raw();
    lean_mk_io_error_permission_denied_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(13, own(f), code, own(d)).into_raw();
    lean_mk_io_error_resource_exhausted_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(14, own(f), code, own(d)).into_raw();
    lean_mk_io_error_inappropriate_type_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(15, own(f), code, own(d)).into_raw();
    lean_mk_io_error_no_such_thing_file(f: O, code: u32, d: O) -> O => imp::mk_io_error_opt_file(16, own(f), code, own(d)).into_raw();
    lean_mk_io_error_interrupted(f: O, code: u32, d: O) -> O => imp::mk_io_error_file(10, own(f), code, own(d)).into_raw();
    lean_mk_io_error_no_file_or_directory(f: O, code: u32, d: O) -> O => imp::mk_io_error_file(11, own(f), code, own(d)).into_raw();
    // Runtime-dependent (thunks, tasks, ST.Ref, dbg_*, io_result_show_error, apply_n/m, leap_call_export)
    leap_call_export(name: *const u8, args: *const u64, n: u32) -> u64 => {
        dispatch(HostReq::Export(name, if n == 0 { &[] } else { std::slice::from_raw_parts(args, n as usize) }))
    };
    lean_apply_n(f: O, n: u32, args: *const O) -> O => {
        word_to_o(dispatch(HostReq::Apply(f, if n == 0 { &[] } else { std::slice::from_raw_parts(args, n as usize) })))
    };
    lean_apply_m(f: O, n: u32, args: *const O) -> O => lean_apply_n(f, n, args);
    lean_thunk_get_core(t: O) -> O => word_to_o(dispatch_op(RtOp::ThunkGet(bor(t))));
    lean_task_pure(a: O) -> O => {
        let v = own(a);
        if try_current().is_some() { word_to_o(dispatch_op(RtOp::TaskPure(v))) } else { imp::task_pure_standalone(v).into_raw() }
    };
    lean_task_spawn_core(c: O, prio: u32, _keep_alive: bool) -> O => word_to_o(dispatch_op(RtOp::TaskSpawn { c: own(c), prio }));
    lean_task_map_core(f: O, t: O, prio: u32, sync: bool, _keep_alive: bool) -> O => {
        word_to_o(dispatch_op(RtOp::TaskMap { f: own(f), t: own(t), prio, sync }))
    };
    lean_task_bind_core(x: O, f: O, prio: u32, sync: bool, _keep_alive: bool) -> O => {
        word_to_o(dispatch_op(RtOp::TaskBind { x: own(x), f: own(f), prio, sync }))
    };
    lean_task_get(t: O) -> O => {
        let r = bor::<Any>(t);
        if try_current().is_some() {
            word_to_o(dispatch_op(RtOp::TaskGet(r)))
        } else {
            match crate::tasks::try_result(r) {
                Ok(Some(v)) => word_to_o(v.addr() as u64),
                Err(trap) => internal_panic(&trap.0),
                Ok(None) => internal_panic("lean_task_get on a pending task outside a Lean runtime"),
            }
        }
    };
    lean_io_cancel_core(t: O) -> () => { let _ = dispatch_op(RtOp::IoCancel(bor(t))); };
    lean_io_get_task_state_core(t: O) -> u8 => {
        let r = bor::<Any>(t);
        if try_current().is_some() {
            dispatch_op(RtOp::IoGetTaskState(r)) as u8
        } else {
            match crate::tasks::try_result(r) {
                Ok(Some(_)) => 2,
                Err(trap) => internal_panic(&trap.0),
                Ok(None) => internal_panic("lean_io_get_task_state_core on a pending task outside a Lean runtime"),
            }
        }
    };
    lean_io_wait_any_core(task_list: O) -> O => word_to_o(dispatch_op(RtOp::IoWaitAny(bor(task_list))));
    lean_dbg_trace(s: O, f: O) -> O => word_to_o(dispatch_op(RtOp::DbgTrace { msg: own(s), f: own(f) }));
    lean_dbg_sleep(ms: u32, f: O) -> O => word_to_o(dispatch_op(RtOp::DbgSleep { ms, f: own(f) }));
    lean_dbg_trace_if_shared(s: O, a: O) -> O => {
        let (s, a) = (bor(s), own(a));
        if try_current().is_some() { word_to_o(dispatch_op(RtOp::DbgTraceIfShared { s, a })) } else { imp::dbg_trace_if_shared_standalone(s, a).into_raw() }
    };
    lean_st_mk_ref(v: O) -> O => {
        let v = own(v);
        if try_current().is_some() { word_to_o(dispatch_op(RtOp::StMkRef(v))) } else { imp::st_mk_ref_standalone(v).into_raw() }
    };
    lean_st_ref_get(r: O) -> O => {
        let r = bor(r);
        try_dispatch_op(RtOp::StRefGet(r)).map_or_else(|| imp::st_ref_get_standalone(r).into_raw(), word_to_o)
    };
    lean_st_ref_put(r: O, v: O) -> O => {
        let (r, v) = (bor(r), own(v));
        if try_current().is_some() { word_to_o(dispatch_op(RtOp::StRefPut { r, v })) } else { imp::st_ref_put_standalone(r, v).into_raw() }
    };
    lean_st_ref_take(r: O) -> O => {
        let r = bor(r);
        try_dispatch_op(RtOp::StRefTake(r)).map_or_else(|| imp::st_ref_take_standalone(r).into_raw(), word_to_o)
    };
    lean_st_ref_swap(r: O, v: O) -> O => {
        let (r, v) = (bor(r), own(v));
        if try_current().is_some() { word_to_o(dispatch_op(RtOp::StRefSwap { r, v })) } else { imp::st_ref_swap_standalone(r, v).into_raw() }
    };
    lean_io_result_show_error(r: O) -> () => {
        let r = bor(r);
        if try_dispatch_op(RtOp::IoResultShowError(r)).is_none() { imp::io_result_show_error_standalone(r); }
    };
}

#[inline(always)]
fn no_persist<T>(_: T) {}

capi_once_cold! {
    lean_obj_once_cold(O, mark_persistent);
    lean_uint8_once_cold(u8, no_persist);
    lean_uint16_once_cold(u16, no_persist);
    lean_uint32_once_cold(u32, no_persist);
    lean_uint64_once_cold(u64, no_persist);
    lean_usize_once_cold(usize, no_persist);
    lean_float32_once_cold(f32, no_persist);
    lean_float_once_cold(f64, no_persist);
}

lean_apply_fns! {
    lean_apply_1(a1);
    lean_apply_2(a1, a2);
    lean_apply_3(a1, a2, a3);
    lean_apply_4(a1, a2, a3, a4);
    lean_apply_5(a1, a2, a3, a4, a5);
    lean_apply_6(a1, a2, a3, a4, a5, a6);
    lean_apply_7(a1, a2, a3, a4, a5, a6, a7);
    lean_apply_8(a1, a2, a3, a4, a5, a6, a7, a8);
    lean_apply_9(a1, a2, a3, a4, a5, a6, a7, a8, a9);
    lean_apply_10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
    lean_apply_11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
    lean_apply_12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
    lean_apply_13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
    lean_apply_14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
    lean_apply_15(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15);
    lean_apply_16(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16);
}

// Runtime callbacks from C into the active `Rt<H>`.

/// Requests that C code sends back to the active [`crate::interp::Rt`].
pub(crate) enum HostReq<'a> {
    Apply(O, &'a [O]),
    Export(*const u8, &'a [u64]),
    Op(RtOp<'a>),
}

type HostDispatch = unsafe fn(*mut (), HostReq<'_>) -> crate::interp::R<u64>;

/// The runtime that called the C code running on this thread, for Lean callbacks (`lean_apply_*`, `@[export]`, tasks,
/// thunks, `ST.Ref`, `dbg_*`) and the first trap they raised.
pub struct Current {
    previous: Option<(*mut (), HostDispatch)>,
    previous_trapped: Option<crate::interp::Trap>,
}

/// Per-fiber C ABI callback state (`CURRENT` and `TRAPPED`), swapped with the thread-locals across [`crate::tasks`]
/// fiber switches so concurrent C calls on different fibers stay isolated.
#[derive(Default)]
pub(crate) struct FiberState {
    current: Option<(*mut (), HostDispatch)>,
    trapped: Option<crate::interp::Trap>,
}
thread_local! {
    static CURRENT: std::cell::Cell<Option<(*mut (), HostDispatch)>> = const { std::cell::Cell::new(None) };
    static TRAPPED: std::cell::RefCell<Option<crate::interp::Trap>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn swap_fiber_state(slot: &mut FiberState) {
    slot.current = CURRENT.with(|c| c.replace(slot.current));
    TRAPPED.with(|t| std::mem::swap(&mut *t.borrow_mut(), &mut slot.trapped));
}

impl Current {
    pub(crate) fn enter(rt: *mut (), dispatch: HostDispatch) -> Current {
        Current {
            previous: CURRENT.with(|c| c.replace(Some((rt, dispatch)))),
            previous_trapped: TRAPPED.with(|t| t.borrow_mut().take()),
        }
    }
    /// End the call into C: its trap, if Lean code it ran raised one.
    pub fn leave(self) -> crate::interp::R<()> {
        CURRENT.with(|c| c.set(self.previous));
        let cur = TRAPPED.with(|t| std::mem::replace(&mut *t.borrow_mut(), self.previous_trapped));
        match cur {
            Some(t) => Err(t),
            None => Ok(()),
        }
    }
}

fn ran_word(r: crate::interp::R<u64>) -> u64 {
    r.unwrap_or_else(|t| {
        TRAPPED.with(|cell| { cell.borrow_mut().get_or_insert(t); });
        bx(0) as u64
    })
}

fn try_current() -> Option<(*mut (), HostDispatch)> {
    CURRENT.with(|c| c.get())
}

fn current() -> (*mut (), HostDispatch) {
    try_current().expect("C code ran Lean code outside a Lean runtime's call into C")
}

#[cfg(test)]
pub(crate) fn test_run_callback(f: impl FnOnce(*mut ()) -> crate::interp::R<u64>) -> u64 {
    let (rt, _) = current();
    ran_word(f(rt))
}

unsafe fn dispatch(req: HostReq<'_>) -> u64 {
    let (rt, f) = current();
    ran_word(unsafe { f(rt, req) })
}

fn dispatch_op(op: RtOp<'_>) -> u64 {
    let (rt, f) = current();
    // SAFETY: `rt` is the active `Rt<H>` entered via `Current::enter` on this thread; `RtOp` carries only typed `Obj`/`Ref`.
    ran_word(unsafe { f(rt, HostReq::Op(op)) })
}

fn try_dispatch_op(op: RtOp<'_>) -> Option<u64> {
    let (rt, f) = try_current()?;
    // SAFETY: `rt` is the active `Rt<H>` entered via `Current::enter` on this thread; `RtOp` carries only typed `Obj`/`Ref`.
    Some(ran_word(unsafe { f(rt, HostReq::Op(op)) }))
}

// Dynamic loading and C foreign call trampoline.

fn dlerror_string() -> String {
    // SAFETY: `dlerror` returns null or a NUL-terminated error string from the last dynamic-linker call.
    unsafe {
        let e = libc::dlerror();
        if e.is_null() { String::new() } else { CStr::from_ptr(e).to_string_lossy().into_owned() }
    }
}

/// A loaded shared library, closed when dropped (`Lean.Dynlib`).
pub struct Dynlib(*mut c_void);

impl Dynlib {
    fn open_path(path: &std::path::Path, flags: libc::c_int) -> Result<Self, String> {
        let p = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        // SAFETY: `p` is a NUL-terminated path.
        let h = unsafe { libc::dlopen(p.as_ptr(), flags) };
        if h.is_null() { Err(format!("loading {}: {}", path.display(), dlerror_string())) } else { Ok(Self(h)) }
    }

    pub fn load(path: &str) -> Result<Self, String> {
        Self::open_path(std::path::Path::new(path), libc::RTLD_LAZY | libc::RTLD_GLOBAL)
    }

    pub fn get(&self, name: &str) -> Option<DynlibSymbol> {
        let n = std::ffi::CString::new(name).unwrap_or_default();
        // SAFETY: `self.0` is an open library handle and `n` is NUL-terminated; `dlerror` distinguishes missing from null.
        unsafe {
            libc::dlerror();
            let sym = libc::dlsym(self.0, n.as_ptr());
            if !libc::dlerror().is_null() { None } else { Some(DynlibSymbol(sym)) }
        }
    }

    /// Address of symbol `name` of this library or one that it needs, without consulting global process symbols.
    pub fn symbol_addr(&self, name: &str) -> Option<usize> {
        self.get(name).map(|s| s.0 as usize).filter(|&address| address != 0)
    }

    /// As [`Dynlib::symbol_addr`], of this library alone, which was loaded from `file`.
    pub fn own_symbol_addr(&self, name: &str, file: &std::path::Path) -> Option<usize> {
        let address = self.symbol_addr(name)?;
        let (_, object) = object_of(address)?;
        (std::fs::canonicalize(object).ok()? == std::fs::canonicalize(file).ok()?).then_some(address)
    }
}

impl Drop for Dynlib {
    fn drop(&mut self) {
        // SAFETY: `self.0` came from `dlopen` and is closed once.
        unsafe { libc::dlclose(self.0) };
    }
}

/// A symbol's address in a loaded library (`Lean.Dynlib.Symbol`).
pub struct DynlibSymbol(#[allow(dead_code)] *mut c_void);

/// Load the C definitions of `@[export]` declarations at `lib` (`lean_native::build_exports`), returning the library
/// handle for per-module symbol lookup.
pub fn load_exports_handle(lib: &std::path::Path, global: bool) -> Result<Dynlib, String> {
    let flags = libc::RTLD_NOW | if global { libc::RTLD_GLOBAL } else { libc::RTLD_LOCAL };
    Dynlib::open_path(lib, flags)
}

/// Load a shared library with global lazy symbol binding (`RTLD_LAZY | RTLD_GLOBAL`), for as long as the process runs.
pub fn load_global_lazy(lib: &std::path::Path) -> Result<(), String> {
    Dynlib::open_path(lib, libc::RTLD_LAZY | libc::RTLD_GLOBAL).map(std::mem::forget)
}

/// The loaded objects, by the address each begins at, that came with a project's libraries.
static PROJECT_OBJECTS: std::sync::Mutex<std::collections::BTreeSet<usize>> = std::sync::Mutex::new(std::collections::BTreeSet::new());

/// Load a shared library of a project's as Lean loads it, its symbols global. What it defines, and what the libraries define that come
/// with it, is not the process's own ([`runtime_symbol_address`]).
pub fn load_project_library(lib: &std::path::Path) -> Result<Dynlib, String> {
    let before = loaded_objects();
    let loaded = Dynlib::open_path(lib, libc::RTLD_LAZY | libc::RTLD_GLOBAL)?;
    PROJECT_OBJECTS.lock().expect("the project's objects").extend(loaded_objects().difference(&before));
    Ok(loaded)
}

/// Where each of the process's loaded objects begins.
#[cfg(target_os = "linux")]
fn loaded_objects() -> std::collections::BTreeSet<usize> {
    let maps = std::fs::read_to_string("/proc/self/maps").expect("the process's memory map");
    let (mut files, mut starts) = (std::collections::HashSet::new(), std::collections::BTreeSet::new());
    for line in maps.lines() {
        let mut fields = line.split_ascii_whitespace();
        let (Some(range), Some(file)) = (fields.next(), fields.nth(4)) else { continue };
        if files.insert(file) { starts.extend(range.split('-').next().and_then(|start| usize::from_str_radix(start, 16).ok())); }
    }
    starts
}

/// Where each of the process's loaded objects begins.
#[cfg(target_os = "macos")]
#[allow(deprecated)]
fn loaded_objects() -> std::collections::BTreeSet<usize> {
    // SAFETY: both only read the loader's list of images, and answer null past its end.
    unsafe { (0..libc::_dyld_image_count()).map(|i| libc::_dyld_get_image_header(i) as usize).collect() }
}

/// The loaded object that holds `address`: where it begins, and its file as it was loaded.
fn object_of(address: usize) -> Option<(usize, std::path::PathBuf)> {
    // SAFETY: `dladdr` fills our `Dl_info`, whose file name is NUL-terminated and lasts as long as its object is loaded.
    unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(address as *const c_void, &mut info) == 0 || info.dli_fname.is_null() { return None; }
        Some((info.dli_fbase as usize, <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(CStr::from_ptr(info.dli_fname).to_bytes()).into()))
    }
}

/// Initialize the linked CaDiCaL external class once before any `lean_cadical_*` call.
pub fn ensure_cadical_init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| {
        unsafe extern "C" {
            fn initialize_cadical();
        }
        // SAFETY: `initialize_cadical` is linked from `cadical.cpp.o` and registers one C external class.
        unsafe { initialize_cadical(); }
    });
}

/// Resolve an exported C symbol in this process (initializing CaDiCaL on first `lean_cadical_*` lookup).
pub fn symbol_address(name: &str) -> Option<usize> {
    if name.starts_with("lean_cadical_") {
        ensure_cadical_init();
    }
    std::mem::ManuallyDrop::new(Dynlib(libc::RTLD_DEFAULT)).symbol_addr(name)
}

/// Resolve a C symbol as [`symbol_address`], of the process's own objects alone: none of a project's libraries
/// ([`load_project_library`]).
pub fn runtime_symbol_address(name: &str) -> Option<usize> {
    let address = symbol_address(name)?;
    let (object, _) = object_of(address)?;
    (!PROJECT_OBJECTS.lock().expect("the project's objects").contains(&object)).then_some(address)
}

/// Call the C function at `p` with integer-class arguments `a` (unboxed scalars and object pointers in 64-bit
/// registers and stack slots, as the System V ABI passes them), returning its 64-bit result; none for more than 16.
pub unsafe fn call_c(p: usize, a: &[u64]) -> Option<u64> {
    use std::mem::transmute as t;
    type W = u64;
    unsafe {
        Some(match *a {
            [] => t::<usize, extern "C" fn() -> W>(p)(),
            [a0] => t::<usize, extern "C" fn(W) -> W>(p)(a0),
            [a0, a1] => t::<usize, extern "C" fn(W, W) -> W>(p)(a0, a1),
            [a0, a1, a2] => t::<usize, extern "C" fn(W, W, W) -> W>(p)(a0, a1, a2),
            [a0, a1, a2, a3] => t::<usize, extern "C" fn(W, W, W, W) -> W>(p)(a0, a1, a2, a3),
            [a0, a1, a2, a3, a4] => t::<usize, extern "C" fn(W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4),
            [a0, a1, a2, a3, a4, a5] => t::<usize, extern "C" fn(W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5),
            [a0, a1, a2, a3, a4, a5, a6] => t::<usize, extern "C" fn(W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6),
            [a0, a1, a2, a3, a4, a5, a6, a7] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15),
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe extern "C" fn finalize(_: *mut c_void) {}
    unsafe extern "C" fn foreach(_: *mut c_void, _: O) {}

    #[test]
    fn only_registered_classes_are_c_classes() {
        let class = lean_register_external_class(finalize, foreach);
        let c = Obj::external_word(class as usize, 0);
        assert!(c_class(c.borrow().external_word().unwrap().0).is_some_and(|k| std::ptr::eq(k, class)));
        // A handle's kind word: its kind, owner and store id.
        let handle = Obj::external_word(1 | 3 << 8 | 5 << 32, 0);
        assert!(c_class(handle.borrow().external_word().unwrap().0).is_none());
        let host = Obj::external_word(73, 0);
        assert!(c_class(host.borrow().external_word().unwrap().0).is_none());
    }

    #[test]
    fn string_push_cold_grows_and_copies_shared() {
        unsafe {
            let s = Obj::<crate::view::Str>::string_of("hi");
            let shared = s.clone();
            let s = Obj::from_word(lean_string_push_cold(s.into_raw(), '!' as u32) as u64).cast::<crate::view::Str>();
            let s = Obj::from_word(lean_string_push_cold(s.into_raw(), 'λ' as u32) as u64).cast::<crate::view::Str>();
            assert_eq!(s.borrow().as_str(), "hi!λ");
            assert_eq!(shared.borrow().as_str(), "hi");
        }
    }

    #[test]
    fn task_get_and_state_trap_on_failed_task() {
        struct NoHost;
        impl crate::interp::Host for NoHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut crate::interp::Rt<Self>, _: Ref<'_>) -> crate::interp::R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut crate::interp::Rt<Self>, _: Ref<'a>, _: usize) -> crate::interp::R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> crate::interp::R<u64> { unreachable!() }
        }
        let mut rt = crate::interp::Rt::new(NoHost);
        let failing = crate::tasks::failed_task_for_test(&mut rt, "capi boom");
        let rt_ptr = &mut rt as *mut crate::interp::Rt<NoHost> as *mut ();
        let g1 = Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
        // SAFETY: `failing` is a live failed `Task` object inside an active `Current` runtime.
        let _ = unsafe { lean_task_get(word_to_o(failing.borrow().addr() as u64)) };
        let trap_msg = g1.leave().expect_err("lean_task_get must trap on a failed task");
        assert_eq!(trap_msg.0, "capi boom");
        let g2 = Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
        // SAFETY: same live failed `Task` object.
        let _ = unsafe { lean_io_get_task_state_core(word_to_o(failing.borrow().addr() as u64)) };
        let state_trap = g2.leave().expect_err("lean_io_get_task_state_core must trap on a failed task");
        assert_eq!(state_trap.0, "capi boom");
    }

    #[test]
    fn nested_c_call_scopes_trap_to_outer_call() {
        struct NoHost;
        impl crate::interp::Host for NoHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut crate::interp::Rt<Self>, _: Ref<'_>) -> crate::interp::R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut crate::interp::Rt<Self>, _: Ref<'a>, _: usize) -> crate::interp::R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> crate::interp::R<u64> { unreachable!() }
        }
        let mut rt = crate::interp::Rt::new(NoHost);
        let failing = crate::tasks::failed_task_for_test(&mut rt, "outer boom");
        let rt_ptr = &mut rt as *mut crate::interp::Rt<NoHost> as *mut ();
        let outer = Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
        let _ = dispatch_op(RtOp::TaskGet(failing.borrow()));
        let inner = Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
        assert!(inner.leave().is_ok(), "inner C call must not inherit outer C call's pending trap");
        let trap = outer.leave().expect_err("outer C call must retain its own trap");
        assert_eq!(trap.0, "outer boom");
    }

    #[cfg(not(miri))]
    #[test]
    fn cadical_in_process() {
        ensure_cadical_init();
        unsafe extern "C" {
            fn lean_cadical_signature(u: O) -> O;
            fn lean_cadical_solver_new() -> O;
            fn lean_cadical_solver_add(s: O, lit: u32) -> O;
            fn lean_cadical_solver_clause(s: O, lits: O) -> O;
            fn lean_cadical_solver_set(s: O, opt: O, val: u32) -> u8;
            fn lean_cadical_solver_get(s: O, opt: O) -> u32;
            fn lean_cadical_solver_solve(s: O) -> u8;
            fn lean_cadical_solver_val(s: O, lit: u32) -> u32;
        }
        unsafe {
            let sig = Obj::from_word(lean_cadical_signature(bx(0)) as u64).cast::<crate::view::Str>();
            assert!(sig.borrow().as_str().contains("cadical"), "unexpected CaDiCaL signature: {}", sig.borrow().as_str());

            let sp = lean_cadical_solver_new();
            let opt = Obj::<crate::view::Str>::string_of("quiet").into_raw();
            assert_eq!(lean_cadical_solver_set(sp, opt, 1), 1);
            assert_eq!(lean_cadical_solver_get(sp, opt) as i32, 1);
            drop(Obj::from_word(opt as u64));

            // Clause [1] via `add`, then [-1, 2] via `clause` (Array Int32) -> SAT with x1 = 1, x2 = 2.
            for lit in [1u32, 0] {
                let _ = Obj::from_word(lean_cadical_solver_add(sp, lit) as u64);
            }
            let clause = Obj::<crate::view::Array<Any>>::array_of([Obj::scalar((-1i32) as u32 as usize), Obj::scalar(2)].into_iter()).into_raw();
            let _ = Obj::from_word(lean_cadical_solver_clause(sp, clause) as u64);
            drop(Obj::from_word(clause as u64));

            let status = lean_cadical_solver_solve(sp);
            assert_eq!(status, 0, "expected SolveResult.sat (0), got {status}");
            assert_eq!(lean_cadical_solver_val(sp, 1) as i32, 1);
            assert_eq!(lean_cadical_solver_val(sp, 2) as i32, 2);
            drop(Obj::from_word(sp as u64));
        }
    }
}
