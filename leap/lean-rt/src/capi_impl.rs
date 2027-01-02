//! Safe implementations behind [`crate::capi`]'s `extern "C"` exports (`#![forbid(unsafe_code)]`).
//!
//! Every runtime operation exposed through `lean.h` is implemented here using typed [`Obj`]/[`Ref`] handles and the
//! existing `prims/` and `tasks/` implementations, so `capi.rs` stays a thin, auditable C-ABI ownership bridge.
#![forbid(unsafe_code)]

use crate::containers::{ByteArray, FloatArray, Int};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::{array, io, num, string, sys};
use crate::tasks;
use crate::view::{Array, List, Nat, Str};
use num_bigint::BigInt;

/// Runtime-dependent C ABI operations dispatched to the active [`Rt<H>`] via [`crate::capi::Current`].
pub(crate) enum RtOp<'a> {
    ThunkGet(Ref<'a>),
    TaskPure(Obj),
    TaskSpawn { c: Obj, prio: u32 },
    TaskMap { f: Obj, t: Obj, prio: u32, sync: bool },
    TaskBind { x: Obj, f: Obj, prio: u32, sync: bool },
    TaskGet(Ref<'a>),
    IoCancel(Ref<'a>),
    IoCheckCanceled,
    IoGetTaskState(Ref<'a>),
    IoWaitAny(Ref<'a>),
    DbgTrace { msg: Obj, f: Obj },
    DbgSleep { ms: u32, f: Obj },
    DbgTraceIfShared { s: Ref<'a>, a: Obj },
    StMkRef(Obj),
    StRefGet(Ref<'a>),
    StRefGetField { r: Ref<'a>, idx: u32 },
    StRefPut { r: Ref<'a>, v: Obj },
    StRefTake(Ref<'a>),
    StRefSwap { r: Ref<'a>, v: Obj },
    IoResultShowError(Ref<'a>),
}

/// Execute a runtime-dependent C ABI request on `rt`.
pub(crate) fn run_rt_op<H: Host>(rt: &mut Rt<H>, op: RtOp<'_>) -> R<u64> {
    match op {
        RtOp::ThunkGet(t) => sys::capi_thunk_get(rt, t).map(|a| a as u64),
        RtOp::TaskPure(v) => tasks::capi_task_pure(rt, v).map(|o| o.into_raw() as u64),
        RtOp::TaskSpawn { c, prio } => tasks::capi_task_spawn(rt, c, prio).map(|o| o.into_raw() as u64),
        RtOp::TaskMap { f, t, prio, sync } => tasks::capi_task_map(rt, f, t, prio, sync).map(|o| o.into_raw() as u64),
        RtOp::TaskBind { x, f, prio, sync } => tasks::capi_task_bind(rt, x, f, prio, sync).map(|o| o.into_raw() as u64),
        RtOp::TaskGet(t) => tasks::capi_task_get(rt, t).map(|a| a as u64),
        RtOp::IoCancel(t) => tasks::capi_io_cancel(rt, t).map(|()| 0),
        RtOp::IoCheckCanceled => tasks::capi_io_check_canceled(rt).map(u64::from),
        RtOp::IoGetTaskState(t) => tasks::capi_io_task_state(rt, t).map(u64::from),
        RtOp::IoWaitAny(l) => tasks::capi_io_wait_any(rt, l).map(|a| a as u64),
        RtOp::DbgTrace { msg, f } => sys::dbg_trace_in(rt, msg, f).map(|o| o.into_raw() as u64),
        RtOp::DbgSleep { ms, f } => tasks::capi_dbg_sleep(rt, ms, f).map(|o| o.into_raw() as u64),
        RtOp::DbgTraceIfShared { s, a } => sys::dbg_trace_if_shared_in(rt, s, a).map(|o| o.into_raw() as u64),
        RtOp::StMkRef(v) => sys::st_mk_ref(rt, v).map(|o| o.into_raw() as u64),
        RtOp::StRefGet(r) => sys::st_ref_get(rt, r).map(|o| o.into_raw() as u64),
        RtOp::StRefGetField { r, idx } => sys::st_ref_get_field(rt, r, idx).map(|o| o.into_raw() as u64),
        RtOp::StRefPut { r, v } => sys::st_ref_put(rt, r, v).map(|o| o.into_raw() as u64),
        RtOp::StRefTake(r) => sys::st_ref_take(rt, r).map(|o| o.into_raw() as u64),
        RtOp::StRefSwap { r, v } => sys::st_ref_swap(rt, r, v).map(|o| o.into_raw() as u64),
        RtOp::IoResultShowError(r) => sys::capi_io_result_show_error(rt, r).map(|()| 0),
    }
}

// Panics & flags.

pub(crate) fn set_exit_on_panic(flag: bool) { sys::set_exit_on_panic_flag(flag); }
pub(crate) fn set_panic_messages(flag: bool) { sys::set_panic_messages(flag); }
pub(crate) fn panic_msg(msg: &str, force_stderr: bool) { sys::capi_panic(msg, force_stderr); }
pub(crate) fn panic_fn(default_val: Obj, msg: Obj) -> Obj {
    crate::interp::observe_str_capi(msg.borrow().addr());
    sys::capi_panic(msg.borrow().str(), false);
    drop(msg);
    default_val
}
pub(crate) fn panic_fn_borrowed(default_val: Ref<'_>, msg: Obj) -> Obj {
    crate::interp::observe_str_capi(msg.borrow().addr());
    sys::capi_panic(msg.borrow().str(), false);
    drop(msg);
    default_val.to_owned()
}
pub(crate) fn array_get_panic(d: Obj) -> Obj {
    sys::capi_panic("Error: index out of bounds", false);
    d
}
pub(crate) fn array_get_borrowed_panic(d: Ref<'_>) -> Obj {
    sys::capi_panic("Error: index out of bounds", false);
    d.to_owned()
}
pub(crate) fn array_set_panic(a: Obj, v: Obj) -> Obj {
    sys::capi_panic("Error: index out of bounds", false);
    drop(v);
    a
}
pub(crate) fn byte_array_get_panic() -> u8 {
    sys::capi_panic("Error: index out of bounds", false);
    0
}
pub(crate) fn byte_array_set_panic(a: Obj) -> Obj {
    sys::capi_panic("Error: index out of bounds", false);
    a
}
pub(crate) fn float_array_get_panic() -> f64 {
    sys::capi_panic("Error: index out of bounds", false);
    0.0
}
pub(crate) fn float_array_set_panic(a: Obj) -> Obj {
    sys::capi_panic("Error: index out of bounds", false);
    a
}

// Object metadata & marking.

pub(crate) fn mark_mt(o: Ref<'_>) { o.mark_mt(); }
pub(crate) fn mark_persistent(o: Ref<'_>) { o.mark_persistent(); }
pub(crate) fn object_byte_size(o: Ref<'_>) -> usize { o.cell_size() }
pub(crate) fn object_data_byte_size(o: Ref<'_>) -> usize { o.data_byte_size() }
pub(crate) fn name_eq(n1: Ref<'_>, n2: Ref<'_>) -> u8 { u8::from(crate::name::eq_any(n1, n2)) }

// Arrays, ScalarArrays, ByteArrays, FloatArrays.

pub(crate) fn array_push(a: Obj<Array<Any>>, v: Obj) -> Obj { a.push(v).erase() }
pub(crate) fn array_mk(l: Obj<List<Any>>) -> Obj { array::array_mk_val(l).erase() }
pub(crate) fn array_to_list(a: Obj<Array<Any>>) -> Obj { array::array_to_list_val(a).erase() }
pub(crate) fn mk_array(n: Obj, v: Obj) -> Obj { array::mk_array_val(n, v).erase() }
pub(crate) fn copy_expand_array(a: Obj<Array<Any>>, expand: bool) -> Obj { a.copy_expand(expand, false).erase() }
pub(crate) fn copy_expand_array_nonlinear(a: Obj<Array<Any>>, expand: bool) -> Obj { a.copy_expand(expand, true).erase() }
pub(crate) fn copy_sarray(a: Obj, cap: usize) -> Obj { a.copy_sarray_raw(cap, false) }
pub(crate) fn copy_sarray_nonlinear(a: Obj, cap: usize) -> Obj { a.copy_sarray_raw(cap, true) }
pub(crate) fn sarray_eq_cold(a1: Ref<'_>, a2: Ref<'_>) -> u8 {
    let (e1, b1) = a1.sarray_raw_bytes();
    let (e2, b2) = a2.sarray_raw_bytes();
    u8::from(e1 == e2 && b1 == b2)
}
pub(crate) fn byte_array_mk(a: Obj<Array<Any>>) -> Obj { string::ba_mk_val(a).erase() }
pub(crate) fn mk_byte_array_unchecked(bytes: &[u8]) -> Obj { Obj::<ByteArray>::of_slice(bytes).erase() }
pub(crate) fn byte_array_replicate(n: Ref<'_>, v: u8) -> Obj { string::ba_replicate_val(n, v).erase() }
pub(crate) fn byte_array_data(b: Obj<ByteArray>) -> Obj { string::ba_data_val(b).erase() }
pub(crate) fn byte_array_push(b: Obj<ByteArray>, v: u8) -> Obj { string::ba_push_val(b, v).erase() }
pub(crate) fn byte_array_lt(a: Ref<'_, ByteArray>, b: Ref<'_, ByteArray>) -> u8 { u8::from(string::ba_lt_val(a, b)) }
pub(crate) fn byte_array_compare(a: Ref<'_, ByteArray>, b: Ref<'_, ByteArray>) -> u8 { string::ba_compare_val(a, b) }
pub(crate) fn byte_array_hash(b: Ref<'_, ByteArray>) -> u64 { string::ba_hash_val(b) }
pub(crate) fn float_array_mk(a: Obj<Array<Any>>) -> Obj {
    string::fa_mk_val(a).unwrap_or_else(|t| panic!("{}", t.0)).erase()
}
pub(crate) fn float_array_data(a: Obj<FloatArray>) -> Obj { string::fa_data_val(a).erase() }
pub(crate) fn float_array_push(a: Obj<FloatArray>, x: f64) -> Obj { string::fa_push_val(a, x).erase() }

// Strings & Slices.

pub(crate) fn utf8_n_strlen(bytes: &[u8]) -> usize { string::utf8_n_strlen_val(bytes) }
pub(crate) fn mk_string_from_bytes_unchecked(bytes: &[u8]) -> Obj { string::mk_string_from_bytes_unchecked_val(bytes).erase() }
pub(crate) fn mk_string_unchecked(bytes: &[u8], len: usize) -> Obj { string::mk_string_unchecked_val(bytes, len).erase() }
pub(crate) fn mk_ascii_string_unchecked(bytes: &[u8]) -> Obj { string::mk_ascii_string_unchecked_val(bytes).erase() }
pub(crate) fn copy_string(s: Obj<Str>, cap: usize) -> Obj { s.copy_cap(cap, false).erase() }
pub(crate) fn copy_string_nonlinear(s: Obj<Str>, cap: usize) -> Obj { s.copy_cap(cap, true).erase() }
pub(crate) fn string_append(s: Obj<Str>, t: Ref<'_, Str>) -> Obj {
    crate::interp::observe_str_capi(s.borrow().erase_any().addr());
    crate::interp::observe_str_capi(t.erase_any().addr());
    s.push_str(t).erase()
}
pub(crate) fn string_push_cold(s: Obj<Str>, c: u32) -> Obj {
    crate::interp::observe_str_capi(s.borrow().erase_any().addr());
    let ch = char::from_u32(c).unwrap_or('\u{fffd}');
    s.push_char(ch).erase()
}
pub(crate) fn string_mk(l: Obj<List<Any>>) -> Obj { string::string_mk_val(l).erase() }
pub(crate) fn string_utf8_get(s: Ref<'_, Str>, i: Ref<'_>) -> u32 {
    crate::interp::observe_str_capi(s.erase_any().addr());
    string::string_utf8_get_val(s, i)
}
pub(crate) fn string_utf8_get_fast_cold(bytes: &[u8], i: usize, c: u8) -> u32 { string::string_utf8_get_fast_cold_val(bytes, i, c) }
pub(crate) fn string_utf8_next(s: Ref<'_, Str>, p: Ref<'_, Nat>) -> Obj {
    crate::interp::observe_str_capi(s.erase_any().addr());
    string::string_utf8_next_val(s, p).erase()
}
pub(crate) fn string_utf8_next_fast_cold(i: usize, c: u8) -> Obj { string::string_utf8_next_fast_cold_val(i, c).erase() }
pub(crate) fn string_utf8_prev(s: Ref<'_, Str>, p: Ref<'_, Nat>) -> Obj {
    crate::interp::observe_str_capi(s.erase_any().addr());
    string::string_utf8_prev_val(s, p).erase()
}
pub(crate) fn string_utf8_set(s: Obj<Str>, p: Ref<'_>, c: u32) -> Obj {
    crate::interp::observe_str_capi(s.borrow().erase_any().addr());
    string::string_utf8_set_val(s, p, c).erase()
}
pub(crate) fn string_utf8_extract(s: Ref<'_, Str>, b: Ref<'_>, e: Ref<'_>) -> Obj {
    crate::interp::observe_str_capi(s.erase_any().addr());
    string::string_utf8_extract_val(s, b, e).erase()
}
pub(crate) fn string_eq_cold(s: Ref<'_, Str>, t: Ref<'_, Str>) -> u8 {
    crate::interp::observe_str_capi(s.erase_any().addr());
    crate::interp::observe_str_capi(t.erase_any().addr());
    u8::from(string::string_eq_val(s, t))
}
pub(crate) fn string_lt(s: Ref<'_, Str>, t: Ref<'_, Str>) -> u8 {
    crate::interp::observe_str_capi(s.erase_any().addr());
    crate::interp::observe_str_capi(t.erase_any().addr());
    u8::from(string::string_lt_val(s, t))
}
pub(crate) fn string_compare(s: Ref<'_, Str>, t: Ref<'_, Str>) -> u8 {
    crate::interp::observe_str_capi(s.erase_any().addr());
    crate::interp::observe_str_capi(t.erase_any().addr());
    string::string_compare_val(s, t)
}
pub(crate) fn string_hash(s: Ref<'_, Str>) -> u64 {
    crate::interp::observe_str_capi(s.erase_any().addr());
    string::string_hash_val(s)
}
pub(crate) fn string_of_usize(n: usize) -> Obj { string::string_of_usize_val(n).erase() }
pub(crate) fn string_memcmp(x: Ref<'_, Str>, y: Ref<'_, Str>, l: Ref<'_>, r: Ref<'_>, n: Ref<'_>) -> u8 {
    crate::interp::observe_str_capi(x.erase_any().addr());
    crate::interp::observe_str_capi(y.erase_any().addr());
    u8::from(string::string_memcmp_val(x, y, l, r, n))
}
pub(crate) fn string_memcmp_lt(x: Ref<'_, Str>, y: Ref<'_, Str>, l: Ref<'_>, r: Ref<'_>, n: Ref<'_>) -> u8 {
    crate::interp::observe_str_capi(x.erase_any().addr());
    crate::interp::observe_str_capi(y.erase_any().addr());
    u8::from(string::string_memcmp_lt_val(x, y, l, r, n))
}
pub(crate) fn string_memcmp_compare(x: Ref<'_, Str>, y: Ref<'_, Str>, l: Ref<'_>, r: Ref<'_>, n: Ref<'_>) -> u8 {
    crate::interp::observe_str_capi(x.erase_any().addr());
    crate::interp::observe_str_capi(y.erase_any().addr());
    string::string_memcmp_compare_val(x, y, l, r, n)
}
pub(crate) fn slice_hash(s: Ref<'_>) -> u64 {
    crate::interp::observe_str_capi(s.field(0).addr());
    string::slice_hash_val(s)
}

// Nat & Int.

pub(crate) fn nat_big_succ(a: Ref<'_, Nat>) -> Obj { num::nat_succ_val(a).erase() }
pub(crate) fn nat_big_add(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_add_val(a, b).erase() }
pub(crate) fn nat_big_sub(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_sub_val(a, b).erase() }
pub(crate) fn nat_big_mul(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_mul_val(a, b).erase() }
pub(crate) fn nat_overflow_mul(a1: usize, a2: usize) -> Obj { num::nat_overflow_mul_val(a1, a2).erase() }
pub(crate) fn nat_big_div(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_div_val(a, b).erase() }
pub(crate) fn nat_big_div_exact(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_div_val(a, b).erase() }
pub(crate) fn nat_big_mod(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_mod_val(a, b).erase() }
pub(crate) fn nat_big_eq(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> u8 { u8::from(num::nat_eq_val(a, b)) }
pub(crate) fn nat_big_le(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> u8 { u8::from(num::nat_le_val(a, b)) }
pub(crate) fn nat_big_lt(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> u8 { u8::from(num::nat_lt_val(a, b)) }
pub(crate) fn nat_big_land(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_land_val(a, b).erase() }
pub(crate) fn nat_big_lor(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_lor_val(a, b).erase() }
pub(crate) fn nat_big_xor(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_xor_val(a, b).erase() }
pub(crate) fn nat_big_shiftl(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_shiftl_val(a, b).erase() }
pub(crate) fn nat_big_shiftr(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_shiftr_val(a, b).erase() }
pub(crate) fn nat_gcd(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_gcd_val(a, b).erase() }
pub(crate) fn nat_big_to_decimal(a: Ref<'_, Nat>) -> Obj { num::nat_big_to_decimal_val(a).erase() }
pub(crate) fn nat_log2(a: Ref<'_, Nat>) -> Obj { num::nat_log2_val(a).erase() }
pub(crate) fn nat_pow(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> Obj { num::nat_pow_val(a, b).erase() }
pub(crate) fn nat_powmod(b: Ref<'_, Nat>, e: Ref<'_, Nat>, m: Ref<'_, Nat>) -> Obj {
    num::nat_powmod_val(b, e, m).unwrap_or_else(|t| panic!("{}", t.0)).erase()
}
pub(crate) fn nat_trailing_zeros(a: Ref<'_, Nat>) -> Obj { num::nat_trailing_zeros_val(a).erase() }
pub(crate) fn nat_size_in_bytes(a: Ref<'_, Nat>) -> usize { num::nat_size_in_bytes_val(a) }
pub(crate) fn nat_big_hash(a: Ref<'_, Nat>) -> u64 { num::nat_hash_val(a) }
pub(crate) fn big_usize_to_nat(n: usize) -> Obj { Obj::<Nat>::of_big(BigInt::from(n)).erase() }
pub(crate) fn big_uint64_to_nat(n: u64) -> Obj { Obj::<Nat>::of_big(BigInt::from(n)).erase() }
pub(crate) fn usize_of_big_nat(o: Ref<'_>) -> usize { num::nat_u64(o) as usize }
pub(crate) fn uint64_of_big_nat(o: Ref<'_>) -> u64 { num::nat_u64(o) }
pub(crate) fn uint32_of_big_nat(o: Ref<'_>) -> u32 { num::nat_u64(o) as u32 }
pub(crate) fn uint16_of_big_nat(o: Ref<'_>) -> u16 { num::nat_u64(o) as u16 }
pub(crate) fn uint8_of_big_nat(o: Ref<'_>) -> u8 { num::nat_u64(o) as u8 }

pub(crate) fn int_big_neg(a: Ref<'_, Int>) -> Obj { num::int_neg_val(a).erase() }
pub(crate) fn int_big_add(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_add_val(a, b).erase() }
pub(crate) fn int_big_sub(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_sub_val(a, b).erase() }
pub(crate) fn int_big_mul(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_mul_val(a, b).erase() }
pub(crate) fn int_big_div(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_div_val(a, b).erase() }
pub(crate) fn int_big_div_exact(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_div_val(a, b).erase() }
pub(crate) fn int_big_mod(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_mod_val(a, b).erase() }
pub(crate) fn int_big_ediv(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_ediv_val(a, b).erase() }
pub(crate) fn int_big_emod(a: Ref<'_, Int>, b: Ref<'_, Int>) -> Obj { num::int_emod_val(a, b).erase() }
pub(crate) fn int_big_eq(a: Ref<'_, Int>, b: Ref<'_, Int>) -> u8 { u8::from(num::int_eq_val(a, b)) }
pub(crate) fn int_big_le(a: Ref<'_, Int>, b: Ref<'_, Int>) -> u8 { u8::from(num::int_le_val(a, b)) }
pub(crate) fn int_big_lt(a: Ref<'_, Int>, b: Ref<'_, Int>) -> u8 { u8::from(num::int_lt_val(a, b)) }
pub(crate) fn int_big_nonneg(a: Ref<'_, Int>) -> u8 { u8::from(num::int_nonneg_val(a)) }
pub(crate) fn int_trailing_zeros(a: Ref<'_, Int>) -> Obj { num::int_trailing_zeros_val(a).erase() }
pub(crate) fn big_int_to_int(n: i32) -> Obj { Obj::<Int>::of_int(BigInt::from(n)).erase() }
pub(crate) fn big_size_t_to_int(n: usize) -> Obj { Obj::<Int>::of_int(BigInt::from(n)).erase() }
pub(crate) fn big_int64_to_int(n: i64) -> Obj { Obj::<Int>::of_int(BigInt::from(n)).erase() }
pub(crate) fn big_int_to_nat(a: Obj<Int>) -> Obj { num::big_int_to_nat_val(a).erase() }
pub(crate) fn int8_of_big_int(a: Ref<'_, Int>) -> i8 { num::int_u64_wrapping(a) as i8 }
pub(crate) fn int16_of_big_int(a: Ref<'_, Int>) -> i16 { num::int_u64_wrapping(a) as i16 }
pub(crate) fn int32_of_big_int(a: Ref<'_, Int>) -> i32 { num::int_u64_wrapping(a) as i32 }
pub(crate) fn int64_of_big_int(a: Ref<'_, Int>) -> i64 { num::int_u64_wrapping(a) as i64 }
pub(crate) fn isize_of_big_int(a: Ref<'_, Int>) -> isize { num::int_u64_wrapping(a) as isize }

// Floats.

pub(crate) fn float_isnan(a: f64) -> u8 { u8::from(a.is_nan()) }
pub(crate) fn float_isfinite(a: f64) -> u8 { u8::from(a.is_finite()) }
pub(crate) fn float_isinf(a: f64) -> u8 { u8::from(a.is_infinite()) }
pub(crate) fn float_to_bits(a: f64) -> u64 { num::float_to_bits_val(a) }
pub(crate) fn float_to_string(a: f64) -> Obj { num::float_to_string_val(a).erase() }
pub(crate) fn float_frexp(a: f64) -> Obj { num::float_frexp_val(a).erase() }
pub(crate) fn float_scaleb(a: f64, b: Ref<'_, Int>) -> f64 { num::float_scaleb_val(a, b) }
pub(crate) fn float32_isnan(a: f32) -> u8 { u8::from(a.is_nan()) }
pub(crate) fn float32_isfinite(a: f32) -> u8 { u8::from(a.is_finite()) }
pub(crate) fn float32_isinf(a: f32) -> u8 { u8::from(a.is_infinite()) }
pub(crate) fn float32_to_bits(a: f32) -> u32 { num::float32_to_bits_val(a) }
pub(crate) fn float32_to_string(a: f32) -> Obj { num::float32_to_string_val(a).erase() }
pub(crate) fn float32_frexp(a: f32) -> Obj { num::float32_frexp_val(a).erase() }
pub(crate) fn float32_scaleb(a: f32, b: Ref<'_, Int>) -> f32 { num::float32_scaleb_val(a, b) }

// IO Errors.

pub(crate) fn decode_io_error(errnum: i32, fname: Option<Ref<'_>>) -> Obj { io::io_error(errnum, fname) }
pub(crate) fn decode_uv_error(errnum: i32, fname: Option<Ref<'_>>) -> Obj { io::decode_uv_error(errnum, fname) }
pub(crate) fn mk_io_error_code(tag: u8, code: u32, details: Obj) -> Obj { io::mk_io_error_code(tag, code, details) }
pub(crate) fn mk_io_error_opt_none(tag: u8, code: u32, details: Obj) -> Obj { io::mk_io_error_opt_none(tag, code, details) }
pub(crate) fn mk_io_error_opt_file(tag: u8, fname: Obj, code: u32, details: Obj) -> Obj { io::mk_io_error_opt_file(tag, fname, code, details) }
pub(crate) fn mk_io_error_file(tag: u8, fname: Obj, code: u32, details: Obj) -> Obj { io::mk_io_error_file(tag, fname, code, details) }
pub(crate) fn mk_io_error_eof(u: Obj) -> Obj { io::mk_io_error_eof(u) }
pub(crate) fn mk_io_user_error(msg: Obj) -> Obj { io::mk_io_user_error(msg) }

// Fallback ST.Ref / Task.pure / dbgTraceIfShared / io_result_show_error when called outside a Lean Rt.

pub(crate) fn ctor_0_uint8(value: u8) -> Obj {
    static TABLE: std::sync::OnceLock<[Persistent; 256]> = std::sync::OnceLock::new();
    let table = TABLE.get_or_init(|| {
        std::array::from_fn(|i| Persistent::of(Obj::ctor(0, [Obj::scalar(i)], 0).persist()).expect("persistent ctor_0_uint8"))
    });
    table[value as usize].get().to_owned()
}

pub(crate) fn st_mk_ref_standalone(v: Obj) -> Obj { Obj::st_ref_unattached(v).erase() }
pub(crate) fn st_ref_get_standalone(r: Ref<'_>) -> Obj { r.read_ref_cell(false) }
pub(crate) fn st_ref_get_field_standalone(r: Ref<'_>, idx: u32) -> Obj {
    r.read_ref_cell(false).borrow().field(idx as usize).to_owned()
}
pub(crate) fn st_ref_put_standalone(r: Ref<'_>, v: Obj) -> Obj {
    if r.is_shared_cell() { r.put_shared_ref(v); } else { r.set_local_ref(v); }
    Obj::scalar(0)
}
pub(crate) fn st_ref_take_standalone(r: Ref<'_>) -> Obj { r.read_ref_cell(true) }
pub(crate) fn st_ref_swap_standalone(r: Ref<'_>, v: Obj) -> Obj {
    if r.is_shared_cell() { r.swap_shared_ref(v) } else { r.swap_local_ref(v) }
}
pub(crate) fn task_pure_standalone(v: Obj) -> Obj { Obj::completed_task(v, 0) }
pub(crate) fn dbg_trace_if_shared_standalone(s: Ref<'_>, a: Obj) -> Obj {
    if !a.borrow().is_scalar() && a.borrow().is_shared() {
        eprintln!("shared RC {}", s.str());
    }
    a
}
pub(crate) fn io_result_show_error_standalone(r: Ref<'_>) {
    if !r.is_scalar() && r.tag() == 1 {
        let err = r.field(0);
        if !err.is_scalar() && err.tag() == 18 {
            eprintln!("uncaught exception: {}", err.field(0).str());
        } else {
            eprintln!("uncaught exception: IO.Error (tag {})", err.obj_tag());
        }
    }
}
