#!/usr/bin/env bash
# capi-regress.sh [BIN]: compile one C FFI shared library against stock Lean's `lean.h` (`-Wl,-z,now`), load it into
# both stock `lean` and leap (`BIN`, default `leap/target/release/leap-elab`) via `--load-dynlib`, and check that
# every `lean.h` C ABI family (big Nat/Int, arrays, strings, byte/float arrays, floats, once-cells, thunks, tasks,
# ST.Ref, apply_1..16/m, IO errors, panics, nonlinear-copy aborts, and symbol resolution) matches stock.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "${1:-${CARGO_TARGET_DIR:-$here/target}/release/leap-elab}")
toolchain=$(tr -d ' \n\r' < "$here/lean-meta/lean-toolchain")
elan_tc="${toolchain//\//--}"
elan_tc="${elan_tc//:/---}"
stock_lean="${ELAN_HOME:-$HOME/.elan}/toolchains/$elan_tc/bin/lean"
[ -x "$bin" ] || { echo "missing leap-elab at $bin" >&2; exit 1; }
[ -x "$stock_lean" ] || { echo "missing stock lean at $stock_lean" >&2; exit 1; }
prefix=$("$stock_lean" --print-prefix)
work=$(mktemp -d "${TMPDIR:-/tmp}/leap-capi-regress.XXXXXX")
trap 'rm -rf "$work"' EXIT
ln -s "$bin" "$work/lean"
printf '%s\n' "$toolchain" > "$work/lean-toolchain"
if [ -n "${LEAP_TOOLCHAIN:-}" ]; then
  mkdir -p "$work/home/.cache/leap/toolchains"
  ln -s "$LEAP_TOOLCHAIN" "$work/home/.cache/leap/toolchains/$elan_tc"
  if [ -d "$HOME/.cache/leap/native" ]; then
    ln -s "$HOME/.cache/leap/native" "$work/home/.cache/leap/native"
  fi
  leap_home="$work/home"
else
  leap_home="$HOME"
fi

cat > "$work/test_capi.c" <<'EOF'
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>

extern void lean_notify_assert(const char * fileName, int line, const char * condition);

/* Force eager resolution (-Wl,-z,now) of every callable LEAN_EXPORT symbol in lean.h. */
static void * volatile sym_table[] = {
    (void *)&lean_register_external_class,
    (void *)&lean_alloc_memory, (void *)&lean_dealloc,
    (void *)&lean_alloc_object, (void *)&lean_alloc_small_object_core, (void *)&lean_alloc_small_ctor, (void *)&lean_free_object,
    (void *)&lean_dec_ref_cold, (void *)&lean_inc_ref_huge_n, (void *)&lean_inc_heartbeat,
    (void *)&lean_internal_panic, (void *)&lean_internal_panic_out_of_memory,
    (void *)&lean_internal_panic_unreachable, (void *)&lean_internal_panic_rc_overflow,
    (void *)&lean_internal_panic_overflow, (void *)&lean_notify_assert,
    (void *)&lean_bignum_panic_out_of_memory, (void *)&lean_bignum_panic_exponent_too_big,
    (void *)&lean_bignum_panic_invalid_numeral,
    (void *)&lean_set_exit_on_panic, (void *)&lean_set_panic_messages,
    (void *)&lean_panic, (void *)&lean_panic_fn, (void *)&lean_panic_fn_borrowed,
    (void *)&lean_mark_mt, (void *)&lean_mark_persistent, (void *)&lean_mark_persistent_shared,
    (void *)&lean_object_byte_size, (void *)&lean_object_data_byte_size, (void *)&lean_name_eq_cold,
    (void *)&lean_array_get_panic, (void *)&lean_array_get_borrowed_panic, (void *)&lean_array_set_panic,
    (void *)&lean_byte_array_get_panic, (void *)&lean_byte_array_set_panic,
    (void *)&lean_float_array_get_panic, (void *)&lean_float_array_set_panic,
    (void *)&lean_array_push, (void *)&lean_array_mk, (void *)&lean_array_to_list, (void *)&lean_mk_array,
    (void *)&lean_copy_expand_array, (void *)&lean_copy_expand_array_nonlinear,
    (void *)&lean_copy_sarray, (void *)&lean_copy_sarray_nonlinear, (void *)&lean_sarray_eq_cold,
    (void *)&lean_byte_array_mk, (void *)&lean_mk_byte_array_unchecked, (void *)&lean_byte_array_replicate,
    (void *)&lean_byte_array_data, (void *)&lean_byte_array_push,
    (void *)&lean_byte_array_lt, (void *)&lean_byte_array_compare, (void *)&lean_byte_array_hash,
    (void *)&lean_float_array_mk, (void *)&lean_float_array_data, (void *)&lean_float_array_push,
    (void *)&lean_mk_string, (void *)&lean_mk_string_from_bytes, (void *)&lean_mk_string_from_bytes_unchecked,
    (void *)&lean_mk_string_unchecked, (void *)&lean_mk_ascii_string_unchecked, (void *)&lean_utf8_n_strlen,
    (void *)&lean_copy_string, (void *)&lean_copy_string_nonlinear,
    (void *)&lean_string_append, (void *)&lean_string_push_cold, (void *)&lean_string_mk,
    (void *)&lean_string_utf8_get, (void *)&lean_string_utf8_get_fast_cold,
    (void *)&lean_string_utf8_next, (void *)&lean_string_utf8_next_fast_cold,
    (void *)&lean_string_utf8_prev, (void *)&lean_string_utf8_set, (void *)&lean_string_utf8_extract,
    (void *)&lean_string_eq_cold, (void *)&lean_string_lt, (void *)&lean_string_compare,
    (void *)&lean_string_hash, (void *)&lean_string_of_usize,
    (void *)&lean_string_memcmp, (void *)&lean_string_memcmp_lt, (void *)&lean_string_memcmp_compare,
    (void *)&lean_slice_hash,
    (void *)&lean_cstr_to_nat, (void *)&lean_big_usize_to_nat, (void *)&lean_big_uint64_to_nat,
    (void *)&lean_nat_big_succ, (void *)&lean_nat_big_add, (void *)&lean_nat_big_sub,
    (void *)&lean_nat_big_mul, (void *)&lean_nat_overflow_mul, (void *)&lean_nat_big_div,
    (void *)&lean_nat_big_div_exact, (void *)&lean_nat_big_mod,
    (void *)&lean_nat_big_eq, (void *)&lean_nat_big_le, (void *)&lean_nat_big_lt,
    (void *)&lean_nat_big_land, (void *)&lean_nat_big_lor, (void *)&lean_nat_big_xor,
    (void *)&lean_nat_big_shiftl, (void *)&lean_nat_big_shiftr,
    (void *)&lean_nat_gcd, (void *)&lean_nat_big_to_decimal, (void *)&lean_nat_log2,
    (void *)&lean_nat_pow, (void *)&lean_nat_powmod, (void *)&lean_nat_trailing_zeros,
    (void *)&lean_nat_size_in_bytes, (void *)&lean_nat_big_hash,
    (void *)&lean_usize_of_big_nat, (void *)&lean_uint64_of_big_nat, (void *)&lean_uint32_of_big_nat,
    (void *)&lean_uint16_of_big_nat, (void *)&lean_uint8_of_big_nat,
    (void *)&lean_cstr_to_int, (void *)&lean_big_int_to_int, (void *)&lean_big_size_t_to_int,
    (void *)&lean_big_int64_to_int, (void *)&lean_big_int_to_nat,
    (void *)&lean_int_big_neg, (void *)&lean_int_big_add, (void *)&lean_int_big_sub,
    (void *)&lean_int_big_mul, (void *)&lean_int_big_div, (void *)&lean_int_big_div_exact,
    (void *)&lean_int_big_mod, (void *)&lean_int_big_ediv, (void *)&lean_int_big_emod,
    (void *)&lean_int_big_eq, (void *)&lean_int_big_le, (void *)&lean_int_big_lt,
    (void *)&lean_int_big_nonneg, (void *)&lean_int_trailing_zeros,
    (void *)&lean_int8_of_big_int, (void *)&lean_int16_of_big_int, (void *)&lean_int32_of_big_int,
    (void *)&lean_int64_of_big_int, (void *)&lean_isize_of_big_int,
    (void *)&lean_float_isnan, (void *)&lean_float_isfinite, (void *)&lean_float_isinf,
    (void *)&lean_float_to_bits, (void *)&lean_float_to_string,
    (void *)&lean_float_frexp, (void *)&lean_float_scaleb,
    (void *)&lean_float32_isnan, (void *)&lean_float32_isfinite, (void *)&lean_float32_isinf,
    (void *)&lean_float32_to_bits, (void *)&lean_float32_to_string,
    (void *)&lean_float32_frexp, (void *)&lean_float32_scaleb,
    (void *)&lean_obj_once_cold, (void *)&lean_uint8_once_cold, (void *)&lean_uint16_once_cold,
    (void *)&lean_uint32_once_cold, (void *)&lean_uint64_once_cold, (void *)&lean_usize_once_cold,
    (void *)&lean_float32_once_cold, (void *)&lean_float_once_cold,
    (void *)&lean_apply_1, (void *)&lean_apply_2, (void *)&lean_apply_3, (void *)&lean_apply_4,
    (void *)&lean_apply_5, (void *)&lean_apply_6, (void *)&lean_apply_7, (void *)&lean_apply_8,
    (void *)&lean_apply_9, (void *)&lean_apply_10, (void *)&lean_apply_11, (void *)&lean_apply_12,
    (void *)&lean_apply_13, (void *)&lean_apply_14, (void *)&lean_apply_15, (void *)&lean_apply_16,
    (void *)&lean_apply_n, (void *)&lean_apply_m,
    (void *)&lean_thunk_get_core, (void *)&lean_task_pure, (void *)&lean_task_spawn_core,
    (void *)&lean_task_map_core, (void *)&lean_task_bind_core, (void *)&lean_task_get,
    (void *)&lean_io_cancel_core, (void *)&lean_io_check_canceled_core,
    (void *)&lean_io_get_task_state_core, (void *)&lean_io_wait_any_core,
    (void *)&lean_dbg_trace, (void *)&lean_dbg_sleep, (void *)&lean_dbg_trace_if_shared,
    (void *)&lean_st_mk_ref, (void *)&lean_st_ref_get, (void *)&lean_st_ref_put,
    (void *)&lean_st_ref_take, (void *)&lean_st_ref_swap,
    (void *)&lean_io_result_show_error, (void *)&lean_decode_io_error, (void *)&lean_decode_uv_error,
    (void *)&lean_mk_io_user_error, (void *)&lean_mk_io_error_eof,
    (void *)&lean_mk_io_error_already_exists, (void *)&lean_mk_io_error_already_exists_file,
    (void *)&lean_mk_io_error_hardware_fault, (void *)&lean_mk_io_error_illegal_operation,
    (void *)&lean_mk_io_error_inappropriate_type, (void *)&lean_mk_io_error_inappropriate_type_file,
    (void *)&lean_mk_io_error_interrupted, (void *)&lean_mk_io_error_invalid_argument,
    (void *)&lean_mk_io_error_invalid_argument_file, (void *)&lean_mk_io_error_no_file_or_directory,
    (void *)&lean_mk_io_error_no_such_thing, (void *)&lean_mk_io_error_no_such_thing_file,
    (void *)&lean_mk_io_error_other_error, (void *)&lean_mk_io_error_permission_denied,
    (void *)&lean_mk_io_error_permission_denied_file, (void *)&lean_mk_io_error_protocol_error,
    (void *)&lean_mk_io_error_resource_busy, (void *)&lean_mk_io_error_resource_exhausted,
    (void *)&lean_mk_io_error_resource_exhausted_file, (void *)&lean_mk_io_error_resource_vanished,
    (void *)&lean_mk_io_error_time_expired, (void *)&lean_mk_io_error_unsatisfied_constraints,
    (void *)&lean_mk_io_error_unsupported_operation
};

LEAN_EXPORT lean_obj_res l_symCount(lean_obj_arg u) {
    (void)u;
    return lean_box(sizeof(sym_table) / sizeof(sym_table[0]));
}

LEAN_EXPORT lean_obj_res l_testBigNat(lean_obj_arg u) {
    (void)u;
    lean_object *a = lean_cstr_to_nat("1267650600228229401496703205376"); /* 2^100 */
    lean_object *b = lean_cstr_to_nat("123456789012345678901234567890");
    lean_object *s = lean_nat_succ(a);
    lean_object *sum = lean_nat_add(a, b);
    lean_object *diff = lean_nat_sub(a, b);
    lean_object *prod = lean_nat_mul(a, b);
    lean_object *omul = lean_nat_overflow_mul((size_t)1 << 40, (size_t)1 << 40);
    lean_object *q = lean_nat_div(a, b);
    lean_object *qe = lean_nat_div_exact(prod, b);
    lean_object *rem = lean_nat_mod(a, b);
    lean_object *land = lean_nat_land(a, b);
    lean_object *lor = lean_nat_lor(a, b);
    lean_object *lxor = lean_nat_lxor(a, b);
    lean_object *shl = lean_nat_shiftl(b, lean_box(70));
    lean_object *shr = lean_nat_shiftr(shl, lean_box(70));
    lean_object *g = lean_nat_gcd(a, b);
    lean_object *l2 = lean_nat_log2(a);
    lean_object *tz = lean_nat_trailing_zeros(a);
    lean_object *p = lean_nat_pow(lean_box(3), lean_box(50));
    lean_object *pm = lean_nat_powmod(lean_box(3), lean_box(50), b);
    uint64_t h = lean_nat_hash(a);
    uint8_t cmp = (uint8_t)(lean_nat_eq(qe, a) + 2 * lean_nat_eq(shr, b) + 4 * lean_nat_lt(b, a) + 8 * lean_nat_le(b, a));
    uint64_t low = ((uint64_t)lean_uint8_of_nat(b) + ((uint64_t)lean_uint16_of_nat(b) << 8)
                 + ((uint64_t)lean_uint32_of_nat(b) << 24)) ^ lean_uint64_of_nat(b) ^ (uint64_t)lean_usize_of_nat(b);
    size_t szb = lean_nat_size_in_bytes(a);
    lean_object *big_u64 = lean_uint64_to_nat(UINT64_MAX);
    lean_object *dec = lean_nat_big_to_decimal(a);
    char buf[512];
    snprintf(buf, sizeof(buf), "cmp=%u l2=%zu tz=%zu szb>=16:%d h=%llu low=%llu big_u64_ok=%d sum_ok=%d diff_ok=%d q_ok=%d rem_ok=%d bit_ok=%d g=%zu p_ok=%d pm_ok=%d omul_ok=%d dec=%s",
             cmp, lean_unbox(l2), lean_unbox(tz), szb >= 16, (unsigned long long)h, (unsigned long long)low,
             lean_nat_eq(big_u64, lean_cstr_to_nat("18446744073709551615")),
             lean_nat_eq(lean_nat_sub(sum, b), a),
             lean_nat_eq(lean_nat_add(diff, b), a),
             lean_nat_eq(lean_nat_add(lean_nat_mul(q, b), rem), a),
             lean_nat_lt(rem, b),
             lean_nat_eq(lean_nat_add(land, lxor), lor),
             lean_unbox(g),
             lean_nat_eq(p, lean_cstr_to_nat("717897987691852588770249")),
             lean_nat_eq(pm, p),
             lean_nat_eq(omul, lean_nat_shiftl(lean_box(1), lean_box(80))),
             lean_string_cstr(dec));
    lean_dec(a); lean_dec(b); lean_dec(s); lean_dec(sum); lean_dec(diff); lean_dec(prod);
    lean_dec(omul); lean_dec(q); lean_dec(qe); lean_dec(rem); lean_dec(land); lean_dec(lor);
    lean_dec(lxor); lean_dec(shl); lean_dec(shr); lean_dec(g); lean_dec(l2); lean_dec(tz);
    lean_dec(p); lean_dec(pm); lean_dec(big_u64); lean_dec(dec);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_obj_res l_testBigInt(lean_obj_arg u) {
    (void)u;
    lean_object *a = lean_cstr_to_int("-1267650600228229401496703205379");
    lean_object *b = lean_cstr_to_int("12345678901234567890123456789");
    lean_object *neg = lean_int_neg(a);
    lean_object *sum = lean_int_add(a, b);
    lean_object *diff = lean_int_sub(a, b);
    lean_object *prod = lean_int_mul(a, b);
    lean_object *td = lean_int_div(a, b);
    lean_object *tm = lean_int_mod(a, b);
    lean_object *ed = lean_int_ediv(a, b);
    lean_object *em = lean_int_emod(a, b);
    lean_object *de = lean_int_div_exact(prod, b);
    lean_object *tz = lean_int_trailing_zeros(lean_cstr_to_int("-1267650600228229401496703205376"));
    lean_inc(neg);
    lean_object *nat = lean_int_to_nat(neg);
    lean_object *big_sz = lean_big_size_t_to_int((size_t)1 << 62);
    lean_object *big_i64 = lean_int64_to_int(INT64_MIN);
    int8_t i8 = lean_int8_of_int(a);
    int16_t i16 = lean_int16_of_int(a);
    int32_t i32 = lean_int32_of_int(a);
    int64_t i64 = lean_int64_of_int(a);
    ptrdiff_t isz = lean_isize_of_int(a);
    char buf[512];
    snprintf(buf, sizeof(buf), "nonneg=%d,%d lt=%d le=%d eq=%d td_ok=%d ed_ok=%d em_pos=%d tz=%zu nat_ok=%d i8=%d i16=%d i32=%d i64=%lld isz=%lld big_ok=%d",
             lean_int_big_nonneg(a), lean_int_big_nonneg(neg),
             lean_int_lt(a, b), lean_int_le(a, b), lean_int_eq(de, a),
             lean_int_eq(lean_int_add(lean_int_mul(td, b), tm), a),
             lean_int_eq(lean_int_add(lean_int_mul(ed, b), em), a),
             lean_int_le(lean_box(0), em) && lean_int_lt(em, b),
             lean_unbox(tz),
             lean_nat_eq(nat, lean_cstr_to_nat("1267650600228229401496703205379")),
             (int)i8, (int)i16, (int)i32, (long long)i64, (long long)isz,
             lean_int_lt(big_i64, big_sz) && lean_int_eq(lean_int_sub(sum, b), a) && lean_int_eq(lean_int_add(diff, b), a));
    lean_dec(a); lean_dec(b); lean_dec(neg); lean_dec(sum); lean_dec(diff); lean_dec(prod);
    lean_dec(td); lean_dec(tm); lean_dec(ed); lean_dec(em); lean_dec(de); lean_dec(tz);
    lean_dec(nat); lean_dec(big_sz); lean_dec(big_i64);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_obj_res l_testContainers(lean_obj_arg u) {
    (void)u;
    /* Array OOB panic with messages suppressed, plus nonlinear copy */
    lean_object *arr = lean_mk_array(lean_box(3), lean_box(42));
    lean_inc(arr);
    lean_object *arr2 = lean_array_set(arr, lean_box(1), lean_box(99));
    lean_set_panic_messages(false);
    lean_object *arr_oob = lean_array_set(arr2, lean_box(99), lean_box(7));
    lean_object *got_oob = lean_array_get(lean_box(123), arr_oob, lean_box(99));
    lean_object *got_oob_b = lean_array_get_borrowed_panic(lean_box(124));
    uint8_t ba_oob = lean_byte_array_get_panic();
    double fa_oob = lean_float_array_get_panic();
    lean_object *pfn = lean_panic_fn(lean_box(55), lean_mk_string("suppressed"));
    lean_object *pfnb = lean_panic_fn_borrowed(lean_box(66), lean_mk_string("suppressed"));
    lean_set_panic_messages(true);
    lean_object *lst = lean_array_to_list(arr_oob);
    lean_object *arr3 = lean_array_mk(lst);
    /* ByteArray + FloatArray */
    lean_object *ba1 = lean_mk_byte_array_unchecked("\x0a\x14", 2);
    lean_object *ba_rep = lean_byte_array_replicate(lean_box(3), 7);
    uint8_t ba_rep_ok = (lean_sarray_size(ba_rep) == 3 && lean_sarray_cptr(ba_rep)[2] == 7);
    lean_dec(ba_rep);
    lean_inc(ba1);
    lean_inc(ba1);
    lean_object *ba2 = lean_byte_array_push(ba1, 30);
    lean_object *ba3 = lean_byte_array_push(lean_copy_sarray(ba1, 4), 30);
    uint8_t sarr_eq = lean_sarray_eq(ba2, ba3);
    uint8_t ba_lt = lean_byte_array_lt(ba1, ba2);
    uint8_t ba_cmp = lean_byte_array_compare(ba2, ba1);
    uint64_t ba_h = lean_byte_array_hash(ba2);
    lean_object *fa = lean_alloc_sarray(8, 0, 2);
    fa = lean_float_array_push(fa, 1.5);
    fa = lean_float_array_push(fa, 2.5);
    lean_object *fa_data = lean_float_array_data(fa);
    lean_object *fa2 = lean_float_array_mk(fa_data);
    /* Strings & UTF-8 cold paths */
    lean_object *s1 = lean_mk_string("a\xce\xbbz"); /* "aλz" */
    lean_object *s2 = lean_mk_string_from_bytes_unchecked("a\xce\xbbz", 4);
    lean_object *s3 = lean_mk_ascii_string_unchecked("hello");
    lean_object *s4 = lean_string_of_usize(123456);
    uint32_t ch = lean_string_utf8_get_fast(s1, lean_box(1));
    lean_object *nxt = lean_string_utf8_next_fast(s1, lean_box(1));
    lean_object *prv = lean_string_utf8_prev(s1, nxt);
    lean_object *ext = lean_string_utf8_extract(s1, lean_box(1), nxt);
    lean_inc(s1);
    lean_object *sset = lean_string_utf8_set(s1, lean_box(1), 'X');
    uint8_t seq = lean_string_eq(s1, s2);
    uint8_t slt = lean_string_lt(s1, s3);
    uint8_t scmp = lean_string_compare(s3, s1);
    uint64_t sh = lean_string_hash(s1);
    uint8_t mc = lean_string_memcmp(s1, s2, lean_box(0), lean_box(0), lean_box(4));
    uint8_t mcl = lean_string_memcmp_lt(s1, s3, lean_box(0), lean_box(0), lean_box(1));
    uint8_t mcc = lean_string_memcmp_compare(s3, s1, lean_box(0), lean_box(0), lean_box(1));
    size_t ulen = lean_utf8_n_strlen("a\xce\xbbz", 4);
    char buf[512];
    snprintf(buf, sizeof(buf), "arr=%zu,%zu,%zu,%zu,%zu sarr=%u,%u,%u,%u,%llu,%u,%.1f fa=%zu str=%u,%zu,%zu,%s,%s,%u,%u,%u,%llu,%u,%u,%u,%zu,%s",
             lean_unbox(lean_array_uget(arr3, 1)), lean_unbox(got_oob), lean_unbox(got_oob_b), lean_unbox(pfn), lean_unbox(pfnb),
             sarr_eq, ba_lt, ba_cmp, ba_rep_ok, (unsigned long long)ba_h, ba_oob, fa_oob, lean_sarray_size(fa2),
             ch, lean_unbox(nxt), lean_unbox(prv), lean_string_cstr(ext), lean_string_cstr(sset),
             seq, slt, scmp, (unsigned long long)sh, mc, mcl, mcc, ulen, lean_string_cstr(s4));
    lean_dec(arr); lean_dec(arr3); lean_dec(got_oob); lean_dec(got_oob_b); lean_dec(pfn); lean_dec(pfnb);
    lean_dec(ba1); lean_dec(ba2); lean_dec(ba3); lean_dec(fa2);
    lean_dec(s1); lean_dec(s2); lean_dec(s3); lean_dec(s4); lean_dec(nxt); lean_dec(prv); lean_dec(ext); lean_dec(sset);
    return lean_mk_string(buf);
}

static int once_calls = 0;
static lean_once_cell_t c_obj = LEAN_ONCE_CELL_INITIALIZER; static lean_object *v_obj = NULL;
static lean_once_cell_t c_u8 = LEAN_ONCE_CELL_INITIALIZER; static uint8_t v_u8 = 0;
static lean_once_cell_t c_u16 = LEAN_ONCE_CELL_INITIALIZER; static uint16_t v_u16 = 0;
static lean_once_cell_t c_u32 = LEAN_ONCE_CELL_INITIALIZER; static uint32_t v_u32 = 0;
static lean_once_cell_t c_u64 = LEAN_ONCE_CELL_INITIALIZER; static uint64_t v_u64 = 0;
static lean_once_cell_t c_usz = LEAN_ONCE_CELL_INITIALIZER; static size_t v_usz = 0;
static lean_once_cell_t c_f32 = LEAN_ONCE_CELL_INITIALIZER; static float v_f32 = 0;
static lean_once_cell_t c_f64 = LEAN_ONCE_CELL_INITIALIZER; static double v_f64 = 0;

static lean_object *init_obj(void) { once_calls++; return lean_mk_string("once-ok"); }
static uint8_t init_u8(void) { once_calls++; return 7; }
static uint16_t init_u16(void) { once_calls++; return 700; }
static uint32_t init_u32(void) { once_calls++; return 70000; }
static uint64_t init_u64(void) { once_calls++; return 7000000000ULL; }
static size_t init_usz(void) { once_calls++; return 12345; }
static float init_f32(void) { once_calls++; return 1.25f; }
static double init_f64(void) { once_calls++; return 2.5; }

LEAN_EXPORT lean_obj_res l_testOnceFloats(lean_obj_arg u) {
    (void)u;
    lean_object *o1 = lean_obj_once(&v_obj, &c_obj, init_obj);
    lean_object *o2 = lean_obj_once(&v_obj, &c_obj, init_obj);
    uint8_t a8 = lean_uint8_once(&v_u8, &c_u8, init_u8) + lean_uint8_once(&v_u8, &c_u8, init_u8);
    uint16_t a16 = lean_uint16_once(&v_u16, &c_u16, init_u16) + lean_uint16_once(&v_u16, &c_u16, init_u16);
    uint32_t a32 = lean_uint32_once(&v_u32, &c_u32, init_u32);
    uint64_t a64 = lean_uint64_once(&v_u64, &c_u64, init_u64);
    size_t aus = lean_usize_once(&v_usz, &c_usz, init_usz);
    float af32 = lean_float32_once(&v_f32, &c_f32, init_f32);
    double af64 = lean_float_once(&v_f64, &c_f64, init_f64);
    double nan64 = lean_float_of_bits(0x7ff8000000000001ULL);
    float nan32 = lean_float32_of_bits(0x7fc00001U);
    lean_object *fs = lean_float_to_string(1.5);
    lean_object *f32s = lean_float32_to_string(1.5f);
    double sb = lean_float_scaleb(1.5, lean_box(3));
    double sbbig = lean_float_scaleb(1.5, lean_cstr_to_int("-1000000000000000000000"));
    float sb32 = lean_float32_scaleb(1.5f, lean_box(2));
    lean_object *fr = lean_float_frexp(6.0);
    lean_object *fr32 = lean_float32_frexp(6.0f);
    char buf[512];
    snprintf(buf, sizeof(buf), "once=%d,%s,%d,%u,%u,%u,%llu,%zu,%.2f,%.2f flt=%u,%u,%u,%u,%s,%s,%.1f,%.1f,%.1f,%lld,%lld",
             once_calls, lean_string_cstr(o1), o1 == o2, a8, a16, a32, (unsigned long long)a64, aus, af32, af64,
             lean_float_isnan(nan64), lean_float32_isnan(nan32),
             lean_float_isfinite(1.5), lean_float_isinf(INFINITY),
             lean_string_cstr(fs), lean_string_cstr(f32s), sb, sbbig, sb32,
             (long long)lean_int64_of_int(lean_ctor_get(fr, 1)),
             (long long)lean_int64_of_int(lean_ctor_get(fr32, 1)));
    lean_dec(fs); lean_dec(f32s); lean_dec(fr); lean_dec(fr32);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_obj_res l_testRuntime(lean_obj_arg thunk_fn, lean_obj_arg task_fn, lean_obj_arg map_fn, lean_obj_arg bind_fn, lean_obj_arg add5_fn, lean_obj_arg add18_fn) {
    /* Thunk */
    lean_object *th = lean_mk_thunk(thunk_fn);
    lean_object *tv1 = lean_thunk_get(th);
    lean_object *tv2 = lean_thunk_get(th);
    size_t tv_val = lean_unbox(tv1) + lean_unbox(tv2);
    lean_dec(th);
    /* Tasks: pure, spawn, map, bind, get, state, waitAny */
    lean_object *tp = lean_task_pure(lean_box(10));
    uint8_t st_pure = lean_io_get_task_state_core(tp);
    lean_object *ts = lean_task_spawn_core(task_fn, 0, false);
    lean_object *tm = lean_task_map_core(map_fn, ts, 0, false, false);
    lean_object *tb = lean_task_bind_core(tm, bind_fn, 0, false, false);
    lean_object *tlist = lean_alloc_ctor(1, 2, 0);
    lean_inc(tb);
    lean_ctor_set(tlist, 0, tb);
    lean_ctor_set(tlist, 1, lean_box(0));
    lean_object *waited = lean_io_wait_any_core(tlist);
    size_t tval = lean_unbox(lean_task_get(waited)) + lean_unbox(lean_task_get(tp));
    uint8_t st_done = lean_io_get_task_state_core(tb);
    lean_dec(tlist); lean_dec(tb); lean_dec(tp);
    /* ST.Ref */
    lean_object *r = lean_st_mk_ref(lean_box(100));
    size_t r1 = lean_unbox(lean_st_ref_get(r));
    lean_dec(lean_st_ref_put(r, lean_box(200)));
    lean_object *old = lean_st_ref_swap(r, lean_box(300));
    size_t r2 = lean_unbox(old); lean_dec(old);
    lean_object *tk = lean_st_ref_take(r);
    size_t r3 = lean_unbox(tk); lean_dec(tk);
    lean_dec(lean_st_ref_put(r, lean_box(400)));
    size_t r4 = lean_unbox(lean_st_ref_get(r));
    lean_dec(r);
    /* apply_5 and apply_m (18 args) */
    lean_object *a5 = lean_apply_5(add5_fn, lean_box(1), lean_box(2), lean_box(3), lean_box(4), lean_box(5));
    lean_object *args18[18];
    for (int i = 0; i < 18; i++) args18[i] = lean_box((size_t)(i + 1));
    lean_object *a18 = lean_apply_m(add18_fn, 18, args18);
    /* alloc_memory/dealloc, byte_size, IO errors */
    void *mem = lean_alloc_memory(64);
    memset(mem, 0x5a, 64);
    lean_dealloc(mem, 64);
    lean_object *e1 = lean_decode_io_error(ENOENT, NULL);
    lean_object *e2 = lean_mk_io_user_error(lean_mk_string("boom"));
    lean_object *e3 = lean_mk_io_error_eof(lean_box(0));
    size_t bsz = lean_object_byte_size(e2);
    size_t dsz = lean_object_data_byte_size(e2);
    char buf[256];
    snprintf(buf, sizeof(buf), "th=%zu task=%zu,%u,%u ref=%zu,%zu,%zu,%zu app=%zu,%zu io=%u,%u,%u sz=%d",
             tv_val, tval, st_pure, st_done, r1, r2, r3, r4, lean_unbox(a5), lean_unbox(a18),
             lean_obj_tag(e1), lean_obj_tag(e2), lean_obj_tag(e3), (bsz >= dsz && dsz > 0));
    lean_dec(a5); lean_dec(a18); lean_dec(e1); lean_dec(e2); lean_dec(e3);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_obj_res l_testNonlinear(lean_obj_arg u) {
    (void)u;
    lean_object *a = lean_mk_array(lean_box(2), lean_box(1));
    a = lean_array_mark_linear(a);
    lean_inc(a);
    lean_object *b = lean_array_set(a, lean_box(0), lean_box(9));
    lean_dec(b); lean_dec(a);
    return lean_box(0);
}
EOF

cc -shared -fPIC -O2 -Wall -Wextra -Werror -Wl,-z,now -I"$prefix/include" -o "$work/libtest_capi.so" "$work/test_capi.c"

cat > "$work/TestCapi.lean" <<'EOF'
@[extern "l_symCount"] opaque symCount (_ : Unit) : Nat
@[extern "l_testBigNat"] opaque testBigNat (_ : Unit) : String
@[extern "l_testBigInt"] opaque testBigInt (_ : Unit) : String
@[extern "l_testContainers"] opaque testContainers (_ : Unit) : String
@[extern "l_testOnceFloats"] opaque testOnceFloats (_ : Unit) : String
@[extern "l_testRuntime"]
opaque testRuntime
  (_ : Unit → Nat) (_ : Unit → Nat) (_ : Nat → Nat) (_ : Nat → Task Nat)
  (_ : Nat → Nat → Nat → Nat → Nat → Nat)
  (_ : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
  String

#eval symCount ()
#eval testBigNat ()
#eval testBigInt ()
#eval testContainers ()
#eval testOnceFloats ()
#eval testRuntime
  (fun () => 21)
  (fun () => 100)
  (fun n => n + 23)
  (fun n => Task.pure (n * 2))
  (fun a b c d e => a + b + c + d + e)
  (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16+a17+a18)
EOF

cat > "$work/TestNonlinear.lean" <<'EOF'
@[extern "l_testNonlinear"] opaque testNonlinear (_ : Unit) : Nat
#eval testNonlinear ()
EOF

"$stock_lean" --load-dynlib="$work/libtest_capi.so" "$work/TestCapi.lean" > "$work/stock.out" 2> "$work/stock.err"
HOME="$leap_home" ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" "$work/lean" --load-dynlib="$work/libtest_capi.so" "$work/TestCapi.lean" > "$work/leap.out" 2> "$work/leap.err"

if ! diff -u "$work/stock.out" "$work/leap.out"; then
  echo "capi-regress: stdout differs from stock Lean" >&2
  exit 1
fi
if [ -s "$work/stock.err" ] || [ -s "$work/leap.err" ]; then
  echo "capi-regress: unexpected stderr:" >&2
  echo "--- stock.err ---" >&2; cat "$work/stock.err" >&2
  echo "--- leap.err ---" >&2; cat "$work/leap.err" >&2
  exit 1
fi

# Verify LEAN_ABORT_ON_NONLINEAR aborts in both stock and leap.
set +e
LEAN_ABORT_ON_NONLINEAR=1 "$stock_lean" --load-dynlib="$work/libtest_capi.so" "$work/TestNonlinear.lean" > /dev/null 2> "$work/stock_nl.err"
sc=$?
HOME="$leap_home" ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" LEAN_ABORT_ON_NONLINEAR=1 "$work/lean" --load-dynlib="$work/libtest_capi.so" "$work/TestNonlinear.lean" > /dev/null 2> "$work/leap_nl.err"
lc=$?
set -e
if [ "$sc" -eq 0 ] || [ "$lc" -eq 0 ]; then
  echo "capi-regress: expected nonzero exit under LEAN_ABORT_ON_NONLINEAR (stock=$sc leap=$lc)" >&2
  exit 1
fi
grep -q "was used non-linearly" "$work/leap_nl.err" || {
  echo "capi-regress: leap nonlinear abort stderr missing expected message:" >&2
  cat "$work/leap_nl.err" >&2
  exit 1
}

echo "capi-regress: PASS (stock and leap match across all $(head -n1 "$work/stock.out") lean.h symbols)"
