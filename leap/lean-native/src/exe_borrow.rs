//! Cross-module borrowed-argument specialization (`@b_<orig>_<eff>_<c_name>`) for standalone
//! direct-LLVM executables (`#![forbid(unsafe_code)]`).
//!
//! Emits a second `dso_local hidden` worker body alongside the full owned-convention `@t_<c_name>`
//! body for functions that:
//! 1. Have whole-function exclusivity summary `FnExcl::OnlyVia(0)` (zero exclusivity tests or
//!    drop-effect observations anywhere in the function or its transitive callees, audited against
//!    a closed allowlist of pure, total read-only externs).
//! 2. Satisfy Lean IR borrowing soundness on `derived(P)` (SSA uniqueness, no mutation/reset/reuse,
//!    self-tail-call preservation, known exact callee contracts with `arity <= 64`).
//! 3. Strictly reduce static RC operations on `derived(P)` or eliminate RC in a self-tail loop.
//! 4. Pass `lean_rt::ownership::check == Ok(true)` with distinct callee IDs for `@t` vs `@b`.
//!
//! Keeping `@t_<c_name>` as a full owned-convention body preserves constant-stack mutual tail
//! recursion and closure tail calls. Caller-side redirection is performed on `Lean.IR` (`Code`),
//! never places a post-call `Dec` on a tail edge, guards `Inc`/`Dec` cancellation with an
//! independent root-owner liveness check, and requires `ownership::check == Ok(true)`.
#![forbid(unsafe_code)]

use crate::exe_meta::{ExeName, ExeWorld, ExternEntryKind, ModSet, NameSeg};
use lean_rt::ir::{Arg, Block, Code, DeclHead, Expr, Instr, Param, Term, Ty};
use lean_rt::ownership;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

/// Up to 4 `(param_idx, applied_arity)` entries (`param_idx < 64`, `1 <= applied_arity <= 16`),
/// sorted by `param_idx`. Applying a parameter with two different argument counts, applying >4
/// distinct closure parameters, or applying with `arity == 0 || arity > 16` falls back to
/// `FnExcl::MayTest`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ParamAps {
    pub len: u8,
    pub entries: [(u8, u8); 4],
}

impl ParamAps {
    pub const EMPTY: Self = Self {
        len: 0,
        entries: [(0, 0); 4],
    };

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn slice(&self) -> &[(u8, u8)] {
        &self.entries[..(self.len as usize).min(4)]
    }

    pub fn add(mut self, param_idx: u8, arity: u8) -> Option<Self> {
        if param_idx >= 64 || arity == 0 || arity > 16 {
            return None;
        }
        let n = (self.len as usize).min(4);
        for i in 0..n {
            let (p, a) = self.entries[i];
            if p == param_idx {
                return (a == arity).then_some(self);
            }
            if p > param_idx {
                if n >= 4 {
                    return None;
                }
                for j in (i..n).rev() {
                    self.entries[j + 1] = self.entries[j];
                }
                self.entries[i] = (param_idx, arity);
                self.len = (n + 1) as u8;
                return Some(self);
            }
        }
        if n >= 4 {
            return None;
        }
        self.entries[n] = (param_idx, arity);
        self.len = (n + 1) as u8;
        Some(self)
    }

    /// Pack into a single `u64` (4 × 16-bit `(param_idx << 8) | arity` slots; `0` = `EMPTY`).
    #[inline]
    pub fn to_u64(self) -> u64 {
        let mut out = 0u64;
        for (i, &(p, a)) in self.slice().iter().enumerate() {
            let slot = ((p as u64) << 8) | (a as u64);
            out |= slot << (i * 16);
        }
        out
    }

    /// Unpack from `to_u64`, validating bounds and canonical ascending `param_idx` order.
    pub fn from_u64(raw: u64) -> Option<Self> {
        let mut out = Self::EMPTY;
        let mut saw_zero = false;
        let mut prev_p: Option<u8> = None;
        for i in 0..4 {
            let slot = ((raw >> (i * 16)) & 0xffff) as u16;
            if slot == 0 {
                saw_zero = true;
                continue;
            }
            if saw_zero {
                return None;
            }
            let p = (slot >> 8) as u8;
            let a = (slot & 0xff) as u8;
            if p >= 64 || a == 0 || a > 16 || prev_p.is_some_and(|pp| p <= pp) {
                return None;
            }
            prev_p = Some(p);
            out.entries[out.len as usize] = (p, a);
            out.len += 1;
        }
        Some(out)
    }
}

/// Whole-function exclusivity and drop-effect summary.
///
/// - `MayTest`: may execute an exclusivity test (`IsShared`, `Reset`, `Reuse`, `Set*`, `Del`),
///   call an extern outside the read-only allowlist, invoke an unknown/partially-applied/
///   overapplied closure, or have/call a declaration with `arity > 64`.
/// - `OnlyVia(paps)`: executes zero exclusivity tests or drop-effect observations except
///   possibly through saturated `Ap(param_j, args)` calls matching `(j, args.len())` in `paps`.
///   `FnExcl::FREE` (`OnlyVia(ParamAps::EMPTY)`) guarantees the entire function and everything
///   it calls is exclusivity-free and drop-effect-free.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FnExcl {
    #[default]
    MayTest,
    OnlyVia(ParamAps),
}

impl FnExcl {
    pub const FREE: Self = Self::OnlyVia(ParamAps::EMPTY);

    #[inline]
    pub fn only_via_one(param_idx: u8, arity: u8) -> Self {
        match ParamAps::EMPTY.add(param_idx, arity) {
            Some(p) => Self::OnlyVia(p),
            None => Self::MayTest,
        }
    }

    #[inline]
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (FnExcl::MayTest, _) | (_, FnExcl::MayTest) => FnExcl::MayTest,
            (FnExcl::OnlyVia(mut a), FnExcl::OnlyVia(b)) => {
                for &(p, arity) in b.slice() {
                    match a.add(p, arity) {
                        Some(next) => a = next,
                        None => return FnExcl::MayTest,
                    }
                }
                FnExcl::OnlyVia(a)
            }
        }
    }

    #[inline]
    pub fn is_free(self) -> bool {
        matches!(self, FnExcl::OnlyVia(p) if p.is_empty())
    }
}

/// Finalized borrowed-argument worker ABI for one compiled function.
///
/// Both `orig_borrow` and `eff_borrow() = orig_borrow | add_borrow` are encoded into the worker
/// symbol `@b_<orig_hex>_<eff_hex>_<c_name>` so any mismatch in either original or added borrow
/// bits fails at link time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BorrowWorkerSummary {
    pub orig_borrow: u64,
    pub add_borrow: u64,
}

impl BorrowWorkerSummary {
    #[inline]
    pub fn eff_borrow(self) -> u64 {
        self.orig_borrow | self.add_borrow
    }
}

/// Canonical internal LLVM symbol name for a borrowed-argument worker.
pub fn borrow_worker_sym(name: &ExeName, summary: BorrowWorkerSummary) -> String {
    format!(
        "@b_{:x}_{:x}_{}",
        summary.orig_borrow,
        summary.eff_borrow(),
        name.mangle("")
    )
}

/// Audited closed allowlist of pure, total read-only C extern symbols: each is a pure total
/// function of its arguments' contents, contains no `lean_is_exclusive` / `m_rc == 1` branch in
/// either `lean.h` (`exe_lean_h.rs`) or `libleanrt.a`, performs no IO/blocking/non-OOM panic
/// side effects, and cannot observe object drop timing. No prefix matching is used.
///
/// Format: `(doc_hint, c_sym, purity_reason)`. Matching is by `c_sym` only; `doc_hint` is
/// documentation naming the corresponding Lean `@[extern]` declaration (or `"lean.h"` for C-only
/// helpers in `lean.h`).
pub const PURE_TOTAL_C_EXTERNS: &[(&str, &str, &str)] = &[
    // String read-only comparisons, lengths, hashes, and UTF-8 accessors (total, no mutation/panic).
    ("String.decEq", "lean_string_dec_eq", "compares string bytes only"),
    ("lean.h", "lean_string_eq", "compares string bytes only"),
    ("String.decidableLT", "lean_string_dec_lt", "lexicographic byte compare only"),
    ("lean.h", "lean_string_lt", "lexicographic byte compare only"),
    ("String.length", "lean_string_length", "reads string m_length field"),
    ("String.utf8ByteSize", "lean_string_utf8_byte_size", "reads string m_size field"),
    ("String.hash", "lean_string_hash", "hashes string bytes only"),
    ("String.get", "lean_string_utf8_get", "reads UTF-8 codepoint at byte offset"),
    ("String.get'", "lean_string_utf8_get_fast", "reads UTF-8 codepoint at valid offset"),
    ("String.get?", "lean_string_utf8_get_opt", "reads optional UTF-8 codepoint"),
    ("String.atEnd", "lean_string_utf8_at_end", "compares byte offset against m_size"),
    ("String.next", "lean_string_utf8_next", "advances byte offset by UTF-8 char width"),
    ("String.next'", "lean_string_utf8_next_fast", "advances valid byte offset by UTF-8 char width"),
    ("String.prev", "lean_string_utf8_prev", "steps byte offset back one UTF-8 char"),
    ("String.Internal.getUTF8Byte", "lean_string_get_byte_fast", "reads single byte at valid offset"),
    ("String.Internal.ugetUTF8Byte", "lean_string_uget_byte_fast", "reads single byte at valid USize offset"),
    ("String.Slice.Pattern.Internal.memcmpStr", "lean_string_memcmp", "compares byte slices only"),
    // Nat pure total arithmetic, bitwise ops, comparisons, and hashes (excludes shiftl/shiftr/pow
    // which call `lean_internal_panic` on >32-bit exponents in Lean 4.37 `object.cpp`).
    ("Nat.decEq", "lean_nat_dec_eq", "pure Nat equality"),
    ("Nat.decLt", "lean_nat_dec_lt", "pure Nat less-than"),
    ("Nat.decLe", "lean_nat_dec_le", "pure Nat less-or-equal"),
    ("Nat.add", "lean_nat_add", "pure Nat addition"),
    ("Nat.sub", "lean_nat_sub", "pure saturating Nat subtraction"),
    ("Nat.pred", "lean_nat_pred", "pure saturating Nat predecessor"),
    ("Nat.mul", "lean_nat_mul", "pure Nat multiplication"),
    ("Nat.div", "lean_nat_div", "pure total Nat division (div 0 = 0)"),
    ("Nat.divExact", "lean_nat_div_exact", "pure total exact Nat division"),
    ("Nat.mod", "lean_nat_mod", "pure total Nat remainder"),
    ("Nat.land", "lean_nat_land", "pure bitwise Nat AND"),
    ("Nat.lor", "lean_nat_lor", "pure bitwise Nat OR"),
    ("Nat.xor", "lean_nat_lxor", "pure bitwise Nat XOR"),
    ("Nat.gcd", "lean_nat_gcd", "pure Nat GCD"),
    ("Nat.log2", "lean_nat_log2", "pure Nat log2"),
    ("Lean.Literal.natHash", "lean_nat_hash", "pure Nat hash"),
    ("Int.ofNat", "lean_nat_to_int", "pure Nat to Int conversion"),
    // Int pure total arithmetic and comparisons.
    ("Int.decEq", "lean_int_dec_eq", "pure Int equality"),
    ("Int.decLt", "lean_int_dec_lt", "pure Int less-than"),
    ("Int.decLe", "lean_int_dec_le", "pure Int less-or-equal"),
    ("Int.decNonneg", "lean_int_dec_nonneg", "pure Int sign test"),
    ("Int.add", "lean_int_add", "pure Int addition"),
    ("Int.sub", "lean_int_sub", "pure Int subtraction"),
    ("Int.mul", "lean_int_mul", "pure Int multiplication"),
    ("Int.tdiv", "lean_int_div", "pure total Int tdiv"),
    ("Int.divExact", "lean_int_div_exact", "pure total exact Int div"),
    ("Int.tmod", "lean_int_mod", "pure total Int tmod"),
    ("Int.ediv", "lean_int_ediv", "pure total Int ediv"),
    ("Int.emod", "lean_int_emod", "pure total Int emod"),
    ("Int.neg", "lean_int_neg", "pure Int negation"),
    ("Int.negSucc", "lean_int_neg_succ_of_nat", "pure Int.negSucc construction"),
    ("Int.natAbs", "lean_nat_abs", "pure Int absolute value"),
    // Array / ScalarArray / ByteArray / FloatArray total read-only accessors (no panic, no mutation).
    ("Array.size", "lean_array_get_size", "reads array m_size field"),
    ("Array.usize", "lean_array_size", "reads array m_size field as USize"),
    ("Array.uget", "lean_array_uget", "reads in-bounds array element and increments its RC"),
    ("Array.getInternal", "lean_array_fget", "reads in-bounds array element and increments its RC"),
    ("Array.ugetBorrowed", "lean_array_uget_borrowed", "reads in-bounds array element borrowed"),
    ("Array.getInternalBorrowed", "lean_array_fget_borrowed", "reads in-bounds array element borrowed"),
    ("ByteArray.size", "lean_byte_array_size", "reads scalar array m_size field"),
    ("ByteArray.usize", "lean_sarray_size", "reads scalar array m_size field as USize"),
    ("ByteArray.uget", "lean_byte_array_uget", "reads in-bounds byte element"),
    ("ByteArray.get", "lean_byte_array_fget", "reads in-bounds byte element"),
    ("ByteArray.hash", "lean_byte_array_hash", "hashes byte array contents"),
    ("ByteArray.decEq", "lean_sarray_dec_eq", "compares scalar array bytes"),
    ("ByteArray.decidableLT", "lean_byte_array_dec_lt", "lexicographic byte array compare"),
    ("lean.h", "lean_byte_array_lt", "lexicographic byte array compare"),
    ("FloatArray.size", "lean_float_array_size", "reads float array m_size field"),
    ("FloatArray.uget", "lean_float_array_uget", "reads in-bounds float element"),
    ("FloatArray.get", "lean_float_array_fget", "reads in-bounds float element"),
    // Lean Name/Expr read-only structural comparisons & hashes (in `libleancpp`; `lean_expr_eqv`,
    // `lean_expr_equal`, `lean_name_hash`, and `lean_name_hash_ptr` can raise on deeply nested
    // terms, so they are not strictly total on unbounded depth, but they perform no exclusivity
    // tests, mutations, or drop-timing observations).
    ("Lean.Name.beq", "lean_name_eq", "compares Name structure only"),
    ("Lean.Name.hash", "lean_name_hash", "reads cached Name hash (no exclusivity/drop effect)"),
    ("lean.h", "lean_name_hash_ptr", "reads cached Name hash (no exclusivity/drop effect)"),
    ("Lean.Expr.eqv", "lean_expr_eqv", "compares Expr structure only (no exclusivity/drop effect)"),
    ("Lean.Expr.equal", "lean_expr_equal", "compares Expr structure and binder info (no exclusivity/drop effect)"),
    ("Lean.Expr.hash", "lean_expr_hash", "reads cached Expr hash"),
    ("Lean.Expr.data", "lean_expr_data", "reads cached Expr data word"),
    // Bool / hash index pure scalar ops.
    ("strictAnd", "lean_strict_and", "pure Bool bitwise AND"),
    ("strictOr", "lean_strict_or", "pure Bool bitwise OR"),
    ("Bool.toUInt8", "lean_bool_to_uint8", "pure Bool to UInt8"),
    ("Bool.toUInt16", "lean_bool_to_uint16", "pure Bool to UInt16"),
    ("Bool.toUInt32", "lean_bool_to_uint32", "pure Bool to UInt32"),
    ("Bool.toUInt64", "lean_bool_to_uint64", "pure Bool to UInt64"),
    ("Bool.toUSize", "lean_bool_to_usize", "pure Bool to USize"),
    ("Bool.toInt8", "lean_bool_to_int8", "pure Bool to Int8"),
    ("Bool.toInt16", "lean_bool_to_int16", "pure Bool to Int16"),
    ("Bool.toInt32", "lean_bool_to_int32", "pure Bool to Int32"),
    ("Bool.toInt64", "lean_bool_to_int64", "pure Bool to Int64"),
    ("Bool.toISize", "lean_bool_to_isize", "pure Bool to ISize"),
    ("mixHash", "lean_uint64_mix_hash", "pure 64-bit hash mixing"),
    ("lean.h", "lean_hashmap_mk_idx", "pure bitmask index computation"),
    ("lean.h", "lean_hashset_mk_idx", "pure bitmask index computation"),
    // UInt8 pure scalar ops.
    ("UInt8.ofNat", "lean_uint8_of_nat", "pure Nat to UInt8 truncation"),
    ("UInt8.toNat", "lean_uint8_to_nat", "pure UInt8 to Nat boxing"),
    ("UInt8.add", "lean_uint8_add", "pure wrapping UInt8 addition"),
    ("UInt8.sub", "lean_uint8_sub", "pure wrapping UInt8 subtraction"),
    ("UInt8.mul", "lean_uint8_mul", "pure wrapping UInt8 multiplication"),
    ("UInt8.div", "lean_uint8_div", "pure total UInt8 division (div 0 = 0)"),
    ("UInt8.mod", "lean_uint8_mod", "pure total UInt8 remainder"),
    ("UInt8.land", "lean_uint8_land", "pure bitwise UInt8 AND"),
    ("UInt8.lor", "lean_uint8_lor", "pure bitwise UInt8 OR"),
    ("UInt8.xor", "lean_uint8_xor", "pure bitwise UInt8 XOR"),
    ("UInt8.shiftLeft", "lean_uint8_shift_left", "pure masked UInt8 left shift"),
    ("UInt8.shiftRight", "lean_uint8_shift_right", "pure masked UInt8 right shift"),
    ("UInt8.complement", "lean_uint8_complement", "pure bitwise UInt8 NOT"),
    ("UInt8.neg", "lean_uint8_neg", "pure wrapping UInt8 negation"),
    ("UInt8.log2", "lean_uint8_log2", "pure UInt8 log2"),
    ("UInt8.decEq", "lean_uint8_dec_eq", "pure UInt8 equality"),
    ("UInt8.decLt", "lean_uint8_dec_lt", "pure UInt8 less-than"),
    ("UInt8.decLe", "lean_uint8_dec_le", "pure UInt8 less-or-equal"),
    ("UInt8.toUInt16", "lean_uint8_to_uint16", "pure UInt8 to UInt16 cast"),
    ("UInt8.toUInt32", "lean_uint8_to_uint32", "pure UInt8 to UInt32 cast"),
    ("UInt8.toUInt64", "lean_uint8_to_uint64", "pure UInt8 to UInt64 cast"),
    ("UInt8.toUSize", "lean_uint8_to_usize", "pure UInt8 to USize cast"),
    ("UInt8.toFloat", "lean_uint8_to_float", "pure UInt8 to Float cast"),
    ("UInt8.toFloat32", "lean_uint8_to_float32", "pure UInt8 to Float32 cast"),
    // UInt16 pure scalar ops.
    ("UInt16.ofNat", "lean_uint16_of_nat", "pure Nat to UInt16 truncation"),
    ("UInt16.toNat", "lean_uint16_to_nat", "pure UInt16 to Nat boxing"),
    ("UInt16.add", "lean_uint16_add", "pure wrapping UInt16 addition"),
    ("UInt16.sub", "lean_uint16_sub", "pure wrapping UInt16 subtraction"),
    ("UInt16.mul", "lean_uint16_mul", "pure wrapping UInt16 multiplication"),
    ("UInt16.div", "lean_uint16_div", "pure total UInt16 division (div 0 = 0)"),
    ("UInt16.mod", "lean_uint16_mod", "pure total UInt16 remainder"),
    ("UInt16.land", "lean_uint16_land", "pure bitwise UInt16 AND"),
    ("UInt16.lor", "lean_uint16_lor", "pure bitwise UInt16 OR"),
    ("UInt16.xor", "lean_uint16_xor", "pure bitwise UInt16 XOR"),
    ("UInt16.shiftLeft", "lean_uint16_shift_left", "pure masked UInt16 left shift"),
    ("UInt16.shiftRight", "lean_uint16_shift_right", "pure masked UInt16 right shift"),
    ("UInt16.complement", "lean_uint16_complement", "pure bitwise UInt16 NOT"),
    ("UInt16.neg", "lean_uint16_neg", "pure wrapping UInt16 negation"),
    ("UInt16.log2", "lean_uint16_log2", "pure UInt16 log2"),
    ("UInt16.decEq", "lean_uint16_dec_eq", "pure UInt16 equality"),
    ("UInt16.decLt", "lean_uint16_dec_lt", "pure UInt16 less-than"),
    ("UInt16.decLe", "lean_uint16_dec_le", "pure UInt16 less-or-equal"),
    ("UInt16.toUInt8", "lean_uint16_to_uint8", "pure UInt16 to UInt8 cast"),
    ("UInt16.toUInt32", "lean_uint16_to_uint32", "pure UInt16 to UInt32 cast"),
    ("UInt16.toUInt64", "lean_uint16_to_uint64", "pure UInt16 to UInt64 cast"),
    ("UInt16.toUSize", "lean_uint16_to_usize", "pure UInt16 to USize cast"),
    ("UInt16.toFloat", "lean_uint16_to_float", "pure UInt16 to Float cast"),
    ("UInt16.toFloat32", "lean_uint16_to_float32", "pure UInt16 to Float32 cast"),
    // UInt32 pure scalar ops.
    ("UInt32.ofNat", "lean_uint32_of_nat", "pure Nat to UInt32 truncation"),
    ("UInt32.toNat", "lean_uint32_to_nat", "pure UInt32 to Nat boxing"),
    ("UInt32.add", "lean_uint32_add", "pure wrapping UInt32 addition"),
    ("UInt32.sub", "lean_uint32_sub", "pure wrapping UInt32 subtraction"),
    ("UInt32.mul", "lean_uint32_mul", "pure wrapping UInt32 multiplication"),
    ("UInt32.div", "lean_uint32_div", "pure total UInt32 division (div 0 = 0)"),
    ("UInt32.mod", "lean_uint32_mod", "pure total UInt32 remainder"),
    ("UInt32.land", "lean_uint32_land", "pure bitwise UInt32 AND"),
    ("UInt32.lor", "lean_uint32_lor", "pure bitwise UInt32 OR"),
    ("UInt32.xor", "lean_uint32_xor", "pure bitwise UInt32 XOR"),
    ("UInt32.shiftLeft", "lean_uint32_shift_left", "pure masked UInt32 left shift"),
    ("UInt32.shiftRight", "lean_uint32_shift_right", "pure masked UInt32 right shift"),
    ("UInt32.complement", "lean_uint32_complement", "pure bitwise UInt32 NOT"),
    ("UInt32.neg", "lean_uint32_neg", "pure wrapping UInt32 negation"),
    ("UInt32.log2", "lean_uint32_log2", "pure UInt32 log2"),
    ("UInt32.decEq", "lean_uint32_dec_eq", "pure UInt32 equality"),
    ("UInt32.decLt", "lean_uint32_dec_lt", "pure UInt32 less-than"),
    ("UInt32.decLe", "lean_uint32_dec_le", "pure UInt32 less-or-equal"),
    ("UInt32.toUInt8", "lean_uint32_to_uint8", "pure UInt32 to UInt8 cast"),
    ("UInt32.toUInt16", "lean_uint32_to_uint16", "pure UInt32 to UInt16 cast"),
    ("UInt32.toUInt64", "lean_uint32_to_uint64", "pure UInt32 to UInt64 cast"),
    ("UInt32.toUSize", "lean_uint32_to_usize", "pure UInt32 to USize cast"),
    ("UInt32.toFloat", "lean_uint32_to_float", "pure UInt32 to Float cast"),
    ("UInt32.toFloat32", "lean_uint32_to_float32", "pure UInt32 to Float32 cast"),
    // UInt64 pure scalar ops.
    ("UInt64.ofNat", "lean_uint64_of_nat", "pure Nat to UInt64 truncation"),
    ("UInt64.toNat", "lean_uint64_to_nat", "pure UInt64 to Nat boxing"),
    ("UInt64.add", "lean_uint64_add", "pure wrapping UInt64 addition"),
    ("UInt64.sub", "lean_uint64_sub", "pure wrapping UInt64 subtraction"),
    ("UInt64.mul", "lean_uint64_mul", "pure wrapping UInt64 multiplication"),
    ("UInt64.div", "lean_uint64_div", "pure total UInt64 division (div 0 = 0)"),
    ("UInt64.mod", "lean_uint64_mod", "pure total UInt64 remainder"),
    ("UInt64.land", "lean_uint64_land", "pure bitwise UInt64 AND"),
    ("UInt64.lor", "lean_uint64_lor", "pure bitwise UInt64 OR"),
    ("UInt64.xor", "lean_uint64_xor", "pure bitwise UInt64 XOR"),
    ("UInt64.shiftLeft", "lean_uint64_shift_left", "pure masked UInt64 left shift"),
    ("UInt64.shiftRight", "lean_uint64_shift_right", "pure masked UInt64 right shift"),
    ("UInt64.complement", "lean_uint64_complement", "pure bitwise UInt64 NOT"),
    ("UInt64.neg", "lean_uint64_neg", "pure wrapping UInt64 negation"),
    ("UInt64.log2", "lean_uint64_log2", "pure UInt64 log2"),
    ("UInt64.decEq", "lean_uint64_dec_eq", "pure UInt64 equality"),
    ("UInt64.decLt", "lean_uint64_dec_lt", "pure UInt64 less-than"),
    ("UInt64.decLe", "lean_uint64_dec_le", "pure UInt64 less-or-equal"),
    ("UInt64.toUInt8", "lean_uint64_to_uint8", "pure UInt64 to UInt8 cast"),
    ("UInt64.toUInt16", "lean_uint64_to_uint16", "pure UInt64 to UInt16 cast"),
    ("UInt64.toUInt32", "lean_uint64_to_uint32", "pure UInt64 to UInt32 cast"),
    ("UInt64.toUSize", "lean_uint64_to_usize", "pure UInt64 to USize cast"),
    ("UInt64.toFloat", "lean_uint64_to_float", "pure UInt64 to Float cast"),
    ("UInt64.toFloat32", "lean_uint64_to_float32", "pure UInt64 to Float32 cast"),
    // USize pure scalar ops.
    ("USize.ofNat", "lean_usize_of_nat", "pure Nat to USize truncation"),
    ("USize.toNat", "lean_usize_to_nat", "pure USize to Nat boxing"),
    ("USize.add", "lean_usize_add", "pure wrapping USize addition"),
    ("USize.sub", "lean_usize_sub", "pure wrapping USize subtraction"),
    ("USize.mul", "lean_usize_mul", "pure wrapping USize multiplication"),
    ("USize.div", "lean_usize_div", "pure total USize division (div 0 = 0)"),
    ("USize.mod", "lean_usize_mod", "pure total USize remainder"),
    ("USize.land", "lean_usize_land", "pure bitwise USize AND"),
    ("USize.lor", "lean_usize_lor", "pure bitwise USize OR"),
    ("USize.xor", "lean_usize_xor", "pure bitwise USize XOR"),
    ("USize.shiftLeft", "lean_usize_shift_left", "pure masked USize left shift"),
    ("USize.shiftRight", "lean_usize_shift_right", "pure masked USize right shift"),
    ("USize.complement", "lean_usize_complement", "pure bitwise USize NOT"),
    ("USize.neg", "lean_usize_neg", "pure wrapping USize negation"),
    ("USize.log2", "lean_usize_log2", "pure USize log2"),
    ("USize.decEq", "lean_usize_dec_eq", "pure USize equality"),
    ("USize.decLt", "lean_usize_dec_lt", "pure USize less-than"),
    ("USize.decLe", "lean_usize_dec_le", "pure USize less-or-equal"),
    ("USize.toUInt8", "lean_usize_to_uint8", "pure USize to UInt8 cast"),
    ("USize.toUInt16", "lean_usize_to_uint16", "pure USize to UInt16 cast"),
    ("USize.toUInt32", "lean_usize_to_uint32", "pure USize to UInt32 cast"),
    ("USize.toUInt64", "lean_usize_to_uint64", "pure USize to UInt64 cast"),
    ("USize.toFloat", "lean_usize_to_float", "pure USize to Float cast"),
    ("USize.toFloat32", "lean_usize_to_float32", "pure USize to Float32 cast"),
    // Int8 pure scalar ops.
    ("Int8.ofNat", "lean_int8_of_nat", "pure Nat to Int8 truncation"),
    ("Int8.ofInt", "lean_int8_of_int", "pure Int to Int8 truncation"),
    ("Int8.toInt", "lean_int8_to_int", "pure Int8 to Int boxing"),
    ("Int8.add", "lean_int8_add", "pure wrapping Int8 addition"),
    ("Int8.sub", "lean_int8_sub", "pure wrapping Int8 subtraction"),
    ("Int8.mul", "lean_int8_mul", "pure wrapping Int8 multiplication"),
    ("Int8.div", "lean_int8_div", "pure total Int8 division"),
    ("Int8.mod", "lean_int8_mod", "pure total Int8 remainder"),
    ("Int8.land", "lean_int8_land", "pure bitwise Int8 AND"),
    ("Int8.lor", "lean_int8_lor", "pure bitwise Int8 OR"),
    ("Int8.xor", "lean_int8_xor", "pure bitwise Int8 XOR"),
    ("Int8.shiftLeft", "lean_int8_shift_left", "pure masked Int8 left shift"),
    ("Int8.shiftRight", "lean_int8_shift_right", "pure masked Int8 right shift"),
    ("Int8.complement", "lean_int8_complement", "pure bitwise Int8 NOT"),
    ("Int8.neg", "lean_int8_neg", "pure wrapping Int8 negation"),
    ("Int8.abs", "lean_int8_abs", "pure wrapping Int8 abs"),
    ("Int8.decEq", "lean_int8_dec_eq", "pure Int8 equality"),
    ("Int8.decLt", "lean_int8_dec_lt", "pure Int8 less-than"),
    ("Int8.decLe", "lean_int8_dec_le", "pure Int8 less-or-equal"),
    ("Int8.toInt16", "lean_int8_to_int16", "pure Int8 to Int16 cast"),
    ("Int8.toInt32", "lean_int8_to_int32", "pure Int8 to Int32 cast"),
    ("Int8.toInt64", "lean_int8_to_int64", "pure Int8 to Int64 cast"),
    ("Int8.toISize", "lean_int8_to_isize", "pure Int8 to ISize cast"),
    ("Int8.toFloat", "lean_int8_to_float", "pure Int8 to Float cast"),
    ("Int8.toFloat32", "lean_int8_to_float32", "pure Int8 to Float32 cast"),
    // Int16 pure scalar ops.
    ("Int16.ofNat", "lean_int16_of_nat", "pure Nat to Int16 truncation"),
    ("Int16.ofInt", "lean_int16_of_int", "pure Int to Int16 truncation"),
    ("Int16.toInt", "lean_int16_to_int", "pure Int16 to Int boxing"),
    ("Int16.add", "lean_int16_add", "pure wrapping Int16 addition"),
    ("Int16.sub", "lean_int16_sub", "pure wrapping Int16 subtraction"),
    ("Int16.mul", "lean_int16_mul", "pure wrapping Int16 multiplication"),
    ("Int16.div", "lean_int16_div", "pure total Int16 division"),
    ("Int16.mod", "lean_int16_mod", "pure total Int16 remainder"),
    ("Int16.land", "lean_int16_land", "pure bitwise Int16 AND"),
    ("Int16.lor", "lean_int16_lor", "pure bitwise Int16 OR"),
    ("Int16.xor", "lean_int16_xor", "pure bitwise Int16 XOR"),
    ("Int16.shiftLeft", "lean_int16_shift_left", "pure masked Int16 left shift"),
    ("Int16.shiftRight", "lean_int16_shift_right", "pure masked Int16 right shift"),
    ("Int16.complement", "lean_int16_complement", "pure bitwise Int16 NOT"),
    ("Int16.neg", "lean_int16_neg", "pure wrapping Int16 negation"),
    ("Int16.abs", "lean_int16_abs", "pure wrapping Int16 abs"),
    ("Int16.decEq", "lean_int16_dec_eq", "pure Int16 equality"),
    ("Int16.decLt", "lean_int16_dec_lt", "pure Int16 less-than"),
    ("Int16.decLe", "lean_int16_dec_le", "pure Int16 less-or-equal"),
    ("Int16.toInt8", "lean_int16_to_int8", "pure Int16 to Int8 cast"),
    ("Int16.toInt32", "lean_int16_to_int32", "pure Int16 to Int32 cast"),
    ("Int16.toInt64", "lean_int16_to_int64", "pure Int16 to Int64 cast"),
    ("Int16.toISize", "lean_int16_to_isize", "pure Int16 to ISize cast"),
    ("Int16.toFloat", "lean_int16_to_float", "pure Int16 to Float cast"),
    ("Int16.toFloat32", "lean_int16_to_float32", "pure Int16 to Float32 cast"),
    // Int32 pure scalar ops.
    ("Int32.ofNat", "lean_int32_of_nat", "pure Nat to Int32 truncation"),
    ("Int32.ofInt", "lean_int32_of_int", "pure Int to Int32 truncation"),
    ("Int32.toInt", "lean_int32_to_int", "pure Int32 to Int boxing"),
    ("Int32.add", "lean_int32_add", "pure wrapping Int32 addition"),
    ("Int32.sub", "lean_int32_sub", "pure wrapping Int32 subtraction"),
    ("Int32.mul", "lean_int32_mul", "pure wrapping Int32 multiplication"),
    ("Int32.div", "lean_int32_div", "pure total Int32 division"),
    ("Int32.mod", "lean_int32_mod", "pure total Int32 remainder"),
    ("Int32.land", "lean_int32_land", "pure bitwise Int32 AND"),
    ("Int32.lor", "lean_int32_lor", "pure bitwise Int32 OR"),
    ("Int32.xor", "lean_int32_xor", "pure bitwise Int32 XOR"),
    ("Int32.shiftLeft", "lean_int32_shift_left", "pure masked Int32 left shift"),
    ("Int32.shiftRight", "lean_int32_shift_right", "pure masked Int32 right shift"),
    ("Int32.complement", "lean_int32_complement", "pure bitwise Int32 NOT"),
    ("Int32.neg", "lean_int32_neg", "pure wrapping Int32 negation"),
    ("Int32.abs", "lean_int32_abs", "pure wrapping Int32 abs"),
    ("Int32.decEq", "lean_int32_dec_eq", "pure Int32 equality"),
    ("Int32.decLt", "lean_int32_dec_lt", "pure Int32 less-than"),
    ("Int32.decLe", "lean_int32_dec_le", "pure Int32 less-or-equal"),
    ("Int32.toInt8", "lean_int32_to_int8", "pure Int32 to Int8 cast"),
    ("Int32.toInt16", "lean_int32_to_int16", "pure Int32 to Int16 cast"),
    ("Int32.toInt64", "lean_int32_to_int64", "pure Int32 to Int64 cast"),
    ("Int32.toISize", "lean_int32_to_isize", "pure Int32 to ISize cast"),
    ("Int32.toFloat", "lean_int32_to_float", "pure Int32 to Float cast"),
    ("Int32.toFloat32", "lean_int32_to_float32", "pure Int32 to Float32 cast"),
    // Int64 pure scalar ops.
    ("Int64.ofNat", "lean_int64_of_nat", "pure Nat to Int64 truncation"),
    ("Int64.ofInt", "lean_int64_of_int", "pure Int to Int64 truncation"),
    ("Int64.toInt", "lean_int64_to_int_sint", "pure Int64 to Int boxing"),
    ("Int64.add", "lean_int64_add", "pure wrapping Int64 addition"),
    ("Int64.sub", "lean_int64_sub", "pure wrapping Int64 subtraction"),
    ("Int64.mul", "lean_int64_mul", "pure wrapping Int64 multiplication"),
    ("Int64.div", "lean_int64_div", "pure total Int64 division"),
    ("Int64.mod", "lean_int64_mod", "pure total Int64 remainder"),
    ("Int64.land", "lean_int64_land", "pure bitwise Int64 AND"),
    ("Int64.lor", "lean_int64_lor", "pure bitwise Int64 OR"),
    ("Int64.xor", "lean_int64_xor", "pure bitwise Int64 XOR"),
    ("Int64.shiftLeft", "lean_int64_shift_left", "pure masked Int64 left shift"),
    ("Int64.shiftRight", "lean_int64_shift_right", "pure masked Int64 right shift"),
    ("Int64.complement", "lean_int64_complement", "pure bitwise Int64 NOT"),
    ("Int64.neg", "lean_int64_neg", "pure wrapping Int64 negation"),
    ("Int64.abs", "lean_int64_abs", "pure wrapping Int64 abs"),
    ("Int64.decEq", "lean_int64_dec_eq", "pure Int64 equality"),
    ("Int64.decLt", "lean_int64_dec_lt", "pure Int64 less-than"),
    ("Int64.decLe", "lean_int64_dec_le", "pure Int64 less-or-equal"),
    ("Int64.toInt8", "lean_int64_to_int8", "pure Int64 to Int8 cast"),
    ("Int64.toInt16", "lean_int64_to_int16", "pure Int64 to Int16 cast"),
    ("Int64.toInt32", "lean_int64_to_int32", "pure Int64 to Int32 cast"),
    ("Int64.toISize", "lean_int64_to_isize", "pure Int64 to ISize cast"),
    ("Int64.toFloat", "lean_int64_to_float", "pure Int64 to Float cast"),
    ("Int64.toFloat32", "lean_int64_to_float32", "pure Int64 to Float32 cast"),
    // ISize pure scalar ops.
    ("ISize.ofNat", "lean_isize_of_nat", "pure Nat to ISize truncation"),
    ("ISize.ofInt", "lean_isize_of_int", "pure Int to ISize truncation"),
    ("ISize.toInt", "lean_isize_to_int", "pure ISize to Int boxing"),
    ("ISize.add", "lean_isize_add", "pure wrapping ISize addition"),
    ("ISize.sub", "lean_isize_sub", "pure wrapping ISize subtraction"),
    ("ISize.mul", "lean_isize_mul", "pure wrapping ISize multiplication"),
    ("ISize.div", "lean_isize_div", "pure total ISize division"),
    ("ISize.mod", "lean_isize_mod", "pure total ISize remainder"),
    ("ISize.land", "lean_isize_land", "pure bitwise ISize AND"),
    ("ISize.lor", "lean_isize_lor", "pure bitwise ISize OR"),
    ("ISize.xor", "lean_isize_xor", "pure bitwise ISize XOR"),
    ("ISize.shiftLeft", "lean_isize_shift_left", "pure masked ISize left shift"),
    ("ISize.shiftRight", "lean_isize_shift_right", "pure masked ISize right shift"),
    ("ISize.complement", "lean_isize_complement", "pure bitwise ISize NOT"),
    ("ISize.neg", "lean_isize_neg", "pure wrapping ISize negation"),
    ("ISize.abs", "lean_isize_abs", "pure wrapping ISize abs"),
    ("ISize.decEq", "lean_isize_dec_eq", "pure ISize equality"),
    ("ISize.decLt", "lean_isize_dec_lt", "pure ISize less-than"),
    ("ISize.decLe", "lean_isize_dec_le", "pure ISize less-or-equal"),
    ("ISize.toInt8", "lean_isize_to_int8", "pure ISize to Int8 cast"),
    ("ISize.toInt16", "lean_isize_to_int16", "pure ISize to Int16 cast"),
    ("ISize.toInt32", "lean_isize_to_int32", "pure ISize to Int32 cast"),
    ("ISize.toInt64", "lean_isize_to_int64", "pure ISize to Int64 cast"),
    ("ISize.toFloat", "lean_isize_to_float", "pure ISize to Float cast"),
    ("ISize.toFloat32", "lean_isize_to_float32", "pure ISize to Float32 cast"),
    // Float & Float32 pure IEEE-754 scalar ops.
    ("Float.add", "lean_float_add", "pure IEEE-754 f64 addition"),
    ("Float.sub", "lean_float_sub", "pure IEEE-754 f64 subtraction"),
    ("Float.mul", "lean_float_mul", "pure IEEE-754 f64 multiplication"),
    ("Float.div", "lean_float_div", "pure IEEE-754 f64 division"),
    ("Float.neg", "lean_float_negate", "pure IEEE-754 f64 negation"),
    ("Float.beq", "lean_float_beq", "pure IEEE-754 f64 equality"),
    ("Float.decLt", "lean_float_decLt", "pure IEEE-754 f64 less-than"),
    ("Float.decLe", "lean_float_decLe", "pure IEEE-754 f64 less-or-equal"),
    ("Float.toBits", "lean_float_to_bits", "pure f64 bitcast to UInt64"),
    ("Float.ofBits", "lean_float_of_bits", "pure UInt64 bitcast to f64"),
    ("Float.toFloat32", "lean_float_to_float32", "pure f64 to f32 cast"),
    ("Float32.add", "lean_float32_add", "pure IEEE-754 f32 addition"),
    ("Float32.sub", "lean_float32_sub", "pure IEEE-754 f32 subtraction"),
    ("Float32.mul", "lean_float32_mul", "pure IEEE-754 f32 multiplication"),
    ("Float32.div", "lean_float32_div", "pure IEEE-754 f32 division"),
    ("Float32.neg", "lean_float32_negate", "pure IEEE-754 f32 negation"),
    ("Float32.beq", "lean_float32_beq", "pure IEEE-754 f32 equality"),
    ("Float32.decLt", "lean_float32_decLt", "pure IEEE-754 f32 less-than"),
    ("Float32.decLe", "lean_float32_decLe", "pure IEEE-754 f32 less-or-equal"),
    ("Float32.toBits", "lean_float32_to_bits", "pure f32 bitcast to UInt32"),
    ("Float32.ofBits", "lean_float32_of_bits", "pure UInt32 bitcast to f32"),
    ("Float32.toFloat", "lean_float32_to_float", "pure f32 to f64 cast"),
];

fn is_pure_scalar_ty(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::USize | Ty::Float | Ty::Float32 | Ty::Erased
    )
}

fn is_pure_total_c_sym(sym: &str) -> bool {
    PURE_TOTAL_C_EXTERNS.iter().any(|&(_, c, _)| c == sym)
}

/// Match only the exact pure scalar inline patterns lowered by `eval_inline_extern` (`#k`,
/// integer literal, or `#a op #b` with `+`, `-`, `*`, `&`, `|`, `^`).
fn is_pure_inline_pattern(pat: &str, arity: usize) -> bool {
    let is_atom = |tok: &str| -> bool {
        let t = tok.trim();
        if let Some(rest) = t.strip_prefix('#') {
            rest.parse::<usize>().is_ok_and(|k| k >= 1 && k <= arity)
        } else {
            t.parse::<i64>().is_ok()
        }
    };
    let trimmed = pat.trim();
    if is_atom(trimmed) {
        return true;
    }
    for op_str in [" + ", " - ", " * ", " & ", " | ", " ^ "] {
        if let Some((lhs, rhs)) = trimmed.split_once(op_str)
            && is_atom(lhs)
            && is_atom(rhs)
        {
            return true;
        }
    }
    false
}

/// Whether an `extern` declaration is admitted to the closed pure-total allowlist.
pub fn is_pure_total_extern(
    name: &ExeName,
    ext_kind: Option<&ExternEntryKind>,
    first_ext_sym: Option<&str>,
    params: &[Ty],
    ret: Ty,
) -> bool {
    // Reject anything in IO/ST/Task/Thunk/exclusivity/debug namespaces outright.
    if name.0.iter().any(|seg| match seg {
        NameSeg::Str(s) => {
            matches!(s.as_str(), "IO" | "ST" | "Task" | "Thunk" | "EIO" | "BaseIO")
                || s.contains("Exclusive")
                || s.contains("dbgTrace")
                || s.contains("panic")
        }
        NameSeg::Num(_) => false,
    }) {
        return false;
    }

    if let Some(sym) = first_ext_sym {
        return is_pure_total_c_sym(sym);
    }
    match ext_kind {
        Some(ExternEntryKind::Standard(sym)) => is_pure_total_c_sym(sym),
        Some(ExternEntryKind::Inline(pat)) => {
            !params.is_empty()
                && params.iter().all(|&ty| is_pure_scalar_ty(ty))
                && is_pure_scalar_ty(ret)
                && is_pure_inline_pattern(pat, params.len())
        }
        _ => false,
    }
}

fn fmt_name_dotted(name: &ExeName) -> String {
    name.0
        .iter()
        .map(|seg| match seg {
            NameSeg::Str(s) => s.clone(),
            NameSeg::Num(k) => k.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn arg_var(a: &Arg) -> Option<u32> {
    match *a {
        Arg::Var(v) => Some(v),
        Arg::Erased => None,
    }
}

fn visit_block_instrs<'a>(b: &'a Block, f: &mut impl FnMut(&'a Instr)) {
    for ins in &b.instrs {
        f(ins);
    }
    if let Term::Case(_, _, _, alts) = b.term.as_ref() {
        for (_, _, ab) in alts {
            visit_block_instrs(ab, f);
        }
    }
}

fn visit_code_instrs<'a>(c: &'a Code, f: &mut impl FnMut(&'a Instr)) {
    visit_block_instrs(&c.body, f);
    for jp in &c.jps {
        visit_block_instrs(&jp.body, f);
    }
}

/// Detect whether a nullary declaration's body is simply `v = Pap(target, []); Ret(Var(v))`.
pub fn detect_closed_pap_target(code: &Code, callees: &[ExeName]) -> Option<ExeName> {
    if !code.jps.is_empty() {
        return None;
    }
    if let (Some(Instr::VDecl(r, _, Expr::Pap(cid, cap))), Term::Ret(Arg::Var(rv))) =
        (code.body.instrs.last(), code.body.term.as_ref())
        && r == rv
        && cap.is_empty()
    {
        return callees.get(*cid as usize).cloned();
    }
    None
}

/// Decoded module declaration handed to `analyze_module_borrow`.
pub struct BorrowDeclInput<'a> {
    pub name: &'a ExeName,
    pub head: &'a DeclHead,
    pub code: Option<&'a Code>,
    pub ext_kind: Option<&'a ExternEntryKind>,
}

/// Finalized per-module borrow analysis results.
pub struct ModuleBorrowAnalysis {
    /// Sorted `(ExeName, FnExcl)` for every declaration in this module (omits `MayTest` entries to
    /// keep deltas compact; absence in world defaults to `FnExcl::MayTest`).
    pub fn_excl: Vec<(ExeName, FnExcl)>,
    /// Sorted `(ExeName, target)` for nullary declarations returning `Pap(target, [])`.
    pub closed_pap: Vec<(ExeName, ExeName)>,
    /// Sorted `(ExeName, BorrowWorkerSummary)` for every finalized, ownership-verified worker.
    pub workers: Vec<(ExeName, BorrowWorkerSummary)>,
    /// Pre-verified rewritten worker `Code` and extra callee table entries per emitted worker.
    pub worker_bodies: FxHashMap<ExeName, (BorrowWorkerSummary, Code, Vec<CalleeTarget>)>,
}

/// Target of a callee ID inside a rewritten `Code` (giving distinct IDs to `@t` vs `@b`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CalleeTarget {
    Normal(ExeName),
    BorrowWorker(ExeName, BorrowWorkerSummary),
}

impl CalleeTarget {
    pub fn name(&self) -> &ExeName {
        match self {
            CalleeTarget::Normal(n) | CalleeTarget::BorrowWorker(n, _) => n,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ClosureInfo {
    Unknown,
    /// Directly holds caller parameter `pi` (`pi < 64`); exact applied arity is tracked in
    /// `ParamAps` and verified against the caller's argument.
    Param(u8),
    /// Known `Pap` with `remaining_arity` (`1..=16`) arguments left to exact saturation.
    KnownPap { remaining_arity: u8, excl: FnExcl },
}

/// Zero-allocation check for stock Lean's three borrowing `Array` getters, returning the array
/// argument index (`1` for `getInternalBorrowed`/`ugetBorrowed`, `2` for `get!InternalBorrowed`).
#[inline]
fn borrowing_array_getter_arg_idx(name: &ExeName) -> Option<usize> {
    match name.0.as_slice() {
        [NameSeg::Str(a), NameSeg::Str(b)] if a == "Array" => match b.as_str() {
            "getInternalBorrowed" | "ugetBorrowed" => Some(1),
            "get!InternalBorrowed" => Some(2),
            _ => None,
        },
        _ => None,
    }
}

/// Compute `FnExcl`, `closed_pap`, and finalized, `ownership::check`-verified borrow workers for
/// one module, consulting ONLY `world` restricted to `allowed_mods` (this module's import closure
/// plus stock base world) and declarations in this module itself.
pub fn analyze_module_borrow(
    decls: &[BorrowDeclInput<'_>],
    callees: &[ExeName],
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    is_stock_core: bool,
) -> ModuleBorrowAnalysis {
    let n = decls.len();
    let mut local_idx: FxHashMap<&ExeName, usize> = FxHashMap::default();
    local_idx.reserve(n);
    for (i, d) in decls.iter().enumerate() {
        local_idx.insert(d.name, i);
    }

    // Collect local nullary closed-term `Pap(target, [])` mappings.
    let mut local_closed_pap: FxHashMap<&ExeName, ExeName> = FxHashMap::default();
    for d in decls {
        if d.head.params.is_empty()
            && let Some(code) = d.code
            && let Some(target) = detect_closed_pap_target(code, callees)
        {
            local_closed_pap.insert(d.name, target);
        }
    }

    // Precompute local orig_borrow bitmasks once.
    let local_orig_borrows: Vec<Option<u64>> = decls
        .iter()
        .map(|d| {
            let ps = &d.head.params;
            if ps.len() > 64 {
                return None;
            }
            let mut m = 0u64;
            for (i, p) in ps.iter().enumerate() {
                if p.borrow {
                    m |= 1u64 << i;
                }
            }
            Some(m)
        })
        .collect();

    // Helper closures for `verify_ownership` / `rewrite_worker_code`.
    let lookup_arity = |name: &ExeName| -> Option<usize> {
        if let Some(&li) = local_idx.get(name) {
            Some(decls[li].head.params.len())
        } else {
            world.arity_in_closure(name, allowed_mods)
        }
    };
    let lookup_orig_borrow = |name: &ExeName| -> Option<u64> {
        if let Some(&li) = local_idx.get(name) {
            local_orig_borrows[li]
        } else {
            world.orig_borrow_in_closure(name, allowed_mods)
        }
    };
    let lookup_sig = |name: &ExeName| -> Option<(Vec<Ty>, Ty)> {
        if let Some(&li) = local_idx.get(name) {
            Some((
                decls[li].head.params.iter().map(|p| p.ty).collect(),
                decls[li].head.ret,
            ))
        } else {
            world.decl_sig_in_closure(name, allowed_mods)
        }
    };

    // Pre-resolve every `cid` in `callees` ONCE into dense `Vec`s so the `FnExcl` fixed point
    // does zero `ExeName` hashing and zero `String`/`ExeName` cloning.
    let ncallees = callees.len();
    let mut cid_local: Vec<Option<usize>> = Vec::with_capacity(ncallees);
    let mut cid_arity: Vec<Option<usize>> = Vec::with_capacity(ncallees);
    let mut cid_ext_excl: Vec<FnExcl> = Vec::with_capacity(ncallees);
    // For nullary closed-term `Pap(target, [])`: `(target_arity, target_local_idx, target_ext_excl)`.
    let mut cid_closed_pap: Vec<Option<(usize, Option<usize>, FnExcl)>> = Vec::with_capacity(ncallees);

    for cn in callees {
        if let Some(&li) = local_idx.get(cn) {
            cid_local.push(Some(li));
            cid_arity.push(Some(decls[li].head.params.len()));
            cid_ext_excl.push(FnExcl::FREE);
            let cp = local_closed_pap.get(cn).and_then(|target| {
                let ta = lookup_arity(target)?;
                let tl = local_idx.get(target).copied();
                let te = if tl.is_some() {
                    FnExcl::FREE
                } else {
                    world.fn_excl_in_closure(target, allowed_mods)
                };
                Some((ta, tl, te))
            });
            cid_closed_pap.push(cp);
        } else {
            cid_local.push(None);
            let (arity, excl, cp_name) = world.callee_borrow_info(cn, allowed_mods);
            cid_arity.push(arity);
            cid_ext_excl.push(excl);
            let cp = cp_name.and_then(|target| {
                let ta = lookup_arity(&target)?;
                let tl = local_idx.get(&target).copied();
                let te = if tl.is_some() {
                    FnExcl::FREE
                } else {
                    world.fn_excl_in_closure(&target, allowed_mods)
                };
                Some((ta, tl, te))
            });
            cid_closed_pap.push(cp);
        }
    }

    // Step 1: Intra-module fixed point for whole-function `FnExcl`.
    let mut local_excl: Vec<FnExcl> = vec![FnExcl::FREE; n];
    let mut local_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut needs_var_ci = vec![false; n];

    // Fast single pre-pass: classify externs, immediately mark decls with direct mutation/reset/
    // unknown-callee/`MayTest`-external-callee as `MayTest`, and record local call deps for the
    // remaining decls so later iterations skip unaffected decls completely.
    for (i, d) in decls.iter().enumerate() {
        if d.head.params.len() > 64 {
            local_excl[i] = FnExcl::MayTest;
            continue;
        }
        if d.head.ext.is_some() || d.code.is_none() {
            let ptys: Vec<Ty> = d.head.params.iter().map(|p| p.ty).collect();
            let first_sym = d.head.ext.as_ref().and_then(|v| v.first()).map(String::as_str);
            local_excl[i] = if is_pure_total_extern(d.name, d.ext_kind, first_sym, &ptys, d.head.ret)
            {
                FnExcl::FREE
            } else {
                FnExcl::MayTest
            };
            continue;
        }
        let code = d.code.unwrap();
        let mut is_may = false;
        let mut has_ap = false;
        let mut has_cmask_dep = false;
        let mut deps: Vec<usize> = Vec::new();
        visit_code_instrs(code, &mut |ins| {
            if is_may {
                return;
            }
            match ins {
                Instr::VDecl(_, _, Expr::Reset(..) | Expr::Reuse(..) | Expr::IsShared(..))
                | Instr::Set(..)
                | Instr::SetTag(..)
                | Instr::USet(..)
                | Instr::SSet(..)
                | Instr::Del(..) => {
                    is_may = true;
                }
                Instr::VDecl(_, _, Expr::Ap(..)) => {
                    has_ap = true;
                }
                Instr::VDecl(_, _, Expr::Pap(cid, _)) => {
                    if let Some(Some(li)) = cid_local.get(*cid as usize)
                        && !deps.contains(li)
                    {
                        deps.push(*li);
                    }
                }
                Instr::VDecl(_, _, Expr::Fap(cid, args)) => {
                    let ci = *cid as usize;
                    let Some(Some(arity)) = cid_arity.get(ci) else {
                        is_may = true;
                        return;
                    };
                    if *arity != args.len() || args.len() > 64 {
                        is_may = true;
                        return;
                    }
                    if let Some(li) = cid_local[ci] {
                        if !deps.contains(&li) {
                            deps.push(li);
                        }
                        if !args.is_empty() {
                            has_cmask_dep = true;
                        }
                    } else {
                        match cid_ext_excl[ci] {
                            FnExcl::MayTest => is_may = true,
                            FnExcl::OnlyVia(p) if p.is_empty() => {}
                            FnExcl::OnlyVia(_) => has_cmask_dep = true,
                        }
                    }
                    if args.is_empty()
                        && let Some((_, Some(tl), _)) = cid_closed_pap[ci]
                        && !deps.contains(&tl)
                    {
                        deps.push(tl);
                    }
                }
                _ => {}
            }
        });
        if is_may {
            local_excl[i] = FnExcl::MayTest;
        } else {
            local_deps[i] = deps;
            needs_var_ci[i] = has_ap || has_cmask_dep;
        }
    }

    // Build reverse dependency edges so only decls whose callees changed are re-evaluated.
    let mut rev_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, deps) in local_deps.iter().enumerate() {
        for &dep in deps {
            rev_deps[dep].push(i);
        }
    }
    let mut dirty: Vec<bool> = (0..n)
        .map(|i| local_excl[i] != FnExcl::MayTest && decls[i].code.is_some() && decls[i].head.ext.is_none())
        .collect();
    let mut next_dirty = vec![false; n];

    // Monotone fixed point: each `local_excl[i]` can only grow `ParamAps.len` (0..=4) or
    // transition to `MayTest` (at most 5 changes per declaration), so this always converges.
    loop {
        let mut changed = false;
        next_dirty.fill(false);
        for (i, d) in decls.iter().enumerate() {
            if !dirty[i] || local_excl[i] == FnExcl::MayTest {
                continue;
            }
            let Some(code) = d.code else { continue };
            let nvars = code.nvars as usize;

            let mut cur = FnExcl::FREE;
            if !needs_var_ci[i] {
                // Fast path: no `Ap` and no non-empty `OnlyVia` callee dependency — only propagate
                // `MayTest` from local callees.
                for &dep in &local_deps[i] {
                    if local_excl[dep] == FnExcl::MayTest {
                        cur = FnExcl::MayTest;
                        break;
                    }
                }
            } else {
                let mut var_ci = vec![ClosureInfo::Unknown; nvars];
                for (pi, &px) in code.params.iter().enumerate() {
                    if pi < 64 && (px as usize) < nvars {
                        var_ci[px as usize] = ClosureInfo::Param(pi as u8);
                    }
                }

                let check_closure_arg = |info: ClosureInfo, req_arity: u8| -> FnExcl {
                    match info {
                        ClosureInfo::Param(pi) => FnExcl::only_via_one(pi, req_arity),
                        ClosureInfo::KnownPap {
                            remaining_arity,
                            excl,
                        } if remaining_arity == req_arity => excl,
                        _ => FnExcl::MayTest,
                    }
                };

                let eval_pap_resolved = |arity: usize,
                                         target_excl: FnExcl,
                                         captured: &[Arg],
                                         var_ci: &[ClosureInfo]|
                 -> ClosureInfo {
                    if arity > 64 || captured.len() >= arity {
                        return ClosureInfo::Unknown;
                    }
                    let rem = arity - captured.len();
                    if rem == 0 || rem > 16 {
                        return ClosureInfo::Unknown;
                    }
                    match target_excl {
                        FnExcl::MayTest => ClosureInfo::Unknown,
                        FnExcl::OnlyVia(paps) => {
                            let mut out = FnExcl::FREE;
                            for &(cj, req_arity) in paps.slice() {
                                let cju = cj as usize;
                                if cju < captured.len() {
                                    if let Some(cv) = arg_var(&captured[cju]) {
                                        let cvi = cv as usize;
                                        if cvi < var_ci.len() {
                                            out = out.join(check_closure_arg(var_ci[cvi], req_arity));
                                            if out == FnExcl::MayTest {
                                                return ClosureInfo::Unknown;
                                            }
                                        } else {
                                            return ClosureInfo::Unknown;
                                        }
                                    } else {
                                        return ClosureInfo::Unknown;
                                    }
                                } else {
                                    return ClosureInfo::Unknown;
                                }
                            }
                            ClosureInfo::KnownPap {
                                remaining_arity: rem as u8,
                                excl: out,
                            }
                        }
                    }
                };

                for _ in 0..16 {
                    let mut cchg = false;
                    visit_code_instrs(code, &mut |ins| {
                        if let Instr::VDecl(y, _, expr) = ins {
                            let yi = *y as usize;
                            if yi >= nvars {
                                return;
                            }
                            let nc = match expr {
                                Expr::Pap(cid, cap) => {
                                    let ci = *cid as usize;
                                    if let Some(Some(arity)) = cid_arity.get(ci) {
                                        let texcl = match cid_local[ci] {
                                            Some(li) => local_excl[li],
                                            None => cid_ext_excl[ci],
                                        };
                                        eval_pap_resolved(*arity, texcl, cap, &var_ci)
                                    } else {
                                        ClosureInfo::Unknown
                                    }
                                }
                                Expr::Fap(cid, args) if args.is_empty() => {
                                    let ci = *cid as usize;
                                    if let Some(Some((ta, tl, te))) = cid_closed_pap.get(ci) {
                                        let texcl = match tl {
                                            Some(li) => local_excl[*li],
                                            None => *te,
                                        };
                                        eval_pap_resolved(*ta, texcl, &[], &var_ci)
                                    } else {
                                        ClosureInfo::Unknown
                                    }
                                }
                                _ => ClosureInfo::Unknown,
                            };
                            if nc != ClosureInfo::Unknown && var_ci[yi] != nc {
                                var_ci[yi] = nc;
                                cchg = true;
                            }
                        }
                    });
                    if !cchg {
                        break;
                    }
                }

                visit_code_instrs(code, &mut |ins| {
                    if cur == FnExcl::MayTest {
                        return;
                    }
                    match ins {
                        Instr::VDecl(_, _, Expr::Ap(c, ap_args)) => {
                            let ci = *c as usize;
                            if ci >= var_ci.len() || ap_args.is_empty() || ap_args.len() > 16 {
                                cur = FnExcl::MayTest;
                                return;
                            }
                            cur = cur.join(check_closure_arg(var_ci[ci], ap_args.len() as u8));
                        }
                        Instr::VDecl(_, _, Expr::Fap(cid, args)) => {
                            let ci = *cid as usize;
                            let cexcl = match cid_local[ci] {
                                Some(li) => local_excl[li],
                                None => cid_ext_excl[ci],
                            };
                            match cexcl {
                                FnExcl::MayTest => cur = FnExcl::MayTest,
                                FnExcl::OnlyVia(paps) => {
                                    for &(cj, req_arity) in paps.slice() {
                                        if let Some(Some(cv)) = args.get(cj as usize).map(arg_var) {
                                            let cvi = cv as usize;
                                            if cvi < var_ci.len() {
                                                cur = cur.join(check_closure_arg(var_ci[cvi], req_arity));
                                            } else {
                                                cur = FnExcl::MayTest;
                                            }
                                        } else {
                                            cur = FnExcl::MayTest;
                                        }
                                        if cur == FnExcl::MayTest {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                });
            }

            let joined = local_excl[i].join(cur);
            if joined != local_excl[i] {
                local_excl[i] = joined;
                changed = true;
                for &caller in &rev_deps[i] {
                    next_dirty[caller] = true;
                }
            }
        }
        if !changed {
            break;
        }
        std::mem::swap(&mut dirty, &mut next_dirty);
    }

    let mut fn_excl_out: Vec<(ExeName, FnExcl)> = decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| (local_excl[i] != FnExcl::MayTest).then(|| (d.name.clone(), local_excl[i])))
        .collect();
    fn_excl_out.sort_by(|a, b| a.0.cmp(&b.0));

    let mut closed_pap_out: Vec<(ExeName, ExeName)> = local_closed_pap
        .iter()
        .map(|(&k, v)| (k.clone(), v.clone()))
        .collect();
    closed_pap_out.sort_by(|a, b| a.0.cmp(&b.0));

    if is_stock_core {
        return ModuleBorrowAnalysis {
            fn_excl: fn_excl_out,
            closed_pap: closed_pap_out,
            workers: Vec::new(),
            worker_bodies: FxHashMap::default(),
        };
    }

    // Step 2: Candidate newly-borrowed parameter bitmasks for local user functions.
    let mut cand_masks: Vec<Option<BorrowWorkerSummary>> = vec![None; n];
    for (i, d) in decls.iter().enumerate() {
        let arity = d.head.params.len();
        if d.head.ext.is_some()
            || d.code.is_none()
            || d.name.is_closed_term()
            || d.name.is_boxed()
            || arity == 0
            || arity > 16
            || !local_excl[i].is_free()
        {
            continue;
        }
        let code = d.code.unwrap();
        let orig_borrow = local_orig_borrows[i].unwrap_or(0);
        let add_mask = compute_candidate_add_mask(
            d.name,
            d.head,
            code,
            callees,
            &lookup_arity,
            &lookup_orig_borrow,
        );
        if add_mask != 0 {
            cand_masks[i] = Some(BorrowWorkerSummary {
                orig_borrow,
                add_borrow: add_mask,
            });
        }
    }

    // Step 3: Rewrite, prune zero-savings candidates/cycles BEFORE calling `ownership::check`,
    // and verify surviving workers with `lean_rt::ownership::check == Ok(true)`. Cache verified
    // workers across iterations and only invalidate a worker if one of its own redirected local
    // callees was dropped.
    let mut finalized: Vec<Option<BorrowWorkerSummary>> = cand_masks;
    let mut verified_bodies: FxHashMap<ExeName, (BorrowWorkerSummary, Code, Vec<CalleeTarget>)> =
        FxHashMap::default();
    let mut verified_local_deps: Vec<Vec<usize>> = vec![Vec::new(); n];

    loop {
        let mut local_workers_map: FxHashMap<&ExeName, BorrowWorkerSummary> = FxHashMap::default();
        for (i, d) in decls.iter().enumerate() {
            if let Some(s) = finalized[i] {
                local_workers_map.insert(d.name, s);
            }
        }
        let lookup_worker = |name: &ExeName| -> Option<BorrowWorkerSummary> {
            if let Some(&s) = local_workers_map.get(name) {
                Some(s)
            } else {
                world.borrow_worker_in_closure(name, allowed_mods)
            }
        };

        // 3a. Rewrite all not-yet-verified candidates and collect savings + forwarding edges.
        let mut direct_savings = vec![false; n];
        let mut fwd_deps: Vec<Vec<ExeName>> = (0..n).map(|_| Vec::new()).collect();
        let mut pending: Vec<Option<(BorrowWorkerSummary, Code, Vec<CalleeTarget>, Vec<usize>)>> =
            (0..n).map(|_| None).collect();
        let mut dropped_any = false;

        for (i, d) in decls.iter().enumerate() {
            let Some(summary) = finalized[i] else { continue };
            if verified_bodies.contains_key(d.name) {
                // Already verified with still-valid local deps; preserve its savings status.
                direct_savings[i] = true;
                continue;
            }
            let code = d.code.unwrap();
            let Some((rewritten, targets, has_direct, redirects)) = rewrite_worker_code(
                d.name,
                d.head,
                code,
                callees,
                summary,
                &lookup_arity,
                &lookup_orig_borrow,
                &lookup_worker,
            ) else {
                finalized[i] = None;
                dropped_any = true;
                continue;
            };
            if !has_direct && redirects.is_empty() {
                finalized[i] = None;
                dropped_any = true;
                continue;
            }
            let local_dep_ids: Vec<usize> = redirects
                .iter()
                .filter_map(|dep| local_idx.get(dep).copied())
                .collect();
            direct_savings[i] = has_direct;
            fwd_deps[i] = redirects;
            pending[i] = Some((summary, rewritten, targets, local_dep_ids));
        }

        // 3b. Propagate real RC savings across zero-overhead forwarding wrappers BEFORE running
        // expensive `ownership::check`, dropping unprofitable wrappers and witnessless cycles.
        let mut has_savings = direct_savings;
        for _ in 0..n.max(1) {
            let mut chg = false;
            for i in 0..n {
                if has_savings[i] || finalized[i].is_none() {
                    continue;
                }
                let reaches_savings = fwd_deps[i].iter().any(|dep| match local_idx.get(dep) {
                    Some(&di) => has_savings[di],
                    None => true,
                });
                if reaches_savings {
                    has_savings[i] = true;
                    chg = true;
                }
            }
            if !chg {
                break;
            }
        }
        let mut newly_dropped: Vec<usize> = Vec::new();
        for i in 0..n {
            if finalized[i].is_some() && !has_savings[i] {
                finalized[i] = None;
                newly_dropped.push(i);
                dropped_any = true;
            }
        }

        // 3c. Run `ownership::check` ONLY on profitable surviving pending candidates.
        for (i, d) in decls.iter().enumerate() {
            if finalized[i].is_none() {
                continue;
            }
            let Some((summary, rewritten, targets, local_dep_ids)) = pending[i].take() else {
                continue;
            };
            let worker_params: Vec<Param> = d
                .head
                .params
                .iter()
                .enumerate()
                .map(|(pi, p)| Param {
                    x: p.x,
                    ty: p.ty,
                    borrow: p.borrow || ((summary.add_borrow & (1u64 << pi)) != 0),
                })
                .collect();
            if !verify_ownership(
                &rewritten,
                &worker_params,
                &targets,
                &lookup_sig,
                &lookup_orig_borrow,
            ) {
                finalized[i] = None;
                newly_dropped.push(i);
                dropped_any = true;
                continue;
            }
            verified_local_deps[i] = local_dep_ids;
            verified_bodies.insert(d.name.clone(), (summary, rewritten, targets));
        }

        if !dropped_any {
            break;
        }
        // Only invalidate already-verified workers that depended on a dropped local worker.
        if !newly_dropped.is_empty() {
            for (i, d) in decls.iter().enumerate() {
                if finalized[i].is_some()
                    && verified_bodies.contains_key(d.name)
                    && verified_local_deps[i]
                        .iter()
                        .any(|dep| newly_dropped.contains(dep))
                {
                    verified_bodies.remove(d.name);
                    verified_local_deps[i].clear();
                }
            }
        }
    }

    let mut workers_out: Vec<(ExeName, BorrowWorkerSummary)> = decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| finalized[i].map(|s| (d.name.clone(), s)))
        .collect();
    workers_out.sort_by(|a, b| a.0.cmp(&b.0));

    ModuleBorrowAnalysis {
        fn_excl: fn_excl_out,
        closed_pap: closed_pap_out,
        workers: workers_out,
        worker_bodies: verified_bodies,
    }
}

/// Fast emission-time reconstruction of already-finalized local borrow workers (computed once in
/// `extract_world_delta_with_borrow` / cached in `.o.world`), skipping module-wide `FnExcl` and
/// candidate discovery completely while still verifying every rewritten worker with
/// `lean_rt::ownership::check == Ok(true)`.
pub fn rewrite_precomputed_workers(
    decls: &[BorrowDeclInput<'_>],
    callees: &[ExeName],
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    precomputed: &[(ExeName, BorrowWorkerSummary)],
) -> FxHashMap<ExeName, (BorrowWorkerSummary, Code, Vec<CalleeTarget>)> {
    if precomputed.is_empty() {
        return FxHashMap::default();
    }
    let mut local_idx: FxHashMap<&ExeName, usize> = FxHashMap::default();
    for (i, d) in decls.iter().enumerate() {
        local_idx.insert(d.name, i);
    }
    let mut local_workers_map: FxHashMap<&ExeName, BorrowWorkerSummary> = FxHashMap::default();
    for (n, ws) in precomputed {
        local_workers_map.insert(n, *ws);
    }
    let lookup_arity = |name: &ExeName| -> Option<usize> {
        if let Some(&li) = local_idx.get(name) {
            Some(decls[li].head.params.len())
        } else {
            world.arity_in_closure(name, allowed_mods)
        }
    };
    let lookup_orig_borrow = |name: &ExeName| -> Option<u64> {
        if let Some(&li) = local_idx.get(name) {
            let ps = &decls[li].head.params;
            if ps.len() > 64 {
                return None;
            }
            let mut m = 0u64;
            for (i, p) in ps.iter().enumerate() {
                if p.borrow {
                    m |= 1u64 << i;
                }
            }
            Some(m)
        } else {
            world.orig_borrow_in_closure(name, allowed_mods)
        }
    };
    let lookup_sig = |name: &ExeName| -> Option<(Vec<Ty>, Ty)> {
        if let Some(&li) = local_idx.get(name) {
            Some((
                decls[li].head.params.iter().map(|p| p.ty).collect(),
                decls[li].head.ret,
            ))
        } else {
            world.decl_sig_in_closure(name, allowed_mods)
        }
    };
    let lookup_worker = |name: &ExeName| -> Option<BorrowWorkerSummary> {
        if let Some(&s) = local_workers_map.get(name) {
            Some(s)
        } else {
            world.borrow_worker_in_closure(name, allowed_mods)
        }
    };

    let mut out = FxHashMap::default();
    for (wname, summary) in precomputed {
        let Some(&li) = local_idx.get(wname) else {
            continue;
        };
        let d = &decls[li];
        let Some(code) = d.code else { continue };
        let Some((rewritten, targets, _, _)) = rewrite_worker_code(
            d.name,
            d.head,
            code,
            callees,
            *summary,
            &lookup_arity,
            &lookup_orig_borrow,
            &lookup_worker,
        ) else {
            continue;
        };
        let worker_params: Vec<Param> = d
            .head
            .params
            .iter()
            .enumerate()
            .map(|(pi, p)| Param {
                x: p.x,
                ty: p.ty,
                borrow: p.borrow || ((summary.add_borrow & (1u64 << pi)) != 0),
            })
            .collect();
        if verify_ownership(
            &rewritten,
            &worker_params,
            &targets,
            &lookup_sig,
            &lookup_orig_borrow,
        ) {
            out.insert(wname.clone(), (*summary, rewritten, targets));
        }
    }
    out
}

fn compute_derived(code: &Code, def_count: &[u32], seed_vars: &[u32]) -> Vec<bool> {
    let nvars = code.nvars as usize;
    let mut derived = vec![false; nvars];
    for &v in seed_vars {
        if (v as usize) < nvars && def_count[v as usize] == 1 {
            derived[v as usize] = true;
        }
    }
    loop {
        let mut chg = false;
        visit_code_instrs(code, &mut |ins| {
            if let Instr::VDecl(y, ty, Expr::Proj(_, x)) = ins {
                let yi = *y as usize;
                let xi = *x as usize;
                if yi < nvars
                    && !derived[yi]
                    && ty.is_obj()
                    && def_count[yi] == 1
                    && xi < nvars
                    && derived[xi]
                {
                    derived[yi] = true;
                    chg = true;
                }
            }
        });
        if !chg {
            break;
        }
    }
    derived
}

fn compute_def_counts(code: &Code) -> Vec<u32> {
    let nvars = code.nvars as usize;
    let mut def_count = vec![0u32; nvars];
    for &px in &code.params {
        if (px as usize) < nvars {
            def_count[px as usize] += 1;
        }
    }
    for jp in &code.jps {
        for p in &jp.params {
            if (p.x as usize) < nvars {
                def_count[p.x as usize] += 1;
            }
        }
    }
    visit_code_instrs(code, &mut |ins| {
        if let Instr::VDecl(y, _, _) = ins
            && (*y as usize) < nvars
        {
            def_count[*y as usize] += 1;
        }
    });
    def_count
}

fn compute_candidate_add_mask(
    fname: &ExeName,
    head: &DeclHead,
    code: &Code,
    callees: &[ExeName],
    lookup_arity: &dyn Fn(&ExeName) -> Option<usize>,
    lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
) -> u64 {
    let def_count = compute_def_counts(code);
    let nvars = code.nvars as usize;
    let mut mask = 0u64;

    for (pi, p) in head.params.iter().enumerate() {
        if p.borrow || !p.ty.is_obj() {
            continue;
        }
        let pvar = code.params[pi];
        if (pvar as usize) >= nvars || def_count[pvar as usize] != 1 {
            continue;
        }
        let derived = compute_derived(code, &def_count, &[pvar]);
        let mut ok = true;

        fn check_block(
            b: &Block,
            fname: &ExeName,
            pi: usize,
            derived: &[bool],
            callees: &[ExeName],
            lookup_arity: &dyn Fn(&ExeName) -> Option<usize>,
            lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
            ok: &mut bool,
        ) {
            let len = b.instrs.len();
            for (k, ins) in b.instrs.iter().enumerate() {
                if !*ok {
                    return;
                }
                let is_self_tail = k + 1 == len
                    && matches!(ins, Instr::VDecl(r, _, Expr::Fap(cid, _))
                        if callees.get(*cid as usize) == Some(fname)
                        && matches!(b.term.as_ref(), Term::Ret(Arg::Var(rv)) if rv == r));
                match ins {
                    Instr::VDecl(_, _, Expr::Reset(_, x) | Expr::Reuse(x, _, _, _) | Expr::IsShared(x))
                    | Instr::Set(x, _, _)
                    | Instr::SetTag(x, _)
                    | Instr::USet(x, _, _)
                    | Instr::SSet(x, _, _, _, _)
                    | Instr::Del(x) => {
                        if (*x as usize) < derived.len() && derived[*x as usize] {
                            *ok = false;
                            return;
                        }
                    }
                    Instr::VDecl(_, _, Expr::Fap(cid, args)) => {
                        if is_self_tail {
                            let valid_self_arg = args.get(pi).and_then(arg_var).is_some_and(|v| {
                                (v as usize) < derived.len() && derived[v as usize]
                            });
                            if !valid_self_arg {
                                *ok = false;
                                return;
                            }
                        }
                        let touches_derived = args.iter().any(|a| {
                            arg_var(a)
                                .is_some_and(|v| (v as usize) < derived.len() && derived[v as usize])
                        });
                        if touches_derived {
                            let Some(cn) = callees.get(*cid as usize) else {
                                *ok = false;
                                return;
                            };
                            let Some(arity) = lookup_arity(cn) else {
                                *ok = false;
                                return;
                            };
                            if arity != args.len() || args.len() > 64 || lookup_orig_borrow(cn).is_none() {
                                *ok = false;
                                return;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Term::Case(_, _, _, alts) = b.term.as_ref() {
                for (_, _, ab) in alts {
                    check_block(
                        ab,
                        fname,
                        pi,
                        derived,
                        callees,
                        lookup_arity,
                        lookup_orig_borrow,
                        ok,
                    );
                }
            }
        }

        check_block(
            &code.body,
            fname,
            pi,
            &derived,
            callees,
            lookup_arity,
            lookup_orig_borrow,
            &mut ok,
        );
        for jp in &code.jps {
            check_block(
                &jp.body,
                fname,
                pi,
                &derived,
                callees,
                lookup_arity,
                lookup_orig_borrow,
                &mut ok,
            );
        }
        if ok {
            mask |= 1u64 << pi;
        }
    }
    mask
}

/// Rewrite `code` into a borrowed-argument worker body for `summary`.
///
/// Returns `(rewritten_code, callee_targets, direct_savings, redirected_worker_callees)` or
/// `None` if an unknown callee contract is encountered.
fn rewrite_worker_code(
    fname: &ExeName,
    head: &DeclHead,
    code: &Code,
    callees: &[ExeName],
    summary: BorrowWorkerSummary,
    lookup_arity: &dyn Fn(&ExeName) -> Option<usize>,
    lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
    lookup_worker: &dyn Fn(&ExeName) -> Option<BorrowWorkerSummary>,
) -> Option<(Code, Vec<CalleeTarget>, bool, Vec<ExeName>)> {
    let def_count = compute_def_counts(code);
    let seed_vars: Vec<u32> = head
        .params
        .iter()
        .enumerate()
        .filter_map(|(pi, _)| ((summary.add_borrow & (1u64 << pi)) != 0).then(|| code.params[pi]))
        .collect();
    let derived = compute_derived(code, &def_count, &seed_vars);

    // Track variables already borrowed in the worker: newly-borrowed `derived(P)` plus originally
    // borrowed parameters and their projections (they stay live across calls with 0 post-call dec).
    let orig_seed: Vec<u32> = head
        .params
        .iter()
        .enumerate()
        .filter_map(|(pi, p)| p.borrow.then(|| code.params[pi]))
        .collect();
    let orig_borrowed_derived = compute_derived(code, &def_count, &orig_seed);
    let is_worker_borrowed = |v: u32| -> bool {
        let vi = v as usize;
        vi < derived.len() && (derived[vi] || orig_borrowed_derived[vi])
    };

    let mut targets: Vec<CalleeTarget> = callees.iter().cloned().map(CalleeTarget::Normal).collect();
    let mut worker_id_map: FxHashMap<(ExeName, BorrowWorkerSummary), u32> = FxHashMap::default();
    let mut intern_worker = |targets: &mut Vec<CalleeTarget>,
                             name: ExeName,
                             ws: BorrowWorkerSummary|
     -> u32 {
        if let Some(&id) = worker_id_map.get(&(name.clone(), ws)) {
            id
        } else {
            let id = targets.len() as u32;
            targets.push(CalleeTarget::BorrowWorker(name.clone(), ws));
            worker_id_map.insert((name, ws), id);
            id
        }
    };

    let mut old_rc = 0usize;
    let mut new_rc = 0usize;
    let mut self_tail_rc = false;
    let mut redirected_callees: Vec<ExeName> = Vec::new();

    let mut add_incs = |out: &mut Vec<Instr>, vars: &[u32], new_rc: &mut usize| {
        if vars.is_empty() {
            return;
        }
        // Aggregate repeated occurrences of the same variable in one instruction operand list.
        let mut counts: Vec<(u32, u32)> = Vec::new();
        for &v in vars {
            if let Some(entry) = counts.iter_mut().find(|(k, _)| *k == v) {
                entry.1 += 1;
            } else {
                counts.push((v, 1));
            }
        }
        for (v, n) in counts {
            out.push(Instr::Inc(v, n, true));
            *new_rc += 1;
        }
    };

    #[allow(clippy::too_many_arguments)]
    fn rewrite_block(
        b: &Block,
        fname: &ExeName,
        code_jps: &[lean_rt::ir::JoinPoint],
        summary: BorrowWorkerSummary,
        derived: &[bool],
        is_worker_borrowed: &dyn Fn(u32) -> bool,
        callees: &[ExeName],
        lookup_arity: &dyn Fn(&ExeName) -> Option<usize>,
        lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
        lookup_worker: &dyn Fn(&ExeName) -> Option<BorrowWorkerSummary>,
        targets: &mut Vec<CalleeTarget>,
        intern_worker: &mut dyn FnMut(&mut Vec<CalleeTarget>, ExeName, BorrowWorkerSummary) -> u32,
        add_incs: &mut dyn FnMut(&mut Vec<Instr>, &[u32], &mut usize),
        old_rc: &mut usize,
        new_rc: &mut usize,
        self_tail_rc: &mut bool,
        redirected_callees: &mut Vec<ExeName>,
    ) -> Option<Block> {
        let mut out_instrs = Vec::with_capacity(b.instrs.len());
        let len = b.instrs.len();
        let is_derived = |v: u32| (v as usize) < derived.len() && derived[v as usize];

        for (k, ins) in b.instrs.iter().enumerate() {
            let is_self_tail = k + 1 == len
                && matches!(ins, Instr::VDecl(r, _, Expr::Fap(cid, _))
                    if callees.get(*cid as usize) == Some(fname)
                    && matches!(b.term.as_ref(), Term::Ret(Arg::Var(rv)) if rv == r));

            match ins {
                Instr::Inc(x, _, _) | Instr::Dec(x, _, _) if is_derived(*x) => {
                    *old_rc += 1;
                    // Strip existing RC on derived(P).
                }
                Instr::VDecl(y, ty, Expr::Fap(cid, args)) => {
                    let cn = callees.get(*cid as usize)?;
                    if is_self_tail {
                        *self_tail_rc = true;
                        let wid = intern_worker(targets, fname.clone(), summary);
                        let eff_b = summary.eff_borrow();
                        let mut consume = Vec::new();
                        for (ai, a) in args.iter().enumerate() {
                            if let Some(v) = arg_var(a)
                                && is_derived(v)
                                && (ai >= 64 || (eff_b & (1u64 << ai)) == 0)
                            {
                                consume.push(v);
                            }
                        }
                        add_incs(&mut out_instrs, &consume, new_rc);
                        out_instrs.push(Instr::VDecl(*y, *ty, Expr::Fap(wid, args.clone())));
                    } else {
                        // Check if callee has a borrow worker whose newly-borrowed slots are ALL
                        // already borrowed in this worker (`derived`, whose `Inc`/`Dec` were
                        // stripped, or `orig_borrowed_derived`, where a matching preceding `Inc`
                        // must be cancelled so no leaked ref remains).
                        let mut cancel_inc_at: Vec<usize> = Vec::new();
                        let mut inc_win_start = out_instrs.len();
                        let redirect = if let Some(ws) = lookup_worker(cn) {
                            while inc_win_start > 0
                                && matches!(out_instrs[inc_win_start - 1], Instr::Inc(_, _, _))
                            {
                                inc_win_start -= 1;
                            }
                            let mut inc_rem: Vec<(usize, u32, u32)> = (inc_win_start..out_instrs.len())
                                .filter_map(|pos| match out_instrs[pos] {
                                    Instr::Inc(v, n, _) => Some((pos, v, n.max(1))),
                                    _ => None,
                                })
                                .collect();
                            let mut ok = true;
                            for (ai, a) in args.iter().enumerate() {
                                if ai >= 64 || (ws.add_borrow & (1u64 << ai)) == 0 {
                                    continue;
                                }
                                let Some(v) = arg_var(a) else {
                                    ok = false;
                                    break;
                                };
                                if is_derived(v) {
                                    continue;
                                }
                                if !is_worker_borrowed(v) {
                                    ok = false;
                                    break;
                                }
                                // `v` is derived from an originally-borrowed param: Lean emitted
                                // an `Inc(v)` before this originally-owned slot; cancel it rather
                                // than leaving an unconsumed reference.
                                let mut matched = false;
                                for entry in inc_rem.iter_mut().rev() {
                                    if entry.1 == v && entry.2 > 0 {
                                        entry.2 -= 1;
                                        cancel_inc_at.push(entry.0);
                                        matched = true;
                                        break;
                                    }
                                }
                                if !matched {
                                    ok = false;
                                    break;
                                }
                            }
                            ok.then_some(ws)
                        } else {
                            None
                        };

                        let (new_cid, eff_b) = if let Some(ws) = redirect {
                            if !cancel_inc_at.is_empty() {
                                for pos in cancel_inc_at {
                                    if let Instr::Inc(_, ref mut n, _) = out_instrs[pos] {
                                        *n = n.saturating_sub(1);
                                        *old_rc += 1;
                                    }
                                }
                                let mut idx_rm = out_instrs.len();
                                while idx_rm > inc_win_start {
                                    idx_rm -= 1;
                                    if matches!(out_instrs[idx_rm], Instr::Inc(_, 0, _)) {
                                        out_instrs.remove(idx_rm);
                                    }
                                }
                            }
                            let wid = intern_worker(targets, cn.clone(), ws);
                            if cn != fname && !redirected_callees.contains(cn) {
                                redirected_callees.push(cn.clone());
                            }
                            (wid, ws.eff_borrow())
                        } else {
                            let arity = lookup_arity(cn);
                            let ob = lookup_orig_borrow(cn);
                            let touches_d = args.iter().any(|a| arg_var(a).is_some_and(is_derived));
                            if touches_d {
                                if arity != Some(args.len()) || args.len() > 64 {
                                    return None;
                                }
                                (*cid, ob?)
                            } else {
                                (*cid, ob.unwrap_or(0))
                            }
                        };

                        let mut consume = Vec::new();
                        for (ai, a) in args.iter().enumerate() {
                            if let Some(v) = arg_var(a)
                                && is_derived(v)
                                && (ai >= 64 || (eff_b & (1u64 << ai)) == 0)
                            {
                                consume.push(v);
                            }
                        }
                        add_incs(&mut out_instrs, &consume, new_rc);
                        out_instrs.push(Instr::VDecl(*y, *ty, Expr::Fap(new_cid, args.clone())));
                    }
                }
                Instr::VDecl(_, _, Expr::Ctor(_, ys) | Expr::Reuse(_, _, _, ys) | Expr::Pap(_, ys)) => {
                    let consume: Vec<u32> = ys
                        .iter()
                        .filter_map(arg_var)
                        .filter(|&v| is_derived(v))
                        .collect();
                    add_incs(&mut out_instrs, &consume, new_rc);
                    out_instrs.push(ins.clone());
                }
                Instr::VDecl(_, _, Expr::Ap(c, ys)) => {
                    // Charge the applied closure itself as well as its arguments!
                    let mut consume = Vec::new();
                    if is_derived(*c) {
                        consume.push(*c);
                    }
                    for a in ys {
                        if let Some(v) = arg_var(a)
                            && is_derived(v)
                        {
                            consume.push(v);
                        }
                    }
                    add_incs(&mut out_instrs, &consume, new_rc);
                    out_instrs.push(ins.clone());
                }
                Instr::Set(_, _, y) => {
                    if let Some(v) = arg_var(y)
                        && is_derived(v)
                    {
                        add_incs(&mut out_instrs, &[v], new_rc);
                    }
                    out_instrs.push(ins.clone());
                }
                _ => out_instrs.push(ins.clone()),
            }
        }

        let new_term = match b.term.as_ref() {
            Term::Case(n, x, ty, alts) => {
                let mut new_alts = Vec::with_capacity(alts.len());
                for (c, objs, ab) in alts {
                    let nb = rewrite_block(
                        ab,
                        fname,
                        code_jps,
                        summary,
                        derived,
                        is_worker_borrowed,
                        callees,
                        lookup_arity,
                        lookup_orig_borrow,
                        lookup_worker,
                        targets,
                        intern_worker,
                        add_incs,
                        old_rc,
                        new_rc,
                        self_tail_rc,
                        redirected_callees,
                    )?;
                    new_alts.push((c.clone(), *objs, nb));
                }
                Term::Case(n.clone(), *x, *ty, new_alts)
            }
            Term::Ret(a) => {
                if let Some(v) = arg_var(a)
                    && is_derived(v)
                {
                    add_incs(&mut out_instrs, &[v], new_rc);
                }
                Term::Ret(*a)
            }
            Term::Jmp(ji, args) => {
                let jp = code_jps.get(*ji as usize)?;
                let mut consume = Vec::new();
                for (p, a) in jp.params.iter().zip(args.iter()) {
                    if !p.borrow
                        && let Some(v) = arg_var(a)
                        && is_derived(v)
                    {
                        consume.push(v);
                    }
                }
                add_incs(&mut out_instrs, &consume, new_rc);
                Term::Jmp(*ji, args.clone())
            }
            Term::Unreachable => Term::Unreachable,
        };

        Some(Block {
            instrs: out_instrs,
            term: Box::new(new_term),
        })
    }

    let new_body = rewrite_block(
        &code.body,
        fname,
        &code.jps,
        summary,
        &derived,
        &is_worker_borrowed,
        callees,
        lookup_arity,
        lookup_orig_borrow,
        lookup_worker,
        &mut targets,
        &mut intern_worker,
        &mut add_incs,
        &mut old_rc,
        &mut new_rc,
        &mut self_tail_rc,
        &mut redirected_callees,
    )?;

    let mut new_jps = Vec::with_capacity(code.jps.len());
    for jp in &code.jps {
        let nb = rewrite_block(
            &jp.body,
            fname,
            &code.jps,
            summary,
            &derived,
            &is_worker_borrowed,
            callees,
            lookup_arity,
            lookup_orig_borrow,
            lookup_worker,
            &mut targets,
            &mut intern_worker,
            &mut add_incs,
            &mut old_rc,
            &mut new_rc,
            &mut self_tail_rc,
            &mut redirected_callees,
        )?;
        new_jps.push(lean_rt::ir::JoinPoint {
            params: jp.params.clone(),
            body: nb,
        });
    }

    let direct_savings = old_rc > new_rc || (self_tail_rc && old_rc > 0);
    let fwd = if new_rc == 0 {
        redirected_callees
    } else {
        Vec::new()
    };
    let new_code = Code {
        body: new_body,
        jps: new_jps,
        nvars: code.nvars,
        params: code.params.clone(),
    };
    Some((new_code, targets, direct_savings, fwd))
}

/// Caller-side IR rewrite for an owned-convention `@t_<mangled>` body (or already-rewritten worker):
/// redirects eligible calls to finalized `@b_<orig>_<eff>_<mangled>` workers in this module or its
/// import closure, never places a post-call `Dec` on a tail edge, guards `Inc`/`Dec` cancellation
/// with an independent root-owner liveness check, and requires `ownership::check == Ok(true)`.
///
/// Returns `Some((rewritten_code, targets))` if at least one call was redirected and verified;
/// `None` otherwise (caller emits the unmodified body).
#[allow(clippy::too_many_arguments)]
pub fn rewrite_caller_calls(
    head_params: &[Param],
    code: &Code,
    base_targets: &[CalleeTarget],
    precomputed_target_workers: Option<&[Option<BorrowWorkerSummary>]>,
    lookup_sig: &dyn Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
    lookup_worker: &dyn Fn(&ExeName) -> Option<BorrowWorkerSummary>,
) -> Option<(Code, Vec<CalleeTarget>)> {
    // Instant fast-exit: check whether `code` actually calls any target with a borrow worker
    // before allocating any analysis structures.
    let owned_tw: Vec<Option<BorrowWorkerSummary>>;
    let target_workers: &[Option<BorrowWorkerSummary>] = if let Some(tw) = precomputed_target_workers {
        tw
    } else {
        owned_tw = base_targets
            .iter()
            .map(|t| match t {
                CalleeTarget::Normal(n) => lookup_worker(n),
                CalleeTarget::BorrowWorker(_, _) => None,
            })
            .collect();
        &owned_tw
    };
    if !target_workers.iter().any(Option::is_some) {
        return None;
    }
    let mut has_candidate_call = false;
    visit_code_instrs(code, &mut |ins| {
        if !has_candidate_call
            && let Instr::VDecl(_, _, Expr::Fap(cid, _)) = ins
            && target_workers.get(*cid as usize).copied().flatten().is_some()
        {
            has_candidate_call = true;
        }
    });
    if !has_candidate_call {
        return None;
    }

    let nvars = code.nvars as usize;
    let def_count = compute_def_counts(code);

    // Map each SSA-unique `Proj` or borrowing-getter variable to its direct parent variable,
    // so we can trace any variable up to its root owner (owned local or borrowed param).
    let mut parent_of: Vec<Option<u32>> = vec![None; nvars];
    // Variables that are mutated/reset/exclusivity-tested anywhere in this function (conservative
    // root-owner guard).
    let mut mutated_vars = vec![false; nvars];
    visit_code_instrs(code, &mut |ins| match ins {
        Instr::VDecl(y, _, Expr::Proj(_, x)) if (*y as usize) < nvars && def_count[*y as usize] == 1 => {
            parent_of[*y as usize] = Some(*x);
        }
        Instr::VDecl(y, _, Expr::Fap(cid, args))
            if (*y as usize) < nvars && def_count[*y as usize] == 1 =>
        {
            if let Some(t) = base_targets.get(*cid as usize)
                && let Some(ai) = borrowing_array_getter_arg_idx(t.name())
                && let Some(Arg::Var(arr)) = args.get(ai)
            {
                parent_of[*y as usize] = Some(*arr);
            }
        }
        Instr::VDecl(_, _, Expr::Reset(_, x) | Expr::Reuse(x, _, _, _) | Expr::IsShared(x))
        | Instr::Set(x, _, _)
        | Instr::SetTag(x, _)
        | Instr::USet(x, _, _)
        | Instr::SSet(x, _, _, _, _)
        | Instr::Del(x) => {
            if (*x as usize) < nvars {
                mutated_vars[*x as usize] = true;
            }
        }
        _ => {}
    });

    // Identify originally-borrowed params and their derived projections (always live across calls).
    let borrowed_seed: Vec<u32> = head_params
        .iter()
        .filter_map(|p| p.borrow.then_some(p.x))
        .collect();
    let borrowed_param_derived = compute_derived(code, &def_count, &borrowed_seed);

    let mut targets: Vec<CalleeTarget> = base_targets.to_vec();
    let mut worker_id_map: FxHashMap<(ExeName, BorrowWorkerSummary), u32> = FxHashMap::default();
    for (idx, t) in targets.iter().enumerate() {
        if let CalleeTarget::BorrowWorker(n, s) = t {
            worker_id_map.insert((n.clone(), *s), idx as u32);
        }
    }
    let mut intern_worker = |targets: &mut Vec<CalleeTarget>,
                             name: ExeName,
                             ws: BorrowWorkerSummary|
     -> u32 {
        if let Some(&id) = worker_id_map.get(&(name.clone(), ws)) {
            id
        } else {
            let id = targets.len() as u32;
            targets.push(CalleeTarget::BorrowWorker(name.clone(), ws));
            worker_id_map.insert((name, ws), id);
            id
        }
    };

    // Precompute which variables are defined inside each join point (its own params + VDecls) so
    // inside a `jp` body we never treat an outer variable (possibly consumed before `Jmp`) as a
    // live root owner unless it is an originally-borrowed function parameter.
    let mut jp_local_defs: Vec<FxHashSet<u32>> = Vec::with_capacity(code.jps.len());
    for jp in &code.jps {
        let mut s: FxHashSet<u32> = jp.params.iter().map(|p| p.x).collect();
        visit_block_instrs(&jp.body, &mut |ins| {
            if let Instr::VDecl(y, _, _) = ins {
                s.insert(*y);
            }
        });
        jp_local_defs.push(s);
    }

    // Precompute join points that purely forward their single parameter to `Term::Ret` (including
    // chains of such join points) so a call jumping to them is treated as tail position and never
    // receives a post-call `Dec` that would block LLVM sibling-call optimization.
    let mut is_ret_only_jp = vec![false; code.jps.len()];
    loop {
        let mut changed = false;
        for (ji, jp) in code.jps.iter().enumerate() {
            if is_ret_only_jp[ji] || !jp.body.instrs.is_empty() || jp.params.len() != 1 {
                continue;
            }
            let px = jp.params[0].x;
            let forwards = match jp.body.term.as_ref() {
                Term::Ret(Arg::Var(rv)) => *rv == px,
                Term::Jmp(next_jp, args) => {
                    is_ret_only_jp.get(*next_jp as usize).copied().unwrap_or(false)
                        && args.len() == 1
                        && matches!(args[0], Arg::Var(rv) if rv == px)
                }
                _ => false,
            };
            if forwards {
                is_ret_only_jp[ji] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut any_redirect = false;

    /// Collect `v` and all its ancestors via `Proj` and borrowing getters (`parent_of`).
    fn ancestor_chain(mut v: u32, parent_of: &[Option<u32>]) -> Vec<u32> {
        let mut chain = vec![v];
        while let Some(p) = parent_of.get(v as usize).copied().flatten() {
            if chain.contains(&p) {
                break;
            }
            chain.push(p);
            v = p;
        }
        chain
    }

    #[allow(clippy::too_many_arguments)]
    fn rewrite_block(
        b: &Block,
        parent_of: &[Option<u32>],
        mutated_vars: &[bool],
        borrowed_param_derived: &[bool],
        is_ret_only_jp: &[bool],
        jp_locals: Option<&FxHashSet<u32>>,
        dead_in: &FxHashSet<u32>,
        lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
        lookup_worker: &dyn Fn(&ExeName) -> Option<BorrowWorkerSummary>,
        targets: &mut Vec<CalleeTarget>,
        intern_worker: &mut dyn FnMut(&mut Vec<CalleeTarget>, ExeName, BorrowWorkerSummary) -> u32,
        any_redirect: &mut bool,
    ) -> Block {
        let mut out_instrs: Vec<Instr> = Vec::with_capacity(b.instrs.len());
        let len = b.instrs.len();
        let mut dead_in_block: FxHashSet<u32> = dead_in.clone();

        for (k, ins) in b.instrs.iter().enumerate() {
            let is_tail = k + 1 == len
                && matches!(ins, Instr::VDecl(r, _, Expr::Fap(..))
                    if matches!(b.term.as_ref(), Term::Ret(Arg::Var(rv)) if rv == r)
                    || matches!(b.term.as_ref(), Term::Jmp(jp, jargs)
                        if is_ret_only_jp.get(*jp as usize).copied().unwrap_or(false)
                        && jargs.len() == 1
                        && matches!(jargs[0], Arg::Var(rv) if rv == *r)));

            if let Instr::VDecl(r, ret_ty, Expr::Fap(cid, args)) = ins
                && let Some((cn, ws)) = match targets.get(*cid as usize) {
                    Some(CalleeTarget::Normal(n)) => lookup_worker(n).map(|w| (n.clone(), w)),
                    _ => None,
                }
            {
                let eff_b = ws.eff_borrow();
                // Collect all variables passed to OWNED parameters of this call.
                let mut owned_call_args: FxHashSet<u32> = FxHashSet::default();
                for (ai, a) in args.iter().enumerate() {
                    if let Some(v) = arg_var(a)
                        && (ai >= 64 || (eff_b & (1u64 << ai)) == 0)
                    {
                        owned_call_args.insert(v);
                    }
                }

                // Scan backwards over consecutive `Inc` instructions immediately preceding this call.
                let mut inc_window_start = out_instrs.len();
                while inc_window_start > 0
                    && matches!(out_instrs[inc_window_start - 1], Instr::Inc(_, _, _))
                {
                    inc_window_start -= 1;
                }
                // Track remaining available `Inc` counts in the consecutive window.
                let mut inc_rem: Vec<(usize, u32, u32)> = (inc_window_start..out_instrs.len())
                    .filter_map(|pos| match out_instrs[pos] {
                        Instr::Inc(v, n, _) => Some((pos, v, n.max(1))),
                        _ => None,
                    })
                    .collect();

                let mut dec_inc_at: Vec<usize> = Vec::new();
                let mut post_decs: Vec<u32> = Vec::new();
                let mut tail_ok = true;
                let mut valid = true;

                for (ai, a) in args.iter().enumerate() {
                    if ai >= 64 || (ws.add_borrow & (1u64 << ai)) == 0 {
                        continue;
                    }
                    let Some(v) = arg_var(a) else {
                        valid = false;
                        break;
                    };
                    let mut cancelled = false;
                    // Independent root-owner liveness check:
                    // Follow `Proj` & borrowing getters to `root`. None of `chain` may be passed
                    // to any owned arg of this call, consumed earlier on this path, or mutated/reset.
                    let chain = ancestor_chain(v, parent_of);
                    let root = *chain.last().unwrap();
                    let chain_safe = chain.iter().all(|&u| {
                        !owned_call_args.contains(&u)
                            && !dead_in_block.contains(&u)
                            && !mutated_vars.get(u as usize).copied().unwrap_or(true)
                    });
                    let root_in_scope = borrowed_param_derived
                        .get(root as usize)
                        .copied()
                        .unwrap_or(false)
                        || jp_locals.map_or(true, |s| s.contains(&root));

                    if chain_safe && root_in_scope {
                        for entry in inc_rem.iter_mut().rev() {
                            if entry.1 == v && entry.2 > 0 {
                                entry.2 -= 1;
                                dec_inc_at.push(entry.0);
                                cancelled = true;
                                break;
                            }
                        }
                    }

                    if !cancelled {
                        if is_tail {
                            tail_ok = false;
                            break;
                        }
                        post_decs.push(v);
                    }
                }

                if valid && (!is_tail || tail_ok) {
                    // Apply decrements / removals to the preceding `Inc` instructions.
                    for pos in dec_inc_at {
                        if let Instr::Inc(_, ref mut n, _) = out_instrs[pos] {
                            *n = n.saturating_sub(1);
                        }
                    }
                    let mut idx_rm = out_instrs.len();
                    while idx_rm > inc_window_start {
                        idx_rm -= 1;
                        if matches!(out_instrs[idx_rm], Instr::Inc(_, 0, _)) {
                            out_instrs.remove(idx_rm);
                        }
                    }
                    let wid = intern_worker(targets, cn, ws);
                    out_instrs.push(Instr::VDecl(*r, *ret_ty, Expr::Fap(wid, args.clone())));
                    for dv in post_decs {
                        out_instrs.push(Instr::Dec(dv, 1, true));
                        dead_in_block.insert(dv);
                    }
                    for ov in owned_call_args {
                        dead_in_block.insert(ov);
                    }
                    *any_redirect = true;
                    continue;
                }
            }

            // Record every consuming instruction conservatively so a consumed root owner cannot
            // be treated as live across a subsequent call.
            match ins {
                Instr::Dec(x, _, _) | Instr::Del(x) => {
                    dead_in_block.insert(*x);
                }
                Instr::Set(_, _, y) => {
                    if let Some(v) = arg_var(y) {
                        dead_in_block.insert(v);
                    }
                }
                Instr::VDecl(_, _, Expr::Reset(_, x)) => {
                    dead_in_block.insert(*x);
                }
                Instr::VDecl(_, _, Expr::Reuse(w, _, _, ys)) => {
                    dead_in_block.insert(*w);
                    for a in ys {
                        if let Some(v) = arg_var(a) {
                            dead_in_block.insert(v);
                        }
                    }
                }
                Instr::VDecl(_, _, Expr::Ctor(_, ys) | Expr::Pap(_, ys)) => {
                    for a in ys {
                        if let Some(v) = arg_var(a) {
                            dead_in_block.insert(v);
                        }
                    }
                }
                Instr::VDecl(_, _, Expr::Ap(c, ys)) => {
                    dead_in_block.insert(*c);
                    for a in ys {
                        if let Some(v) = arg_var(a) {
                            dead_in_block.insert(v);
                        }
                    }
                }
                Instr::VDecl(_, _, Expr::Fap(cid, ys)) if !ys.is_empty() => {
                    let bmask = targets.get(*cid as usize).map_or(0, |t| match t {
                        CalleeTarget::Normal(n) => lookup_orig_borrow(n).unwrap_or(0),
                        CalleeTarget::BorrowWorker(_, ws) => ws.eff_borrow(),
                    });
                    for (ai, a) in ys.iter().enumerate() {
                        if let Some(v) = arg_var(a)
                            && (ai >= 64 || (bmask & (1u64 << ai)) == 0)
                        {
                            dead_in_block.insert(v);
                        }
                    }
                }
                _ => {}
            }
            out_instrs.push(ins.clone());
        }

        let new_term = match b.term.as_ref() {
            Term::Case(n, x, ty, alts) => {
                let mut new_alts = Vec::with_capacity(alts.len());
                for (c, objs, ab) in alts {
                    let nb = rewrite_block(
                        ab,
                        parent_of,
                        mutated_vars,
                        borrowed_param_derived,
                        is_ret_only_jp,
                        jp_locals,
                        &dead_in_block,
                        lookup_orig_borrow,
                        lookup_worker,
                        targets,
                        intern_worker,
                        any_redirect,
                    );
                    new_alts.push((c.clone(), *objs, nb));
                }
                Term::Case(n.clone(), *x, *ty, new_alts)
            }
            other => other.clone(),
        };

        Block {
            instrs: out_instrs,
            term: Box::new(new_term),
        }
    }

    let empty_dead = FxHashSet::default();
    let new_body = rewrite_block(
        &code.body,
        &parent_of,
        &mutated_vars,
        &borrowed_param_derived,
        &is_ret_only_jp,
        None,
        &empty_dead,
        lookup_orig_borrow,
        lookup_worker,
        &mut targets,
        &mut intern_worker,
        &mut any_redirect,
    );
    let mut new_jps = Vec::with_capacity(code.jps.len());
    for (ji, jp) in code.jps.iter().enumerate() {
        let nb = rewrite_block(
            &jp.body,
            &parent_of,
            &mutated_vars,
            &borrowed_param_derived,
            &is_ret_only_jp,
            Some(&jp_local_defs[ji]),
            &empty_dead,
            lookup_orig_borrow,
            lookup_worker,
            &mut targets,
            &mut intern_worker,
            &mut any_redirect,
        );
        new_jps.push(lean_rt::ir::JoinPoint {
            params: jp.params.clone(),
            body: nb,
        });
    }

    if !any_redirect {
        return None;
    }

    let new_code = Code {
        body: new_body,
        jps: new_jps,
        nvars: code.nvars,
        params: code.params.clone(),
    };
    if !verify_ownership(
        &new_code,
        head_params,
        &targets,
        lookup_sig,
        lookup_orig_borrow,
    ) {
        return None;
    }
    Some((new_code, targets))
}

/// Run `lean_rt::ownership::check` using exact per-edge borrow contracts with distinct callee IDs
/// for `@t` vs `@b`, requiring every non-nullary `Fap` contract to be known and `Ok(true)`
/// (`Ok(false)` budget exceeded or `Err` = refuse).
pub fn verify_ownership(
    code: &Code,
    params: &[Param],
    targets: &[CalleeTarget],
    lookup_sig: &dyn Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    lookup_orig_borrow: &dyn Fn(&ExeName) -> Option<u64>,
) -> bool {
    // Fail closed if any non-nullary `Fap` in `code` lacks an exact known contract (`arity <= 64`),
    // and precompute dense `params_by_cid` ONCE so `ownership::check` does zero hash lookups or
    // `Vec<Ty>`/`Vec<Param>` allocations during path exploration.
    let mut all_known = true;
    let mut params_by_cid: Vec<Option<Vec<Param>>> = vec![None; targets.len()];
    visit_code_instrs(code, &mut |ins| {
        if !all_known {
            return;
        }
        if let Instr::VDecl(_, _, Expr::Fap(cid, args)) = ins
            && !args.is_empty()
        {
            let ci = *cid as usize;
            if let Some(slot) = params_by_cid.get_mut(ci) {
                if let Some(ps) = slot.as_ref() {
                    if ps.len() != args.len() {
                        all_known = false;
                    }
                    return;
                }
                let t = &targets[ci];
                if let Some((ptys, _)) = lookup_sig(t.name())
                    && ptys.len() == args.len()
                    && ptys.len() <= 64
                    && let Some(borrow_mask) = match t {
                        CalleeTarget::Normal(n) => lookup_orig_borrow(n),
                        CalleeTarget::BorrowWorker(_, ws) => Some(ws.eff_borrow()),
                    }
                {
                    *slot = Some(
                        ptys.into_iter()
                            .enumerate()
                            .map(|(i, ty)| Param {
                                x: i as u32,
                                ty,
                                borrow: (borrow_mask & (1u64 << i)) != 0,
                            })
                            .collect(),
                    );
                } else {
                    all_known = false;
                }
            } else {
                all_known = false;
            }
        }
    });
    if !all_known {
        return false;
    }

    let callee_params = |cid: u32| -> Option<Vec<Param>> {
        params_by_cid.get(cid as usize).and_then(|o| o.clone())
    };
    let callee_name = |cid: u32| -> String {
        targets
            .get(cid as usize)
            .map_or_else(|| format!("unknown#{cid}"), |t| fmt_name_dotted(t.name()))
    };
    /// Per-function block budget for ownership verification during executable compilation.
    /// Functions exceeding this budget fail closed (`Ok(false)` -> decline rewrite) in <2 ms
    /// instead of spending seconds on combinatorial join-point graphs.
    const VERIFY_OWNERSHIP_BUDGET: u32 = 8_192;
    matches!(
        ownership::check_with_budget(
            code,
            params,
            &callee_params,
            &callee_name,
            VERIFY_OWNERSHIP_BUDGET,
        ),
        Ok(true)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exe_meta::{IrDeclSummary, ModuleWorldDelta};
    use lean_rt::obj::Obj;
    use lean_rt::views::Name as LeanName;

    fn mk_head(name: &str, params: Vec<(u32, Ty, bool)>, ret: Ty, ext: Option<Vec<&str>>) -> DeclHead {
        let lean_name = Obj::<LeanName>::of_str(name).persist();
        DeclHead::new(
            lean_name,
            params
                .into_iter()
                .map(|(x, ty, borrow)| Param { x, ty, borrow })
                .collect(),
            ret,
            ext.map(|v| v.into_iter().map(str::to_owned).collect()),
        )
    }

    fn base_world_with_string_eq() -> ExeWorld {
        let mut world = ExeWorld::default();
        let m = ExeName::from_strs(&["Init", "Data", "String"]);
        let str_eq = ExeName::from_strs(&["String", "decEq"]);
        let is_excl = ExeName::from_strs(&["isExclusiveUnsafe"]);
        let arr_push = ExeName::from_strs(&["Array", "push"]);
        let arr_get_b = ExeName::from_strs(&["Array", "getInternalBorrowed"]);
        let d = ModuleWorldDelta {
            module_name: m,
            pkg: None,
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: vec![
                (str_eq.clone(), ExternEntryKind::Standard("lean_string_dec_eq".into())),
                (is_excl.clone(), ExternEntryKind::Standard("lean_is_exclusive_obj".into())),
                (arr_push.clone(), ExternEntryKind::Standard("lean_array_push".into())),
                (arr_get_b.clone(), ExternEntryKind::Standard("lean_array_fget_borrowed".into())),
            ],
            ir_decls: vec![
                IrDeclSummary {
                    name: str_eq.clone(),
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0b11,
                    ret: Ty::U8,
                    first_ext_sym: Some("lean_string_dec_eq".into()),
                },
                IrDeclSummary {
                    name: is_excl,
                    params: vec![Ty::Object],
                    orig_borrow: 0b1,
                    ret: Ty::U8,
                    first_ext_sym: Some("lean_is_exclusive_obj".into()),
                },
                IrDeclSummary {
                    name: arr_push,
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0,
                    ret: Ty::Object,
                    first_ext_sym: Some("lean_array_push".into()),
                },
                IrDeclSummary {
                    name: arr_get_b.clone(),
                    params: vec![Ty::Erased, Ty::Object, Ty::Object],
                    orig_borrow: 0b110,
                    ret: Ty::Object,
                    first_ext_sym: Some("lean_array_fget_borrowed".into()),
                },
            ],
            fn_excl: vec![
                (str_eq, FnExcl::FREE),
                (arr_get_b, FnExcl::FREE),
            ],
            closed_pap: Vec::new(),
            borrow_workers: Vec::new(),
        };
        world.apply_delta(&d, true);
        world
    }

    #[test]
    fn allowlisted_lean_h_inlines_contain_no_exclusivity_checks() {
        for &(hint, c_sym, _reason) in PURE_TOTAL_C_EXTERNS {
            if let Some(ir) = crate::exe::test_emit_lean_h_inline_ir(c_sym) {
                assert!(
                    !ir.contains("icmp eq i32")
                        && !ir.contains("lean_is_exclusive")
                        && !ir.contains("lean_copy_expand")
                        && !ir.contains("lean_copy_sarray")
                        && !ir.contains("lean_copy_string")
                        && !ir.contains("lean_string_push"),
                    "allowlisted extern {hint} ({c_sym}) emitted exclusivity/mutation check:\n{ir}"
                );
            }
        }
        // Negative checks: exclusivity tests, mutating helpers, and non-OOM panicking ops are excluded.
        assert!(!is_pure_total_c_sym("lean_is_exclusive_obj"));
        assert!(!is_pure_total_c_sym("lean_string_push"));
        assert!(!is_pure_total_c_sym("lean_array_push"));
        assert!(!is_pure_total_c_sym("lean_array_uset"));
        assert!(!is_pure_total_c_sym("lean_array_get_borrowed"));
        assert!(!is_pure_total_c_sym("lean_nat_shiftl"));
        assert!(!is_pure_total_c_sym("lean_nat_shiftr"));
        assert!(!is_pure_total_c_sym("lean_nat_pow"));
        assert!(!is_pure_total_c_sym("lean_panic_fn"));
        assert!(!is_pure_inline_pattern("side_effect(#1)", 1));
        assert!(is_pure_inline_pattern("#1 + #2", 2));
        let excl_ir = crate::exe::test_emit_lean_h_inline_ir("lean_is_exclusive_obj")
            .expect("lean_is_exclusive_obj inline");
        assert!(excl_ir.contains("icmp eq i32"), "{excl_ir}");
    }

    #[test]
    fn fn_excl_rejects_cross_formal_aliases_and_accepts_pure_dec_eq() {
        let world = base_world_with_string_eq();
        let str_eq = ExeName::from_strs(&["String", "decEq"]);
        let is_excl = ExeName::from_strs(&["isExclusiveUnsafe"]);
        let arr_push = ExeName::from_strs(&["Array", "push"]);
        let callees = vec![str_eq, is_excl, arr_push];

        // 1. Pure read-only comparator: f(owned a, owned b) -> String.decEq(a.0, b.0).
        let f_pure = ExeName::from_strs(&["Test", "pureEq"]);
        let h_pure = mk_head("Test.pureEq", vec![(1, Ty::Object, false), (2, Ty::Object, false)], Ty::U8, None);
        let c_pure = Code {
            params: vec![1, 2],
            nvars: 6,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 1)),
                    Instr::Inc(3, 1, false),
                    Instr::Dec(1, 1, false),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Inc(4, 1, false),
                    Instr::Dec(2, 1, false),
                    Instr::VDecl(5, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(4)])),
                    Instr::Dec(4, 1, false),
                    Instr::Dec(3, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(5))),
            },
        };

        // 2. Cross-formal exclusivity check before dec: f(owned x, borrowed y) calls isExclusiveUnsafe(y) before dec x.
        let f_ce1 = ExeName::from_strs(&["Test", "ce1"]);
        let h_ce1 = mk_head("Test.ce1", vec![(1, Ty::Object, false), (2, Ty::Object, true)], Ty::U8, None);
        let c_ce1 = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::U8, Expr::Fap(1, vec![Arg::Var(2)])),
                    Instr::Dec(1, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };

        // 3. Cross-formal IsShared after dec: f(owned x, owned y) decs x then tests IsShared(y).
        let f_ce2 = ExeName::from_strs(&["Test", "ce2"]);
        let h_ce2 = mk_head("Test.ce2", vec![(1, Ty::Object, false), (2, Ty::Object, false)], Ty::U8, None);
        let c_ce2 = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::Dec(1, 1, false),
                    Instr::VDecl(3, Ty::U8, Expr::IsShared(2)),
                    Instr::Dec(2, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };

        // 4. Hidden exclusivity test via callee: f(owned old, owned s) decs old then calls Array.push(s.0, val).
        let f_ce3 = ExeName::from_strs(&["Test", "ce3"]);
        let h_ce3 = mk_head(
            "Test.ce3",
            vec![(1, Ty::Object, false), (2, Ty::Object, false), (3, Ty::Object, false)],
            Ty::Object,
            None,
        );
        let c_ce3 = Code {
            params: vec![1, 2, 3],
            nvars: 6,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::Dec(1, 1, false),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Inc(4, 1, false),
                    Instr::Dec(2, 1, false),
                    Instr::VDecl(5, Ty::Object, Expr::Fap(2, vec![Arg::Var(4), Arg::Var(3)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(5))),
            },
        };

        let analysis = analyze_module_borrow(
            &[
                BorrowDeclInput { name: &f_pure, head: &h_pure, code: Some(&c_pure), ext_kind: None },
                BorrowDeclInput { name: &f_ce1, head: &h_ce1, code: Some(&c_ce1), ext_kind: None },
                BorrowDeclInput { name: &f_ce2, head: &h_ce2, code: Some(&c_ce2), ext_kind: None },
                BorrowDeclInput { name: &f_ce3, head: &h_ce3, code: Some(&c_ce3), ext_kind: None },
            ],
            &callees,
            &world,
            None,
            false,
        );

        assert_eq!(analysis.workers.len(), 1);
        assert_eq!(analysis.workers[0].0, f_pure);
        assert_eq!(
            analysis.workers[0].1,
            BorrowWorkerSummary {
                orig_borrow: 0,
                add_borrow: 0b11,
            }
        );
        // None of the three counterexamples may emit a worker or be marked FnExcl::OnlyVia(0).
        assert!(!analysis.worker_bodies.contains_key(&f_ce1));
        assert!(!analysis.worker_bodies.contains_key(&f_ce2));
        assert!(!analysis.worker_bodies.contains_key(&f_ce3));
    }

    #[test]
    fn caller_root_owner_guard_rejects_consumed_owner_and_repeated_alias() {
        let mut world = base_world_with_string_eq();
        let callee_f = ExeName::from_strs(&["ModA", "takeTwo"]);
        let ws = BorrowWorkerSummary {
            orig_borrow: 0,
            add_borrow: 0b01, // param 0 newly borrowed, param 1 STILL OWNED!
        };
        let d = ModuleWorldDelta {
            module_name: ExeName::from_strs(&["ModA"]),
            pkg: None,
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![IrDeclSummary {
                name: callee_f.clone(),
                params: vec![Ty::Object, Ty::Object],
                orig_borrow: 0,
                ret: Ty::U8,
                first_ext_sym: None,
            }],
            fn_excl: vec![(callee_f.clone(), FnExcl::FREE)],
            closed_pap: Vec::new(),
            borrow_workers: vec![(callee_f.clone(), ws)],
        };
        world.apply_delta(&d, false);

        let arr_get_b = ExeName::from_strs(&["Array", "getInternalBorrowed"]);
        let base_targets = vec![
            CalleeTarget::Normal(callee_f.clone()),
            CalleeTarget::Normal(arr_get_b),
        ];
        let lookup_sig = |n: &ExeName| world.decl_sig(n);
        let lookup_ob = |n: &ExeName| world.orig_borrow_in_closure(n, None);
        let lookup_w = |n: &ExeName| world.borrow_worker_in_closure(n, None);

        // Case 1 (nested projection + owned root in later operand): y = Proj(0, w); x = Proj(0, y); Inc(x, 1); f(x, w).
        // `w` is consumed by arg 1 (owned); cancelling `Inc(x)` would leave `x` dangling during `f`
        // even though `x` appears BEFORE `w` in operand order. The caller rewrite must NOT cancel `Inc(x)`!
        let params_w = vec![Param { x: 1, ty: Ty::Object, borrow: false }];
        let code_nested_proj = Code {
            params: vec![1],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Proj(0, 1)),
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Inc(3, 1, true),
                    Instr::VDecl(4, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        // In tail position, since `Inc(3)` cannot be cancelled, redirecting would need a post-call Dec -> MUST NOT redirect!
        assert!(
            rewrite_caller_calls(&params_w, &code_nested_proj, &base_targets, None, &lookup_sig, &lookup_ob, &lookup_w)
                .is_none(),
            "must refuse tail redirect when Inc(x) cannot be cancelled due to consumed root owner w"
        );

        // Non-tail version of Case 1: if redirected, `Inc(3)` MUST remain (NOT cancelled) and `Dec(3)` follows call.
        let code_nested_nontail = Code {
            params: vec![1],
            nvars: 6,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Proj(0, 1)),
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Inc(3, 1, true),
                    Instr::VDecl(4, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(1)])),
                    Instr::VDecl(5, Ty::U8, Expr::Lit(lean_rt::ir::Lit::number(0))),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        if let Some((rc, _)) = rewrite_caller_calls(
            &params_w,
            &code_nested_nontail,
            &base_targets,
            None,
            &lookup_sig,
            &lookup_ob,
            &lookup_w,
        ) {
            // `Inc(3, 1, true)` MUST still be present before the call and `Dec(3, 1, true)` after!
            assert!(
                rc.body.instrs.iter().any(|i| matches!(i, Instr::Inc(3, 1, _))),
                "Inc(x) must NOT be cancelled when root owner w is consumed by owned arg: {:?}",
                rc.body.instrs
            );
            assert!(
                rc.body.instrs.iter().any(|i| matches!(i, Instr::Dec(3, 1, _))),
                "post-call Dec(x) must balance kept Inc(x): {:?}",
                rc.body.instrs
            );
        }

        // Case 2: Repeated operands `Inc(1, 1); f(1, 1)` where arg 0 is borrowed and arg 1 is owned.
        let code_rep = Code {
            params: vec![1],
            nvars: 3,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::Inc(1, 1, true),
                    Instr::VDecl(2, Ty::U8, Expr::Fap(0, vec![Arg::Var(1), Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(2))),
            },
        };
        assert!(
            rewrite_caller_calls(&params_w, &code_rep, &base_targets, None, &lookup_sig, &lookup_ob, &lookup_w)
                .is_none(),
            "must refuse cancelling Inc(x) when x is also passed to an owned arg of the same call"
        );

        // Case 3: Borrowing getter `x = Array.getInternalBorrowed(erased, arr, i); Inc(x, 1); f(x, arr)`.
        let params_arr = vec![
            Param { x: 1, ty: Ty::Object, borrow: false },
            Param { x: 2, ty: Ty::Object, borrow: true },
        ];
        let code_getter = Code {
            params: vec![1, 2],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Fap(1, vec![Arg::Erased, Arg::Var(1), Arg::Var(2)])),
                    Instr::Inc(3, 1, true),
                    Instr::VDecl(4, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        assert!(
            rewrite_caller_calls(&params_arr, &code_getter, &base_targets, None, &lookup_sig, &lookup_ob, &lookup_w)
                .is_none(),
            "must refuse cancelling Inc(x) when Array.getInternalBorrowed owner arr is consumed"
        );

        // Case 4: Clean non-aliasing projection `x = Proj(0, w); Inc(x, 1); r = f(x, other); Dec(w)`.
        let params_clean = vec![
            Param { x: 1, ty: Ty::Object, borrow: false },
            Param { x: 2, ty: Ty::Object, borrow: false },
        ];
        let code_clean = Code {
            params: vec![1, 2],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 1)),
                    Instr::Inc(3, 1, true),
                    Instr::VDecl(4, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(2)])),
                    Instr::Dec(1, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        let (rc, rt) = rewrite_caller_calls(
            &params_clean,
            &code_clean,
            &base_targets,
            None,
            &lookup_sig,
            &lookup_ob,
            &lookup_w,
        )
        .expect("clean non-aliasing projection should cancel Inc and redirect to @b_*");
        assert!(
            !rc.body.instrs.iter().any(|i| matches!(i, Instr::Inc(3, _, _))),
            "Inc(3) should be cancelled: {:?}",
            rc.body.instrs
        );
        assert!(
            rt.iter().any(|t| matches!(t, CalleeTarget::BorrowWorker(n, s) if n == &callee_f && *s == ws))
        );
    }

    #[test]
    fn import_closure_isolates_sibling_workers() {
        let mut world = ExeWorld::default();
        let mod_s = ExeName::from_strs(&["Sibling"]);
        let fn_s = ExeName::from_strs(&["Sibling", "foo"]);
        let ws = BorrowWorkerSummary { orig_borrow: 0, add_borrow: 1 };
        let ds = ModuleWorldDelta {
            module_name: mod_s.clone(),
            pkg: None,
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![IrDeclSummary {
                name: fn_s.clone(),
                params: vec![Ty::Object],
                orig_borrow: 0,
                ret: Ty::U8,
                first_ext_sym: None,
            }],
            fn_excl: vec![(fn_s.clone(), FnExcl::FREE)],
            closed_pap: Vec::new(),
            borrow_workers: vec![(fn_s.clone(), ws)],
        };
        world.apply_delta(&ds, false);

        let allowed_empty = ModSet::default();
        assert_eq!(world.borrow_worker_in_closure(&fn_s, Some(&allowed_empty)), None);
        assert_eq!(world.fn_excl_in_closure(&fn_s, Some(&allowed_empty)), FnExcl::MayTest);
        assert_eq!(world.orig_borrow_in_closure(&fn_s, Some(&allowed_empty)), None);

        let allowed_s = world.build_mod_set([&mod_s]);
        assert_eq!(world.borrow_worker_in_closure(&fn_s, Some(&allowed_s)), Some(ws));
        assert_eq!(world.fn_excl_in_closure(&fn_s, Some(&allowed_s)), FnExcl::FREE);
        assert_eq!(world.orig_borrow_in_closure(&fn_s, Some(&allowed_s)), Some(0));
    }

    #[test]
    fn pap_saturation_and_overapplication_and_arity_limit() {
        let world = base_world_with_string_eq();
        let str_eq = ExeName::from_strs(&["String", "decEq"]);
        let f_pure = ExeName::from_strs(&["Test", "fPure"]);
        let f_clos = ExeName::from_strs(&["Test", "fClos"]);
        let f_over = ExeName::from_strs(&["Test", "fOver"]);
        let f_pap_cap = ExeName::from_strs(&["Test", "fPapCap"]);
        let f_ap_closure = ExeName::from_strs(&["Test", "fApClosure"]);
        let callees = vec![str_eq, f_pure.clone(), f_clos.clone()];

        // 1. fPure(a, b) = String.decEq(a, b) -> FnExcl::OnlyVia(0).
        let h_pure = mk_head("Test.fPure", vec![(1, Ty::Object, false), (2, Ty::Object, false)], Ty::U8, None);
        let c_pure = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::U8, Expr::Fap(0, vec![Arg::Var(1), Arg::Var(2)])),
                    Instr::Dec(2, 1, false),
                    Instr::Dec(1, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };

        // 2. fClos = Pap(fPure, []) (0-capture closed term), exact saturation Ap(fClos, [a, b]) is pure.
        let h_clos = mk_head("Test.fClos", vec![], Ty::Object, None);
        let c_clos = Code {
            params: vec![],
            nvars: 2,
            jps: Vec::new(),
            body: Block {
                instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Pap(1, vec![]))],
                term: Box::new(Term::Ret(Arg::Var(1))),
            },
        };

        // 3. Overapplication Ap(fClos, [a, b, c]) MUST be MayTest (returned closure unknown).
        let h_over = mk_head(
            "Test.fOver",
            vec![(1, Ty::Object, false), (2, Ty::Object, false), (3, Ty::Object, false)],
            Ty::Object,
            None,
        );
        let c_over = Code {
            params: vec![1, 2, 3],
            nvars: 6,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(4, Ty::Object, Expr::Fap(2, vec![])),
                    Instr::VDecl(5, Ty::Object, Expr::Ap(4, vec![Arg::Var(1), Arg::Var(2), Arg::Var(3)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(5))),
            },
        };

        // 4. Captured Pap(fPure, [a]) applied via exact saturation Ap(p, [b]) is FnExcl::OnlyVia(0):
        //    `lean_apply_1` checks RC only to transfer capture without alloc (0 heartbeats), and `fPure`
        //    never tests exclusivity. `a` and `b` are still consumed, so neither is borrowed.
        let h_pap_cap = mk_head(
            "Test.fPapCap",
            vec![(1, Ty::Object, false), (2, Ty::Object, false)],
            Ty::U8,
            None,
        );
        let c_pap_cap = Code {
            params: vec![1, 2],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Pap(1, vec![Arg::Var(1)])),
                    Instr::VDecl(4, Ty::U8, Expr::Ap(3, vec![Arg::Var(2)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };

        // 4b. Partial application Ap(fClos, [a]) (remaining_arity=2, ap_args=1) MUST be MayTest.
        let f_part = ExeName::from_strs(&["Test", "fPart"]);
        let h_part = mk_head("Test.fPart", vec![(1, Ty::Object, false)], Ty::Object, None);
        let c_part = Code {
            params: vec![1],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Fap(2, vec![])),
                    Instr::VDecl(3, Ty::Object, Expr::Ap(2, vec![Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };

        // 5. Closure-taking function fApClosure(cl, a) = Ap(cl, [a]):
        //    `cl` is consumed by `Ap` (closure itself is charged!) -> `cl` must NOT be borrowed,
        //    and `Ap` on an unknown closure parameter `cl` marks `FnExcl::OnlyVia(0b01)`.
        let h_ap_cl = mk_head(
            "Test.fApClosure",
            vec![(1, Ty::Object, false), (2, Ty::Object, false)],
            Ty::Object,
            None,
        );
        let c_ap_cl = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Ap(1, vec![Arg::Var(2)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };

        // 6. Arity > 64 fails closed (no borrow worker emitted).
        let f_wide = ExeName::from_strs(&["Test", "fWide65"]);
        let wide_params: Vec<(u32, Ty, bool)> = (1..=65).map(|i| (i, Ty::Object, false)).collect();
        let h_wide = mk_head("Test.fWide65", wide_params, Ty::U8, None);
        let mut wide_instrs = Vec::new();
        for i in 1..=65u32 {
            wide_instrs.push(Instr::Dec(i, 1, false));
        }
        wide_instrs.push(Instr::VDecl(66, Ty::U8, Expr::Lit(lean_rt::ir::Lit::number(0))));
        let c_wide = Code {
            params: (1..=65).collect(),
            nvars: 67,
            jps: Vec::new(),
            body: Block {
                instrs: wide_instrs,
                term: Box::new(Term::Ret(Arg::Var(66))),
            },
        };

        let analysis = analyze_module_borrow(
            &[
                BorrowDeclInput { name: &f_pure, head: &h_pure, code: Some(&c_pure), ext_kind: None },
                BorrowDeclInput { name: &f_clos, head: &h_clos, code: Some(&c_clos), ext_kind: None },
                BorrowDeclInput { name: &f_over, head: &h_over, code: Some(&c_over), ext_kind: None },
                BorrowDeclInput { name: &f_pap_cap, head: &h_pap_cap, code: Some(&c_pap_cap), ext_kind: None },
                BorrowDeclInput { name: &f_part, head: &h_part, code: Some(&c_part), ext_kind: None },
                BorrowDeclInput { name: &f_ap_closure, head: &h_ap_cl, code: Some(&c_ap_cl), ext_kind: None },
                BorrowDeclInput { name: &f_wide, head: &h_wide, code: Some(&c_wide), ext_kind: None },
            ],
            &callees,
            &world,
            None,
            false,
        );

        assert!(analysis.worker_bodies.contains_key(&f_pure));
        assert!(!analysis.worker_bodies.contains_key(&f_over));
        assert!(!analysis.worker_bodies.contains_key(&f_pap_cap));
        assert!(!analysis.worker_bodies.contains_key(&f_part));
        assert!(!analysis.worker_bodies.contains_key(&f_ap_closure));
        assert!(!analysis.worker_bodies.contains_key(&f_wide));
        assert_eq!(
            analysis.fn_excl.iter().find(|(n, _)| n == &f_ap_closure).map(|(_, e)| *e),
            Some(FnExcl::only_via_one(0, 1))
        );
        assert_eq!(
            analysis.fn_excl.iter().find(|(n, _)| n == &f_pap_cap).map(|(_, e)| *e),
            Some(FnExcl::FREE)
        );
        assert!(analysis.fn_excl.iter().all(|(n, _)| n != &f_over));
        assert!(analysis.fn_excl.iter().all(|(n, _)| n != &f_part));
    }

    #[test]
    fn fn_excl_40_deep_reverse_chain_converges_to_may_test() {
        // 40 functions listed callers-first (`f0 -> f1 -> ... -> f39`) with a `Reset` in `f39`:
        // fixed point must run until convergence so every function in the chain becomes `MayTest`.
        let n = 40usize;
        let names: Vec<ExeName> = (0..n)
            .map(|i| ExeName::from_strs(&["Test", &format!("chain{i}")]))
            .collect();
        let heads: Vec<DeclHead> = (0..n)
            .map(|i| {
                mk_head(
                    &format!("Test.chain{i}"),
                    vec![(1, Ty::Object, false)],
                    Ty::Object,
                    None,
                )
            })
            .collect();
        let codes: Vec<Code> = (0..n)
            .map(|i| {
                if i + 1 < n {
                    Code {
                        params: vec![1],
                        nvars: 3,
                        jps: Vec::new(),
                        body: Block {
                            instrs: vec![Instr::VDecl(
                                2,
                                Ty::Object,
                                Expr::Fap((i + 1) as u32, vec![Arg::Var(1)]),
                            )],
                            term: Box::new(Term::Ret(Arg::Var(2))),
                        },
                    }
                } else {
                    Code {
                        params: vec![1],
                        nvars: 3,
                        jps: Vec::new(),
                        body: Block {
                            instrs: vec![
                                Instr::VDecl(2, Ty::Object, Expr::Reset(1, 1)),
                                Instr::Del(2),
                            ],
                            term: Box::new(Term::Ret(Arg::Erased)),
                        },
                    }
                }
            })
            .collect();
        let inputs: Vec<BorrowDeclInput<'_>> = (0..n)
            .map(|i| BorrowDeclInput {
                name: &names[i],
                head: &heads[i],
                code: Some(&codes[i]),
                ext_kind: None,
            })
            .collect();
        let world = ExeWorld::default();
        let analysis = analyze_module_borrow(&inputs, &names, &world, None, false);
        assert!(
            analysis.fn_excl.is_empty(),
            "all 40 callers in reverse-ordered chain must converge to MayTest, got {:?}",
            analysis.fn_excl
        );
        assert!(analysis.workers.is_empty());
    }

    #[test]
    fn worker_redirect_with_orig_borrowed_proj_keeps_worker_and_cancels_inc() {
        // `f (x : @& T) (y : T)` projects `x1 = Proj(0, x)`, `y1 = Proj(0, y)`, emits `Inc(x1)`
        // and `Inc(y1)`, drops `y`, and calls `g(x1, y1)` where `g` has a `@b_0_3` worker.
        // `f` must keep its worker (`orig=0b01, add=0b10`), redirect `g` to `@b_0_3_g`, cancel
        // `Inc(x1)`, and pass `ownership::check_with_budget == Ok(true)`.
        let mut world = ExeWorld::default();
        let str_eq = ExeName::from_strs(&["String", "decEq"]);
        let g_name = ExeName::from_strs(&["Dep", "g"]);
        let f_name = ExeName::from_strs(&["Test", "f"]);
        let dep_delta = ModuleWorldDelta {
            module_name: ExeName::from_strs(&["Dep"]),
            pkg: None,
            is_module: true,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![
                IrDeclSummary {
                    name: str_eq.clone(),
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0b11,
                    ret: Ty::U8,
                    first_ext_sym: Some("lean_string_dec_eq".into()),
                },
                IrDeclSummary {
                    name: g_name.clone(),
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0,
                    ret: Ty::U8,
                    first_ext_sym: None,
                },
            ],
            fn_excl: vec![
                (str_eq.clone(), FnExcl::FREE),
                (g_name.clone(), FnExcl::FREE),
            ],
            closed_pap: Vec::new(),
            borrow_workers: vec![(
                g_name.clone(),
                BorrowWorkerSummary {
                    orig_borrow: 0,
                    add_borrow: 0b11,
                },
            )],
        };
        world.apply_delta(&dep_delta, false);

        let h_f = mk_head(
            "Test.f",
            vec![(1, Ty::Object, true), (2, Ty::Object, false)],
            Ty::U8,
            None,
        );
        let c_f = Code {
            params: vec![1, 2],
            nvars: 6,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 1)),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Inc(3, 1, true),
                    Instr::Inc(4, 1, true),
                    Instr::Dec(2, 1, false),
                    Instr::VDecl(5, Ty::U8, Expr::Fap(0, vec![Arg::Var(3), Arg::Var(4)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(5))),
            },
        };
        let callees = vec![g_name.clone()];
        let analysis = analyze_module_borrow(
            &[BorrowDeclInput {
                name: &f_name,
                head: &h_f,
                code: Some(&c_f),
                ext_kind: None,
            }],
            &callees,
            &world,
            None,
            false,
        );
        let (ws, body, targets) = analysis
            .worker_bodies
            .get(&f_name)
            .expect("f must keep its borrow worker");
        assert_eq!(ws.orig_borrow, 0b01);
        assert_eq!(ws.add_borrow, 0b10);
        // `Inc(3)` was cancelled and `g` was redirected to `@b_0_3_g`.
        assert!(
            !body.body.instrs.iter().any(|ins| matches!(ins, Instr::Inc(3, _, _))),
            "expected Inc on orig-borrowed projection to be cancelled, got {:?}",
            body.body.instrs
        );
        assert!(targets.iter().any(|t| matches!(t, CalleeTarget::BorrowWorker(n, _) if n == &g_name)));
    }

    #[test]
    fn fn_excl_rejects_cross_call_overapplication_of_closure_param() {
        // `applyTwo(p, a, b)` applies `Ap(p, [a, b])` -> `OnlyVia([(0, 2)])`.
        // `arityOne(x)` is FREE with arity 1; `arityTwo(x, y)` is FREE with arity 2.
        // Passing `Pap(arityOne, [])` to `applyTwo` over-applies (remaining_arity 1 != 2) -> MayTest!
        // Passing `Pap(arityTwo, [])` to `applyTwo` saturates exactly (remaining_arity 2 == 2) -> FREE!
        let mut world = ExeWorld::default();
        let str_eq = ExeName::from_strs(&["String", "decEq"]);
        world.apply_delta(
            &ModuleWorldDelta {
                module_name: ExeName::from_strs(&["Init"]),
                pkg: None,
                is_module: true,
                decl_export: Vec::new(),
                extern_attrs: Vec::new(),
                ir_decls: vec![IrDeclSummary {
                    name: str_eq.clone(),
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0b11,
                    ret: Ty::U8,
                    first_ext_sym: Some("lean_string_dec_eq".into()),
                }],
                fn_excl: vec![(str_eq.clone(), FnExcl::FREE)],
                closed_pap: Vec::new(),
                borrow_workers: Vec::new(),
            },
            true,
        );

        let f_ar1 = ExeName::from_strs(&["Test", "arityOne"]);
        let f_ar2 = ExeName::from_strs(&["Test", "arityTwo"]);
        let f_ap2 = ExeName::from_strs(&["Test", "applyTwo"]);
        let f_bad = ExeName::from_strs(&["Test", "callerOverApply"]);
        let f_good = ExeName::from_strs(&["Test", "callerExact"]);
        let callees = vec![str_eq.clone(), f_ar1.clone(), f_ar2.clone(), f_ap2.clone()];

        let h_ar1 = mk_head("Test.arityOne", vec![(1, Ty::Object, false)], Ty::Object, None);
        let c_ar1 = Code {
            params: vec![1],
            nvars: 2,
            jps: Vec::new(),
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Ret(Arg::Var(1))),
            },
        };
        let h_ar2 = mk_head(
            "Test.arityTwo",
            vec![(1, Ty::Object, false), (2, Ty::Object, false)],
            Ty::U8,
            None,
        );
        let c_ar2 = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::U8, Expr::Fap(0, vec![Arg::Var(1), Arg::Var(2)])),
                    Instr::Dec(1, 1, false),
                    Instr::Dec(2, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };
        let h_ap2 = mk_head(
            "Test.applyTwo",
            vec![
                (1, Ty::Object, false),
                (2, Ty::Object, false),
                (3, Ty::Object, false),
            ],
            Ty::Object,
            None,
        );
        let c_ap2 = Code {
            params: vec![1, 2, 3],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![Instr::VDecl(
                    4,
                    Ty::Object,
                    Expr::Ap(1, vec![Arg::Var(2), Arg::Var(3)]),
                )],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        let h_bad = mk_head(
            "Test.callerOverApply",
            vec![(1, Ty::Object, false), (2, Ty::Object, false)],
            Ty::Object,
            None,
        );
        let c_bad = Code {
            params: vec![1, 2],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Pap(1, Vec::new())),
                    Instr::VDecl(
                        4,
                        Ty::Object,
                        Expr::Fap(3, vec![Arg::Var(3), Arg::Var(1), Arg::Var(2)]),
                    ),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        let h_good = mk_head(
            "Test.callerExact",
            vec![(1, Ty::Object, false), (2, Ty::Object, false)],
            Ty::Object,
            None,
        );
        let c_good = Code {
            params: vec![1, 2],
            nvars: 5,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Pap(2, Vec::new())),
                    Instr::VDecl(
                        4,
                        Ty::Object,
                        Expr::Fap(3, vec![Arg::Var(3), Arg::Var(1), Arg::Var(2)]),
                    ),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };

        let analysis = analyze_module_borrow(
            &[
                BorrowDeclInput { name: &f_ar1, head: &h_ar1, code: Some(&c_ar1), ext_kind: None },
                BorrowDeclInput { name: &f_ar2, head: &h_ar2, code: Some(&c_ar2), ext_kind: None },
                BorrowDeclInput { name: &f_ap2, head: &h_ap2, code: Some(&c_ap2), ext_kind: None },
                BorrowDeclInput { name: &f_bad, head: &h_bad, code: Some(&c_bad), ext_kind: None },
                BorrowDeclInput { name: &f_good, head: &h_good, code: Some(&c_good), ext_kind: None },
            ],
            &callees,
            &world,
            None,
            false,
        );
        assert_eq!(
            analysis.fn_excl.iter().find(|(n, _)| n == &f_ap2).map(|(_, e)| *e),
            Some(FnExcl::only_via_one(0, 2))
        );
        assert!(
            analysis.fn_excl.iter().all(|(n, _)| n != &f_bad),
            "over-applied closure across Fap must be MayTest"
        );
        assert_eq!(
            analysis.fn_excl.iter().find(|(n, _)| n == &f_good).map(|(_, e)| *e),
            Some(FnExcl::FREE)
        );
    }

    #[test]
    fn caller_redirect_treats_ret_forwarding_jp_as_tail_position() {
        // `caller(x)` calls `r = f(x); jmp jp0(r)` where `jp0(v) = ret v`.
        // Because `x` has no preceding `Inc`, redirecting `f` to `@b` would require a post-call
        // `Dec(x)` before `jmp jp0(r)`, breaking sibling-call optimization; it must decline.
        let callee_f = ExeName::from_strs(&["Dep", "f"]);
        let ws = BorrowWorkerSummary {
            orig_borrow: 0,
            add_borrow: 1,
        };
        let params = vec![Param {
            x: 1,
            ty: Ty::Object,
            borrow: false,
        }];
        let code = Code {
            params: vec![1],
            nvars: 4,
            jps: vec![lean_rt::ir::JoinPoint {
                params: vec![Param {
                    x: 3,
                    ty: Ty::U8,
                    borrow: false,
                }],
                body: Block {
                    instrs: Vec::new(),
                    term: Box::new(Term::Ret(Arg::Var(3))),
                },
            }],
            body: Block {
                instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Fap(0, vec![Arg::Var(1)]))],
                term: Box::new(Term::Jmp(0, vec![Arg::Var(2)])),
            },
        };
        let targets = vec![CalleeTarget::Normal(callee_f.clone())];
        let res = rewrite_caller_calls(
            &params,
            &code,
            &targets,
            None,
            &|n| (n == &callee_f).then(|| (vec![Ty::Object], Ty::U8)),
            &|n| (n == &callee_f).then_some(0),
            &|n| (n == &callee_f).then_some(ws),
        );
        assert!(
            res.is_none(),
            "must not insert post-call Dec before a return-forwarding join point"
        );
    }
}
