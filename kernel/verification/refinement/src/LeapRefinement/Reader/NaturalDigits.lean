module

public import LeapRefinement.Reader.JsonObject

/-! # Decimal prefixes shared by the exact reader's packed and bytewise scans -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

def Digit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

def Digits (xs : List Std.U8) : Prop := ∀ b ∈ xs, Digit b

def Stop (xs : List Std.U8) : Prop := ∀ b, xs.head? = some b → ¬ Digit b

def Hit (xs : List Std.U8) (v : Std.U64) (rest : List Std.U8) : Prop :=
  ∃ ds, xs = ds ++ rest ∧ CanonicalNatDigits ds ∧ ds.length ≤ 19 ∧
    v.val = natOfDigitBytes ds ∧ Stop rest

theorem digit_test (b : Std.U8) :
    (core.num.U8.wrapping_sub b 48#u8).val = (b.val + 208) % 256 := by
  rw [core.num.U8.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size, UScalarTy.U8_numBits_eq]
  rfl

theorem byte_bound (b : Std.U8) : b.val < 256 := by
  have h := b.hBounds
  rw [UScalarTy.U8_numBits_eq] at h
  exact h

theorem nondigit_iff (b : Std.U8) :
    core.num.U8.wrapping_sub b 48#u8 > 9#u8 ↔ ¬ Digit b := by
  change 9 < (core.num.U8.wrapping_sub b 48#u8).val ↔ _
  rw [digit_test, Digit]
  have := byte_bound b
  omega

theorem digit_value {b : Std.U8} (h : Digit b) :
    (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub b 48#u8)).val = b.val - 48 := by
  have cast (x : Std.U8) : (core.convert.num.FromU64U8.from x).val = x.val := by
    change (x.bv.setWidth UScalarTy.U64.numBits).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
    have := byte_bound x
    change x.val < 2 ^ 64
    omega
  rw [cast, digit_test]
  unfold Digit at h
  omega

theorem decimal_snoc (xs : List Std.U8) (b : Std.U8) :
    natOfDigitBytes (xs ++ [b]) = natOfDigitBytes xs * 10 + (b.val - 48) := by
  rw [natOfDigitBytes, List.foldl_append]
  rfl

theorem decimal_bound {xs : List Std.U8} (h : Digits xs) : natOfDigitBytes xs < 10 ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton xs b ih =>
    have prev := ih (fun x hx => h x (List.mem_append_left _ hx))
    have hb := (h b (by simp)).2
    rw [decimal_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    omega

theorem decimal_step (n : Std.U64) {b : Std.U8} (h : Digit b) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n 10#u64)
      (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub b 48#u8))).val =
        (n.val * 10 + (b.val - 48)) % 2^64 := by
  rw [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq,
    UScalar.wrapping_mul_val_eq, digit_value h, Nat.mod_add_mod, UScalar.size, UScalarTy.U64_numBits_eq]
  rfl

theorem drop_spec {s : Slice Std.U8} {i : Std.Usize} {r : Slice Std.U8}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      s { start := i } = .ok r) : r.val = s.val.drop i.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨i⟩ s = _ at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    rw [Slice.drop, Slice.from_val]
  · simp at h

end LeapRefinement.Reader.ExactNat
