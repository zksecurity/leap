module

public import LeapRefinement.Reader.NaturalShift

/-! # The two packed exits of the exact decimal reader -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

/-- The run stops within the word, or fills all eight lanes. -/
def Packed (xs : List Std.U8) (w : Std.U64) (r : Std.Usize) : Prop :=
  1 ≤ r.val ∧ r.val ≤ 8 ∧ (xs.take r.val).length = r.val ∧
  CanonicalNatDigits (xs.take r.val) ∧ w.val % 256^r.val = pack (xs.take r.val) ∧
  ∀ b, xs[r.val]? = some b → Digit b → r.val = 8

theorem packed {xs : List Std.U8} {a : Std.Array Std.U8 8#usize} {r : Std.Usize}
    (bytes : a.val = xs.take 8)
    (run : digit_run (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ZEROS) = .ok r)
    (nz : r ≠ 0#usize)
    (first : r > 1#usize →
      UScalar.cast .U8 (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ZEROS) ≠ 0#u8) :
    Packed xs (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ZEROS) r := by
  let w := core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ZEROS
  obtain ⟨ds, tail, eq, good, stop, len, word⟩ := run_prefix _ _ (word_encoding a)
  have size : a.val.length = 8 := a.property
  rw [size, ← digit_run_val run] at len
  have pos : 1 ≤ r.val := Nat.pos_of_ne_zero (fun e => nz (UScalar.eq_of_val_eq e))
  have le : r.val ≤ 8 := by rw [eq, List.length_append] at size; omega
  have take : xs.take r.val = ds := by
    rw [← Nat.min_eq_left le, ← List.take_take, ← bytes, eq, len, List.take_left]
  refine ⟨pos, le, by rw [take, len], ?_, by rw [take, len]; exact word, ?_⟩
  · rw [take]
    refine ⟨List.ne_nil_of_length_pos (by omega), good, ?_⟩
    intro many zero
    apply first (by change 1 < r.val; omega)
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
    obtain ⟨bs, rfl⟩ := List.head?_eq_some_iff.mp zero
    have enc : Encodes a.val w.val := word_encoding a
    rw [eq, List.cons_append] at enc
    exact first_lane enc
  · intro b atRun digit
    by_contra ne
    have idx := List.getElem?_take (l := xs) (i := 8) (j := r.val)
    rw [ite_eq_left (by omega), atRun, ← bytes, eq, List.getElem?_append_right (by omega),
      len, Nat.sub_self] at idx
    exact stop b (by cases tail <;> exact idx) digit

private theorem stop_drop {xs : List Std.U8} {i : Nat} {b : Std.U8}
    (atPos : xs[i]? = some b) (bad : ¬ Digit b) : Stop (xs.drop i) := by
  intro c hc
  rw [List.head?_drop, atPos] at hc
  cases hc
  exact bad

theorem Packed.short {xs : List Std.U8} {w v : Std.U64} {r : Std.Usize} {b : Std.U8}
    (p : Packed xs w r) (atRun : xs[r.val]? = some b) (bad : ¬ Digit b)
    (value : digits_value w r = .ok v) : Hit xs v (xs.drop r.val) := by
  obtain ⟨pos, le, size, canon, word, _⟩ := p
  refine ⟨_, (List.take_append_drop _ _).symm, canon,
    by rw [size]; exact le.trans (by decide), ?_, stop_drop atRun bad⟩
  exact value_short size pos le canon.2.1 (by rw [size]; exact word) value

theorem Packed.nine {xs : List Std.U8} {w v : Std.U64} {r : Std.Usize} {b c : Std.U8}
    (p : Packed xs w r) (atRun : xs[r.val]? = some b) (digit : Digit b)
    (atNine : xs[9]? = some c) (bad : ¬ Digit c) (value : digits_value_8 w = .ok v) :
    Hit xs (Std.U64.wrapping_add (Std.U64.wrapping_mul v 10#u64)
      (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub b 48#u8))) (xs.drop 9) := by
  obtain ⟨_, _, size, canon, word, nextByte⟩ := p
  have full := nextByte b atRun digit
  rw [full] at size canon word atRun
  have bound : w.val < 256^8 := by
    have := w.hBounds
    rw [UScalarTy.U64_numBits_eq] at this
    exact this
  rw [Nat.mod_eq_of_lt bound] at word
  have val := value8 size canon.2.1 word value
  have nine : xs.take 9 = xs.take 8 ++ [b] := by rw [List.take_add_one, atRun]; rfl
  have len : (xs.take 9).length = 9 := by rw [nine, List.length_append, size]; rfl
  have good : Digits (xs.take 9) := by
    rw [nine]
    intro x hx
    rcases List.mem_append.mp hx with mem | last
    · exact canon.2.1 _ mem
    · rw [List.mem_singleton.mp last]
      exact digit
  refine ⟨_, (List.take_append_drop _ _).symm, ⟨List.ne_nil_of_length_pos (by omega), good, ?_⟩,
    by omega, ?_, stop_drop atNine bad⟩
  · rw [nine, List.head?_append_of_ne_nil _ canon.1]
    exact fun _ => canon.2.2 (by omega)
  · have small := decimal_bound good
    rw [len] at small
    refine (decimal_step v digit).trans ?_
    rw [val, ← decimal_snoc, ← nine, Nat.mod_eq_of_lt (by omega)]

end LeapRefinement.Reader.ExactNat
