module

public import LeapRefinement.Reader.NaturalPairs

/-! # Aligning a short decimal prefix in the packed word -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

private theorem align {w : Std.U64} {r : Std.Usize} (pos : 1 ≤ r.val) (le : r.val ≤ 8) :
    (UScalar.wrapping_shl_UScalar w
      (Std.Usize.wrapping_sub 64#usize (Std.Usize.wrapping_mul 8#usize r))).val =
      256^(8-r.val) * (w.val % 256^r.val) := by
  have large := (64#usize).hBounds
  change 64 < 2 ^ UScalarTy.Usize.numBits at large
  let i := Std.Usize.wrapping_sub 64#usize (Std.Usize.wrapping_mul 8#usize r)
  have offset : i.val = 64 - 8*r.val := by
    unfold i
    rw [Std.Usize.wrapping_sub, Std.Usize.wrapping_mul, UScalar.wrapping_sub_val_eq,
      UScalar.wrapping_mul_val_eq, UScalar.size, show (8#usize).val = 8 from rfl,
      show (64#usize).val = 64 from rfl, Nat.mod_eq_of_lt (by omega : 8*r.val < 2^UScalarTy.Usize.numBits)]
    rw [show 64 + (2^UScalarTy.Usize.numBits - 8*r.val) =
      64 - 8*r.val + 2^UScalarTy.Usize.numBits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  change (w.bv <<< (i.val % UScalarTy.U64.numBits)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalarTy.U64_numBits_eq, offset,
    Nat.mod_eq_of_lt (by omega : 64 - 8*r.val < 64)]
  have scale (k : Nat) : 256^k = 2^(8*k) := Nat.pow_mul 2 8 k |>.symm
  have full : 2^64 = 256^(8-r.val) * 256^r.val := by rw [← Nat.pow_add, Nat.sub_add_cancel le]; rfl
  rw [full, show 64-8*r.val = 8*(8-r.val) by omega, ← scale, Nat.mul_comm, Nat.mul_mod_mul_left]
  rfl

private theorem pad (xs : List Std.U8) (k : Nat) (good : Digits xs) :
    let ys := List.replicate k 48#u8 ++ xs
    Digits ys ∧ pack ys = 256^k * pack xs ∧ natOfDigitBytes ys = natOfDigitBytes xs := by
  induction k with
  | zero => simp [good]
  | succ k ih =>
    obtain ⟨ds, word, val⟩ := ih
    rw [List.replicate_succ, List.cons_append]
    refine ⟨?_, ?_, ?_⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | m
      · unfold Digit
        decide
      · exact ds b m
    · rw [pack, word, Nat.pow_succ', Nat.mul_assoc]
      exact Nat.zero_add _
    · exact val

theorem value_short {w v : Std.U64} {r : Std.Usize} {ds : List Std.U8}
    (size : ds.length = r.val) (pos : 1 ≤ r.val) (le : r.val ≤ 8)
    (good : Digits ds) (eq : w.val % 256^ds.length = pack ds)
    (run : digits_value w r = .ok v) : v.val = natOfDigitBytes ds := by
  simp only [digits_value, lift, Std.bind_ok] at run
  obtain ⟨digits, word, val⟩ := pad ds (8-r.val) good
  refine (value8 (by rw [List.length_append, List.length_replicate, size]; omega) digits ?_ run).trans val
  rw [align pos le, word, ← size, eq]

end LeapRefinement.Reader.ExactNat
