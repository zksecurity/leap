module

public import LeapRefinement.Reader.NaturalMask
public import LeapRefinement.Image.LoaderAgrees

/-! # The initial digit run in a little-endian word -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

def pack : List Std.U8 → Nat
  | [] => 0
  | b :: bs => (b.val - 48) + 256 * pack bs

/-- Adding the repeated ASCII bias recovers the original lanes modulo the word width. -/
def Encodes (xs : List Std.U8) (w : Nat) : Prop :=
  w + repeated 48 xs.length ≡ Leap.Image.leValue (xs.map U8.bv) [MOD 256^xs.length]

private theorem lanes {b : Std.U8} {bs : List Std.U8} {w : Nat} (h : Encodes (b :: bs) w) :
    w + (48 + 256 * repeated 48 bs.length) ≡ b.val + 256 * Leap.Image.leValue (bs.map U8.bv)
      [MOD 256 * 256^bs.length] := by
  unfold Encodes at h
  rw [List.length_cons, Nat.pow_succ', repeated, List.map_cons, Leap.Image.leValue] at h
  exact h

theorem first_lane {b : Std.U8} {bs : List Std.U8} {w : Nat} (h : Encodes (b :: bs) w) :
    w % 256 = (b.val + 208) % 256 := by
  have low := Nat.ModEq.of_mul_right _ (lanes h)
  rw [Nat.ModEq, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at low
  omega

private theorem next_lane {b : Std.U8} {bs : List Std.U8} {w : Nat}
    (h : Encodes (b :: bs) w) (digit : Digit b) : Encodes bs (w / 256) := by
  have eq : w % 256 = b.val - 48 := by
    rw [first_lane h]
    unfold Digit at digit
    omega
  have move : w + (48 + 256 * repeated 48 bs.length) =
      b.val + 256 * (w / 256 + repeated 48 bs.length) := by
    unfold Digit at digit
    omega
  have hi := lanes h
  rw [move] at hi
  exact Nat.ModEq.mul_left_cancel' (by decide : 256 ≠ 0) (Nat.ModEq.add_left_cancel' b.val hi)

theorem run_prefix (xs : List Std.U8) (w : Nat) (h : Encodes xs w) :
    ∃ ds tail, xs = ds ++ tail ∧ Digits ds ∧ Stop tail ∧
      runLength xs.length w = ds.length ∧ w % 256^ds.length = pack ds := by
  induction xs generalizing w with
  | nil => exact ⟨[], [], rfl, by simp [Digits], by simp [Stop],
      by simp [runLength, StdModel.trailingZeros], by simp [pack, Nat.mod_one]⟩
  | cons b bs ih =>
    rw [List.length_cons, run_step]
    have low := first_lane h
    have byte := byte_bound b
    split
    · rename_i test
      have digit : Digit b := by unfold Digit; omega
      obtain ⟨ds, tail, eq, good, stop, len, word⟩ := ih _ (next_lane h digit)
      refine ⟨b :: ds, tail, by rw [eq]; rfl, ?_, stop, by rw [len]; rfl, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact digit
        · exact good x mem
      · rw [List.length_cons, Nat.pow_succ', Nat.mod_mul, word, pack]
        unfold Digit at digit
        omega
    · rename_i test
      have bad : ¬ Digit b := by unfold Digit; omega
      exact ⟨[], b :: bs, rfl, by simp [Digits], by simp [Stop, bad], rfl, by simp [pack, Nat.mod_one]⟩

theorem word_encoding (a : Std.Array Std.U8 8#usize) :
    Encodes a.val (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) ZEROS).val := by
  have len : a.val.length = 8 := a.property
  unfold Encodes
  rw [len, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size,
    UScalarTy.U64_numBits_eq, Leap.Image.from_le_bytes_u64_val]
  have zeros : ZEROS.val = repeated 48 8 := by rw [ZEROS]; rfl
  rw [zeros, Nat.ModEq, show 256^8 = 2^64 from rfl, Nat.mod_add_mod,
    Nat.add_assoc, Nat.sub_add_cancel (by decide), Nat.add_mod_right]

private theorem flag_val (w : Std.U64) :
    ((core.num.U64.wrapping_add w 8536140394893047414#u64 ||| w) &&&
      9259542123273814144#u64).val = flags 8 w.val := by
  have bits (x y z : Std.U64) : ((x ||| y) &&& z).val = (x.val ||| y.val) &&& z.val := by
    change ((x.bv ||| y.bv) &&& z.bv).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_or]
    rfl
  rw [bits, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, UScalarTy.U64_numBits_eq]
  have hw : w.val < 2^64 := by simpa only [UScalarTy.U64_numBits_eq] using w.hBounds
  have hm : repeated 128 8 < 2^64 := by decide
  have hf : flags 8 w.val < 2^64 := Nat.lt_of_le_of_lt Nat.and_le_right hm
  conv_rhs => rw [← Nat.mod_eq_of_lt hf, flags, Nat.and_mod_two_pow, Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hm]
  rfl

private theorem trailing_val {x : Std.U64} {r : Std.U32}
    (h : core.num.U64.trailing_zeros x = .ok r) :
    r.val = StdModel.trailingZeros 64 x.val := by
  simp only [core.num.U64.trailing_zeros] at h
  split at h
  · cases Result.ok_injective h
    simp [U64.numBits]
  · simp at h

theorem digit_run_val {w : Std.U64} {r : Std.Usize} (run : digit_run w = .ok r) :
    r.val = runLength 8 w.val := by
  simp only [digit_run, lift, Std.bind_ok] at run
  obtain ⟨i, count, div⟩ := bind_eq_ok run
  obtain ⟨j, eq, value⟩ := UScalar.div_spec i (y := 8#u32) (by decide)
  rw [eq, Std.bind_ok] at div
  cases Result.ok_injective div
  have small : j.val < 2^UScalarTy.Usize.numBits := by
    have := j.hBounds
    rcases System.Platform.numBits_eq with hw | hw <;>
      simp only [UScalarTy.numBits, hw] at * <;> omega
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt small, value, trailing_val count, flag_val]
  rfl

end LeapRefinement.Reader.ExactNat
