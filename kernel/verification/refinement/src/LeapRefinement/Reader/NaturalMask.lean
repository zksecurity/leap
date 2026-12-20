module

public import LeapRefinement.Reader.NaturalDigits

/-! # The first flagged lane of the packed decimal scan -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

def repeated (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => b + 256 * repeated b k

def flags (k w : Nat) := ((w + repeated 118 k) ||| w) &&& repeated 128 k

def runLength (k w : Nat) := StdModel.trailingZeros (8*k) (flags k w) / 8

private theorem high (x : Nat) (lt : x < 256) :
    x.testBit 7 = decide (128 ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by omega)

private theorem test_lane (x : Nat) (lt : x < 256) :
    (((x + 118) % 256 ||| x) &&& 128) = if x < 10 then 0 else 128 := by
  rw [show (128 : Nat) = 2^7 from rfl, Nat.and_two_pow, Nat.testBit_or,
    high _ (Nat.mod_lt _ (by decide)), high x lt]
  by_cases h : x < 10
  · rw [decide_eq_false (by omega : ¬128 ≤ (x+118)%256), decide_eq_false (by omega : ¬128 ≤ x),
        ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    by_cases large : 128 ≤ x
    · simp [large]
    · rw [decide_eq_true (by omega : 128 ≤ (x+118)%256)]
      rfl

private theorem flags_low (k w : Nat) :
    flags (k+1) w % 256 = if w % 256 < 10 then 0 else 128 := by
  unfold flags
  rw [show (256 : Nat) = 2^8 from rfl, Nat.and_mod_two_pow, Nat.or_mod_two_pow]
  change ((w + repeated 118 (k+1)) % 256 ||| w % 256) &&& (repeated 128 (k+1) % 256) = _
  rw [repeated, repeated, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    ← Nat.mod_add_mod w 256 118]
  exact test_lane _ (Nat.mod_lt _ (by decide))

private theorem flags_high (k w : Nat) (h : w % 256 < 10) :
    flags (k+1) w / 256 = flags k (w / 256) := by
  unfold flags
  rw [show (256 : Nat) = 2^8 from rfl, Nat.and_div_two_pow, Nat.or_div_two_pow]
  rw [repeated, repeated]
  have add : (w + (118 + 256 * repeated 118 k)) / 256 = w / 256 + repeated 118 k := by omega
  have mask : (128 + 256 * repeated 128 k) / 256 = repeated 128 k := by omega
  exact congrArg₂ (· &&& ·) (congrArg (· ||| (w / 256)) add) mask

private theorem trailing_shift (n k x : Nat) :
    StdModel.trailingZeros (n+k) (2^k * x) = k + StdModel.trailingZeros n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_succ, StdModel.trailingZeros, Nat.mul_mod_right,
      ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide), ih]
    omega

private theorem trailing_byte (k m : Nat) (h : m % 256 = 0 ∨ m % 256 = 128) :
    StdModel.trailingZeros (8 * (k+1)) m =
      if m % 256 = 0 then 8 + StdModel.trailingZeros (8*k) (m / 256) else 7 := by
  rw [Nat.mul_succ]
  rcases h with z | nz
  · rw [ite_eq_left z]
    have eq : m = 2^8 * (m / 256) := by omega
    exact (congrArg (StdModel.trailingZeros (8*k+8)) eq).trans (trailing_shift _ _ _)
  · rw [ite_eq_right (by omega), show 8*k+8 = (8*k+1)+7 by omega]
    have eq : m = 2^7 * (1 + 2 * (m / 256)) := by omega
    conv_lhs => arg 2; rw [eq]
    rw [trailing_shift, StdModel.trailingZeros, ite_eq_right (by omega)]

theorem run_step (k w : Nat) :
    runLength (k+1) w = if w % 256 < 10 then runLength k (w / 256) + 1 else 0 := by
  have low := flags_low k w
  unfold runLength
  rw [trailing_byte k _ (by rw [low]; split <;> simp), low]
  split
  · rename_i h
    rw [flags_high k w h, ite_eq_left rfl]
    omega
  · simp

end LeapRefinement.Reader.ExactNat
