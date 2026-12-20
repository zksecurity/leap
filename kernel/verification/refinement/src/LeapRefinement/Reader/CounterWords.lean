module

public import LeapRefinement.Reader.CounterLength
public import LeapRefinement.Reader.NaturalDigits
public import LeapRefinement.Image.Writer

/-! # Decimal carry across the two little-endian words -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

def word (l : List Std.U8) : Nat := Leap.Image.leValue (l.map U8.bv)

def bytes (lo hi : Std.U64) : List Std.U8 :=
  (core.num.U64.to_le_bytes lo).val ++ (core.num.U64.to_le_bytes hi).val

theorem word_cons (a : Std.U8) (l : List Std.U8) : word (a :: l) = a.val + 256 * word l := rfl

theorem word_append (xs ys : List Std.U8) :
    word (xs ++ ys) = word xs + 256 ^ xs.length * word ys := by
  induction xs with
  | nil => simp [word, Leap.Image.leValue]
  | cons a xs ih =>
    rw [List.cons_append, word_cons, ih, word_cons, List.length_cons, Nat.pow_succ',
      Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]

private theorem word_inj {xs ys : List Std.U8} (len : xs.length = ys.length)
    (eq : word xs = word ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [word_cons, word_cons] at eq
      have := byte_bound x
      have := byte_bound y
      have same : x = y := UScalar.eq_of_val_eq (by omega)
      exact congrArg₂ List.cons same (ih (Nat.succ.inj len) (by omega))

theorem word_lt (xs : List Std.U8) : word xs < 256 ^ xs.length := by
  have lim := Leap.Image.leValue_lt (xs.map U8.bv)
  rw [List.length_map, Nat.pow_mul] at lim
  exact lim

theorem word_bytes (lo hi : Std.U64) : word (bytes lo hi) = lo.val + 2 ^ 64 * hi.val := by
  rw [bytes, word_append, show (core.num.U64.to_le_bytes lo).val.length = 8 from
    (core.num.U64.to_le_bytes lo).property, word, word, Leap.Image.le_bytes_value,
    Leap.Image.le_bytes_value]
  rfl

theorem bytes_length (lo hi : Std.U64) : (bytes lo hi).length = 16 := by
  rw [bytes, List.length_append, (core.num.U64.to_le_bytes lo).property,
    (core.num.U64.to_le_bytes hi).property]
  rfl

theorem words_eq {lo hi : Std.U64} {xs : List Std.U8} (len : xs.length = 16)
    (val : lo.val + 2 ^ 64 * hi.val = word xs) : bytes lo hi = xs :=
  word_inj ((bytes_length lo hi).trans len.symm) ((word_bytes lo hi).trans val)

theorem read_words {a b : Std.Array Std.U8 8#usize} :
    bytes (core.num.U64.from_le_bytes a) (core.num.U64.from_le_bytes b) = a.val ++ b.val := by
  apply words_eq
  · rw [List.length_append, a.property, b.property]
    rfl
  · rw [word_append, a.property, Leap.Image.from_le_bytes_u64_val,
      Leap.Image.from_le_bytes_u64_val]
    rfl

private theorem word_step (xs ys : List Std.U8) {b b' : Std.U8} (inc : b'.val = b.val + 1) :
    word (xs ++ b' :: ys) = word (xs ++ b :: ys) + 256 ^ xs.length := by
  rw [word_append, word_append, word_cons, word_cons, inc, Nat.add_right_comm b.val,
    Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem low_room {xs ys : List Std.U8} {b b' : Std.U8} (inc : b'.val = b.val + 1)
    {lo hi : Std.U64} (h : bytes lo hi = xs ++ b :: ys) (low : xs.length < 8) :
    lo.val + 256 ^ xs.length < 2 ^ 64 := by
  have slice := congrArg (List.take 8) h
  have sz : (core.num.U64.to_le_bytes lo).val.length = 8 :=
    (core.num.U64.to_le_bytes lo).property
  have left : (bytes lo hi).take 8 = (core.num.U64.to_le_bytes lo).val := by
    rw [bytes, List.take_append_of_le_length sz.ge, List.take_of_length_le sz.le]
  rw [left, List.take_append, List.take_of_length_le low.le,
    show 8 - xs.length = 7 - xs.length + 1 by omega, List.take_succ_cons] at slice
  have len : (xs ++ b' :: ys.take (7-xs.length)).length = 8 := by
    rw [← sz, slice, List.length_append, List.length_cons, List.length_append, List.length_cons]
  have lt := word_lt (xs ++ b' :: ys.take (7-xs.length))
  rw [word_step _ _ inc, ← slice, word, Leap.Image.le_bytes_value, len] at lt
  exact lt

private theorem add_mod (x y : Std.U64) :
    (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, UScalarTy.U64_numBits_eq]

/-- The step selects one byte of the pair. The eighth digit increments the last byte
of the low word. The ninth increments the first byte of the high word. -/
theorem step_bytes {xs ys : List Std.U8} {b b' : Std.U8} (inc : b'.val = b.val + 1)
    {lo hi sl sh : Std.U64} (h : bytes lo hi = xs ++ b :: ys)
    (step : sl.val + 2 ^ 64 * sh.val = 256 ^ xs.length) :
    bytes (core.num.U64.wrapping_add lo sl) (core.num.U64.wrapping_add hi sh) =
      xs ++ b' :: ys := by
  have len : (xs ++ b' :: ys).length = 16 := by
    have := bytes_length lo hi
    rw [h, List.length_append, List.length_cons] at this
    simpa only [List.length_append, List.length_cons] using this
  have old := word_bytes lo hi
  rw [h] at old
  have sum : word (xs ++ b' :: ys) = (lo.val + sl.val) + 2 ^ 64 * (hi.val + sh.val) := by
    rw [word_step _ _ inc, old, ← step, Nat.mul_add]
    omega
  have lt := word_lt (xs ++ b' :: ys)
  rw [len, sum] at lt
  have lroom : lo.val + sl.val < 2 ^ 64 := by
    by_cases low : xs.length < 8
    · have room := low_room inc h low
      omega
    · have small : sl.val < 2 ^ 64 := by
        simpa only [UScalarTy.U64_numBits_eq] using sl.hBounds
      rw [show xs.length = 8 + (xs.length-8) by omega, Nat.pow_add] at step
      have lmax : lo.val < 2 ^ 64 := by
        simpa only [UScalarTy.U64_numBits_eq] using lo.hBounds
      omega
  apply words_eq len
  rw [sum, add_mod, add_mod, Nat.mod_eq_of_lt lroom, Nat.mod_eq_of_lt (by omega)]

end LeapRefinement.Reader.IndexBounds.Counter
