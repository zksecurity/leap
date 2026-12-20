module

public import LeapRefinement.Reader.CounterWords

/-! # Reading back the register pair after a carry -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

abbrev PairBuffer := Std.Array Std.U8 16#usize
abbrev Octet := Std.Array Std.U8 8#usize
abbrev CopyResult := core.result.Result Octet core.array.TryFromSliceError

private theorem unwrap_octet {s : Slice Std.U8} {a : Octet} {r : CopyResult}
    (copy : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = .ok r)
    (unwrap : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = .ok a) :
    a.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at copy
  split at copy
  · cases Result.ok_injective copy
    simp only [core.result.Result.unwrap] at unwrap
    cases Result.ok_injective unwrap
    rw [Array.from_val]
  · cases Result.ok_injective copy
    simp [core.result.Result.unwrap] at unwrap

theorem read_pair {buf : PairBuffer} {s t : Slice Std.U8} {a b : Octet} {r r' : CopyResult}
    (left : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf ⟨8#usize⟩ = .ok s)
    (copy : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = .ok r)
    (unwrap : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = .ok a)
    (right : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) buf ⟨8#usize,16#usize⟩ = .ok t)
    (copy' : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 t = .ok r')
    (unwrap' : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r' = .ok b) :
    bytes (core.num.U64.from_le_bytes a) (core.num.U64.from_le_bytes b) = buf.val := by
  have len : buf.val.length = 16 := buf.property
  have lo : s.val = buf.val.take 8 := by
    change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨8#usize⟩ buf.to_slice = _ at left
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at left
    split at left
    · cases Result.ok_injective left
      rw [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, Std.Array.to_slice, Slice.from_val]
      rfl
    · simp at left
  have hi : t.val = buf.val.drop 8 := by
    change core.slice.index.SliceIndexRangeUsizeSlice.index ⟨8#usize,16#usize⟩ buf.to_slice = _ at right
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at right
    split at right
    · cases Result.ok_injective right
      rw [Slice.from_val, List.slice, Std.Array.to_slice, Slice.from_val]
      change (buf.val.drop 8).take 8 = _
      exact List.take_of_length_le (by rw [List.length_drop, len])
    · simp at right
  rw [read_words, unwrap_octet copy unwrap, unwrap_octet copy' unwrap', lo, hi, List.take_append_drop]

theorem get_digit {buf : PairBuffer} {xs ys : List Std.U8} {b : Std.U8}
    (eq : buf.val = xs ++ b :: ys) {i : Std.Usize} (pos : i.val = xs.length) :
    Std.Array.index_usize buf i = .ok b := by
  rw [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, eq, pos,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem set_digit {buf : PairBuffer} {xs ys : List Std.U8} {b : Std.U8}
    (eq : buf.val = xs ++ b :: ys) {i : Std.Usize} (pos : i.val = xs.length) (x : Std.U8) :
    (buf.set i x).val = xs ++ x :: ys := by
  rw [Std.Array.set_val_eq, eq, pos, List.set_append_right _ _ le_rfl, Nat.sub_self]
  rfl

def nextByte (b : Std.U8) : Std.U8 := Std.U8.wrapping_add b 1#u8

theorem nextByte_val {b : Std.U8} (lt : b < 57#u8) : (nextByte b).val = b.val + 1 := by
  have small : b.val < 57 := lt
  rw [nextByte, Std.U8.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size,
    UScalarTy.U8_numBits_eq, show (1#u8).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem carry_stop {buf : PairBuffer} {xs ys : List Std.U8} {b : Std.U8}
    (eq : buf.val = xs ++ b :: ys) {i : Std.Usize} (pos : i.val = xs.length)
    (lt : b < 57#u8) {lo hi : Std.U64}
    (run : parse.carry_ascii_pair_loop buf i = .ok (lo,hi)) :
    bytes lo hi = xs ++ nextByte b :: ys := by
  have get := get_digit eq pos
  have update : Std.Array.update buf i (nextByte b) = .ok (buf.set i (nextByte b)) := by
    have at_i : buf[i]? = some b := by
      rw [Std.Array.getElem?_Usize_eq, eq, pos, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [Std.Array.update, at_i]
    rfl
  unfold nextByte at update
  rw [parse.carry_ascii_pair_loop.eq_def] at run
  simp only [get, Std.bind_ok, lt, ↓reduceIte, lift, update] at run
  obtain ⟨_, a, run⟩ := bind_eq_ok run
  obtain ⟨_, b1, run⟩ := bind_eq_ok run
  obtain ⟨_, c, run⟩ := bind_eq_ok run
  obtain ⟨_, d, run⟩ := bind_eq_ok run
  obtain ⟨_, e, run⟩ := bind_eq_ok run
  obtain ⟨_, f, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact (read_pair a b1 c d e f).trans (set_digit eq pos _)

private theorem carry_nine {buf : PairBuffer} {xs ys : List Std.U8} {b : Std.U8}
    (eq : buf.val = xs ++ b :: ys) {i : Std.Usize} (pos : i.val = xs.length)
    (nine : ¬ b < 57#u8) :
    parse.carry_ascii_pair_loop buf i =
      if i = 0#usize then .ok (0#u64, 0#u64)
      else parse.carry_ascii_pair_loop (buf.set i 48#u8) (Std.Usize.wrapping_sub i 1#usize) := by
  rw [parse.carry_ascii_pair_loop.eq_def]
  have hm : Std.Array.index_mut_usize buf i = .ok (b, buf.set i) := by
    simp [Std.Array.index_mut_usize, get_digit eq pos]
  simp only [get_digit eq pos, Std.bind_ok, nine, ↓reduceIte, hm, uncurry, lift]

/-- While carrying to the left, the suffix includes any digits already reset to zero.
A nonzero low word certifies the successor with the original width and suffix. -/
theorem carry_loop {buf : PairBuffer} {ds tail : List Std.U8} (digits : Digits ds)
    (eq : buf.val = ds ++ tail) {i : Std.Usize} (pos : i.val + 1 = ds.length)
    {lo hi : Std.U64} (run : parse.carry_ascii_pair_loop buf i = .ok (lo, hi))
    (nz : lo ≠ 0#u64) :
    ∃ ds', bytes lo hi = ds' ++ tail ∧ Digits ds' ∧ ds'.length = ds.length ∧
      natOfDigitBytes ds' = natOfDigitBytes ds + 1 := by
  induction ds using List.reverseRecOn generalizing buf tail i with
  | nil => simp at pos
  | append_singleton xs b ih =>
    rw [List.append_assoc, List.singleton_append] at eq
    rw [List.length_append, List.length_singleton] at pos
    have j := Nat.succ.inj pos
    have good : Digits xs := fun x hx => digits x (List.mem_append_left _ hx)
    have digit := digits b (by simp)
    unfold Digit at digit
    by_cases lt : b < 57#u8
    · have step := carry_stop eq j lt run
      have inc := nextByte_val lt
      have small : b.val < 57 := lt
      refine ⟨xs ++ [nextByte b], by simpa using step, ?_, by simp, ?_⟩
      · intro x mem
        rcases List.mem_append.mp mem with left | right
        · exact good x left
        · obtain rfl := List.mem_singleton.mp right
          unfold Digit
          omega
      · rw [decimal_snoc, decimal_snoc]
        omega
    · rw [carry_nine eq j lt] at run
      split at run
      · cases Result.ok_injective run
        contradiction
      · rename_i ne
        have positive : 0 < i.val := Nat.pos_of_ne_zero (fun e => ne (UScalar.eq_of_val_eq e))
        obtain ⟨ys, out, yd, yl, yv⟩ := ih good (set_digit eq j 48#u8)
          ((pred_val positive).trans j) run
        refine ⟨ys ++ [48#u8], by simpa using out, ?_, by simp [yl], ?_⟩
        · intro x mem
          rcases List.mem_append.mp mem with left | right
          · exact yd x left
          · obtain rfl := List.mem_singleton.mp right
            unfold Digit
            decide
        · have hb : ¬ b.val < 57 := lt
          rw [decimal_snoc, decimal_snoc, yv, show (48#u8).val = 48 from rfl]
          omega

/-- Every digit equal to nine forces the re-encode sentinel. -/
theorem all_nines {buf : PairBuffer} {tail : List Std.U8} {i : Std.Usize}
    (eq : buf.val = List.replicate (i.val + 1) 57#u8 ++ tail) :
    parse.carry_ascii_pair_loop buf i = .ok (0#u64, 0#u64) := by
  generalize hs : i.val = n
  induction n generalizing buf i tail with
  | zero =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append] at eq
    rw [carry_nine eq (List.length_replicate.symm) (by decide), ite_eq_left
      (show i = 0#usize from UScalar.eq_of_val_eq hs)]
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append] at eq
    have ne : i ≠ 0#usize := by
      intro e
      rw [e] at hs
      exact Nat.noConfusion (show 0 = n+1 from hs)
    rw [carry_nine eq List.length_replicate.symm (by decide), ite_eq_right ne]
    have step := pred_val (i := i) (by omega)
    apply ih (tail := 48#u8 :: tail) _ (by omega)
    rw [set_digit eq List.length_replicate.symm, step]

end LeapRefinement.Reader.IndexBounds.Counter
