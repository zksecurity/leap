module

public import LeapRefinement.Reader.CounterCarry

/-! # Copying the register bytes into the carry buffer -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

private theorem set_bytes {a : PairBuffer} {i : Nat} {s : Slice Std.U8}
    (fit : i + s.val.length ≤ 16) (t : Slice Std.U8)
    (eq : t.val = a.val.setSlice! i s.val) :
    (a.from_slice t).val = a.val.take i ++ s.val ++ a.val.drop (i + s.val.length) := by
  have len : a.val.length = 16 := a.property
  have q : t.val = a.val.take i ++ s.val ++ a.val.drop (i + s.val.length) := by
    rw [eq, List.setSlice!, min_eq_left (by omega), List.take_length]
  rw [Std.Array.from_slice_val, q]
  rw [q, List.length_append, List.length_append, List.length_take, List.length_drop, len]
  change min i 16 + s.val.length + (16 - (i + s.val.length)) = 16
  omega

theorem copy_prefix {a : PairBuffer} {i : Std.Usize} {s s' src : Slice Std.U8}
    {back : Slice Std.U8 → PairBuffer}
    (cut : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a ⟨i⟩ = .ok (s, back))
    (cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s')
    (size : src.val.length = i.val) (room : i.val ≤ 16) :
    (back s').val = src.val ++ a.val.drop i.val := by
  have same : src = s' := by
    unfold core.slice.Slice.copy_from_slice at cp
    split at cp
    · exact Result.ok_injective cp
    · simp at cp
  subst s'
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at cut
  split at cut
  · simp at cut
    obtain ⟨_, hb⟩ := cut
    rw [← hb]
    have h := set_bytes (a := a) (i := 0) (s := src) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add, size] at h
    apply h
    rw [Slice.from_val]
  · simp at cut

private theorem copy_high {a : PairBuffer} {s s' src : Slice Std.U8}
    {back : Slice Std.U8 → PairBuffer}
    (cut : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a ⟨8#usize,16#usize⟩ = .ok (s, back))
    (cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = .ok s')
    (size : src.val.length = 8) :
    (back s').val = a.val.take 8 ++ src.val := by
  have same : src = s' := by
    unfold core.slice.Slice.copy_from_slice at cp
    split at cp
    · exact Result.ok_injective cp
    · simp at cp
  subst s'
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at cut
  split at cut
  · simp at cut
    obtain ⟨_, hb⟩ := cut
    rw [← hb]
    have h := set_bytes (a := a) (i := 8) (s := src) (by omega)
    have len : a.val.length = 16 := a.property
    simp only [size, List.drop_eq_nil_of_le (by omega : a.val.length ≤ 8+8), List.append_nil] at h
    apply h
    rw [Slice.from_val]
  · simp at cut

private theorem offset {n : Std.U8} {k : Nat} (sz : n.val = k + 2) (pos : 0 < k) :
    (Std.Usize.wrapping_sub (Std.Usize.wrapping_sub (core.convert.num.FromUsizeU8.from n)
      2#usize) 1#usize).val + 1 = k := by
  have lim : 255 < 2 ^ UScalarTy.Usize.numBits := (255#usize).hBounds
  have small := byte_bound n
  have cast : (core.convert.num.FromUsizeU8.from n).val = n.val := by
    change (n.bv.setWidth UScalarTy.Usize.numBits).toNat = n.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by change n.val < _; omega)
  simp only [Std.Usize.wrapping_sub,
    UScalar.wrapping_sub_val_eq, cast, UScalar.size, show (2#usize).val = 2 from rfl,
    show (1#usize).val = 1 from rfl]
  let m := 2 ^ UScalarTy.Usize.numBits
  rw [show n.val + (m - 2) = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < m),
    show k + (m - 1) = k - 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The wrapper copies both words in little-endian order and starts on the last digit. -/
theorem carry_start {l h lo hi : Std.U64} {len : Std.U8} {k : Nat}
    (sz : len.val = k + 2) (pos : 0 < k)
    (run : parse.carry_ascii_pair l h len = .ok (lo, hi)) :
    ∃ (buf : PairBuffer) (i : Std.Usize), buf.val = bytes l h ∧ i.val + 1 = k ∧
      parse.carry_ascii_pair_loop buf i = .ok (lo, hi) := by
  simp only [parse.carry_ascii_pair, lift, Std.bind_ok] at run
  obtain ⟨⟨s, back⟩, cut, run⟩ := bind_eq_ok run
  obtain ⟨s', cp, run⟩ := bind_eq_ok run
  obtain ⟨⟨t, back'⟩, cut', run⟩ := bind_eq_ok run
  obtain ⟨t', cp', run⟩ := bind_eq_ok run
  have left := copy_prefix cut cp (by rw [Std.Array.to_slice, Slice.from_val]; exact
    (core.num.U64.to_le_bytes l).property) (by decide)
  have right := copy_high cut' cp' (by rw [Std.Array.to_slice, Slice.from_val]; exact
    (core.num.U64.to_le_bytes h).property)
  refine ⟨back' t', _, ?_, offset sz pos, run⟩
  have szl : (core.num.U64.to_le_bytes l).val.length = 8 :=
    (core.num.U64.to_le_bytes l).property
  rw [right, left, Std.Array.to_slice, Slice.from_val, Std.Array.to_slice, Slice.from_val,
    List.take_append_of_le_length szl.ge, List.take_of_length_le szl.le]
  rfl

end LeapRefinement.Reader.IndexBounds.Counter
