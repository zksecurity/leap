module

public import LeapRefinement.Image.LoaderAgrees

/-! # Exact matching of a literal byte slice -/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std Kernel.ingest

/-- A successful literal consumes its length, including zero for an empty pattern.
A short input or a mismatch leaves the entire cursor intact. -/
theorem exact_literal_spec (c : Exact) (p : Slice Std.U8) :
    c.literal p = .ok (if c.rest.val.take p.val.length = p.val then
      (some (), ⟨c.rest.drop p.len⟩) else (none, c)) := by
  unfold Exact.literal core.slice.Slice.strip_prefix
    Kernel.Slice.Insts.CoreSliceSlicePattern _root_.Slice.Insts.CoreSliceSlicePattern.as_slice
  simp only [Std.bind_ok]
  split
  · rename_i short
    have ne : c.rest.val.take p.val.length ≠ p.val := by
      intro eq
      have len := congrArg List.length eq
      rw [List.length_take] at len
      omega
    rw [Std.bind_ok, ite_eq_right ne]
  · rw [Leap.Image.sliceEq_eq core.cmp.PartialEqU8 (fun _ _ => rfl), Slice.from_val, Std.bind_ok]
    simp only [decide_eq_true_eq]
    split <;> rw [Std.bind_ok]
    rfl

theorem exact_literal_hit {c c' : Exact} {p : Slice Std.U8}
    (h : c.literal p = .ok (some (), c')) :
    c.rest.val = p.val ++ c'.rest.val ∧ c'.rest.val = c.rest.val.drop p.val.length := by
  rw [exact_literal_spec] at h
  split at h
  · rename_i matched
    cases Result.ok_injective h
    dsimp only
    rw [Slice.drop, Slice.from_val]
    change c.rest.val = p.val ++ c.rest.val.drop p.val.length ∧ _
    exact ⟨by simpa only [matched] using (List.take_append_drop p.val.length c.rest.val).symm, rfl⟩
  · cases Result.ok_injective h

theorem exact_literal_miss {c c' : Exact} {p : Slice Std.U8}
    (h : c.literal p = .ok (none, c')) :
    c' = c ∧ c.rest.val.take p.val.length ≠ p.val := by
  rw [exact_literal_spec] at h
  split at h
  · cases Result.ok_injective h
  · rename_i miss
    cases Result.ok_injective h
    exact ⟨rfl, miss⟩

end LeapRefinement.Reader
