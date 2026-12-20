module

public import LeapRefinement.Reader.IndexPush

/-! # Materializing the identity prefix -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

variable {m m' : parse.IndexMap}

private theorem cast_identity (i : Std.Usize) : UScalar.cast .U32 i = identityAt i.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  rfl

private theorem materialize_loop (m : parse.IndexMap) :
    ∀ (d : alloc.vec.Vec Std.U32) (i : Std.Usize) (r : alloc.vec.Vec Std.U32),
      i.val ≤ m.identity.val → d.val = (List.range i.val).map identityAt →
      m.materialize_identity_loop d i = .ok r →
      r.val = (List.range m.identity.val).map identityAt := by
  partial_induct Kernel.parse.IndexMap.materialize_identity_loop
  intro _ ih d i r le vals h
  dsimp only at h
  split at h
  · rename_i lt
    simp only [lift, Std.bind_ok] at h
    obtain ⟨d', hd, h⟩ := bind_eq_ok h
    have room : i.val < Usize.max := by
      have lim := m.identity.hBounds
      have lt' : i.val < m.identity.val := lt
      rw [Usize.max, Usize.numBits]
      omega
    apply ih d' (Std.Usize.wrapping_add i 1#usize) r _ _ h
    · rw [succ_val room]
      exact lt
    · rw [succ_val room, List.range_succ, List.map_append, vec_push_val hd, vals, cast_identity]
      rfl
  · rename_i ge
    have eq := Nat.le_antisymm le (Nat.le_of_not_gt ge)
    cases Result.ok_injective h
    rw [vals, eq]

private theorem extended {d r : alloc.vec.Vec Std.U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 d m.dense.deref = .ok r) :
    r.val = d.val ++ m.dense.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have copied := List.clone_spec (l := m.dense.deref.val)
      (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [hs] at copied
    have p := (WP.spec_ok _).mp copied
    cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, p.1, alloc.vec.Vec.deref, Slice.from_val]
  · simp at h

private theorem materialized (h : m.materialize_identity = .ok m') :
    m'.identity = 0#usize ∧ m'.dense.val = (List.range m.identity.val).map identityAt ++ m.dense.val ∧
      m'.sparse = m.sparse ∧ m'.undo = m.undo := by
  rw [parse.IndexMap.materialize_identity] at h
  split at h
  · rename_i e
    cases Result.ok_injective h
    simp [e]
  · simp only [lift, Std.bind_ok] at h
    obtain ⟨d, first, h⟩ := bind_eq_ok h
    obtain ⟨r, last, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have vals := materialize_loop m _ 0#usize d (Nat.zero_le _)
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) first
    exact ⟨rfl, (extended (m := m) last).trans (by rw [vals]), rfl, rfl⟩

theorem materialize (b : Bounded m) (h : m.materialize_identity = .ok m') :
    Bounded m' ∧ L m' = L m ∧ m'.identity = 0#usize ∧ m'.sparse = m.sparse ∧ m'.undo = m.undo := by
  obtain ⟨id, dense, sp, undo⟩ := materialized h
  have len : L m' = L m := by simp [L, id, dense]
  refine ⟨⟨?_, len.le.trans b.2.1, ?_⟩, len, id, sp, undo⟩
  · rw [id]; exact Nat.zero_le _
  · intro k v mem
    rw [sp] at mem
    rw [len]
    exact b.2.2 k v mem

/-- All slots, including absent slots past the dense prefix, survive materialization. -/
theorem materialize_slot (h : m.materialize_identity = .ok m') (j : Nat) :
    slot m' j = slot m j := by
  obtain ⟨id, dense, _, _⟩ := materialized h
  have zero : m'.identity.val = 0 := by rw [id]; rfl
  simp only [slot, zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, dense]
  split
  · rename_i lt
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [lt]
  · rename_i ge
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt ge)]
    simp

end LeapRefinement.Reader.IndexBounds
