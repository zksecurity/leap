import Kernel.Funs
import LeapRefinement.Fixpoint

/-!
# Fixed-Size Epoch-Cleared Lossy Cache Table (`table.Lossy`)

Route-independent specification for pin `9f5a5d8b4d`'s `table.Lossy T BITS`
(`src/table.rs:207-285`, used by `nbe.Store.insts : table.Lossy nbe.V 16#u32`).
Proves `LossyHas`, `LossyReady`, `lossy_get_has`, `lossy_insert_spec`,
`lossy_default_empty`, and `lossy_clear_empty`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- A live entry in a lossy cache table matches the table's current epoch. -/
def LossyHas {T : Type} {BITS : Std.U32} (t : table.Lossy T BITS) (key : U64) (val : T) : Prop :=
  ∃ slot ∈ t.slots.val, slot.epoch = t.epoch ∧ slot.key = key ∧ slot.value = val

/-- Epoch invariant: `epoch` is non-zero and bounds every slot's epoch from above, so
bumping `epoch` (without wrap) invalidates every existing slot in O(1). -/
structure LossyReady {T : Type} {BITS : Std.U32} (t : table.Lossy T BITS) : Prop where
  epoch_pos : t.epoch ≠ 0#u32
  slot_le : ∀ slot ∈ t.slots.val, slot.epoch.val ≤ t.epoch.val

private theorem lossy_vec_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem lossy_write_member {α : Type} {v : alloc.vec.Vec α} {i : Usize} {old back x y}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (old, back))
    (hm : y ∈ (back x).val) :
    y = x ∨ y ∈ v.val := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [alloc.vec.Vec.set_val_eq] at hm
  exact (List.mem_or_eq_of_mem_set hm).symm

/-- A successful lookup in `table.Lossy` returns a live entry. -/
theorem lossy_get_has {T : Type} {BITS : Std.U32}
    (C : core.marker.Copy T) (D : core.default.Default T)
    {t : table.Lossy T BITS} {key : U64} {val : T}
    (h : table.Lossy.get C D t key = ok (some val)) :
    LossyHas t key val := by
  unfold table.Lossy.get at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨slot, hidx, h⟩ := bind_eq_ok h
    split at h
    · rename_i hep
      split at h
      · rename_i hkey
        cases Result.ok_injective h
        exact ⟨slot, List.mem_of_getElem? (lossy_vec_index hidx), hep, hkey, rfl⟩
      · cases Result.ok_injective h
    · cases Result.ok_injective h

private theorem lossy_alloc_spec {T : Type} {BITS : Std.U32}
    (C : core.marker.Copy T) (D : core.default.Default T)
    (hclone : ∀ x : T, C.cloneInst.clone x = ok x)
    {t t' : table.Lossy T BITS} (hready : LossyReady t)
    (h : table.Lossy.alloc C D t = ok t') :
    t'.epoch = t.epoch ∧ LossyReady t' ∧ ∀ k v, ¬ LossyHas t' k v := by
  unfold table.Lossy.alloc at h
  obtain ⟨dval, _, h⟩ := bind_eq_ok h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hrep : v.val = List.replicate sz.val { key := 0#u64, epoch := 0#u32, value := dval } := by
    have hsp := alloc.vec.from_elem_spec
      (table.LossySlot.Insts.CoreCloneClone C.cloneInst C)
      { key := 0#u64, epoch := 0#u32, value := dval } sz (by
        simp [table.LossySlot.Insts.CoreCloneClone.clone, hclone, lift, bind_ok,
              core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone])
    rw [hv, WP.spec_ok] at hsp
    exact hsp.1
  refine ⟨rfl, ⟨hready.epoch_pos, fun slot hmem => ?_⟩, ?_⟩
  · have hslot := (List.mem_replicate.mp (hrep ▸ hmem)).2
    subst hslot
    exact Nat.zero_le _
  · rintro k val ⟨slot, hmem, hep, _, _⟩
    have hslot := (List.mem_replicate.mp (hrep ▸ hmem)).2
    subst hslot
    exact hready.epoch_pos hep.symm

/-- Inserting into `table.Lossy` preserves `LossyReady` and adds only `(key, val)`. -/
theorem lossy_insert_spec {T : Type} {BITS : Std.U32}
    (C : core.marker.Copy T) (D : core.default.Default T)
    (hclone : ∀ x : T, C.cloneInst.clone x = ok x)
    {t t' : table.Lossy T BITS} {key : U64} {val : T}
    (hready : LossyReady t)
    (h : table.Lossy.insert C D t key val = ok t') :
    LossyReady t' ∧ ∀ k v, LossyHas t' k v → LossyHas t k v ∨ (k = key ∧ v = val) := by
  unfold table.Lossy.insert at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨t1, halloc, h⟩ := bind_eq_ok h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨_, hr1, hemp1⟩ := lossy_alloc_spec C D hclone hready halloc
    refine ⟨⟨hr1.epoch_pos, fun slot hmem => ?_⟩, ?_⟩
    · rcases lossy_write_member hmut hmem with rfl | hold
      · exact Nat.le_refl _
      · exact hr1.slot_le slot hold
    · rintro k v ⟨slot, hmem, hep, hkey, hval⟩
      rcases lossy_write_member hmut hmem with rfl | hold
      · exact .inr ⟨hkey.symm, hval.symm⟩
      · exact (hemp1 k v ⟨slot, hold, hep, hkey, hval⟩).elim
  · obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨⟨hready.epoch_pos, fun slot hmem => ?_⟩, ?_⟩
    · rcases lossy_write_member hmut hmem with rfl | hold
      · exact Nat.le_refl _
      · exact hready.slot_le slot hold
    · rintro k v ⟨slot, hmem, hep, hkey, hval⟩
      rcases lossy_write_member hmut hmem with rfl | hold
      · exact .inr ⟨hkey.symm, hval.symm⟩
      · exact .inl ⟨slot, hold, hep, hkey, hval⟩

/-- Default `table.Lossy` is ready and empty. -/
theorem lossy_default_empty {T : Type} {BITS : Std.U32}
    (C : core.marker.Copy T) (D : core.default.Default T)
    {t : table.Lossy T BITS}
    (h : table.Lossy.Insts.CoreDefaultDefault.default BITS C D = ok t) :
    LossyReady t ∧ ∀ k v, ¬ LossyHas t k v := by
  unfold table.Lossy.Insts.CoreDefaultDefault.default at h
  cases Result.ok_injective h
  exact ⟨⟨by change (1#u32 : U32) ≠ 0#u32; decide, by simp [alloc.vec.Vec.new]⟩,
    by simp [LossyHas, alloc.vec.Vec.new]⟩

private def LossySlotsZeroed {T : Type} (before after : List (table.LossySlot T)) (start : Nat) : Prop :=
  ∀ j, after[j]? = before[j]?.map (fun slot => if start ≤ j then { slot with epoch := 0#u32 } else slot)

private theorem lossy_clear_loop_spec {T : Type} :
    ∀ iter back after,
      table.Lossy.clear_loop (T := T) iter back = ok after →
      ∃ updated, after = back updated ∧ LossySlotsZeroed iter.slice.val updated.slice.val iter.i := by
  partial_induct table.Lossy.clear_loop
  intro rec ih iter back after called
  dsimp only at called
  unfold core.slice.iter.IteratorIterMut.next at called
  split at called
  · rename_i inBounds
    simp only [bind_ok] at called
    obtain ⟨updated, returned, slots⟩ := ih _ _ _ called
    simp only at returned slots
    refine ⟨{ updated with slice := updated.slice.setAtNat iter.i { iter.slice[iter.i] with epoch := 0#u32 } },
      returned, ?_⟩
    intro j
    have same := slots j
    simp only [Slice.setAtNat, Slice.from_val]
    by_cases idx : j = iter.i
    · subst j
      have before : iter.slice.val[iter.i]? = some iter.slice[iter.i] :=
        List.getElem?_eq_getElem inBounds
      have afterLen : iter.i < updated.slice.val.length := by
        have atIdx := slots iter.i
        rw [before] at atIdx
        simp only [Option.map_some, ite_eq_right (Nat.not_succ_le_self _)] at atIdx
        exact (List.getElem?_eq_some_iff.mp atIdx).1
      rw [List.getElem?_set_self afterLen, before]
      simp only [Option.map_some, ite_eq_left (Nat.le_refl _)]
    · rw [List.getElem?_set_ne (Ne.symm idx), same]
      have sameSide : iter.i + 1 ≤ j ↔ iter.i ≤ j := by omega
      simp only [sameSide]
  · rename_i atEnd
    simp only [bind_ok] at called
    cases Result.ok_injective called
    refine ⟨iter, rfl, ?_⟩
    intro j
    by_cases taken : iter.i ≤ j
    · have absent : iter.slice.val[j]? = none := List.getElem?_eq_none (by
        change ¬ iter.i < iter.slice.val.length at atEnd
        omega)
      simp only [absent, Option.map_none]
    · cases iter.slice.val[j]? <;> simp [taken]

/-- Clearing a ready `table.Lossy` leaves it ready and empty (in O(1) via epoch bump, or via
a full zeroing pass on wrap). -/
theorem lossy_clear_empty {T : Type} {BITS : Std.U32}
    (C : core.marker.Copy T) (D : core.default.Default T)
    {t t' : table.Lossy T BITS} (hready : LossyReady t)
    (h : table.Lossy.clear C D t = ok t') :
    LossyReady t' ∧ ∀ k v, ¬ LossyHas t' k v := by
  unfold table.Lossy.clear at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i hemp
    cases Result.ok_injective h
    have hnil : t.slots.val = [] := List.isEmpty_iff.mp hemp
    exact ⟨hready, by simp [LossyHas, hnil]⟩
  · simp only [lift, bind_ok] at h
    split at h
    · rename_i hwrap
      obtain ⟨⟨iter, rebuild⟩, hprep, h⟩ := bind_eq_ok h
      obtain ⟨out, hloop, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hprep' : iter.slice.val = t.slots.val ∧ iter.i = 0 ∧
          (∀ upd, (rebuild upd).val = upd.slice.val) := by
        simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
          core.slice.Slice.iter_mut, bind_ok] at hprep
        cases Result.ok_injective hprep
        exact ⟨rfl, rfl, fun _ => rfl⟩
      obtain ⟨upd, hret, hslots⟩ := lossy_clear_loop_spec _ _ _ hloop
      rw [hret]
      have hallZero : ∀ slot ∈ (rebuild upd).val, slot.epoch = 0#u32 := by
        intro slot hmem
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
        rw [hprep'.2.2, hslots j, hprep'.1, hprep'.2.1] at hj
        simp only [Nat.zero_le, ↓reduceIte] at hj
        obtain ⟨src, _, hsrc⟩ := Option.map_eq_some_iff.mp hj
        rw [← hsrc]
      refine ⟨⟨by change (1#u32 : U32) ≠ 0#u32; decide, fun slot hmem => ?_⟩, ?_⟩
      · rw [hallZero slot hmem]; change (0#u32 : U32).val ≤ (1#u32 : U32).val; decide
      · rintro k v ⟨slot, hmem, hep, _, _⟩
        rw [hallZero slot hmem] at hep
        exact (by decide : (0#u32 : U32) ≠ 1#u32) hep
    · rename_i hnowrap
      cases Result.ok_injective h
      have hmod : (core.num.U32.wrapping_add t.epoch 1#u32).val = (t.epoch.val + 1) % 2 ^ 32 := by
        change (t.epoch.bv + 1#32).toNat = (t.epoch.bv.toNat + 1) % 2 ^ 32
        exact BitVec.toNat_add _ _
      have hinc : (core.num.U32.wrapping_add t.epoch 1#u32).val = t.epoch.val + 1 := by
        have hlt : t.epoch.val + 1 < 2 ^ 32 := by
          have hbound : t.epoch.val < 2 ^ 32 := t.epoch.bv.isLt
          have hne : (core.num.U32.wrapping_add t.epoch 1#u32).val ≠ 0 :=
            fun hz => hnowrap (UScalar.eq_of_val_eq hz)
          rw [hmod] at hne
          omega
        rw [hmod, Nat.mod_eq_of_lt hlt]
      refine ⟨⟨hnowrap, fun slot hmem => ?_⟩, ?_⟩
      · have hle := hready.slot_le slot hmem
        change slot.epoch.val ≤ (core.num.U32.wrapping_add t.epoch 1#u32).val
        omega
      · rintro k v ⟨slot, hmem, hep, _, _⟩
        have hle := hready.slot_le slot hmem
        have hval : slot.epoch.val = (core.num.U32.wrapping_add t.epoch 1#u32).val := congrArg UScalar.val hep
        omega

end Layered.Nbe
