import Kernel.Funs
import LeapRefinement.Fixpoint

/-!
# Fixed-Size Epoch-Cleared Lossy Cache Table (`table.Lossy`)

Route-independent specification of `table.Lossy BITS` (`src/table.rs`, used by `nbe.Store.insts : table.Lossy 16#u32`).
A slot is `[key, epoch <<< 32 ||| value]`: the high half of its second word is the epoch it was written at, the low
half the value. Proves `LossyHas`, `LossyReady`, `lossy_get_has`, `lossy_insert_spec`, `lossy_default_empty`, and
`lossy_clear_empty`. Each is stated for a call that returns, so none needs a bound on `BITS`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- A slot's key: its first word. -/
def slotKey (s : Array U64 2#usize) : U64 := s.val.getD 0 0#u64

/-- A slot's second word: its epoch above its value. -/
def slotPacked (s : Array U64 2#usize) : U64 := s.val.getD 1 0#u64

/-- The epoch a slot was written at, read as `get` reads it. -/
def slotEpoch (s : Array U64 2#usize) : U32 :=
  UScalar.cast .U32 (Std.UScalar.wrapping_shr_IScalar (slotPacked s) 32#i32)

/-- A slot's value, read as `get` reads it. -/
def slotValue (s : Array U64 2#usize) : U32 := UScalar.cast .U32 (slotPacked s)

/-- A live entry in a lossy cache table matches the table's current epoch. -/
def LossyHas {BITS : Std.U32} (t : table.Lossy BITS) (key : U64) (val : U32) : Prop :=
  ∃ s ∈ t.slots.val, slotEpoch s = t.epoch ∧ slotKey s = key ∧ slotValue s = val

/-- Epoch invariant: `epoch` is non-zero and bounds every slot's epoch from above, so
bumping `epoch` (without wrap) invalidates every existing slot in O(1). -/
structure LossyReady {BITS : Std.U32} (t : table.Lossy BITS) : Prop where
  epoch_pos : t.epoch ≠ 0#u32
  slot_le : ∀ s ∈ t.slots.val, (slotEpoch s).val ≤ t.epoch.val

/-- The epoch half of a packed word. -/
theorem word_epoch (e v : U32) :
    UScalar.cast .U32 (Std.UScalar.wrapping_shr_IScalar (Std.UScalar.wrapping_shl_IScalar
      (core.convert.num.FromU64U32.from e) 32#i32 ||| core.convert.num.FromU64U32.from v) 32#i32) = e := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.cast_bv_eq, UScalar.wrapping_shr_IScalar_bv_eq, UScalar.wrapping_shl_IScalar_bv_eq,
    core.convert.num.FromU64U32.from, UScalar.bv_or, UScalarTy.numBits]
  have shift : (32#i32 : I32).bv.toNat % 64 = 32 := by decide
  rw [shift]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : decide (32 + i < 64) = true := by simp; omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : 32 + i - 32 = i := by omega
  have h4 : i < 64 := by omega
  simp [BitVec.getLsbD_setWidth, hi, h1, h2, h3, h4]

/-- The value half of a packed word. -/
theorem word_value (e v : U32) :
    UScalar.cast .U32 (Std.UScalar.wrapping_shl_IScalar
      (core.convert.num.FromU64U32.from e) 32#i32 ||| core.convert.num.FromU64U32.from v) = v := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.cast_bv_eq, UScalar.wrapping_shl_IScalar_bv_eq, core.convert.num.FromU64U32.from, UScalar.bv_or,
    UScalarTy.numBits]
  have shift : (32#i32 : I32).bv.toNat % 64 = 32 := by decide
  rw [shift]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- A word with its epoch half masked off is at epoch zero. -/
theorem word_mask (p : U64) :
    UScalar.cast .U32
      (Std.UScalar.wrapping_shr_IScalar (p &&& core.convert.num.FromU64U32.from core.num.U32.MAX) 32#i32) = 0#u32 := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.cast_bv_eq, UScalar.wrapping_shr_IScalar_bv_eq, core.convert.num.FromU64U32.from, UScalar.bv_and,
    core.num.U32.MAX, UScalarTy.numBits, U32.rMax, UScalar.ofNatCore]
  have shift : (32#i32 : I32).bv.toNat % 64 = 32 := by decide
  rw [shift]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  intro _
  rw [BitVec.getLsbD_ofNat]
  have hpow : 4294967295 < 2 ^ (32 + i) := by
    have hle : 2 ^ 32 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp [Nat.testBit_eq_false_of_lt hpow]

/-- The slot `insert` writes reads back its key, its epoch and its value. -/
theorem slot_pack (key : U64) (e v : U32) :
    let s := Array.make 2#usize [key, Std.UScalar.wrapping_shl_IScalar (core.convert.num.FromU64U32.from e) 32#i32 |||
      core.convert.num.FromU64U32.from v]
    slotKey s = key ∧ slotEpoch s = e ∧ slotValue s = v := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [slotKey, slotEpoch, slotValue, slotPacked, Array.make_val, List.getD_cons_zero, List.getD_cons_succ,
      word_epoch, word_value]

/-- A slot whose second word is zero is at epoch zero. -/
theorem slotEpoch_zero : slotEpoch (Array.repeat 2#usize 0#u64) = 0#u32 := by decide

/-- A slot with its epoch bits masked off, as a clear on wrap leaves it. -/
def maskSlot (s : Array U64 2#usize) : Array U64 2#usize :=
  Aeneas.Std.Array.set s 1#usize (slotPacked s &&& core.convert.num.FromU64U32.from core.num.U32.MAX)

/-- A masked slot is at epoch zero. -/
theorem slotEpoch_mask (s : Array U64 2#usize) : slotEpoch (maskSlot s) = 0#u32 := by
  have hl : s.val.length = 2 := by simp
  have hp : slotPacked (maskSlot s) = slotPacked s &&& core.convert.num.FromU64U32.from core.num.U32.MAX := by
    have h1 : (1#usize : Usize).val = 1 := by simp
    simp only [slotPacked, maskSlot, Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, h1]
    rw [List.getElem?_set_self (by omega)]
    rfl
  rw [slotEpoch, hp, word_mask]

private theorem lossy_vec_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem lossy_array_index {s : Array U64 2#usize} {i : Usize} {x : U64}
    (h : Array.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Array.index_usize at h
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
theorem lossy_get_has {BITS : Std.U32} {t : table.Lossy BITS} {key : U64} {val : U32}
    (h : table.Lossy.get t key = ok (some val)) :
    LossyHas t key val := by
  unfold table.Lossy.get at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hidx, h⟩ := bind_eq_ok h
    obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have hkey : slotKey s = k := by
      have hs := lossy_array_index hk
      have h0 : (0#usize : Usize).val = 0 := by simp
      rw [h0] at hs
      rw [slotKey, List.getD_eq_getElem?_getD, hs]
      rfl
    have hpacked : slotPacked s = p := by
      have hs := lossy_array_index hp
      have h1 : (1#usize : Usize).val = 1 := by simp
      rw [h1] at hs
      rw [slotPacked, List.getD_eq_getElem?_getD, hs]
      rfl
    split at h
    · rename_i hep
      split at h
      · rename_i hkk
        cases Result.ok_injective h
        refine ⟨s, List.mem_of_getElem? (lossy_vec_index hidx), ?_, hkey.trans hkk, ?_⟩
        · simp only [slotEpoch, hpacked]; exact hep
        · simp only [slotValue, hpacked]
      · cases Result.ok_injective h
    · cases Result.ok_injective h

/-- Growing a lossy table keeps its epoch and empties every slot to epoch zero. -/
private theorem lossy_grow_spec {BITS : Std.U32} {t t' : table.Lossy BITS}
    (h : table.Lossy.grow t = ok t') :
    t'.epoch = t.epoch ∧ ∀ s ∈ t'.slots.val, slotEpoch s = 0#u32 := by
  have hclone : (core.clone.CloneArray 2#usize core.clone.CloneU64).clone (Array.repeat 2#usize 0#u64) =
      ok (Array.repeat 2#usize 0#u64) := by
    have hs := core.array.CloneArray.clone_spec core.clone.CloneU64 (Array.repeat 2#usize 0#u64) (fun _ _ => rfl)
    change core.array.CloneArray.clone core.clone.CloneU64 (Array.repeat 2#usize 0#u64) = _
    revert hs
    cases core.array.CloneArray.clone core.clone.CloneU64 (Array.repeat 2#usize 0#u64) <;> intro hs <;>
      simp only [WP.spec_ok, WP.spec_vis, WP.spec_div] at hs
    subst hs
    rfl
  have zeros : ∀ {n : Usize} {v : alloc.vec.Vec (Array U64 2#usize)},
      alloc.vec.from_elem (core.clone.CloneArray 2#usize core.clone.CloneU64) (Array.repeat 2#usize 0#u64) n = ok v →
      ∀ s ∈ v.val, slotEpoch s = 0#u32 := by
    intro n v hv s hs
    have hsp := alloc.vec.from_elem_spec _ (Array.repeat 2#usize 0#u64) n hclone
    rw [hv, WP.spec_ok] at hsp
    rw [hsp.1] at hs
    rw [(List.mem_replicate.mp hs).2]
    exact slotEpoch_zero
  unfold table.Lossy.grow at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, zeros hv⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, zeros hv⟩

/-- Writing a slot at the table's epoch keeps it ready and adds only that entry. -/
private theorem lossy_write_spec {BITS : Std.U32} {t : table.Lossy BITS} {i : Usize} {old : Array U64 2#usize}
    {back : Array U64 2#usize → alloc.vec.Vec (Array U64 2#usize)} {key : U64} {val : U32} {n : Usize}
    (hready : LossyReady t)
    (hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 2#usize)) t.slots i =
      ok (old, back)) :
    let t' : table.Lossy BITS := { t with
      slots := back (Array.make 2#usize [key, Std.UScalar.wrapping_shl_IScalar (core.convert.num.FromU64U32.from t.epoch)
        32#i32 ||| core.convert.num.FromU64U32.from val]), inserted := n }
    LossyReady t' ∧ ∀ k v, LossyHas t' k v → LossyHas t k v ∨ (k = key ∧ v = val) := by
  obtain ⟨pk, pe, pv⟩ := slot_pack key t.epoch val
  refine ⟨⟨hready.epoch_pos, fun s hmem => ?_⟩, ?_⟩
  · rcases lossy_write_member hmut hmem with rfl | hold
    · exact Nat.le_of_eq (congrArg UScalar.val pe)
    · exact hready.slot_le s hold
  · rintro k v ⟨s, hmem, hep, hkey, hval⟩
    rcases lossy_write_member hmut hmem with rfl | hold
    · exact .inr ⟨hkey.symm.trans pk, hval.symm.trans pv⟩
    · exact .inl ⟨s, hold, hep, hkey, hval⟩

/-- Inserting into `table.Lossy` preserves `LossyReady` and adds only `(key, val)`. -/
theorem lossy_insert_spec {BITS : Std.U32} {t t' : table.Lossy BITS} {key : U64} {val : U32}
    (hready : LossyReady t)
    (h : table.Lossy.insert t key val = ok t') :
    LossyReady t' ∧ ∀ k v, LossyHas t' k v → LossyHas t k v ∨ (k = key ∧ v = val) := by
  unfold table.Lossy.insert at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨i3, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨t1, hgrow, h⟩ := bind_eq_ok h
      obtain ⟨hep1, hzero⟩ := lossy_grow_spec hgrow
      have hready1 : LossyReady t1 :=
        ⟨hep1 ▸ hready.epoch_pos, fun s hs => by rw [hzero s hs]; exact Nat.zero_le _⟩
      obtain ⟨i5, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hr, hhas⟩ := lossy_write_spec (key := key) (val := val) (n := _) hready1 hmut
      refine ⟨⟨hep1 ▸ hr.epoch_pos, fun s hs => hep1 ▸ hr.slot_le s hs⟩, fun k v hk => ?_⟩
      rcases hhas k v (by simpa [LossyHas, hep1] using hk) with ⟨s, hs, hse, _, _⟩ | new
      · exact absurd (hzero s hs ▸ hse) (Ne.symm hready1.epoch_pos)
      · exact .inr new
    · obtain ⟨i5, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact lossy_write_spec hready hmut
  · obtain ⟨i2, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact lossy_write_spec (n := t.inserted) hready hmut

/-- Default `table.Lossy` is ready and empty. -/
theorem lossy_default_empty {BITS : Std.U32} {t : table.Lossy BITS}
    (h : table.Lossy.Insts.CoreDefaultDefault.default BITS = ok t) :
    LossyReady t ∧ ∀ k v, ¬ LossyHas t k v := by
  unfold table.Lossy.Insts.CoreDefaultDefault.default at h
  cases Result.ok_injective h
  exact ⟨⟨by change (1#u32 : U32) ≠ 0#u32; decide, by simp [alloc.vec.Vec.new]⟩,
    by simp [LossyHas, alloc.vec.Vec.new]⟩

private def LossySlotsMasked (before after : List (Array U64 2#usize)) (start : Nat) : Prop :=
  ∀ j, after[j]? = before[j]?.map (fun slot => if start ≤ j then maskSlot slot else slot)

private theorem lossy_index_one (slot : Array U64 2#usize) :
    Array.index_usize slot 1#usize = ok (slotPacked slot) := by
  have hl : slot.val.length = 2 := by simp
  have h1 : (1#usize : Usize).val = 1 := by simp
  have h : slot.val[(1#usize : Usize).val]? = some (slotPacked slot) := by
    rw [h1, slotPacked, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  simp only [Array.index_usize, Array.getElem?_Usize_eq, h]

private theorem lossy_clear_loop_spec :
    ∀ iter back after,
      table.Lossy.clear_loop iter back = ok after →
      ∃ updated, after = back updated ∧ LossySlotsMasked iter.slice.val updated.slice.val iter.i := by
  partial_induct table.Lossy.clear_loop
  intro rec ih iter back after called
  dsimp only at called
  unfold core.slice.iter.IteratorIterMut.next at called
  split at called
  · rename_i inBounds
    simp only [bind_ok, bind_tc_ok, lift, lossy_index_one, Array.index_mut_usize] at called
    obtain ⟨updated, returned, slots⟩ := ih _ _ _ called
    simp only at returned slots
    refine ⟨{ updated with slice := updated.slice.setAtNat iter.i (maskSlot iter.slice[iter.i]) }, returned, ?_⟩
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
a masking pass on wrap). -/
theorem lossy_clear_empty {BITS : Std.U32} {t t' : table.Lossy BITS} (hready : LossyReady t)
    (h : table.Lossy.clear t = ok t') :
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
      have hallZero : ∀ s ∈ (rebuild upd).val, slotEpoch s = 0#u32 := by
        intro s hmem
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
        rw [hprep'.2.2, hslots j, hprep'.1, hprep'.2.1] at hj
        simp only [Nat.zero_le, ↓reduceIte] at hj
        obtain ⟨src, _, hsrc⟩ := Option.map_eq_some_iff.mp hj
        rw [← hsrc]
        exact slotEpoch_mask src
      refine ⟨⟨by change (1#u32 : U32) ≠ 0#u32; decide, fun s hmem => ?_⟩, ?_⟩
      · rw [hallZero s hmem]; change (0#u32 : U32).val ≤ (1#u32 : U32).val; decide
      · rintro k v ⟨s, hmem, hep, _, _⟩
        rw [hallZero s hmem] at hep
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
      refine ⟨⟨hnowrap, fun s hmem => ?_⟩, ?_⟩
      · have hle := hready.slot_le s hmem
        change (slotEpoch s).val ≤ (core.num.U32.wrapping_add t.epoch 1#u32).val
        omega
      · rintro k v ⟨s, hmem, hep, _, _⟩
        have hle := hready.slot_le s hmem
        have hval : (slotEpoch s).val = (core.num.U32.wrapping_add t.epoch 1#u32).val := congrArg UScalar.val hep
        omega

end Layered.Nbe
