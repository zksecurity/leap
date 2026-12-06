import Kernel
import LeapRefinement.Fixpoint
import Aeneas.Std.Array.Core

/-!
# Open-Addressing Table Membership (`TableHas`) and Core Vector / Table Lemmas

Lifted from `origin/kernel-proof@163810d336:Proof/Nbe/Cache.lean:530-540`,
`Proof/Nbe/Extend.lean:15-405`, and `Proof/Terms/UniversePublic.lean:90-105`, with zero
`ConLeche` dependency and targeting `LeapRefinement.Fixpoint` (route-independent).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-! ### 1. Table Membership (`memoKeyWords`, `TableHas`) -/

/-- Two-word key encoding matching `table.words`. -/
def memoKeyWords (key : U64) : Array U32 2#usize :=
  Array.make 2#usize
    [UScalar.cast .U32 (⟨key.bv >>> (32 : Nat)⟩ : U64), UScalar.cast .U32 key]

/-- A stored pair of an open-addressing `table.Table`. -/
def TableHas {α : Type} (t : table.Table α) (k : Std.U64) (x : α) : Prop :=
  (⟨memoKeyWords k, x⟩ : table.Slot α) ∈ t.slots.val ∧ k ≠ core.num.U64.MAX

/-! ### 2. Vector Helpers (`vec_index`, `vec_push`, `vec_index_mut_mem`) -/

theorem vec_index {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = ok x) :
    s.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

theorem vec_push {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Writing through a mutable index leaves every other element and adds only the written one. -/
theorem vec_index_mut_mem {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (x, back))
    (y z : α) (hz : z ∈ (back y).val) : z = y ∨ z ∈ s.val := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨w, -, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  simp only [alloc.vec.Vec.set_val_eq] at hz
  rcases List.mem_or_eq_of_mem_set hz with hz | hz
  · exact Or.inr hz
  · exact Or.inl hz

/-! ### 3. Open-Addressing Table Packing, Key Equality, Probe, Grow, and Insert-At -/

/-- Elementwise `U32` equality over equal-length zipped lists (`Proof/Terms/UniversePublic.lean:90`). -/
theorem u32_list_zip_eq : ∀ (a b : List U32), a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU32.eq x y) (a.zip b) = ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM]
    have hxy : liftFun2 core.cmp.impls.PartialEqU32.eq x y = ok (decide (x = y)) := by
      by_cases h : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h]
    rw [hxy]
    change (Std.bind (ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u32_list_zip_eq xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

/-- A packed key is its first component above its second. -/
theorem pack_val {a b : Std.U32} {k : Std.U64} (h : table.pack a b = ok k) :
    k.val = a.val * 2 ^ 32 + b.val := by
  unfold table.pack at h
  have h32 : (32#i32 : Std.I32).toNat = 32 := rfl
  have h32' : ((32#i32 : Std.I32) : Int) = 32 := rfl
  simp only [lift, core.convert.num.FromU64U32.from, bind_ok, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h32, h32', UScalarTy.numBits] at h
  simp only [show (32 : Int) ≥ 0 by decide, show 32 < 64 by decide, ite_true, bind_ok] at h
  rw [← Result.ok_injective h]
  have ha := a.hBounds; have hb := b.hBounds
  simp only [UScalarTy.numBits, UScalar.val] at ha hb
  rw [UScalar.val_or]
  simp only [UScalar.val]
  have e1 : ((BitVec.setWidth 64 a.bv).shiftLeft 32).toNat = a.bv.toNat * 2 ^ 32 := by
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.setWidth 64 b.bv).toNat = b.bv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem pack_inj {a b a' b' : Std.U32} (h : a.val * 2 ^ 32 + b.val = a'.val * 2 ^ 32 + b'.val) :
    a = a' ∧ b = b' := by
  have hb := b.hBounds; have hb' := b'.hBounds
  simp only [UScalarTy.numBits] at hb hb'
  have h1 : b.val = b'.val := by omega
  have h2 : a.val = a'.val := by omega
  exact ⟨UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h1⟩

theorem memo_key_words_read (key : U64) : table.words key = ok (memoKeyWords key) := by
  have shifted : (key >>> 32#i32) = ok (⟨key.bv >>> (32 : Nat)⟩ : U64) := rfl
  simp only [table.words, shifted, lift, bind_ok, memoKeyWords]

theorem memo_key_words_inj {left right : U64}
    (same : memoKeyWords left = memoKeyWords right) : left = right := by
  have words := congrArg Std.Array.val same
  simp only [memoKeyWords, Std.Array.make_val, List.cons.injEq, and_true] at words
  have high (key : U64) :
      (UScalar.cast .U32 (⟨key.bv >>> (32 : Nat)⟩ : U64)).val = key.bv.toNat / 2 ^ 32 := by
    change ((key.bv >>> (32 : Nat)).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have bound : key.bv.toNat < 2 ^ 64 := key.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hi := congrArg UScalar.val words.1
  rw [high, high] at hi
  have lo := congrArg UScalar.val words.2
  change (left.bv.setWidth 32).toNat = (right.bv.setWidth 32).toNat at lo
  simp only [BitVec.toNat_setWidth] at lo
  exact UScalar.eq_of_val_eq (by change left.bv.toNat = right.bv.toNat; omega)

theorem memo_key_words_empty : memoKeyWords core.num.U64.MAX = table.EMPTY := by
  apply Std.Array.ext
  unfold memoKeyWords core.num.U64.MAX table.EMPTY
  decide

set_option backward.isDefEq.respectTransparency false in
theorem table_key_eq (a b : Array U32 2#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (a.property.trans b.property.symm)]
  have compare :
      (fun p : U32 × U32 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU32.ne x y
          ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU32.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, same]
  rw [compare, u32_list_zip_eq _ _ (a.property.trans b.property.symm)]
  by_cases same : a.val = b.val
  · simp only [Std.Array.ext _ _ same, decide_true]
  · have different : a ≠ b := fun eq => same (congrArg Std.Array.val eq)
    simp only [same, different, decide_false]

theorem table_key_ne (a b : Array U32 2#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b = ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [table_key_eq]
  by_cases same : a = b <;> simp [same]

theorem table_slot_clone_key {T : Type} (copy : core.marker.Copy T) {slot cloned : table.Slot T}
    (called : (table.Slot.Insts.CoreCloneClone copy.cloneInst).clone slot = ok cloned) :
    cloned.key = slot.key := by
  unfold table.Slot.Insts.CoreCloneClone table.Slot.Insts.CoreCloneClone.clone at called
  obtain ⟨key, keyCall, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  cases Result.ok_injective called
  have spec := core.array.CloneArray.clone_spec core.clone.CloneU32 slot.key (by intro x _; rfl)
  rw [keyCall, WP.spec_ok] at spec
  exact spec.symm

theorem table_mapM_slot_keys {A T : Type} (f : A → Result (table.Slot T)) (key : Array U32 2#usize) :
    ∀ (inputs : List A) (output : { slots : List (table.Slot T) // slots.length = inputs.length }),
      List.mapM_with_length f inputs = ok output →
      (∀ item ∈ inputs, ∀ slot, f item = ok slot → slot.key = key) →
      ∀ slot ∈ output.val, slot.key = key := by
  intro inputs
  induction inputs with
  | nil =>
    intro output called _ slot member
    cases Result.ok_injective called
    cases member
  | cons input rest ih =>
    intro output called keys slot member
    rw [List.mapM_with_length] at called
    obtain ⟨⟨suffix, length⟩, tail, called⟩ := bind_eq_ok called
    obtain ⟨first, firstCall, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      exact keys input List.mem_cons_self first firstCall
    · exact ih _ tail (fun other present => keys other (List.mem_cons_of_mem _ present)) slot later

/-- A bounded first component cannot produce the table's empty-key sentinel. -/
theorem pack_ne_empty {a b : U32} {key : U64} (h : table.pack a b = ok key)
    (ha : a.val < U32.max) : key ≠ core.num.U64.MAX := by
  intro he
  have hk := pack_val h
  have hb := b.hBounds
  have hs : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  rw [he, hs] at hk
  simp only [UScalarTy.numBits] at hb
  have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  rw [hm] at ha
  omega

/-- A bounded second component also excludes the empty-key sentinel. -/
theorem pack_ne_empty_right {a b : U32} {key : U64} (h : table.pack a b = ok key)
    (hb : b.val < U32.max) : key ≠ core.num.U64.MAX := by
  intro same
  have packed := pack_val h
  have bound := a.hBounds
  have sentinel : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  rw [same, sentinel] at packed
  simp only [UScalarTy.numBits] at bound
  have maximum : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  rw [maximum] at hb
  omega

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Inserting into a vacant slot adds exactly the inserted pair. -/
theorem insert_at_has {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') {k y} (hk : TableHas t' k y) :
    (k = key ∧ y = x) ∨ TableHas t k y := by
  unfold table.Table.insert_at at h
  simp only [memo_key_words_read, bind_ok] at h
  obtain ⟨⟨z, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rcases vec_index_mut_mem hm _ _ hk.1 with he | he
  · exact Or.inl ⟨memo_key_words_inj (congrArg table.Slot.key he),
      congrArg table.Slot.value he⟩
  · exact Or.inr ⟨he, hk.2⟩

theorem probe_loop_found {t : table.Table T} {key mask} :
    ∀ i v, table.Table.probe_loop t mask i key = ok (table.Probe.Found v) →
      (⟨key, v⟩ : table.Slot T) ∈ t.slots.val := by
  partial_induct table.Table.probe_loop
  intro loop ih i v h
  obtain ⟨slot, hi, h⟩ := bind_eq_ok h
  simp only [table_key_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · cases Result.ok_injective h
  · split at h
    · rename_i same
      cases Result.ok_injective h
      cases slot
      cases same
      exact List.mem_of_getElem? (vec_index hi)
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ h

private theorem next_nil {α : Type} {it : alloc.vec.into_iter.IntoIter α} (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem next_cons {α : Type} {it : alloc.vec.into_iter.IntoIter α} {q : α} {l : List α}
    (h : it.val = q :: l) :
    ∃ it', it'.val = l ∧ alloc.vec.into_iter.IteratorIntoIter.next it = ok (some q, it') := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i hd tl heq
    rw [h] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨_, alloc.vec.Vec.from_val _ _, rfl⟩

/-- Every occupied slot of a grown table was occupied by the same pair before. -/
theorem grow_loop0_has (old : List (table.Slot T)) :
    ∀ (l : List (table.Slot T)) (iter : alloc.vec.into_iter.IntoIter (table.Slot T))
      (t t' : table.Table T) mask, iter.val = l →
      (∀ p ∈ l, p ∈ old) → (∀ p ∈ t.slots.val, p.key ≠ table.EMPTY → p ∈ old) →
      table.Table.grow_loop0 C D iter t mask = ok t' →
      ∀ p ∈ t'.slots.val, p.key ≠ table.EMPTY → p ∈ old := by
  intro l
  induction l with
  | nil =>
    intro iter t t' mask hl _ ht h
    rw [table.Table.grow_loop0, next_nil hl] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ht
  | cons q l ih =>
    intro iter t t' mask hl hit ht h
    obtain ⟨it', hit', hn⟩ := next_cons hl
    rw [table.Table.grow_loop0, hn] at h
    simp only [bind_ok] at h
    simp only [table_key_ne, bind_ok, decide_eq_true_eq] at h
    have hq : q ∈ old := hit q (by simp)
    have hl' : ∀ p ∈ l, p ∈ old := fun p hp => hit p (by simp [hp])
    change (if q.key ≠ table.EMPTY then _ else _) = _ at h
    split at h
    · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨i, -, h⟩ := bind_eq_ok h
      obtain ⟨j, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨z, back⟩, hm, h⟩ := bind_eq_ok h
      refine ih it' _ _ mask hit' hl' ?_ h
      intro p hp hpe
      rcases vec_index_mut_mem hm _ _ hp with he | he
      · rw [he]; exact hq
      · exact ht p he hpe
    · exact ih it' _ _ mask hit' hl' ht h

theorem grow_has {t t' : table.Table T} (h : table.Table.grow C D t = ok t') {k y}
    (hk : TableHas t' k y) : TableHas t k y := by
  unfold table.Table.grow at h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  let size := core.cmp.impls.OrdUsize.max n m
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  simp only [core.mem.replace] at h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hi, h⟩ := bind_eq_ok h
  simp only [alloc.vec.IntoIteratorVec.into_iter] at hi
  cases Result.ok_injective hi
  have hv' : ∀ p ∈ v.val, p.key = table.EMPTY := by
    unfold alloc.vec.from_elem at hv
    obtain ⟨_, copied, hv⟩ := bind_eq_ok hv
    cases Result.ok_injective hv
    simp only [alloc.vec.Vec.from_val]
    apply table_mapM_slot_keys _ table.EMPTY _ _ copied
    intro slot member out call
    rw [(List.mem_replicate.mp member).2] at call
    exact table_slot_clone_key C call
  have occupied : memoKeyWords k ≠ table.EMPTY := fun empty =>
    hk.2 (memo_key_words_inj (empty.trans memo_key_words_empty.symm))
  refine ⟨grow_loop0_has t.slots.val _ _ _ _ mask rfl (fun p hp => hp) ?_ h _ hk.1 occupied, hk.2⟩
  intro p hp hpe
  exact absurd (hv' p hp) hpe

/-- A probe finds only stored pairs, and its possible growth keeps exactly the stored pairs. -/
theorem probe_has {t t' : table.Table T} {key p} (h : table.Table.probe C D t key = ok (p, t')) :
    (∀ k y, TableHas t' k y → TableHas t k y) ∧
      ∀ v, p = table.Probe.Found v → key ≠ core.num.U64.MAX → TableHas t' key v := by
  unfold table.Table.probe at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  simp only [memo_key_words_read, bind_ok] at h
  obtain ⟨p', hp, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hsub : ∀ k y, TableHas t1 k y → TableHas t k y := by
    split at ht1
    · exact fun k y hk => grow_has ht1 hk
    · cases Result.ok_injective ht1; exact fun k y hk => hk
  refine ⟨hsub, fun v hv hne => ?_⟩
  subst hv
  exact ⟨probe_loop_found _ _ hp, hne⟩

end Layered.Nbe
