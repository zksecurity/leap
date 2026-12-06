import Layered.Nbe.TableBE

/-!
# Table Clearability, Length Preservation, and `match_capacity` (`TableClearable`)

Lifted from `origin/kernel-proof@163810d336:Proof/Nbe/TableClearable.lean` (198 old lines),
adapted for pin `9f5a5d8b4d`'s fused `table.Table.insert_loop`. Route-independent, zero
`ConLeche` dependency.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- A zero-length table has no occupied slot, so skipping its clear is sound. -/
def TableClearable {α : Type} (t : table.Table α) : Prop :=
  t.len = 0#usize → ∀ k x, ¬ TableHas t k x

variable {T : Type} {C : core.marker.Copy T} {D : core.default.Default T}

/-- Rehashing keeps the occupied-slot counter. -/
theorem grow_loop0_len (mask : Usize) : ∀ iter (t : table.Table T) t',
    table.Table.grow_loop0 C D iter t mask = ok t' → t'.len = t.len := by
  partial_induct table.Table.grow_loop0
  intro loop ih iter t t' h
  obtain ⟨⟨o, iter'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some p =>
    simp only [table_key_ne, bind_ok, decide_eq_true_eq] at h
    change (if p.key ≠ table.EMPTY then _ else _) = _ at h
    split at h
    · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨i, _, h⟩ := bind_eq_ok h
      obtain ⟨j, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨old, back⟩, _, h⟩ := bind_eq_ok h
      have he := ih _ _ _ h
      exact he
    · exact ih _ _ _ h

/-- Growing a table keeps its occupied-slot counter. -/
theorem grow_len {t t' : table.Table T} (h : table.Table.grow C D t = ok t') :
    t'.len = t.len := by
  unfold table.Table.grow at h
  iterate 4 obtain ⟨x, _, h⟩ := bind_eq_ok h
  simp only [core.mem.replace] at h
  iterate 6 obtain ⟨x, _, h⟩ := bind_eq_ok h
  have he := grow_loop0_len (C := C) (D := D) _ _ _ _ h
  exact he

/-- Rehashing a consistent table preserves its zero-counter guarantee. -/
theorem TableClearable.grow {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.grow C D t = ok t') : TableClearable t' := by
  intro hz k v hv
  exact ready ((grow_len h).symm.trans hz) k v (grow_has h hv)

/-- Matching capacity retains the old entries' meaning and creates no new entries. -/
theorem table_match_capacity_spec (working : table.Table T) : ∀ before after,
    table.Table.match_capacity C D before working = ok after →
    after.len = before.len ∧ ∀ k v, TableHas after k v → TableHas before k v := by
  simp only [table.Table.match_capacity]
  partial_induct table.Table.match_capacity_loop
  intro loop ih before after called
  dsimp only at called
  split at called
  · obtain ⟨grown, grew, called⟩ := bind_eq_ok called
    obtain ⟨count, retained⟩ := ih grown after called
    exact ⟨count.trans (grow_len grew), fun k v found => grow_has grew (retained k v found)⟩
  · cases Result.ok_injective called
    exact ⟨rfl, fun _ _ found => found⟩

/-- Probing keeps the occupied-slot counter, including a possible rehash. -/
theorem probe_len {t t' : table.Table T} {key p}
    (h : table.Table.probe C D t key = ok (p, t')) : t'.len = t.len := by
  unfold table.Table.probe at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  iterate 4 obtain ⟨x, _, h⟩ := bind_eq_ok h
  have he := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  split at ht1
  · exact grow_len ht1
  · cases Result.ok_injective ht1; rfl

/-- A probe preserves table consistency. -/
theorem TableClearable.probe {t t' : table.Table T} {key p} (ready : TableClearable t)
    (h : table.Table.probe C D t key = ok (p, t')) : TableClearable t' := by
  intro hz k v hv
  exact ready ((probe_len h).symm.trans hz) k v ((probe_has h).1 k v hv)

/-- Inserting at a vacant slot returns a positive occupied-slot counter. -/
theorem insert_at_len_pos {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') : 0 < t'.len.val := by
  unfold table.Table.insert_at at h
  simp only [memo_key_words_read, bind_ok] at h
  obtain ⟨a, _, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change 0 < n.val
  have spec := UScalar.add_equiv t.len 1#usize
  rw [hn] at spec
  have he := spec.2.1
  change n.val = t.len.val + 1 at he
  omega

/-- Insertion at a vacant slot establishes the zero-counter guarantee. -/
theorem TableClearable.insert_at {t t' : table.Table T} {slot key x}
    (h : table.Table.insert_at C D t slot key x = ok t') : TableClearable t' := by
  intro hz
  have hp := insert_at_len_pos h
  rw [hz] at hp
  exact (Nat.not_lt_zero _ hp).elim

/-- The fused `insert_loop` preserves `TableClearable`. -/
theorem TableClearable.insert_loop (t : table.Table T) (key : U64) (x : T) (mask : Usize)
    (ready : TableClearable t) :
    ∀ i t', table.Table.insert_loop C D t key x mask i (memoKeyWords key) = ok t' →
      TableClearable t' := by
  partial_induct table.Table.insert_loop
  intro loop ih i t' h
  obtain ⟨slot, hi, h⟩ := bind_eq_ok h
  simp only [table_key_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · exact TableClearable.insert_at (C := C) (D := D) h
  · split at h
    · rename_i hne hsame
      obtain ⟨⟨s1, back⟩, hmut, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      intro hz k y present
      have hkeyNe : key ≠ core.num.U64.MAX := fun hmax =>
        hne (hsame.trans (hmax ▸ memo_key_words_empty))
      have hmem : TableHas t key slot.value := by
        cases slot
        cases hsame
        exact ⟨List.mem_of_getElem? (vec_index hi), hkeyNe⟩
      exact ready hz key _ hmem
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ h

/-- Inserting or overwriting an entry preserves physical table consistency. -/
theorem TableClearable.insert {t t' : table.Table T} {key x} (ready : TableClearable t)
    (h : table.Table.insert C D t key x = ok t') : TableClearable t' := by
  unfold table.Table.insert at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨home, -, h⟩ := bind_eq_ok h
  simp only [memo_key_words_read, bind_ok] at h
  have ready1 : TableClearable t1 := by
    split at ht1
    · exact ready.grow ht1
    · cases Result.ok_injective ht1; exact ready
  exact TableClearable.insert_loop (C := C) (D := D) t1 key x mask ready1 home t' h

/-- `clear_loop` sets every slot's key to `table.EMPTY`. -/
theorem clear_loop_empty {α : Type} :
    ∀ (iter : core.slice.iter.IterMut (table.Slot α))
      (back : core.slice.iter.IterMut (table.Slot α) → core.slice.iter.IterMut (table.Slot α))
      (res : core.slice.iter.IterMut (table.Slot α)),
      (∀ im : core.slice.iter.IterMut (table.Slot α),
        (∀ j (hj : j < im.slice.val.length), iter.i ≤ j → (im.slice.val[j]'hj).key = table.EMPTY) →
        ∀ slot ∈ (back im).slice.val, slot.key = table.EMPTY) →
      table.Table.clear_loop iter back = ok res →
      ∀ slot ∈ res.slice.val, slot.key = table.EMPTY := by
  partial_induct table.Table.clear_loop
  intro loop ih iter back res hback h
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [bind_ok] at h
    refine ih _ _ res ?_ h
    intro im him
    apply hback
    intro j hj hge
    dsimp only at hj ⊢
    simp only [Slice.setAtNat, Slice.from_val] at hj ⊢
    by_cases hji : iter.i = j
    · subst hji; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne hji]
      exact him j (by simpa [List.length_set] using hj) (show iter.i + 1 ≤ j by omega)
  · rename_i hge
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply hback
    intro j hj hij
    dsimp only at hj
    have hlen : iter.slice.val.length = iter.slice.len := rfl
    omega

/-- Clearing a consistent table removes every occupied slot. -/
theorem table_clear_empty {α : Type} {copy : core.marker.Copy α} {default : core.default.Default α}
    {t t' : table.Table α} (hr : TableClearable t)
    (h : table.Table.clear copy default t = ok t') : ∀ k x, ¬ TableHas t' k x := by
  unfold table.Table.clear at h
  split at h
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr shrunk =>
      cases Result.ok_injective h
      split at hs
      · obtain ⟨i2, -, hs⟩ := bind_eq_ok hs
        dsimp only at hs
        split at hs
        · cases Result.ok_injective hs
          intro k x ⟨member, _⟩
          simp [alloc.vec.Vec.new] at member
        · cases Result.ok_injective hs
      · cases Result.ok_injective hs
    | inl u =>
      obtain ⟨⟨iter, into_back⟩, hiter, h⟩ := bind_eq_ok h
      obtain ⟨res, hres, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
        core.slice.Slice.iter_mut at hiter
      simp only [bind_ok] at hiter
      have hpair := Result.ok_injective hiter
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hempty := clear_loop_empty _ _ _
        (fun im him slot hmem => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
          exact him j hj (Nat.zero_le _)) hres
      intro k x ⟨member, distinct⟩
      have empty : memoKeyWords k = table.EMPTY := hempty ⟨memoKeyWords k, x⟩ member
      exact distinct (memo_key_words_inj (empty.trans memo_key_words_empty.symm))
  · cases Result.ok_injective h
    apply hr
    scalar_tac

/-- Clearing a consistent table preserves its physical consistency. -/
theorem TableClearable.clear {t t' : table.Table T} (ready : TableClearable t)
    (h : table.Table.clear C D t = ok t') : TableClearable t' :=
  fun _ => table_clear_empty ready h

/-- A default table has no occupied entries. -/
theorem table_default_empty {t : table.Table T}
    (h : table.Table.Insts.CoreDefaultDefault.default C D = ok t) : ∀ k v, ¬ TableHas t k v := by
  unfold table.Table.Insts.CoreDefaultDefault.default at h
  obtain ⟨x, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp [TableHas, alloc.vec.Vec.new]

theorem TableClearable.default {t : table.Table T}
    (h : table.Table.Insts.CoreDefaultDefault.default C D = ok t) : TableClearable t :=
  fun _ => table_default_empty h

end Layered.Nbe
