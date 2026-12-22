import Layered.Check.EngineWorld
import Layered.Nbe.Physical.InvBatchC1

/-! Basic equality and cell-transport lemmas for `TermArenasEq`, plus `intoIter_next`. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

namespace Layered.Check

private theorem cells_of_values {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (h : arenaVals a = arenaVals b) :
    arenaCell a = arenaCell b := by
  funext i
  rw [arenaCell_eq_vals ha, arenaCell_eq_vals hb, h]

theorem TermArenasEq.refl (a : scope_backend.Storage) : TermArenasEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TermArenasEq.symm {a b : scope_backend.Storage} (h : TermArenasEq a b) : TermArenasEq b a :=
  ⟨h.packed.symm, h.extra.symm, h.level_args.symm, h.wide_masks.symm, h.nats.symm, h.strs.symm, h.byte_arrays.symm⟩

theorem TermArenasEq.trans {a b c : scope_backend.Storage} (h : TermArenasEq a b) (k : TermArenasEq b c) :
    TermArenasEq a c :=
  ⟨h.packed.trans k.packed, h.extra.trans k.extra, h.level_args.trans k.level_args,
    h.wide_masks.trans k.wide_masks, h.nats.trans k.nats, h.strs.trans k.strs,
    h.byte_arrays.trans k.byte_arrays⟩

/-- Stores whose term arenas hold the same values extend each other cell for cell. -/
theorem TermArenasEq.extends {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : TermArenasExtend a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i x hx
  · rwa [← cells_of_values wa.packed wb.packed h.packed]
  · rwa [← cells_of_values wa.extra wb.extra h.extra]
  · rwa [← cells_of_values wa.level_args wb.level_args h.level_args]
  · rwa [← cells_of_values wa.wide_masks wb.wide_masks h.wide_masks]
  · rwa [← cells_of_values wa.nats wb.nats h.nats]
  · rwa [← cells_of_values wa.strs wb.strs h.strs]
  · rwa [← cells_of_values wa.byte_arrays wb.byte_arrays h.byte_arrays]

/-- Stores whose term arenas hold the same values read the same terms. -/
theorem TermArenasEq.cells_eq {a b : scope_backend.Storage} (h : TermArenasEq a b) (wa : TermStoreWF a)
    (wb : TermStoreWF b) : termCell a = termCell b := by
  have x := h.extends wa wb
  have y := h.symm.extends wb wa
  funext i
  cases ha : termCell a i with
  | none =>
    cases hb : termCell b i with
    | none => rfl
    | some v => rw [y.cells i v hb] at ha; cases ha
  | some v => exact (x.cells i v ha).symm

theorem intoIter_next {T : Type} {it it' : alloc.vec.into_iter.IntoIter T} {o : Option T}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = Result.ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ x, o = some x ∧ it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, he⟩
  · rename_i hd tl he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨hd, rfl, he.trans (by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val])⟩

end Layered.Check

namespace Layered.Stateful

/-- Neither mutable term-hint interner uses a flat-backed base map. -/
def HintBasesUnpacked (hints : scope_backend.TermHints) : Prop :=
  (alloc.sync.Arc.deref hints.heads.base).flat = none ∧
  (alloc.sync.Arc.deref hints.previous.base).flat = none

/-- The term-store hint chains use unpacked base maps. -/
theorem _root_.Layered.Terms.HintChainsOK.hintBasesUnpacked {s : scope_backend.Storage}
    (h : Layered.Terms.HintChainsOK s) : HintBasesUnpacked s.hints :=
  ⟨h.headsFlat, h.prevFlat⟩

theorem HintBasesUnpacked.of_isNone {hints hints' : scope_backend.TermHints}
    (heads : hints'.heads.base.flat.isNone = hints.heads.base.flat.isNone)
    (previous : hints'.previous.base.flat.isNone = hints.previous.base.flat.isNone)
    (before : HintBasesUnpacked hints) : HintBasesUnpacked hints' := by
  obtain ⟨hh, hp⟩ := before
  exact ⟨Option.isNone_iff_eq_none.mp (heads.trans (Option.isNone_iff_eq_none.mpr hh)),
    Option.isNone_iff_eq_none.mp (previous.trans (Option.isNone_iff_eq_none.mpr hp))⟩

end Layered.Stateful
