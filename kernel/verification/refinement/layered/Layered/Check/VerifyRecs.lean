import Layered.Check.SuppliedRecs
import Layered.Check.RecursorDeclarations
import Layered.Check.MinorPremise
import Layered.Check.GenerateInnerBasics
import Layered.Check.NestedRestoreBasics

/-!
# Supplied-Recursor Verification Helpers

Iterator helpers shared with supplied-recursor verification and equality checks.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem find_some_spec {T P : Type} {inst : core.ops.function.FnMut P T Bool} {p0 : P} {Q : T → Prop}
    (hq : ∀ x b p', inst.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ {it it' : core.slice.iter.Iter T} {x : T},
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find inst it p0 = Result.ok (some x, it') →
      x ∈ sliceRest it ∧ Q x := by
  intro it it' x h
  refine ⟨slice_find_mem h, ?_⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at h
  revert h
  suffices ∀ (it it' : core.slice.iter.Iter T) (p : P) (o : Option T),
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) inst it p = Result.ok (o, it') → p = p0 →
      ∀ x, o = some x → Q x from fun h => this _ _ _ _ h rfl x rfl
  intro it it' p o h
  revert h
  revert it it' p o
  partial_induct StdModel.find
  intro loop ih it it' p o h hp x hx
  subst hp
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; cases hx
  | some y =>
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep
    · exact ih _ _ _ _ h rfl x hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hx
      exact hQ rfl

theorem filter_pops {I T P : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {p : core.ops.function.FnMut P T Bool} {q : P → T → Bool}
    (hq : ∀ (c : P) x b c', p.call_mut c x = Result.ok (b, c') → b = q c x ∧ c' = c) :
    NextPops (StdModel.filterNext it p) (fun f => (rest f.source).filter (q f.predicate)) := by
  suffices ∀ m out, StdModel.filterNext it p m = Result.ok out →
      out.1 = ((rest m.source).filter (q m.predicate)).head? ∧
        (rest out.2.source).filter (q out.2.predicate) = ((rest m.source).filter (q m.predicate)).tail from
    fun m m' o h => this m (o, m') h
  partial_induct StdModel.filterNext
  intro loop ih m out h
  obtain ⟨⟨item, it1⟩, hn, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases hr : rest m.source with
  | nil =>
    rw [hr] at ho hrest
    subst ho
    cases Result.ok_injective h1
    simp [hrest]
  | cons x xs =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    obtain ⟨⟨keep, pr⟩, hk, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨rfl, rfl⟩ := hq _ _ _ _ hk
    cases hkeep : q m.predicate x
    · rw [hkeep] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨h3, h4⟩ := ih _ _ h2
      simp only at h3 h4
      rw [hrest] at h3 h4
      simp only [List.filter_cons, hkeep, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h3, h4⟩
    · rw [hkeep] at h2
      simp only [↓reduceIte] at h2
      cases Result.ok_injective h2
      simp [hkeep, hrest]

end Layered.Check
