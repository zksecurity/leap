module

public import SessionTheory.Nested.MemoGuard

/-!
# Replay after a completed append

Only the negative application tests need to be recorded. Successful hits
remain hits and a completed selection can always read its original ordinal.
The queue at replay may be arbitrary and is returned unchanged.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv} {σ τ υ : State Hd Pl}

theorem Extends.initial (h : Extends σ τ) : σ.1 <+: τ.1 := by
  obtain ⟨added, he, _⟩ := h
  exact ⟨added, he.symm⟩

theorem Select.replay {ls} {ci : Container Hd Pl} {ds i}
    (h : Select ls ci ds σ i τ) (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (later : τ.1 <+: υ.1) : Select ls ci ds υ i υ := by
  obtain ⟨hi, hk⟩ := h.position self
  obtain ⟨more, eq⟩ := later
  refine .existing ⟨i, by rw [← eq, List.length_append]; omega⟩ ?_
  change (υ.1[i]'(by rw [← eq, List.length_append]; omega)).key = _
  simpa only [← eq, List.getElem_append_left hi] using hk

section
variable (cat : Catalogue Hd Pl) (primary : List Hd) (privAt : Nat → Hd)
    (np : Nat) (lsB : List RawUniv) (test : Tree Hd) (reg : List (Entry Hd Pl))

/-- A negative application test reached by the replacement traversal. Only
a miss descends into an application. Each later child starts at the state
returned by its preceding siblings. -/
inductive Tested :
    Nat → Tree Hd → State Hd Pl → Prop where
  | here {cb f a} {σ : State Hd Pl} : test = .app f a → reg = σ.1 →
      Miss cat primary privAt σ.1 (.app f a) → Tested cb (.app f a) σ
  | fn {cb f a} {σ : State Hd Pl} : Miss cat primary privAt σ.1 (.app f a) →
      Tested cb f σ → Tested cb (.app f a) σ
  | arg {cb f a} {σ : State Hd Pl} {f' τ} : Miss cat primary privAt σ.1 (.app f a) →
      Body cat primary privAt np lsB cb f σ f' τ → Tested cb a τ → Tested cb (.app f a) σ
  | piDom {cb n bi t b σ} : Tested cb t σ → Tested cb (.pi n bi t b) σ
  | piBody {cb n bi t b σ t' τ} : Body cat primary privAt np lsB cb t σ t' τ →
      Tested (cb + 1) b τ → Tested cb (.pi n bi t b) σ
  | lamDom {cb n bi t b σ} : Tested cb t σ → Tested cb (.lam n bi t b) σ
  | lamBody {cb n bi t b σ t' τ} : Body cat primary privAt np lsB cb t σ t' τ →
      Tested (cb + 1) b τ → Tested cb (.lam n bi t b) σ
  | letType {cb n nd t v b σ} : Tested cb t σ → Tested cb (.letE n nd t v b) σ
  | letValue {cb n nd t v b σ t' τ} : Body cat primary privAt np lsB cb t σ t' τ →
      Tested cb v τ → Tested cb (.letE n nd t v b) σ
  | letBody {cb n nd t v b σ t' τ v' υ} : Body cat primary privAt np lsB cb t σ t' τ →
      Body cat primary privAt np lsB cb v τ v' υ → Tested (cb + 1) b υ → Tested cb (.letE n nd t v b) σ
  | proj {cb n i x σ} : Tested cb x σ → Tested cb (.proj n i x) σ
  | mdata {cb md x σ} : Tested cb x σ → Tested cb (.mdata md x) σ
end

theorem Tested.scope {test reg cb e}
    (h : Tested cat primary privAt np lsB test reg cb e σ) :
    σ.1 <+: reg ∧ Miss cat primary privAt reg test ∧
      ∀ x, test.Occurs (· = x) → e.Occurs (· = x) := by
  induction h with
  | here et er m => subst_vars; exact ⟨List.prefix_refl _, m, fun _ hx => hx⟩
  | fn _ _ ih | piDom _ ih | lamDom _ ih | letType _ ih =>
    exact ⟨ih.1, ih.2.1, fun x hx => .inl (ih.2.2 x hx)⟩
  | arg _ ht _ ih | piBody ht _ ih | lamBody ht _ ih =>
    exact ⟨ht.extendsState.initial.trans ih.1, ih.2.1, fun x hx => .inr (ih.2.2 x hx)⟩
  | letValue ht _ ih =>
    exact ⟨ht.extendsState.initial.trans ih.1, ih.2.1, fun x hx => .inr (.inl (ih.2.2 x hx))⟩
  | letBody ht hv _ ih =>
    exact ⟨(ht.extendsState.trans hv.extendsState).initial.trans ih.1, ih.2.1,
      fun x hx => .inr (.inr (ih.2.2 x hx))⟩
  | proj _ ih | mdata _ ih => exact ih

end Leap.SessionTheory.Nested
