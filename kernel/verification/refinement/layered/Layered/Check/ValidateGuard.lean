import Kernel.Funs
import Layered.Check.Unwind

/-! The reserved shape check either continues to expected-type construction or returns directly.
A direct return leaves the term store unchanged, including successful vlean signatures. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

#decompose builtins.validate ValC.split
  afterLets (branch 0 (branch 1 (branch 1 (branch 1 (full))))) => ValC.someShape

#decompose ValC.someShape ValC.guardSplit
  afterLets (branch 1 (letAt 0 (full))) => ValC.guard

theorem ValC.vlean_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : Str} {shape : builtins.Shape}
    {s : Unit ⊕ core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (which : shape = .VLeanAccepted ∨ shape = .VLeanSound)
    (h : ValC.guard t ev ctx d nm shape = Result.ok s) :
    ∃ r, s = Sum.inr (r, t) := by
  rcases which with rfl | rfl <;> unfold ValC.guard at h <;> dsimp only at h <;>
    split at h <;> unwind h <;> exact ⟨_, (Result.ok_injective h).symm⟩

theorem ValC.guard_inr_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : Str} {shape : builtins.Shape}
    {p : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : ValC.guard t ev ctx d nm shape = Result.ok (Sum.inr p)) : p.2 = t := by
  cases shape with
  | VLeanAccepted =>
    obtain ⟨_, e⟩ := ValC.vlean_terms (.inl rfl) h
    cases Sum.inr.inj e
    rfl
  | VLeanSound =>
    obtain ⟨_, e⟩ := ValC.vlean_terms (.inr rfl) h
    cases Sum.inr.inj e
    rfl
  | Axiom | Inductive _ _ _ | Constructor _ _ _ =>
    unfold ValC.guard at h
    dsimp only at h
    split at h <;> unwind h <;> cases Result.ok_injective h <;> rfl

end Layered.Check
