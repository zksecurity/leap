/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Decide

/-! A box with one field of type α : Sort u has at most one inhabitant at each
erased instance. The legacy recursor convention still omits the motive level. -/

namespace Metalean.EligibilityTest

private abbrev sig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fun _ => 0
  nctors := fun _ => 1
  ctors := fun _ _ => ⟨1, 0, Fin.elim0, Fin.elim0⟩
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

private abbrev box {ζ : Sigs} : Inductive ζ sig where
  level := Level.param 0
  params := Tele.snoc Tele.nil (.sort (Level.param 0))
  indices := fun _ => Tele.nil
  ctors := fun _ _ =>
    ⟨fun _ => ⟨.var ⟨0, by dsimp [sig]; omega⟩, Level.param 0⟩,
      fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

example {ζ : Sigs} : (box (ζ := ζ)).Subsingleton :=
  .intro rfl (fun _ _ _ => Subsingleton.elim _ _) fun _ _ =>
    ⟨fun _ => .inl le_rfl, Fin.elim0⟩

private theorem noLarge {ζ : Sigs} : ¬ (Level.one ≤ (box (ζ := ζ)).level ∨
    sig.nsorts = 1 ∧ (box (ζ := ζ)).LegacySubsingleton) := by
  rintro (h | ⟨_, h⟩)
  · have := h (fun _ => 0)
    simp at this
  · rcases (h.2.2 0 0).1 0 with hz | ⟨i, _⟩
    · have := congrArg (Level.eval (fun _ => 1)) hz
      simp at this
    · exact Fin.elim0 i

example {ζ : Sigs} : ¬ ((box (ζ := ζ)).LegacySubsingleton ∨
    Level.one ≤ Level.imax Level.one (box (ζ := ζ)).level) := by
  rintro (h | h)
  · exact noLarge (.inr ⟨rfl, h⟩)
  · have := h (fun _ => 0)
    simp [Level.eval_imax] at this

end Metalean.EligibilityTest
