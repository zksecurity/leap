import Layered.Check.GenerateNested
import Layered.Check.InductiveEndToEnd
import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# Bridging Rust Nested Inductive Admission Level Checks to `Metalean`

**Level-equality bridge (`level_eval_eq_of_terms_level_eq`):** turns
`universe.Terms.level_eq` into pointwise `Level.eval` equality (composed with
`Metalean.levelRel_of_eval_eq` and `Metalean.levelOk_of_eval_eq` in
`Metalean.Typing.NestedSupported`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Level-Equality Bridge -/

/-- `universe.Terms.level_eq t l₁ l₂ = Result.ok true` certifies pointwise semantic equality of the
denoted `Metalean.Level`s under every level valuation. -/
theorem level_eval_eq_of_terms_level_eq {t : term.Terms} {l₁ l₂ : U32} {ul₁ ul₂ : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv₁ lv₂ : Level ps.length}
    (hEv₁ : LvlEval (arenaCell t.u.levels) l₁ ul₁)
    (hEv₂ : LvlEval (arenaCell t.u.levels) l₂ ul₂)
    (hDen₁ : LvlDenotes ps ul₁ lv₁)
    (hDen₂ : LvlDenotes ps ul₂ lv₂)
    (hEq : universe.Terms.level_eq t l₁ l₂ = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv₁.eval ν = lv₂.eval ν := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have hu : ul₁ = ul₂ := verified_universe_equivalent_sound_lvlEval hEv₁ hEv₂ hEq
  subst hu
  intro ν
  let φ : U32 → Nat := fun u =>
    if hmem : u ∈ ps then ν ⟨ps.idxOf u, List.idxOf_lt_length_of_mem hmem⟩ else 0
  have hφ : ∀ i : Param ps.length, φ ps[i.val] = ν i := by
    intro i
    have hmem : ps[i.val] ∈ ps := List.getElem_mem i.isLt
    simp only [φ, hmem, ↓reduceDIte]
    congr 1
    exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)
  exact (hDen₁ ν φ hφ).symm.trans (hDen₂ ν φ hφ)

end Layered.Check
