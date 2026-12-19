import Layered.Check.SuppliedRows
import Layered.Check.RowClausesMapHead
import Layered.Check.NameScoping

/-!
# Dropping Names from a Binding Table

`verify_recs` removes the generated recursors the stream leaves out. The logical block still has them,
but the physical correspondence no longer resolves them: the binding table forgets their names, and the
fixed spellings that name them lose their support. Readings that never mention a dropped name, and
literal expansions whose support spellings are kept, read the same under the smaller table.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Metalean Metalean.Checker.Value

namespace Layered.Check

open Classical in
/-- The binding table `B` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Leap.EndStatement.BindingTable.drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (D : U32 → Prop) (S : Lean.Name → Prop) : BindingTable E pre :=
  { B with
    resolve := fun n => if D n then none else B.resolve n
    support := fun sp => if S sp then none else B.support sp }

/-- The spellings literal expansions read their support from. -/
def litSpellings : List Lean.Name :=
  [`Nat.zero, `Nat.succ, `List.nil, `Char, `List.cons, `Char.ofNat, `String.ofList]

section
variable {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {D : U32 → Prop} {S : Lean.Name → Prop}


theorem litC_drop {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} (h : ¬ S k) :
    litC E (B.drop D S) k us = litC E B k us := by
  simp [litC, BindingTable.drop, h]
  rfl

theorem litN_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ k, litN E (B.drop D S) (ℓ := ℓ) k = litN E B k
  | 0 => by simp only [litN]; exact litC_drop (hS _ (by simp [litSpellings]))
  | k + 1 => by
    simp only [litN]
    rw [litC_drop (hS _ (by simp [litSpellings])), litN_drop hS k]

theorem litL_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ cs, litL E (B.drop D S) (ℓ := ℓ) cs = litL E B cs
  | [] => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings]))]
  | c :: cs => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings])),
      litC_drop (hS _ (by simp [litSpellings])), litN_drop hS, litL_drop hS cs]


theorem denoteCoord_drop {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (ls : List (Level ℓ)) :
    denoteCoord E (B.drop D S) rc ls = denoteCoord E B rc ls := rfl

end



/-- The logical world `L` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Layered.Nbe.LogicalWorld.drop (L : LogicalWorld) (D : U32 → Prop) (S : Lean.Name → Prop) : LogicalWorld :=
  { L with B := L.B.drop D S }










end Layered.Check
