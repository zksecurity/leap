module
public meta import Lean

/-! The visibility and the universe names under which a declaration elaborates the section variables (#1632). -/

open Lean Elab Term

/-- Reports the visibility and the universe names from a snapshot task, whose message is kept. -/
elab "Scoped" : term => do
  if (← getEnv).contains `marker then
    let said := s!"{(← getEnv).isExporting} {← getLevelNames}"
    let act ← Core.wrapAsyncAsSnapshot (fun (_ : Unit) => logInfo said) none
    Core.logSnapshotTask (.finished none (← act ()))
  return mkConst ``Nat

universe w
variable (n : Scoped)

public axiom marker : True
public structure Public where
  x : Nat
structure Private where
  x : Nat
public inductive PublicInd | mk
inductive PrivateInd | mk
mutual
public inductive Left | mk
public inductive Right | mk
end
public axiom publicAxiom.{u} : Type u
axiom privateAxiom.{u} : Type u
public theorem publicTheorem.{u} : ∀ α : Type u, α = α := fun _ => rfl
theorem privateTheorem.{u} : ∀ α : Type u, α = α := fun _ => rfl
example : True := trivial
public section
structure InPublicSection where
  x : Nat
private inductive PrivateInPublicSection | mk
example : True := trivial
end
