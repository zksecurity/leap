import Lean

/-! Instance goals about a variable that Lean code declares again as a `let`, as Qq does for `$x =Q value`: each goal
has the instances of its own value. -/

open Lean Meta Elab Term

class Named (α : Type) where
  name : String

instance forNat : Named Nat := ⟨"Nat"⟩
instance forInt : Named Int := ⟨"Int"⟩

/-- The instance `body` is, elaborated where `x` is declared as `let x := value`, checked to be `expected`. -/
elab "where_is " x:ident " := " value:term " in " body:term " finds " expected:ident : term => do
  let some x ← isLocalIdent? x | throwUnsupportedSyntax
  let value ← elabTerm value none
  let d ← x.fvarId!.getDecl
  let lctx := (← getLCtx).modifyLocalDecl x.fvarId! fun _ =>
    .ldecl d.index d.fvarId d.userName d.type value false d.kind
  withLCtx lctx (← getLocalInstances) do
    let inst ← instantiateMVars (← elabTermAndSynthesize body none)
    unless inst.getAppArgs.back!.isConstOf expected.getId do throwError "found {inst}"
  return mkConst ``Unit.unit

#check fun (α : Type) => (where_is α := Nat in Named.name α finds forNat)
#check fun (α : Type) => (where_is α := Int in Named.name α finds forInt)
#check fun (α : Type) => (where_is α := Nat in Named.name α finds forNat)

noncomputable def atInt (α : Type) : Unit := where_is α := Int in Named.name α finds forInt
noncomputable def atNat (α : Type) : Unit := where_is α := Nat in Named.name α finds forNat

/-- A goal made where `x` is `let x := value` has no instance where `x` has no value. -/
elab "back_from " x:ident " := " value:term : term => do
  let some x ← isLocalIdent? x | throwUnsupportedSyntax
  let value ← elabTerm value none
  let d ← x.fvarId!.getDecl
  let lctx := (← getLCtx).modifyLocalDecl x.fvarId! fun _ =>
    .ldecl d.index d.fvarId d.userName d.type value false d.kind
  let goal ← withLCtx lctx (← getLocalInstances) do
    let goal := mkApp (mkConst ``Named) (← x.fvarId!.getDecl).toExpr
    unless (← synthInstance? goal).isSome do throwError "no instance of {goal} at its value"
    return goal
  if let some inst ← withFreshCache <| synthInstance? goal then throwError "found {inst} without a value"
  return mkConst ``Unit.unit

#check fun (α : Type) => (back_from α := Nat)
#check fun (α : Type) => (back_from α := Int)
