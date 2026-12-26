import Lean
open Lean Elab Term Command Meta

/-
`runTerm` in `LeapMeta.lean` must return the expression produced by a Lean `@[term_elab]`
without calling `instantiateMVars` on it, matching stock `elabUsingElabFnsAux`.
When an elaborator wraps an ill-typed term in an assigned metavariable of `expectedType`
(the `unchecked` pattern used by Lean's kernel-rejection tests), `ensureHasType` must see
the metavariable's declared type rather than typechecking its assigned value and turning
it into `sorry` before the kernel sees it.
-/

syntax (name := unchecked) "unchecked " term : term

@[term_elab «unchecked»]
def elabUnchecked : TermElab := fun stx expectedType? => do
  match stx with
  | `(unchecked $t) =>
    let some expectedType := expectedType? |
      tryPostpone
      throwError "invalid 'unchecked', expected type required"
    let e ← elabTerm t none
    let mvar ← mkFreshExprMVar expectedType MetavarKind.syntheticOpaque
    mvar.mvarId!.assign e
    return mvar
  | _ => throwUnsupportedSyntax

def uncheckedGood : Nat → Nat := fun _ => unchecked (42 : Nat)

#guard uncheckedGood 0 == 42

#eval show CommandElabM Unit from liftTermElabM do
  let typeStx ← `(Nat → Nat)
  let valStx ← `(fun (_ : Nat) => unchecked "bad")
  let typeExpr ← elabTermAndSynthesize typeStx none
  let valExpr ← elabTermAndSynthesize valStx (some typeExpr)
  Term.synthesizeSyntheticMVarsNoPostponing
  let msgs ← Core.getMessageLog
  if msgs.hasErrors then
    throwError "unexpected elaboration error on `unchecked`"
  let valExpr ← instantiateMVars valExpr
  if valExpr.hasSorry then
    throwError "elaborator replaced `unchecked` with sorry: {valExpr}"
  let decl := Declaration.defnDecl {
    name := `_uncheckedBadTest
    levelParams := []
    type := typeExpr
    value := valExpr
    hints := .opaque
    safety := .safe
  }
  if ((← getEnv).toKernelEnv.addDecl (← getOptions) decl).toBool then
    throwError "kernel accepted ill-typed declaration"
