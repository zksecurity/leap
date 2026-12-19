module

public meta import Lean

public section

namespace Model.ProofParts

open Lean Meta Elab

/-- Collect the unproved continuations of a structural proof segment. -/
meta structure ProofParts where
  steps : Option (IO.Ref Nat)
  deferred : IO.Ref (Array (Expr × Expr))

/-- Advance one structural solver step when the current segment still has work to do. -/
meta def ProofParts.takeStep (parts : ProofParts) : BaseIO Bool := do
  let some steps := parts.steps | return true
  let count ← steps.get
  if count == 0 then return false
  steps.set (count - 1)
  return true

/-- Generalize a continuation over its local run and call hypotheses. Stable binder names allow
resuming the proof with a fresh local context in a later declaration. -/
meta def ProofParts.defer (parts : ProofParts) (names : Array (FVarId × Name))
    (goal : MVarId) : MetaM Unit := goal.withContext do
  let mut lctx ← getLCtx
  for (id, binderName) in names do
    lctx := lctx.setUserName id binderName
  let ty ← withLCtx lctx (← getLocalInstances) do
    instantiateMVars (← mkForallFVars lctx.getFVars (← goal.getType))
  let args := lctx.foldl (init := #[]) fun args decl =>
    if decl.isLet then args else args.push decl.toExpr
  let premise := mkFVar (← mkFreshFVarId)
  parts.deferred.modify (·.push (premise, ty))
  goal.assign (mkAppN premise args)

/-- Add one checked implication lemma, or finish the public theorem by discharging all
remaining continuation premises. The premises precede the original theorem type. -/
meta def assembleProofParts (theoremName : Name) (steps : Option Nat)
    (start : ProofParts → TermElabM (Expr × Expr))
    (resume : ProofParts → Expr → TermElabM Expr) : TermElabM Unit := do
  let env ← getEnv
  let partName := fun i => mkPrivateName env (.num (theoremName ++ `proofPart) i)
  let mut part := 0
  while env.contains (partName part) do part := part + 1
  let stepsRef ← steps.mapM fun count => return ← IO.mkRef count
  let parts : ProofParts := ⟨stepsRef, ← IO.mkRef #[]⟩
  let (target, proof) ← if part == 0 then start parts else do
    let prev := partName (part - 1)
    let mut ty := (← getConstInfo prev).type
    let mut body := mkConst prev
    while ty.isForall && ty.bindingName! == `continuation do
      let premise := ty.bindingDomain!
      let arg ← if let some count := stepsRef then
        if (← count.get) == 0 then do
          let hole := mkFVar (← mkFreshFVarId)
          parts.deferred.modify (·.push (hole, premise))
          pure hole
        else resume parts premise
      else resume parts premise
      body := mkApp body arg
      ty := ty.bindingBody!
    pure (ty, body)
  if part == 0 && target.isForall && target.bindingName! == `continuation then
    throwError "{theoremName}: the first binder name `continuation` is reserved for pending goals"
  let deferred ← parts.deferred.get
  if steps.isSome == deferred.isEmpty then
    throwError "{theoremName}: unexpected continuation count {deferred.size}"
  let mut type := target
  let mut value := proof.abstract (deferred.map Prod.fst)
  for (_, ty) in deferred.reverse do
    type := mkForall `continuation .implicit ty type
    value := mkLambda `continuation .implicit ty value
  if type.hasMVar || value.hasMVar then
    throwError "{theoremName}: open metavariables in the proof segment"
  addDecl (.thmDecl {
    «name» := if deferred.isEmpty then theoremName else partName part,
    levelParams := [], type, value
  })


open Lean.Elab.Command Lean.Elab.Tactic

private meta def runPart (parts : ProofParts) (ts : Syntax) (goal : MVarId) : TermElabM Unit := do
  let goals ← Tactic.run goal (withoutRecover (evalTactic ts))
  Term.synthesizeSyntheticMVarsNoPostponing
  for g in goals do parts.defer #[] g

private meta def resumePart (ts : Syntax) (parts : ProofParts) (target : Expr) : TermElabM Expr := do
  discard <| parts.takeStep
  let proof ← mkFreshExprMVar target
  let mut goal := proof.mvarId!
  while true do
    let t := (← goal.getType).consumeMData
    unless t.isForall || t.isLet do break
    goal := (← goal.intro1P).2
  runPart parts ts goal
  instantiateMVars proof

private meta def partTheoremName (decl : Name) : TermElabM Name := do
  return mkPrivateName (← getEnv) ((← getCurrNamespace) ++ decl)

/-- Start a private theorem with no universe parameters. Write all binders explicitly, including
section variables. The initial tactics prove the statement from the goals they leave open. -/
scoped elab "start_proof " decl:ident bs:bracketedBinder* " : " ty:term " := " "by " ts:tacticSeq : command =>
  liftTermElabM do
    let n ← partTheoremName decl.getId
    assembleProofParts n (some 1) (fun parts =>
      Term.elabBinders bs fun xs => do
        let raw ← Term.elabType ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let target ← instantiateMVars raw
        let proof ← mkFreshExprMVar target
        runPart parts ts proof.mvarId!
        return (← instantiateMVars (← mkForallFVars xs target), ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars proof))))
      (fun _ _ => throwError "proof already started")

/-- Continue with the first pending goal, carrying the others forward. -/
scoped elab "resume_proof " decl:ident " := " "by " ts:tacticSeq : command =>
  liftTermElabM do
    let n ← partTheoremName decl.getId
    assembleProofParts n (some 1) (fun _ => throwError "missing proof") (resumePart ts)

/-- Discharge the remaining goals and add the theorem at its original type. -/
scoped elab "finish_proof " decl:ident " := " "by " ts:tacticSeq : command =>
  liftTermElabM do
    let n ← partTheoremName decl.getId
    assembleProofParts n none (fun _ => throwError "missing proof") (resumePart ts)

end Model.ProofParts
