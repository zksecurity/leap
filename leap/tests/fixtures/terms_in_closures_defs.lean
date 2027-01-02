import Lean
open Lean Meta Elab Term

/-- Logs the block's result type and tells whether Lean's own metavariable context has its value. -/
syntax (name := resultType) "result_type" : doElem
@[doElem_elab resultType] def elabResultType : Do.DoElab := fun _ dec => do
  let type := (← Do.getReturnCont).resultType
  let mctx ← getMCtx
  let known := !type.isMVar || (mctx.getExprAssignmentCore? type.mvarId!).isSome || (mctx.findDecl? type.mvarId!).isSome
  logInfo m!"{type}, known: {known}"
  dec.continueWithUnit
@[doElem_control_info resultType] def resultTypeInfo : Do.ControlInfoHandler := fun _ => return Do.ControlInfo.pure

/-- Elaborates a `do` block by Lean's function rather than as a term. -/
elab "lean_do " body:doSeq " : " type:term : term => do
  Do.elabDoWith .default body (some (← elabType type))

/-- A continuation that alone knows a universe metavariable and a metavariable. -/
elab "captured" : term => do
  let u ← mkFreshLevelMVar
  let m ← mkFreshExprMVar (mkConst ``Nat)
  elabToSyntax (fun _ => do
      let mctx ← getMCtx
      logInfo m!"universe known: {(mctx.lDecls.find? u.mvarId!).isSome}, metavariable known: {(mctx.findDecl? m.mvarId!).isSome}"
      return mkNatLit 2)
    fun stx => elabTerm stx (mkConst ``Nat)
