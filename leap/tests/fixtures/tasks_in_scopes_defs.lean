import Lean
open Lean Meta Elab Tactic Command

/-- Work of `MetaM` with a variable and a metavariable of its own, around a pause. -/
def work (label : String) (ms : UInt32) : MetaM String :=
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let e ← mkAppM ``Nat.succ #[m]
    if ms > 0 then IO.sleep ms
    unless (← isDefEq m x) do throwError "not assigned"
    let e ← instantiateMVars e
    check e
    return s!"{label} {ms}: {← ppExpr e} : {← ppExpr (← inferType e)}"

/-- What the tasks of `unlogged` came to. -/
initialize results : IO.Ref (Array String) ← IO.mkRef #[]

/-- Starts a task that nothing waits for. -/
elab "unlogged " ms:num : tactic => do
  let ms := ms.getNat.toUInt32
  let act ← Core.wrapAsync (cancelTk? := none) fun (_ : Unit) => (work "tactic" ms).run'
  discard <| BaseIO.asTask do
    let r ← (act ()).toBaseIO
    results.modify (·.push (match r with | .ok s => s | .error _ => s!"tactic {ms} failed"))

/-- Logs a task, which the command's messages wait for. -/
elab "logged " ms:num : tactic => do
  let ms := ms.getNat.toUInt32
  let act ← Term.wrapAsyncAsSnapshot (cancelTk? := none) fun (_ : Unit) => do logInfo (← work "logged" ms)
  Core.logSnapshotTask { stx? := none, cancelTk? := none, task := ← BaseIO.asTask (act ()) }

/-- Logs a task that works with the variables of the goal after a pause. -/
elab "later " ms:num : tactic => withMainContext do
  let ms := ms.getNat.toUInt32
  let g ← getMainGoal
  let act ← Term.wrapAsyncAsSnapshot (cancelTk? := none) fun (_ : Unit) => g.withContext do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    if ms > 0 then IO.sleep ms
    for x in (← getLCtx).getFVars do
      if (← isDefEq (← inferType x) (mkConst ``Nat)) then
        unless (← isDefEq m x) do logError "not assigned"
        logInfo m!"{← instantiateMVars (← mkAppM ``Nat.succ #[m])}"
        break
  Core.logSnapshotTask { stx? := none, cancelTk? := none, task := ← BaseIO.asTask (act ()) }

/-- A linter that waits for a task of its own, while tasks of the declaration's elaboration could go on. -/
def lint : Linter where
  name := `lint
  run stx := do
    unless stx.isOfKind ``Parser.Command.declaration && (stx.find? (·.isOfKind `tacticUnlogged_)).isSome do return
    let act ← Command.wrapAsync (cancelTk? := none) fun (_ : Unit) => liftTermElabM (work "linter" 60)
    match (← EIO.asTask (act ())).get with
    | .ok s => logInfo s
    | .error _ => logError "the linter's task failed"

initialize addLinter lint
