import Lean
open Lean Meta

private def runCmds (env : Environment) (src : String) (file := "Session.lean") : IO (List String) := do
  let s ← Elab.IO.processCommands (Parser.mkInputContext src file) {} (Elab.Command.mkState env {} {})
  let mut out := []
  for msg in s.commandState.messages.toList do
    out := (← msg.toString).trimAsciiEnd.toString :: out
  return out.reverse

private def mkVarProbeSrc (tag : String) (count : Nat) : String :=
  s!"open Lean Meta Elab Command
run_cmd liftTermElabM do
  let mut savedF := #[]
  let mut savedM := #[]
  let mut savedL := #[]
  for i in [:{count}] do
    let x := FVarId.mk (.num `{tag}F i)
    let y := FVarId.mk (.num `{tag}Y i)
    let lctx := (← getLCtx).mkLocalDecl x `x (mkSort (.succ .zero))
    let lctx := lctx.mkLocalDecl y `y (mkFVar x)
    let e ← withLCtx lctx #[] <| inferType (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))
    if e.fvarId! != x then throwError \"bad fvar {tag} \{i} got \{e.fvarId!.name}\"
    let ew ← withLCtx lctx #[] <| whnf (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))
    if ew.fvarId! != y then throwError \"bad whnf {tag} \{i} got \{ew.fvarId!.name}\"
    let lm ← mkFreshLevelMVar
    let m ← mkFreshExprMVar (some (mkSort (.succ lm))) (userName := .num `{tag}M i)
    let mt ← inferType m
    let .sort (.succ lm') := mt | throwError \"bad mvar type {tag} \{i}\"
    if lm'.mvarId! != lm.mvarId! then throwError \"bad lmvar {tag} \{i}\"
    if m.mvarId! != m.mvarId! then throwError \"bad mvar {tag} \{i}\"
    savedF := savedF.push e
    savedM := savedM.push m
    savedL := savedL.push lm'
  logInfo s!\"{tag}: \{savedF[0]!.fvarId!.name} \{savedM.size} \{savedL.size}\"
"

private def mkScratchBurstSrc (tag : String) (iters : Nat) : String :=
  s!"open Lean Meta Elab Command
run_cmd liftTermElabM do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let mut acc : Expr := k
    for i in [:{iters}] do
      acc := mkApp2 (mkConst ``Nat.add) k (mkNatLit i)
      let _ ← inferType acc
    let ty ← inferType acc
    if ty != mkConst ``Nat then throwError \"bad burst {tag}\"
"

unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := `Lean }] {}

  -- 1. Two sequential processCommands calls (4 vars each: FVar, MVar, LMVar) + two commands in one call
  for line in (← runCmds env (mkVarProbeSrc "seqA" 4) "SeqA.lean") do IO.println line
  for line in (← runCmds env (mkVarProbeSrc "seqB" 4) "SeqB.lean") do IO.println line
  let twoInOne := mkVarProbeSrc "cmdA" 6 ++ "\n" ++ mkVarProbeSrc "cmdB" 6
  for line in (← runCmds env twoInOne "TwoCmds.lean") do IO.println line

  -- 2. Nested processCommands (500 FVars + MVars + LMVars in outer and inner)
  let nestedSrc := "open Lean Meta Elab Command
run_cmd liftTermElabM do
  let mut savedF := #[]
  let mut savedM := #[]
  let mut savedL := #[]
  for i in [:500] do
    let x := FVarId.mk (.num `outside i)
    let y := FVarId.mk (.num `outsideY i)
    let lctx := (← getLCtx).mkLocalDecl x `x (mkSort (.succ .zero))
    let lctx := lctx.mkLocalDecl y `y (mkFVar x)
    let e ← withLCtx lctx #[] <| inferType (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))
    if e.fvarId! != x then throwError \"bad outside {i} got {e.fvarId!.name}\"
    let lm ← mkFreshLevelMVar
    let m ← mkFreshExprMVar (some (mkSort (.succ lm)))
    savedF := savedF.push e
    savedM := savedM.push m
    savedL := savedL.push lm
  let env ← getEnv
  let inner := \"open Lean Meta Elab Command\\nrun_cmd liftTermElabM do\\n  let mut savedF := #[]\\n  for i in [:500] do\\n    let x := FVarId.mk (.num `inside i)\\n    let y := FVarId.mk (.num `insideY i)\\n    let lctx := (← getLCtx).mkLocalDecl x `x (mkSort (.succ .zero))\\n    let lctx := lctx.mkLocalDecl y `y (mkFVar x)\\n    let e ← withLCtx lctx #[] <| inferType (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))\\n    if e.fvarId! != x then throwError \\\"bad inside {i} got {e.fvarId!.name}\\\"\\n    let lm ← mkFreshLevelMVar\\n    let m ← mkFreshExprMVar (some (mkSort (.succ lm)))\\n    let .sort (.succ lm') ← inferType m | throwError \\\"bad inner lm {i}\\\"\\n    if lm'.mvarId! != lm.mvarId! then throwError \\\"bad inner lm id {i}\\\"\\n    savedF := savedF.push e\\n  logInfo (toString savedF[0]!.fvarId!.name)\\n\"
  let s ← Elab.IO.processCommands (Parser.mkInputContext inner \"Inner.lean\") {} (Elab.Command.mkState env {} {})
  for msg in s.commandState.messages.toList do logInfo (← msg.data.toString)
  let .sort (.succ lm0') ← inferType savedM[0]! | throwError \"bad outer m0\"
  if lm0'.mvarId! != savedL[0]!.mvarId! then throwError \"outer lm0 changed\"
  logInfo (toString savedF[0]!.fvarId!.name)
"
  for line in (← runCmds env nestedSrc "Nested.lean") do IO.println line

  -- 3. Escaped open FVar/MVar/LMVar handles held across sequential processCommands calls
  let prevPreds ← Lean.Linter.builtinUnusedVariablesIgnoreFnsRef.get
  let escSrc := "open Lean Meta Elab Command
run_cmd liftTermElabM do
  let x := FVarId.mk (.num `escapedF 7)
  let y := FVarId.mk (.num `escapedY 7)
  let lctx := (← getLCtx).mkLocalDecl x `x (mkSort (.succ .zero))
  let lctx := lctx.mkLocalDecl y `y (mkFVar x)
  let eF ← withLCtx lctx #[] <| inferType (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))
  let lm ← mkFreshLevelMVar
  let m ← mkFreshExprMVar (some (mkSort (.succ lm)))
  let expectedM := m.mvarId!
  let expectedL := lm.mvarId!
  Lean.Linter.builtinUnusedVariablesIgnoreFnsRef.modify fun ps =>
    ps.push fun _ _ _ => eF.fvarId! == x && m.mvarId! == expectedM && lm.mvarId! == expectedL
"
  for line in (← runCmds env escSrc "Esc1.lean") do IO.println line
  for line in (← runCmds env (mkVarProbeSrc "afterEsc" 8) "Esc2.lean") do IO.println line
  let escOk := ((← Lean.Linter.builtinUnusedVariablesIgnoreFnsRef.get).back!) .missing [] { toOptions := {}, linterSets := {} }
  Lean.Linter.builtinUnusedVariablesIgnoreFnsRef.set prevPreds
  IO.println s!"escaped_open_ok={escOk}"

  -- 4. Suspended fiber 0 with live native frames (FiberContext) + IO.sleep while child runs processCommands
  let fiberSrc := "open Lean Meta Elab Command
run_cmd liftTermElabM do
  let x := FVarId.mk (.num `fiberOuter 0)
  let lctx := (← getLCtx).mkLocalDecl x `x (mkConst ``Nat)
  let m ← withLCtx lctx #[] <| mkFreshExprMVar (some (mkConst ``Nat))
  m.mvarId!.assign (mkApp (mkConst ``Nat.succ) (mkFVar x))
  let env ← getEnv
  let childSrc := \"def fChild1 : Nat := 1\\ndef fChild2 : Nat := fChild1 + 2\\ndef fChild3 : Nat := fChild2 + 3\\n\"
  let task ← IO.asTask do
    let s ← Elab.IO.processCommands (Parser.mkInputContext childSrc \"Child.lean\") {} (Elab.Command.mkState env {} {})
    let ok := s.commandState.messages.toList.isEmpty && s.commandState.env.contains `fChild3
    return ok
  IO.sleep 30
  let childOk ← IO.ofExcept (← IO.wait task)
  let inst ← withLCtx lctx #[] <| instantiateMVars m
  let ty ← withLCtx lctx #[] <| inferType inst
  let ok := childOk && ty == mkConst ``Nat && inst == mkApp (mkConst ``Nat.succ) (mkFVar x)
  logInfo s!\"fiber_sleep_ok={ok}\"
"
  for line in (← runCmds env fiberSrc "Fiber.lean") do IO.println line

  -- 5. Post-scope rewind_scratch_terms (> 32,768 local terms):
  --    5a: idle program crosses threshold, retained ConstantInfo and Expr stay valid
  let anchorState ← Elab.IO.processCommands
    (Parser.mkInputContext "def anchorFn (n : Nat) : Nat := n + 7\n" "Anchor.lean")
    {} (Elab.Command.mkState env {} {})
  let some anchorInfo := anchorState.commandState.env.find? `anchorFn
    | throw (IO.userError "missing anchorFn")
  let heldExpr := anchorInfo.type
  let heldVal := anchorInfo.value!
  for round in [:40] do
    let msgs ← runCmds env (mkScratchBurstSrc s!"r{round}" 1000) s!"Burst{round}.lean"
    if !msgs.isEmpty then throw (IO.userError s!"burst {round} failed: {msgs}")
  let checkAnchor :=
    anchorInfo.name == `anchorFn
    && heldExpr == mkForall `n .default (mkConst ``Nat) (mkConst ``Nat)
    && heldVal.isLambda
  IO.println s!"rewind_retained_ok={checkAnchor}"

  --    5b: pending task held across threshold
  let promise ← IO.Promise.new
  let pendingTask := promise.result?.map fun _ =>
    anchorInfo.name == `anchorFn && heldExpr == mkForall `n .default (mkConst ``Nat) (mkConst ``Nat)
  for round in [:40] do
    let msgs ← runCmds env (mkScratchBurstSrc s!"t{round}" 1000) s!"TaskBurst{round}.lean"
    if !msgs.isEmpty then throw (IO.userError s!"task burst {round} failed: {msgs}")
  promise.resolve ()
  let taskOk := pendingTask.get
  IO.println s!"rewind_task_ok={taskOk}"

  --    5c: outer MetaM active across threshold (holding live native handle & MetavarContext)
  let outerMetaAct : MetaM Bool := do
    let x := FVarId.mk (.num `metaOuter 1)
    let y := FVarId.mk (.num `metaOuterY 1)
    let lctx := (← getLCtx).mkLocalDecl x `x (mkSort (.succ .zero))
    let lctx := lctx.mkLocalDecl y `y (mkFVar x)
    let heldFVar ← withLCtx lctx #[] <| inferType (mkApp2 (mkConst ``id [.succ .zero]) (mkFVar x) (mkFVar y))
    let m ← withLCtx lctx #[] <| mkFreshExprMVar (some (mkFVar x))
    m.mvarId!.assign (mkFVar y)
    for round in [:40] do
      let msgs ← runCmds env (mkScratchBurstSrc s!"m{round}" 1000) s!"MetaBurst{round}.lean"
      if !msgs.isEmpty then throwError "meta burst {round} failed"
    let inst ← withLCtx lctx #[] <| instantiateMVars m
    let ty ← withLCtx lctx #[] <| inferType inst
    return (heldFVar.fvarId! == x && inst == mkFVar y && ty == mkFVar x)
  let (metaOk, _) ← (outerMetaAct.run' {} {}).toIO { fileName := "OuterMeta.lean", fileMap := default } { env := env }
  IO.println s!"rewind_outer_meta_ok={metaOk}"
