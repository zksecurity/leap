import Lean
open Lean

private def runCmds (env : Environment) (src : String) (fname := "<cmd>") : IO (Environment × List String) := do
  let ictx := Parser.mkInputContext src fname
  let st := Elab.Command.mkState env {} {}
  let s ← Elab.IO.processCommands ictx {} st
  let msgs ← s.commandState.messages.toList.mapM (fun m => do pure (← m.data.toString).trimAsciiEnd.toString)
  return (s.commandState.env, msgs)

/--
info: batch_vars_and_errors: true
batch_held_mctx_and_fvar: true
batch_task_ok: true
seq_held_const_and_expr: true
seq_outer_mctx_safe: true
nested_cmds_outer_lctx_safe: true
-/
#guard_msgs in
#eval show IO Unit from do
  enableInitializersExecution
  let base ← importModules (loadExts := true) #[{ module := `Lean }] {}

  -- 1. Multi-command batch with section variables, repeated local binders, type error, and kernel refusal.
  let batchSrc := "
section S
variable (x : Nat) (y : String)
def f1 (a : Nat) := a + x
theorem t1 (a : Nat) : f1 x a = a + x := rfl
def badType : Nat := \"oops\"
open Lean Elab Command in
run_cmd liftCoreM <| addDecl <| .defnDecl {
  name := `badKernel, levelParams := [], type := mkConst ``Nat,
  value := mkStrLit \"bad\", hints := .opaque, safety := .safe
}
def f2 (b : Nat) := b + x + y.length
theorem t2 (b : Nat) : f2 x y b = b + x + y.length := rfl
end S
#eval f2 3 \"abcd\" 5
"
  let (e1, m1) ← runCmds base batchSrc "Batch.lean"
  let batchVarsAndErrors :=
    e1.contains `f1 && e1.contains `f2 && m1.length == 3 &&
    m1.any (fun s => (s.splitOn "Type mismatch").length > 1) &&
    m1.any (fun s => (s.splitOn "(kernel) declaration type mismatch").length > 1) &&
    m1.any (· == "12")

  -- 2. Live MetavarContext and open FVar carried in Command.State.messages across commands inside one batch.
  let heldSrc := "
open Lean Elab Command Meta
run_cmd liftTermElabM do
  withLocalDeclD `carriedFVar (mkConst ``Nat) fun fv => do
    let m ← mkFreshExprMVar (some (mkConst ``Nat))
    m.mvarId!.assign (mkApp2 (mkConst ``Nat.add) fv (mkNatLit 7))
    logInfo m!\"HELD={mkApp2 (mkConst ``Nat.add) m (mkNatLit 1)}\"
def unrelated1 (z : Nat) := z + 1
theorem unrelated2 (z : Nat) : unrelated1 z = z + 1 := rfl
def unrelated3 (w : Nat) := w + 2
theorem unrelated4 (w : Nat) : unrelated3 w = w + 2 := rfl
"
  let (e2, m2) ← runCmds base heldSrc "Held.lean"
  let batchHeldMctxAndFvar :=
    e2.contains `unrelated4 && m2 == ["HELD=(carriedFVar.add 7).add 1"]

  -- 3. Live IO.asTask across an intervening multi-command batch (both outer and nested).
  let outerTask ← IO.asTask (pure (20 + 22 : Nat))
  let taskSrc := "
def mid1 (k : Nat) := k * 2
theorem mid2 (k : Nat) : mid1 k = k * 2 := rfl
open Lean Elab Command in
run_cmd do
  let innerTask ← IO.asTask (pure (10 + 32 : Nat))
  let env ← getEnv
  let ictx := Parser.mkInputContext \"def inner1 (a : Nat) := a + 1\\ntheorem inner2 (a : Nat) : inner1 a = a + 1 := rfl\\n\" \"InnerTask.lean\"
  let _ ← Elab.IO.processCommands ictx {} (Elab.Command.mkState env {} {})
  let v ← IO.ofExcept innerTask.get
  logInfo m!\"INNER_TASK={v}\"
"
  let (e3, m3) ← runCmds base taskSrc "Task.lean"
  let outerVal ← IO.ofExcept outerTask.get
  let batchTaskOk := e3.contains `mid1 && e3.contains `mid2 && outerVal == 42 && m3 == ["INNER_TASK=42"]

  -- 4. Sequential processCommands calls while holding a ConstantInfo and closed Expr from call 1.
  let (s0, ms0) ← runCmds base "def firstDef (n : Nat) : Nat := n + 10\n"
  let heldCi := s0.find? `firstDef
  let heldExpr := heldCi.bind (·.value?)
  let mut cur := s0
  let mut seqOk := ms0.isEmpty
  for i in [0:10] do
    let (next, mi) ← runCmds cur s!"def seqDef{i} (n : Nat) : Nat := n + {i}\ntheorem seqThm{i} (n : Nat) : seqDef{i} n = n + {i} := rfl\n"
    cur := next
    if !mi.isEmpty then seqOk := false
  let seqHeldConstAndExpr :=
    seqOk &&
    (match heldCi, heldExpr with
    | some ci, some e => ci.name == `firstDef && !e.hasFVar && !e.hasExprMVar && cur.contains `seqDef9 && cur.contains `seqThm9
    | _, _ => false)

  -- 5. Outer MetavarContext and LocalContext created before nested processCommands remain usable afterwards
  --    (not clobbered by between-command resets inside the nested session).
  let outerCtx : Core.Context := { fileName := "<outer>", fileMap := default }
  let outerState : Core.State := { env := base }
  let (outerResult, _) ← (Meta.MetaM.run' (do
    Meta.withLocalDeclD `outerFv (mkConst ``Nat) fun fv => do
      let m ← Meta.mkFreshExprMVar (some (mkConst ``Nat))
      let (_, mInner) ← runCmds base "def insideOuter (n : Nat) : Nat := n + 3\ntheorem insideOuterThm (n : Nat) : insideOuter n = n + 3 := rfl\n"
      let fvTy ← Meta.inferType fv
      let unified ← Meta.isDefEq m (mkApp2 (mkConst ``Nat.add) fv (mkNatLit 9))
      let e ← instantiateMVars m
      let lam ← Meta.mkLambdaFVars #[fv] e
      let lamTy ← Meta.inferType lam
      return (mInner.isEmpty && fvTy == mkConst ``Nat && unified && e.hasFVar && !e.hasExprMVar && lamTy.isForall)
  )).toIO outerCtx outerState

  -- 6. Nested processCommands inside an outer processCommands command holding live fvars and mvars
  --    must not reset the shared variable arenas.
  let nestedSrc := "
open Lean Elab Command Meta
run_cmd liftTermElabM do
  withLocalDeclD `outerCmdFv (mkConst ``Nat) fun fv => do
    let m ← mkFreshExprMVar (some (mkConst ``Nat))
    let env ← getEnv
    let ictx := Parser.mkInputContext \"def nestedA (k : Nat) := k + 1\\ntheorem nestedB (k : Nat) : nestedA k = k + 1 := rfl\\n\" \"Nested.lean\"
    let s ← Elab.IO.processCommands ictx {} (Elab.Command.mkState env {} {})
    let fvTy ← inferType fv
    let okDefEq ← isDefEq m (mkApp2 (mkConst ``Nat.add) fv (mkNatLit 5))
    let lam ← mkLambdaFVars #[fv] (← instantiateMVars m)
    let lamTy ← inferType lam
    logInfo m!\"NESTED_OK={s.commandState.messages.toList.isEmpty && fvTy == mkConst ``Nat && okDefEq && lamTy.isForall}\"
"
  let (_, m6) ← runCmds base nestedSrc "NestedOuter.lean"
  let nestedCmdsOuterLctxSafe := m6 == ["NESTED_OK=true"]

  IO.println s!"batch_vars_and_errors: {batchVarsAndErrors}"
  IO.println s!"batch_held_mctx_and_fvar: {batchHeldMctxAndFvar}"
  IO.println s!"batch_task_ok: {batchTaskOk}"
  IO.println s!"seq_held_const_and_expr: {seqHeldConstAndExpr}"
  IO.println s!"seq_outer_mctx_safe: {outerResult}"
  IO.println s!"nested_cmds_outer_lctx_safe: {nestedCmdsOuterLctxSafe}"
