import Lean
open Lean

private def runCmds (env : Environment) (src : String) (fname := "<cmd>") : IO (Environment × List String × Bool) := do
  let ictx := Parser.mkInputContext src fname
  let mut st := Elab.Command.mkState env {} {}
  st := { st with infoState := { st.infoState with enabled := true } }
  let s ← Elab.IO.processCommands ictx {} st
  let msgs ← s.commandState.messages.toList.mapM (fun m => do pure (← m.toString).trimAsciiEnd.toString)
  return (s.commandState.env, msgs, !s.commandState.infoState.trees.isEmpty)

private def noRootLeak (env : Environment) : Bool :=
  !env.constants.map₂.toList.any (fun (n, _) => n.toString.contains "_leap_import_root_")

/--
info: priv_default: true
priv_custom: true
inst_clean: true
panic_clean: true
eval_msgs: [42, ({ x := 3, s := "hi" }, true)]
syntax_msgs: [100, 20, 13, 12, 99]
sorry_msgs: [<cmd>:1:8: warning: declaration uses `sorry`] has_info: true
realize_msgs: [eqns(Nat.add)=some (2), eqns(localRec)=some (2), eqns(Nat.mul)=some (2)]
realize_thms_ok: true
kernel_refusal: true
branch_isolated: true
err_recovered: true
unloaded_ok: true
nested_ok: true
set_main_mod_ok: true
nested_inc_ok: true
hygienic_macro_decls_ok: true
tactic_backtrack_ok: true
no_root_leak_all: true
-/
#guard_msgs in
#eval show IO Unit from do
  enableInitializersExecution
  let base ← importModules (loadExts := true) #[{ module := `Lean }] {}

  -- 1. private def (default anonymous mainModule and custom setMainModule), anonymous instance, panic!
  let (e1, m1, _) ← runCmds base "private def p0 := 1\nclass C (α : Type) where val : Nat\ninstance : C Nat := ⟨1⟩\ndef pBoom : Nat := panic! \"boom\"\n"
  let privDefault := e1.contains (mkPrivateName e1 `p0) && noRootLeak e1
  let instClean := e1.constants.map₂.toList.any (fun (n, _) => n.toString.startsWith "instC") && noRootLeak e1
  let panicClean := match e1.find? `pBoom with
    | some ci => !(toString ci.value!).contains "_leap_import_root_"
    | none => false
  let customBase := base.setMainModule `CustomMod
  let (eCustom, mCustom, _) ← runCmds customBase "private def p1 := 2\n"
  let privCustom := eCustom.contains (mkPrivateName customBase `p1) && m1.isEmpty && mCustom.isEmpty

  -- 2. def, structure + deriving, cross-command #eval
  let (e2, m2a, _) ← runCmds base "def baseVal := 42\nstructure Foo where\n  x : Nat\n  s : String\n  deriving Repr, DecidableEq\n"
  let (_, m2b, _) ← runCmds e2 "#eval baseVal\n#eval (Foo.mk 3 \"hi\", decide (Foo.mk 3 \"hi\" = Foo.mk 3 \"hi\"))\n"
  let evalMsgs := m2a ++ m2b

  -- 3. infixl, macro, syntax quotation + real syntax match (elabMatchSyntax), scoped notation across commands
  let (e3, m3a, _) ← runCmds base "infixl:65 \" +++ \" => fun a b => a + b * 10\nmacro \"tenx \" t:term : term => `($t * 10)\nnamespace Sc\nscoped infixl:65 \" *** \" => fun a b => a + b + 1\nend Sc\nopen Lean in\nmacro \"swap_add \" stx:term : term => do\n  match stx with\n  | `(($a + $b)) => `($b * $a)\n  | _ => `(99)\n"
  let (_, m3b, _) ← runCmds e3 "#eval 10 +++ 9\n#eval tenx 2\nopen scoped Sc in #eval 5 *** 7\n#eval swap_add (3 + 4)\n#eval swap_add 7\n"

  -- 4. sorry + infoState + diagnostic filename/position
  let (e4, m4, hasInfo) ← runCmds base "theorem s1 : True := by sorry\n"

  -- 5. realizeConst + Meta.getEqnsFor? on imported and local recursive constants across chained processCommands
  let (e5a, m5a, _) ← runCmds base "
open Lean Meta Elab Tactic in
elab \"check_eqns \" id:ident : tactic => do
  let n ← resolveGlobalConstNoOverload id
  let eqns? ← getEqnsFor? n
  logInfo m!\"eqns({n})={eqns?.map (·.size)}\"

theorem t_imp : Nat.add 1 2 = 3 := by
  check_eqns Nat.add
  rfl

def localRec : Nat → Nat | 0 => 1 | n + 1 => localRec n + 1
theorem t_loc : localRec 2 = 3 := by
  check_eqns localRec
  simp [localRec]

def localMatch (a b : Nat) : Nat :=
  match a, b with
  | 0, 0 => 1
  | _, _ => 2
theorem t_match : localMatch 0 0 = 1 := by
  simp [localMatch]
"
  let isThm (env : Environment) (n : Name) : Bool :=
    match (env.setExporting false).find? n, env.checked.get.find? n with
    | some (.thmInfo _), some (.thmInfo _) => true
    | _, _ => false
  let matchEq1 := mkPrivateName e5a `localMatch.match_1.eq_1
  let matchEq2 := mkPrivateName e5a `localMatch.match_1.eq_2
  let realizeThmsOk :=
    isThm e5a `localRec.eq_1 && isThm e5a `localRec.eq_2 &&
    isThm e5a matchEq1 && isThm e5a matchEq2
  let (e5b, m5b, _) ← runCmds e5a "
theorem t_chain : localRec 3 = 4 := by
  check_eqns Nat.mul
  simp [localRec]
"

  -- 6. kernel refusal reaches commandState.messages as stock gives it
  let (eBad, mBad, _) ← runCmds base "
open Lean Elab Tactic in
elab \"evil_assign\" : tactic => do
  (← getMainGoal).assign (Lean.mkConst ``True.intro)

theorem badKernel : False := by evil_assign
"
  let kernelRefusal := mBad.any (fun s => s.contains "(kernel)" && s.contains "declaration type mismatch")

  -- 7. env branching and error recovery
  let (eBranchA, _, _) ← runCmds e2 "def onlyInA := 1\n"
  let (eBranchB, mErr, _) ← runCmds e2 "def bad : Nat := \"nope\"\ndef afterErr := 9\n"
  let branchIsolated := eBranchA.contains `onlyInA && !eBranchB.contains `onlyInA && !e2.contains `onlyInA
  let errRecovered := !mErr.isEmpty && eBranchB.contains `afterErr

  -- 8. loadExts := false falls back cleanly (parser extensions unloaded, no panic)
  let unloaded ← importModules (loadExts := false) #[{ module := `Init }] {}
  let (eUnloaded, mUnloaded, _) ← runCmds unloaded "def u := 1\n"
  let unloadedOk := !eUnloaded.contains `u && !mUnloaded.isEmpty

  -- 9. Nested processCommands on the active import root keeps inner/outer InputContext and mainModule isolated
  let outerBase := base.setMainModule `Outer
  let nestedSrc := "
open Lean Elab Command
run_cmd do
  let inner := (← getEnv).setMainModule `Inside
  let src2 := \"theorem innerThm : True := by sorry\\n#check noInnerConstant\\nprivate def testInner := 77\\n\"
  let cmd ← Elab.IO.processCommands (Parser.mkInputContext src2 \"Inner.lean\") {} (Elab.Command.mkState inner {} {})
  for m in cmd.commandState.messages.toList do
    logInfo m!\"INNER: {(← m.toString).trimAsciiEnd}\"
  logInfo m!\"INNER_PRIV={cmd.commandState.env.contains (mkPrivateName inner `testInner)}\"
private def outside := 9
#check Lean.Name
#check Name
run_cmd logInfo m!\"OUTER_MOD={(← getEnv).mainModule}\"
theorem outerThm : True := by sorry
"
  let (eNested, mNested, _) ← runCmds outerBase nestedSrc "Outer.lean"
  let nestedOk :=
    mNested.any (fun s => s.contains "INNER: Inner.lean:1:8: warning: declaration uses `sorry`") &&
    mNested.any (fun s => s.contains "INNER: Inner.lean:2:7: error") &&
    mNested.any (fun s => s.contains "INNER_PRIV=true") &&
    mNested.any (fun s => s == "Lean.Name : Type") &&
    (mNested.filter (· == "Lean.Name : Type")).length == 2 &&
    mNested.any (fun s => s == "OUTER_MOD=Outer") &&
    mNested.any (fun s => s.startsWith "Outer.lean:" && s.contains "warning: declaration uses `sorry`") &&
    eNested.contains (mkPrivateName outerBase `outside)

  -- 10. setMainModule during processCommands propagates across native decls, callbacks, and Command.State.env
  let beforeBase := base.setMainModule `Before
  let modSrc := "
open Lean Elab Command
run_cmd modifyEnv fun env => env.setMainModule `After
private def foo := 52
run_cmd logInfo m!\"MOD={(← getEnv).mainModule}\"
run_cmd do
  let env ← getEnv
  logInfo m!\"HAS_PRIV={env.contains (mkPrivateName env `foo)}\"
#eval foo
def bar := foo
#check bar
elab \"modHere\" : term => return toExpr ((← getEnv).mainModule.toString)
#eval modHere
"
  let (eMod, mMod, _) ← runCmds beforeBase modSrc "Mod.lean"
  let setMainModOk :=
    mMod.any (· == "MOD=After") &&
    mMod.any (· == "HAS_PRIV=true") &&
    mMod.any (· == "52") &&
    mMod.any (· == "\"After\"") &&
    eMod.mainModule == `After &&
    eMod.contains (mkPrivateNameCore `After `foo)

  -- 11. Nested processCommandsIncrementally with `old? := some` keeps inner InputContext isolated
  let nestedIncSrc := "
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ictx := Parser.mkInputContext \"theorem incSorry : True := by sorry\\n\" \"InnerInc.lean\"
  let s1 ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState env {} {}) none
  let s2 ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState env {} {}) (some s1)
  for m in s2.commandState.messages.toList do
    logInfo m!\"INC: {(← m.toString).trimAsciiEnd}\"
#check Lean.Name
#check Name
run_cmd logInfo m!\"OUTER_INC_MOD={(← getEnv).mainModule}\"
"
  let (eNestedInc, mNestedInc, _) ← runCmds outerBase nestedIncSrc "OuterInc.lean"
  let nestedIncOk :=
    mNestedInc.any (fun s => s.contains "INC: InnerInc.lean:1:8: warning: declaration uses `sorry`") &&
    (mNestedInc.filter (· == "Lean.Name : Type")).length == 2 &&
    mNestedInc.any (fun s => s == "OUTER_INC_MOD=Outer")

  -- 12. Repeated macro invocations declaring hygienic names (as in multi-target `lakefile.lean`)
  let hygBase := base.setMainModule `LakefileTest
  let hygSrc := "
macro \"mk_target \" v:term : command => `(def configDecl : Nat := $v)
mk_target 10
mk_target 20
mk_target 30
"
  let (eHyg, mHyg, _) ← runCmds hygBase hygSrc "lakefile.lean"
  let hygDecls := eHyg.constants.map₂.toList.filter (fun (n, _) => n.toString.startsWith "configDecl.")
  let hygienicMacroDeclsOk := mHyg.isEmpty && hygDecls.length == 3 && noRootLeak eHyg

  -- 13. Tactic calling `addDecl` inside a backtracking native declaration (`first | ... | ...`)
  --     after queuing an auxiliary declaration must queue and backtrack cleanly without name collisions
  let backtrackSrc := "
open Lean Meta Elab
elab \"addAuxThenFail\" : tactic => do
  let some parent ← Term.getDeclName? | throwError \"no decl\"
  let n := parent ++ `tacAux
  liftM (m := CoreM) <| addDecl (.thmDecl {
    name := n
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
  throwError \"intentional tactic fail\"
theorem tRetry : True := by
  have h1 : 1 + 1 = 2 := by decide
  first
  | (have h2 : 2 + 2 = 4 := by decide
     addAuxThenFail)
  | (have h2 : 2 + 2 = 4 := by decide
     exact trivial)
"
  let (eBacktrack, mBacktrack, _) ← runCmds base backtrackSrc "Backtrack.lean"
  let kcRetry := match Kernel.check eBacktrack {} (mkConst `tRetry) with | .ok _ => true | .error _ => false
  let tacticBacktrackOk := mBacktrack.isEmpty && kcRetry && !eBacktrack.contains `tRetry.tacAux

  let noLeakAll := [e1, eCustom, e2, e3, e4, e5a, e5b, eBad, eBranchA, eBranchB, eNested, eMod, eNestedInc, eHyg, eBacktrack].all noRootLeak

  IO.println s!"priv_default: {privDefault}"
  IO.println s!"priv_custom: {privCustom}"
  IO.println s!"inst_clean: {instClean}"
  IO.println s!"panic_clean: {panicClean}"
  IO.println s!"eval_msgs: {evalMsgs}"
  IO.println s!"syntax_msgs: {m3a ++ m3b}"
  IO.println s!"sorry_msgs: {m4} has_info: {hasInfo}"
  IO.println s!"realize_msgs: {m5a ++ m5b}"
  IO.println s!"realize_thms_ok: {realizeThmsOk}"
  IO.println s!"kernel_refusal: {kernelRefusal}"
  IO.println s!"branch_isolated: {branchIsolated}"
  IO.println s!"err_recovered: {errRecovered}"
  IO.println s!"unloaded_ok: {unloadedOk}"
  IO.println s!"nested_ok: {nestedOk}"
  IO.println s!"set_main_mod_ok: {setMainModOk}"
  IO.println s!"nested_inc_ok: {nestedIncOk}"
  IO.println s!"hygienic_macro_decls_ok: {hygienicMacroDeclsOk}"
  IO.println s!"tactic_backtrack_ok: {tacticBacktrackOk}"
  IO.println s!"no_root_leak_all: {noLeakAll}"
