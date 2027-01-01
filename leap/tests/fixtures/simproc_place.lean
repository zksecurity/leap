import Lean

open Lean Meta Simp

/-! A simproc that `simp` calls runs where the `simp` does: what it logs and throws is shown there, its traces are the command's, a fresh macro scope is another
than its own, and the run's local declarations are those before the binders it went under. A step with which it continues the run has the options, the namespace
and the transparency it set for it. -/

set_option linter.unusedSimpArgs false

def mark (n : Nat) : Nat := n

dsimproc_decl looks (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"looking at {e}"
  trace[Meta.Tactic.simp] "tracing {e}"
  return .done n

dsimproc_decl throws (mark _) := fun e => throwError "no {e}"

/--
@ +2:2...19
info: looking at mark 1
-/
#guard_msgs (positions := true) in
example : mark 1 = 1 := by
  simp only [looks]

/--
@ +2:2...20
error: no mark 2
-/
#guard_msgs (positions := true) in
example : mark 2 = 2 := by
  simp only [throws]

/--
@ +3:2...19
info: looking at mark 3
---
@ +3:2...19
trace: [Meta.Tactic.simp] tracing mark 3
[Meta.Tactic.simp.rewrite] eq_self:1000:
      3 = 3
    ==>
      True
-/
#guard_msgs (positions := true) in
set_option trace.Meta.Tactic.simp true in
example : mark 3 = 3 := by
  simp only [looks]

dsimproc_decl scopes (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"{(← getCurrMacroScope) == (← withFreshMacroScope getCurrMacroScope)}, {(← getContext).lctxInitIndices} of {(← getLCtx).numIndices} locals"
  return .done n

/--
info: false, 1 of 2 locals
-/
#guard_msgs in
example : (fun x => mark 4 + x) = fun x => 4 + x := by simp only [scopes]

/--
info: false, 1 of 2 locals
-/
#guard_msgs in
example : (fun x => mark 5 + x) = fun x => 5 + x := by dsimp only [scopes]

dsimproc_decl settings (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"{e}: {maxRecDepth.get (← getOptions)} {← getCurrNamespace} {repr (← getTransparency)}"
  return .done n

simproc_decl sets (mark (mark _)) := fun _ => do
  let discharge (n : Nat) : SimpM Unit := do
    discard <| (← getMethods).discharge? (← mkEq (mkApp (mkConst ``mark) (mkNatLit n)) (mkNatLit n))
  withOptions (maxRecDepth.set · 700) (discharge 1)
  withTransparency .all (discharge 2)
  withTheReader Core.Context (fun c => { c with currNamespace := `Elsewhere }) (discharge 3)
  discharge 4
  return .continue

/--
info: mark 1: 700 [anonymous] Lean.Meta.TransparencyMode.reducible
---
info: mark 2: 512 [anonymous] Lean.Meta.TransparencyMode.all
---
info: mark 3: 512 Elsewhere Lean.Meta.TransparencyMode.reducible
---
info: mark 4: 512 [anonymous] Lean.Meta.TransparencyMode.reducible
---
info: mark 6: 512 [anonymous] Lean.Meta.TransparencyMode.reducible
---
info: mark 6: 512 [anonymous] Lean.Meta.TransparencyMode.reducible
-/
#guard_msgs in
example : mark (mark 6) = 6 := by simp only [↓sets, settings]

/-! A step's traces and info trees are in its caller's state when it returns, in their order, and the step has the options, the syntax reference and the
info switch that its caller set. -/

dsimproc_decl inner (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  Elab.withMacroExpansionInfo (← getRef) (← getRef) (pure ())
  trace[Meta.Tactic.simp] "inner {e}"
  logInfo m!"inner {e} at {(← getRef).getKind}"
  return .done n

simproc_decl outer (mark (mark _)) := fun _ => do
  let discharge (n : Nat) : SimpM Unit := do
    discard <| (← getMethods).discharge? (← mkEq (mkApp (mkConst ``mark) (mkNatLit n)) (mkNatLit n))
  let trees := (← Elab.getInfoTrees).size
  let left : SimpM Unit := do logInfo m!"{(← getTraces).size} traces, {(← Elab.getInfoTrees).size - trees} trees"
  trace[Meta.Tactic.simp] "before"
  discharge 1
  left
  withOptions (·.setBool `trace.Meta.Tactic.simp.rewrite false) (discharge 2)
  left
  withOptions (·.setBool `trace.Meta.Tactic.simp false) <| withRef (← getRef)[0] (discharge 3)
  Elab.withEnableInfoTree false (discharge 4)
  left
  withTraceNode `Meta.Tactic.simp (fun _ => return "node") (discharge 5)
  trace[Meta.Tactic.simp] "after"
  return .continue

/--
info: inner mark 1 at Lean.Parser.Tactic.simp
---
info: 3 traces, 1 trees
---
info: inner mark 2 at Lean.Parser.Tactic.simp
---
info: 4 traces, 2 trees
---
info: inner mark 3 at simp
---
info: inner mark 4 at Lean.Parser.Tactic.simp
---
info: 6 traces, 3 trees
---
info: inner mark 5 at Lean.Parser.Tactic.simp
---
info: inner mark 6 at Lean.Parser.Tactic.simp
---
info: inner mark 6 at Lean.Parser.Tactic.simp
---
trace: [Meta.Tactic.simp] before
[Meta.Tactic.simp] inner mark 1
[Meta.Tactic.simp.rewrite] eq_self:1000:
      1 = 1
    ==>
      True
[Meta.Tactic.simp] inner mark 2
[Meta.Tactic.simp] inner mark 4
[Meta.Tactic.simp.rewrite] eq_self:1000:
      4 = 4
    ==>
      True
[Meta.Tactic.simp] ✅️ node
  [Meta.Tactic.simp] inner mark 5
  [Meta.Tactic.simp.rewrite] eq_self:1000:
        5 = 5
      ==>
        True
[Meta.Tactic.simp] after
[Meta.Tactic.simp] inner mark 6
[Meta.Tactic.simp] inner mark 6
[Meta.Tactic.simp.rewrite] eq_self:1000:
      6 = 6
    ==>
      True
-/
#guard_msgs in
set_option trace.Meta.Tactic.simp true in
example : mark (mark 6) = 6 := by simp only [↓outer, inner]

/-- A `pre` method of a run that Lean code starts, which simplifies with the run again in other settings. -/
meta def again : Simproc := fun e => do
  let_expr mark n ← e | return .continue
  let inner (k : Nat) : SimpM Unit := do discard <| Simp.simp (mkApp (mkConst ``mark) (mkNatLit k))
  if let some 7 ← getNatValue? n then
    withFreshMacroScope <| withTheReader Core.Context (fun c => { c with currNamespace := `Elsewhere }) <|
      withTransparency .all <| withOptions (maxRecDepth.set · 700) (inner 8)
    inner 9
  logInfo m!"{e}: {maxRecDepth.get (← getOptions)} {← getCurrNamespace} {repr (← getTransparency)}, {
    (← getContext).lctxInitIndices} of {(← getLCtx).numIndices} locals"
  return .done { expr := n }

/--
info: mark 8: 700 Elsewhere Lean.Meta.TransparencyMode.all, 1 of 1 locals
---
info: mark 9: 512 [anonymous] Lean.Meta.TransparencyMode.reducible, 1 of 1 locals
---
info: mark 7: 512 [anonymous] Lean.Meta.TransparencyMode.reducible, 1 of 1 locals
-/
#guard_msgs in
run_meta withLocalDeclD `m (mkConst ``Nat) fun _ => do
  discard <| Simp.mainCore (mkApp (mkConst ``mark) (mkNatLit 7)) (← Simp.mkContext {} #[]) (methods := { pre := again })

/-! In a run that Lean code starts, what a discharger or a simproc traces is inside the trace node of the discharge, where its state has the node's traces
alone. -/

def tag (n : Nat) := n
theorem tagEq (n : Nat) : tag n = n := rfl
def given (n : Nat) := n
theorem givenEq (n : Nat) (_ : True) : given n = n := rfl
def found (n : Nat) := n
theorem foundEq (n : Nat) (_ : (fun _ : Nat => mark 1) = fun _ => 1) : found n = n := rfl

meta def solve : Simp.Discharge := fun e => do
  trace[Meta.Tactic.simp] "solving {e} after {(← getTraces).size}"
  return some (mkConst ``True.intro)

dsimproc_decl counts (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  trace[Meta.Tactic.simp] "counting {(← getTraces).size}"
  return .done n

/-- `f (tag (tag 2))` simplified with `tagEq`, `eq_self` and `thm`. -/
meta def run (f thm : Name) (methods : Simp.Methods) : MetaM Unit := do
  let mut thms : SimpTheorems := {}
  for n in [``tagEq, ``eq_self, thm] do thms ← thms.addConst n
  let e := mkApp (mkConst f) (mkApp (mkConst ``tag) (mkApp (mkConst ``tag) (mkNatLit 2)))
  let r ← Simp.mainCore e (← Simp.mkContext {} #[thms]) (methods := methods)
  trace[Meta.Tactic.simp] "{r.1.expr} after {(← getTraces).size}"

/--
trace: [Meta.Tactic.simp.rewrite] tagEq:1000:
      tag 2
    ==>
      2
[Meta.Tactic.simp.rewrite] tagEq:1000:
      tag 2
    ==>
      2
[Meta.Tactic.simp.discharge] ✅️ givenEq discharge ✅️
      True
  [Meta.Tactic.simp] solving True after 0
[Meta.Tactic.simp.rewrite] givenEq:1000:
      given 2
    ==>
      2
[Meta.Tactic.simp] 2 after 4
-/
#guard_msgs in
set_option trace.Meta.Tactic.simp true in
run_meta run ``given ``givenEq (Simp.mkMethods #[] solve true)

/--
trace: [Meta.Tactic.simp.rewrite] tagEq:1000:
      tag 2
    ==>
      2
[Meta.Tactic.simp.rewrite] tagEq:1000:
      tag 2
    ==>
      2
[Meta.Tactic.simp.discharge] ✅️ foundEq discharge ❌️ failed to assign proof
      (fun x => mark 1) = fun x => 1
  [Meta.Tactic.simp] counting 0
  [Meta.Tactic.simp.rewrite] eq_self:1000:
        (fun x => 1) = fun x => 1
      ==>
        True
[Meta.Tactic.simp.discharge] ✅️ foundEq discharge ❌️ failed to assign proof
      (fun x => mark 1) = fun x => 1
  [Meta.Tactic.simp] counting 0
  [Meta.Tactic.simp.rewrite] eq_self:1000:
        (fun x => 1) = fun x => 1
      ==>
        True
[Meta.Tactic.simp] found 2 after 4
-/
#guard_msgs in
set_option trace.Meta.Tactic.simp true in
run_meta do run ``found ``foundEq (Simp.mkDefaultMethodsCore (← Simp.SimprocsArray.add #[] ``counts true))
