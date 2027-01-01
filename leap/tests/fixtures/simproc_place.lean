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
