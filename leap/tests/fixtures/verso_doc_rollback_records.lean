module
public meta import Lean

set_option doc.verso true

/-!
```lean +warning
theorem who : True := trivial
@[simp] theorem fakeSimp : False := sorry
attribute [simp] fakeSimp in
#guard true
theorem what : False := sorry
```
-/

/--
```lean +warning
theorem docWhat : False := sorry
```
-/
@[expose] public def documented : Nat := 1

/--
```lean +warning -show
theorem hiddenWho : True := trivial
theorem hiddenWhat : False := sorry
```
-/
@[expose] public def documentedHidden : Nat := 2

public theorem afterDoc : documented + documentedHidden = 3 := rfl

public theorem noLeakedSimp : True := by
  fail_if_success (have : False := by simp)
  trivial

-- Non-Verso `LiveEnvironment::with` cases:
-- 1. `withoutModifyingEnv` capturing a `MessageData.withContext` from a rolled-back branch
--    and logging it after the rollback (exercises the `LiveEnvironment::with` fast path).
open Lean Elab Command in
elab "#rolled_back_msg" : command => do
  let saved ← withoutModifyingEnv do
    elabCommand (← `(command| @[simp] axiom cmdRollbackSimp : False))
    liftTermElabM <| addMessageContext m!"from rolled-back env: {mkConst `cmdRollbackSimp}"
  logInfo saved

/-- info: from rolled-back env: cmdRollbackSimp -/
#guard_msgs in
#rolled_back_msg

-- 2. Tactic `first | tac1 | tac2` / `try` where a failing branch logs a `withContext` message
--    before backtracking.
open Lean Elab Tactic in
elab "log_then_fail" : tactic => do
  let g ← getMainGoal
  logInfo m!"goal was {← g.getType}"
  throwError "intentional failure"

public def tacticRollbackMsg : Nat := by
  first
  | log_then_fail
  | exact 42

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for n in [`who, `fakeSimp, `what, `docWhat, `hiddenWho, `hiddenWhat, `cmdRollbackSimp] do
    if env.contains n then
      throwError "rolled-back constant leaked: {n}"
    if (← findDeclarationRanges? n).isSome then
      throwError "rolled-back declRanges leaked: {n}"
  if (← findDeclarationRanges? ``documented).isNone then
    throwError "missing declRanges for documented"
  let thms ← getSimpTheorems
  for n in [`fakeSimp, `cmdRollbackSimp] do
    if thms.isLemma (.decl n) then
      throwError "rolled-back simp theorem leaked: {n}"
