import Lean

open Lean Meta Simp

/-! What one call of a simproc leaves for the next one of its `simp` run: the metavariables it made, the declarations it
added and the messages it logged, also when it caught an error of its own. A call that throws ends the run, and the
next run finds nothing of it. The theorems a simproc finds in its context are the run's when it is called: with the
hypotheses the run went under, and without what the call erased. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def mark (n : Nat) : Nat := n

/-- The metavariables and declarations of earlier calls. -/
meta def found : MetaM MessageData := do
  let made : Nat := (← getMCtx).decls.foldl (init := 0) fun n _ d => if d.userName == `made then n + 1 else n
  let env ← getEnv
  return m!"{made} made, {(List.range 9).filter fun i => env.contains (.num `markAux i)} added"

meta def leave (i : Nat) : SimpM Unit := do
  discard <| mkFreshExprMVar (mkConst ``Nat) (userName := `made)
  unless (← getEnv).contains (.num `markAux i) do
    addDecl <| .thmDecl { name := .num `markAux i, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }

dsimproc_decl leaves (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"{e}: {← found}"
  leave (← getNatValue? n).get!
  return .done n

/--
info: mark 1: 0 made, [] added
---
info: mark 2: 1 made, [1] added
---
info: mark 3: 2 made, [1, 2] added
-/
#guard_msgs in
example : mark 1 + mark 2 + mark 3 = 1 + 2 + 3 := by
  simp only [leaves]

/--
info: mark 4: 0 made, [] added
---
info: mark 5: 1 made, [4] added
-/
#guard_msgs in
example : (fun x => mark 4 + x) = (fun x => 4 + x) ∧ mark 5 = 5 := by
  simp only [leaves, and_self]

dsimproc_decl throws (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"{e}: {← found}"
  leave (← getNatValue? n).get!
  throwError "no {n}"

/--
info: mark 6: 0 made, [] added
---
info: mark 7: 1 made, [6] added
-/
#guard_msgs in
example : mark 6 + mark 7 = 6 + 7 := by
  first
    | simp only [throws]
    | simp only [leaves]

/--
info: mark 6: 0 made, [] added
---
error: no 6
-/
#guard_msgs in
example : mark 6 + mark 8 = 6 + 8 := by
  simp only [throws]

dsimproc_decl catches (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  let some k ← getNatValue? n | return .continue
  logInfo m!"{e}: {← found}"
  try
    leave k
    if k % 2 == 0 then throwError "even"
  catch _ => logInfo m!"caught: {← found}"
  return .done n

/--
info: mark 2: 0 made, [] added
---
info: caught: 1 made, [2] added
---
info: mark 3: 1 made, [2] added
---
info: mark 4: 2 made, [2, 3] added
---
info: caught: 3 made, [2, 3, 4] added
-/
#guard_msgs in
example : mark 2 + mark 3 + mark 4 = 2 + 3 + 4 := by
  simp only [catches]

simproc_decl discharges (mark (mark _)) := fun e => do
  leave 7
  let goal ← mkEq (mkApp (mkConst ``mark) (mkNatLit 8)) (mkNatLit 8)
  let r ← (← getMethods).discharge? goal
  logInfo m!"{e}: discharged {r.isSome}, {← found}"
  return .continue

/--
info: mark 8: 1 made, [7] added
---
info: mark (mark 1): discharged true, 2 made, [7, 8] added
---
info: mark 1: 2 made, [7, 8] added
---
info: mark 1: 3 made, [1, 7, 8] added
---
info: mark 2: 4 made, [1, 7, 8] added
-/
#guard_msgs in
example : mark (mark 1) + mark 2 = 1 + 2 := by
  simp only [↓discharges, leaves]

/--
info: mark 1: 0 made, [] added
---
info: mark 2: 1 made, [1] added
---
info: mark 3: 2 made, [1, 2] added
-/
#guard_msgs in
example (h : mark 1 = 1) (k : mark 2 = 2) : mark 3 = 3 := by
  simp only [leaves] at h k ⊢

dsimproc_decl sets (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  let t := (← getContext).simpTheorems[0]!
  logInfo m!"{e}: {t.isLemma (.decl ``Nat.add_zero)} {t.erased.contains (.decl ``Nat.add_zero)} {
    t.isDeclToUnfold ``Nat.pred} {t.lemmaNames.toList.any fun o => !(o matches .decl ..)}"
  return .done n

/--
info: mark 3: true false true false
---
info: mark 2: true false true true
-/
#guard_msgs in
example : mark 3 + 0 = 3 ∧ ∀ p : Prop, p → mark 2 = 2 := by
  simp (config := { contextual := true }) [sets, Nat.pred]

/--
info: mark 3: false true false false
-/
#guard_msgs in
example : mark 3 = 3 := by
  simp [sets, -Nat.add_zero]

/--
info: mark 3: 0 made, [] added
-/
#guard_msgs in
example : let g := 3; mark g = 3 := by
  intro g
  simp only [g, leaves]

dsimproc_decl spins (mark _) := fun e => do
  let_expr mark n ← e | return .continue
  logInfo m!"{e}: {← found}"
  leave 8
  while true do
    discard <| mkFreshExprMVar (mkConst ``Nat)
    Core.checkMaxHeartbeats "spins"
  return .done n

/-- A call that runs out of heartbeats ends the command. -/
elab "spinning" : command => do
  let c ← `(command| set_option maxHeartbeats 2000 in example : mark 1 + mark 2 = 1 + 2 := by simp only [spins])
  Elab.Command.elabCommand c
  let msgs := (← get).messages
  modify fun s => { s with messages := {} }
  for m in msgs.toList do logInfo m!"{(← m.data.toString).takeWhile (· != '\n')}"

/--
info: mark 1: 0 made, [] added
---
info: Tactic `simp` failed with a nested error:
-/
#guard_msgs in
spinning

/--
info: mark 1: 0 made, [] added
---
info: mark 2: 1 made, [1] added
-/
#guard_msgs in
example : mark 1 + mark 2 = 1 + 2 := by
  simp only [leaves]
