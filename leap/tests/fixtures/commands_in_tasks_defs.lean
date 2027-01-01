module
public meta import Lean
public section
open Lean Elab Command

/-- How many commands `later` started, and the messages of those that have ended, with their numbers. -/
meta initialize started : IO.Ref Nat ← IO.mkRef 0
meta initialize ended : IO.Ref (Array (Nat × String)) ← IO.mkRef #[]

/-- Run the command `c` in a task that goes on after this command. -/
elab "later " c:command : command => do
  let n ← started.modifyGet fun n => (n, n + 1)
  let run ← Command.wrapAsync (cancelTk? := none) fun (_ : Unit) => do
    elabCommand c
    let messages ← (← get).messages.toList.mapM fun m => m.data.toString
    ended.modify (·.push (n, ", ".intercalate (messages.map (·.trimAscii.toString))))
  let _ ← EIO.asTask (run ())
  -- The task gets into its command.
  IO.sleep 100

/-- The messages of the commands that `later` started, once they have ended. -/
elab "finished" : command => do
  while (← ended.get).size < (← started.get) do IO.sleep 10
  started.set 0
  let results := (← ended.swap #[]).qsort fun a b => a.1 < b.1
  logInfo m!"{results.map (·.2)}"

elab "slowly " t:term : term <= ty => do
  let e ← Term.elabTermEnsuringType t ty
  IO.sleep 300
  return e

elab "slow_tac " : tactic => IO.sleep 300

elab "slow_cmd" : command => do
  IO.sleep 300
  logInfo "slow"
