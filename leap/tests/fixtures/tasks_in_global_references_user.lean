import Aeneas
open Lean Elab Command

/-! Tasks that a global reference holds, from before they start: each has captured the state of the command it comes from. -/

def later (act : CommandElabM String) : CommandElabM Unit := do
  let run ← Command.wrapAsync (cancelTk? := none) fun (_ : Unit) => act
  let job ← EIO.asTask (run ())
  jobs.modify (·.push job)

def results : CommandElabM (Array String) := do
  (← jobs.swap #[]).mapM fun job =>
    match job.get with
    | .ok s => return s
    | .error e => return s!"error: {← e.toMessageData.toString}"

run_cmd
  later do IO.sleep 20; return s!"{1 + 1}"
  later do
    elabCommand (← `(#check Nat.add_comm))
    let messages ← (← get).messages.toList.mapM fun m => m.data.toString
    return ", ".intercalate messages
  later do IO.sleep 20; throwError "no {Expr.const ``Nat []}"
  IO.sleep 60
/-- info: [2, Nat.add_comm (n m : Nat) : n + m = m + n, error: no Nat] -/
#guard_msgs in
run_cmd logInfo m!"{← results}"

-- A task that ends after the next declaration starts, and one that is never asked for.
run_cmd
  later do IO.sleep 100; return "late"
def between := 1
/-- info: [late] -/
#guard_msgs in
run_cmd logInfo m!"{← results}"
run_cmd later do return "unused"
def after := between + 1
