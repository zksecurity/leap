import Lean
open Lean Elab Command
set_option Elab.async false
elab "finishLater" : command => do
  IO.eprintln "inside second command"
  IO.sleep 200
  IO.eprintln "leaving second command"
macro "delayedStart" : command => do
  let stx ← `(finishLater)
  return dbgSleep 5 fun _ => stx
elab "startAsync" : command => do
  let stx ← `(delayedStart)
  let job ← Command.wrapAsync (fun (_ : Unit) => elabCommand stx) none
  let _ ← EIO.asTask (job ())
  IO.sleep 60
  IO.eprintln "finished start"
elab "waitAsync" : command => do
  IO.eprintln "waiting"
  IO.sleep 500
  IO.eprintln "done"
startAsync
def anotherDef := 3
waitAsync
