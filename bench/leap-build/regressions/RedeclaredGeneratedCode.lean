import Lean

open Lean Elab Command Term

/-! A name whose code ran only through a function that the compiler made from it is declared again. Alone in its file: any
name declared again before it would have the same effect. -/

def run (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e
#guard_msgs (drop info) in
run_cmd do
  let s ← get
  run "@[noinline] def pack (n : Nat) (_m : Nat) := n + 21"
  run "#eval pack 1 4"
  set s
@[noinline] def pack (n : Nat) (_m : Nat) := n + 51
elab "qqcurrent" : term => return mkNatLit (pack 2 3)
/--
info: 53
-/
#guard_msgs in
#eval qqcurrent
/--
info: 53
-/
#guard_msgs in
#eval pack 2 3
