import Lean

open Lean Elab Command Term

/-! A name that was inlined where it ran is declared again: the closed string its code shared is the new one. Alone in its
file: any name declared again before it would have the same effect. -/

def run (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e
#guard_msgs (drop info) in
run_cmd do
  let s ← get
  run "@[inline] def pack (n : Nat) := (\"old string\", n)"
  run "#eval pack 1"
  set s
@[inline] def pack (n : Nat) := ("new string", n)
elab "qqcurrent" : command => logInfo (toString ("new string", 9))
/--
info: (new string, 9)
-/
#guard_msgs in
qqcurrent
/--
info: ("new string", 2)
-/
#guard_msgs in
#eval pack 2
