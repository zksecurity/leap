import Lean
open Lean Elab Command

/-! `evalConst` of a function of the running command once code that ran has left the environment and its name was
declared again: each function that is evaluated then gets a name of its own, and its boxed version with it. Alone in its
file, as an earlier evaluation can hide the difference. -/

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
elab "current" : term => return mkNatLit (pack 2 3)
/-- info: 53 -/
#guard_msgs in
#eval current

/-- info: 11, 12 -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `narrow) (a : UInt32) : Nat := a.toNat + 10))
  let narrow ← unsafe evalConst (UInt32 → Nat) `narrow (checkMeta := false)
  logInfo m!"{narrow 1}, {narrow 2}"

/-- info: 54, 4.500000 -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `usesPack) (a : UInt8) : UInt64 := ($(mkIdent `pack) a.toNat 0).toUInt64))
  elabCommand (← `(def $(mkIdent `half) (a : Float) : Float := a / 2))
  let usesPack ← unsafe evalConst (UInt8 → UInt64) `usesPack (checkMeta := false)
  let half ← unsafe evalConst (Float → Float) `half (checkMeta := false)
  logInfo m!"{usesPack 3}, {half 9}"
