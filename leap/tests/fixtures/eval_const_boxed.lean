import Lean
open Lean Elab Command

/-! `evalConst` of a function that the running command defined: its arguments and result are boxed values. -/

/-- info: 11, 12; 3.500000; true, false; 7 -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `narrow) (a : UInt32) : Nat := a.toNat + 10))
  elabCommand (← `(def $(mkIdent `float) (a b : Float) : Float := a + b))
  elabCommand (← `(def $(mkIdent `even) (a : Nat) : Bool := a % 2 == 0))
  elabCommand (← `(def $(mkIdent `mixed) (a : UInt8) (s : @& String) (b : UInt64) : UInt64 := a.toUInt64 + b + s.length.toUInt64))
  let narrow ← unsafe evalConst (UInt32 → Nat) `narrow (checkMeta := false)
  let float ← unsafe evalConst (Float → Float → Float) `float (checkMeta := false)
  let even ← unsafe evalConst (Nat → Bool) `even (checkMeta := false)
  let mixed ← unsafe evalConst (UInt8 → String → UInt64 → UInt64) `mixed (checkMeta := false)
  let partly := mixed 1 "abc"
  logInfo m!"{narrow 1}, {narrow 2}; {float 1.5 2}; {even 4}, {even 5}; {partly 3}"

/-- info: 21 -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `inner) (a : UInt16) : UInt16 := a * 2))
  elabCommand (← `(def $(mkIdent `outer) (f : UInt16 → UInt16) (a : UInt16) : Nat := (f a).toNat + 1))
  elabCommand (← `(def $(mkIdent `both) (a : UInt16) : Nat := $(mkIdent `outer) $(mkIdent `inner) a))
  let both ← unsafe evalConst (UInt16 → Nat) `both (checkMeta := false)
  logInfo m!"{both 10}"

/-! The same once code that ran has left the environment, also for a function that is declared again with other code. -/

def tried : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `again) (a : UInt32) : Nat := a.toNat + 100))
      elabCommand (← `(#eval $(mkIdent `again) 1))
      let _ ← unsafe evalConst (UInt32 → Nat) `again (checkMeta := false)); fail
  | exact 2

/-- info: 11, 12; false, true -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `later) (a : UInt32) : Nat := a.toNat + 10))
  elabCommand (← `(def $(mkIdent `odd) (a : UInt8) : Bool := a % 2 == 1))
  let later ← unsafe evalConst (UInt32 → Nat) `later (checkMeta := false)
  let odd ← unsafe evalConst (UInt8 → Bool) `odd (checkMeta := false)
  logInfo m!"{later 1}, {later 2}; {odd 2}, {odd 3}"

/-- info: 21, 22 -/
#guard_msgs in
run_cmd do
  elabCommand (← `(def $(mkIdent `again) (a : UInt32) : Nat := a.toNat + 20))
  let again ← unsafe evalConst (UInt32 → Nat) `again (checkMeta := false)
  logInfo m!"{again 1}, {again 2}"

/-- info: 21, 23 -/
#guard_msgs in
run_cmd do
  let again ← unsafe evalConst (UInt32 → Nat) `again (checkMeta := false)
  logInfo m!"{again 1}, {again 3}"
