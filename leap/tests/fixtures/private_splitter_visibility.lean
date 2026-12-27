module
public import Lean
public meta import Lean
/-! The splitter that a definition's proof realizes is private: the exported environment does not contain it, and its
compiled code is not public. -/

@[expose] public section

def pick : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 3

structure Good where
  n : Nat
  ok : ∀ m : Nat, 1 ≤ pick m

def good : Good where
  n := 5
  ok := by intro m; unfold pick; split <;> decide

open Lean in
/-- info: true, exported false, also elsewhere true, code public false -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let n := mkPrivateName env ((privateToUserName ``pick.match_1).str "splitter")
  let exported := env.setExporting true
  logInfo m!"{env.contains n}, exported {exported.contains n}, also elsewhere {exported.contains n (skipRealize := false)}, code public {Compiler.LCNF.isDeclPublic env n}"
