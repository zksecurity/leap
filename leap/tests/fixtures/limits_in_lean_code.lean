import Lean
open Lean Elab Tactic Meta

/-- `t`, or `assumption` where it fails with an exception that isn't a runtime limit's. -/
elab "or_assumption " t:tactic : tactic => do
  try withoutRecover (evalTactic t) catch _ => evalTactic (← `(tactic| assumption))

/-- `t`, or `assumption` where it fails. -/
elab "or_assumption! " t:tactic : tactic => do
  tryCatchRuntimeEx (withoutRecover (evalTactic t)) fun _ => do evalTactic (← `(tactic| assumption))

def loopNat : Nat → Nat
  | 0 => 0
  | n + 1 => loopNat n + 1

set_option maxRecDepth 40

example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption contradiction
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption injection h
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption constructor
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption decide +kernel
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption! contradiction
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption! injection h
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption! constructor
example (h : loopNat 100 = 101) : loopNat 100 = 101 := by or_assumption! decide +kernel
