module

public meta import Lean
public import Lean

public section
open Lean Meta Elab Tactic Command

inductive DiscardedFirst where | mk (x : Nat)
inductive ProvedOnly where | mk (x : Nat)
inductive Kept where | mk (x : Nat)
private inductive ProvedFirst where | mk (x : Nat)

elab "ask " f:ident : tactic => do executeReservedNameAction ((← realizeGlobalConstNoOverload f) ++ `hinj)
elab "#ask " f:ident : command => liftTermElabM do executeReservedNameAction ((← realizeGlobalConstNoOverload f) ++ `hinj)
elab "#ask_discarded " f:ident : command => liftTermElabM <| withoutModifyingEnv do
  executeReservedNameAction ((← realizeGlobalConstNoOverload f) ++ `hinj)

/-- Whether the module's environment has the constructor's `hinj`, and whether the module exports it. -/
elab "#has " f:ident : command => liftTermElabM do
  let n := (← realizeGlobalConstNoOverload f) ++ `hinj
  let env ← getEnv
  let exported ← mkModuleData env .exported
  logInfo m!"{env.contains (skipRealize := true) n}, exported {exported.constNames.contains n}"

#ask_discarded DiscardedFirst.mk
theorem discardedFirst : True := by ask DiscardedFirst.mk; trivial
/-- info: false, exported true -/
#guard_msgs in #has DiscardedFirst.mk

theorem provedOnly : True := by ask ProvedOnly.mk; trivial
/-- info: false, exported true -/
#guard_msgs in #has ProvedOnly.mk

#ask Kept.mk
/-- info: true, exported true -/
#guard_msgs in #has Kept.mk

theorem provedFirst : True := by ask ProvedFirst.mk; trivial
/-- info: false, exported true -/
#guard_msgs in #has ProvedFirst.mk
#ask ProvedFirst.mk
/-- info: true, exported true -/
#guard_msgs in #has ProvedFirst.mk
