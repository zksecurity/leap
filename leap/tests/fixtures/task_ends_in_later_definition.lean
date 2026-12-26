import Lean
open Lean Elab Command Term
set_option Elab.async false

/-! A task that ends while a later definition is elaborated leaves that definition's helpers as they are. -/

elab "startJob" : command => do
  let _ ← IO.asTask (prio := .dedicated) (IO.sleep 200)
elab "slow" : term => do
  IO.sleep 500
  return mkNatLit 3
elab "slowJob" : term => do
  let _ ← IO.asTask (prio := .dedicated) (IO.sleep 200)
  IO.sleep 500
  return mkNatLit 3
elab "nestedJob" : term => do
  liftCommandElabM (elabCommand (← `(startJob)))
  IO.sleep 500
  return mkNatLit 3

startJob
def later (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + slow
/-- info: 6 -/
#guard_msgs in
#eval later 1

def own (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + slowJob
/-- info: 6 -/
#guard_msgs in
#eval own 1

def nested (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + nestedJob
/-- info: 6 -/
#guard_msgs in
#eval nested 1

startJob
def proofs (n : Nat) (h : 0 < n) : Fin (n + 4) × Fin (n + 5) :=
  (⟨slow, by omega⟩, ⟨slow, by omega⟩)
/-- info: (3, 3) -/
#guard_msgs in
#eval proofs 1 (by decide)
