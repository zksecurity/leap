module
public import Lean
public meta import Lean
/-! Under `backward.privateInPublic`, the private splitters that the proofs of definitions realize are exported, those of
public functions too. What counts is the option where the function is defined. -/

set_option backward.privateInPublic.warn false

@[expose] public section

def without : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 3
def withoutGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ without m } :=
  ⟨5, rfl, by intro m; unfold without; split <;> decide⟩

set_option backward.privateInPublic true in
def within : Nat → Nat
  | 0 => 1
  | 2 => 2
  | _ => 3
set_option backward.privateInPublic true in
def withinGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ within m } :=
  ⟨5, rfl, by intro m; unfold within; split <;> decide⟩

set_option backward.privateInPublic true in
private def hidden : Nat → Nat
  | 0 => 1
  | 3 => 2
  | _ => 3
set_option backward.privateInPublic true in
def hiddenGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ hidden m } :=
  ⟨5, rfl, by intro m; unfold hidden; split <;> decide⟩

set_option backward.privateInPublic true in
def before : Nat → Nat
  | 0 => 1
  | 4 => 2
  | _ => 3
def beforeGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ before m } :=
  ⟨5, rfl, by intro m; unfold before; split <;> decide⟩

def after : Nat → Nat
  | 0 => 1
  | 5 => 2
  | _ => 3
set_option backward.privateInPublic true in
def afterGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ after m } :=
  ⟨5, rfl, by intro m; unfold after; split <;> decide⟩

open Lean in
/--
info: without: exported false, code public false
---
info: within: exported true, code public true
---
info: hidden: exported true, code public true
---
info: before: exported true, code public true
---
info: after: exported false, code public false
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let exported := env.setExporting true
  for f in [`without, `within, `hidden, `before, `after] do
    let some n := env.constants.map₂.toList.findSome? fun (c, _) =>
      if (privateToUserName c) == f ++ `match_1.splitter then some c else none | logInfo m!"{f}: none"
    logInfo m!"{f}: exported {exported.contains n}, code public {Compiler.LCNF.isDeclPublic env n}"
