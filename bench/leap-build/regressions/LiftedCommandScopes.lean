import Lean

open Lean Elab Command Term Meta

/-! Commands that Lean code runs change the scopes of the state they run on, and no others: `liftCommandElabM` makes a
state of its own, whose scopes are gone once it returns, and one that Lean code goes back to has the scopes it had. -/

set_option linter.unusedVariables false

class Mark where n : Nat
@[instance_reducible] def one : Mark := ⟨1⟩
@[instance_reducible] def two : Mark := ⟨2⟩
namespace N
scoped instance three : Mark := ⟨3⟩
end N

elab "where_am_i" : command => do
  logInfo m!"{← getCurrNamespace}, {(← getScopes).length} scopes, {(← getScope).varDecls.size} variables, {(← getScope).levelNames}, {(← getOptions).getBool `pp.all}"

/-! ## From the tactics of a declaration -/

namespace Outer
def inner := 1
section
universe u
variable (n : Nat)

theorem opens : n = n := by
  run_tac liftCommandElabM (elabCommand (← `(open Nat)))
  rfl
theorem enters : n + inner = n + inner := by
  run_tac liftCommandElabM (elabCommand (← `(namespace $(mkIdent `Other))))
  rfl
theorem declares : n = n := by
  run_tac liftCommandElabM do
    elabCommand (← `(theorem $(mkIdent `Outer.declares.inner) : True := trivial))
    elabCommand (← `(set_option pp.all true))
    elabCommand (← `(variable ($(mkIdent `m) : Nat)))
  rfl
theorem fails : n = n := by
  first
  | run_tac liftCommandElabM do elabCommand (← `(namespace $(mkIdent `Failed))); throwError "failed"
  | rfl

/--
info: Outer, 3 scopes, 1 variables, [u], false
-/
#guard_msgs in
where_am_i

/--
info: Two, 2 scopes, 0 variables, [], false
---
info: One, 2 scopes, 0 variables, [], false
---
info: [anonymous], 1 scopes, 0 variables, [], false
-/
#guard_msgs in
theorem nested : n = n := by
  run_tac liftCommandElabM do
    elabCommand (← `(namespace $(mkIdent `One)))
    liftCoreM <| liftCommandElabM do
      elabCommand (← `(namespace $(mkIdent `Two)))
      elabCommand (← `(where_am_i))
    elabCommand (← `(where_am_i))
    elabCommand (← `(end $(mkIdent `One)))
    elabCommand (← `(where_am_i))
  rfl

/--
info: inner + n, Outer
-/
#guard_msgs in
theorem elaborates : n + inner = n + inner := by
  run_tac do
    liftCommandElabM do elabCommand (← `(namespace $(mkIdent `Other)))
    let e ← elabTerm (← `($(mkIdent `inner) + $(mkIdent `n))) none
    logInfo m!"{e}, {← getCurrNamespace}"
  rfl

example (α : Type u) : α → α := id
/--
info: Outer, 3 scopes, 1 variables, [u], false
-/
#guard_msgs in
where_am_i
end
example : inner = 1 := rfl
end Outer

/--
info: [anonymous], 1 scopes, 0 variables, [], true
-/
#guard_msgs in
set_option pp.all true in
theorem options : True := by
  run_tac liftCommandElabM do elabCommand (← `(where_am_i))
  trivial

open Nat in
theorem opened : succ 1 = 2 := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  exact (rfl : succ 1 = 2)

/-! ## From commands -/

elab "opens_namespace " n:ident : command => do
  elabCommand (← `(namespace $n))
  elabCommand (← `(def $(mkIdent `here) := 5))
  let e ← liftTermElabM <| elabTerm (← `($(mkIdent `here))) none
  logInfo m!"{e}, {← getCurrNamespace}, {← liftCoreM <| realizeGlobalConstNoOverloadCore `here}"
/--
info: here, Made, Made.here
-/
#guard_msgs in
opens_namespace Made
/--
info: Made.here : Nat
-/
#guard_msgs in
#check here
end Made

elab "lifts" : command => do
  liftCoreM <| liftCommandElabM (elabCommand (← `(namespace $(mkIdent `Gone))))
  elabCommand (← `(where_am_i))
  liftTermElabM <| liftCommandElabM do elabCommand (← `(section)); elabCommand (← `(open Nat))
  elabCommand (← `(def $(mkIdent `afterLift) := 1))
  withScope (fun s => { s with currNamespace := `Made }) do
    elabCommand (← `(where_am_i))
    logInfo m!"{← liftTermElabM <| elabTerm (← `($(mkIdent `here))) none}"
section
variable (k : Nat)
/--
info: [anonymous], 2 scopes, 1 variables, [], false
---
info: Made, 2 scopes, 1 variables, [], false
---
info: here
-/
#guard_msgs in
lifts
/--
info: [anonymous], 2 scopes, 1 variables, [], false
-/
#guard_msgs in
where_am_i
end
/--
info: afterLift : Nat
-/
#guard_msgs in
#check afterLift

/--
info: [anonymous]
-/
#guard_msgs in
#eval show TermElabM Unit from do
  liftCommandElabM (elabCommand (← `(namespace $(mkIdent `Gone))))
  logInfo m!"{← getCurrNamespace}"
run_cmd modifyScope fun s => { s with currNamespace := `Elsewhere }
/--
info: Elsewhere, 1 scopes, 0 variables, [], false
-/
#guard_msgs in
where_am_i
run_cmd modifyScope fun s => { s with currNamespace := .anonymous }

/-! ## With what the environment keeps for a scope: local instances and scoped entries -/

section
run_meta liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one))))
/--
info: 1
-/
#guard_msgs in
#eval (inferInstance : Mark).n
end
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Mark
section
run_meta liftCommandElabM (elabCommand (← `(open scoped $(mkIdent `N))))
/--
info: N.three
-/
#guard_msgs in
#synth Mark
end

elab "in_section " c:command : command => do
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  elabCommand c
  elabCommand (← `(end))
/--
info: one
-/
#guard_msgs in
in_section #synth Mark
elab "opens_section" : command => do
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
opens_section
/--
info: two
-/
#guard_msgs in
#synth Mark
end

/-- Goes back and forth between a state in a section and one outside it. -/
elab "back_and_forth " c:command : command => do
  let outside ← get
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  let inside ← get
  elabCommand c
  for _ in [:2] do
    set { outside with messages := (← get).messages }
    elabCommand c
    set { inside with messages := (← get).messages }
    elabCommand c
  elabCommand (← `(end))
/--
info: [anonymous], 2 scopes, 0 variables, [], false
---
info: [anonymous], 1 scopes, 0 variables, [], false
---
info: [anonymous], 2 scopes, 0 variables, [], false
---
info: [anonymous], 1 scopes, 0 variables, [], false
---
info: [anonymous], 2 scopes, 0 variables, [], false
-/
#guard_msgs in
back_and_forth where_am_i
/--
info: one
---
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: one
---
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: one
-/
#guard_msgs in
back_and_forth #synth Mark

elab "restores_namespace" : command => do
  let outer ← get
  elabCommand (← `(namespace $(mkIdent `Q)))
  let inQ ← get
  elabCommand (← `(namespace $(mkIdent `R)))
  let inR ← get
  set outer
  elabCommand (← `(def $(mkIdent `inNone) := 1))
  set inR
  elabCommand (← `(def $(mkIdent `inR) := 1))
restores_namespace
def x := 1
end R
end Q
/--
info: Q.R.x : Nat
-/
#guard_msgs in
#check Q.R.x
/--
info: Q.R.inR : Nat
-/
#guard_msgs in
#check Q.R.inR
/--
info: [anonymous], 1 scopes, 0 variables, [], false
-/
#guard_msgs in
where_am_i

/-! ## With a scope list that Lean code made itself -/

/-- Makes every scope anew before it runs `c`. -/
elab "rebuilt " c:command : command => do
  modify fun s => { s with scopes := s.scopes.map fun scope => { scope with opts := scope.opts.setBool `pp.universes true } }
  elabCommand c
elab "closes_rebuilt" : command => do
  elabCommand (← `(rebuilt end))
  elabCommand (← `(#synth Mark))
section
attribute [local instance] one
section
attribute [local instance] two
/--
info: two
-/
#guard_msgs in
rebuilt #synth Mark
/--
info: one
-/
#guard_msgs in
closes_rebuilt
/--
info: one
-/
#guard_msgs in
#synth Mark
section
attribute [local instance] two
run_meta liftCommandElabM do
  modify fun s => { s with scopes := s.scopes.map fun scope => { scope with currNamespace := `Elsewhere } }
  elabCommand (← `(section))
  elabCommand (← `(rebuilt end))
/--
info: two
-/
#guard_msgs in
#synth Mark
/--
info: [anonymous], 3 scopes, 0 variables, [], false
-/
#guard_msgs in
where_am_i
end
/--
info: one
-/
#guard_msgs in
#synth Mark
end
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Mark
elab "flattens" : command => do
  modify fun s => { s with scopes := s.scopes.take 1 }
  elabCommand (← `(where_am_i))
  modify fun s => { s with scopes := s.scopes ++ s.scopes }
  elabCommand (← `(where_am_i))
  elabCommand (← `(end))
/--
info: [anonymous], 1 scopes, 0 variables, [], false
---
info: [anonymous], 2 scopes, 0 variables, [], false
-/
#guard_msgs in
flattens
/--
info: [anonymous], 1 scopes, 0 variables, [], false
-/
#guard_msgs in
where_am_i
-- A scope left open in a proof ends with the environment of the proof, and one left open elsewhere stays.
section
local notation "before_it" => 5
theorem th : True := by
  run_tac liftCommandElabM (elabCommand (← `(namespace $(mkIdent `Other))))
  trivial
theorem th' : True := by
  run_tac liftCommandElabM do
    elabCommand (← `(section))
    elabCommand (← `(section))
  trivial
/--
info: 5
-/
#guard_msgs in
#eval before_it
local notation "after_it" => 6
/--
info: 6
-/
#guard_msgs in
#eval after_it
end
/--
error: Unknown identifier `before_it`
-/
#guard_msgs in
#check before_it
/--
error: Unknown identifier `after_it`
-/
#guard_msgs in
#check after_it
section
/--
error: no
⊢ True
-/
#guard_msgs in
theorem bad : True := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  fail "no"
local notation "past_error" => 8
end
/--
error: Unknown identifier `past_error`
-/
#guard_msgs in
#check past_error
section
local notation "first_mutual" => 1
mutual
theorem m1 : True := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  trivial
theorem m2 : True := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  trivial
end
local notation "past_mutual" => 8
end
/--
error: Unknown identifier `past_mutual`
-/
#guard_msgs in
#check past_mutual
/--
info: 1 : Nat
-/
#guard_msgs in
#check first_mutual
section
local notation "first_where" => 1
theorem outer : True := inner
where
  inner : True := by
    run_tac liftCommandElabM (elabCommand (← `(section)))
    trivial
local notation "past_where" => 8
end
/--
error: Unknown identifier `past_where`
-/
#guard_msgs in
#check past_where
/--
error: Unknown identifier `first_where`
-/
#guard_msgs in
#check first_where
section
local notation "first_example" => 1
example : True := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  trivial
local notation "past_example" => 8
end
/--
error: Unknown identifier `past_example`
-/
#guard_msgs in
#check past_example
/--
error: Unknown identifier `first_example`
-/
#guard_msgs in
#check first_example
section
instance inst : Inhabited Nat := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  exact ⟨1⟩
local notation "past_instance" => 8
end
/--
error: Unknown identifier `past_instance`
-/
#guard_msgs in
#check past_instance
-- A scope that a command leaves in the environment alone stays the one that the next `end` closes.
def d0 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(section)))
  exact 1
local notation "at_top" => 1
run_cmd pure ()
/--
info: 1 : Nat
-/
#guard_msgs in
#check at_top
section
end
/--
info: 1 : Nat
-/
#guard_msgs in
#check at_top
section
end
/--
info: 1 : Nat
-/
#guard_msgs in
#check at_top
section
local notation "kept" => 2
run_meta liftCommandElabM (elabCommand (← `(section)))
local notation "gone" => 3
run_cmd elabCommand (← `(section))
local notation "inner" => 4
/--
info: 2 : Nat
-/
#guard_msgs in
#check kept
run_cmd elabCommand (← `(end))
/--
error: Unknown identifier `inner`
-/
#guard_msgs in
#check inner
/--
info: 3 : Nat
-/
#guard_msgs in
#check gone
end
/--
info: 2 : Nat
-/
#guard_msgs in
#check kept
/--
error: Unknown identifier `gone`
-/
#guard_msgs in
#check gone
section
example : True := by
  run_tac liftCommandElabM do
    liftTermElabM (liftCommandElabM (elabCommand (← `(section))))
    elabCommand (← `(section))
  trivial
local notation "after_example" => 5
end
/--
error: Unknown identifier `after_example`
-/
#guard_msgs in
#check after_example
-- The state a command runs on is told by the state, not by its context, which Lean code can change.
section
attribute [local instance] one
run_meta liftCommandElabM do
  withReader (fun ctx => {ctx with cmdPos := ⟨1⟩}) do
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
/--
info: two
-/
#guard_msgs in
#synth Mark
end
#guard_msgs (drop error) in
#synth Mark
section
attribute [local instance] one
/--
info: one
-/
#guard_msgs in
run_meta liftCommandElabM do
  withReader (fun ctx => {ctx with cmdPos := ⟨1⟩}) do
    elabCommand (← `(#synth Mark))
run_cmd withReader (fun ctx => {ctx with cmdPos := 0}) do
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
/--
info: two
-/
#guard_msgs in
#synth Mark
end
/--
info: two
-/
#guard_msgs in
#synth Mark
end
#guard_msgs (drop error) in
#synth Mark
-- A scope left open goes with the environment it is in, when Lean code or a tactic goes back to an earlier one.
section
local notation "undone_a" => 1
run_meta withoutModifyingEnv <| liftCommandElabM (elabCommand (← `(section)))
/--
info: 1 : Nat
-/
#guard_msgs in
#check undone_a
end
/--
error: Unknown identifier `undone_a`
-/
#guard_msgs in
#check undone_a
section
local notation "undone_b" => 1
def undone1 : Nat := by
  run_tac withoutModifyingEnv <| liftCommandElabM (elabCommand (← `(section)))
  exact 1
theorem undone2 : True := by
  run_tac withoutModifyingEnv <| liftCommandElabM (elabCommand (← `(section)))
  trivial
example : True := by
  run_tac withoutModifyingEnv <| liftCommandElabM (elabCommand (← `(section)))
  trivial
theorem undone3 : True := by
  first
  | (run_tac liftCommandElabM (elabCommand (← `(section)))); fail
  | trivial
def undone4 : Nat := by
  first
  | (run_tac liftCommandElabM (elabCommand (← `(section)))); fail
  | exact 1
/--
info: 1 : Nat
-/
#guard_msgs in
#check undone_b
end
def undone_b := true
/--
info: true
-/
#guard_msgs in
#eval undone_b
def undone5 : Nat := by
  first
  | (run_tac liftCommandElabM (elabCommand (← `(notation "undone_c" => 1)))); fail
  | exact 1
def undone_c := true
/--
info: true
-/
#guard_msgs in
#eval undone_c
-- A linter's commands run in the scopes of the command it lints, and leave none.
def linting : Linter where run := fun stx => do
  if stx.isOfKind ``Lean.Parser.Command.synth then
    elabCommand (← `(#synth Mark))
    elabCommand (← `(section))
    elabCommand (← `(local notation "from_linter" => 9))
run_cmd lintersRef.modify (·.push linting)
section
attribute [local instance] one
local notation "linted" => 5
#synth Mark
set_option Elab.async false in
#synth Mark
/--
info: 5 : Nat
-/
#guard_msgs in
#check linted
end
run_cmd lintersRef.modify (·.pop)
/--
error: Unknown identifier `linted`
-/
#guard_msgs in
#check linted
/--
error: Unknown identifier `from_linter`
-/
#guard_msgs in
#check from_linter
-- Nor does a linter close scopes of the command it lints.
def closing : Linter where run := fun stx => do
  if stx.isOfKind ``Lean.Parser.Command.synth then
    elabCommand (← `(end))
run_cmd lintersRef.modify (·.push closing)
section
attribute [local instance] one
section
local notation "left_open" => 6
#synth Mark
/--
info: 6 : Nat
-/
#guard_msgs in
#check left_open
#synth Mark
end
#synth Mark
/--
error: Unknown identifier `left_open`
-/
#guard_msgs in
#check left_open
end
run_cmd lintersRef.modify (·.pop)
-- An overloaded alternative's syntax and scopes are the environment's once the alternative is chosen.
elab "adds_syntax" : term => do
  liftCommandElabM (elabCommand (← `(notation "of_chosen" => 42)))
  return mkNatLit 3
elab "adds_other_syntax" : term => do
  liftCommandElabM (elabCommand (← `(notation "of_failed" => 43)))
  return mkNatLit 3
elab "opens_scope" : term => do
  liftCommandElabM (elabCommand (← `(section)))
  return mkNatLit 4
def PickA.pick (n : Nat) : Nat := n
def PickB.pick (n : Nat) (s : String) : Nat := n + s.length
def PickC.pick (s : String) : Nat := s.length
section
open PickA PickB PickC
def picked1 : Nat := pick adds_syntax
example : picked1 = 3 := rfl
/--
info: 42
-/
#guard_msgs in
#eval of_chosen
def of_failed := true
#guard_msgs (drop error) in
def picked2 : Nat := pick (id adds_other_syntax : String)
/--
info: true
-/
#guard_msgs in
#eval of_failed
section
local notation "outer_picked" => 1
def picked3 : Nat := pick opens_scope
local notation "inner_picked" => 2
example : picked3 = 4 := rfl
/--
info: 2
-/
#guard_msgs in
#eval inner_picked
end
/--
info: 1 : Nat
-/
#guard_msgs in
#check outer_picked
/--
error: Unknown identifier `inner_picked`
-/
#guard_msgs in
#check inner_picked
end
-- An `end` of a scope that only the list has closes nothing else.
elab "extra_end" : command => do
  modify fun s => { s with scopes := s.scopes ++ s.scopes }
  elabCommand (← `(end))
extra_end
section
variable (n : Nat)
extra_end
end
/--
info: [anonymous], 2 scopes, 1 variables, [], false
-/
#guard_msgs in
where_am_i
notation "after_all" => 7
/--
info: 7
-/
#guard_msgs in
#eval after_all
