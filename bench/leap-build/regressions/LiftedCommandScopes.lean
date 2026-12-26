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
