import Lean
open Lean Elab Command Term

/-! `elab` and `elab_rules` compare the category as it is written: in a quotation it has macro scopes, and is none. -/

/-- The errors that `cmd` logs, up to the macro scopes in them. -/
def errorsOf (cmd : Syntax) : CommandElabM (List String) := do
  let before := (← get).messages
  modify ({ · with messages := {} })
  elabCommand cmd
  let errors ← (← get).messages.toList.filterMapM fun m => do
    if m.severity matches .error then return some ((← m.data.toString).splitOn "._@")[0]! else return none
  modify ({ · with messages := before })
  return errors

/-- info: [unsupported syntax category `term] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab "scopedTerm" : term => return mkNatLit 1))}"

/-- info: [unsupported syntax category `tactic] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab "scopedTactic" : tactic => pure ()))}"

/-- info: [syntax category `term] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab "scopedExpected" : term <= e => return e))}"

/-- info: [] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab "unscoped" : $(mkIdent `term) => return mkNatLit 2))}"
/-- info: 2 -/
#guard_msgs in
#eval unscoped

/-- error: syntax category `tactic` does not support expected type specification -/
#guard_msgs in
elab "expectedTactic" : tactic <= e => pure ()

declare_syntax_cat own
/-- error: unsupported syntax category `own` -/
#guard_msgs in
elab "ownCategory" : own => pure ()
/-- error: syntax category `own` does not support expected type specification -/
#guard_msgs in
elab "ownExpected" : own <= e => pure ()

/-! The kinds of all alternatives are checked first, each at its alternative. -/

syntax (name := firstK) "firstKToken" : term
syntax (name := secondK) "secondKToken" : term
/-- info: [invalid elab_rules alternative, unexpected syntax node kind `secondK`] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab_rules (kind := $(mkIdent `firstK)) : term | `(secondKToken) => return mkNatLit 0))}"
/-- info: [unsupported syntax category `term] -/
#guard_msgs in
run_cmd do logInfo m!"{← errorsOf (← `(elab_rules (kind := $(mkIdent `firstK)) : term | `(firstKToken) => return mkNatLit 0))}"

/--
@ +2:2...30
error: invalid elab_rules alternative, unexpected syntax node kind `secondK`
-/
#guard_msgs (positions := true) in
elab_rules (kind := firstK) : tactic <= expected
  | `(secondKToken) => pure ()
/-- error: syntax category `tactic` does not support expected type specification -/
#guard_msgs in
elab_rules (kind := firstK) : tactic <= expected
  | `(firstKToken) => pure ()
/-- error: invalid elab_rules alternative, unexpected syntax node kind `secondK` -/
#guard_msgs in
elab_rules (kind := firstK) : own
  | `(firstKToken) => pure ()
  | `(secondKToken) => pure ()
/-- error: invalid elab_rules alternative, unexpected syntax node kind `«term_+_»` -/
#guard_msgs in
elab_rules (kind := firstK)
  | `(1 + 2) => pure ()
/-- error: invalid macro_rules alternative, unexpected syntax node kind `secondK` -/
#guard_msgs in
macro_rules (kind := firstK)
  | `(firstKToken) => `(1)
  | `(secondKToken) => `(2)
/-- error: elaboration function for `firstK` has not been implemented
  firstKToken -/
#guard_msgs in
example : Nat := firstKToken
elab_rules (kind := firstK) : term
  | `(firstKToken) => return mkNatLit 7
/-- info: 7 -/
#guard_msgs in
#eval firstKToken
