import Lean

open Lean Elab Command Term

/-! A name that was declared in an environment that is gone can be declared again, whatever the kernel checked of it. -/

set_option linter.unusedVariables false

-- After a failed alternative that ran the definition.
def tried1 : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `again1) := 1))
      elabCommand (← `(#eval $(mkIdent `again1)))); fail
  | exact 2
def again1 := 5
/--
info: 5
-/
#guard_msgs in
#eval again1
theorem again1_eq : again1 = 5 := rfl
/--
info: 'again1_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms again1_eq
-- With declarations before and after it that stay.
def before2 := 1
def tried2 : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `again2) := before2 + 1))
      elabCommand (← `(theorem $(mkIdent `uses2) : $(mkIdent `again2) = 2 := rfl))
      elabCommand (← `(#eval $(mkIdent `again2)))); fail
  | exact before2
def after2 := tried2 + 1
/--
info: 2
-/
#guard_msgs in
#eval after2
def again2 := "text"
theorem uses2 : again2 = "text" := rfl
/--
info: "text"
-/
#guard_msgs in
#eval again2
/--
info: 'uses2' does not depend on any axioms
-/
#guard_msgs in
#print axioms uses2
-- Notations, macros and elaborators, which make functions that run at once.
section
def tried3 : Nat := by
  first
  | (run_tac liftCommandElabM (elabCommand (← `(local notation "again3" => 43)))); fail
  | exact 2
local notation "again3" => 56
/--
info: 56
-/
#guard_msgs in
#eval again3
end
def tried4 : Nat := by
  first
  | (run_tac liftCommandElabM (elabCommand (← `(macro "again4" : term => `(43))))); fail
  | (run_tac liftCommandElabM (elabCommand (← `(macro "again4" : term => `(44))))); fail
  | exact 2
macro "again4" : term => `(57)
/--
info: 57
-/
#guard_msgs in
#eval again4
def tried5 : Nat := by
  try (run_tac liftCommandElabM (elabCommand (← `(elab "again5" : term => return mkNatLit 1)))); fail
  exact 2
elab "again5" : term => return mkNatLit 58
/--
info: 58
-/
#guard_msgs in
#eval again5
-- In a theorem, whose declarations are its own, and in an example.
theorem tried6 : True := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `tried6.again) := 1))
      elabCommand (← `(#eval $(mkIdent `tried6.again)))); fail
  | trivial
def tried6.again := 6
/--
info: 6
-/
#guard_msgs in
#eval tried6.again
example : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `again7) := 1))
      elabCommand (← `(#eval $(mkIdent `again7)))); fail
  | exact 2
def again7 := 7
/--
info: 7
-/
#guard_msgs in
#eval again7
-- Inductive types.
def tried8 : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(inductive $(mkIdent `Again8) | $(mkIdent `a):ident | $(mkIdent `b):ident deriving $(mkIdent `Repr)))
      elabCommand (← `(#eval $(mkIdent `Again8.a)))); fail
  | exact 2
inductive Again8 | c (n : Nat) deriving Repr
/--
info: Again8.c 8
-/
#guard_msgs in
#eval Again8.c 8
theorem again8_inj (m n : Nat) (h : Again8.c m = Again8.c n) : m = n := by cases h; rfl
/--
info: 'again8_inj' does not depend on any axioms
-/
#guard_msgs in
#print axioms again8_inj
-- A name that a chosen overload declares stays, whatever the others did with it.
elab "declares" : term => do
  liftCommandElabM do
    elabCommand (← `(def $(mkIdent `chosen9) := 9))
    elabCommand (← `(#eval $(mkIdent `chosen9)))
  return mkNatLit 3
def A9.pick (n : Nat) : Nat := n
def B9.pick (n : Nat) (s : String) : Nat := n + s.length
def C9.pick (s : String) : Nat := s.length
section
open A9 B9 C9
#guard_msgs (drop info) in
def picked9 : Nat := pick declares
end
theorem uses9 : chosen9 = 9 := rfl
/--
info: 'uses9' does not depend on any axioms
-/
#guard_msgs in
#print axioms uses9
/--
info: 9
-/
#guard_msgs in
#eval chosen9
-- Going back in Lean code, and declaring the same constant again.
run_cmd do
  let s ← get
  elabCommand (← `(def $(mkIdent `again10) := 1))
  elabCommand (← `(theorem $(mkIdent `uses10) : $(mkIdent `again10) = 1 := by decide))
  set s
def again10 := 1
theorem uses10 : again10 = 1 := by decide
def tried11 : Nat := by
  first
  | (run_tac liftCommandElabM do
      elabCommand (← `(def $(mkIdent `again11) := 11))
      elabCommand (← `(#eval $(mkIdent `again11)))); fail
  | exact 2
def again11 := 11
/--
info: 11
-/
#guard_msgs in
#eval again11
/-- Parse and elaborate the command `s`, with the syntax of the commands before it. -/
def run (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => elabCommand stx
  | .error e => throwError e
-- Going back in Lean code from elaborators and macros that ran, and from one they use.
run_cmd do
  let s ← get
  run "def value12 := 1"
  run "elab \"again12\" : term => return mkNatLit value12"
  run "elab \"again12c\" : command => logInfo \"old\""
  run "elab \"again12t\" : tactic => logInfo \"old\""
  run "macro \"again12m\" : term => do return Syntax.mkNatLit value12"
  run "#eval (again12, again12m)"
  run "again12c"
  run "example : True := by again12t; trivial"
  set s
def value12 := 2
elab "again12" : term => return mkNatLit value12
elab "again12c" : command => logInfo "new"
elab "again12t" : tactic => logInfo "new"
macro "again12m" : term => do return Syntax.mkNatLit value12
/--
info: (2, 2)
-/
#guard_msgs in
#eval (again12, again12m)
/--
info: new
-/
#guard_msgs in
again12c
/--
info: new
-/
#guard_msgs in
example : True := by again12t; trivial
-- An elaborator that stays uses the new definition of a name it could not have used before.
run_cmd do
  let s ← get
  run "def value13 := 1"
  run "#eval value13"
  set s
def value13 := 3
elab "uses13" : term => return mkNatLit value13
/--
info: 3
-/
#guard_msgs in
#eval uses13
-- Command elaborators and tactics after a failed alternative.
def tried14 : Nat := by
  first
  | (run_tac liftCommandElabM do
      run "elab \"again14c\" : command => logInfo \"old\""
      run "elab \"again14t\" : tactic => logInfo \"old\""
      run "again14c"
      run "example : True := by again14t; trivial"); fail
  | exact 2
elab "again14c" : command => logInfo "new"
elab "again14t" : tactic => logInfo "new"
/--
info: new
-/
#guard_msgs in
again14c
/--
info: new
-/
#guard_msgs in
example : True := by again14t; trivial
-- Code that shares a constant with a definition that was declared again: the compiler extracts `"new15"` once.
run_cmd do
  let s ← get
  run "elab \"again15\" : command => logInfo \"old15\""
  run "def text15 (n : Nat) := (\"old15\", n)"
  run "again15"
  run "#eval text15 1"
  set s
elab "again15" : command => logInfo "new15"
elab "other15" : command => logInfo "new15"
elab "more15" : command => do logInfo "new15"; logInfo "more15"
/--
info: new15
-/
#guard_msgs in
again15
/--
info: new15
-/
#guard_msgs in
other15
/--
info: new15
-/
#guard_msgs in
other15
/--
info: new15
---
info: more15
-/
#guard_msgs in
more15
def text15 (n : Nat) := ("new15!", n)
elab "pair15" : command => logInfo (toString ("new15!", 1))
@[noinline] def uses15 (n : Nat) := text15 (n + 1)
/--
info: (new15!, 1)
-/
#guard_msgs in
pair15
/--
info: ("new15!", 2)
-/
#guard_msgs in
#eval uses15 1
/--
info: (new15!, 3)
-/
#guard_msgs in
run_cmd logInfo (toString (uses15 2))
-- An example's declarations leave with it.
example : Nat := by
  run_tac liftCommandElabM do
    run "elab \"again16\" : term => return Lean.mkNatLit 1"
    run "def value16 := 1"
    run "#eval (again16, value16)"
  exact 1
def value16 := 2
elab "again16" : term => return mkNatLit value16
/--
info: (2, 2)
-/
#guard_msgs in
#eval (again16, value16)
-- Two versions in turn, each with its own code.
/--
info: [1, 2, 1, 2]
-/
#guard_msgs in
run_cmd do
  let s ← get
  run "def value17 := 1"
  run "elab \"again17\" : command => logInfo (toString value17)"
  run "again17"
  let one ← get
  set s
  run "def value17 := 2"
  run "elab \"again17\" : command => logInfo (toString value17)"
  run "again17"
  let two ← get
  let mut out := #[]
  for t in [one, two, one, two] do
    set { t with messages := {} }
    run "again17"
    for m in (← get).messages.toList do out := out.push (← m.data.toString)
  set s
  logInfo m!"{out}"
def value17 := 3
elab "again17" : command => logInfo (toString value17)
/--
info: 3
-/
#guard_msgs in
again17
