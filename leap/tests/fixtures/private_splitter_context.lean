module
public import Lean
public meta import Lean
/-! `backward.privateInPublic` counts in the realization context that Lean selects: for an imported function the one
from before the first command, whatever context a command enabled, and for a function declared again its own. -/

set_option backward.privateInPublic.warn false

@[expose] public section
open Lean Elab Command Meta

/-- info: private true, exported false -/
#guard_msgs in
run_meta do
  let options := (← getOptions).setBool `backward.privateInPublic true
  setEnv (← (← getEnv).enableRealizationsForConst options ``cond.match_1)
  let n := (← Match.getEquationsFor ``cond.match_1).splitterName
  logInfo m!"private {isPrivateName n}, exported {(← getEnv).setExporting true |>.contains n}"

run_cmd do
  let saved ← get
  elabCommand (← `(set_option backward.privateInPublic true in
    def $(mkIdent `kept) : Nat → Nat
    | 0 => 1
    | 1 => 2
    | _ => 3))
  set saved

set_option backward.privateInPublic false in
def kept : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 3
def keptGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ kept m } :=
  ⟨5, rfl, by intro m; unfold kept; split <;> decide⟩

run_cmd do
  let saved ← get
  elabCommand (← `(set_option backward.privateInPublic false in
    def $(mkIdent `shown) : Nat → Nat
    | 0 => 1
    | 2 => 2
    | _ => 3))
  liftTermElabM do
    discard <| Match.getEquationsFor `shown.match_1
  set saved

set_option backward.privateInPublic true in
def shown : Nat → Nat
  | 0 => 1
  | 2 => 2
  | _ => 3
def shownGood : { n : Nat // n = 5 ∧ ∀ m, 1 ≤ shown m } :=
  ⟨5, rfl, by intro m; unfold shown; split <;> decide⟩

/--
info: kept: exported false, code public false
---
info: shown: exported true, code public true
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  for f in [``kept.match_1, ``shown.match_1] do
    let n := mkPrivateName env ((privateToUserName f).str "splitter")
    logInfo m!"{(privateToUserName f).getPrefix}: exported {(env.setExporting true).contains n}, code public {Compiler.LCNF.isDeclPublic env n}"
