import Lean
open Lean Meta Elab Tactic Command

/-- Ask for constants that are made for `f` on demand: an induction principle, a theorem and a compiled definition. -/
def ask (f : Name) : MetaM Unit := do
  executeReservedNameAction (f ++ `induct)
  realizeConst f (f ++ `made) do
    addDecl <| .thmDecl { name := f ++ `made, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  realizeConst f (f ++ `code) do
    addAndCompile <| .defnDecl { name := f ++ `code, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }

elab "ask " f:ident : tactic => do ask (← realizeGlobalConstNoOverload f)
elab "#ask " f:ident : command => liftTermElabM do ask (← realizeGlobalConstNoOverload f)
elab "#ask_discarded " f:ident : command => liftTermElabM <| withoutModifyingEnv do ask (← realizeGlobalConstNoOverload f)
elab "#ask_again " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  withoutModifyingEnv do ask f
  ask f
elab "asked% " f:ident : term => do ask (← realizeGlobalConstNoOverload f); return mkConst ``True

/-- Which of them the module's environment has, and which its list of compiled names without a constant. -/
elab "#has " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  let env ← getEnv
  let all := [f ++ `induct, f ++ `made, f ++ `code]
  let data ← mkModuleData env .private
  logInfo m!"{all.filter (env.contains (skipRealize := true))}, compiled {all.filter data.extraConstNames.contains}"

def discardedFirst : Nat → Nat | 0 => 0 | n + 1 => discardedFirst n
#ask_discarded discardedFirst
/-- info: [], compiled [] -/
#guard_msgs in #has discardedFirst
theorem discardedFirst_proof : True := by ask discardedFirst; trivial
/-- info: [], compiled [discardedFirst.code] -/
#guard_msgs in #has discardedFirst
#ask discardedFirst
/-- info: [discardedFirst.induct, discardedFirst.made, discardedFirst.code], compiled [] -/
#guard_msgs in #has discardedFirst

def provedFirst : Nat → Nat | 0 => 0 | n + 1 => provedFirst n
theorem provedFirst_proof : True := by ask provedFirst; trivial
/-- info: [], compiled [provedFirst.code] -/
#guard_msgs in #has provedFirst
#ask_discarded provedFirst
/-- info: [], compiled [provedFirst.code] -/
#guard_msgs in #has provedFirst
#ask provedFirst
/-- info: [provedFirst.induct, provedFirst.made, provedFirst.code], compiled [] -/
#guard_msgs in #has provedFirst

def keptFirst : Nat → Nat | 0 => 0 | n + 1 => keptFirst n
#ask keptFirst
#ask_discarded keptFirst
theorem keptFirst_proof : True := by ask keptFirst; trivial
/-- info: [keptFirst.induct, keptFirst.made, keptFirst.code], compiled [] -/
#guard_msgs in #has keptFirst

def failedFirst : Nat → Nat | 0 => 0 | n + 1 => failedFirst n
theorem failedFirst_proof : True := by first | (ask failedFirst; fail) | trivial
theorem failedFirst_again : True := by ask failedFirst; trivial
/-- info: [], compiled [failedFirst.code] -/
#guard_msgs in #has failedFirst

def askedAgain : Nat → Nat | 0 => 0 | n + 1 => askedAgain n
theorem askedAgain_proof : True := by ask askedAgain; trivial
#ask_again askedAgain
/-- info: [askedAgain.induct, askedAgain.made, askedAgain.code], compiled [] -/
#guard_msgs in #has askedAgain

def inStatement : Nat → Nat | 0 => 0 | n + 1 => inStatement n
#ask_discarded inStatement
theorem inStatement_proof : asked% inStatement := by ask inStatement; trivial
/-- info: [inStatement.induct, inStatement.made, inStatement.code], compiled [] -/
#guard_msgs in #has inStatement
