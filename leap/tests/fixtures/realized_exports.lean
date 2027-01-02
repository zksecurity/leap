module

public meta import Lean
public import Lean

public section
open Lean Meta Elab Tactic Command

/-- Ask for a definition that is made and compiled for `f` on demand. -/
meta def ask (f : Name) : MetaM Unit :=
  realizeConst f (f ++ `code) do
    addAndCompile <| .defnDecl { name := f ++ `code, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }

/-- Whether the exported view has the definition, and whether its code is public. -/
meta def has (f : Name) : MetaM Unit := do
  let n := f ++ `code
  let env ← getEnv
  logInfo m!"exported {(env.setExporting true).contains (skipRealize := true) n}, public code {Compiler.LCNF.isDeclPublic env n}"

elab "ask " f:ident : tactic => do let f ← realizeGlobalConstNoOverload f; ask f; has f
elab "#ask " f:ident : command => liftTermElabM do ask (← realizeGlobalConstNoOverload f)
elab "#ask_discarded " f:ident : command => liftTermElabM <| withoutModifyingEnv do ask (← realizeGlobalConstNoOverload f)
elab "#has " f:ident : command => liftTermElabM do has (← realizeGlobalConstNoOverload f)

def proved (n : Nat) := n
/-- info: exported true, public code true -/
#guard_msgs in theorem proved_proof : True := by ask proved; trivial
/-- info: exported false, public code true -/
#guard_msgs in #has proved
/-- info: exported true, public code true -/
#guard_msgs in example : True := by ask proved; trivial
/-- info: exported false, public code true -/
#guard_msgs in #has proved

def kept (n : Nat) := n
#ask_discarded kept
theorem kept_proof : True := by ask kept; trivial
#ask kept
/-- info: exported true, public code true -/
#guard_msgs in #has kept

elab "ask_silently " f:ident : tactic => do ask (← realizeGlobalConstNoOverload f)
/-- Elaborate a theorem in the middle of a proof, which goes on after it. -/
elab "nest " n:ident f:ident : tactic => do
  liftCommandElabM <| elabCommand (← `(command| public theorem $n : True := by ask_silently $f; trivial))
elab "has " f:ident : tactic => do has (← realizeGlobalConstNoOverload f)

def nested (n : Nat) := n
def nestedToo (n : Nat) := n
/--
info: exported true, public code true
---
info: exported true, public code true
-/
#guard_msgs in theorem nested_proof : True := by ask nested; nest nested_proof.inner nestedToo; has nested; trivial
/-- info: exported false, public code true -/
#guard_msgs in #has nested
/--
info: exported true, public code true
---
info: exported true, public code true
-/
#guard_msgs in example : True := by
  ask nested
  run_tac liftCommandElabM <| elabCommand (← `(command| example : True := trivial))
  has nested
  trivial
/-- info: exported false, public code true -/
#guard_msgs in #has nested

def inNested (n : Nat) := n
/--
info: exported true, public code true
---
info: exported true, public code true
-/
#guard_msgs in theorem inNested_proof : True := by
  run_tac liftCommandElabM <| elabCommand (← `(command| public def $(mkIdent `inNested_proof.inner) : Nat := by ask inNested; exact 42))
  has inNested
  trivial
/-- info: exported false, public code true -/
#guard_msgs in #has inNested

def failed (n : Nat) := n
#ask_discarded failed
theorem failed_proof : True := by first | (ask failed; fail) | trivial
#ask failed
/-- info: exported true, public code true -/
#guard_msgs in #has failed

def inductKept : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 1
  | _ :: xs, _ :: ys => inductKept xs ys + 1
set_option warning.simp.varHead false in
attribute [simp] inductKept.induct

def inductProved : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 1
  | _ :: xs, _ :: ys => inductProved xs ys + 1
theorem inductProved_proof (xs ys : List Nat) : inductProved xs ys = inductProved xs ys := by
  fun_induction inductProved xs ys <;> rfl
