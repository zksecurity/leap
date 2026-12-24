import Lean

open Lean Elab Command Meta Simp

/-! The names a command's macros and generated declarations take: their macro scopes, numbered as the command's
elaboration takes them, are part of the names compiled code and later commands see. -/

/-- The next macro scope after the commands. -/
elab "next_scope " expected:num " after " "[" cs:command* "]" : command => do
  cs.forM elabCommand
  let next ← withFreshMacroScope getCurrMacroScope
  unless next == expected.getNat do throwError "macro scope {next}, not {expected}"

next_scope 23 after [simproc_decl index ((_ : List _)[_]) := fun _ => return .continue]
next_scope 26 after [simproc_decl indexTyped ((_ : List Nat)[(_ : Nat)]) := fun _ => return .continue]
next_scope 24 after [simproc_decl slice ((_ : Array Nat)[1...*]) := fun _ => return .continue]

structure S where
  x : Nat
  deriving BEq, DecidableEq, Hashable, TypeName

inductive T where
  | leaf (n : Nat)
  | node (l r : T)
  deriving BEq, DecidableEq, TypeName

inductive E where
  | a | b
  deriving BEq, DecidableEq, TypeName

initialize counter : IO.Ref UInt64 ← IO.mkRef 5
initialize flag : IO.Ref (Option UInt8 × Option Bool) ← IO.mkRef (some 3, some true)

/--
info: TypeName.{0} E: [31]
TypeName.{0} S: [82]
TypeName.{0} T: [82]
initFn._boxed_const_1: [2]
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let mut lines := #[]
  for (n, i) in env.constants.map₂.toList do
    if n.hasMacroScopes && (`instImpl).isPrefixOf n.eraseMacroScopes then
      lines := lines.push s!"{i.type}: {(extractMacroScopes n).scopes}"
  for d in IR.getDecls env do
    if (d.name.toString.splitOn "_boxed_const").length > 1 then
      let view := extractMacroScopes d.name
      lines := lines.push s!"{privateToUserName view.name}: {view.scopes}"
  logInfo ("\n".intercalate (lines.qsort (· < ·)).toList)
