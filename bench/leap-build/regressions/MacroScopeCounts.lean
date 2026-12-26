import Lean

universe u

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

structure Pair (α β : Type) where
  a : α
  b : β
  deriving BEq, DecidableEq, Hashable, Repr

inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)
  deriving BEq, DecidableEq, Hashable, Repr

mutual
inductive Even (α : Type) where
  | nil
  | cons (x : α) (o : Odd α)
inductive Odd (α : Type) where
  | cons (x : α) (e : Even α)
end

deriving instance BEq, Hashable, Repr for Even, Pair, Odd

initialize counter : IO.Ref UInt64 ← IO.mkRef 5
initialize flag : IO.Ref (Option UInt8 × Option Bool) ← IO.mkRef (some 3, some true)

/--
info: Even._sizeOf_inst: [[], [28]]
Odd._sizeOf_inst: [[], [29]]
Pair._sizeOf_inst: [[], [], [11], [12]]
Tree._sizeOf_inst: [[], [17]]
TypeName.{0} E: [31]
TypeName.{0} S: [82]
TypeName.{0} T: [82]
initFn._boxed_const_1: [2]
instBEqEven: [[30], [3]]
instBEqOdd: [[36], [3]]
instBEqPair: [[34], [35], [4], [7]]
instBEqPair_1: [[91], [92], [4], [7]]
instBEqTree: [[38], [3]]
instDecidableEqPair: [[91], [92], [4], [7]]
instDecidableEqTree: [[87], [3]]
instHashableEven: [[151], [3]]
instHashableOdd: [[157], [3]]
instHashablePair: [[128], [129], [4], [7]]
instHashablePair_1: [[193], [194], [4], [7]]
instHashableTree: [[117], [3]]
instReprEven: [[238], [3]]
instReprOdd: [[244], [3]]
instReprPair: [[163], [164], [4], [7]]
instReprPair_1: [[278], [279], [4], [7]]
instReprTree: [[147], [3]]
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let mut lines := #[]
  -- The binders of the derived instances.
  for (n, i) in env.constants.map₂.toList do
    if i.type.isForall && (← liftCoreM (isInstance n)) then
      lines := lines.push s!"{n}: {i.type.getForallBinderNames.map (extractMacroScopes · |>.scopes)}"
  for (n, i) in env.constants.map₂.toList do
    if n.hasMacroScopes && (`instImpl).isPrefixOf n.eraseMacroScopes then
      lines := lines.push s!"{i.type}: {(extractMacroScopes n).scopes}"
  for d in IR.getDecls env do
    if (d.name.toString.splitOn "_boxed_const").length > 1 then
      let view := extractMacroScopes d.name
      lines := lines.push s!"{privateToUserName view.name}: {view.scopes}"
  logInfo ("\n".intercalate (lines.qsort (· < ·)).toList)
