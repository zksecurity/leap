import Lean
open Lean

/-! Lean 4.38 `ComputedFields` rules:
- `isScalarField` uses `!Compiler.LCNF.ctorHasRelevantField` (constructors with only erased `Prop` fields are scalar),
- all generated `_override` declarations are tagged `@[nospecialize]`,
- computed fields tagged `@[macro_inline]` or `@[specialize]` are rejected. -/

inductive PropOnly where
  | empty (h : True)
  | node (n : Nat) (next : PropOnly)
with
  @[computed_field] total : PropOnly → Nat
    | .empty _ => 0
    | .node n next => n + next.total

#eval (PropOnly.node 3 (.node 4 (.empty trivial))).total

run_meta do
  let env ← getEnv
  for n in #[``PropOnly.casesOn ++ `_override, ``PropOnly.empty ++ `_override,
             ``PropOnly.node ++ `_override, ``PropOnly.total ++ `_override] do
    unless Compiler.hasNospecializeAttribute env n do
      throwError "expected @[nospecialize] on {n}"
  let some (.ctorInfo ci) := env.find? (``PropOnly.empty ++ `_impl)
    | throwError "missing PropOnly.empty._impl"
  -- `empty` has only a `Prop` field (`True`), so it is scalar and `_impl` does not add the computed field.
  unless ci.numFields == 1 do
    throwError "expected 1 field on scalar ctor PropOnly.empty._impl, got {ci.numFields}"

/--
error: computed field `BadMacro.val` must not be tagged with `@[macro_inline]`
-/
#guard_msgs in
inductive BadMacro where
  | a
  | b (n : Nat)
with
  @[computed_field, macro_inline] val : BadMacro → Nat
    | .a => 0
    | .b n => n

/--
error: computed field `BadSpec.val` must not be tagged with `@[specialize]`
-/
#guard_msgs in
inductive BadSpec where
  | a
  | b (n : Nat)
with
  @[computed_field, specialize] val : BadSpec → Nat
    | .a => 0
    | .b n => n
