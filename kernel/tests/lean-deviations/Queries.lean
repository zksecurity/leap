/- Stock kernel answers for the ill-typed direct queries in tests/unit/parse/query.rs. -/
import Lean
open Lean

structure Pair where
  a : Nat
  b : Nat

structure Box where
  a : Nat

run_meta do
  let env ← getEnv
  let three := mkRawNatLit 3
  let zero := mkConst ``Nat.zero
  let pair := Expr.proj ``Pair 0 (mkApp (mkConst ``Pair.mk) three)
  let box := mkApp2 (mkConst ``Box.mk) three zero
  for (term, expected) in [(pair, three), (.proj ``Box 0 box, three), (.proj ``Box 1 box, zero)] do
    unless (Kernel.whnf env {} term).toOption == some expected do
      throwError "unexpected projection result for {term}"
  unless (Kernel.isDefEq env {} three pair).toOption == some true do
    throwError "unexpected projection equality"
  let .error (.invalidProj ..) := Kernel.isDefEq env {} pair three |
    throwError "expected invalidProj when the projection is on the left"
  let left := mkApp three (mkApp (Expr.lam `x (mkConst ``Nat) (.bvar 0) .default) zero)
  let right := mkApp three zero
  for (x, y) in [(left, right), (right, left)] do
    let .error (.funExpected ..) := Kernel.isDefEq env {} x y |
      throwError "expected funExpected for application of a numeral"

private def arityError {α : Type} (r : Except Kernel.Exception α) (name : Name) : Bool :=
  match r with
  | .error (.other msg) => msg.contains s!"incorrect number of universe levels parameters for '{name}'"
  | _ => false

run_meta do
  let env ← getEnv
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  let badZero := mkConst ``Nat.zero [.zero]
  let badSucc := mkConst ``Nat.succ [.zero]
  let badOne := mkApp badSucc zero
  let bytes := Expr.lit (.byteArrayVal ⟨#[127, 255]⟩)
  for (name, args) in [(``ByteArray.size, #[bytes]), (``ByteArray.getAsNat!, #[bytes, zero]),
                       (``Nat.add, #[zero, zero])] do
    let t := mkAppN (mkConst name [.zero]) args
    unless (Kernel.whnf env {} t).toOption == some t do
      throwError "unexpected native reduction of {name} with universe arguments"
  for t in [badOne, mkApp badSucc badOne, mkApp (mkConst ``Nat.succ) badZero] do
    unless (Kernel.whnf env {} t).toOption == some t do
      throwError "unexpected reduction of {t}"
  for (t, lit, name) in [(badZero, zero, ``Nat.zero), (badOne, one, ``Nat.succ)] do
    unless arityError (Kernel.isDefEq env {} t lit) name do
      throwError "expected universe arity error comparing {name} with a literal"
    unless (Kernel.isDefEq env {} lit t).toOption == some false do
      throwError "unexpected equality with a malformed {name}"
    let sum := mkApp2 (mkConst ``Nat.add) t one
    unless (Kernel.whnf env {} sum).toOption.any (·.isAppOf ``Nat.succ) do
      throwError "expected Nat.succ after unfolding addition"
    let get := mkApp2 (mkConst ``ByteArray.getAsNat!) bytes t
    unless arityError (Kernel.whnf env {} get) name do
      throwError "expected universe arity error reading a byte"
