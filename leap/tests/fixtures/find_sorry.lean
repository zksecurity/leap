import Lean.Elab.Command
import Lean.Util.Sorry

open Lean in
run_meta do
  let ty := mkConst ``Nat
  let partialApp := mkApp (mkConst ``sorryAx [.zero]) ty
  let synthetic := mkApp partialApp (mkConst ``Bool.true)
  let ordinary := mkApp partialApp (mkConst ``Bool.false)
  let extra := mkApp synthetic ty
  let both := mkApp2 (mkConst ``Nat.add) extra ordinary
  let wrapped := Expr.mdata {} both
  let shadow := mkApp2 (mkConst `Other.sorryAx) ty (mkConst ``Bool.true)
  for e in [partialApp, shadow] do
    if e.hasSyntheticSorry || e.hasNonSyntheticSorry then
      throwError "unexpected sorry"
  let some found := wrapped.find? Expr.isSyntheticSorry | throwError "missing synthetic sorry"
  unless ptrEq found extra do throwError "expected the outermost application"
  let some found := wrapped.find? Expr.isNonSyntheticSorry | throwError "missing non-synthetic sorry"
  unless ptrEq found ordinary do throwError "expected the second argument"
  let shared := mkApp2 (mkConst ``Nat.add) partialApp synthetic
  let some found := shared.find? Expr.isSyntheticSorry | throwError "missed a shared prefix"
  unless ptrEq found synthetic do throwError "expected the original subterm"
  let some found := extra.find? (fun e => e.isAppOfArity ``sorryAx 1)
    | throwError "missed a partial application"
  unless ptrEq found partialApp do throwError "expected the partial application"
