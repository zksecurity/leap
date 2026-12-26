import Lean.Elab.BuiltinEvalCommand
open Lean

-- Each pair of lambdas shares its body. The leaf uses three distant proofs
-- but none of the intervening lambda binders.
private def shared (depth pad : Nat) : Expr × Expr := Id.run do
  let p := mkConst ``True
  let pick := mkLambda `x .default p (mkLambda `y .default p (mkLambda `z .default p (.bvar 2)))
  let mut value := mkApp3 pick (.bvar (depth + pad)) (.bvar depth) (.bvar (depth + pad / 2))
  let mut ty := p
  let u := mkConst ``Unit
  for _ in [:depth] do
    let a := mkForall `a .default p ty
    let b := mkForall `b .default u ty
    value := mkApp4 (mkConst ``And.intro) a b (mkLambda `a .default p value) (mkLambda `b .default u value)
    ty := mkApp2 (mkConst ``And) a b
  let idProof := mkLambda `h .default p (.bvar 0)
  for _ in [:pad] do
    value := .letE `d p (mkApp idProof (.bvar 0)) value true
  return (mkForall `hp .default p ty, mkLambda `hp .default p value)

run_cmd Elab.Command.liftCoreM do
  let (type, value) := shared 24 200
  addDecl (.thmDecl { name := `sharedUnderBinders, levelParams := [], type, value })
