import Lean
open Lean Meta

opaque a : Nat
def c (n : Nat) : Nat := n
class Foo : Prop
unif_hint [Foo] where |- c a =?= a
opaque wrap {n : Nat} : Nat

def compare (instanceFirst : Bool) : MetaM (Bool × Bool) := do
  let e := mkConst ``a
  let lhs := mkApp (mkConst ``wrap) (mkApp (mkConst ``c) e)
  let rhs := mkApp (mkConst ``wrap) e
  let withFoo := withLocalDecl `f .instImplicit (mkConst ``Foo) fun _ => isDefEq lhs rhs
  withConfig (fun cfg => { cfg with zetaDelta := false, transparency := .instances }) do
    if instanceFirst then
      let x ← withFoo
      return (x, ← isDefEq lhs rhs)
    else
      let y ← isDefEq lhs rhs
      return (← withFoo, y)

/-- info: with true, without false -/
#guard_msgs in
run_meta do
  let (x, y) ← compare true
  logInfo m!"with {x}, without {y}"

/-- info: with true, without false -/
#guard_msgs in
run_meta do
  let (x, y) ← compare false
  logInfo m!"with {x}, without {y}"
