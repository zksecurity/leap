import Lean
open Lean

def accIntro : Acc (fun (_ _ : Nat) => False) 3 := Acc.intro 3 (fun _ h => h.elim)
noncomputable def readIndex : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) accIntro

-- Build the application directly so proof abstraction cannot hide the redex behind a theorem.
run_meta do
  let .defnInfo a ← getConstInfo ``accIntro | failure
  let .defnInfo v ← getConstInfo ``readIndex | failure
  let beta := mkApp (mkLambda `p .default a.type (mkBVar 0)) a.value
  for (name, major) in [(`directMajor, a.value), (`betaMajor, beta)] do
    addDecl <| .defnDecl { v with name, all := [name], value := mkApp v.value.appFn! major }
    let test := name ++ `eq
    let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst name) (mkRawNatLit 3)
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 3)
    addDecl <| .thmDecl { name := test, all := [test], levelParams := [], type := eq, value := refl }
