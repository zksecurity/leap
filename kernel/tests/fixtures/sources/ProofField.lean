import Lean
open Lean

structure Carrier : Type where
  proof : Acc (fun (_ _ : Nat) => False) 3

theorem accIntro : Acc (fun (_ _ : Nat) => False) 3 :=
  Acc.intro 3 (fun _ h => h.elim)

-- Keep the proof constructor inline in the record, outside a theorem reference.
run_meta do
  let .thmInfo a ← getConstInfo ``accIntro | failure
  addDecl <| .defnDecl {
    name := `packed, all := [`packed], levelParams := [], type := mkConst ``Carrier
    value := mkApp (mkConst ``Carrier.mk) a.value, hints := .regular 1, safety := .safe }

noncomputable def readPacked : Nat :=
  Carrier.rec (motive := fun _ => Nat)
    (fun h => Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) h) packed

noncomputable def readOther : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) accIntro

theorem readPacked_eq : readPacked = 3 := Eq.refl readPacked
