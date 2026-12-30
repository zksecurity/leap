structure Witness : Prop where
  proof : True

noncomputable def readWitness (w : Witness) : Nat :=
  Witness.rec (motive := fun _ => Nat) (fun _ => 3) w

theorem readWitness_eq (w : Witness) : readWitness w = 3 := rfl

theorem unitZero (x : PUnit.{0}) :
    PUnit.rec (motive := fun _ => Nat) 3 x = 3 := rfl

universe u

theorem unitAny (x : PUnit.{u}) :
    PUnit.rec (motive := fun _ => Nat) 3 x = 3 := rfl

inductive StructLike (α : Type u) where
  | mk : α → StructLike α

inductive Nested : Type where
  | nest : StructLike Nested → Nested
  | other

theorem nestedEta (x : StructLike Nested) :
    Nested.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (fun _ _ => 0) 0 (fun _ _ => 1) x = 1 := rfl
