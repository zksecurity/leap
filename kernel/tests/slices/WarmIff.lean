theorem witnessIff : True ↔ True := Iff.intro (fun h => h) (fun h => h)

noncomputable def readIff : Nat :=
  Iff.rec (motive := fun _ => Nat) (fun _ _ => Nat.zero) witnessIff

-- Unfold readIff in a successful comparison before checking it against zero.
theorem warmIff : readIff = Iff.rec (motive := fun _ => Nat) (fun _ _ => Nat.zero) witnessIff :=
  Eq.refl (Iff.rec (motive := fun _ => Nat) (fun _ _ => Nat.zero) witnessIff)

theorem readIff_eq : readIff = Nat.zero := Eq.refl Nat.zero
