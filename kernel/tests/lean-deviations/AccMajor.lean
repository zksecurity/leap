def accThree : Acc (fun (_ _ : Nat) => False) 3 := Acc.intro 3 (fun _ h => h.elim)
noncomputable def val : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) accThree
theorem viaKernel : val = 3 := by decide +kernel
