def f (x : Nat) : Nat :=
  match x with
  | 0 => 0
  | n + 1 =>
    let _ := @Lean.Grind.nestedProof (n = n) rfl
    let _ : n + 2 = 2 + n := Nat.add_comm n 2
    f n

/-- info: f._proof_1 (n : Nat) : n + 2 = 2 + n -/
#guard_msgs in
#check f._proof_1
