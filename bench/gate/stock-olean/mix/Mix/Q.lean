import Mix.Pos

/-! Refused, over the converted `Mix.Pos`: it mentions `ackA.match_1`, an auxiliary definition of `Mix.A`. Leap builds it. -/

theorem ackA_zero (n : Nat) : ackA 0 n = n + 1 := by simp [ackA]

def qf : Nat → Nat
  | 0 => 1
  | n + 1 => qf n + useScale n
