import Mix.Pos

/-! Taken, over the converted `Mix.Pos`: it mentions `ackA.match_1`, an auxiliary definition of `Mix.A`, which is stock's.
Refused when the gate reads stock's as another (`LEAP_TEST_STOCK_AUX_OTHER`). -/

theorem ackA_zero (n : Nat) : ackA 0 n = n + 1 := by simp [ackA]

def qf : Nat → Nat
  | 0 => 1
  | n + 1 => qf n + useScale n
