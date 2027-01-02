/-! A tactic that repeats a step on a goal that grows with each one reaches the heartbeat limit, as the work it does on the goal counts. -/
/-- maximum number of heartbeats (20000) has been reached -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
theorem h_mod {o : Nat} (ho : o < 8) {x0 x1 x2 x3 x4 x5 x6 x7 : Nat} :
    (x0 + x1 * 256 + x2 * 256 ^ 2 + x3 * 256 ^ 3 + x4 * 256 ^ 4 + x5 * 256 ^ 5 + x6 * 256 ^ 6 + x7 * 256 ^ 7) %
      2^o = x0 % 2^o := by
  repeat rw [Nat.add_mod]
