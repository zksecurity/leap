import Mix.Q

/-! Taken: it mentions `qf.match_1`, an auxiliary definition of `Mix.Q`, which is stock's, also when leap built `Mix.Q`
over a conversion. -/

theorem qf_zero : qf 0 = 1 := by simp [qf]
