import Mix.Q

/-! Refused: it mentions `qf.match_1`, an auxiliary definition of `Mix.Q`, which leap built over a conversion. -/

theorem qf_zero : qf 0 = 1 := by simp [qf]
