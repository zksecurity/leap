def rarefn (x : Nat) := x
@[simp] theorem only_simp (x : Nat) : rarefn x = x := rfl
theorem named_elsewhere (x : Nat) : rarefn x = id x := rfl
theorem goal : rarefn 3 = 3 := (named_elsewhere 3).trans (only_simp 3)
