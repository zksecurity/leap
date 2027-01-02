module

import all Interface.Functions
public import Interface.Functions

/-! What an importer makes and exports about the functions of another module, whose bodies it sees through `import all`. -/

public section

namespace Interface

theorem allPairs_nil_right (p : α → β → Bool) (xs : List α) : allPairs p xs [] = true := by
  unfold allPairs; cases xs <;> rfl

theorem classify_succ (m : Nat) (xs : List Nat) : classify (m + 1) 0 xs = m := by
  unfold classify; rfl

theorem tries_failed (reason : String) : (Outcome.failed reason : Outcome α).tries = 1 := by
  induction reason with | _ => simp [Outcome.tries]

/-- Private, so that its `congr_simp` and what Lean notes of it are too. -/
private def second (xs : List α) (h : 1 < xs.length) : α := xs[1]

private theorem second_append (xs : List α) (h : 1 < (xs ++ []).length) :
    second (xs ++ []) h = second xs (by simpa using h) := by
  simp only [List.append_nil]

end Interface
