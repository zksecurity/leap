import Mix.A

/-! Refused: its compiled code calls `lenA._redArg`, which leap's compiler made in `Mix.A`. -/

def useLen (xs : List Nat) : Nat := lenA xs + 1
