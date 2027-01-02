import Base

/-! Taken: its compiled code calls a helper that the compiler made in `Base`, `List.mapM.loop._at_.wrapAllB.spec_0`. -/

def wrapB (xs : List Nat) : Option (List Nat) := xs.mapM some
