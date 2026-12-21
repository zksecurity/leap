def inspectNat (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | n + 1 => n

def iterateInspect : Nat → Nat
  | 0 => 0
  | n + 1 => inspectNat (iterateInspect n)

/-- Unfolding the higher definition once suffices. Evaluating the match first forces the recursive call. -/
theorem recursiveWrapper : iterateInspect 1000000 = inspectNat (iterateInspect 999999) := rfl
