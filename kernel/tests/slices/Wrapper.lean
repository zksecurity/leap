def inspectNat (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | n + 1 => n

def iterateInspect : Nat → Nat
  | 0 => 0
  | n + 1 => inspectNat (iterateInspect n)

/-- Unfolding the higher definition once suffices. Evaluating the match first forces the recursive call. -/
theorem recursiveWrapper : iterateInspect 1000000 = inspectNat (iterateInspect 999999) := rfl

def outerInspect (x : Nat) : Nat := inspectNat x

/-- The wrapper can force a native operation that ordinary unfolding never needs. -/
theorem cheapWrapper :
    outerInspect (outerInspect (Nat.pow 2 4294967296)) =
      inspectNat (outerInspect (Nat.pow 2 4294967296)) := rfl
