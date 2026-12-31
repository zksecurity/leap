import VLean
/-! Theorems about `VLean.sound` that no claim proves are theorems like others. -/
theorem same : @VLean.sound = @VLean.sound := Eq.refl @VLean.sound
theorem same_by : @VLean.sound = @VLean.sound := by rfl
#print axioms same
#print axioms same_by
/-! Nor is a proof from evidence that somebody assumes a claim's. -/
axiom assumed : VLean.Accepted "T" "no claim" (1 = 1)
theorem from_evidence : 1 = 1 := VLean.sound "T" "no claim" (1 = 1) (id assumed)
#print axioms from_evidence
