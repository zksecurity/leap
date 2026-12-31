import VLean
/-! Claims of the theorems `A : True`, `B : A = A` and `C : pick = pick`, in this order and in the other. A certificate for `A`
cannot be made for a statement that uses `A`, nor one without `Classical.choice` for a statement that rests on it. -/
theorem A : True := trivial
noncomputable def pick : Nat := Classical.choice ⟨0⟩
succinct theorem a : True from "several.vclaim"
succinct theorem a' : True from "several-reversed.vclaim"
succinct theorem b : A = A from "several.vclaim"
succinct theorem b' : A = A from "several-reversed.vclaim"
succinct theorem c : pick = pick from "several.vclaim"
succinct theorem c' : pick = pick from "several-reversed.vclaim"
#print axioms b
#print axioms c
#print axioms c'
