import VLean
theorem A : True := by vlean_verify "several.vclaim"
theorem B : A = A := by vlean_verify "several-reversed.vclaim"
theorem on_both : True ∧ A = A := ⟨A, B⟩
