import LeapRefinement.Statement.NonVacuous
import Layered.Session.OffMode
import Layered.Stateful.PureSim

/-!
# The session soundness assembly

`kernel_sound_assembled` composes `non_vacuous_of_host` (`Statement/NonVacuous.lean`), Layer (B)
`Run.ordinarySteps` (`Session/OffMode.lean`), and Layer (A) `pure_kernel_sound`
(`Layered.Stateful.PureSim`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement

/-- End-to-end M5 assembly: combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`),
`Run.ordinarySteps` (`Session/OffMode.lean`), and `pure_kernel_sound`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_sound`. -/
theorem kernel_sound_assembled (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr := by
  refine ⟨non_vacuous_of_host host, ?_⟩
  rintro tr ⟨H, hH, r, -, hc, covered, rfl⟩
  exact pure_kernel_sound (r.ordinarySteps hH hc covered)

/-- Composes `Run.ordinarySteps` (`Session/OffMode.lean`) and `pure_kernel_consistent`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_consistent`. -/
theorem kernel_consistent_assembled (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr := by
  rintro tr ⟨H, hH, r, -, hc, covered, rfl⟩
  exact pure_kernel_consistent (r.ordinarySteps hH hc covered)

end Layered.Stateful
