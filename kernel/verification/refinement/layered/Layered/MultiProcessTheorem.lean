import LeapRefinement.Statement.BuildPremises
import LeapRefinement.Statement.MultiProcessSoundness
import Layered.Stateful.DagSim

/-!
# The multi-process kernel soundness theorem

For every build `b` compiled from the extracted kernel and run under the standard-library and image
premises:
- single-session runs of `b` admit both an accepting and a rejecting run
  (`AdmitsAcceptingAndRejectingRuns`);
- every acyclic wired family `F` covered by `FamilyRuns b W` either exhibits a BLAKE3
  collision between two distinct committed module sections (`HasBlake3Collision`) or admits a
  family-wide handle interpretation and per-import renamings under which every process transcript
  is sound (`SoundProcessTranscript`).

The public interface is in `LeapRefinement.Statement.MultiProcessAPI`, the concurrent host in
`LeapRefinement.Statement.MultiProcessHost`, and the soundness notions in
`LeapRefinement.Statement.MultiProcessSoundness`. The proof is assembled in
`Layered.Stateful.DagSim`.
-/

namespace Leap.Statement.MultiProcess

/-- Main multi-process soundness theorem: under `StdLibAndImagePremises b`,
`KernelSoundConclusion b` holds. -/
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    KernelSoundConclusion b :=
  Layered.Stateful.kernel_sound_multi_process_assembled b host

/-- Multi-process consistency theorem: under `StdLibAndImagePremises b`, every family covered by `FamilyRuns b W` is
consistent (`ConsistentFamily`). -/
theorem kernel_consistent (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      FamilyRuns b W → ConsistentFamily F W :=
  Layered.Stateful.kernel_consistent_multi_process_assembled b host

/-- For each covered family, some valid interpretation and import renamings give each fresh safe constant
typed readings in its predecessor, subject to the collision alternative. The witnesses
need not coincide with those of the soundness or consistency theorem. -/
theorem kernel_constant_prefix_typing (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      FamilyRuns b W →
      HasBlake3Collision F ∨
      ∃ (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming),
        ValidFamilyInterp F W ms ∧
        ∀ (k : Nat) (tr : Transcript), F[k]? = some tr →
          ∀ i, i ≤ tr.length → ∀ iid, ConstantPrefixTyping (settledDecls F W ms importRen k i iid) :=
  Layered.Stateful.kernel_constant_prefix_typing_multi_process_assembled b host

end Leap.Statement.MultiProcess
