import LeapRefinement.Statement.BuildPremises
import LeapRefinement.Statement.Runs
import LeapRefinement.Statement.Soundness
import Layered.Stateful.KernelSound

/-!
# The kernel soundness theorem

For every build `b` compiled from the extracted kernel and run on a host that obeys the host premises:
- `b` has a run that accepts a well-typed definition and a run that refuses an ill-typed one
  (`AdmitsAcceptingAndRejectingRuns`);
- every transcript covered by `Runs b` is sound (`SoundTranscript`): everything accepted on an input is realized by a
  well-formed environment `E` that answers the transcript's inspections and queries as it says, and every
  dependency-closed part of it that uses only the standard axioms is realized by a well-formed, consistent
  environment `E'`, possibly different from `E`.

The public interface is `LeapRefinement.Statement.KernelAPI`, the build and standard-library premises
are in `LeapRefinement.Statement.BuildPremises`, the notions are in `LeapRefinement.Statement.Soundness`
and `LeapRefinement.Statement.Reading`, and `Runs` is in `LeapRefinement.Statement.Runs`, which states runs over the
well-behaved host model `LeapRefinement.Host.WellBehaved`. The proof is assembled in
`Layered.Stateful.KernelSound`.
-/

namespace Leap.Statement

/-- Main single-session soundness theorem: under `StdLibAndImagePremises b`, `Runs b` admits both
accepting and rejecting runs (`AdmitsAcceptingAndRejectingRuns`) and every transcript in `Runs b` is
sound (`SoundTranscript`). -/
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr :=
  Layered.Stateful.kernel_sound_assembled b host

/-- Consistency theorem: every transcript in `Runs b` is consistent (`ConsistentTranscript`). -/
theorem kernel_consistent (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr :=
  Layered.Stateful.kernel_consistent_assembled b

/-- For some valid handle interpretation, each fresh safe constant has typed readings in
its predecessor. The witnesses need not coincide with those of the soundness or consistency theorem. -/
theorem kernel_constant_prefix_typing (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, ValidHandleInterp tr ms ∧
        ∀ i, i ≤ tr.length → ∀ iid, ConstantPrefixTyping (settledDecls (tr.take i) ms iid) :=
  Layered.Stateful.kernel_constant_prefix_typing_assembled b

end Leap.Statement
