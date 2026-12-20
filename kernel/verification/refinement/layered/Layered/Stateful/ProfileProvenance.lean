import LeapRefinement.Statement.ProfileHistoryFacts
import LeapRefinement.Statement.MultiProcessAPI

/-! A successful reuse and its publisher see the same tag. The source induction hypothesis
is needed at the prefix before publication, never at the next event's rank. -/

namespace Layered.Stateful

open Aeneas.Std Leap.Statement Leap.Statement.MultiProcess

namespace ProfileProvenance

variable {P : Type} (history : MultiProcess.Transcript → Nat → ProfileHistory P)
    (decode : List UInt8 → Option P)
    {F : List MultiProcess.Transcript} (W : ArtifactProvenance F)
    {k i : Nat} {tr : MultiProcess.Transcript}

/-- An accepted section identifies the committing input's historical profile. The two
local tag checks concern the bytes themselves, including for a section with no rows. -/
theorem import_source {iid : InputId} {arg : AbiModuleArg} {bytes : List UInt8}
    {hash : Model.Digest} {prov : Model.Provenance}
    (hk : F[k]? = some tr)
    (he : tr[i]? = some (⟨.importModuleArtifact iid arg bytes hash, .Ok prov⟩ : MultiProcess.Event))
    {p : P} (hr : (history tr i).input iid = some p) (hread : decode bytes = some p)
    (hw : ∀ (t : Model.EventPos) (src : MultiProcess.Transcript) (j : InputId)
      (cp : ModuleTokenId) (a : AbiModuleArg) (v : Model.Provenance),
      W.rank t < W.rank ⟨k, i⟩ → F[t.run]? = some src →
      src[t.step]? = some (⟨.commitModuleArtifact j cp a v, .Ok (bytes, hash)⟩ : MultiProcess.Event) →
      decode bytes = (history src t.step).input j) :
    ∃ (t : Model.EventPos) (src : MultiProcess.Transcript) (j : InputId)
      (cp : ModuleTokenId) (a : AbiModuleArg) (v : Model.Provenance),
      W.importSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some src ∧
      src[t.step]? = some (⟨.commitModuleArtifact j cp a v, .Ok (bytes, hash)⟩ : MultiProcess.Event) ∧
      (history src t.step).input j = (history tr i).input iid := by
  obtain ⟨t, src, j, cp, a, v, ht, hs, hc⟩ := W.importMatch k i tr iid arg bytes hash prov hk he
  have hwritten := hw t src j cp a v (W.acyclic _ _ (.inl ht)) hs hc
  exact ⟨t, src, j, cp, a, v, ht, hs, hc, hwritten.symm.trans (hread.trans hr.symm)⟩

/-- Both mapped loaders use the profile at their fresh result. The matched writer is a
relied-on snapshot write, so the existing staging guarantee applies to that exact write. -/
theorem load_source {iid : InputId} {ev : MultiProcess.Event} {bytes : List UInt8}
    {secs : List (U32 × Model.Digest)} {tc : Model.Digest} {th : NonZeroUsize}
    (hk : F[k]? = some tr) (he : tr[i]? = some ev)
    (hl : ev = ⟨.loadBootstrapMapped bytes secs tc th, .Ok iid⟩ ∨
      ev = ⟨.loadBootstrapMappedRoot bytes secs tc th, .Ok iid⟩)
    {p : P} (hr : (history tr (i + 1)).input iid = some p) (hread : decode bytes = some p)
    (hw : ∀ (t : Model.EventPos) (src : MultiProcess.Transcript) (j : InputId)
      (path : String) (ss : List (U32 × Model.Digest)) (toolchain : Model.Digest),
      W.rank t < W.rank ⟨k, i⟩ → UsedSnapshotWrite W t.run t.step → F[t.run]? = some src →
      src[t.step]? = some (⟨.writeBootstrap j path ss toolchain, .Ok bytes⟩ : MultiProcess.Event) →
      decode bytes = (history src t.step).input j) :
    ∃ (t : Model.EventPos) (src : MultiProcess.Transcript) (j : InputId)
      (path : String) (ss : List (U32 × Model.Digest)) (toolchain : Model.Digest),
      W.snapshotSrc ⟨k, i⟩ = some t ∧ F[t.run]? = some src ∧
      src[t.step]? = some (⟨.writeBootstrap j path ss toolchain, .Ok bytes⟩ : MultiProcess.Event) ∧
      (history src t.step).input j = (history tr (i + 1)).input iid := by
  obtain ⟨t, src, j, path, ss, toolchain, ht, hs, hc⟩ :=
    W.snapshotMatch k i tr ev bytes secs tc th iid hk he hl
  have hload : ev.IsOkLoad := by rcases hl with rfl | rfl <;> trivial
  have used : UsedSnapshotWrite W t.run t.step := ⟨⟨k, i⟩, tr, ev, ht, hk, he, hload⟩
  have hwritten := hw t src j path ss toolchain (W.acyclic _ _ (.inr ht)) used hs hc
  exact ⟨t, src, j, path, ss, toolchain, ht, hs, hc, hwritten.symm.trans (hread.trans hr.symm)⟩

end ProfileProvenance
end Layered.Stateful
