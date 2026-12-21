module

public import LeapRefinement.Reader.SessionArtifactArena
public import LeapRefinement.Reader.SessionArtifactLifecycle

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-- A successful string name call preserves the artifact invariant and compact absence.
The names arena can grow, and the returned handle is bounded by its resulting length. -/
theorem parse_input_str_name_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {pre out : Std.U32} {part : Str}
    {bs niBs : List Nat} {snaps : SessionIndexRollback.SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.Input.str_name self pre part = .ok (out, self')) :
    SessionArtifactInv self' bs niBs snaps ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  unfold Kernel.parse.Input.str_name at h
  obtain ⟨⟨_, e⟩, henv, h⟩ := bind_eq_ok h
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  rcases hinv with ⟨hcore, hfn, hfk, hbn, hbk, hcopies, hintern, hidx⟩
  obtain ⟨⟨hcore', hn, hk, hcopies', hintern', hnone, _, _, hle⟩, hwr, hout⟩ :=
    env_str_name_declare_inv w64 hcore hcopies hintern henv
  exact ⟨⟨hcore', sessionArenaFlatOK_of_base_eq hfn hn, sessionArenaFlatOK_of_base_eq hfk hk,
    sessionArenaBackingWF_of_base_eq hbn hn, sessionArenaBackingWF_of_base_eq hbk hk,
    hcopies', hintern', hidx⟩, hnone, rfl, hwr, hle, hout⟩

/-- A successful numeric name call preserves the artifact invariant and compact absence.
The names arena can grow, and the returned handle is bounded by its resulting length. -/
theorem parse_input_num_name_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {pre out : Std.U32}
    {num : num_bigint.biguint.BigUint}
    {bs niBs : List Nat} {snaps : SessionIndexRollback.SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.Input.num_name self pre num = .ok (out, self')) :
    SessionArtifactInv self' bs niBs snaps ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  unfold Kernel.parse.Input.num_name at h
  obtain ⟨⟨_, e⟩, henv, h⟩ := bind_eq_ok h
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  rcases hinv with ⟨hcore, hfn, hfk, hbn, hbk, hcopies, hintern, hidx⟩
  obtain ⟨⟨hcore', hn, hk, hcopies', hintern', hnone, _, _, hle⟩, hwr, hout⟩ :=
    env_num_name_declare_inv w64 hcore hcopies hintern henv
  exact ⟨⟨hcore', sessionArenaFlatOK_of_base_eq hfn hn, sessionArenaFlatOK_of_base_eq hfk hk,
    sessionArenaBackingWF_of_base_eq hbn hn, sessionArenaBackingWF_of_base_eq hbk hk,
    hcopies', hintern', hidx⟩, hnone, rfl, hwr, hle, hout⟩

end LeapRefinement.Reader
