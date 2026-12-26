module

public import LeapRefinement.Host.Twin.Recovers.L010_0
public import LeapRefinement.Transfer.Twin.IdenticalEqual
public import LeapRefinement.Host.Accessors
import LeapRefinement.Transfer.Twin.ArtifactEncode
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfer for the exact comparison and the candidate search during artifact replay. -/

public section

-- Reads `decls` (guarded flat map) in shard `L000_4` used by `L008_2`.
derive_transfer_source Leap.Host.Transfer.storage.Map.get_base_decls_L000_4_replay_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get_base.i668714140.LeapRefinement.Host.Twin.Bodies.L000_4
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.get_decls_L000_4_replay_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Twin.Bodies.L000_4
  with "0"

derive_transfer_source Leap.Host.Transfer.declaration.identical.same_replay_type_src
  from Leap.Host.Twin.Body.Kernel.declaration.identical.same_replay_type
  with "0.0.0.0" "0.0.1.0" "0.0.2.0" "0.0.4.0" "0.0.5.0" "0.0.6.0" "0.1.0.0"

derive_transfer_source Leap.Host.Transfer.parse.views.Input.share_replayed_type_among_loop_src
  from Leap.Host.Twin.Body.Kernel.parse.views.Input.share_replayed_type_among_loop
  with "1.1.0" "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.4.0" "1.0.0.5.0" "1.0.0.6.0" "1.0.1.0.0"

derive_transfer_source Leap.Host.Transfer.parse.views.Input.share_replayed_type_among_src
  from Leap.Host.Twin.Body.Kernel.parse.views.Input.share_replayed_type_among
  with "0.1.0" "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.0.4.0" "0.0.0.5.0" "0.0.0.6.0" "0.0.1.0.0"

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Generated

namespace Leap.Host.Transfer

/-- A legal lookup of the copy bucket selects the same candidate slice as the source.
The first displaced theorem may instead compare against the original display key. -/
theorem parse.views.Input.share_replayed_type_src
    {self : parse.Input} {d : env.Decl} {display : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : env.Decl}
    (decls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (packed : FlatBaseOK PageRecordKind.PackedNode.record self.t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record self.t.scope.extra.base)
    (args : FlatBaseOK PageRecordKind.U32.record self.t.scope.level_args.base)
    (nats : FlatBaseOK PageRecordKind.ArcBigUint.record self.t.scope.nats.base)
    (strs : FlatBaseOK PageRecordKind.ArcString.record self.t.scope.strs.base)
    (bytes : FlatBaseOK PageRecordKind.ArcVecU8.record self.t.scope.byte_arrays.base)
    (levels : FlatBaseOK PageRecordKind.Univ.record self.t.u.levels.base)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.views.Input.share_replayed_type self d display).eval
      (Twin.Body.Kernel.parse.views.Input.share_replayed_type self d display).entry q = .ok (out, rest)) :
    parse.views.Input.share_replayed_type self d display = .ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.share_replayed_type.eq_body] at run
  unfold parse.views.Input.share_replayed_type
  obtain ⟨thm, isThm, run⟩ := body_bind_lift_ok run
  rw [isThm, bind_ok]
  by_cases ht : thm = true
  case neg =>
    replace run := (body_dite_neg ht).symm.trans run
    simp only [ht]
    exact (body_lift_ok run).1
  replace run := (body_dite_pos ht).symm.trans run
  simp only [ht, ↓reduceIte]
  by_cases hu : d.unsafe_ = true
  · replace run := (body_dite_pos hu).symm.trans run
    simp only [hu, ↓reduceIte]
    exact (body_lift_ok run).1
  replace run := (body_dite_neg hu).symm.trans run
  simp only [hu]
  by_cases hp : d.«partial» = true
  · replace run := (body_dite_pos hp).symm.trans run
    simp only [hp, ↓reduceIte]
    exact (body_lift_ok run).1
  replace run := (body_dite_neg hp).symm.trans run
  simp only [hp]
  obtain ⟨bucket, _, lookup, run⟩ := body_bind_ok run
  have found := Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 legal lookup
  obtain ⟨_, pre⟩ := body_prefix _ _ lookup
  have tail := allReplies_suffix (pre ▸ legal)
  rw [found, bind_ok]
  cases bucket with
  | none =>
    dsimp only at run ⊢
    by_cases different : (display != d.name) = true
    · replace run := (body_dite_pos different).symm.trans run
      simp only [different, ↓reduceIte]
      obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
      rw [slice, bind_ok]
      exact parse.views.Input.share_replayed_type_among_src decls packed extra args nats strs bytes levels tail run
    · replace run := (body_dite_neg different).symm.trans run
      simp only [different]
      exact (body_lift_ok run).1
  | some copies =>
    dsimp only at run ⊢
    obtain ⟨_, slice, run⟩ := body_bind_lift_ok run
    rw [slice, bind_ok]
    exact parse.views.Input.share_replayed_type_among_src decls packed extra args nats strs bytes levels tail run

end Leap.Host.Transfer
