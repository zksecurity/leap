import Layered.Nbe.Physical.KnotDefs
import Layered.Nbe.Physical.KnotSrc
import Layered.Nbe.Physical.UnitLike
import Layered.Nbe.Physical.PartialRec

/-!
# Evaluator Knot Step Obligations for Dependent Unit-Like Types and Partial Recursor Eta-Iota

Proves the 12 `MBodySpec` step lemmas for the new evaluator mutual-block members,
consumed by `Knot.evaluator_knot_step`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Nbe.Physical

/-! ### 1. Dependent Unit-Like Types (8 Members) -/

theorem step.Engine_unit_like_fields_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnitLikeFieldsInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc
        (Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.unit_like_fields_inner_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unit_like_fields (fun x w mid h => (hcc Engine.unit_like_fields.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_unit_like_fields_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_unit_like_fields_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
    (F := fun arg => (Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc
      (Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_unit_like_fields_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x)
      (members Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnitLikeFieldsClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc
        (Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry) q
      (show In Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.unit_like_fields_closure_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_prop_type (fun x w mid h => (hcc Engine.is_prop_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like (fun x w mid h => (hcc Engine.is_unit_like.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unit_like_fields_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_unit_like_fields_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once W x w
  rw [member_eq% Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index] at run
  exact post_of.Engine_unit_like_fields_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
    (F := fun arg => (Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc
      (Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_unit_like_fields {W : World} {o : Option InputId}
    (x : In Engine.unit_like_fields.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.unit_like_fields.index x)
      (members Engine.unit_like_fields.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : UnitLikeFieldsSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.unit_like_fields.member arg).evalWith cc (Engine.unit_like_fields.member arg).entry) q
      (show In Engine.unit_like_fields.index from (a1, a2))) :=
    Layered.Nbe.Physical.unit_like_fields_stepP
      (fun q hq => of_post.Engine_unit_like_fields_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_unit_like_fields W x w
  rw [member_eq% Engine.unit_like_fields.index] at run
  exact post_of.Engine_unit_like_fields
    (F := fun arg => (Engine.unit_like_fields.member arg).evalWith cc (Engine.unit_like_fields.member arg).entry)
    hS run

theorem step.Engine_is_unit_like_core_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsUnitLikeCoreClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc
        (Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_unit_like_core_closure_stepP
      hpre
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like (fun x w mid h => (hcc Engine.is_unit_like.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_is_unit_like_core_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_is_unit_like_core_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
    (F := fun arg => (Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).evalWith cc
      (Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_is_unit_like_core_loop {W : World} {o : Option InputId}
    (x : In Engine.is_unit_like_core_loop.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.is_unit_like_core_loop.index x)
      (members Engine.is_unit_like_core_loop.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsUnitLikeCoreLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 => atCursor
      (fun arg => (Engine.is_unit_like_core_loop.member arg).evalWith cc (Engine.is_unit_like_core_loop.member arg).entry) q
      (show In Engine.is_unit_like_core_loop.index from
        (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
         a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40,
         a41, a42, a43, a44))) :=
    Layered.Nbe.Physical.is_unit_like_core_loop_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_unit_like_fields (fun x w mid h => (hcc Engine.unit_like_fields.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like_core_loop (fun x w mid h => (hcc Engine.is_unit_like_core_loop.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_is_unit_like_core_loop W x w
  rw [member_eq% Engine.is_unit_like_core_loop.index] at run
  exact post_of.Engine_is_unit_like_core_loop
    (F := fun arg => (Engine.is_unit_like_core_loop.member arg).evalWith cc (Engine.is_unit_like_core_loop.member arg).entry)
    hS run

theorem step.Engine_is_unit_like_core {W : World} {o : Option InputId}
    (x : In Engine.is_unit_like_core.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.is_unit_like_core.index x)
      (members Engine.is_unit_like_core.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsUnitLikeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_unit_like_core.member arg).evalWith cc (Engine.is_unit_like_core.member arg).entry) q
      (show In Engine.is_unit_like_core.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_unit_like_core_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_const_type (fun x w mid h => (hcc Engine.const_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like_core_loop (fun x w mid h => (hcc Engine.is_unit_like_core_loop.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like_core_closure_Insts_CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_is_unit_like_core W x w
  rw [member_eq% Engine.is_unit_like_core.index] at run
  exact post_of.Engine_is_unit_like_core
    (F := fun arg => (Engine.is_unit_like_core.member arg).evalWith cc (Engine.is_unit_like_core.member arg).entry)
    hS run

theorem step.Engine_is_unit_like_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x)
      (members Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsUnitLikeClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc
        (Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry) q
      (show In Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_unit_like_closure_stepP
      (fun q hq => of_post.Engine_is_unit_like_core (fun x w mid h => (hcc Engine.is_unit_like_core.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_is_unit_like_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once W x w
  rw [member_eq% Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index] at run
  exact post_of.Engine_is_unit_like_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
    (F := fun arg => (Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).evalWith cc
      (Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_is_unit_like {W : World} {o : Option InputId}
    (x : In Engine.is_unit_like.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.is_unit_like.index x)
      (members Engine.is_unit_like.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : IsUnitLikeSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.is_unit_like.member arg).evalWith cc (Engine.is_unit_like.member arg).entry) q
      (show In Engine.is_unit_like.index from (a1, a2))) :=
    Layered.Nbe.Physical.is_unit_like_stepP
      hpre
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_is_unit_like_closure_Insts_CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_is_unit_like W x w
  rw [member_eq% Engine.is_unit_like.index] at run
  exact post_of.Engine_is_unit_like
    (F := fun arg => (Engine.is_unit_like.member arg).evalWith cc (Engine.is_unit_like.member arg).entry)
    hS run

/-! ### 2. Partial Recursor Eta-Iota (4 Members) -/

theorem step.Engine_conv_partial_recursor_step_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index x)
      (members Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPartialRecStepInnerClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member arg).evalWith cc
        (Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member arg).entry) q
      (show In Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.conv_partial_recursor_step_inner_closure_stepP
      hpre
      (fun q hq => of_post.Engine_apply (fun x w mid h => (hcc Engine.apply.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_instantiate (fun x w mid h => (hcc Engine.instantiate.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_partial_recursor_step (fun x w mid h => (hcc Engine.conv_partial_recursor_step.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_conv_partial_recursor_step_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail_call_once W x w
  rw [member_eq% Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index] at run
  exact post_of.Engine_conv_partial_recursor_step_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail_call_once
    (F := fun arg => (Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member arg).evalWith cc
      (Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_conv_partial_recursor_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail_call_once
    {W : World} {o : Option InputId}
    (x : In Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index x)
      (members Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPartialRecStepClosureSpec W (fun a1 a2 => atCursor
      (fun arg => (Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member arg).evalWith cc
        (Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member arg).entry) q
      (show In Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index from (a1, a2))) :=
    Layered.Nbe.Physical.conv_partial_recursor_step_closure_stepP
      hpre
      (fun q hq => of_post.Engine_lam_domain (fun x w mid h => (hcc Engine.lam_domain.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_whnf (fun x w mid h => (hcc Engine.whnf.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_iota (fun x w mid h => (hcc Engine.iota.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv (fun x w mid h => (hcc Engine.conv.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_partial_recursor_step_closure_closure'_Insts_CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_conv_partial_recursor_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail_call_once W x w
  rw [member_eq% Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index] at run
  exact post_of.Engine_conv_partial_recursor_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail_call_once
    (F := fun arg => (Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member arg).evalWith cc
      (Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member arg).entry)
    hS run

theorem step.Engine_conv_partial_recursor_step {W : World} {o : Option InputId}
    (x : In Engine.conv_partial_recursor_step.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.conv_partial_recursor_step.index x)
      (members Engine.conv_partial_recursor_step.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvPartialRecStepSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 => atCursor
      (fun arg => (Engine.conv_partial_recursor_step.member arg).evalWith cc (Engine.conv_partial_recursor_step.member arg).entry) q
      (show In Engine.conv_partial_recursor_step.index from (a1, a2, a3, a4, a5, a6, a7, a8))) :=
    Layered.Nbe.Physical.conv_partial_recursor_step_stepP
      (fun q hq => of_post.Engine_conv_partial_recursor_step_closure_Insts_CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail_call_once
        (fun x w mid h => (hcc Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_conv_partial_recursor_step W x w
  rw [member_eq% Engine.conv_partial_recursor_step.index] at run
  exact post_of.Engine_conv_partial_recursor_step
    (F := fun arg => (Engine.conv_partial_recursor_step.member arg).evalWith cc (Engine.conv_partial_recursor_step.member arg).entry)
    hS run

theorem step.Engine_conv_partial_recursor {W : World} {o : Option InputId}
    (x : In Engine.conv_partial_recursor.index) :
    MBodySpec (memberSpec W pureClosures o)
      (memberSpec W pureClosures o Engine.conv_partial_recursor.index x)
      (members Engine.conv_partial_recursor.index x) := by
  intro cc hcc q w mid run
  have hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (hcc i x q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hleg => ?_⟩
  have hS : ConvTypesSpec W (fun a1 a2 a3 => atCursor
      (fun arg => (Engine.conv_partial_recursor.member arg).evalWith cc (Engine.conv_partial_recursor.member arg).entry) q
      (show In Engine.conv_partial_recursor.index from (a1, a2, a3))) :=
    Layered.Nbe.Physical.conv_partial_recursor_stepP
      hpre
      (by intros; exact KnotSrc.decl_src (by assumption) (by assumption) (by assumption))
      (by intros; exact KnotSrc.view_nonrec_structure_src (by assumption) (by assumption) (by assumption) (by assumption))
      (fun q hq => of_post.Engine_value_type (fun x w mid h => (hcc Engine.value_type.index x q w mid h).2 hq))
      (fun q hq => of_post.Engine_conv_partial_recursor_step (fun x w mid h => (hcc Engine.conv_partial_recursor_step.index x q w mid h).2 hq))
      q hleg
  change Post.Engine_conv_partial_recursor W x w
  rw [member_eq% Engine.conv_partial_recursor.index] at run
  exact post_of.Engine_conv_partial_recursor
    (F := fun arg => (Engine.conv_partial_recursor.member arg).evalWith cc (Engine.conv_partial_recursor.member arg).entry)
    hS run

end Layered.Nbe.Physical.Knot
