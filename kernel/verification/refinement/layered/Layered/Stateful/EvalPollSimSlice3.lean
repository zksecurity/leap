import Layered.Stateful.EvalPollSimSolver
import LeapRefinement.Host.Twin.Reads.L015_0
import LeapRefinement.Host.ReadsCores

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim.Mutual

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF

private theorem continueRead {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β}
    (h : x = Result.ok a) (k : f a = Result.ok y) : Std.bind x f = Result.ok y := by
  rw [h, bind_ok, k]

variable {own : Option InputId} {q rest : Cursor pureSignature}

/-- Skip the parameter binders, preserving the original engine fields across every recursive call. -/
private theorem replayLargeLoop0 (tok : limits.CancelToken) {en : nbe.Engine}
    {it : core.ops.range.Range Usize} {ty : U32} {r : Sum U32 Unit}
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let b :=
             Twin.Body.Kernel.nbe.Engine.large_elimination_loop0 en it en.t en.s en.params en.locals
               en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known
               en.config en.string_expansion_supported en.eager en.native en.wide_inference
               en.wide_remaining en.wanted en.d en.depth en.depth_limit en.budget en.admission en.in_whnf
               en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps
               en.region_subst_keys en.closures en.spine_search en.retry en.probe en.aborted en.failure ty
           b.eval b.entry q = Result.ok (r, rest)) :
    let e := withToken tok en
    nbe.Engine.large_elimination_loop0 e it e.t e.s e.params e.locals e.local_binders e.local_infer
          e.local_eval e.local_values e.scope e.unsafe_ e.known e.config
          e.string_expansion_supported e.eager e.native e.wide_inference e.wide_remaining e.wanted
          e.d e.depth e.depth_limit e.budget e.admission e.in_whnf e.first_trial_env e.trial_evals
          e.region_at e.region e.dropped_whnf_fps e.region_subst_keys e.closures e.spine_search
          e.retry e.probe e.aborted e.failure ty = Result.ok r := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.large_elimination_loop0.eq_body] at run
  let e := withToken tok en
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p (start : Cursor pureSignature) (out : Sum U32 Unit) _ =>
      ∀ (it : core.ops.range.Range Usize) (ty : U32), p =
          (en, it, en.t, en.s, en.params, en.locals, en.local_binders, en.local_infer, en.local_eval,
            en.local_values, en.scope, en.unsafe_, en.known, en.config,
            en.string_expansion_supported, en.eager, en.native, en.wide_inference,
            en.wide_remaining, en.wanted, en.d, en.depth, en.depth_limit, en.budget, en.admission,
            en.in_whnf, en.first_trial_env, en.trial_evals, en.region_at, en.region,
            en.dropped_whnf_fps, en.region_subst_keys, en.closures, en.spine_search, en.retry,
            en.probe, en.aborted, en.failure, ty) →
        AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.large_elimination_loop0 e it e.t e.s e.params e.locals e.local_binders e.local_infer
          e.local_eval e.local_values e.scope e.unsafe_ e.known e.config
          e.string_expansion_supported e.eager e.native e.wide_inference e.wide_remaining e.wanted
          e.d e.depth e.depth_limit e.budget e.admission e.in_whnf e.first_trial_env e.trial_evals
          e.region_at e.region e.dropped_whnf_fps e.region_subst_keys e.closures e.spine_search
          e.retry e.probe e.aborted e.failure ty = Result.ok out)
    _ ?_ () _ q r rest run it ty rfl legal
  intro _ p cc ih start out finish step it ty hp hq
  subst p
  dsimp only at step
  rw [Kernel.nbe.Engine.large_elimination_loop0.eq_def]
  obtain ⟨⟨idx, next⟩, hnext, step⟩ := bind_lift_ok step
  rw [hnext, bind_ok]
  cases idx
  · exact (MBody.evalWith_lift_ok step).1
  dsimp only at step ⊢
  obtain ⟨v, hv, step⟩ := bind_lift_ok step
  unfold Kernel.nbe.Engine.view at hv
  cases Result.ok_injective hv
  obtain ⟨node, mid, read, tail⟩ := bind_body_ok step
  have hn := nbe.View.view_node_src wf.packed wf.extra hq read
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  refine continueRead rfl ?_
  refine continueRead hn ?_
  cases node with
  | Pi _ body =>
    exact ih () _ mid out finish (MBody.evalWith_call_ok tail) next body rfl
      (allReplies_suffix (pre ▸ hq))
  | _ => exact (MBody.evalWith_lift_ok tail).1

/-- Follow the motive telescope to its result type on the legal suffix of the reply stream. -/
private theorem replayLargeLoop1 (tok : limits.CancelToken) {en : nbe.Engine}
    {ty : U32} {r : U32}
    (wf : TermStoreWF en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let b :=
             Twin.Body.Kernel.nbe.Engine.large_elimination_loop1 en en.t en.s en.params en.locals
               en.local_binders en.local_infer en.local_eval en.local_values en.scope en.unsafe_ en.known
               en.config en.string_expansion_supported en.eager en.native en.wide_inference
               en.wide_remaining en.wanted en.d en.depth en.depth_limit en.budget en.admission en.in_whnf
               en.first_trial_env en.trial_evals en.region_at en.region en.dropped_whnf_fps
               en.region_subst_keys en.closures en.spine_search en.retry en.probe en.aborted en.failure ty
           b.eval b.entry q = Result.ok (r, rest)) :
    let e := withToken tok en
    nbe.Engine.large_elimination_loop1 e e.t e.s e.params e.locals e.local_binders e.local_infer
          e.local_eval e.local_values e.scope e.unsafe_ e.known e.config
          e.string_expansion_supported e.eager e.native e.wide_inference e.wide_remaining e.wanted
          e.d e.depth e.depth_limit e.budget e.admission e.in_whnf e.first_trial_env e.trial_evals
          e.region_at e.region e.dropped_whnf_fps e.region_subst_keys e.closures e.spine_search
          e.retry e.probe e.aborted e.failure ty = Result.ok r := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.large_elimination_loop1.eq_body] at run
  let e := withToken tok en
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p (start : Cursor pureSignature) (out : U32) _ =>
      ∀ (ty : U32), p =
          (en, en.t, en.s, en.params, en.locals, en.local_binders, en.local_infer, en.local_eval,
            en.local_values, en.scope, en.unsafe_, en.known, en.config,
            en.string_expansion_supported, en.eager, en.native, en.wide_inference,
            en.wide_remaining, en.wanted, en.d, en.depth, en.depth_limit, en.budget, en.admission,
            en.in_whnf, en.first_trial_env, en.trial_evals, en.region_at, en.region,
            en.dropped_whnf_fps, en.region_subst_keys, en.closures, en.spine_search, en.retry,
            en.probe, en.aborted, en.failure, ty) →
        AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.large_elimination_loop1 e e.t e.s e.params e.locals e.local_binders e.local_infer
          e.local_eval e.local_values e.scope e.unsafe_ e.known e.config
          e.string_expansion_supported e.eager e.native e.wide_inference e.wide_remaining e.wanted
          e.d e.depth e.depth_limit e.budget e.admission e.in_whnf e.first_trial_env e.trial_evals
          e.region_at e.region e.dropped_whnf_fps e.region_subst_keys e.closures e.spine_search
          e.retry e.probe e.aborted e.failure ty = Result.ok out)
    _ ?_ () _ q r rest run ty rfl legal
  intro _ p cc ih start out finish step ty hp hq
  subst p
  dsimp only at step
  rw [Kernel.nbe.Engine.large_elimination_loop1.eq_def]
  obtain ⟨v, hv, step⟩ := bind_lift_ok step
  unfold Kernel.nbe.Engine.view at hv
  cases Result.ok_injective hv
  obtain ⟨node, mid, read, tail⟩ := bind_body_ok step
  have hn := nbe.View.view_node_src wf.packed wf.extra hq read
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  refine continueRead rfl ?_
  refine continueRead hn ?_
  cases node with
  | Pi _ body =>
    exact ih () _ mid out finish (MBody.evalWith_call_ok tail) body rfl
      (allReplies_suffix (pre ▸ hq))
  | _ => exact (MBody.evalWith_lift_ok tail).1

/-- The two telescope walks only consult nodes in the immutable term store.
Changing the engine's cancellation token preserves every read. -/
theorem nbe.Engine.large_elimination.ext_sim
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    (hst : StaticTransferWF t₀ env₀) (tok : limits.CancelToken)
    {en : nbe.Engine} {ty : U32} {params : Usize} {r : Bool}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (_ : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.large_elimination en ty params).eval
      (Twin.Body.Kernel.nbe.Engine.large_elimination en ty params).entry q = Result.ok (r, rest)) :
    nbe.Engine.large_elimination (HasWithToken.setTok tok en) ty params = Result.ok r ∧
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  refine ⟨?_, trivial⟩
  have wf := (evalTransferWF_of_teuc hst he).storeWF
  rw [Twin.Body.Kernel.nbe.Engine.large_elimination.eq_body] at run
  change nbe.Engine.large_elimination (withToken tok en) ty params = _
  unfold Kernel.nbe.Engine.large_elimination
  obtain ⟨sum, _, skip, run⟩ := body_bind_ok run
  have hs := replayLargeLoop0 tok wf legal skip
  obtain ⟨_, pre⟩ := body_prefix _ _ skip
  have l1 := allReplies_suffix (pre ▸ legal)
  dsimp only at hs
  rw [hs, bind_ok]
  cases sum with
  | inr => exact (body_lift_ok run).1
  | inl ty =>
    obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
    unfold Kernel.nbe.Engine.view at hv
    cases Result.ok_injective hv
    obtain ⟨node, _, read, run⟩ := body_bind_ok run
    have hn := nbe.View.view_node_src wf.packed wf.extra l1 read
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    have l2 := allReplies_suffix (pre ▸ l1)
    refine continueRead rfl ?_
    refine continueRead hn ?_
    cases node with
    | Pi motive _ =>
      obtain ⟨m, _, walk, run⟩ := body_bind_ok run
      have hm := replayLargeLoop1 tok wf l2 walk
      obtain ⟨_, pre⟩ := body_prefix _ _ walk
      have l3 := allReplies_suffix (pre ▸ l2)
      dsimp only at hm
      refine continueRead hm ?_
      obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
      unfold Kernel.nbe.Engine.view at hv
      cases Result.ok_injective hv
      obtain ⟨last, _, read, run⟩ := body_bind_ok run
      have hl := nbe.View.view_node_src wf.packed wf.extra l3 read
      refine continueRead rfl ?_
      refine continueRead hl ?_
      exact (body_lift_ok run).1
    | _ => exact (body_lift_ok run).1

end Layered.Stateful.EvalPollSim.Mutual

namespace Layered.Stateful.EvalPollSim.L014

derive_l014_step Engine.eval_app_loop3_loop0
derive_l014_step Engine.eval_app_loop2
derive_l014_step Engine.eval_app_loop0
derive_l014_step Engine.eval_app_loop1
derive_l014_step reduction.Engine.scoped_eval
derive_l014_step reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
derive_l014_step Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
derive_l014_step Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
derive_l014_step Engine.same_family_instance
derive_l014_step Engine.same_family_instance_loop
derive_l014_step Engine.major_premise
derive_l014_step Engine.major_premise_loop
split_l014_step Engine.iota 8
split_l014_step Engine.iota 8
split_l014_step Engine.iota 8
split_l014_step Engine.iota 8
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 16 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 24 including_lifts
split_l014_step Engine.iota 48 including_lifts
split_l014_step Engine.iota 48 including_lifts
split_l014_step Engine.iota 48 including_lifts
split_l014_step Engine.iota 48 including_lifts
derive_l014_step Engine.iota
derive_l014_step Engine.constructor_of_family
derive_l014_step Engine.constructor_of_family_loop
split_l014_step Engine.structure_eta 8
split_l014_step Engine.structure_eta 8
split_l014_step Engine.structure_eta 8
split_l014_step Engine.structure_eta 8
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
split_l014_step Engine.structure_eta 16 including_lifts
derive_l014_step Engine.structure_eta
derive_l014_step Engine.structure_eta_loop
derive_l014_step Engine.proof_only_structure
derive_l014_step Engine.proof_only_structure_loop
derive_l014_step Engine.fields_are_proofs
derive_l014_step Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
derive_l014_step Engine.k_constructor
derive_l014_step Engine.unfold
derive_l014_step Engine.unfold_body
derive_l014_step Engine.apply_spine
derive_l014_step Engine.definition
split_l014_step Engine.native_arithmetic 8
split_l014_step Engine.native_arithmetic 8
split_l014_step Engine.native_arithmetic 8
split_l014_step Engine.native_arithmetic 8
split_l014_step Engine.native_arithmetic 16 including_lifts
split_l014_step Engine.native_arithmetic 16 including_lifts
split_l014_step Engine.native_arithmetic 16 including_lifts
split_l014_step Engine.native_arithmetic 16 including_lifts
split_l014_step Engine.native_arithmetic 16 including_lifts
split_l014_step Engine.native_arithmetic 16 including_lifts
derive_l014_step Engine.native_arithmetic
derive_l014_step Engine.native_operands
derive_l014_step Engine.increment_operand
split_l014_step Engine.increment_operand_loop 8
split_l014_step Engine.increment_operand_loop 8
split_l014_step Engine.increment_operand_loop 8
split_l014_step Engine.increment_operand_loop 8
split_l014_step Engine.increment_operand_loop 8
derive_l014_step Engine.increment_operand_loop
derive_l014_step Engine.nat_from_whnf
split_l014_step Engine.nat_from_whnf_loop0 8
derive_l014_step Engine.nat_from_whnf_loop0
derive_l014_step Engine.as_nat

end Layered.Stateful.EvalPollSim.L014

namespace Layered.Stateful.EvalPollSim.Eta
open Leap.Refinement.Fixpoint Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Aeneas Aeneas.Std Result Kernel
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence

-- Keep the worker and cancellation proofs on the same generated continuations.
open Lean Meta in
private def selectPart (body : Expr) (path : List (Name × Nat)) : MetaM Expr := do
  let rec select (e : Expr) (steps : List (Name × Nat)) : MetaM Expr := do
    lambdaTelescope e fun xs body => do
      let body := body.consumeMData
      let pair :: steps := steps | return (← mkLambdaFVars xs body)
      unless body.isAppOf pair.1 do throwError "expected {pair.1}, got {body.getAppFn}"
      let part ← select (body.getAppArgs[body.getAppNumArgs - 1 - pair.2]!) steps
      mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part
  select body path

open Lean Meta Elab Term in
local elab "eta_guard_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.structure_eta.member).value? | throwError "missing eta body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let left := (``Sum.casesOn, 1)
  let success := (``core.result.Result.casesOn, 1)
  let neutral := (``nbe.Val.casesOn, 7)
  let no := (``dite, 0)
  let typed := [step, step, neutral, step, step, (``dite, 1), step, step, left]
  let induct := typed ++ [step, success, step, step, neutral, (``nbe.Head.casesOn, 0), no, step,
    success, step, success, (``env.Kind.casesOn, 3)]
  let ctor := induct ++ [step, left, step, step, left, step, step, success, (``env.Kind.casesOn, 2)]
  match phase.getId with
  | `typed => selectPart e typed
  | `induct => selectPart e induct
  | `ctor => selectPart e ctor
  | `test => selectPart e (ctor ++ [step, step, step, no, start])
  | `finish => selectPart e (ctor ++ [step, step, step, no, step, left])
  | `fields => selectPart e (induct ++ [step, left, start])
  | `gate => selectPart e (induct ++ [step, left, step, start])
  | `guard => selectPart e (ctor ++ [step, step, step, no, start, (``dite, 1), (``dite, 1), start])
  | _ => throwError "unknown eta phase"

noncomputable def etaTyped := eta_guard_part typed
noncomputable def etaInduct := eta_guard_part induct
noncomputable def etaCtor := eta_guard_part ctor
noncomputable def etaTest := eta_guard_part test
noncomputable def etaFinish := eta_guard_part finish
noncomputable def etaFields := eta_guard_part fields
noncomputable def etaGate := eta_guard_part gate
noncomputable def etaGuard := eta_guard_part guard

variable {cc : (i : Fin 154) → reduction.Engine.scoped_whnf.In i →
    Core pureSignature (reduction.Engine.scoped_whnf.Out i)}
  {q rest : Cursor pureSignature}

def QuietPrefix (q rest : Cursor pureSignature) : Prop :=
  ∃ pre, q = pre ++ rest ∧ ∀ r ∈ pre, r.site ≠ PureSite.cancelPoll

private theorem quietRefl : QuietPrefix q q := ⟨[], rfl, by simp⟩

private theorem quietStep {α : Type} {body : Body pureSignature α} {out : α} {mid : Cursor pureSignature}
    (read : body.eval body.entry q = Result.ok (out, mid))
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (tail : QuietPrefix mid rest) : QuietPrefix q rest := by
  obtain ⟨u, rfl, hu⟩ := quiet.eval_consumed read
  obtain ⟨v, rfl, hv⟩ := tail
  exact ⟨u ++ v, (List.append_assoc ..).symm, fun r hr => (List.mem_append.mp hr).elim (hu r) (hv r)⟩

theorem fields_quiet (ls : nbe.List) (prop : Bool) (d : env.Decl) (result : U32)
    (en : nbe.Engine) {out : Bool}
    (run : (etaFields ls prop d result en).evalWith cc (etaFields ls prop d result en).entry q =
      Result.ok (out, rest)) : QuietPrefix q rest := by
  unfold etaFields at run
  by_cases p : prop = true
  · obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos p).symm.trans run)
    exact quietRefl
  obtain ⟨positive, _, read, run⟩ := bind_body_ok ((evalWith_dite_neg p).symm.trans run)
  refine quietStep read (by reads_within) ?_
  by_cases pos : positive = true
  · obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos pos).symm.trans run)
    exact quietRefl
  obtain ⟨_, _, check, run⟩ := bind_body_ok ((evalWith_dite_neg pos).symm.trans run)
  obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok run
  exact quietStep check (by reads_within) quietRefl

theorem gate_post (x : reduction.Engine.scoped_whnf.In Engine.structure_eta.index) (prop : Bool) (en : nbe.Engine)
    (fields : Bool) {out}
    (run : (etaGate x prop en fields).evalWith cc (etaGate x prop en fields).entry q =
      Result.ok (out, rest)) :
    QuietPrefix q rest ∧ (out = .inr (.Ok x.2.2.1, en) ∨
      out = .inr (.Ok x.2.2.1, { en with s := { en.s with proof_eta := .Skipped } }) ∨
      out = .inl (en.s, en.known)) := by
  unfold etaGate at run
  by_cases check : fields = true
  case neg =>
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
    exact ⟨quietRefl, .inr (.inr (Result.ok_injective eq).symm)⟩
  obtain ⟨gate, hg, run⟩ := bind_lift_ok ((evalWith_dite_pos check).symm.trans run)
  have hgPost : gate = .inl en.known ∨ gate = .inr (en.s, en.known) := by
    by_cases p : prop = true
    · rw [ite_eq_left p] at hg
      obtain ⟨b, _, hg⟩ := bind_eq_ok hg
      cases b
      · exact .inr (Result.ok_injective hg).symm
      · exact .inl (Result.ok_injective hg).symm
    · rw [ite_eq_right p] at hg
      exact .inl (Result.ok_injective hg).symm
  rcases hgPost with rfl | rfl
  · obtain ⟨large, _, read, run⟩ := bind_body_ok run
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    refine ⟨quietStep read (by reads_within) quietRefl, ?_⟩
    by_cases big : large = true
    · rw [ite_eq_left big] at eq
      obtain ⟨mark, _, eq⟩ := bind_eq_ok eq
      cases mark
      · exact .inr (.inr (Result.ok_injective eq).symm)
      · exact .inr (.inl (Result.ok_injective eq).symm)
    · rw [ite_eq_right big] at eq
      exact .inl (Result.ok_injective eq).symm
  · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨quietRefl, .inr (.inr (Result.ok_injective eq).symm)⟩

theorem guard_post (x : reduction.Engine.scoped_whnf.In Engine.structure_eta.index) (prop : Bool) (result : U32)
    (d : env.Decl) (en : nbe.Engine) (fields : Usize) {out}
    (run : (etaGuard x prop result (.Ok d, en) fields).evalWith cc
      (etaGuard x prop result (.Ok d, en) fields).entry q = Result.ok (out, rest)) :
    QuietPrefix q rest ∧ (out = .inr (.Ok x.2.2.1, en) ∨ out = .inl en.known) := by
  unfold etaGuard at run
  by_cases p : prop = true
  case neg =>
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg p).symm.trans run)
    exact ⟨quietRefl, .inr (Result.ok_injective eq).symm⟩
  obtain ⟨isAnd, _, run⟩ := bind_lift_ok ((evalWith_dite_pos p).symm.trans run)
  obtain ⟨test, mid, ht, run⟩ := MBody.evalWith_bind_ok run
  have post : QuietPrefix q mid ∧ (test = .inr (.Ok x.2.2.1, en) ∨ test = .inl ()) := by
    by_cases conj : isAnd = true
    · obtain ⟨_, _, read, ht⟩ := bind_body_ok ((evalWith_dite_pos conj).symm.trans ht)
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ht
      refine ⟨quietStep read (by reads_within) quietRefl, ?_⟩
      split at eq
      · split at eq
        · exact .inl (Result.ok_injective eq).symm
        · exact .inr (Result.ok_injective eq).symm
      · exact .inl (Result.ok_injective eq).symm
    · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg conj).symm.trans ht)
      exact ⟨quietRefl, .inr (Result.ok_injective eq).symm⟩
  obtain ⟨quiet, rfl | rfl⟩ := post
  · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨quiet, .inl (Result.ok_injective eq).symm⟩
  · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    exact ⟨quiet, .inr (Result.ok_injective eq).symm⟩

end Layered.Stateful.EvalPollSim.Eta
