import Layered.Nbe.Physical.GateCheck
import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.ApplySpine
import Layered.Nbe.Physical.EvalApp

/-!
# Batch A1 Summary & Axiom Verification

Verifies all 56 Batch A1 `Proof.Core` step theorems (`scoped_eval` + closure, `eval`,
`eval_compound`, `eval_let` + loop, `apply_many` + loop, `apply_spine`,
`eval_lam_args` + loop, `eval_app` + `eval_app_loop0..13` + 30 inner loops) together
with the 14 physical-gate components (`GateCheck`) and standalone `eval_term_spec` /
`enter_lams_spec`, with clean axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_a1_eval_core_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ScopedEvalSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval (Proof.Core.body fs)) ∧
    EvalClosureSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    EvalFnSpec W (Proof.Core.eval (Proof.Core.body fs)) ∧
    EvalFnSpec W (Proof.Core.eval_compound (Proof.Core.body fs)) ∧
    EvalLetLoopSpec W (Proof.Core.eval_let_loop (Proof.Core.body fs)) ∧
    EvalLetSpec W (Proof.Core.eval_let (Proof.Core.body fs)) ∧
    ApplyManyLoopSpec W (Proof.Core.apply_many_loop (Proof.Core.body fs)) ∧
    ApplyManySpec W (Proof.Core.apply_many (Proof.Core.body fs)) ∧
    ApplySpineSpec W (Proof.Core.apply_spine (Proof.Core.body fs)) ∧
    EvalLamArgsLoopSpec W (Proof.Core.eval_lam_args_loop (Proof.Core.body fs)) ∧
    EvalLamArgsSpec W (Proof.Core.eval_lam_args (Proof.Core.body fs)) ∧
    EvalFnSpec W (Proof.Core.eval_app (Proof.Core.body fs)) :=
  ⟨scoped_eval_step hc,
   scoped_eval_closure_step hc,
   eval_step hc,
   eval_compound_step hc,
   eval_let_loop_step hc,
   eval_let_step hc,
   apply_many_loop_step hc,
   apply_many_step hc,
   apply_spine_step hc,
   eval_lam_args_loop_step hc,
   eval_lam_args_step hc,
   eval_app_step hc⟩

theorem batch_a1_eval_app_loops_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Spec W (Proof.Core.eval_app_loop3 (Proof.Core.body fs)) ∧
    EvalAppLoop4Spec W (Proof.Core.eval_app_loop4 (Proof.Core.body fs)) ∧
    EvalAppLoop5Spec W (Proof.Core.eval_app_loop5 (Proof.Core.body fs)) ∧
    EvalAppLoop6Spec W (Proof.Core.eval_app_loop6 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop0_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop0_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop0_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop1_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop1_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop1_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop2 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop2_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop2_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop2_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop7 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop7_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop7_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop7_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop8 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop8_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop8_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop8_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop9 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop9_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop9_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop9_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop10 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop10_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop10_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop10_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop11 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop11_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop11_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop11_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop12 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop12_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop12_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop12_loop2 (Proof.Core.body fs)) ∧
    EvalAppLoopSpec W (Proof.Core.eval_app_loop13 (Proof.Core.body fs)) ∧
    EvalAppInner0Spec W (Proof.Core.eval_app_loop13_loop0 (Proof.Core.body fs)) ∧
    EvalAppInner1Spec W (Proof.Core.eval_app_loop13_loop1 (Proof.Core.body fs)) ∧
    EvalAppInner2Spec W (Proof.Core.eval_app_loop13_loop2 (Proof.Core.body fs)) :=
  ⟨eval_app_loop3_step hc, eval_app_loop4_step hc, eval_app_loop5_step hc, eval_app_loop6_step hc,
   eval_app_loop0_step hc, eval_app_loop0_loop0_step hc, eval_app_loop0_loop1_step hc, eval_app_loop0_loop2_step hc,
   eval_app_loop1_step hc, eval_app_loop1_loop0_step hc, eval_app_loop1_loop1_step hc, eval_app_loop1_loop2_step hc,
   eval_app_loop2_step hc, eval_app_loop2_loop0_step hc, eval_app_loop2_loop1_step hc, eval_app_loop2_loop2_step hc,
   eval_app_loop7_step hc, eval_app_loop7_loop0_step hc, eval_app_loop7_loop1_step hc, eval_app_loop7_loop2_step hc,
   eval_app_loop8_step hc, eval_app_loop8_loop0_step hc, eval_app_loop8_loop1_step hc, eval_app_loop8_loop2_step hc,
   eval_app_loop9_step hc, eval_app_loop9_loop0_step hc, eval_app_loop9_loop1_step hc, eval_app_loop9_loop2_step hc,
   eval_app_loop10_step hc, eval_app_loop10_loop0_step hc, eval_app_loop10_loop1_step hc, eval_app_loop10_loop2_step hc,
   eval_app_loop11_step hc, eval_app_loop11_loop0_step hc, eval_app_loop11_loop1_step hc, eval_app_loop11_loop2_step hc,
   eval_app_loop12_step hc, eval_app_loop12_loop0_step hc, eval_app_loop12_loop1_step hc, eval_app_loop12_loop2_step hc,
   eval_app_loop13_step hc, eval_app_loop13_loop0_step hc, eval_app_loop13_loop1_step hc, eval_app_loop13_loop2_step hc⟩

#print axioms CoreContract_admissible
#print axioms physical_gate_six_steps
#print axioms fast_key_env_spec
#print axioms batch_a1_eval_core_steps
#print axioms batch_a1_eval_app_loops_steps
#print axioms eval_term_spec
#print axioms enter_lams_spec

end Layered.Nbe.Physical
