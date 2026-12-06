import Layered.Nbe.Physical.EvalLeaf
import Layered.Nbe.Physical.EvalMemo
import Layered.Nbe.Physical.Apply
import Layered.Nbe.Physical.Project
import Layered.Nbe.Physical.Step
import Layered.Nbe.Physical.Whnf

/-!
# Route L Physical-Gate Summary & Axiom Verification

Imports all 6 physical-gate evaluator proofs on the 178-component `Proof.Core` block
(`eval_leaf`, `eval_memo` + 3 closures, `apply`, `project`, `step` + `step.closure`,
`whnf` + `observe_whnf` + `whnf_walk` + `whnf_walk_loop0` + `scoped_whnf`), plus:
- `CoreContract_admissible` (admissibility of the simultaneous `CoreContract` on `Proof.Core`),
- both polarities of `props` (`CacheOK.setProps_true`, `CacheOK.setProps_false`, `Inv.setProps`),
- checkpoint rollback (`checkpoint_restore_spec`) and `trial_evals` drain (`scoped_whnf_loop_spec`),
- uniform error-exit preservation (`EnginePost` on both `Ok` and `Err`).
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

/-- Combined physical-gate theorem: given `CoreContract W fs` on the 178-component `Proof.Core`
block, all 14 components spanning the 6 gate functions (`eval_leaf`, `eval_memo` + 3 closures,
`apply`, `project`, `step` + `step.closure`, `whnf` + `observe_whnf` + `whnf_walk` +
`whnf_walk_loop0` + `scoped_whnf`) satisfy their step obligations on `Proof.Core.body fs`. -/
theorem physical_gate_six_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval_leaf (Proof.Core.body fs)) ∧
    EvalFnSpec W (Proof.Core.eval_memo (Proof.Core.body fs)) ∧
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    ApplySpec W (Proof.Core.apply (Proof.Core.body fs)) ∧
    ProjectSpec W (Proof.Core.project (Proof.Core.body fs)) ∧
    StepSpec W (Proof.Core.step (Proof.Core.body fs)) ∧
    StepClosureSpec W
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) ∧
    WhnfSpec W (Proof.Core.whnf (Proof.Core.body fs)) ∧
    ObserveWhnfSpec W (Proof.Core.observe_whnf (Proof.Core.body fs)) ∧
    NeutralWhnfSpec W (Proof.Core.whnf_walk (Proof.Core.body fs)) ∧
    WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 (Proof.Core.body fs)) ∧
    NeutralWhnfSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf (Proof.Core.body fs)) :=
  ⟨eval_leaf_step hc,
   eval_memo_step hc,
   eval_memo_closure_step hc,
   eval_memo_closure1_step hc,
   eval_memo_closure2_step hc,
   apply_step hc,
   project_step hc,
   step_step hc,
   step_closure_step hc,
   whnf_step hc,
   observe_whnf_step hc,
   whnf_walk_step hc,
   whnf_walk_loop0_step hc,
   scoped_whnf_step hc⟩

#print axioms CoreContract_admissible
#print axioms physical_gate_six_steps
#print axioms eval_leaf_step
#print axioms eval_memo_step
#print axioms apply_step
#print axioms project_step
#print axioms step_step
#print axioms step_closure_step
#print axioms whnf_step
#print axioms scoped_whnf_step
#print axioms CacheOK.setProps_true
#print axioms CacheOK.setProps_false
#print axioms Inv.setProps
#print axioms checkpoint_restore_spec
#print axioms scoped_whnf_loop_spec

end Layered.Nbe.Physical
