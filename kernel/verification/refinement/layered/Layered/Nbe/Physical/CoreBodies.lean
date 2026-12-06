import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for the 6-Function Physical Gate

Invokes `core_component_body` once for each of the 14 `Proof.Core` components
comprising the 6 physical-gate functions (`eval_leaf`, `eval_memo` + 3 closures,
`apply`, `project`, `step` + closure, `whnf` + `observe_whnf` + `whnf_walk` +
`whnf_walk_loop0` + `scoped_whnf`).
-/

set_option maxRecDepth 20000

core_component_body Proof.Core.eval_leaf
core_component_body Proof.Core.eval_memo
core_component_body Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
core_component_body Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
core_component_body Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
core_component_body Proof.Core.apply
core_component_body Proof.Core.project
core_component_body Proof.Core.step
core_component_body Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once
core_component_body Proof.Core.whnf
core_component_body Proof.Core.observe_whnf
core_component_body Proof.Core.whnf_walk
core_component_body Proof.Core.whnf_walk_loop0
core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf
