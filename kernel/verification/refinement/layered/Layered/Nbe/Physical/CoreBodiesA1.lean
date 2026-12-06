import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch A1

Invokes `core_component_body` once for each Batch A1 component:
- `scoped_eval` + closure, `eval`, `eval_compound`, `eval_let` (+ loop),
- `eval_lam_args` (`eval_lam_args_loop` is already in `CoreBlock.lean`),
- `apply_many` (+ loop), `apply_spine`,
- `eval_app` + `eval_app_loop0..13` + inner loops (`loop{0,1,2,7..13}_loop{0,1,2}`).
-/

set_option maxRecDepth 20000

core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval
core_component_body Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
core_component_body Proof.Core.eval
core_component_body Proof.Core.eval_compound
core_component_body Proof.Core.eval_let_loop
core_component_body Proof.Core.eval_let
core_component_body Proof.Core.eval_lam_args
core_component_body Proof.Core.apply_many_loop
core_component_body Proof.Core.apply_many
core_component_body Proof.Core.apply_spine
core_component_body Proof.Core.eval_app
core_component_body Proof.Core.eval_app_loop3
core_component_body Proof.Core.eval_app_loop4
core_component_body Proof.Core.eval_app_loop5
core_component_body Proof.Core.eval_app_loop6
core_component_body Proof.Core.eval_app_loop0
core_component_body Proof.Core.eval_app_loop0_loop0
core_component_body Proof.Core.eval_app_loop0_loop1
core_component_body Proof.Core.eval_app_loop0_loop2
core_component_body Proof.Core.eval_app_loop1
core_component_body Proof.Core.eval_app_loop1_loop0
core_component_body Proof.Core.eval_app_loop1_loop1
core_component_body Proof.Core.eval_app_loop1_loop2
core_component_body Proof.Core.eval_app_loop2
core_component_body Proof.Core.eval_app_loop2_loop0
core_component_body Proof.Core.eval_app_loop2_loop1
core_component_body Proof.Core.eval_app_loop2_loop2
core_component_body Proof.Core.eval_app_loop7
core_component_body Proof.Core.eval_app_loop7_loop0
core_component_body Proof.Core.eval_app_loop7_loop1
core_component_body Proof.Core.eval_app_loop7_loop2
core_component_body Proof.Core.eval_app_loop8
core_component_body Proof.Core.eval_app_loop8_loop0
core_component_body Proof.Core.eval_app_loop8_loop1
core_component_body Proof.Core.eval_app_loop8_loop2
core_component_body Proof.Core.eval_app_loop9
core_component_body Proof.Core.eval_app_loop9_loop0
core_component_body Proof.Core.eval_app_loop9_loop1
core_component_body Proof.Core.eval_app_loop9_loop2
core_component_body Proof.Core.eval_app_loop10
core_component_body Proof.Core.eval_app_loop10_loop0
core_component_body Proof.Core.eval_app_loop10_loop1
core_component_body Proof.Core.eval_app_loop10_loop2
core_component_body Proof.Core.eval_app_loop11
core_component_body Proof.Core.eval_app_loop11_loop0
core_component_body Proof.Core.eval_app_loop11_loop1
core_component_body Proof.Core.eval_app_loop11_loop2
core_component_body Proof.Core.eval_app_loop12
core_component_body Proof.Core.eval_app_loop12_loop0
core_component_body Proof.Core.eval_app_loop12_loop1
core_component_body Proof.Core.eval_app_loop12_loop2
core_component_body Proof.Core.eval_app_loop13
core_component_body Proof.Core.eval_app_loop13_loop0
core_component_body Proof.Core.eval_app_loop13_loop1
core_component_body Proof.Core.eval_app_loop13_loop2
