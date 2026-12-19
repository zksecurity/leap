import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch D

Invokes `core_component_body` once for each Batch D component:
- `spine_type` (2): `spine_type_loop`, `spine_type`
- `checked_type` (6): `checked_head_type`, `checked_type`, `checked_type.closure`,
  `checked_type.closure.closure'`, `checked_type.closure.closure_1`,
  `checked_type.closure.closure_2`
- `projection_type` (3): `projection_type_loop0`, `projection_type_loop0_loop0`,
  `projection_type`
- `infer` + `infer_compound` + `check_argument` (13): `infer`, `infer.closure`,
  `infer.closure_1`, `infer.closure_2`, `infer_compound_loop0`, `infer_compound_loop1`,
  `infer_compound_loop1_loop1`, `infer_compound_loop1_loop2`, `infer_compound`,
  `infer_compound.closure`, `infer_compound.closure_1`, `infer_compound.closure_2`,
  `check_argument`
-/


core_component_body Proof.Core.spine_type_loop
core_component_body Proof.Core.spine_type
core_component_body Proof.Core.checked_head_type
core_component_body Proof.Core.checked_type
core_component_body Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
core_component_body Proof.Core.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
core_component_body Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once
core_component_body Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
core_component_body Proof.Core.projection_type_loop0
core_component_body Proof.Core.projection_type_loop0_loop0
core_component_body Proof.Core.projection_type
core_component_body Proof.Core.infer
core_component_body Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
core_component_body Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
core_component_body Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
core_component_body Proof.Core.infer_compound_loop0
core_component_body Proof.Core.infer_compound_loop1
core_component_body Proof.Core.infer_compound_loop1_loop1
core_component_body Proof.Core.infer_compound_loop1_loop2
core_component_body Proof.Core.infer_compound
core_component_body Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
core_component_body Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
core_component_body Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once
core_component_body Proof.Core.check_argument
