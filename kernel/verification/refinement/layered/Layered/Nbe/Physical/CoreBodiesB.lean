import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch B

Invokes `core_component_body` once for each of the 19 Batch B components:
- Group 1 (`Domains`): `lam_domain`, `ty_value`, `ty_pi`, `pi_domain`, `pi_apply`, `instantiate`.
- Group 2 (`ValueType`): `const_type`, `head_type`, `value_type`, `value_type.closure`.
- Group 3 (`SortProp`): `value_sort_level`, `source_sort_level`, `sort_level`,
  `type_level` + 2 closures, `is_prop_type` + 2 closures.
-/

set_option maxRecDepth 20000

core_component_body Proof.Core.lam_domain
core_component_body Proof.Core.ty_value
core_component_body Proof.Core.ty_pi
core_component_body Proof.Core.pi_domain
core_component_body Proof.Core.pi_apply
core_component_body Proof.Core.instantiate
core_component_body Proof.Core.const_type
core_component_body Proof.Core.head_type
core_component_body Proof.Core.value_type
core_component_body Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
core_component_body Proof.Core.value_sort_level
core_component_body Proof.Core.source_sort_level
core_component_body Proof.Core.sort_level
core_component_body Proof.Core.type_level
core_component_body Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
core_component_body Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
core_component_body Proof.Core.is_prop_type
core_component_body Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once
core_component_body Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
