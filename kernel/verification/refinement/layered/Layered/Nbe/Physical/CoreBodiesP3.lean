import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Dependent Unit-Like Types and Partial Recursor Eta-Iota

Invokes `core_component_body` once for each of the 12 evaluator components:
- Partial recursor eta-iota (4): `conv_partial_recursor`, `conv_partial_recursor_step`,
  and its two closures.
- Dependent unit-like types (8): `is_unit_like`, its closure, `is_unit_like_core_loop`,
  `is_unit_like_core`, its closure, `unit_like_fields`, and its two closures.
-/

core_component_body Proof.Core.conv_partial_recursor
core_component_body Proof.Core.conv_partial_recursor_step
core_component_body Proof.Core.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once
core_component_body Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once
core_component_body Proof.Core.is_unit_like
core_component_body Proof.Core.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once
core_component_body Proof.Core.is_unit_like_core_loop
core_component_body Proof.Core.is_unit_like_core
core_component_body Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
core_component_body Proof.Core.unit_like_fields
core_component_body Proof.Core.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once
core_component_body Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
