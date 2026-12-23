import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch C1

Invokes `core_component_body` once for each Batch C1 component not already in `CoreBlock.lean`:
- Locals (2): `local`, `make_local`
- Strings, Byte Arrays & Nats (5): `byte_array_data_loop`, `byte_array_data`,
  `as_nat`, `nat_from_whnf_loop0`, `nat_from_whnf`
- Delta & Native Arithmetic (6, plus `delta_step` and `delta_step.closure` already in `CoreBlock.lean`):
  `definition`, `unfold`, `unfold_body`, `native_arithmetic`, `increment_operand_loop`,
  `increment_operand`
-/


core_component_body Proof.Core.local
core_component_body Proof.Core.make_local
core_component_body Proof.Core.byte_array_data_loop
core_component_body Proof.Core.byte_array_data
core_component_body Proof.Core.as_nat
core_component_body Proof.Core.nat_from_whnf_loop0
core_component_body Proof.Core.nat_from_whnf
core_component_body Proof.Core.definition
core_component_body Proof.Core.unfold
core_component_body Proof.Core.unfold_body
core_component_body Proof.Core.native_operands
core_component_body Proof.Core.native_arithmetic
core_component_body Proof.Core.increment_operand_loop
core_component_body Proof.Core.increment_operand
