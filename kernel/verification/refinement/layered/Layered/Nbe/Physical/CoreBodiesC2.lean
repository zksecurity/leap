import Layered.CoreBlock

/-!
# Pre-Reduced `Proof.Core` Component Bodies for Batch C2

Invokes `core_component_body` once for each Batch C2 component not already in `CoreBlock.lean`
(`iota`, `constructor_of_family`, `constructor_of_family_loop`, and `quot` are in `CoreBlock.lean`):
- `k_constructor`
- `structure_eta_loop`, `structure_eta`
- `proof_only_structure_loop`, `proof_only_structure`
- `fields_are_proofs`, `fields_are_proofs.closure`
- `major_premise_loop`, `major_premise`
- `same_family_instance_loop`, `same_family_instance`
-/

set_option maxRecDepth 20000

core_component_body Proof.Core.k_constructor
core_component_body Proof.Core.structure_eta_loop
core_component_body Proof.Core.structure_eta
core_component_body Proof.Core.proof_only_structure_loop
core_component_body Proof.Core.proof_only_structure
core_component_body Proof.Core.fields_are_proofs
core_component_body Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
core_component_body Proof.Core.major_premise_loop
core_component_body Proof.Core.major_premise
core_component_body Proof.Core.same_family_instance_loop
core_component_body Proof.Core.same_family_instance
