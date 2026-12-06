import Layered.Nbe.Physical.BatchC1Check
import Layered.Nbe.Physical.IotaHelpers
import Layered.Nbe.Physical.IotaQuot

/-!
# Batch C2 Summary & Axiom Verification

Verifies all 15 Batch C2 `Proof.Core` step theorems (completing Batch C, 121/178 components):
- `IotaHelpers` (13): `k_constructor`, `structure_eta_loop`, `structure_eta`,
  `fields_are_proofs.closure`, `fields_are_proofs`, `proof_only_structure_loop`,
  `proof_only_structure`, `major_premise_loop`, `major_premise`, `constructor_of_family_loop`,
  `constructor_of_family`, `same_family_instance_loop`, `same_family_instance`
- `IotaQuot` (2): `iota`, `quot`
together with `BatchC1Check` (transitively checking Gate + Batch A + Batch B + Batch C1) and
`CoreContract_admissible`, with clean axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_c2_iota_helpers_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    KConstructorSpec W (Proof.Core.k_constructor (Proof.Core.body fs)) ∧
    StructureEtaLoopSpec W (Proof.Core.structure_eta_loop (Proof.Core.body fs)) ∧
    StructureEtaSpec W (Proof.Core.structure_eta (Proof.Core.body fs)) ∧
    FieldsAreProofsClosureSpec W
      (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) ∧
    FieldsAreProofsSpec W (Proof.Core.fields_are_proofs (Proof.Core.body fs)) ∧
    ProofOnlyLoopSpec W (Proof.Core.proof_only_structure_loop (Proof.Core.body fs)) ∧
    ProofOnlySpec W (Proof.Core.proof_only_structure (Proof.Core.body fs)) ∧
    MajorPremiseLoopSpec W (Proof.Core.major_premise_loop (Proof.Core.body fs)) ∧
    MajorPremiseSpec W (Proof.Core.major_premise (Proof.Core.body fs)) ∧
    ConstructorOfFamilyLoopSpec W (Proof.Core.constructor_of_family_loop (Proof.Core.body fs)) ∧
    ConstructorOfFamilySpec W (Proof.Core.constructor_of_family (Proof.Core.body fs)) ∧
    SameFamilyLoopSpec W (Proof.Core.same_family_instance_loop (Proof.Core.body fs)) ∧
    SameFamilySpec W (Proof.Core.same_family_instance (Proof.Core.body fs)) :=
  ⟨k_constructor_step hc,
   structure_eta_loop_step hc,
   structure_eta_step hc,
   fields_are_proofs_closure_step hc,
   fields_are_proofs_step hc,
   proof_only_structure_loop_step hc,
   proof_only_structure_step hc,
   major_premise_loop_step hc,
   major_premise_step hc,
   constructor_of_family_loop_step hc,
   constructor_of_family_step hc,
   same_family_instance_loop_step hc,
   same_family_instance_step hc⟩

theorem batch_c2_iota_quot_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IotaSpec W (Proof.Core.iota (Proof.Core.body fs)) ∧
    QuotSpec W (Proof.Core.quot (Proof.Core.body fs)) :=
  ⟨iota_step hc,
   quot_step hc⟩

#print axioms CoreContract_admissible
#print axioms batch_c2_iota_helpers_steps
#print axioms batch_c2_iota_quot_steps

end Layered.Nbe.Physical
