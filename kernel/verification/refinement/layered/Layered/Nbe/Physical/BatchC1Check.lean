import Layered.Nbe.Physical.BatchBCheck
import Layered.Nbe.Physical.Locals
import Layered.Nbe.Physical.StringsNats
import Layered.Nbe.Physical.DeltaArith

/-!
# Batch C1 Summary & Axiom Verification

Verifies all 17 Batch C1 `Proof.Core` step theorems:
- Group 1 (`Locals`, 2): `make_local`, `local`
- Group 2 (`StringsNats`, 7): `string_list_loop`, `string_list`, `string_constructor`,
  `string_type`, `as_nat`, `nat_from_whnf_loop`,
  `nat_from_whnf`
- Group 3 (`DeltaArith`, 8): `definition`, `delta_step.closure`, `unfold_body`, `delta_step`,
  `increment_operand_loop`, `increment_operand`, `native_arithmetic`, `unfold`
together with `BatchBCheck` (which transitively checks `BatchA1Check` and the 6 physical-gate
theorems) and `CoreContract_admissible`, with clean axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_c1_locals_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    LocalSpec W (Proof.Core.make_local (Proof.Core.body fs)) ∧
    LocalSpec W (Proof.Core.local (Proof.Core.body fs)) :=
  ⟨make_local_step hc,
   local_step hc⟩

theorem batch_c1_strings_nats_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListLoopSpec W (Proof.Core.string_list_loop (Proof.Core.body fs)) ∧
    StringListSpec W (Proof.Core.string_list (Proof.Core.body fs)) ∧
    StringCtorSpec W (Proof.Core.string_constructor (Proof.Core.body fs)) ∧
    StringTypeSpec W (Proof.Core.string_type (Proof.Core.body fs)) ∧
    AsNatSpec W (Proof.Core.as_nat (Proof.Core.body fs)) ∧
    NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop (Proof.Core.body fs)) ∧
    AsNatSpec W (Proof.Core.nat_from_whnf (Proof.Core.body fs)) :=
  ⟨string_list_loop_step hc,
   string_list_step hc,
   string_constructor_step hc,
   string_type_step hc,
   as_nat_step hc,
   nat_from_whnf_loop_step hc,
   nat_from_whnf_step hc⟩

theorem batch_c1_delta_arith_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    DefinitionSpec W (Proof.Core.definition (Proof.Core.body fs)) ∧
    DeltaStepClosureSpec W
      (Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) ∧
    UnfoldBodySpec W (Proof.Core.unfold_body (Proof.Core.body fs)) ∧
    DeltaStepSpec W (Proof.Core.delta_step (Proof.Core.body fs)) ∧
    IncrementOperandLoopSpec W (Proof.Core.increment_operand_loop (Proof.Core.body fs)) ∧
    IncrementOperandSpec W (Proof.Core.increment_operand (Proof.Core.body fs)) ∧
    NativeArithmeticSpec W (Proof.Core.native_arithmetic (Proof.Core.body fs)) ∧
    UnfoldSpec W (Proof.Core.unfold (Proof.Core.body fs)) :=
  ⟨definition_step hc,
   delta_step_closure_step hc,
   unfold_body_step hc,
   delta_step_step hc,
   increment_operand_loop_step hc,
   increment_operand_step hc,
   native_arithmetic_step hc,
   unfold_step hc⟩

#print axioms CoreContract_admissible
#print axioms batch_c1_locals_steps
#print axioms batch_c1_strings_nats_steps
#print axioms batch_c1_delta_arith_steps

end Layered.Nbe.Physical
