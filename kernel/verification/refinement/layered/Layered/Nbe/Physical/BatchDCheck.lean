import Layered.Nbe.Physical.BatchC2Check
import Layered.Nbe.Physical.SpineType
import Layered.Nbe.Physical.CheckedType
import Layered.Nbe.Physical.ProjectionType
import Layered.Nbe.Physical.Infer

/-!
# Batch D Summary & Axiom Verification

Verifies all 22 Batch D `Proof.Core` step theorems (reaching 143/178 components, with only the
35 conversion components of Batch E remaining):
- `SpineType` (2): `spine_type_loop`, `spine_type`
- `CheckedType` (6): `checked_head_type`, `checked_type.closure.closure`,
  `checked_type.closure.closure_1`, `checked_type.closure.closure_2`, `checked_type.closure`,
  `checked_type`
- `ProjectionType` (3): `projection_type_loop0_loop0`, `projection_type_loop0`, `projection_type`
- `Infer` (11): `check_argument`, `infer_compound.closure`, `infer_compound.closure_2`,
  `infer_compound.closure_4`, `infer_compound_loop0`, `infer_compound_loop1`, `infer_compound`,
  `infer.closure`, `infer.closure_1`, `infer.closure_2`, `infer`
together with `BatchC2Check` (transitively checking Gate + Batch A + Batch B + Batch C1 + Batch C2)
and `CoreContract_admissible`, with clean Metalean-free axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_d_spine_checked_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SpineTypeLoopSpec W (Proof.Core.spine_type_loop (Proof.Core.body fs)) ∧
    SpineTypeSpec W (Proof.Core.spine_type (Proof.Core.body fs)) ∧
    CheckedHeadTypeSpec W (Proof.Core.checked_head_type (Proof.Core.body fs)) ∧
    UnderInferFullClosureSpec W
      (Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    CheckedTypeClosure1Spec W
      (Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) ∧
    CheckedTypeClosure2Spec W
      (Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) ∧
    CheckedTypeClosureSpec W
      (Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    CheckedTypeSpec W (Proof.Core.checked_type (Proof.Core.body fs)) :=
  ⟨spine_type_loop_step hc,
   spine_type_step hc,
   checked_head_type_step hc,
   checked_type_cc0_step hc,
   checked_type_cc1_step hc,
   checked_type_cc2_step hc,
   checked_type_closure_step hc,
   checked_type_step hc⟩

theorem batch_d_projection_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 (Proof.Core.body fs)) ∧
    ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 (Proof.Core.body fs)) ∧
    ProjTypeSpec W (Proof.Core.projection_type (Proof.Core.body fs)) :=
  ⟨projection_type_loop0_loop0_step hc,
   projection_type_loop0_step hc,
   projection_type_step hc⟩

theorem batch_d_infer_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckArgumentSpec W (Proof.Core.check_argument (Proof.Core.body fs)) ∧
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    InferCompoundClosure4Spec W
      (Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) ∧
    InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 (Proof.Core.body fs)) ∧
    InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 (Proof.Core.body fs)) ∧
    InferSpec W (Proof.Core.infer_compound (Proof.Core.body fs)) ∧
    InferClosureSpec W
      (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) ∧
    InferSpec W (Proof.Core.infer (Proof.Core.body fs)) :=
  ⟨check_argument_step hc,
   infer_compound_c_step hc,
   infer_compound_c2_step hc,
   infer_compound_c4_step hc,
   infer_compound_loop0_step hc,
   infer_compound_loop1_step hc,
   infer_compound_step hc,
   infer_c_step hc,
   infer_c1_step hc,
   infer_c2_step hc,
   infer_step hc⟩

#print axioms CoreContract_admissible
#print axioms batch_d_spine_checked_steps
#print axioms batch_d_projection_steps
#print axioms batch_d_infer_steps

end Layered.Nbe.Physical
