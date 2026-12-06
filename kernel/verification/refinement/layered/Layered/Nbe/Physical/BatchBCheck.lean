import Layered.Nbe.Physical.BatchA1Check
import Layered.Nbe.Physical.Domains
import Layered.Nbe.Physical.ValueType
import Layered.Nbe.Physical.SortProp

/-!
# Batch B Summary & Axiom Verification

Verifies all 19 Batch B `Proof.Core` step theorems:
- Group 1 (`Domains`): `lam_domain`, `ty_value`, `ty_pi`, `pi_domain`, `pi_apply`, `instantiate`
- Group 2 (`ValueType`): `const_type`, `head_type`, `value_type`, `value_type.closure`
- Group 3 (`SortProp`): `sort_level`, `value_sort_level`, `source_sort_level`,
  `type_level` + 2 closures, `is_prop_type` + 2 closures (both `true` and `false` polarities)
together with `BatchA1Check` and `CoreContract_admissible`, with clean axioms.
-/

set_option autoImplicit false

namespace Layered.Nbe.Physical

theorem batch_b_domains_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    LamDomainSpec W (Proof.Core.lam_domain (Proof.Core.body fs)) ∧
    TyValueSpec W (Proof.Core.ty_value (Proof.Core.body fs)) ∧
    TyPiSpec W (Proof.Core.ty_pi (Proof.Core.body fs)) ∧
    PiDomainSpec W (Proof.Core.pi_domain (Proof.Core.body fs)) ∧
    PiApplySpec W (Proof.Core.pi_apply (Proof.Core.body fs)) ∧
    InstantiateSpec W (Proof.Core.instantiate (Proof.Core.body fs)) :=
  ⟨lam_domain_step hc,
   ty_value_step hc,
   ty_pi_step hc,
   pi_domain_step hc,
   pi_apply_step hc,
   instantiate_step hc⟩

theorem batch_b_value_type_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ConstTypeSpec W (Proof.Core.const_type (Proof.Core.body fs)) ∧
    HeadTypeSpec W (Proof.Core.head_type (Proof.Core.body fs)) ∧
    ValueTypeSpec W (Proof.Core.value_type (Proof.Core.body fs)) ∧
    ValueTypeClosureSpec W
      (Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) :=
  ⟨const_type_step hc,
   head_type_step hc,
   value_type_step hc,
   value_type_closure_step hc⟩

theorem batch_b_sort_prop_steps {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SortLevelSpec W (Proof.Core.sort_level (Proof.Core.body fs)) ∧
    ValueSortLevelSpec W (Proof.Core.value_sort_level (Proof.Core.body fs)) ∧
    SourceSortLevelSpec W (Proof.Core.source_sort_level (Proof.Core.body fs)) ∧
    TypeLevelSpec W (Proof.Core.type_level (Proof.Core.body fs)) ∧
    TypeLevelClosureSpec W
      (Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
        (Proof.Core.body fs)) ∧
    TypeLevelInnerClosureSpec W
      (Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) ∧
    IsPropTypeSpec W (Proof.Core.is_prop_type (Proof.Core.body fs)) ∧
    IsPropTypeClosureSpec W
      (Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once
        (Proof.Core.body fs)) ∧
    IsPropTypeInnerClosureSpec W
      (Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) :=
  ⟨sort_level_step hc,
   value_sort_level_step hc,
   source_sort_level_step hc,
   type_level_step hc,
   type_level_closure_step hc,
   type_level_inner_closure_step hc,
   is_prop_type_step hc,
   is_prop_type_closure_step hc,
   is_prop_type_inner_closure_step hc⟩

#print axioms CoreContract_admissible
#print axioms batch_b_domains_steps
#print axioms batch_b_value_type_steps
#print axioms batch_b_sort_prop_steps

end Layered.Nbe.Physical
