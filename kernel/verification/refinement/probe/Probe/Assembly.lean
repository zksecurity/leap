import Probe.DecodeLemmas

/-!
# Top-Level Assembly of the Step-One Evaluator Slice

Composes the 53-component mutual contract (`StepOneContract`) and the 18 outside-mutual checker
specifications into:
1. `eval_mutual_sound`: applies `eval_mutual_induct` with `admissible_StepOneContract` to obtain
   `StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual` from the 53 step obligations,
   and projects concrete specifications for the extracted `Kernel.nbe.Engine.*` definitions.
2. `SliceStore.transport`: transports `SliceStore` across any monotone world step
   `WorldCompat W₁ W₂` (alongside `StoreInv.transport`).
3. Discharge of all syntactic step-one input guards (`StepOneEvalExpr`, `StepOneInferExpr`,
   `¬ HasFree`, `¬ LooseIn`, `NoFutureRefs`) for the five concrete payloads (`P`, `idProp`, `D`,
   `GoodTranscript`, `BadTranscript`).
4. `stepOne_threeRow_assembly`: chains `check.check_declaration` across `P`, `idProp`, and `D` on
   a single threaded `Store` and `Terms`, carrying `StoreInv` and `SliceStore` across worlds via
   `StoreInv.transport` / `SliceStore.transport` and producing the `StepDecl` `TypedRead` and
   typing conclusions at each declaring predecessor via `CheckDeclPost.toStepDeclReads`.
5. `goodTranscript_assembly` and `badTranscript_assembly` (including `badTranscript_ok_imply_sort0_in_sort0`):
   discharges the positive and negative `M1Witnesses` (`D : Type := Prop` and `D : Prop := Prop`),
   preserving `TermsPrefixStable`, `StoreExtends`, `StoreInv`, and `SliceStore` on `Err`.
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
open Probe.Mutual

namespace Probe

/-! ### 1. Mutual Fixed-Point Induction Assembly (`eval_mutual_induct`) -/

/-- The 53 step obligations for `StepOneContract W` under `stepFn_all`. -/
structure StepOneSteps (W : EvalWorld) : Prop where
  eval : ∀ x, StepOneContract W x → EvalSpec W (step_eval x)
  eval_leaf : ∀ x, StepOneContract W x → EvalLeafSpec W (step_eval_leaf x)
  eval_memo : ∀ x, StepOneContract W x → EvalMemoSpec W (step_eval_memo x)
  eval_memo_c2 : ∀ x, StepOneContract W x → EvalMemoC2Spec W (step_eval_memo_c2 x)
  eval_compound : ∀ x, StepOneContract W x → EvalCompoundSpec W (step_eval_compound x)
  whnf : ∀ x, StepOneContract W x → WhnfSpec W (step_whnf x)
  whnf_walk : ∀ x, StepOneContract W x → WhnfWalkSpec W (step_whnf_walk x)
  whnf_walk_loop0 : ∀ x, StepOneContract W x → WhnfWalkLoop0Spec W (step_whnf_walk_loop0 x)
  step : ∀ x, StepOneContract W x → StepSpec W (step_step x)
  step_c : ∀ x, StepOneContract W x → StepCSpec W (step_step_c x)
  lam_domain : ∀ x, StepOneContract W x → LamDomainSpec W (step_lam_domain x)
  pi_domain : ∀ x, StepOneContract W x → PiDomainSpec W (step_pi_domain x)
  ty_pi : ∀ x, StepOneContract W x → TyPiSpec W (step_ty_pi x)
  ty_value : ∀ x, StepOneContract W x → TyValueSpec W (step_ty_value x)
  pi_apply : ∀ x, StepOneContract W x → PiApplySpec W (step_pi_apply x)
  instantiate : ∀ x, StepOneContract W x → InstantiateSpec W (step_instantiate x)
  const_type : ∀ x, StepOneContract W x → ConstTypeSpec W (step_const_type x)
  value_type : ∀ x, StepOneContract W x → ValueTypeSpec W (step_value_type x)
  head_type : ∀ x, StepOneContract W x → HeadTypeSpec W (step_head_type x)
  source_sort_level : ∀ x, StepOneContract W x → SourceSortLevelSpec W (step_source_sort_level x)
  sort_level : ∀ x, StepOneContract W x → SortLevelSpec W (step_sort_level x)
  value_sort_level : ∀ x, StepOneContract W x → ValueSortLevelSpec W (step_value_sort_level x)
  type_level : ∀ x, StepOneContract W x → TypeLevelSpec W (step_type_level x)
  type_level_c : ∀ x, StepOneContract W x → TypeLevelCSpec W (step_type_level_c x)
  type_level_cc : ∀ x, StepOneContract W x → TypeLevelCCSpec W (step_type_level_cc x)
  is_prop_type : ∀ x, StepOneContract W x → IsPropTypeSpec W (step_is_prop_type x)
  is_prop_type_c : ∀ x, StepOneContract W x → IsPropTypeCSpec W (step_is_prop_type_c x)
  is_prop_type_cc : ∀ x, StepOneContract W x → IsPropTypeCCSpec W (step_is_prop_type_cc x)
  infer : ∀ x, StepOneContract W x → InferSpec W (step_infer x)
  infer_c2 : ∀ x, StepOneContract W x → InferC2Spec W (step_infer_c2 x)
  infer_compound : ∀ x, StepOneContract W x → InferCompoundSpec W (step_infer_compound x)
  infer_compound_loop1 : ∀ x, StepOneContract W x → InferCompoundLoop1Spec W (step_infer_compound_loop1 x)
  infer_compound_c2 : ∀ x, StepOneContract W x → InferCompoundC2Spec W (step_infer_compound_c2 x)
  infer_compound_c4 : ∀ x, StepOneContract W x → InferCompoundC4Spec W (step_infer_compound_c4 x)
  check_argument : ∀ x, StepOneContract W x → CheckArgumentSpec W (step_check_argument x)
  conv_types : ∀ x, StepOneContract W x → ConvTypesSpec W (step_conv_types x)
  conv : ∀ x, StepOneContract W x → ConvSpec W (step_conv x)
  conv_loop0 : ∀ x, StepOneContract W x → ConvLoop0Spec W (step_conv_loop0 x)
  conv_c : ∀ x, StepOneContract W x → ConvCSpec W (step_conv_c x)
  conv_step : ∀ x, StepOneContract W x → ConvStepSpec W (step_conv_step x)
  conv_pis : ∀ x, StepOneContract W x → ConvPisSpec W (step_conv_pis x)
  conv_pis_c : ∀ x, StepOneContract W x → ConvPisCSpec W (step_conv_pis_c x)
  conv_pis_c_loop : ∀ x, StepOneContract W x → ConvPisCLoopSpec W (step_conv_pis_c_loop x)
  conv_spines : ∀ x, StepOneContract W x → ConvSpinesSpec W (step_conv_spines x)
  conv_cold : ∀ x, StepOneContract W x → ConvColdSpec W (step_conv_cold x)
  proof_irrelevant : ∀ x, StepOneContract W x → ProofIrrelevantSpec W (step_proof_irrelevant x)
  static_proof : ∀ x, StepOneContract W x → StaticProofSpec W (step_static_proof x)
  signature : ∀ x, StepOneContract W x → SignatureSpec W (step_signature x)
  declared_signature : ∀ x, StepOneContract W x → DeclaredSignatureSpec W (step_declared_signature x)
  telescope_signature : ∀ x, StepOneContract W x → TelescopeSignatureSpec W (step_telescope_signature x)
  telescope_signature_c : ∀ x, StepOneContract W x → TelescopeSignatureCSpec W (step_telescope_signature_c x)
  conv_structure_eta : ∀ x, StepOneContract W x → ConvStructureEtaSpec W (step_conv_structure_eta x)
  conv_unit : ∀ x, StepOneContract W x → ConvUnitSpec W (step_conv_unit x)

/-- Master fixed-point theorem for the 53-component slice: discharges `StepOneContract W` for the
actual extracted mutual fixpoint from `StepOneSteps W` via `eval_mutual_induct` and
`admissible_StepOneContract`. -/
theorem eval_mutual_sound (W : EvalWorld) (hsteps : StepOneSteps W) :
    StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual := by
  apply eval_mutual_induct (StepOneContract W) (admissible_StepOneContract W)
  intro x hx
  exact {
    eval := proj_eval_step_eq x ▸ hsteps.eval x hx
    eval_leaf := proj_eval_leaf_step_eq x ▸ hsteps.eval_leaf x hx
    eval_memo := proj_eval_memo_step_eq x ▸ hsteps.eval_memo x hx
    eval_memo_c2 := proj_eval_memo_c2_step_eq x ▸ hsteps.eval_memo_c2 x hx
    eval_compound := proj_eval_compound_step_eq x ▸ hsteps.eval_compound x hx
    whnf := proj_whnf_step_eq x ▸ hsteps.whnf x hx
    whnf_walk := proj_whnf_walk_step_eq x ▸ hsteps.whnf_walk x hx
    whnf_walk_loop0 := proj_whnf_walk_loop0_step_eq x ▸ hsteps.whnf_walk_loop0 x hx
    step := proj_step_step_eq x ▸ hsteps.step x hx
    step_c := proj_step_c_step_eq x ▸ hsteps.step_c x hx
    lam_domain := proj_lam_domain_step_eq x ▸ hsteps.lam_domain x hx
    pi_domain := proj_pi_domain_step_eq x ▸ hsteps.pi_domain x hx
    ty_pi := proj_ty_pi_step_eq x ▸ hsteps.ty_pi x hx
    ty_value := proj_ty_value_step_eq x ▸ hsteps.ty_value x hx
    pi_apply := proj_pi_apply_step_eq x ▸ hsteps.pi_apply x hx
    instantiate := proj_instantiate_step_eq x ▸ hsteps.instantiate x hx
    const_type := proj_const_type_step_eq x ▸ hsteps.const_type x hx
    value_type := proj_value_type_step_eq x ▸ hsteps.value_type x hx
    head_type := proj_head_type_step_eq x ▸ hsteps.head_type x hx
    source_sort_level := proj_source_sort_level_step_eq x ▸ hsteps.source_sort_level x hx
    sort_level := proj_sort_level_step_eq x ▸ hsteps.sort_level x hx
    value_sort_level := proj_value_sort_level_step_eq x ▸ hsteps.value_sort_level x hx
    type_level := proj_type_level_step_eq x ▸ hsteps.type_level x hx
    type_level_c := proj_type_level_c_step_eq x ▸ hsteps.type_level_c x hx
    type_level_cc := proj_type_level_cc_step_eq x ▸ hsteps.type_level_cc x hx
    is_prop_type := proj_is_prop_type_step_eq x ▸ hsteps.is_prop_type x hx
    is_prop_type_c := proj_is_prop_type_c_step_eq x ▸ hsteps.is_prop_type_c x hx
    is_prop_type_cc := proj_is_prop_type_cc_step_eq x ▸ hsteps.is_prop_type_cc x hx
    infer := proj_infer_step_eq x ▸ hsteps.infer x hx
    infer_c2 := proj_infer_c2_step_eq x ▸ hsteps.infer_c2 x hx
    infer_compound := proj_infer_compound_step_eq x ▸ hsteps.infer_compound x hx
    infer_compound_loop1 := proj_infer_compound_loop1_step_eq x ▸ hsteps.infer_compound_loop1 x hx
    infer_compound_c2 := proj_infer_compound_c2_step_eq x ▸ hsteps.infer_compound_c2 x hx
    infer_compound_c4 := proj_infer_compound_c4_step_eq x ▸ hsteps.infer_compound_c4 x hx
    check_argument := proj_check_argument_step_eq x ▸ hsteps.check_argument x hx
    conv_types := proj_conv_types_step_eq x ▸ hsteps.conv_types x hx
    conv := proj_conv_step_eq x ▸ hsteps.conv x hx
    conv_loop0 := proj_conv_loop0_step_eq x ▸ hsteps.conv_loop0 x hx
    conv_c := proj_conv_c_step_eq x ▸ hsteps.conv_c x hx
    conv_step := proj_conv_step_step_eq x ▸ hsteps.conv_step x hx
    conv_pis := proj_conv_pis_step_eq x ▸ hsteps.conv_pis x hx
    conv_pis_c := proj_conv_pis_c_step_eq x ▸ hsteps.conv_pis_c x hx
    conv_pis_c_loop := proj_conv_pis_c_loop_step_eq x ▸ hsteps.conv_pis_c_loop x hx
    conv_spines := proj_conv_spines_step_eq x ▸ hsteps.conv_spines x hx
    conv_cold := proj_conv_cold_step_eq x ▸ hsteps.conv_cold x hx
    proof_irrelevant := proj_proof_irrelevant_step_eq x ▸ hsteps.proof_irrelevant x hx
    static_proof := proj_static_proof_step_eq x ▸ hsteps.static_proof x hx
    signature := proj_signature_step_eq x ▸ hsteps.signature x hx
    declared_signature := proj_declared_signature_step_eq x ▸ hsteps.declared_signature x hx
    telescope_signature := proj_telescope_signature_step_eq x ▸ hsteps.telescope_signature x hx
    telescope_signature_c := proj_telescope_signature_c_step_eq x ▸ hsteps.telescope_signature_c x hx
    conv_structure_eta := proj_conv_structure_eta_step_eq x ▸ hsteps.conv_structure_eta x hx
    conv_unit := proj_conv_unit_step_eq x ▸ hsteps.conv_unit x hx
  }

/-- Extracted concrete entry-point projections from `eval_mutual_sound`. -/
theorem eval_sound (W : EvalWorld) (h : StepOneSteps W) :
    EvalSpec W Kernel.nbe.Engine.eval :=
  proj_eval_mutual ▸ (eval_mutual_sound W h).eval

theorem infer_sound (W : EvalWorld) (h : StepOneSteps W) :
    InferSpec W Kernel.nbe.Engine.infer :=
  proj_infer_mutual ▸ (eval_mutual_sound W h).infer

theorem sort_level_sound (W : EvalWorld) (h : StepOneSteps W) :
    SortLevelSpec W Kernel.nbe.Engine.sort_level :=
  proj_sort_level_mutual ▸ (eval_mutual_sound W h).sort_level

theorem source_sort_level_sound (W : EvalWorld) (h : StepOneSteps W) :
    SourceSortLevelSpec W Kernel.nbe.Engine.source_sort_level :=
  proj_source_sort_level_mutual ▸ (eval_mutual_sound W h).source_sort_level

theorem conv_types_sound (W : EvalWorld) (h : StepOneSteps W) :
    ConvTypesSpec W Kernel.nbe.Engine.conv_types :=
  proj_conv_types_mutual ▸ (eval_mutual_sound W h).conv_types

theorem lam_domain_sound (W : EvalWorld) (h : StepOneSteps W) :
    LamDomainSpec W Kernel.nbe.Engine.lam_domain :=
  proj_lam_domain_mutual ▸ (eval_mutual_sound W h).lam_domain

theorem instantiate_sound (W : EvalWorld) (h : StepOneSteps W) :
    InstantiateSpec W Kernel.nbe.Engine.instantiate :=
  proj_instantiate_mutual ▸ (eval_mutual_sound W h).instantiate

/-- Bundle of the 18 outside-mutual checker specifications at world `W`. -/
structure StepOneOutsideSpecs (W : EvalWorld) : Prop where
  engineNew : EngineNewSpec W
  limitRecursion : LimitRecursionSpec W
  checkConstant : CheckConstantSpec W
  substRoot : SubstRootSpec W
  levelEq : LevelEqSpec W
  isLevelZero : IsLevelZeroSpec W
  evalTerm : EvalTermSpec W
  inferTerm : InferTermSpec W
  typesAgree : TypesAgreeSpec W
  quote : QuoteSpec W
  quoteBody : QuoteBodySpec W
  readBack : ReadBackSpec W
  checkTelescope : CheckTelescopeSpec W
  checkDeclType : CheckDeclTypeSpec W
  checkValue : CheckValueSpec W
  checkDeclValue : CheckDeclValueSpec W
  checkTyped : CheckTypedSpec W
  checkDecl : CheckDeclSpec W

/-! ### 2. `SliceStore.transport` Across `WorldCompat` -/

theorem TermsPrefixStable.trans {t₁ t₂ t₃ : Kernel.term.Terms}
    (h₁₂ : TermsPrefixStable t₁ t₂) (h₂₃ : TermsPrefixStable t₂ t₃) :
    TermsPrefixStable t₁ t₃ :=
  ⟨fun i nd h => h₂₃.1 i nd (h₁₂.1 i nd h),
   fun i md h => h₂₃.2.1 i md (h₁₂.2.1 i md h),
   fun i lv h => h₂₃.2.2 i lv (h₁₂.2.2 i lv h)⟩

theorem StepOneEvalExpr.hasNode {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneEvalExpr W env e) : ∃ nd, W.nodes e.val = some nd := by
  cases h with
  | bound hn => exact ⟨_, hn⟩
  | sort hn => exact ⟨_, hn⟩
  | constOpaque hn _ => exact ⟨_, hn⟩
  | pi hn _ _ _ => exact ⟨_, hn⟩

theorem StepOneInferExpr.hasNode {W : EvalWorld} {env : Kernel.env.Environment} {e : U32}
    (h : StepOneInferExpr W env e) : ∃ nd, W.nodes e.val = some nd := by
  cases h with
  | bound hn => exact ⟨_, hn⟩
  | sort hn => exact ⟨_, hn⟩
  | constMono hn => exact ⟨_, hn⟩
  | lam hn _ _ _ _ => exact ⟨_, hn⟩
  | pi hn _ _ _ _ => exact ⟨_, hn⟩
  | app hn _ _ _ _ _ => exact ⟨_, hn⟩

theorem StepOneEvalExpr.hasFree_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (he : StepOneEvalExpr W₁ env e)
    (hf : HasFree W₂.nodes e) : HasFree W₁.nodes e := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | constOpaque hn _ =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | pi hn _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | piDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hfd)
    | piBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hfb)
    | _ => simp_all

theorem StepOneInferExpr.hasFree_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (he : StepOneInferExpr W₁ env e)
    (hf : HasFree W₂.nodes e) : HasFree W₁.nodes e := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf <;> simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | lamDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hfd)
    | lamBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hfb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | piDom hn' hfd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hfd)
    | piBody hn' hfb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hfb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hf with
    | appL hn' hff =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hff)
    | appR hn' hfa =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hfa)
    | _ => simp_all

theorem StepOneEvalExpr.constIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e c : U32} (he : StepOneEvalExpr W₁ env e)
    (hc : ConstIn W₂.nodes e c) : ConstIn W₁.nodes e c := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | constOpaque hn _ =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | const hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .const hn
    | _ => simp_all
  | pi hn _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | piDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hcd)
    | piBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hcb)
    | _ => simp_all

theorem StepOneInferExpr.constIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e c : U32} (he : StepOneInferExpr W₁ env e)
    (hc : ConstIn W₂.nodes e c) : ConstIn W₁.nodes e c := by
  induction he with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | const hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .const hn
    | _ => simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | lamDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hcd)
    | lamBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hcb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | piDom hn' hcd =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hcd)
    | piBody hn' hcb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hcb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hc with
    | appL hn' hcf =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hcf)
    | appR hn' hca =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hca)
    | _ => simp_all

theorem StepOneInferExpr.looseIn_reflect {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} {i : Nat} (he : StepOneInferExpr W₁ env e)
    (hl : LooseIn W₂.nodes e i) : LooseIn W₁.nodes e i := by
  induction he generalizing i with
  | bound hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | bound hn' =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .bound hn
    | _ => simp_all
  | sort hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl <;> simp_all
  | constMono hn =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl <;> simp_all
  | lam hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | lamDom hn' hld =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamDom hn (ihd hld)
    | lamBody hn' hlb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .lamBody hn (ihb hlb)
    | _ => simp_all
  | pi hn _ _ _ _ ihd ihb =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | piDom hn' hld =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piDom hn (ihd hld)
    | piBody hn' hlb =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .piBody hn (ihb hlb)
    | _ => simp_all
  | app hn _ _ _ _ _ ihf iha =>
    have hn₂ := hW.nodesExt _ _ hn
    cases hl with
    | appL hn' hlf =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appL hn (ihf hlf)
    | appR hn' hla =>
      rw [hn₂] at hn'; cases Option.some.inj hn'
      exact .appR hn (iha hla)
    | _ => simp_all

theorem StepOneEvalExpr.monoWorld {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (h : StepOneEvalExpr W₁ env e) :
    StepOneEvalExpr W₂ env e := by
  induction h with
  | bound hn => exact .bound (hW.nodesExt _ _ hn)
  | sort hn => exact .sort (hW.nodesExt _ _ hn)
  | constOpaque hn hk => exact .constOpaque (hW.nodesExt _ _ hn) hk
  | @pi e d b hn hnf hd hb ihd ihb =>
    exact .pi (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneEvalExpr.pi hn hnf hd hb).hasFree_reflect hW hf)) ihd ihb

theorem StepOneInferExpr.monoWorld {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    (hW : WorldCompat W₁ W₂) {e : U32} (h : StepOneInferExpr W₁ env e) :
    StepOneInferExpr W₂ env e := by
  induction h with
  | bound hn => exact .bound (hW.nodesExt _ _ hn)
  | sort hn => exact .sort (hW.nodesExt _ _ hn)
  | constMono hn => exact .constMono (hW.nodesExt _ _ hn)
  | @lam e d b hn hnf hde hdi hbi ihd ihb =>
    exact .lam (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneInferExpr.lam hn hnf hde hdi hbi).hasFree_reflect hW hf))
      (hde.monoWorld hW) ihd ihb
  | @pi e d b hn hnf hde hdi hbi ihd ihb =>
    exact .pi (hW.nodesExt _ _ hn)
      (fun hf => hnf ((StepOneInferExpr.pi hn hnf hde hdi hbi).hasFree_reflect hW hf))
      (hde.monoWorld hW) ihd ihb
  | @app e f a hn hnf hne hf ha hae ihf iha =>
    refine .app (hW.nodesExt _ _ hn)
      (fun hf' => hnf ((StepOneInferExpr.app hn hnf hne hf ha hae).hasFree_reflect hW hf'))
      ?_ ihf iha (hae.monoWorld hW)
    intro d b hlam
    obtain ⟨nd, hnd⟩ := hf.hasNode
    have hnd₂ := hW.nodesExt _ _ hnd
    rw [hnd₂] at hlam
    cases Option.some.inj hlam
    exact hne d b hnd

/-- Transport of `SliceStore` across any monotone world step `WorldCompat W₁ W₂`. -/
theorem SliceStore.transport {W₁ W₂ : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} (hs : SliceStore W₁ env s) (hW : WorldCompat W₁ W₂) :
    SliceStore W₂ env s := by
  rcases hW.envExt with ⟨_, hEnv⟩
  have hres := hEnv.resolveExt
  refine ⟨fun i hi => ?_, hs.2⟩
  have h0 := hs.1 i hi
  cases hval : (s.vals.val[i]'hi).val with
  | Unused => trivial
  | «Sort» _ => trivial
  | Pi dom envId body =>
    simp only [hval] at h0 ⊢
    rcases h0 with ⟨hd, hb, hnfd, hnfb, hnfrd, hnfrb⟩
    refine ⟨hd.monoWorld hW, hb.monoWorld hW,
      fun hf => hnfd (hd.hasFree_reflect hW hf),
      fun hf => hnfb (hb.hasFree_reflect hW hf),
      fun cname hc hget => ?_,
      fun cname hc hget => ?_⟩
    · obtain ⟨occ, hocc⟩ := hnfrd cname (hd.constIn_reflect hW hc) hget
      exact ⟨occ, hres cname occ hocc⟩
    · obtain ⟨occ, hocc⟩ := hnfrb cname (hb.constIn_reflect hW hc) hget
      exact ⟨occ, hres cname occ hocc⟩
  | LamType dom envId body =>
    simp only [hval] at h0 ⊢
    rcases h0 with ⟨hb, hnfb, hnfrb, hrig⟩
    refine ⟨hb.monoWorld hW,
      fun hf => hnfb (hb.hasFree_reflect hW hf),
      fun cname hc hget => ?_,
      fun k sub get hden j u hj hloose hget =>
        hrig k sub get hden j u hj (hb.looseIn_reflect hW hloose) hget⟩
    obtain ⟨occ, hocc⟩ := hnfrb cname (hb.constIn_reflect hW hc) hget
    exact ⟨occ, hres cname occ hocc⟩
  | Neutral hd sp =>
    simp only [hval] at h0 ⊢
    cases hd with
    | Var _ _ => exact h0
    | Const cname lsIdx cls =>
      cases cls with
      | Opaque =>
        rcases h0 with ⟨hsp, hls, hnoFut⟩
        exact ⟨hsp, hls, fun hget => let ⟨occ, hocc⟩ := hnoFut hget; ⟨occ, hres cname occ hocc⟩⟩
      | _ => exact h0
    | _ => exact h0
  | Lam _ _ _ => simp only [hval] at h0 ⊢
  | Nat _ => simp only [hval] at h0 ⊢
  | Str _ => simp only [hval] at h0 ⊢

/-! ### 3. Guard Discharge for the Five Concrete Step-One Payloads -/

private theorem sort_no_free {W : EvalWorld} {e l : U32} (h : W.nodes e.val = some (.«Sort» l)) :
    ¬ HasFree W.nodes e := by
  intro hf; cases hf <;> simp_all

private theorem sort_closed {W : EvalWorld} {e l : U32} (h : W.nodes e.val = some (.«Sort» l)) :
    ∀ i, ¬ LooseIn W.nodes e i := by
  intro i hl; cases hl <;> simp_all

private theorem sort_no_future {W : EvalWorld} {env : Kernel.env.Environment} {e l : U32}
    (h : W.nodes e.val = some (.«Sort» l)) : NoFutureRefs W env e := by
  intro c hc; cases hc <;> simp_all

private theorem pi_sorts_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {ePi eDom eBody l₁ l₂ : U32}
    (hPi : W.nodes ePi.val = some (.Pi eDom eBody))
    (hDom : W.nodes eDom.val = some (.«Sort» l₁))
    (hBody : W.nodes eBody.val = some (.«Sort» l₂)) :
    StepOneEvalExpr W env ePi ∧
    StepOneInferExpr W env ePi ∧
    ¬ HasFree W.nodes ePi ∧
    NoFutureRefs W env ePi ∧
    (∀ i, ¬ LooseIn W.nodes ePi i) := by
  have hnf : ¬ HasFree W.nodes ePi := by
    intro hf
    cases hf with
    | piDom hn hfd => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_free hDom hfd
    | piBody hn hfb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_free hBody hfb
    | _ => simp_all
  refine ⟨.pi hPi hnf (.sort hDom) (.sort hBody),
    .pi hPi hnf (.sort hDom) (.sort hDom) (.sort hBody),
    hnf, ?_, ?_⟩
  · intro c hc
    cases hc with
    | piDom hn hcd => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_future hDom c hcd
    | piBody hn hcb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_no_future hBody c hcb
    | _ => simp_all
  · intro i hl
    cases hl with
    | piDom hn hld => rw [hPi] at hn; cases Option.some.inj hn; exact sort_closed hDom i hld
    | piBody hn hlb => rw [hPi] at hn; cases Option.some.inj hn; exact sort_closed hBody (i + 1) hlb
    | _ => simp_all

private theorem lam_id_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {eLam eDom eB0 l : U32}
    (hLam : W.nodes eLam.val = some (.Lam eDom eB0))
    (hDom : W.nodes eDom.val = some (.«Sort» l))
    (hB0 : W.nodes eB0.val = some (.Bound 0#u32)) :
    StepOneInferExpr W env eLam ∧
    ¬ HasFree W.nodes eLam ∧
    NoFutureRefs W env eLam ∧
    (∀ i, ¬ LooseIn W.nodes eLam i) := by
  have hnf : ¬ HasFree W.nodes eLam := by
    intro hf
    cases hf with
    | lamDom hn hfd => rw [hLam] at hn; cases Option.some.inj hn; exact sort_no_free hDom hfd
    | lamBody hn hfb => rw [hLam] at hn; cases Option.some.inj hn; cases hfb <;> simp_all
    | _ => simp_all
  refine ⟨.lam hLam hnf (.sort hDom) (.sort hDom) (.bound hB0), hnf, ?_, ?_⟩
  · intro c hc
    cases hc with
    | lamDom hn hcd => rw [hLam] at hn; cases Option.some.inj hn; exact sort_no_future hDom c hcd
    | lamBody hn hcb => rw [hLam] at hn; cases Option.some.inj hn; cases hcb <;> simp_all
    | _ => simp_all
  · intro i hl
    cases hl with
    | lamDom hn hld => rw [hLam] at hn; cases Option.some.inj hn; exact sort_closed hDom i hld
    | lamBody hn hlb =>
      rw [hLam] at hn; cases Option.some.inj hn
      have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      generalize hj : i + 1 = j at hlb hne
      cases hlb with
      | bound hn' =>
        rw [hB0] at hn'; cases Option.some.inj hn'
        exact hne rfl
      | _ => simp_all
    | _ => simp_all

private theorem app_consts_guards {W : EvalWorld} {env : Kernel.env.Environment}
    {eApp eF eA cF cA : U32}
    (hApp : W.nodes eApp.val = some (.App eF eA))
    (hF : W.nodes eF.val = some (.Const cF none))
    (hA : W.nodes eA.val = some (.Const cA none))
    (hAOpaque : ∀ d, Kernel.env.Environment.get env cA = Result.ok (core.result.Result.Ok d) →
      d.kind = .Axiom ∨ d.kind = .Opaque)
    (hFRes : (∃ d, Kernel.env.Environment.get env cF = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cF = some occ)
    (hARes : (∃ d, Kernel.env.Environment.get env cA = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cA = some occ) :
    StepOneInferExpr W env eApp ∧
    ¬ HasFree W.nodes eApp ∧
    NoFutureRefs W env eApp ∧
    (∀ i, ¬ LooseIn W.nodes eApp i) := by
  have hnf : ¬ HasFree W.nodes eApp := by
    intro hf
    cases hf with
    | appL hn hff => rw [hApp] at hn; cases Option.some.inj hn; cases hff <;> simp_all
    | appR hn hfa => rw [hApp] at hn; cases Option.some.inj hn; cases hfa <;> simp_all
    | _ => simp_all
  refine ⟨.app hApp hnf (fun _ _ hlam => by rw [hF] at hlam; cases hlam)
    (.constMono hF) (.constMono hA) (.constOpaque hA hAOpaque), hnf, ?_, ?_⟩
  · intro c hc hget
    cases hc with
    | appL hn hcf =>
      rw [hApp] at hn; cases Option.some.inj hn
      cases hcf with
      | const hn' => rw [hF] at hn'; cases Option.some.inj hn'; exact hFRes hget
      | _ => simp_all
    | appR hn hca =>
      rw [hApp] at hn; cases Option.some.inj hn
      cases hca with
      | const hn' => rw [hA] at hn'; cases Option.some.inj hn'; exact hARes hget
      | _ => simp_all
    | _ => simp_all
  · intro i hl
    cases hl with
    | appL hn hlf => rw [hApp] at hn; cases Option.some.inj hn; cases hlf <;> simp_all
    | appR hn hla => rw [hApp] at hn; cases Option.some.inj hn; cases hla <;> simp_all
    | _ => simp_all

/-! ### 4. Boundary Derivation (`EnvDeclSound.snocAxiom`, `snocDef`, `StepOneEnvDecls.snoc`) -/

/-- Purely structural/physical boundary facts for installing one monomorphic constant declaration
(`axiom` or `def`) at `W₀.withArenas t₁ ⟶ W₁`: `W₁` extends `W₀`'s logical environment, agrees
with `t₁` on arenas, adds only `cNew ↦ occNew` to `resolve`, maps `occNew` to
`.const kindNew 0 ηNew`, keeps `.const` coords, and installs the `ExprDenotes` type of `dNew.ty`
at `ηNew`. Contains no typing judgments. -/
structure ConstInstallFacts (W₀ W₁ : EvalWorld) (t₁ : Kernel.term.Terms)
    (env : Kernel.env.Environment) (cNew : U32) (occNew : Occurrence)
    (dNew : Kernel.env.Decl) (kindNew : ConstKind) (ηNew : Head W₁.ζ (.const kindNew 0)) : Prop where
  compat : WorldCompat (W₀.withArenas t₁) W₁
  nodesEq : ∀ i, arenaCell t₁.scope.nodes i = W₁.nodes i
  metaEq : ∀ i, arenaCell t₁.scope.meta i = W₁.meta i
  srcLevelsEq : ∀ i, arenaCell t₁.u.levels i = W₁.srcLevels i
  psEq : W₁.ps = W₀.ps
  unsafeEq : W₁.unsafe_ = W₀.unsafe_
  partialEq : W₁.partial_ = W₀.partial_
  envRow : Kernel.env.Environment.get env cNew = Result.ok (core.result.Result.Ok dNew)
  resolveOnlyNew : ∀ n occ, W₁.B.resolve n = some occ →
    W₀.B.resolve n = some occ ∨ (n = cNew ∧ occ = occNew)
  coordNew : W₁.B.coord occNew = some (.const kindNew 0 ηNew)
  constCoordsNew : ∀ o rc, W₁.B.coord o = some rc → ∃ k nl η, rc = .const k nl η
  installedType : ∀ (ext : W₀.E.as ⟶ W₁.E.as), EnvCompat (W₀.withArenas t₁) W₁ ext →
    ∀ ty₀ : Expr W₀.ζ 0 0,
      ExprDenotes W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels List.nil List.nodup_nil .nil (fun _ => none)
        dNew.ty ty₀ →
      (W₁.E.get ηNew).constType = ty₀.map ext.sigs

/-- Derive `StepOneEnvDecls W₁ env` from `StepOneEnvDecls W₀ env` plus structural installation
facts for one new constant row `cNew`. -/
theorem StepOneEnvDecls.snoc {W₀ W₁ : EvalWorld} {t₀ t₁ : Kernel.term.Terms}
    {env : Kernel.env.Environment} {cNew : U32} {occNew : Occurrence}
    {dNew : Kernel.env.Decl} {kindNew : ConstKind} {ηNew : Head W₁.ζ (.const kindNew 0)}
    (hDecls₀ : StepOneEnvDecls W₀ env)
    (hNodes₀ : ∀ i, arenaCell t₀.scope.nodes i = W₀.nodes i)
    (hMeta₀ : ∀ i, arenaCell t₀.scope.meta i = W₀.meta i)
    (hSrcLev₀ : ∀ i, arenaCell t₀.u.levels i = W₀.srcLevels i)
    (ht01 : TermsPrefixStable t₀ t₁)
    (hInst : ConstInstallFacts W₀ W₁ t₁ env cNew occNew dNew kindNew ηNew)
    (hNewParams : dNew.params.val = [])
    (hNewEval : StepOneEvalExpr W₀ env dNew.ty)
    (hNewKind : dNew.kind = .Axiom ∨ dNew.kind = .Opaque ∨ ∃ v h, dNew.kind = .Definition v h) :
    StepOneEnvDecls W₁ env := by
  have hW01 : WorldCompat W₀ W₁ :=
    (WorldCompat.ofTermsExtends hNodes₀ hMeta₀ hSrcLev₀ ht01.1 ht01.2.1 ht01.2.2).trans
      hInst.compat
  refine ⟨hInst.constCoordsNew, fun n d occ hget hres => ?_⟩
  rcases hInst.resolveOnlyNew n occ hres with hres₀ | ⟨rfl, rfl⟩
  · obtain ⟨hp, hev, hk⟩ := hDecls₀.2 n d occ hget hres₀
    exact ⟨hp, hev.monoWorld hW01, hk⟩
  · have hdEq : d = dNew := by
      simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using hget.symm.trans hInst.envRow
    subst hdEq
    exact ⟨hNewParams, hNewEval.monoWorld hW01, hNewKind⟩

/-- Derive `EnvDeclSound W₁ env` at a boundary `W₀ → W₁` from `EnvDeclSound W₀ env`,
`StepOneEnvDecls W₀ env`, the previous step's `CheckDeclPost`, and purely structural installation
facts (`ConstInstallFacts`). No typing judgment is assumed at the boundary. -/
theorem EnvDeclSound.snocConst {W₀ W₁ : EvalWorld} {t₀ t₁ : Kernel.term.Terms}
    {env : Kernel.env.Environment} {cNew : U32} {occNew : Occurrence}
    {dNew : Kernel.env.Decl} {valNew : Option U32} {kindNew : ConstKind}
    {ηNew : Head W₁.ζ (.const kindNew 0)}
    (hDecl₀ : EnvDeclSound W₀ env)
    (hDecls₀ : StepOneEnvDecls W₀ env)
    (hConstCoords₀ : ∀ o rc, W₀.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    (hNodes₀ : ∀ i, arenaCell t₀.scope.nodes i = W₀.nodes i)
    (hMeta₀ : ∀ i, arenaCell t₀.scope.meta i = W₀.meta i)
    (hSrcLev₀ : ∀ i, arenaCell t₀.u.levels i = W₀.srcLevels i)
    (ht01 : TermsPrefixStable t₀ t₁)
    (hW₀ps : W₀.ps = [])
    (hNewParams : dNew.params.val = [])
    (hNewEval : StepOneEvalExpr W₀ env dNew.ty)
    (hPost : CheckDeclPost W₀ dNew valNew false)
    (hInst : ConstInstallFacts W₀ W₁ t₁ env cNew occNew dNew kindNew ηNew) :
    EnvDeclSound W₁ env := by
  have hW01 : WorldCompat W₀ W₁ :=
    (WorldCompat.ofTermsExtends hNodes₀ hMeta₀ hSrcLev₀ ht01.1 ht01.2.1 ht01.2.2).trans
      hInst.compat
  rcases hInst.compat.envExt with ⟨ext, hEnv⟩
  have hNodesExt : ∀ i nd, W₀.nodes i = some nd → W₁.nodes i = some nd := hW01.nodesExt
  have hSrcExt : ∀ i lv, W₀.srcLevels i = some lv → W₁.srcLevels i = some lv := hW01.srcLevelsExt
  have hEnv01 : EnvCompat W₀ W₁ ext :=
    ⟨hEnv.headRules, hEnv.preEq, hEnv.resolveExt, hEnv.coordExt, hEnv.supportEq, hEnv.indDecorExt⟩
  have hK₀ := W₀.hK
  have hK₁ := W₁.hK
  intro n d occ hget hres huns hpar
  rcases hInst.resolveOnlyNew n occ hres with hres₀ | ⟨rfl, rfl⟩
  · -- Old row: weaken from `W₀` along `ext : W₀.E.as ⟶ W₁.E.as`.
    obtain ⟨hdp, hevOld, _⟩ := hDecls₀.2 n d occ hget hres₀
    obtain ⟨rc, hnd, ty₀, u, hco, hden, hty, hinstOld⟩ :=
      hDecl₀ n d occ hget hres₀ (hInst.unsafeEq ▸ huns) (hInst.unsafeEq ▸ hpar)
    obtain ⟨ck, nl, η, rfl⟩ := hConstCoords₀ occ rc hco
    have hden₁ : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels d.params.val hnd .nil
        (fun _ => none) d.ty (ty₀.map ext.sigs) :=
      ExprDenotes.mono_world_eval hEnv01 hNodesExt hSrcExt hConstCoords₀ hevOld hden
    have hty₁ : W₁.E[.nil] ⊢[W₁.K] ty₀.map ext.sigs : .sort u := by
      rw [hK₁]; rw [hK₀] at hty
      exact Defeq.map ext hty
    refine ⟨(RoleCoord.const ck nl η).map ext.sigs, hnd, ty₀.map ext.sigs, u,
      hEnv01.coordExt occ _ hco, hden₁, hty₁, fun ls hlen => ?_⟩
    -- Note `d.params.val = []` from `StepOneEnvDecls`, so `ls = []` and `nl = 0`.
    have hdpLen : d.params.val.length = 0 := by rw [hdp]; rfl
    have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hlsNil
    obtain ⟨t, hdenC, htyC⟩ := hinstOld ([] : List (Level W₀.ps.length)) (by simp [hdpLen])
    have hnl : nl = 0 := by
      simp only [denoteCoord, listToFinFun, List.length_nil] at hdenC
      split at hdenC
      · omega
      · cases hdenC
    subst hnl
    have htEq : t = .const η Fin.elim0 := by
      simp only [denoteCoord, listToFinFun, List.length_nil, ↓reduceDIte, Option.map_some,
        Option.some.injEq] at hdenC
      rw [← hdenC]
      congr 1; funext i; exact Fin.elim0 i
    subst htEq
    refine ⟨.const (η.map ext.sigs) Fin.elim0, ?_, ?_⟩
    · simp only [denoteCoord, RoleCoord.map, listToFinFun, List.length_nil, ↓reduceDIte,
        Option.map_some, Option.some.injEq]
      congr 1; funext i; exact Fin.elim0 i
    · rw [hK₁]; rw [hK₀] at htyC
      have hconstMap : (Expr.const η (Fin.elim0 : Param 0 → Level W₀.ps.length) :
          Expr W₀.ζ W₀.ps.length 0).map ext.sigs =
          Expr.const (η.map ext.sigs) Fin.elim0 := rfl
      have hinstMap : (ty₀{fun i : Param d.params.val.length =>
          ([] : List (Level W₀.ps.length))[i.val]'(by have := i.isLt; omega)}).map ext.sigs =
          (ty₀.map ext.sigs){fun i : Param d.params.val.length =>
            ([] : List (Level W₀.ps.length))[i.val]'(by have := i.isLt; omega)} :=
        Expr.map_instL ext.sigs _ ty₀
      have hm : W₁.E[.nil] ⊢ (.const (η.map ext.sigs) Fin.elim0 : Expr W₁.ζ W₀.ps.length 0) :
          (ty₀.map ext.sigs){fun i : Param d.params.val.length =>
            ([] : List (Level W₀.ps.length))[i.val]'(by have := i.isLt; omega)} := by
        have hm0 := Defeq.map ext htyC
        rwa [hconstMap, hinstMap] at hm0
      have hinst := DefeqR.instLevel (fun _ : Param W₀.ps.length => (Level.zero : Level W₁.ps.length)) hm
      have hconstInst : Expr.instL (fun _ : Param W₀.ps.length => (Level.zero : Level W₁.ps.length))
          (Expr.const (η.map ext.sigs) Fin.elim0 : Expr W₁.ζ W₀.ps.length 0) =
          Expr.const (η.map ext.sigs) Fin.elim0 := by
        change Expr.const _ _ = Expr.const _ _
        congr 1; funext i; exact i.elim0
      have htyEq : Expr.instL (fun _ : Param W₀.ps.length => (Level.zero : Level W₁.ps.length))
          ((ty₀.map ext.sigs).instL (fun i : Param d.params.val.length =>
            ([] : List (Level W₀.ps.length))[i.val]'(by have := i.isLt; omega))) =
          (ty₀.map ext.sigs).instL (fun i : Param d.params.val.length =>
            ([] : List (Level W₁.ps.length))[i.val]'(by have := i.isLt; omega)) := by
        simpa only [InstLevel.inst] using
          (Expr.instL_instL (fun i : Param d.params.val.length =>
              ([] : List (Level W₀.ps.length))[i.val]'(by have := i.isLt; omega))
            (fun _ : Param W₀.ps.length => (Level.zero : Level W₁.ps.length))
            (ty₀.map ext.sigs)).trans
            (by congr 1; funext i; have := i.isLt; omega)
      dsimp only [InstLevel.inst] at hinst
      rw [hconstInst, htyEq] at hinst
      exact hinst
  · -- New row `cNew`: derive typing in `W₁` from Step's own `CheckDeclPost W₀` + `Defeq.constDF`.
    have hdEq : d = dNew := by
      simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using hget.symm.trans hInst.envRow
    subst d
    obtain ⟨A, u, htrTy, htyA, _, _⟩ := hPost.toStepDeclReads
    have hnd : dNew.params.val.Nodup := by rw [hNewParams]; exact List.nodup_nil
    have hcast0 : ∀ {ps : List U32} (hps : ps = []) (hndp : ps.Nodup)
        (e' : Expr W₀.ζ ps.length 0) (u' : Level ps.length),
        ExprDenotes W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels ps hndp .nil (fun _ => none) dNew.ty e' →
        (W₀.E[.nil] ⊢[W₀.K] e' : .sort u') →
        ∃ (A₀ : Expr W₀.ζ 0 0) (u₀ : Level 0),
          ExprDenotes W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels List.nil List.nodup_nil .nil
            (fun _ => none) dNew.ty A₀ ∧
          (W₀.E[.nil] ⊢[W₀.K] A₀ : .sort u₀) := by
      intro ps hps hndp e' u' hd ht
      subst hps
      exact ⟨e', u', hd, ht⟩
    obtain ⟨A₀, u₀, hden₀, htyA₀⟩ := hcast0 hW₀ps W₀.hnodup A u htrTy.1 htyA
    have hden₁_nil : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil .nil
        (fun _ => none) dNew.ty (A₀.map ext.sigs) :=
      ExprDenotes.mono_world_eval hEnv01 hNodesExt hSrcExt hConstCoords₀ hNewEval hden₀
    have htyA₁_nil : W₁.E[.nil] ⊢[W₁.K] A₀.map ext.sigs : .sort u₀ := by
      rw [hK₁]; rw [hK₀] at htyA₀
      exact Defeq.map ext htyA₀
    have hconstTy : (W₁.E.get ηNew).constType = A₀.map ext.sigs :=
      hInst.installedType ext hEnv A₀ hden₀
    have hfinish : ∀ (ps : List U32) (hps : ps = []),
        ∃ (rc : RoleCoord (ζ := W₁.ζ)) (hnd : ps.Nodup) (ty₁ : Expr W₁.ζ ps.length 0) (u₁ : Level ps.length),
          W₁.B.coord occ = some rc ∧
          ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels ps hnd .nil (fun _ => none) dNew.ty ty₁ ∧
          (W₁.E[.nil] ⊢[W₁.K] ty₁ : .sort u₁) ∧
          (∀ (ls : List (Level W₁.ps.length)) (hlen : ls.length = ps.length),
            ∃ t : Expr W₁.ζ W₁.ps.length 0,
              denoteCoord W₁.E W₁.B rc ls = some t ∧
              (W₁.E[.nil] ⊢[W₁.K] t : ty₁{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)})) := by
      intro ps hps
      subst hps
      refine ⟨.const kindNew 0 ηNew, List.nodup_nil, A₀.map ext.sigs, u₀,
        hInst.coordNew, hden₁_nil, htyA₁_nil, fun ls hlen => ?_⟩
      have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hlsNil
      refine ⟨.const ηNew Fin.elim0, ?_, ?_⟩
      · simp only [denoteCoord, listToFinFun, List.length_nil, ↓reduceDIte, Option.map_some,
          Option.some.injEq]
        congr 1; funext i; exact i.elim0
      · rw [hK₁]
        have hwk0 : ∀ (e : Expr W₁.ζ W₁.ps.length 0), e.wkClosed (n := 0) = e := fun e => by
          simp [Expr.wkClosed]
        have hct : W₁.E[.nil] ⊢ ((W₁.E.get ηNew).constType{(Fin.elim0 : Param 0 → Level W₁.ps.length)}).wkClosed :
            .sort (u₀{(Fin.elim0 : Param 0 → Level W₁.ps.length)}) := by
          rw [hconstTy, hwk0]
          rw [hK₁] at htyA₁_nil
          exact DefeqR.instLevel (Fin.elim0 : Param 0 → Level W₁.ps.length) htyA₁_nil
        have hcdf := Defeq.constDF (η := ηNew) (ls := (Fin.elim0 : Param 0 → Level W₁.ps.length)) hct
        rw [hconstTy, hwk0] at hcdf
        convert hcdf using 1
        congr 1; funext i; exact i.elim0
    exact hfinish dNew.params.val hNewParams

/-- Specialization of `EnvDeclSound.snocConst` for installing an axiom (e.g. `P`). -/
theorem EnvDeclSound.snocAxiom {W₀ W₁ : EvalWorld} {t₀ t₁ : Kernel.term.Terms}
    {env : Kernel.env.Environment} {cNew : U32} {occNew : Occurrence}
    {dNew : Kernel.env.Decl} {ηNew : Head W₁.ζ (.const .axiom 0)}
    (hDecl₀ : EnvDeclSound W₀ env) (hDecls₀ : StepOneEnvDecls W₀ env)
    (hConstCoords₀ : ∀ o rc, W₀.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    (hNodes₀ : ∀ i, arenaCell t₀.scope.nodes i = W₀.nodes i)
    (hMeta₀ : ∀ i, arenaCell t₀.scope.meta i = W₀.meta i)
    (hSrcLev₀ : ∀ i, arenaCell t₀.u.levels i = W₀.srcLevels i)
    (ht01 : TermsPrefixStable t₀ t₁) (hW₀ps : W₀.ps = [])
    (hNewParams : dNew.params.val = []) (hNewEval : StepOneEvalExpr W₀ env dNew.ty)
    (hPost : CheckDeclPost W₀ dNew none false)
    (hInst : ConstInstallFacts W₀ W₁ t₁ env cNew occNew dNew .axiom ηNew) :
    EnvDeclSound W₁ env :=
  EnvDeclSound.snocConst hDecl₀ hDecls₀ hConstCoords₀ hNodes₀ hMeta₀ hSrcLev₀ ht01 hW₀ps
    hNewParams hNewEval hPost hInst

/-- Specialization of `EnvDeclSound.snocConst` for installing a definition (e.g. `idProp`). -/
theorem EnvDeclSound.snocDef {W₀ W₁ : EvalWorld} {t₀ t₁ : Kernel.term.Terms}
    {env : Kernel.env.Environment} {cNew : U32} {occNew : Occurrence}
    {dNew : Kernel.env.Decl} {valNew : U32} {ηNew : Head W₁.ζ (.const .def 0)}
    (hDecl₀ : EnvDeclSound W₀ env) (hDecls₀ : StepOneEnvDecls W₀ env)
    (hConstCoords₀ : ∀ o rc, W₀.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    (hNodes₀ : ∀ i, arenaCell t₀.scope.nodes i = W₀.nodes i)
    (hMeta₀ : ∀ i, arenaCell t₀.scope.meta i = W₀.meta i)
    (hSrcLev₀ : ∀ i, arenaCell t₀.u.levels i = W₀.srcLevels i)
    (ht01 : TermsPrefixStable t₀ t₁) (hW₀ps : W₀.ps = [])
    (hNewParams : dNew.params.val = []) (hNewEval : StepOneEvalExpr W₀ env dNew.ty)
    (hPost : CheckDeclPost W₀ dNew (some valNew) false)
    (hInst : ConstInstallFacts W₀ W₁ t₁ env cNew occNew dNew .def ηNew) :
    EnvDeclSound W₁ env :=
  EnvDeclSound.snocConst hDecl₀ hDecls₀ hConstCoords₀ hNodes₀ hMeta₀ hSrcLev₀ ht01 hW₀ps
    hNewParams hNewEval hPost hInst

/-! ### 5. Constructing Worlds (`EvalWorld.seed`, `snocAxiom`, `snocDef`) & Threaded Three-Row Assembly -/

private theorem head_map_position {ζ₁ ζ₂ : Sigs} {sig : Sig}
    (p : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) : (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step _ ih => exact ih

private theorem roleCoord_map_entryIndex {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) (rc : RoleCoord (ζ := ζ₁)) :
    (rc.map p).entryIndex = rc.entryIndex := by
  cases rc <;> exact head_map_position p _

private theorem sigs_prefix_length_le {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) : ζ₁.length ≤ ζ₂.length := by
  induction p with
  | refl => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

/-- Initial empty logical world seeded with the private `PUnit` block (`punitEnv_wf`), empty
binding table (`resolve = fun _ => none`), monomorphic scope (`ps = []`), safe/total mode, and
arenas read directly from `t₀`. Contains zero typing assumptions. -/
noncomputable abbrev EvalWorld.seed (t₀ : Kernel.term.Terms) : EvalWorld where
  ζ := punitSigs
  E := punitEnv
  hE := punitEnv_wf
  K := .all
  hK := rfl
  pre := Env.Prefix.refl
  B := {
    resolve := fun _ => none
    coord := fun _ => none
    indDecor := fun _ => none
    coordInj := fun _ _ _ h => by cases h
    seedPriv := fun _ _ h => by cases h
    support := fun _ => none
  }
  nodes := arenaCell t₀.scope.nodes
  «meta» := arenaCell t₀.scope.meta
  srcLevels := arenaCell t₀.u.levels
  ps := []
  hnodup := List.nodup_nil
  unsafe_ := false
  partial_ := false

private theorem roleCoord_map_step_ne_here {ζ : Sigs} {k : ConstKind}
    (rc : RoleCoord (ζ := ζ)) :
    rc.map (Sigs.Prefix.step (sig := .const k 0) Sigs.Prefix.refl) ≠
      RoleCoord.const k 0 Head.here := by
  intro h
  cases rc with
  | const k' nl' η =>
    simp only [RoleCoord.map, Head.map, RoleCoord.const.injEq] at h
    rcases h with ⟨rfl, rfl, hη⟩
    cases (eq_of_heq hη)
  | ind _ _ | ctor _ _ _ | recr _ _ | quotTy _ | quotMk _ | quotLift _ | quotInd _ =>
    simp [RoleCoord.map] at h

private theorem roleCoord_map_step_inj {ζ : Sigs} {sig : Sig}
    {rc₁ rc₂ : RoleCoord (ζ := ζ)}
    (h : rc₁.map (Sigs.Prefix.step (sig := sig) Sigs.Prefix.refl) =
         rc₂.map (Sigs.Prefix.step (sig := sig) Sigs.Prefix.refl)) :
    rc₁ = rc₂ := by
  cases rc₁ <;> cases rc₂ <;> simp only [RoleCoord.map, Head.map] at h
  all_goals try cases h
  all_goals try rfl

/-- Construct the extended `EvalWorld` after installing one monomorphic constant entry (`axiom` or
`def`), deriving `EnvWF` of the extended environment from `hEntry : EntryWF W.E entry`. -/
noncomputable abbrev EvalWorld.snocConstWorld (W : EvalWorld) (t' : Kernel.term.Terms)
    (cNew : U32) (occNew : Occurrence) (kindNew : ConstKind)
    (entry : Entry W.ζ (.const kindNew 0))
    (hEntry : EntryWF W.E entry)
    (_hNoInd : ∀ {ι} (η : Head W.ζ (.inductive ι)), W.B.indDecor η = none) : EvalWorld where
  ζ := W.ζ.snoc (.const kindNew 0)
  E := W.E.snoc entry
  hE := EnvWF.snoc W.hE hEntry
  K := .all
  hK := rfl
  pre := Env.Prefix.step W.pre
  B := {
    resolve := fun n => if n = cNew then some occNew else W.B.resolve n
    coord := fun o => if o = occNew then some (.const kindNew 0 .here)
      else (W.B.coord o).map (RoleCoord.map (Sigs.Prefix.step Sigs.Prefix.refl))
    indDecor := fun _ => none
    coordInj := fun o₁ o₂ rc h₁ h₂ => by
      by_cases ho1 : o₁ = occNew <;> by_cases ho2 : o₂ = occNew
      · exact ho1.trans ho2.symm
      · simp only [ho1, ↓reduceIte, Option.some.injEq] at h₁
        simp only [ho2, ↓reduceIte, Option.map_eq_some_iff] at h₂
        obtain ⟨rc₂, _, hrc₂⟩ := h₂
        exact (roleCoord_map_step_ne_here rc₂ (hrc₂.trans h₁.symm)).elim
      · simp only [ho1, ↓reduceIte, Option.map_eq_some_iff] at h₁
        simp only [ho2, ↓reduceIte, Option.some.injEq] at h₂
        obtain ⟨rc₁, _, hrc₁⟩ := h₁
        exact (roleCoord_map_step_ne_here rc₁ (hrc₁.trans h₂.symm)).elim
      · simp only [ho1, ho2, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
        obtain ⟨rc₁, hc₁, hr₁⟩ := h₁
        obtain ⟨rc₂, hc₂, hr₂⟩ := h₂
        have heq := roleCoord_map_step_inj (hr₁.trans hr₂.symm)
        subst heq
        exact W.B.coordInj o₁ o₂ rc₁ hc₁ hc₂
    seedPriv := fun o rc ho => by
      have hseedPos : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
          (Env.Prefix.step (entry := entry) W.pre).sigs).position = 0 := by
        rw [head_map_position]; rfl
      rw [hseedPos]
      by_cases hoo : o = occNew
      · simp only [hoo, ↓reduceIte, Option.some.injEq] at ho
        subst ho
        change W.ζ.length ≠ 0
        have hle := sigs_prefix_length_le W.pre.sigs
        have hp : punitSigs.length = 1 := rfl
        omega
      · simp only [hoo, ↓reduceIte, Option.map_eq_some_iff] at ho
        obtain ⟨rc₀, hc₀, rfl⟩ := ho
        rw [roleCoord_map_entryIndex]
        have hp := W.B.seedPriv o rc₀ hc₀
        rwa [head_map_position] at hp
    support := W.B.support
  }
  nodes := arenaCell t'.scope.nodes
  «meta» := arenaCell t'.scope.meta
  srcLevels := arenaCell t'.u.levels
  ps := W.ps
  hnodup := W.hnodup
  unsafe_ := W.unsafe_
  partial_ := W.partial_

private theorem sigs_prefix_self_eq_refl : ∀ {ζ : Sigs} (p : ζ ⟶ ζ), p = Sigs.Prefix.refl := by
  intro ζ p
  cases p with
  | refl => rfl
  | step p' =>
    have h := sigs_prefix_length_le p'
    simp [Sigs.length] at h

private theorem sigs_prefix_snoc_eq_step {ζ : Sigs} {sig : Sig}
    (p : ζ ⟶ ζ.snoc sig) : p = Sigs.Prefix.step Sigs.Prefix.refl := by
  cases p with
  | step p' => exact congrArg Sigs.Prefix.step (sigs_prefix_self_eq_refl p')

/-- Structural `ConstInstallFacts` for `EvalWorld.snocConstWorld`, proved directly from the
construction with zero typing assumptions. -/
theorem EvalWorld.snocConstWorld_installFacts
    (W : EvalWorld) (t' : Kernel.term.Terms) (env : Kernel.env.Environment)
    (cNew : U32) (occNew : Occurrence) (dNew : Kernel.env.Decl) (kindNew : ConstKind)
    (entry : Entry W.ζ (.const kindNew 0))
    (hEntry : EntryWF W.E entry)
    (hNoInd : ∀ {ι} (η : Head W.ζ (.inductive ι)), W.B.indDecor η = none)
    (hConstCoords : ∀ o rc, W.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    (hEnvRow : Kernel.env.Environment.get env cNew = Result.ok (core.result.Result.Ok dNew))
    (hResFresh : W.B.resolve cNew = none)
    (hCoordFresh : W.B.coord occNew = none)
    (hEvalTy : StepOneEvalExpr W env dNew.ty)
    (hTyDen : ∃ A₀ : Expr W.ζ 0 0,
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dNew.ty A₀ ∧
      entry.constType = A₀) :
    ConstInstallFacts W (W.snocConstWorld t' cNew occNew kindNew entry hEntry hNoInd)
      t' env cNew occNew dNew kindNew .here := by
  let W₁ := W.snocConstWorld t' cNew occNew kindNew entry hEntry hNoInd
  have hEnvC : EnvCompat (W.withArenas t') W₁ (Env.Prefix.step .refl) := {
    headRules := fun _ _ _ => trivial
    preEq := rfl
    resolveExt := fun n occ h => by
      dsimp only [EvalWorld.withArenas] at h
      have hne : n ≠ cNew := fun heq => by subst heq; rw [hResFresh] at h; cases h
      simp [W₁, hne, h]
    coordExt := fun o rc h => by
      dsimp only [EvalWorld.withArenas] at h
      have hne : o ≠ occNew := fun heq => by subst heq; rw [hCoordFresh] at h; cases h
      simp only [W₁, hne, ↓reduceIte, h]
      rfl
    supportEq := fun _ => rfl
    indDecorExt := fun η d h => by
      dsimp only [EvalWorld.withArenas] at h
      rw [hNoInd η] at h; cases h
  }
  refine {
    compat := ⟨⟨Env.Prefix.step .refl, hEnvC⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    nodesEq := fun _ => rfl
    metaEq := fun _ => rfl
    srcLevelsEq := fun _ => rfl
    psEq := rfl
    unsafeEq := rfl
    partialEq := rfl
    envRow := hEnvRow
    resolveOnlyNew := fun n occ h => by
      by_cases hnc : n = cNew
      · subst hnc
        simp only [↓reduceIte, Option.some.injEq] at h
        exact Or.inr ⟨rfl, h.symm⟩
      · simp only [hnc, ↓reduceIte] at h
        exact Or.inl h
    coordNew := by simp
    constCoordsNew := fun o rc h => by
      by_cases hoo : o = occNew
      · simp only [hoo, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨kindNew, 0, .here, rfl⟩
      · simp only [hoo, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨rc₀, hc₀, rfl⟩ := h
        obtain ⟨k, nl, η, rfl⟩ := hConstCoords o rc₀ hc₀
        exact ⟨k, nl, η.map _, rfl⟩
    installedType := fun ext _ ty₀ hden => by
      obtain ⟨A₀, hdenA, hct⟩ := hTyDen
      have heq : ty₀ = A₀ := ExprDenotes.functional_projFree hEvalTy.projFree hden hdenA
      subst heq
      have hpf : ext.sigs = Sigs.Prefix.step Sigs.Prefix.refl := sigs_prefix_snoc_eq_step ext.sigs
      rw [hpf]
      change (entry.map (Sigs.Prefix.step Sigs.Prefix.refl)).constType = ty₀.map (Sigs.Prefix.step Sigs.Prefix.refl)
      cases entry with
      | «axiom» t => exact congrArg (Expr.map (Sigs.Prefix.step Sigs.Prefix.refl)) hct
      | «def» t _ => exact congrArg (Expr.map (Sigs.Prefix.step Sigs.Prefix.refl)) hct
      | «opaque» t => exact congrArg (Expr.map (Sigs.Prefix.step Sigs.Prefix.refl)) hct
  }

/-- End-to-end assembly of the three-row run (`axiom P : Prop`, `def idProp : (Q : Prop) → Prop :=
fun Q : Prop => Q`, `def D : Prop := idProp P`) on a single threaded `Store` and `Terms`.

Constructs `W₀ := EvalWorld.seed t₀` (`punitEnv`), `W₁` (`punitEnv.snoc (.axiom A_P)`), and `W₂`
(`W₁.E.snoc (.def A_Id v_Id)`) **inside** the theorem, deriving `EnvWF W₁.E`, `EnvWF W₂.E`,
`StoreInv`, `SliceStore`, `MetaWF`, `StepOneEnvDecls`, and `EnvDeclSound` at both boundaries from
the previous step's `CheckDeclPost`. Takes zero `EvalWorld`, `EnvWF`, `EnvDeclSound`, or typing
parameters — only `∀ W, StepOneOutsideSpecs W`, the initial store/arena facts, physical shell
installation facts, and the three returning `check_declaration` runs. -/
theorem stepOne_threeRow_assembly
    {env : Kernel.env.Environment}
    {context : Kernel.synthetic.Context}
    {t₀ t₁ t₂ t₃ : Kernel.term.Terms}
    {store₀ store₁ store₂ store₃ : Kernel.nbe.Store}
    {dP dId dD : Kernel.env.Decl}
    {valId valD : U32}
    {lim₀ lim₁ lim₂ : Kernel.limits.Limits}
    {cP cId : U32} {occP occId : Occurrence}
    -- Outside-mutual specs universally quantified over every world
    (hSpec : ∀ W, StepOneOutsideSpecs W)
    -- Initial store and physical arena facts for `t₀`
    (hStore₀ : StoreInv (EvalWorld.seed t₀) store₀)
    (hSlice₀ : SliceStore (EvalWorld.seed t₀) env store₀)
    (hNodesWF₀ : InMemoryArenaWF t₀.scope.nodes)
    (hMetaArenaWF₀ : InMemoryArenaWF t₀.scope.meta)
    (hNodesMetaLen₀ : arenaLen t₀.scope.nodes = arenaLen t₀.scope.meta)
    (hLevWF₀ : LevelArenaWF t₀.u.levels)
    (hNodesLev₀ : NodesLevelsWF t₀)
    (hMetaWF₀ : MetaWF (EvalWorld.seed t₀))
    -- Declaration 1: `axiom P : Prop`
    (hP_params : dP.params.val = [])
    (hP_unsafe : dP.unsafe_ = false)
    (hP_partial : dP.partial = false)
    (hP_kind : dP.kind = .Axiom)
    {lP : U32} (hP_ty : arenaCell t₀.scope.nodes dP.ty.val = some (.«Sort» lP))
    (hRunP : Kernel.check.check_declaration t₀ env context store₀ dP none false lim₀ =
      Result.ok (t₁, store₁, .Ok ()))
    -- Physical shell installation of `P` in `env`
    (hEnvRowP : Kernel.env.Environment.get env cP = Result.ok (core.result.Result.Ok dP))
    -- Declaration 2: `def idProp : (Q : Prop) → Prop := fun Q : Prop => Q`
    (hId_params : dId.params.val = [])
    (hId_unsafe : dId.unsafe_ = false)
    (hId_partial : dId.partial = false)
    (hId_kind : ∃ v h, dId.kind = .Definition v h)
    {ePiDom ePiBody lPi₁ lPi₂ eLamDom eB0 lLam : U32}
    (hId_ty : arenaCell t₁.scope.nodes dId.ty.val = some (.Pi ePiDom ePiBody))
    (hId_tyDom : arenaCell t₁.scope.nodes ePiDom.val = some (.«Sort» lPi₁))
    (hId_tyBody : arenaCell t₁.scope.nodes ePiBody.val = some (.«Sort» lPi₂))
    (hId_val : arenaCell t₁.scope.nodes valId.val = some (.Lam eLamDom eB0))
    (hId_valDom : arenaCell t₁.scope.nodes eLamDom.val = some (.«Sort» lLam))
    (hId_valB0 : arenaCell t₁.scope.nodes eB0.val = some (.Bound 0#u32))
    (hRunId : Kernel.check.check_declaration t₁ env context store₁ dId (some valId) false lim₁ =
      Result.ok (t₂, store₂, .Ok ()))
    -- Physical shell installation of `idProp` in `env` (distinct from `P`)
    (hEnvRowId : Kernel.env.Environment.get env cId = Result.ok (core.result.Result.Ok dId))
    (hNeqC : cId ≠ cP)
    (hNeqOcc : occId ≠ occP)
    -- Declaration 3: `def D : Prop := idProp P`
    (hD_params : dD.params.val = [])
    (hD_unsafe : dD.unsafe_ = false)
    (hD_partial : dD.partial = false)
    {lD eIdC ePC : U32}
    (hD_ty : arenaCell t₂.scope.nodes dD.ty.val = some (.«Sort» lD))
    (hD_val : arenaCell t₂.scope.nodes valD.val = some (.App eIdC ePC))
    (hD_valF : arenaCell t₂.scope.nodes eIdC.val = some (.Const cId none))
    (hD_valA : arenaCell t₂.scope.nodes ePC.val = some (.Const cP none))
    (hRunD : Kernel.check.check_declaration t₂ env context store₂ dD (some valD) false lim₂ =
      Result.ok (t₃, store₃, .Ok ())) :
    let W₀ := EvalWorld.seed t₀
    ∃ (A_P : Expr W₀.ζ 0 0) (u_P : Level 0) (hA_P : W₀.E[.nil] ⊢ A_P : .sort u_P),
      let W₁ := W₀.snocConstWorld t₁ cP occP .axiom (.axiom A_P) (.axiom ⟨u_P, hA_P⟩) (fun _ => rfl)
      ∃ (A_Id : Expr W₁.ζ 0 0) (u_Id : Level 0) (v_Id : Expr W₁.ζ 0 0)
        (hA_Id : W₁.E[.nil] ⊢ A_Id : .sort u_Id) (hv_Id : W₁.E[.nil] ⊢ v_Id : A_Id),
        let W₂ := W₁.snocConstWorld t₂ cId occId .def (.def A_Id v_Id) (.def ⟨u_Id, hA_Id⟩ hv_Id) (fun _ => rfl)
        -- Derived `EnvWF` for both extended logical environments
        EnvWF W₁.E ∧ EnvWF W₂.E ∧
        -- Preserved terms/store across all three checks
        TermsPrefixStable t₀ t₃ ∧
        StoreExtends store₀ store₃ ∧
        StoreInv (W₂.withArenas t₃) store₃ ∧
        SliceStore (W₂.withArenas t₃) env store₃ ∧
        -- StepDecl typed reads at W₀ (for P), W₁ (for idProp), W₂ (for D)
        TypedRead W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dP.ty A_P (.sort u_P) ∧
        TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dId.ty A_Id (.sort u_Id) ∧
        TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil .nil (fun _ => none) valId v_Id A_Id ∧
        (∃ (A_D : Expr W₂.ζ 0 0) (u_D : Level 0) (v_D : Expr W₂.ζ 0 0),
          TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dD.ty A_D (.sort u_D) ∧
          TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels List.nil List.nodup_nil .nil (fun _ => none) valD v_D A_D ∧
          (W₂.E[.nil] ⊢ A_D : .sort u_D) ∧ (W₂.E[.nil] ⊢ v_D : A_D)) := by
  let W₀ := EvalWorld.seed t₀
  have hDecl₀ : EnvDeclSound W₀ env := fun _ _ _ _ h => by cases h
  have hDecls₀ : StepOneEnvDecls W₀ env := ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  have hConstCoords₀ : ∀ o rc, W₀.B.coord o = some rc → ∃ k nl η, rc = .const k nl η :=
    fun _ _ h => by cases h
  -- 1. Check P at W₀ = EvalWorld.seed t₀
  obtain ⟨ht01, hNodesWF₁, hMetaArenaWF₁, hNodesMetaLen₁, hLevWF₁, hNodesLev₁, hMetaWF₁',
      hs01, hStore₁', hSlice₁', hPostP⟩ :=
    (hSpec W₀).checkDecl t₀ env context store₀ dP none false lim₀
      hStore₀ hSlice₀ hDecl₀ hDecls₀ hNodesWF₀ hMetaArenaWF₀ hNodesMetaLen₀
      (fun _ => rfl) (fun _ => rfl) hLevWF₀ (fun _ => rfl) hNodesLev₀ hMetaWF₀
      hP_params hP_unsafe hP_partial
      (.sort hP_ty) (.sort hP_ty) (sort_no_free hP_ty) (sort_no_future hP_ty) (sort_closed hP_ty)
      (fun _ h => by cases h)
      t₁ store₁ (.Ok ()) hRunP
  have hPostP' := hPostP rfl
  obtain ⟨A_P, u_P, htrP, htyP, _, _⟩ := hPostP'.toStepDeclReads
  -- 2. Construct W₁ with derived `EnvWF W₁.E` from `htyP`, then derive all W₁ invariants
  have hEntryP : EntryWF W₀.E (.axiom A_P) := .axiom ⟨u_P, htyP⟩
  let W₁ := W₀.snocConstWorld t₁ cP occP .axiom (.axiom A_P) hEntryP (fun _ => rfl)
  have hInstP : ConstInstallFacts W₀ W₁ t₁ env cP occP dP .axiom .here :=
    W₀.snocConstWorld_installFacts t₁ env cP occP dP .axiom (.axiom A_P) hEntryP (fun _ => rfl)
      hConstCoords₀ hEnvRowP rfl rfl (.sort hP_ty) ⟨A_P, htrP.1, rfl⟩
  have hStore₁ : StoreInv W₁ store₁ := hStore₁'.transport hInstP.compat
  have hSlice₁ : SliceStore W₁ env store₁ := hSlice₁'.transport hInstP.compat
  have hMetaWF₁ : MetaWF W₁ :=
    hMetaWF₁'.of_arenasEq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hDecls₁ : StepOneEnvDecls W₁ env :=
    StepOneEnvDecls.snoc hDecls₀ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ht01 hInstP
      hP_params (.sort hP_ty) (Or.inl hP_kind)
  have hDecl₁ : EnvDeclSound W₁ env :=
    EnvDeclSound.snocAxiom hDecl₀ hDecls₀ hConstCoords₀ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      ht01 rfl hP_params (.sort hP_ty) hPostP' hInstP
  -- 3. Check idProp at constructed W₁
  obtain ⟨hIdTyE, hIdTyI, hIdTyNF, hIdTyNFR, hIdTyCl⟩ :=
    pi_sorts_guards (W := W₁) (env := env) hId_ty hId_tyDom hId_tyBody
  obtain ⟨hIdValI, hIdValNF, hIdValNFR, hIdValCl⟩ :=
    lam_id_guards (W := W₁) (env := env) hId_val hId_valDom hId_valB0
  obtain ⟨ht12, hNodesWF₂, hMetaArenaWF₂, hNodesMetaLen₂, hLevWF₂, hNodesLev₂, hMetaWF₂',
      hs12, hStore₂', hSlice₂', hPostId⟩ :=
    (hSpec W₁).checkDecl t₁ env context store₁ dId (some valId) false lim₁
      hStore₁ hSlice₁ hDecl₁ hDecls₁ hNodesWF₁ hMetaArenaWF₁ hNodesMetaLen₁
      (fun _ => rfl) (fun _ => rfl) hLevWF₁ (fun _ => rfl) hNodesLev₁ hMetaWF₁
      hId_params hId_unsafe hId_partial
      hIdTyE hIdTyI hIdTyNF hIdTyNFR hIdTyCl
      (fun val h => by cases Option.some.inj h; exact ⟨hIdValI, hIdValNF, hIdValNFR, hIdValCl⟩)
      t₂ store₂ (.Ok ()) hRunId
  have hPostId' := hPostId rfl
  obtain ⟨A_Id, u_Id, htrIdTy, htyIdTy, _, htrIdValFn⟩ := hPostId'.toStepDeclReads
  obtain ⟨v_Id, htrIdVal, htyIdVal⟩ := htrIdValFn valId rfl
  -- 4. Construct W₂ with derived `EnvWF W₂.E` using BOTH `htyIdTy` AND `htyIdVal`!
  have hEntryId : EntryWF W₁.E (.def A_Id v_Id) := .def ⟨u_Id, htyIdTy⟩ htyIdVal
  let W₂ := W₁.snocConstWorld t₂ cId occId .def (.def A_Id v_Id) hEntryId (fun _ => rfl)
  have hResFreshId : W₁.B.resolve cId = none := by
    simp [W₁, W₀, hNeqC]
  have hCoordFreshId : W₁.B.coord occId = none := by
    simp [W₁, W₀, hNeqOcc]
  have hInstId : ConstInstallFacts W₁ W₂ t₂ env cId occId dId .def .here :=
    W₁.snocConstWorld_installFacts t₂ env cId occId dId .def (.def A_Id v_Id) hEntryId (fun _ => rfl)
      hInstP.constCoordsNew hEnvRowId hResFreshId hCoordFreshId hIdTyE ⟨A_Id, htrIdTy.1, rfl⟩
  have hStore₂ : StoreInv W₂ store₂ := hStore₂'.transport hInstId.compat
  have hSlice₂ : SliceStore W₂ env store₂ := hSlice₂'.transport hInstId.compat
  have hMetaWF₂ : MetaWF W₂ :=
    hMetaWF₂'.of_arenasEq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hDecls₂ : StepOneEnvDecls W₂ env :=
    StepOneEnvDecls.snoc hDecls₁ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ht12 hInstId
      hId_params hIdTyE (Or.inr (Or.inr hId_kind))
  have hDecl₂ : EnvDeclSound W₂ env :=
    EnvDeclSound.snocDef hDecl₁ hDecls₁ hInstP.constCoordsNew (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ht12 rfl hId_params hIdTyE hPostId' hInstId
  -- 5. Check D at constructed W₂
  have hP_opaque : ∀ d, Kernel.env.Environment.get env cP = Result.ok (core.result.Result.Ok d) →
      d.kind = .Axiom ∨ d.kind = .Opaque := fun d hg => by
    have hdEq : d = dP := by
      simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using hg.symm.trans hEnvRowP
    subst hdEq; exact Or.inl hP_kind
  have hId_res : ∃ occ, W₂.B.resolve cId = some occ :=
    ⟨occId, by simp [W₂]⟩
  have hP_res : ∃ occ, W₂.B.resolve cP = some occ :=
    ⟨occP, by simp [W₂, W₁, Ne.symm hNeqC]⟩
  obtain ⟨hDValI, hDValNF, hDValNFR, hDValCl⟩ :=
    app_consts_guards (W := W₂) hD_val hD_valF hD_valA hP_opaque (fun _ => hId_res) (fun _ => hP_res)
  obtain ⟨ht23, _, _, _, _, _, _, hs23, hStore₃', hSlice₃', hPostD⟩ :=
    (hSpec W₂).checkDecl t₂ env context store₂ dD (some valD) false lim₂
      hStore₂ hSlice₂ hDecl₂ hDecls₂ hNodesWF₂ hMetaArenaWF₂ hNodesMetaLen₂
      (fun _ => rfl) (fun _ => rfl) hLevWF₂ (fun _ => rfl) hNodesLev₂ hMetaWF₂
      hD_params hD_unsafe hD_partial
      (.sort hD_ty) (.sort hD_ty) (sort_no_free hD_ty) (sort_no_future hD_ty) (sort_closed hD_ty)
      (fun val h => by cases Option.some.inj h; exact ⟨hDValI, hDValNF, hDValNFR, hDValCl⟩)
      t₃ store₃ (.Ok ()) hRunD
  obtain ⟨A_D, u_D, htrDTy, htyDTy, _, htrDValFn⟩ := (hPostD rfl).toStepDeclReads
  obtain ⟨v_D, htrDVal, htyDVal⟩ := htrDValFn valD rfl
  exact ⟨A_P, u_P, htyP, A_Id, u_Id, v_Id, htyIdTy, htyIdVal,
    W₁.hE, W₂.hE,
    (ht01.trans ht12).trans ht23, (hs01.trans hs12).trans hs23, hStore₃', hSlice₃',
    htrP, htrIdTy, htrIdVal, ⟨A_D, u_D, v_D, htrDTy, htrDVal, htyDTy, htyDVal⟩⟩

/-! ### 6. Positive and Negative `M1Witnesses` Assembly (`GoodTranscript` & `BadTranscript`) -/

/-- Assembly of `GoodTranscript` (`def D : Type := Prop`): returns `StepDecl` `TypedRead` and
typing obligations together with preserved `TermsPrefixStable`, `StoreExtends`, `StoreInv`, and
`SliceStore`. -/
theorem goodTranscript_assembly
    {env : Kernel.env.Environment} {context : Kernel.synthetic.Context}
    {t t' : Kernel.term.Terms}
    {store store' : Kernel.nbe.Store} {W : EvalWorld}
    {d : Kernel.env.Decl} {valProp : U32} {lim : Kernel.limits.Limits}
    (hSpec : StepOneOutsideSpecs W)
    (hStore : StoreInv W store) (hSlice : SliceStore W env store)
    (hDecl : EnvDeclSound W env) (hDecls : StepOneEnvDecls W env)
    (hNodesWF : InMemoryArenaWF t.scope.nodes)
    (hMetaArenaWF : InMemoryArenaWF t.scope.meta)
    (hNodesMetaLen : arenaLen t.scope.nodes = arenaLen t.scope.meta)
    (hNodes : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hMeta : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hLevWF : LevelArenaWF t.u.levels)
    (hSrcLev : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hNodesLev : NodesLevelsWF t)
    (hMetaWF : MetaWF W)
    (hParams : d.params.val = W.ps) (hUnsafe : d.unsafe_ = W.unsafe_) (hPartial : d.partial = W.partial_)
    {lType lProp : U32}
    (hTy : W.nodes d.ty.val = some (.«Sort» lType))
    (hVal : W.nodes valProp.val = some (.«Sort» lProp))
    (hRun : Kernel.check.check_declaration t env context store d (some valProp) false lim =
      Result.ok (t', store', .Ok ())) :
    TermsPrefixStable t t' ∧
    StoreExtends store store' ∧
    StoreInv (W.withArenas t') store' ∧
    SliceStore (W.withArenas t') env store' ∧
    ∃ (A : Expr W.ζ W.ps.length 0) (u : Level W.ps.length) (v : Expr W.ζ W.ps.length 0),
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) d.ty A (.sort u) ∧
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) valProp v A ∧
      (W.E[.nil] ⊢[W.K] A : .sort u) ∧ (W.E[.nil] ⊢[W.K] v : A) := by
  obtain ⟨ht, _, _, _, _, _, _, hs, hStore', hSlice', hPost⟩ :=
    hSpec.checkDecl t env context store d (some valProp) false lim
      hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF hNodesMetaLen hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF
      hParams hUnsafe hPartial
      (.sort hTy) (.sort hTy) (sort_no_free hTy) (sort_no_future hTy) (sort_closed hTy)
      (fun val h => by
        cases Option.some.inj h
        exact ⟨.sort hVal, sort_no_free hVal, sort_no_future hVal, sort_closed hVal⟩)
      t' store' (.Ok ()) hRun
  obtain ⟨A, u, htrTy, htyTy, _, htrValFn⟩ := (hPost rfl).toStepDeclReads
  obtain ⟨v, htrVal, htyVal⟩ := htrValFn valProp rfl
  exact ⟨ht, hs, hStore', hSlice', A, u, v, htrTy, htrVal, htyTy, htyVal⟩

/-- Assembly of `BadTranscript` (`def D : Prop := Prop`): on `Err`, preserves `TermsPrefixStable`
(including across `error.attach`), `LevelArenaWF`, `MetaWF`, `StoreExtends`, `StoreInv`, and
`SliceStore`; and any hypothetical `Ok ()` would force `W.E[.nil] ⊢[W.K] .sort .zero : .sort .zero`. -/
theorem badTranscript_assembly
    {env : Kernel.env.Environment} {context : Kernel.synthetic.Context}
    {t t' : Kernel.term.Terms}
    {store store' : Kernel.nbe.Store} {W : EvalWorld}
    {d : Kernel.env.Decl} {valProp : U32} {lim : Kernel.limits.Limits}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hSpec : StepOneOutsideSpecs W)
    (hStore : StoreInv W store) (hSlice : SliceStore W env store)
    (hDecl : EnvDeclSound W env) (hDecls : StepOneEnvDecls W env)
    (hNodesWF : InMemoryArenaWF t.scope.nodes)
    (hMetaArenaWF : InMemoryArenaWF t.scope.meta)
    (hNodesMetaLen : arenaLen t.scope.nodes = arenaLen t.scope.meta)
    (hNodes : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hMeta : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hLevWF : LevelArenaWF t.u.levels)
    (hSrcLev : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hNodesLev : NodesLevelsWF t)
    (hMetaWF : MetaWF W)
    (hParams : d.params.val = W.ps) (hUnsafe : d.unsafe_ = W.unsafe_) (hPartial : d.partial = W.partial_)
    {lZero : U32}
    (hZero : W.srcLevels lZero.val = some .Zero)
    (hTy : W.nodes d.ty.val = some (.«Sort» lZero))
    (hVal : W.nodes valProp.val = some (.«Sort» lZero))
    (hRun : Kernel.check.check_declaration t env context store d (some valProp) false lim =
      Result.ok (t', store', r)) :
    TermsPrefixStable t t' ∧
    LevelArenaWF t'.u.levels ∧
    MetaWF (W.withArenas t') ∧
    StoreExtends store store' ∧
    StoreInv (W.withArenas t') store' ∧
    SliceStore (W.withArenas t') env store' ∧
    (r = .Ok () →
      W.E[.nil] ⊢[W.K] (Expr.sort Level.zero : Expr W.ζ W.ps.length 0) :
        (Expr.sort Level.zero : Expr W.ζ W.ps.length 0)) := by
  obtain ⟨ht, _, _, _, hLevWF', _, hMetaWF', hs, hStore', hSlice', hPost⟩ :=
    hSpec.checkDecl t env context store d (some valProp) false lim
      hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF hNodesMetaLen hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF
      hParams hUnsafe hPartial
      (.sort hTy) (.sort hTy) (sort_no_free hTy) (sort_no_future hTy) (sort_closed hTy)
      (fun val h => by
        cases Option.some.inj h
        exact ⟨.sort hVal, sort_no_free hVal, sort_no_future hVal, sort_closed hVal⟩)
      t' store' r hRun
  refine ⟨ht, hLevWF', hMetaWF', hs, hStore', hSlice', fun hr => ?_⟩
  obtain ⟨A, u, htrTy, _, _, htrValFn⟩ := (hPost hr).toStepDeclReads
  obtain ⟨v, htrVal, htyVal⟩ := htrValFn valProp rfl
  have hAeq : A = .sort .zero := by
    cases htrTy.1 with
    | sort hn hu =>
      rw [hTy] at hn; cases Option.some.inj hn
      have hz : UnivDenotes W.srcLevels W.ps W.hnodup lZero .zero :=
        ⟨.zero, .zero hZero, rfl⟩
      rw [UnivDenotes.functional hu hz]
    | _ => simp_all
  have hveq : v = .sort .zero := by
    cases htrVal.1 with
    | sort hn hu =>
      rw [hVal] at hn; cases Option.some.inj hn
      have hz : UnivDenotes W.srcLevels W.ps W.hnodup lZero .zero :=
        ⟨.zero, .zero hZero, rfl⟩
      rw [UnivDenotes.functional hu hz]
    | _ => simp_all
  rw [hAeq, hveq] at htyVal
  exact htyVal

/-- Concrete evaluator execution-witness target for `BadTranscript` (`Statement.lean:689–704`):
checking `def D : Prop := Prop` (with `d.params = []`, `d.ty = pNode`, `val = pNode`,
`d.kind = .Definition pNode .Abbrev`, `d.unsafe_ = false`, `d.partial = false`) on a fresh
initialized store under `Limits.none` returns `Err (.Invalid diag)` with
`diag.exception = .DeclTypeMismatch rejected given` where `rejected` is the submitted `Definition`
and `given` decodes in `t'` to `Sort (Succ Zero)` (`Sort 1`).

Model requirements for discharging this concrete witness on the pinned image:
1. `limits.CancelToken.is_cancelled` returns `Result.ok false` on `limits.NEVER`.
2. `error.ErrorDiagnostic.attach` preserves `diag.exception` (returning `Result.ok` through
   `alloc.fmt.format` / `Display::fmt`).
3. Concrete `Table` / `HashMap` lookup and insertion (`U32.Insts.CoreHashHash.hash`, `FxHasher`)
   evaluate to `Result.ok` on the empty tables of `Store::default().init()`. -/
def BadTranscriptExecTarget
    (t : Kernel.term.Terms) (env : Kernel.env.Environment) (context : Kernel.synthetic.Context)
    (store : Kernel.nbe.Store)
    (d : Kernel.env.Decl) (dName pNode : U32) (lim : Kernel.limits.Limits) : Prop :=
  ∃ (t' : Kernel.term.Terms) (store' : Kernel.nbe.Store)
    (diag : Kernel.error.Diagnostic) (rejected : Kernel.declaration.Declaration) (given : U32),
    Kernel.check.check_declaration t env context store d (some pNode) false lim =
      Result.ok (t', store', core.result.Result.Err (.Invalid diag)) ∧
    TermsPrefixStable t t' ∧
    diag.exception = .DeclTypeMismatch rejected given ∧
    rejected = .Definition ⟨dName, alloc.vec.Vec.new U32, pNode⟩ pNode .Abbrev .Safe ∧
    ∃ one' : U32,
      arenaCell t'.u.levels one'.val = some (.Succ 0#u32) ∧
      arenaCell t'.scope.nodes given.val = some (.«Sort» one')

end Probe
