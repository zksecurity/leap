/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Soundness.Rules.Core
public import Metalean.Semantics.Soundness.Telescope.Beta
public import Metalean.Semantics.Soundness.Recursor.Case
public import Metalean.Semantics.Soundness.Structure.Fields
import Metalean.Typing.Structure
import Metalean.Typing.Telescope
import Metalean.Syntax.Substitution
import Metalean.Semantics.Soundness.Context.Transport
import Metalean.Semantics.Soundness.Rules.Function
import Metalean.Syntax.Structure.Projection

@[expose] public section

namespace Metalean.CoherentShape

open CategoryTheory Presheaf CodeAssignment

variable {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre : E₁.as ⟶ E₂.as} {ℓ : Nat}
  {ι : IndSig} {I : Inductive ζ₁ ι} {I₀ : Inductive ζ₀ ι}
  {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {η : Head ζ₂ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {Γ₁ Γ₂ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len}
  {ms : ι.SortIdx → Expr ζ₂ ℓ Γ₁.as.len} {maj : Expr ζ₂ ℓ Γ₁.as.len}

private abbrev stepIndStruct (I₀ : Inductive ζ₀ ι) :
    E₀.as ⟶ (E₀.snoc (.inductive I₀)).as :=
  Env.Prefix.step Env.Prefix.refl

private theorem block_eq_map_struct {η : Head ζ₂ (.inductive ι)}
    (hη : η = Head.here.map pre₀.sigs) :
    (E₂.get η).block = I₀.map (stepIndStruct I₀ ≫ pre₀).sigs := by
  subst hη
  rw [Env.get_block_eq_map pre₀]
  rfl

theorem HasEquality.structure_projection_motive_beta
    (hs : (E₂.get η).block.IsStructure s c)
    (pps : ∀ p, E₂[Γ₁.as.ctx] ⊢ ps p : (E₂.get η).block.paramType ls ps p)
    (pmaj : RawTyped Γ₁ maj (.ind η s ls ps hs.indices))
    (f : Fin (ι.ctors s c).nfields)
    (pbodyI : HasIdeality (CtxCat.extension Γ₁ (hs.indType pps))
      (hs.projType η ls (fun p => (ps p).wk) f (.var (Fin.last Γ₁.as.len))))
    (pbodyS : HasSubstitution (CtxCat.extension Γ₁ (hs.indType pps))
      (hs.projType η ls (fun p => (ps p).wk) f (.var (Fin.last Γ₁.as.len)))) :
    HasEquality Γ₁
      (Inductive.motiveResult (hs.projectionMotives η ls ps f maj (.inl s)) hs.indices maj)
      (hs.projType η ls ps f maj) := by
  rw [hs.projectionMotives_self, Inductive.motiveResult,
    Expr.apps_eq_self_of_zero (Fin.eq_zero_of_isEmpty hs.no_indices),
    show hs.projType η ls ps f maj = (hs.projType η ls (fun p => (ps p).wk) f
      (.var (Fin.last Γ₁.as.len))).inst maj by
      simp [Expr.inst, Expr.wk_subst_extend]]
  exact @HasEquality.beta _ _ _ _ _ _ _ _ (hs.indType pps) pmaj.typed
    pmaj.type.ideal pbodyI pmaj.term.ideal pmaj.fixed pmaj.term.subst pbodyS

structure StructureProjection (hs : (E₂.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields) (Γ₁ : CtxCat E₂ ℓ)
    (ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len) (maj : Expr ζ₂ ℓ Γ₁.as.len) : Prop
    extends RawTyped Γ₁ (hs.projTerm η ls ps f maj) (hs.projType η ls ps f maj) where
  value {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ Γ₁) (ρ : RawValuation Ξ) :
    SourceAdmissible σ ρ →
      (rawInterpret (piLimit E₂ ℓ) Γ₁ (hs.projTerm η ls ps f maj)).app _ σ.op ρ =
        RawValue.proj ⟨η, s, c⟩ (Fin.castAdd _ f)
          ((rawInterpret (piLimit E₂ ℓ) Γ₁ maj).app _ σ.op ρ)

def StructureProjection.Prev (hs : (E₂.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields) : Prop :=
  ∀ g : Fin f.val,
  ∀ ⦃Γ₁ : CtxCat E₂ ℓ⦄ {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len} {maj : Expr ζ₂ ℓ Γ₁.as.len},
  RawTeleProperties E₂ .nil Γ₁.as.ctx →
  (∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p)) →
  RawTyped Γ₁ maj (.ind η s ls ps hs.indices) →
  StructureProjection hs ls (g.castLE f.isLt.le) Γ₁ ps maj

theorem structure_carrier_relevant (hs : (E₂.get η).block.IsStructure s c)
    (f : Fin (ι.ctors s c).nfields)
    (hf : Level.rel (((E₂.get η).block.ctors s c).ordinary f).level{ls} = true) :
    Level.rel (E₂.get η).block.level{ls} = true := by
  by_contra hn
  have hz : (E₂.get η).block.level{ls} = .zero := by simpa using hn
  have hfield := hs.ordinaryLevel_inst_eq_zero_of_eq_zero ls hz f
  simp only [hfield, Level.rel, decide_eq_true_eq] at hf
  exact hf rfl

theorem structure_projection_body_properties (hsound : RawSound E₂ ℓ pre) (hI : InductiveBlockWF E₁ I)
    (hblock : (E₂.get η).block = I.map pre.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pmaj : RawTyped Γ₁ maj (.ind η s ls ps hs.indices))
    (f : Fin (ι.ctors s c).nfields) (hprev : StructureProjection.Prev hs ls f) :
    RawTyped (Γ₁.extension (hs.indType fun p => (pps p).typed))
      (hs.projType η ls (fun p => (ps p).wk) f (.var (Fin.last Γ₁.as.len)))
      (.sort (((E₂.get η).block.ctors s c).ordinary f).level{ls}) := by
  have hps (p : Fin ι.nparams) := (pps p).typed
  have hA := hs.indType hps
  have ppsw (p) := (SemanticHom.projection hA).typed (pps p)
  simp only [Inductive.paramType_subst, CtxCat.projectionRaw, Expr.subst_wk] at ppsw
  have pvar := (RawJudgment.var (Γ₁ := Γ₁.extension hA)
    (hR.extension Γ₁.as.wf pmaj.type) (Fin.last Γ₁.as.len)).toRawTyped
  simp only [Ctx.get_last, Expr.wk, Expr.wkFrom_ind,
    hs.indices_eq (fun i => Expr.wkFrom Γ₁.as.len (hs.indices i))] at pvar
  have hprevw (g : Fin f.val) :=
    hprev g (hR.extension Γ₁.as.wf pmaj.type) ppsw pvar
  exact structure_projection_type_properties hsound hI hblock hs hB ppsw f
    fun g => (hprevw g).toRawTyped

theorem RawTyped.structure_projection_case
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (f : Fin (ι.ctors s c).nfields)
    (hrel : Level.rel (((E₂.get η).block.ctors s c).ordinary f).level{ls} = true)
    (pms : ∀ t : ι.SortIdx, RawTyped Γ₁ (hs.projectionMotives η ls ps f maj t)
      (E₂.allMotiveType η ls ps (((E₂.get η).block.ctors s c).ordinary f).level{ls} t))
    (hprev : StructureProjection.Prev hs ls f) :
    RawTyped Γ₁ (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj) (.inl s) c)
      (E₂.allCaseFnType η ls ps (hs.projectionMotives η ls ps f maj) (.inl s) c) := by
  have hblock := block_eq_map_struct hη
  let ms := hs.projectionMotives η ls ps f maj
  have hps (p : Fin ι.nparams) := (pps p).typed
  have hms (t : ι.SortIdx) := (pms t).typed
  have hcarrier := structure_carrier_relevant hs f hrel
  have hdata : IndData Γ₁ η ls ps := ⟨hB, hps⟩
  have hΔ := hB.allCaseTele (.inl s) c Γ₁.as.wf hps hms
  have pΔ := hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inl s) c hdata hR pps pms
  let Γ₁' := CtxCat.extendTele Γ₁ (E₂.allCaseTele η ls ps ms (.inl s) c) hΔ
  have hR' : RawTeleProperties E₂ .nil Γ₁'.as.ctx := hR.append (by simpa using pΔ)
  have pps' (p : Fin ι.nparams) : RawTyped Γ₁' ((ι.ctors s c).caseParams ps p)
      ((E₂.get η).block.paramType ls ((ι.ctors s c).caseParams ps) p) := by
    convert (SemanticHom.teleProjection hΔ).typed (pps p) using 1 <;>
      simp [RawCtx.Hom.teleProjection, CtorSig.caseParams,
        CtorSig.fieldParams, Expr.wkN_eq_rename]
    · rfl
    · congr
      funext v
      simp [CtorSig.caseParams, CtorSig.fieldParams, Expr.wkN_eq_rename, Ren.wkN]
      rfl
  have hctx (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) := hB.ordinaryClosedWF s c ls k hk
  have pctx (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) :=
    RawSound.ordinaryPrefixProperties η hsoundF.pred hI₀ hblock s c ls k hk
  have pfield (g : Fin (ι.ctors s c).nfields) :=
    RawSound.ordinaryTypeJudgment η hsoundF.pred hI₀ hblock s c ls g
  have pfvar (g : Fin (ι.ctors s c).nfields) : RawTyped Γ₁' ((ι.ctors s c).caseOrdinary g)
      (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary g) := by
    have pv := (RawJudgment.var (Γ₁ := CtxCat.ctorFields hdata s c)
      (hR.append (by simpa using pΔ.of_append.1))
      (fieldVar hdata s c (Fin.castAdd (ι.ctors s c).nrecFields g))).toRawTyped
    rw [CtxCat.ctorFields_get_ordinary] at pv
    have q := (SemanticHom.teleProjection
      (hB.allIhTele (.inl s) c Γ₁.as.wf hps hms)).typed pv
    simp only [Ctor.ordinaryFieldExpr_subst, RawCtx.Hom.teleProjection, Expr.subst_vars] at q
    convert q using 1 <;>
      simp [Γ₁', Env.allCaseTele, Env.allFieldTele, Env.allIhTele, Inductive.caseTele, ms,
        Tele.append_assoc, CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
    · rfl
    congr 2 <;> funext v <;>
    · simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_eq_rename]
      rfl
  have hparams (p) := (pps' p).typed
  have hord (g) := (pfvar g).typed
  have hidx : ((E₂.get η).block.ctors s c).targetIndex ls ((ι.ctors s c).caseParams ps)
      (ι.ctors s c).caseOrdinary = hs.indices := funext hs.no_indices.elim
  have pmaj' := RawTyped.ctor (recFds₁ := hs.recursive) hsoundF.pred hI₀ hblock hB pps' pfvar
    (hs.no_recursive s c).elim
  rw [hidx] at pmaj'
  have hmaj' := pmaj'.typed
  have pbody' := structure_projection_body_properties hsoundF.pred hI₀ hblock hs hB hR' pps' pmaj' f hprev
  have hprev' (g : Fin f.val) := hprev g hR' pps' pmaj'
  have hmsw : (E₂.get η).block.caseType η ls ps ms s c =
      Inductive.motiveResult (hs.projectionMotives η ls ((ι.ctors s c).caseParams ps) f
          (.ctor η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary hs.recursive) (.inl s))
        hs.indices
        (.ctor η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary hs.recursive) := by
    unfold Inductive.caseType
    rw [hs.projectionMotives_wkN, hs.projectionMotives_wkN, hs.projectionMotives_wkN,
      hs.projectionMotives_self, ← hs.projectionMotives_self]
    congr 2
    exact funext (hs.no_recursive s c).elim
  have hiota (g : Fin f.val) := by
    have hi := (hs.projection_spec hB Γ₁'.as.wf hparams hmaj' (g.castLE f.isLt.le)).iota
      (ι.ctors s c).caseOrdinary rfl hord
    rwa [hs.projType_eq] at hi
  have hresult : E₂[Γ₁'.as.ctx] ⊢ (E₂.get η).block.caseType η ls ps ms s c ≡
      ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary f : .sort (((E₂.get η).block.ctors s c).ordinary f).level{ls} := by
    have hres := (hs.projection_spec hB Γ₁'.as.wf hparams hmaj' f).result
    rw [hs.projType_eq] at hres
    rw [hmsw]
    exact hres.trans (Inductive.IsStructure.projTypeWith_congr hB hparams hiota)
  have hteq : HasEquality Γ₁' ((E₂.get η).block.caseType η ls ps ms s c)
      (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary f) := by
    intro Ξ σ ρ hρ
    rw [hmsw, HasEquality.structure_projection_motive_beta hs hparams pmaj' f pbody'.term.ideal pbody'.term.subst σ ρ hρ,
      hs.projType_eq]
    let Src : CtxCat E₂ ℓ := ⟨((E₂.get η).block.params ++
      ((E₂.get η).block.ctors s c).ordinaryTeleAux f.val f.isLt.le){ls}, hctx _ _⟩
    have hprojTyped (g : Fin f.val) :=
      hs.projTerm_hasType hB (g.castLE f.isLt.le) Γ₁'.as.wf hparams hmaj'
    simp only [hs.projType_eq] at hprojTyped
    let σ₁ : Γ₁'.as ⟶ Src.as := ⟨Fin.append ((ι.ctors s c).caseParams ps) fun g : Fin f.val =>
        hs.projTerm η ls ((ι.ctors s c).caseParams ps) (g.castLE f.isLt.le)
          (.ctor η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary hs.recursive),
      Ctor.forall_ordinarySubst f.isLt.le hparams hprojTyped⟩
    let σ₂ : Γ₁'.as ⟶ Src.as := ⟨Fin.append ((ι.ctors s c).caseParams ps) fun g : Fin f.val =>
        (ι.ctors s c).caseOrdinary (g.castLE f.isLt.le),
      Ctor.forall_ordinarySubst f.isLt.le hparams fun _ => hord _⟩
    have hσ : RawCtx.toCtx.map σ₁ = RawCtx.toCtx.map σ₂ :=
      (RawCtx.toCtx_map_eq_iff σ₁ σ₂).mpr
        (Ctor.forall_ordinarySubst f.isLt.le hparams hiota)
    have hpf (g : Fin f.val) := (hprev' g).fixed
    simp only [hs.projType_eq] at hpf
    have hctor : CtorTyping Γ₁' η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary
        hs.recursive := ⟨hord, (hs.no_recursive s c).elim⟩
    have hv := Ctor.forall_ordinarySubst
        (motive := fun e₁ e₂ t => RawInterpretationProperties Γ₁' e₁ ∧
          RawInterpretationProperties Γ₁' e₂ ∧ HasEquality Γ₁' e₁ e₂ ∧ HasFixedness Γ₁' e₁ t)
        f.isLt.le
        (fun p => ⟨(pps' p).term, (pps' p).term, HasEquality.refl _ _, (pps' p).fixed⟩)
        (fun g => ⟨(hprev' g).term, (pfvar _).term, fun _ σ' ρ' hρ' => by
          rw [(hprev' g).value σ' ρ' hρ', rawInterpret_ctor_typed _ hctor hcarrier,
            RawFamily.ctor_value, RawValue.proj_ctor, Fin.append_left], hpf g⟩)
    exact HasSubstitution.congrImages (pfield f (hctx _ _)).left.subst (pctx _ _) σ₁ σ₂ hσ
      (fun v => (hv v).1.ideal) (fun v => (hv v).1.subst) (fun v => (hv v).2.1.subst)
      (fun v => (hv v).2.2.2) (fun v => (hv v).2.2.1) σ ρ hρ
  simp only [Inductive.IsStructure.projectionCases, ↓reduceDIte]
  change RawTyped Γ₁ (Ctx.lam ((ι.ctors s c).caseOrdinary f) (E₂.allCaseTele η ls ps ms (.inl s) c))
    (Ctx.pi (E₂.allCaseType η ls ps ms (.inl s) c) (E₂.allCaseTele η ls ps ms (.inl s) c))
  exact RawTyped.ctxLam _ hΔ pΔ ⟨.defeqDF hresult.symm (hord f),
    hsoundF.allCaseTypeProperties hE₀ hI₀ hη hdata hR pps pms (.inl s) c Γ₁'.as.wf,
    (pfvar f).term, (pfvar f).fixed.convert (.ofDefEq hresult.symm) hteq.symm⟩

private theorem HasEquality.ctxLam_apps {k : Nat} {P : Level ℓ → Prop} {v : Level ℓ}
    (Δ : Ctx ζ₂ ℓ Γ₁.as.len (Γ₁.as.len + k))
    (hΔ : TeleWF E₂ P Γ₁.as.ctx Δ)
    (pΔ : RawTeleProperties E₂ Γ₁.as.ctx Δ)
    {body B : Expr ζ₂ ℓ (Γ₁.as.len + k)}
    (hB : E₂[Γ₁.as.ctx ++ Δ] ⊢ B : .sort v)
    (pB : RawInterpretationProperties (CtxCat.extendTele Γ₁ Δ hΔ) B)
    (pbody : RawTyped (CtxCat.extendTele Γ₁ Δ hΔ) body B)
    (σ₁ : Γ₁.as ⟶ (CtxCat.extendTele Γ₁ Δ hΔ).as)
    (hproj : σ₁ ≫ RawCtx.Hom.teleProjection hΔ = 𝟙 Γ₁.as)
    (pσ₁ : ∀ i : Fin k, RawTyped Γ₁ (σ₁.subst (Fin.natAdd Γ₁.as.len i))
      ((Ctx.get (Fin.natAdd Γ₁.as.len i) (Γ₁.as.ctx ++ Δ)).subst σ₁.subst)) :
    HasEquality Γ₁ ((Ctx.lam body Δ).apps fun i : Fin k => σ₁.subst (Fin.natAdd Γ₁.as.len i))
      (body.subst σ₁.subst) := by
  have plam : RawTyped Γ₁ (Ctx.lam body Δ) (Ctx.pi B Δ) := RawTyped.ctxLam Δ hΔ pΔ pbody
  have ⟨_, happ⟩ := RawTyped.apps (e := Ctx.lam body Δ) Δ rfl hΔ pΔ hB pB σ₁
    (by rw [hproj]; exact SemanticHom.id Γ₁) pσ₁
    (by rw [hproj, RawCtx.Hom.id_subst, Expr.subst_id]; exact plam)
  simp only [Fin.cast_refl, id_eq] at happ
  intro Ξ τ ρ hρ
  rw [happ τ ρ hρ]
  have ⟨hsub, hadm⟩ := pΔ.extend_admissible Δ rfl hΔ σ₁
    (fun i => (pσ₁ i).term) (fun i => (pσ₁ i).fixed) τ ρ ρ
    (by rw [hproj]; exact SemanticSubstitution.id τ ρ)
    (by
      rw [hproj, CategoryTheory.Functor.map_id]
      change SourceAdmissible (τ ≫ 𝟙 Γ₁) ρ
      rw [Category.comp_id]; exact hρ) hρ
  have hbeta := RawFamily.ctxLam_openBeta Δ rfl hΔ pΔ (Nat.lt_succ_self _)
    (rawInterpret (piLimit E₂ ℓ) (CtxCat.extendTele Γ₁ Δ hΔ) body)
    (rawInterpret_isFinitary _ _ _) pbody.term.ideal
    (τ ≫ RawCtx.toCtx.map σ₁) ρ
    (fun i => (rawInterpret (piLimit E₂ ℓ) Γ₁ (σ₁.subst (Fin.natAdd Γ₁.as.len i))).app _ τ.op ρ)
    hadm
  rw [← rawInterpret_ctxLam] at hbeta
  have hcomp : (τ ≫ RawCtx.toCtx.map σ₁) ≫ RawCtx.toCtx.map (RawCtx.Hom.teleProjection hΔ) = τ := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hproj,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id τ
  have hlbl : (fun i : Fin k => (Tm E₂ ℓ).map (τ ≫ RawCtx.toCtx.map σ₁).op
      (Tm.varLabel (CtxCat.extendTele Γ₁ Δ hΔ) (Fin.natAdd Γ₁.as.len i))) =
      fun i : Fin k => (Tm E₂ ℓ).map τ.op (Tm.label Γ₁.as (σ₁.typed (Fin.natAdd Γ₁.as.len i))) :=
    funext fun i => by rw [op_comp, Functor.map_comp_apply, Tm.map_varLabel]
  simp only [Fin.cast_refl, id_eq] at hbeta
  rw [hcomp, hlbl] at hbeta
  exact hbeta.trans (pbody.term.subst σ₁ τ _ ρ hsub hadm).symm

private theorem RawTyped.structure_projection_sibling_motive
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (f : Fin (ι.ctors s c).nfields)
    (pt : RawTyped Γ₁ (hs.projType η ls ps f maj)
      (.sort (((E₂.get η).block.ctors s c).ordinary f).level{ls}))
    {t : Fin ι.nsorts} (ht : t ≠ s) :
    RawTyped Γ₁ (hs.projectionMotives η ls ps f maj (.inl t))
      (E₂.allMotiveType η ls ps (((E₂.get η).block.ctors s c).ordinary f).level{ls} (.inl t)) := by
  let u := (((E₂.get η).block.ctors s c).ordinary f).level{ls}
  have hps (p : Fin ι.nparams) := (pps p).typed
  have hΔ := hB.allMotiveTele (.inl t) Γ₁.as.wf hps
  have pΔ := hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hB pps (.inl t)
  let Γ₁' := CtxCat.extendTele Γ₁ (E₂.allMotiveTele η ls ps (.inl t)) hΔ
  have pt' : RawTyped Γ₁' ((hs.projType η ls ps f maj).wkN (ι.nindices t + 1)) (.sort u) := by
    have h := (SemanticHom.teleProjection hΔ).typed pt
    have heq : (hs.projType η ls ps f maj).subst (RawCtx.Hom.teleProjection hΔ).subst =
        (hs.projType η ls ps f maj).wkN (ι.nindices t + 1) := by
      rw [Expr.wkN_eq_subst]
      congr 1
    simpa only [heq, Expr.subst_sort] using h
  have pt'' : RawTyped (Γ₁'.extension pt'.typed)
      ((hs.projType η ls ps f maj).wkN (ι.nindices t + 1)).wk (.sort u) := by
    simpa [CtxCat.projectionRaw, Expr.subst_wk] using (SemanticHom.projection pt'.typed).typed pt'
  have himax : Level.imax u u = u := Level.ext fun ν => by simp [Level.eval_imax]
  have hbody : RawTyped Γ₁'
      (Inductive.IsStructure.siblingMotiveBody (hs.projType η ls ps f maj) (ι.nindices t + 1))
      (.sort u) := by
    rw [← himax]
    exact ⟨.forallEDF pt'.typed pt''.typed pt''.typed,
      RawInterpretationProperties.sort Γ₁' (.imax u u),
      RawInterpretationProperties.forallE pt'.typed pt''.typed pt'.term pt''.term,
      HasFixedness.forallE pt'.typed pt''.typed pt'.term.ideal pt''.fixed⟩
  rw [hs.projectionMotives_other η ls ps f maj ht]
  exact RawTyped.ctxLam (E₂.allMotiveTele η ls ps (.inl t)) hΔ pΔ hbody

private theorem RawTyped.structure_projection_sibling_case
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (f : Fin (ι.ctors s c).nfields)
    (pt : RawTyped Γ₁ (hs.projType η ls ps f maj)
      (.sort (((E₂.get η).block.ctors s c).ordinary f).level{ls}))
    (pms : ∀ r : ι.SortIdx, RawTyped Γ₁ (hs.projectionMotives η ls ps f maj r)
      (E₂.allMotiveType η ls ps (((E₂.get η).block.ctors s c).ordinary f).level{ls} r))
    {t : Fin ι.nsorts} (ht : t ≠ s) (d : Fin (ι.nctors t)) :
    RawTyped Γ₁ (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj) (.inl t) d)
      (E₂.allCaseFnType η ls ps (hs.projectionMotives η ls ps f maj) (.inl t) d) := by
  have hblock := block_eq_map_struct hη
  let u := (((E₂.get η).block.ctors s c).ordinary f).level{ls}
  let ms := hs.projectionMotives η ls ps f maj
  have hps (p : Fin ι.nparams) := (pps p).typed
  have hms (r : ι.SortIdx) := (pms r).typed
  have hdata : IndData Γ₁ η ls ps := ⟨hB, hps⟩
  have hΔ := hB.allCaseTele (.inl t) d Γ₁.as.wf hps hms
  have pΔ := hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inl t) d hdata hR pps pms
  let Γ₁' := CtxCat.extendTele Γ₁ (E₂.allCaseTele η ls ps ms (.inl t) d) hΔ
  have hR' : RawTeleProperties E₂ .nil Γ₁'.as.ctx := hR.append (by simpa using pΔ)
  let Tc := (((hs.projType η ls ps f maj).wkN (ι.ctors t d).nfields).wkN
    (ι.ctors t d).nrecFields).wkN (ι.ctors t d).nrecFields
  have ptc : RawTyped Γ₁' Tc (.sort u) := by
    have h := (SemanticHom.teleProjection hΔ).typed pt
    have heq : (hs.projType η ls ps f maj).subst (RawCtx.Hom.teleProjection hΔ).subst = Tc := by
      dsimp only [Tc, RawCtx.Hom.teleProjection]
      rw [Expr.subst_vars, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
        Expr.rename_rename, Expr.rename_rename]
      congr 1
    simpa only [heq, Expr.subst_sort] using h
  have pvar : RawTyped (Γ₁'.extension ptc.typed) (.var (Fin.last Γ₁'.as.len)) Tc.wk := by
    simpa [Ctx.get_last] using
      (RawJudgment.var (Γ₁ := Γ₁'.extension ptc.typed)
        (hR'.extension Γ₁'.as.wf ptc.term) (Fin.last Γ₁'.as.len)).toRawTyped
  have pid : RawTyped Γ₁'
      (Inductive.IsStructure.siblingCaseBody (hs.projType η ls ps f maj)
        (ι.ctors t d).nfields (ι.ctors t d).nrecFields)
      (.forallE Tc Tc.wk) := pvar.lam ptc.typed ptc.term
  have pps' (p : Fin ι.nparams) : RawTyped Γ₁' ((ι.ctors t d).caseParams ps p)
      ((E₂.get η).block.paramType ls ((ι.ctors t d).caseParams ps) p) := by
    convert (SemanticHom.teleProjection hΔ).typed (pps p) using 1 <;>
      simp [RawCtx.Hom.teleProjection, CtorSig.caseParams,
        CtorSig.fieldParams, Expr.wkN_eq_rename]
    · rfl
    · congr
      funext v
      simp [CtorSig.caseParams, CtorSig.fieldParams, Expr.wkN_eq_rename, Ren.wkN]
      rfl
  have pfvar (g : Fin (ι.ctors t d).nfields) : RawTyped Γ₁' ((ι.ctors t d).caseOrdinary g)
      (((E₂.get η).block.ctors t d).ordinaryFieldExpr ls ((ι.ctors t d).caseParams ps)
        (ι.ctors t d).caseOrdinary g) := by
    have pv := (RawJudgment.var (Γ₁ := CtxCat.ctorFields hdata t d)
      (hR.append (by simpa using pΔ.of_append.1))
      (fieldVar hdata t d (Fin.castAdd (ι.ctors t d).nrecFields g))).toRawTyped
    rw [CtxCat.ctorFields_get_ordinary] at pv
    have q := (SemanticHom.teleProjection
      (hB.allIhTele (.inl t) d Γ₁.as.wf hps hms)).typed pv
    simp only [Ctor.ordinaryFieldExpr_subst, RawCtx.Hom.teleProjection, Expr.subst_vars] at q
    convert q using 1 <;>
      simp [Γ₁', Env.allCaseTele, Env.allFieldTele, Env.allIhTele, Inductive.caseTele, ms,
        Tele.append_assoc, CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
    · rfl
    congr 2 <;> funext v <;>
    · simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_eq_rename]
      rfl
  let ps' := (ι.ctors t d).caseParams ps
  let is' := ((E₂.get η).block.ctors t d).targetIndex ls ps' (ι.ctors t d).caseOrdinary
  have pis (i : Fin (ι.nindices t)) : RawTyped Γ₁' (is' i)
      ((E₂.get η).block.indexType ls t ps' is' i) := by
    have pi₀ := (hsoundF.fieldTeleProperties hE₀ hI₀ hη t d hdata pps).2.typed
      (hsoundF.sourceIndexProperties hI₀ hη t d hdata i)
    simp only [Inductive.indexType_subst, Expr.subst_var, CtxCat.ctorFieldsHom, Fin.append_left] at pi₀
    simp only [← Ctor.targetIndex.eq_def] at pi₀
    have q := (SemanticHom.teleProjection
      (hB.allIhTele (.inl t) d Γ₁.as.wf hps hms)).typed pi₀
    simp only [Inductive.indexType_subst, Ctor.targetIndex_subst, RawCtx.Hom.teleProjection,
      Expr.subst_vars] at q
    have hle : Γ₁.as.len + (ι.ctors t d).nfields + (ι.ctors t d).nrecFields ≤
        Γ₁.as.len + (ι.ctors t d).nfields + (ι.ctors t d).nrecFields + (ι.ctors t d).nrecFields :=
      Nat.le_add_right _ _
    have hps_ren : (fun p => Expr.rename (Fin.castLE hle) ((ι.ctors t d).fieldParams ps p)) = ps' := by
      funext p
      simp [ps', CtorSig.caseParams, CtorSig.fieldParams, Expr.wkN_eq_rename, Ren.wkN]
      rfl
    have hord_ren : (fun g => Expr.rename (Fin.castLE hle) (((ι.ctors t d).fieldOrdinary g : Expr ζ₂ ℓ _))) =
        (ι.ctors t d).caseOrdinary := by
      funext g
      simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_eq_rename, Ren.wkN]
      rfl
    have his_ren : (fun j => Expr.rename (Fin.castLE hle)
        (Expr.subst (Fin.append ((ι.ctors t d).fieldParams ps) (ι.ctors t d).fieldOrdinary)
          (((E₂.get η).block.ctors t d).targetIndices j){ls})) = is' := by
      funext j
      rw [← Ctor.targetIndex.eq_def, ← Expr.subst_vars, Ctor.targetIndex_subst]
      simp only [Expr.subst_vars]
      exact congrArg (fun x => x j) (congrArg₂ (((E₂.get η).block.ctors t d).targetIndex ls) hps_ren hord_ren)
    convert q using 1
    · simp [Γ₁', Env.allCaseTele, Env.allFieldTele, Env.allIhTele, ms, Tele.append_assoc]
    · exact (congrArg (fun x => x i) (congrArg₂ (((E₂.get η).block.ctors t d).targetIndex ls) hps_ren hord_ren)).symm
    · exact (congrArg (fun x => x i) (congrArg₂ ((E₂.get η).block.indexType ls t) hps_ren his_ren)).symm
  let ctor' : Expr ζ₂ ℓ Γ₁'.as.len :=
    .ctor η t d ls ps' (ι.ctors t d).caseOrdinary (hs.no_recursive t d).elim
  have pmaj' : RawTyped Γ₁' ctor' (.ind η t ls ps' is') :=
    RawTyped.ctor (recFds₁ := (hs.no_recursive t d).elim) hsoundF.pred hI₀ hblock hB pps' pfvar
      (hs.no_recursive t d).elim
  let Δ_m := E₂.allMotiveTele η ls ps' (.inl t)
  have hΔ_m := hB.allMotiveTele (.inl t) Γ₁'.as.wf (fun p => (pps' p).typed)
  have pΔ_m := hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hB pps' (.inl t)
  let Γ_m := CtxCat.extendTele Γ₁' Δ_m hΔ_m
  let args : Fin (ι.nindices t + 1) → Expr ζ₂ ℓ Γ₁'.as.len := Fin.snoc is' ctor'
  have hsub_eq : Subst.extend (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is') ctor' =
      Fin.append (m := Γ₁'.as.len) (n := ι.nindices t + 1) Subst.id args := by
    funext v
    cases v using Fin.lastCases with
    | last =>
      rw [Subst.extend_last,
        show Fin.last (Γ₁'.as.len + ι.nindices t) = Fin.natAdd Γ₁'.as.len (Fin.last (ι.nindices t)) from Fin.ext rfl,
        Fin.append_right]
      simp [args]
    | cast v =>
      rw [Subst.extend_castSucc]
      cases v using Fin.addCases with
      | left v =>
        rw [Fin.append_left,
          show (Fin.castAdd (ι.nindices t) v).castSucc = Fin.castAdd (ι.nindices t + 1) v from Fin.ext rfl,
          Fin.append_left]
      | right i =>
        rw [Fin.append_right,
          show (Fin.natAdd Γ₁'.as.len i).castSucc = Fin.natAdd Γ₁'.as.len i.castSucc from Fin.ext rfl,
          Fin.append_right]
        simp [args]
  have hσ_wf : SubstWF E₂ (Γ₁'.as.ctx ++ Δ_m) Γ₁'.as.ctx
      (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t + 1) Subst.id args) := by
    have hidx_wf : SubstWF E₂
        (Γ₁'.as.ctx ++ (E₂.get η).block.indexTele ls t ps') Γ₁'.as.ctx
        (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is') := by
      apply SubstWF.append (SubstWF.id Γ₁'.as.wf)
      intro i
      simpa using (pis i).typed
    rw [← hsub_eq]
    intro v
    cases v using Fin.lastCases with
    | last =>
      dsimp only [Δ_m, Env.allMotiveTele, IndSig.allNindices, Inductive.sortType]
      simp only [Tele.append_snoc, Ctx.get_last, Expr.wk_subst_extend,
        Expr.subst_ind, Expr.subst_var, Expr.wkN_subst_append, Expr.subst_id]
      change E₂[Γ₁'.as.ctx] ⊢
        Subst.extend (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is') ctor'
          (Fin.last (Γ₁'.as.len + ι.nindices t)) :
        .ind η t ls ps' (fun j => Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is'
          (Fin.natAdd Γ₁'.as.len j))
      rw [Subst.extend_last]
      simpa only [Fin.append_right] using pmaj'.typed
    | cast v =>
      dsimp only [Δ_m, Env.allMotiveTele, IndSig.allNindices]
      simp only [Tele.append_snoc, Subst.extend_castSucc, Ctx.get_castSucc, Expr.wk_subst_extend]
      exact hidx_wf v
  let σ_m : Γ₁'.as ⟶ Γ_m.as := ⟨Fin.append (m := Γ₁'.as.len) (n := ι.nindices t + 1) Subst.id args, hσ_wf⟩
  have hproj_m : σ_m ≫ RawCtx.Hom.teleProjection hΔ_m = 𝟙 Γ₁'.as := by
    apply RawCtx.Hom.ext; funext v
    simp [σ_m, RawCtx.Hom.teleProjection, Subst.id]
    exact Fin.append_left Subst.id args v
  have pσ_m : ∀ i : Fin (ι.nindices t + 1),
      RawTyped Γ₁' (σ_m.subst (Fin.natAdd Γ₁'.as.len i))
        ((Ctx.get (Fin.natAdd Γ₁'.as.len i) (Γ₁'.as.ctx ++ Δ_m)).subst σ_m.subst) := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      have hsub : (Ctx.get (Fin.natAdd Γ₁'.as.len (Fin.last (ι.nindices t)))
          (Γ₁'.as.ctx ++ Δ_m)).subst σ_m.subst = .ind η t ls ps' is' := by
        change (Ctx.get (Fin.last (Γ₁'.as.len + ι.nindices t))
          ((Γ₁'.as.ctx ++ (E₂.get η).block.indexTele ls t ps').snoc
            (.ind η t ls (fun p => (ps' p).wkN (ι.nindices t))
              (fun j => .var (Fin.natAdd Γ₁'.as.len j))))).subst σ_m.subst = _
        rw [Ctx.get_last, show σ_m.subst = Subst.extend
          (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is') ctor' from hsub_eq.symm,
          Expr.wk_subst_extend]
        simp [Expr.subst_ind, Expr.subst_var, Expr.wkN_subst_append, Fin.append_right]
      have harg : σ_m.subst (Fin.natAdd Γ₁'.as.len (Fin.last (ι.nindices t))) = ctor' := by
        change Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len (Fin.last (ι.nindices t))) = ctor'
        rw [Fin.append_right]; exact Fin.snoc_last _ _
      rw [harg, hsub]
      exact pmaj'
    | cast i =>
      have hsub : (Ctx.get (Fin.natAdd Γ₁'.as.len i.castSucc)
          (Γ₁'.as.ctx ++ Δ_m)).subst σ_m.subst = (E₂.get η).block.indexType ls t ps' is' i := by
        change (Ctx.get (Fin.natAdd Γ₁'.as.len i).castSucc
          ((Γ₁'.as.ctx ++ (E₂.get η).block.indexTele ls t ps').snoc _)).subst σ_m.subst = _
        rw [Ctx.get_castSucc, show σ_m.subst = Subst.extend
          (Fin.append (m := Γ₁'.as.len) (n := ι.nindices t) Subst.id is') ctor' from hsub_eq.symm,
          Expr.wk_subst_extend]
        simp
      have harg : σ_m.subst (Fin.natAdd Γ₁'.as.len i.castSucc) = is' i := by
        change Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len i.castSucc) = is' i
        rw [Fin.append_right]; exact Fin.snoc_castSucc _ _ i
      rw [harg, hsub]
      exact pis i
  have pt_m : RawTyped Γ_m (Tc.wkN (ι.nindices t + 1)) (.sort u) := by
    have h := (SemanticHom.teleProjection hΔ_m).typed ptc
    have heq : Tc.subst (RawCtx.Hom.teleProjection hΔ_m).subst = Tc.wkN (ι.nindices t + 1) := by
      rw [Expr.wkN_eq_subst]; congr 1
    simpa only [heq, Expr.subst_sort] using h
  have pt_m' : RawTyped (Γ_m.extension pt_m.typed) (Tc.wkN (ι.nindices t + 1)).wk (.sort u) := by
    simpa [CtxCat.projectionRaw, Expr.subst_wk] using (SemanticHom.projection pt_m.typed).typed pt_m
  have himax : Level.imax u u = u := Level.ext fun ν => by simp [Level.eval_imax]
  have pbody_m : RawTyped Γ_m (Inductive.IsStructure.siblingMotiveBody Tc (ι.nindices t + 1)) (.sort u) := by
    rw [← himax]
    exact ⟨.forallEDF pt_m.typed pt_m'.typed pt_m'.typed,
      RawInterpretationProperties.sort Γ_m (.imax u u),
      RawInterpretationProperties.forallE pt_m.typed pt_m'.typed pt_m.term pt_m'.term,
      HasFixedness.forallE pt_m.typed pt_m'.typed pt_m.term.ideal pt_m'.fixed⟩
  have hcaseTypeEq : E₂.allCaseType η ls ps ms (.inl t) d =
      (Ctx.lam (Inductive.IsStructure.siblingMotiveBody Tc (ι.nindices t + 1)) Δ_m).apps
        (fun i : Fin (ι.nindices t + 1) => σ_m.subst (Fin.natAdd Γ₁'.as.len i)) := by
    change Inductive.motiveResult ((((ms (.inl t)).wkN (ι.ctors t d).nfields).wkN
        (ι.ctors t d).nrecFields).wkN (ι.ctors t d).nrecFields) is'
      (.ctor η t d ls ps' (ι.ctors t d).caseOrdinary (ι.ctors t d).caseRecursive) = _
    have hrecEq : ((ι.ctors t d).caseRecursive : Fin _ → Expr ζ₂ ℓ Γ₁'.as.len) =
        (hs.no_recursive t d).elim :=
      funext (hs.no_recursive t d).elim
    rw [hrecEq]
    change Inductive.motiveResult ((((ms (.inl t)).wkN (ι.ctors t d).nfields).wkN
        (ι.ctors t d).nrecFields).wkN (ι.ctors t d).nrecFields) is' ctor' = _
    rw [hs.projectionMotives_wkN, hs.projectionMotives_wkN, hs.projectionMotives_wkN,
      hs.projectionMotives_other η ls _ f _ ht]
    have hTcEq : hs.projType η ls
        (fun param => (((ps param).wkN (ι.ctors t d).nfields).wkN
          (ι.ctors t d).nrecFields).wkN (ι.ctors t d).nrecFields)
        f (((maj.wkN (ι.ctors t d).nfields).wkN
          (ι.ctors t d).nrecFields).wkN (ι.ctors t d).nrecFields) = Tc := by
      simp only [Tc, Expr.wkN_eq_subst, Inductive.IsStructure.projType_subst]
    rw [hTcEq]
    unfold Inductive.motiveResult
    rw [Expr.apps_last]
    simp only [Expr.app.injEq]
    refine ⟨?_, ?_⟩
    · congr 1
      funext i
      change is' i = Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len i.castSucc)
      rw [Fin.append_right]
      simp [args]
    · change ctor' = Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len (Fin.last (ι.nindices t)))
      rw [Fin.append_right]
      simp [args]
  have hsubBody : (Inductive.IsStructure.siblingMotiveBody Tc (ι.nindices t + 1)).subst σ_m.subst =
      .forallE Tc Tc.wk := by
    simp [σ_m]
  have hxsT : ∀ p : Fin (ι.nindices t + 1),
      E₂[Γ₁'.as.ctx] ⊢ args p :
        (Δ_m.entry (p := Γ₁'.as.len + p.val) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left p.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin p.val => args (prev.castLE p.isLt.le)) := by
    intro p
    have htyped := (pσ_m p).typed
    have harg : σ_m.subst (Fin.natAdd Γ₁'.as.len p) = args p := by
      change Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len p) = args p
      rw [Fin.append_right]
    rw [harg] at htyped
    have hget : (Ctx.get (Fin.natAdd Γ₁'.as.len p) (Γ₁'.as.ctx ++ Δ_m)).subst σ_m.subst =
        (Δ_m.entry (p := Γ₁'.as.len + p.val) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left p.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin p.val => args (prev.castLE p.isLt.le)) := by
      rw [Ctx.get_eq_entry_rename _ _ (Γ₁'.as.len + p.val) (Nat.add_lt_add_left p.isLt _) rfl,
        Ctx.entry_append_right Γ₁'.as.ctx Δ_m (Nat.zero_le _)
          (Nat.le_add_right Γ₁'.as.len p.val) (Nat.add_lt_add_left p.isLt Γ₁'.as.len),
        Expr.rename_subst]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v =>
        change Fin.append Subst.id args (Fin.castAdd (ι.nindices t + 1) v) = _
        rw [Fin.append_left, Fin.append_left]
      | right prev =>
        change Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len (prev.castLE p.isLt.le)) = _
        rw [Fin.append_right, Fin.append_right]
    rwa [hget] at htyped
  have hresult : E₂[Γ₁'.as.ctx] ⊢ E₂.allCaseType η ls ps ms (.inl t) d ≡ .forallE Tc Tc.wk : .sort u := by
    rw [hcaseTypeEq]
    have happsEq : (fun i : Fin (ι.nindices t + 1) => σ_m.subst (Fin.natAdd Γ₁'.as.len i)) = args :=
      funext fun i => by change Fin.append Subst.id args (Fin.natAdd Γ₁'.as.len i) = args i; rw [Fin.append_right]
    rw [happsEq]
    simpa [Inductive.IsStructure.siblingMotiveBody_subst_append] using
      Ctx.lam_applyFamily Γ₁'.as.wf hΔ_m hxsT pbody_m.typed
  have hteq : HasEquality Γ₁' (E₂.allCaseType η ls ps ms (.inl t) d) (.forallE Tc Tc.wk) := by
    rw [hcaseTypeEq, ← hsubBody]
    exact HasEquality.ctxLam_apps (Γ₁ := Γ₁') (k := ι.nindices t + 1) Δ_m hΔ_m pΔ_m
      .sortDF (RawInterpretationProperties.sort Γ_m u) pbody_m σ_m hproj_m pσ_m
  rw [hs.projectionCases_other η ls ps ms f maj ht d]
  change RawTyped Γ₁
    (Ctx.lam (Inductive.IsStructure.siblingCaseBody (hs.projType η ls ps f maj)
        (ι.ctors t d).nfields (ι.ctors t d).nrecFields)
      (E₂.allCaseTele η ls ps ms (.inl t) d))
    (Ctx.pi (E₂.allCaseType η ls ps ms (.inl t) d) (E₂.allCaseTele η ls ps ms (.inl t) d))
  exact RawTyped.ctxLam _ hΔ pΔ ⟨.defeqDF hresult.symm pid.typed,
    hsoundF.allCaseTypeProperties hE₀ hI₀ hη hdata hR pps pms (.inl t) d Γ₁'.as.wf,
    pid.term, pid.fixed.convert (.ofDefEq hresult.symm) hteq.symm⟩

theorem structure_projection_recrArgs
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pmaj : RawTyped Γ₁ maj (.ind η s ls ps hs.indices))
    (f : Fin (ι.ctors s c).nfields)
    (hrel : Level.rel (((E₂.get η).block.ctors s c).ordinary f).level{ls} = true)
    (hprev : StructureProjection.Prev hs ls f) (v : Fin (ι.recrEnd (.inl s))) :
    RawInterpretationProperties Γ₁ (Inductive.recrSubst ps (hs.projectionMotives η ls ps f maj)
        (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj)) hs.indices maj v) ∧
      HasFixedness Γ₁ (Inductive.recrSubst ps (hs.projectionMotives η ls ps f maj)
          (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj)) hs.indices maj v)
        ((Ctx.get v (E₂.allRecrTele η (.inl s) ls
            (((E₂.get η).block.ctors s c).ordinary f).level{ls})).subst
          (Inductive.recrSubst ps (hs.projectionMotives η ls ps f maj)
            (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj)) hs.indices maj)) := by
  have hblock := block_eq_map_struct hη
  have hps (p : Fin ι.nparams) := (pps p).typed
  have hA := hs.indType (η := η) hps
  have pbody := structure_projection_body_properties hsoundF.pred hI₀ hblock hs hB hR pps pmaj f hprev
  have pt := structure_projection_type_properties hsoundF.pred hI₀ hblock hs hB pps f
    fun g => (hprev g hR pps pmaj).toRawTyped
  have pms (t : ι.SortIdx) : RawTyped Γ₁ (hs.projectionMotives η ls ps f maj t)
      (E₂.allMotiveType η ls ps
        (((E₂.get η).block.ctors s c).ordinary f).level{ls} t) := by
    cases t with
    | inr a => exact Fin.elim0 (a.cast hs.no_nested)
    | inl t =>
      by_cases ht : t = s
      · subst ht
        rw [hs.projectionMotives_self, Env.allMotiveType_inl, hs.motiveType_self]
        exact pbody.lam hA pmaj.type
      · exact RawTyped.structure_projection_sibling_motive hsoundF hE₀ hI₀ hη hs hB pps f pt ht
  refine Env.forall_recrSubst (s := .inl s)
    (motive := fun _ e₁ _ t => RawInterpretationProperties Γ₁ e₁ ∧ HasFixedness Γ₁ e₁ t)
    (ps₂ := ps) (ms₂ := hs.projectionMotives η ls ps f maj)
    (mins₂ := hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj))
    (is₂ := hs.indices) (maj₂ := maj)
    (fun p => ⟨(pps p).term, (pps p).fixed⟩) (fun t => ⟨(pms t).term, (pms t).fixed⟩)
    (fun t d => ?_) hs.no_indices.elim ⟨pmaj.term, pmaj.fixed⟩ v
  cases t with
  | inr a => exact Fin.elim0 (a.cast hs.no_nested)
  | inl t =>
    by_cases ht : t = s
    · subst ht
      obtain rfl := hs.ctor_unique d
      have pc := RawTyped.structure_projection_case hsoundF hE₀ hI₀ hη hs hB hR pps f hrel pms hprev
      exact ⟨pc.term, pc.fixed⟩
    · have pc := RawTyped.structure_projection_sibling_case hsoundF hE₀ hI₀ hη hs hB hR pps f pt pms ht d
      exact ⟨pc.term, pc.fixed⟩

end Metalean.CoherentShape
