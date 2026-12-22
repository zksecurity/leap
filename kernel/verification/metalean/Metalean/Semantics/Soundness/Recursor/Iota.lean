/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.TypeTheory.Syntactic.Section
public import Metalean.Semantics.Soundness.Recursor.Typing
public import Metalean.Semantics.Soundness.Telescope.Basic
import Metalean.Semantics.Interpretation.Computation
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CategoryTheory Presheaf CoherentShape CodeAssignment IndSig

variable {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂} {ℓ : Nat}
  {ι : IndSig} {I₀ : Inductive ζ₀ ι} {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {η : Head ζ₂ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {Γ₁ Γ₂ Γ₃ : CtxCat E₂ ℓ}
  {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len} {ms : ι.SortIdx → Expr ζ₂ ℓ Γ₁.as.len}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ ℓ Γ₁.as.len}
  {ps₂ : Fin ι.nparams → Expr ζ₂ ℓ Γ₂.as.len} {ms₂ : ι.SortIdx → Expr ζ₂ ℓ Γ₂.as.len}
  {mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ ℓ Γ₂.as.len}
  (inst : CtorInstance Γ₂ η s c ls ps₂)

private abbrev stepIndIota (I₀ : Inductive ζ₀ ι) :
    E₀.as ⟶ (E₀.snoc (.inductive I₀)).as :=
  Env.Prefix.step Env.Prefix.refl

private theorem block_eq_map_iota {η : Head ζ₂ (.inductive ι)}
    (hη : η = Head.here.map pre₀.sigs) :
    (E₂.get η).block = I₀.map (stepIndIota I₀ ≫ pre₀).sigs := by
  subst hη
  rw [Env.get_block_eq_map pre₀]
  rfl

theorem CoherentShape.CtorInstance.fields_admissible (h : IndData Γ₁ η ls ps) (σ₁ : Γ₂.as ⟶ Γ₁.as)
    (hps : ∀ p, (ps p).subst σ₁.subst = ps₂ p)
    (pfield : RawTeleProperties E₂ Γ₁.as.ctx (((E₂.get η).block.ctors s c).fieldTele (E₂.get η).block η ls ps))
    (pf : ∀ f, RawTyped Γ₂ (inst.fds f) (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ inst.fds f))
    (prf : ∀ f, RawTyped Γ₂ (inst.recFds f)
      (((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps₂ inst.fds f))
    (σ₂ : Γ₃ ⟶ Γ₂) (ρ₁ ρ₂ : RawValuation Γ₃) (hsub : SemanticSubstitution σ₁ σ₂ ρ₁ ρ₂)
    (hsource : SourceAdmissible (σ₂ ≫ RawCtx.toCtx.map σ₁) ρ₁) (hρ : SourceAdmissible σ₂ ρ₂) :
    SemanticSubstitution (inst.fieldsHom h σ₁ hps) σ₂
        (ρ₁.pushFin fun i => (rawInterpret (piLimit E₂ ℓ) Γ₂ (Fin.append inst.fds inst.recFds i)).app _ σ₂.op ρ₂)
        ρ₂ ∧
      SourceAdmissible (σ₂ ≫ RawCtx.toCtx.map (inst.fieldsHom h σ₁ hps))
        (ρ₁.pushFin fun i => (rawInterpret (piLimit E₂ ℓ) Γ₂ (Fin.append inst.fds inst.recFds i)).app _ σ₂.op ρ₂) := by
  have hΔ := h.block.fieldTele s c Γ₁.as.wf h.param
  have hproj : inst.fieldsHom h σ₁ hps ≫ RawCtx.Hom.teleProjection hΔ = σ₁ :=
    RawCtx.Hom.ext (funext fun v => inst.fieldsSubst_base h σ₁ v)
  have hvar (i : Fin (CtorHead.mk η s c).arity) :
      inst.fieldsSubst σ₁ (fieldVar h s c i) = Fin.append inst.fds inst.recFds i := by
    cases i using Fin.addCases with
    | left f => exact (inst.fieldsSubst_ordinary h σ₁ f).trans (Fin.append_left _ _ f).symm
    | right f => exact (inst.fieldsSubst_recursive h σ₁ f).trans (Fin.append_right _ _ f).symm
  have ⟨hs, ha⟩ := pfield.extend_admissible (k := (CtorHead.mk η s c).arity) _
    (by simp only [CtorHead.arity, CtorHead.sig]; omega) hΔ (inst.fieldsHom h σ₁ hps)
    (fun i => by
      change RawInterpretationProperties Γ₂ (inst.fieldsSubst σ₁ (fieldVar h s c i))
      rw [hvar]
      cases i using Fin.addCases with
      | left f => rw [Fin.append_left]; exact (pf f).term
      | right f => rw [Fin.append_right]; exact (prf f).term)
    (fun i => by
      change HasFixedness Γ₂ (inst.fieldsSubst σ₁ (fieldVar h s c i))
        ((Ctx.get (fieldVar h s c i) (CtxCat.ctorFields h s c).as.ctx).subst (inst.fieldsSubst σ₁))
      cases i using Fin.addCases with
      | left f =>
        rw [inst.fieldsSubst_ordinary h σ₁ f, CtxCat.ctorFields_get_ordinary,
          inst.ordinaryFieldExpr_fieldsSubst σ₁ hps]
        exact (pf f).fixed
      | right f =>
        rw [inst.fieldsSubst_recursive h σ₁ f, CtxCat.ctorFields_get_recursive,
          inst.recursiveFieldExpr_fieldsSubst σ₁ hps]
        exact (prf f).fixed)
    σ₂ ρ₁ ρ₂ (by rwa [hproj]) (by rwa [hproj]) hρ
  have hv : (fun i : Fin (CtorHead.mk η s c).arity => (rawInterpret (piLimit E₂ ℓ) Γ₂
      (inst.fieldsSubst σ₁ (fieldVar h s c i))).app _ σ₂.op ρ₂) =
      fun i => (rawInterpret (piLimit E₂ ℓ) Γ₂ (Fin.append inst.fds inst.recFds i)).app _ σ₂.op ρ₂ :=
    funext fun i => by rw [hvar]
  rw [← hv]
  exact ⟨hs, ha⟩

variable (σ₁ : Γ₂.as ⟶ Γ₁.as) (hps : ∀ p, (ps p).subst σ₁.subst = ps₂ p)
  (hidx : ∀ i, E₂[Γ₂.as.ctx] ⊢ ((E₂.get η).block.ctors s c).targetIndex ls ps₂ inst.fds i :
    (E₂.get η).block.indexType ls s ps₂ (((E₂.get η).block.ctors s c).targetIndex ls ps₂ inst.fds) i)

include hps in
theorem CoherentShape.CtorInstance.recovery_index_name (h : IndData Γ₁ η ls ps)
    (f : Fin (ι.ctors s c).nfields) (i : Fin (ι.nindices s))
    (hi : ((E₂.get η).block.ctors s c).recoveryIndex f = some i) :
    inst.typed.names (Fin.castAdd (ι.ctors s c).nrecFields f) = Tm.label Γ₂.as (hidx i) := by
  have ht := h.block.targetIndex s c i
    (Ctor.forall_ordinarySubst le_rfl
      (fun p => by
        have hp := (h.param p).substitution (CtxCat.allCtorFieldsProjection h (.inl s) c).typed
        simp only [Inductive.paramType_subst] at hp
        have hwk (e : Expr ζ₂ ℓ Γ₁.as.len) :
            e.subst (CtxCat.allCtorFieldsProjection h (.inl s) c).subst =
              (e.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields := by
          simp only [CtxCat.allCtorFieldsProjection, RawCtx.Hom.teleProjection,
            Expr.wkN_eq_rename, Expr.subst_vars, Expr.rename_rename]
          rfl
        simp only [hwk] at hp
        exact hp)
      (CtorInstance.generic h s c).typed.ordinary)
  have he : ((E₂.get η).block.ctors s c).targetIndex ls ((ι.ctors s c).fieldParams ps)
        (ι.ctors s c).fieldOrdinary i =
      .var (fieldVar h s c (Fin.castAdd (ι.ctors s c).nrecFields f)) := by
    rw [Ctor.targetIndex_recovery hi]
    simp [CtorSig.fieldOrdinary, fieldVar, allFieldVar, Fin.natAdd]
  have hmap : Tm.label Γ₂.as (ht.substitution (inst.fieldsHom h σ₁ hps).typed) =
      inst.typed.names (Fin.castAdd (ι.ctors s c).nrecFields f) :=
    (Tm.map_label ht (inst.fieldsHom h σ₁ hps)).symm.trans
      ((congrArg ((Tm E₂ ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h σ₁ hps)).op)
        (Tm.label_eq_var ht he)).trans (inst.map_fieldsHom_fieldVar h σ₁ hps _))
  rw [← hmap]
  congr 1 <;> simp [CtorInstance.fieldsHom, CtorInstance.generic, CtorInstance.fieldsSubst,
    Expr.boundVars, hps, CtorSig.fieldParams]

include hps in
theorem proofConstructor_instance (h : RecData Γ₁ η ls l ps ms mins) (hrel : l.rel = true)
    (herased : (E₂.get η).block.level{ls} = .zero) (σ₂ : Γ₃ ⟶ Γ₂)
    (indices : Fin (ι.nindices s) → RawValue Γ₃) :
    proofConstructor h s (σ₂ ≫ RawCtx.toCtx.map σ₁)
        (fun i => (Tm E₂ ℓ).map σ₂.op (Tm.label Γ₂.as (hidx i))) indices =
      RawValue.ctor ⟨η, s, c⟩ (fun f => (Tm E₂ ℓ).map σ₂.op (inst.typed.names f))
        (recoveredField η s c ls indices) := by
  have ⟨hsingle, helig, hno⟩ := h.recovery_eligible hrel herased s c
  have hn : RecoveryNames η s c ls (fun i => Tm.label Γ₂.as (hidx i)) inst.typed.names := by
    intro f hf
    have ⟨i, hi⟩ := Ctor.recoveryIndex_exists helig ls f herased hf
    exact ⟨i, hi, inst.recovery_index_name σ₁ hps hidx h.toIndData f i hi⟩
  ext Γ₄ σ₃ y
  have hnames := hn.map (σ₃ ≫ σ₂)
  let sect := ((inst.section h σ₁ hps).pullback (σ₃ ≫ σ₂)).congr
    (Category.assoc σ₃ σ₂ (RawCtx.toCtx.map σ₁))
  have hsect : sect.names = fun f => (Tm E₂ ℓ).map (σ₃ ≫ σ₂).op (inst.typed.names f) := by
    simp [sect]
  have hrhs :
      (y ∈ (RawValue.ctor ⟨η, s, c⟩ (fun f => (Tm E₂ ℓ).map σ₂.op (inst.typed.names f))
        (recoveredField η s c ls indices)).app σ₃) ↔
      (y ∈ (RawValue.ctor ⟨η, s, c⟩ (fun f => (Tm E₂ ℓ).map (σ₃ ≫ σ₂).op (inst.typed.names f))
        (recoveredField η s c ls fun i => (indices i).pullback σ₃)).app (𝟙 Γ₄)) := by
    rw [← ΩLower.presheaf_map_mem_id, RawValue.pullback_ctor]
    simp [pullback_recoveredField]
  rw [hrhs]
  constructor
  · rintro (hy | ⟨c', sect', hn', hy⟩)
    · exact (ΩLower.app _ _).lower hy (ΩLower.bottom _ _)
    · have hc : c' = c := Fin.ext (by have := c'.isLt; have := c.isLt; omega)
      subst c'
      have hn' : RecoveryNames η s c ls
          (fun i => (Tm E₂ ℓ).map (σ₃ ≫ σ₂).op (Tm.label Γ₂.as (hidx i))) sect'.names := by
        simpa using hn'
      obtain rfl := CtorSection.eq_of_recovery h herased hno sect' sect hn' (by rwa [hsect])
      rwa [hsect] at hy
  · intro hy
    refine Or.inr ⟨c, sect, ?_, ?_⟩
    · rw [hsect]
      simpa using hnames
    · rwa [hsect]

variable (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
  (hη : η = Head.here.map pre₀.sigs)

include hsoundF hE₀ hI₀ hη

theorem RawSoundR.genericIHProperties (h : RecData Γ₁ η ls l ps ms mins)
    (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ₁ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c, RawTyped Γ₁ (mins t c) (E₂.allCaseFnType η ls ps ms t c))
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    RawTyped (CtxCat.allCtorFields h.toIndData s c)
      (genericIH h.toIndData l ms mins s c f)
      (genericIHType h.toIndData ms s c f) := by
  have h' := h.allIhTyping s c f
  have pargs := hsoundF.allFieldTargetArgProperties hE₀ hI₀ hη s c h.toIndData hR pps pms pmins f
  have pe := RawInterpretationProperties.mk
    (hsoundF.recr_ideal hE₀ hI₀ hη h' fun v => (pargs v).term.ideal)
    (HasSubstitution.recr h' fun v => (pargs v).term.subst)
  have fe := hsoundF.recr_fixed hE₀ hI₀ hη h' (fun v => (pargs v).term) fun v => (pargs v).fixed
  have pΔ := hsoundF.allFieldTelescopeProperties hE₀ hI₀ hη s c h.toIndData hR f pps
  have pmr := hsoundF.allRecursiveMotiveResult hE₀ hI₀ hη s c h.toIndData hR pps pms f
  rw [genericIH_eq_lam, genericIHType_eq_pi]
  exact RawTyped.ctxLam _ (allFieldTelescope_wf h.toIndData s c f) pΔ ⟨h'.typed, pmr.term, pe, fe⟩

omit hE₀ in
theorem RawSoundR.recursiveField_prop (h : IndData Γ₁ η ls ps)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₂ ℓ Γ₁.as.len)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pf : ∀ f, RawTyped Γ₁ (fds f) (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f))
    (herased : (E₂.get η).block.level{ls} = .zero) (hno : ι.nnested = 0)
    (f : Fin (ι.ctors s c).nrecFields) :
    E₂[Γ₁.as.ctx] ⊢ ((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps fds f : .prop ∧
      HasFixedness Γ₁ (((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps fds f) .prop := by
  have hblock := block_eq_map_iota hη
  have pσ := Ctor.forall_ordinarySubst (motive := fun e _ t => RawTyped Γ₁ e t)
    (ps₂ := ps) (fds₂ := fds) le_rfl pps pf
  let σ : Γ₁.as ⟶ (CtxCat.ctorSource h s c).as := ⟨_, fun v => (pσ v).typed⟩
  have hΔsrc := sourceTelescope_wf h s c f
  have pΔ := (SemanticHom.ofImages (CtxCat.ctorSource h s c).as.wf
    (RawSound.ordinaryPrefixProperties η hsoundF.pred hI₀ hblock s c ls _ le_rfl) σ
    (fun v => (pσ v).term) (fun v => (pσ v).fixed)).tele hΔsrc
      (hsoundF.recursiveArgumentProperties hI₀ hη s c h f)
  have hΔ := hΔsrc.substitution σ.typed
  let T := CtxCat.extendTele Γ₁ _ hΔ
  have hps_T (p : Fin ι.nparams) :
      E₂[T.as.ctx] ⊢ (ps p).wkN ((ι.ctors s c).recursiveArity f) :
        (E₂.get η).block.paramType ls (fun q => (ps q).wkN ((ι.ctors s c).recursiveArity f)) p := by
    have hp : E₂[T.as.ctx] ⊢ (ps p).wkN ((ι.ctors s c).recursiveArity f) :
        ((E₂.get η).block.paramType ls ps p).wkN ((ι.ctors s c).recursiveArity f) :=
      (pps p).typed.wkN
    simp only [Inductive.paramType_wkN] at hp
    exact hp
  have his_T (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
      E₂[T.as.ctx] ⊢ ((((E₂.get η).block.ctors s c).recursive f).instantiatedIndices η ls (Fin.append ps fds) i) :
        E₂.allIndexType η ls ((ι.ctors s c).recursiveTarget f)
          (fun q => (ps q).wkN ((ι.ctors s c).recursiveArity f))
          ((((E₂.get η).block.ctors s c).recursive f).instantiatedIndices η ls (Fin.append ps fds)) i := by
    have hi := (sourceIndexTyping h s c f i).substitution (σ.liftTele hΔsrc).typed
    simp only [Env.allIndexType_subst, RawCtx.Hom.liftTele, Expr.wkN_subst, Expr.subst_var, σ, Fin.append_left] at hi
    exact hi
  have htarget : ∀ (t : ι.SortIdx) (idxs : Fin (ι.allNindices t) → Expr ζ₂ ℓ T.as.len),
      (∀ i, E₂[T.as.ctx] ⊢ idxs i :
        E₂.allIndexType η ls t (fun q => (ps q).wkN ((ι.ctors s c).recursiveArity f)) idxs i) →
      E₂[T.as.ctx] ⊢ (E₂.get η).block.sortType η t ls
          (fun q => (ps q).wkN ((ι.ctors s c).recursiveArity f)) idxs : .prop ∧
        HasFixedness T ((E₂.get η).block.sortType η t ls
          (fun q => (ps q).wkN ((ι.ctors s c).recursiveArity f)) idxs) .prop := by
    intro t idxs hid
    cases t with
    | inr a => exact Fin.elim0 (a.cast hno)
    | inl s' =>
      have hI : IndTyping T η s' ls (fun p => (ps p).wkN ((ι.ctors s c).recursiveArity f)) idxs :=
        ⟨hps_T, hid⟩
      have hb : E₂[T.as.ctx] ⊢ .ind η s' ls (fun p => (ps p).wkN ((ι.ctors s c).recursiveArity f)) idxs :
          .sort (E₂.get η).block.level{ls} := .indDF hI.param hI.index
      have pb : HasFixedness T _ _ := HasFixedness.ind hI h.block
      rw [herased] at hb pb
      exact ⟨hb, pb⟩
  have ⟨hb, pb⟩ := htarget _ _ his_T
  exact ⟨Ctx.pi_prop _ T.as.wf hb, HasFixedness.pi_prop _ hΔ pΔ _ hb pb⟩

omit hE₀ in
theorem recoveredField_eq_instance (h : RecData Γ₁ η ls l ps ms mins) (hrel : l.rel = true)
    (herased : (E₂.get η).block.level{ls} = .zero) (inst : CtorInstance Γ₁ η s c ls ps)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pf : ∀ f, RawTyped Γ₁ (inst.fds f)
      (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps inst.fds f))
    (prf : ∀ f, RawTyped Γ₁ (inst.recFds f)
      (((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps inst.fds f))
    (σ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂) (hρ : SourceAdmissible σ ρ) :
    recoveredField η s c ls (fun i =>
        (rawInterpret (piLimit E₂ ℓ) Γ₁ (((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)).app _ σ.op ρ) =
      fun f => (rawInterpret (piLimit E₂ ℓ) Γ₁ (Fin.append inst.fds inst.recFds f)).app _ σ.op ρ := by
  have hblock := block_eq_map_iota hη
  have ⟨_, helig, hno⟩ := h.recovery_eligible hrel herased s c
  have hctx (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) := h.block.ordinaryClosedWF s c ls k hk
  funext f
  cases f using Fin.addCases with
  | left f =>
    simp only [recoveredField, Fin.append_left]
    split
    · rename_i hf
      have ⟨i, hi⟩ := Ctor.recoveryIndex_exists helig ls f herased hf
      rw [hi]
      exact congrArg (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ.op ρ)
        (Ctor.targetIndex_recovery hi ls ps inst.fds)
    · rename_i hf
      have pσ := Ctor.forall_ordinarySubst (motive := fun e _ t => RawTyped Γ₁ e t)
        (ps₂ := ps) (fds₂ := fun g => inst.fds (g.castLE f.isLt.le)) f.isLt.le pps fun g => pf (g.castLE f.isLt.le)
      let τ : Γ₁.as ⟶ (⟨_, hctx f.val f.isLt.le⟩ : CtxCat E₂ ℓ).as :=
        ⟨_, fun v => (pσ v).typed⟩
      have hp := (SemanticHom.ofImages (hctx _ _)
        (RawSound.ordinaryPrefixProperties η hsoundF.pred hI₀ hblock s c ls _ _)
        τ (fun v => (pσ v).term) (fun v => (pσ v).fixed)).typed
        (RawSound.ordinaryTypeJudgment η hsoundF.pred hI₀ hblock s c ls f (hctx _ _)).toRawTyped
      have hz : (((E₂.get η).block.ctors s c).ordinary f).level{ls} = .zero := by simpa using hf
      rw [Expr.subst_sort, hz] at hp
      have hsrt := hp.fixed hp.typed σ ρ hρ
      rw [rawInterpret_sort] at hsrt
      exact (((pf f).fixed (pf f).typed σ ρ hρ).symm.trans
        (piLimit_rawExtend_prop _ hsrt _ _)).symm
  | right f =>
    simp only [recoveredField, Fin.append_right]
    have ⟨ht, hp⟩ := hsoundF.recursiveField_prop hI₀ hη h.toIndData inst.fds pps pf herased hno f
    have hsort := hp ht σ ρ hρ
    rw [rawInterpret_sort] at hsort
    exact (((prf f).fixed (prf f).typed σ ρ hρ).symm.trans
      (piLimit_rawExtend_prop _ hsort _ _)).symm

theorem rawInterpret_iotaRhs (h : RecData Γ₁ η ls l ps ms mins) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ₁ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c, RawTyped Γ₁ (mins t c) (E₂.allCaseFnType η ls ps ms t c))
    (inst : CtorInstance Γ₁ η s c ls ps)
    (pf : ∀ f, RawTyped Γ₁ (inst.fds f) (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps inst.fds f))
    (prf : ∀ f, RawTyped Γ₁ (inst.recFds f)
      (((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps inst.fds f))
    (pih : ∀ f, RawTyped Γ₁ (inst.ih l ms mins f)
        (((E₂.get η).block.ctors s c).ihTypeWith η ls ms ps inst.fds inst.recFds f))
    (σ₁ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂) (hρ : SourceAdmissible σ₁ ρ) :
    (rawInterpret (piLimit E₂ ℓ) Γ₁
      ((E₂.get η).block.iotaRhs η ls l ps ms mins s c inst.fds inst.recFds)).app _ σ₁.op ρ =
      rawApps ((rawInterpret (piLimit E₂ ℓ) Γ₁ (mins (.inl s) c)).app _ σ₁.op ρ)
        (Fin.append (fun i => (Tm E₂ ℓ).map σ₁.op (inst.typed.names i))
          (fun f => (Tm E₂ ℓ).map σ₁.op (inst.ihName h f)))
        (Fin.append
          (fun i => (rawInterpret (piLimit E₂ ℓ) Γ₁ (Fin.append inst.fds inst.recFds i)).app _ σ₁.op ρ)
          (fun f => (rawInterpret (piLimit E₂ ℓ) Γ₁ (inst.ih l ms mins f)).app _ σ₁.op ρ)) := by
  let Δ := E₂.allCaseTele η ls ps ms (.inl s) c
  have hΔ := h.block.allCaseTele (.inl s) c Γ₁.as.wf h.param h.motive
  have pΔ := hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inl s) c h.toIndData hR pps pms
  have ⟨_, _, hsort⟩ := Ctx.pi_isType_inv Δ Γ₁.as.wf (h.case (.inl s) c).regular.choose_spec
  have pt := hsoundF.allCaseTypeProperties hE₀ hI₀ hη h.toIndData hR pps pms (.inl s) c
  have pσ := Ctor.forall_caseSubst (motive := fun _ e t => RawTyped Γ₁ e t)
    (fun v => (RawJudgment.var hR v).toRawTyped) pf prf pih
  let σ : Γ₁.as ⟶ (CtxCat.extendTele Γ₁ Δ hΔ).as := ⟨_, fun v => (pσ v).typed⟩
  have hk : Γ₁.as.len + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields +
      (ι.ctors s c).nrecFields) = (CtxCat.extendTele Γ₁ Δ hΔ).as.len := by
    dsimp [Δ, Env.allCaseTele, Env.allFieldTele, Env.allIhTele,
      IndSig.allCtorNfields, IndSig.allCtorNrecFields, IndSig.allCtorNIhs]; omega
  have hbase : σ ≫ RawCtx.Hom.teleProjection hΔ = 𝟙 Γ₁.as := by
    apply RawCtx.Hom.ext
    funext v
    exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _))
  have q := RawTyped.apps Δ hk hΔ pΔ hsort (pt _) σ
    (by rw [hbase]; exact .id Γ₁) (fun i => pσ ((Fin.natAdd Γ₁.as.len i).cast hk))
    (by simp only [hbase, RawCtx.Hom.id_subst, Expr.subst_id]; exact pmins (.inl s) c)
  let ns := Fin.append (Fin.append (Fin.append (Tm.varLabel Γ₁)
    (fun f => Tm.label Γ₁.as (pf f).typed)) (fun f => Tm.label Γ₁.as (prf f).typed))
      (fun f => Tm.label Γ₁.as (pih f).typed)
  have hn := Ctor.forall_caseSubst (Γ := Γ₁.as.ctx) (ctor := (E₂.get η).block.ctors s c)
    (η := η) (ls := ls) (ps := ps) (ms := ms) (fds := inst.fds) (recFds := inst.recFds)
    (ihs := inst.ih l ms mins)
    (motive := fun v e t => ∀ ht : E₂[Γ₁.as.ctx] ⊢ e : t, Tm.label Γ₁.as ht = ns v)
    (by intro v ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_left, Fin.append_left]; exact Tm.label_eq_var ht rfl)
    (by intro f ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_left, Fin.append_right])
    (by intro f ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_right])
    (by intro f ht; dsimp only [ns]; rw [Fin.append_right])
  have hargs : (fun i => σ.subst ((Fin.natAdd Γ₁.as.len i).cast hk)) =
      Fin.append (Fin.append inst.fds inst.recFds) (inst.ih l ms mins) := by
    funext i
    dsimp only [σ, CtorSig.caseSubst]
    rw [Fin.append_assoc, Fin.append_assoc]
    simp only [Function.comp_def, Fin.append_assoc]
    exact Fin.append_right _ _ (i.cast (Nat.add_assoc ..))
  have hnσ : (fun i => Tm.label Γ₁.as (σ.typed ((Fin.natAdd Γ₁.as.len i).cast hk))) =
      Fin.append (Fin.append (fun f => Tm.label Γ₁.as (pf f).typed)
        (fun f => Tm.label Γ₁.as (prf f).typed)) (fun f => Tm.label Γ₁.as (pih f).typed) := by
    funext i
    refine (hn _ (σ.typed _)).trans ?_
    dsimp only [ns]
    rw [Fin.append_assoc, Fin.append_assoc]
    simp only [Function.comp_def, Fin.append_assoc]
    exact Fin.append_right _ _ (i.cast (Nat.add_assoc ..))
  have he := q.2 σ₁ ρ hρ
  rw [congrArg (fun ns => fun i => (Tm E₂ ℓ).map σ₁.op (ns i)) hnσ] at he
  simp only [congrFun hargs] at he
  rw [Fin.append_comp _ _ (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ₁.op ρ),
    Fin.append_comp _ _ ((Tm E₂ ℓ).map σ₁.op)] at he
  simp only [Inductive.iotaRhs, Expr.apps_append, CtorTyping.names,
    CtorInstance.ihName, CtorInstance.ih, Inductive.iotaIHs, Fin.append_comp] at he ⊢
  exact he

theorem RawSoundR.iota (h : RecData Γ₁ η ls l ps ms mins)
    (hrel : l.rel = true) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx) (inst : CtorInstance Γ₁ η s c ls ps)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ₁ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c, RawTyped Γ₁ (mins t c) (E₂.allCaseFnType η ls ps ms t c))
    (pf : ∀ f, RawTyped Γ₁ (inst.fds f)
      (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps inst.fds f))
    (prf : ∀ f, RawTyped Γ₁ (inst.recFds f)
      (((E₂.get η).block.ctors s c).recursiveFieldExpr (E₂.get η).block η ls ps inst.fds f))
    (heq : E₂[Γ₁.as.ctx] ⊢ .recr η (.inl s) ls l ps ms mins
        (fun i => ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)
        (.ctor η s c ls ps inst.fds inst.recFds) ≡
      (E₂.get η).block.iotaRhs η ls l ps ms mins s c inst.fds inst.recFds :
      (E₂.get η).block.iotaType η ls ps ms s c inst.fds inst.recFds)
    (prhs : RawTyped Γ₁
      ((E₂.get η).block.iotaRhs η ls l ps ms mins s c inst.fds inst.recFds)
      ((E₂.get η).block.iotaType η ls ps ms s c inst.fds inst.recFds)) :
    HasEquality Γ₁
      (.recr η (.inl s) ls l ps ms mins
        (fun i => ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)
        (.ctor η s c ls ps inst.fds inst.recFds))
      ((E₂.get η).block.iotaRhs η ls l ps ms mins s c inst.fds inst.recFds) := by
  have hblock := block_eq_map_iota hη
  intro Γ₂ σ₁ ρ₁ hρ
  have hr := RecTyping.iota h.block h.allowed Γ₁.as.wf h.param h.motive h.case
    inst.typed.ordinary inst.typed.recursive
  have pσ := Ctor.forall_ordinarySubst (motive := fun e _ t => RawTyped Γ₁ e t)
    (ps₂ := ps) (fds₂ := inst.fds) le_rfl pps pf
  let σsrc : Γ₁.as ⟶ (CtxCat.ctorSource h.toIndData s c).as := ⟨_, fun v => (pσ v).typed⟩
  have hsrc := SemanticHom.ofImages (CtxCat.ctorSource h.toIndData s c).as.wf
    (RawSound.ordinaryPrefixProperties η hsoundF.pred hI₀ hblock s c ls _ le_rfl) σsrc
    (fun v => (pσ v).term) (fun v => (pσ v).fixed)
  have pis i := hsrc.typed (hsoundF.sourceIndexProperties hI₀ hη s c h.toIndData i)
  simp only [Inductive.indexType_subst, Expr.subst_var, σsrc, Fin.append_left] at pis
  have pmaj := RawTyped.ctor hsoundF.pred hI₀ hblock h.block pps pf prf
  have pargs := Inductive.forall_recrSubst_image (s := .inl s)
    (motive := fun e => RawInterpretationProperties Γ₁ e)
    (fun p => (pps p).term) (fun t => (pms t).term) (fun t c => (pmins t c).term)
    (fun i => (pis i).term) pmaj.term
  have fargs := Env.forall_recrSubst (s := .inl s)
    (motive := fun _ e _ t => HasFixedness Γ₁ e t)
    (ps₂ := ps) (ms₂ := ms) (mins₂ := mins)
    (is₂ := ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds)
    (maj₂ := .ctor η s c ls ps inst.fds inst.recFds)
    (fun p => @(pps p).fixed) (fun t => @(pms t).fixed) (fun t c => @(pmins t c).fixed)
    (fun i => (pis i).fixed) @pmaj.fixed
  let hd := hr.toRecDecl
  let gen := RecTyping.generic hd (.inl s)
  let σ' := σ₁ ≫ RawCtx.toCtx.map hr.recrHom
  let ρ' := RawValuation.pushFin (fun _ => ⊥) fun v =>
    (rawInterpret (piLimit E₂ ℓ) Γ₁ (Inductive.recrSubst (s := .inl s) ps ms mins
      (fun i => ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)
      (.ctor η s c ls ps inst.fds inst.recFds) v)).app _ σ₁.op ρ₁
  let xs : Fin (allCtorHead E₂ η (.inl s) c).arity → RawValue Γ₂ :=
    fun i => (rawInterpret (piLimit E₂ ℓ) Γ₁ (Fin.append inst.fds inst.recFds i)).app _ σ₁.op ρ₁
  have hps (p : Fin ι.nparams) :
      (Expr.var (RecrBinder.param (s := .inl s) p).resolve).subst hr.recrHom.subst = ps p :=
    Inductive.recrSubst_param ps ms mins _ _ p
  have hms (t : ι.SortIdx) :
      (Expr.var (RecrBinder.motive (s := .inl s) t).resolve).subst hr.recrHom.subst = ms t :=
    Inductive.recrSubst_motive ps ms mins _ _ t
  have hmins (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)) :
      (Expr.var (RecrBinder.case (s := .inl s) t c₁).resolve).subst hr.recrHom.subst = mins t c₁ :=
    Inductive.recrSubst_case ps ms mins _ _ t c₁
  have ppsG := fun p => hsoundF.genericTyped hE₀ hI₀ hη hd (.inl s) (.param p)
  have pmsG := fun t => hsoundF.genericTyped hE₀ hI₀ hη hd (.inl s) (.motive t)
  have pminsG := fun t c => hsoundF.genericTyped hE₀ hI₀ hη hd (.inl s) (.case t c)
  have hRG := RawTeleProperties.append .nil (hsoundF.recrTeleProperties hE₀ hI₀ hη hd (.inl s))
  have pfieldG := (hsoundF.fieldTeleProperties hE₀ hI₀ hη s c gen.toIndData ppsG).1
  have hadmRecr := hsoundF.recrHom_admissible hE₀ hI₀ hη hr pargs fargs σ₁ ρ₁ hρ
  have hsubRecr := SemanticSubstitution.ofHom (CtxCat.recr hd (.inl s)).as.wf hr.recrHom σ₁ ρ₁
    (fun v => (pargs v).subst) hρ
  have ⟨hsubF, hadmF⟩ := inst.fields_admissible gen.toIndData hr.recrHom hps pfieldG pf prf σ₁ ρ' ρ₁
    hsubRecr hadmRecr hρ
  have hxs (i : Fin (CtorHead.mk η s c).arity) : (xs i).IsDirected := by
    cases i using Fin.addCases with
    | left f =>
      simp only [xs, Fin.append_left]
      exact (pf f).term.ideal σ₁ ρ₁ hρ
    | right f =>
      simp only [xs, Fin.append_right]
      exact (prf f).term.ideal σ₁ ρ₁ hρ
  have hfields : SemanticHom (inst.fieldsHom gen.toIndData hr.recrHom hps) := {
    image v := by
      cases v using Fin.addCases with
      | left v =>
        cases v using Fin.addCases <;> simp [CtorInstance.fieldsHom, CtorInstance.fieldsSubst]
        · exact (pargs _).subst
        · exact (pf _).term.subst
      | right f => simpa [CtorInstance.fieldsHom, CtorInstance.fieldsSubst] using (prf f).term.subst
    admissible _ τ ρ hρ := ⟨_, inst.fields_admissible gen.toIndData hr.recrHom hps pfieldG pf prf
      τ _ ρ (SemanticSubstitution.ofHom (CtxCat.recr hd (.inl s)).as.wf hr.recrHom τ ρ
        (fun v => (pargs v).subst) hρ)
      (hsoundF.recrHom_admissible hE₀ hI₀ hη hr pargs fargs τ ρ hρ) hρ⟩ }
  have pih f : RawTyped Γ₁ (inst.ih l ms mins f)
      (((E₂.get η).block.ctors s c).ihTypeWith η ls ms ps inst.fds inst.recFds f) := by
    rw [← inst.ih_fieldsSubst gen.toRecData hr.recrHom hps hms hmins f,
      ← inst.ihType_fieldsSubst gen.toRecData hr.recrHom hps hms f]
    exact hfields.typed (hsoundF.genericIHProperties hE₀ hI₀ hη gen.toRecData hRG ppsG pmsG pminsG (.inl s) c f)
  have hcase (f : Fin (ι.ctors s c).nrecFields) :
      rawApps ((recursorHyp (piLimit E₂ ℓ) (fun Γ₁ e _ => rawInterpret (piLimit E₂ ℓ) Γ₁ e) hd
          (recursor (piLimit E₂ ℓ) hd) (.inl s) c f).app _ σ'.op ρ')
        (fun i => (Tm E₂ ℓ).map σ₁.op (inst.typed.names i)) xs =
      (rawInterpret (piLimit E₂ ℓ) Γ₁ (inst.ih l ms mins f)).app _ σ₁.op ρ₁ := by
    have hproj : inst.fieldsHom gen.toIndData hr.recrHom hps ≫
        RawCtx.Hom.teleProjection (gen.block.allFieldTele (.inl s) c (CtxCat.recr hd (.inl s)).as.wf gen.param) =
          hr.recrHom :=
      RawCtx.Hom.ext (funext fun v => inst.fieldsSubst_base gen.toIndData hr.recrHom v)
    have pe := (hsoundF.genericIHProperties hE₀ hI₀ hη gen.toRecData hRG ppsG pmsG pminsG (.inl s) c f).term
    rw [recursorHyp_eq (piLimit E₂ ℓ) hd hrel (.inl s) c f]
    have hβ := RawFamily.ctxLam_openBeta (Γ₁ := CtxCat.recr hd (.inl s)) (E₂.allFieldTele η ls
        (fun p => .var (RecrBinder.param (s := .inl s) p).resolve) (.inl s) c)
      (k := (CtorHead.mk η s c).arity)
      (by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields, CtorHead.arity, CtorHead.sig]; omega)
      (gen.block.allFieldTele (.inl s) c (CtxCat.recr hd (.inl s)).as.wf gen.param)
      pfieldG
      (allFieldTele_headRank_lt (CtxCat.recr hd (.inl s))
        (fun p => .var (RecrBinder.param p).resolve) (fun _ => Expr.headRank_var_le _) (.inl s) c)
      (rawInterpret (piLimit E₂ ℓ) (CtxCat.allCtorFields gen.toIndData (.inl s) c)
        (genericIH gen.toIndData l (fun t => .var (RecrBinder.motive t).resolve)
          (fun t c₁ => .var (RecrBinder.case t c₁).resolve) (.inl s) c f))
      (rawInterpret_isFinitary _ _ _)
      pe.ideal (σ₁ ≫ RawCtx.toCtx.map (inst.fieldsHom gen.toIndData hr.recrHom hps)) ρ' xs hadmF
    have hcomp : (σ₁ ≫ RawCtx.toCtx.map (inst.fieldsHom gen.toIndData hr.recrHom hps)) ≫
        RawCtx.toCtx.map (RawCtx.Hom.teleProjection (gen.block.allFieldTele (.inl s) c (CtxCat.recr hd (.inl s)).as.wf gen.param)) = σ' := by
      dsimp only [σ']
      rw [Category.assoc]
      congr 1
      exact (RawCtx.toCtx.map_comp _ _).symm.trans (congrArg RawCtx.toCtx.map hproj)
    refine Eq.trans ?_ (hβ.trans ?_)
    · refine congrArg₂ (fun F ns => rawApps F ns xs) ?_ ?_
      · exact congrArg (fun τ => (RawFamily.ctxLam (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e)
          (CtxCat.recr hd (.inl s)) _ _ _ _).app _ (Quiver.Hom.op τ) ρ') hcomp.symm
      · funext i
        rw [op_comp, Functor.map_comp_apply]
        exact congrArg _ (inst.map_fieldsHom_fieldVar gen.toIndData hr.recrHom hps i).symm
    · exact (pe.subst (inst.fieldsHom gen.toIndData hr.recrHom hps) σ₁ _ ρ₁ hsubF hadmF).symm.trans
        (congrArg (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ₁.op ρ₁)
          (inst.ih_fieldsSubst gen.toRecData hr.recrHom hps hms hmins f))
  have hname (hstruct : AllIsStructure E₂ η (.inl s) c) :
      ((inst.section gen.toRecData hr.recrHom hps).pullback σ₁).ProjectsFrom hstruct
        ((Tm E₂ ℓ).map σ'.op
          (Tm.varLabel (CtxCat.recr hd (.inl s)) (RecrBinder.major (s := .inl s)).resolve)) := by
    have hs : (E₂.get η).block.IsStructure s c := hstruct
    have hA := hs.indType gen.param
    have hi : (fun i => (Expr.var (RecrBinder.index (s := .inl s) i).resolve :
        Expr ζ₂ ℓ (CtxCat.recr hd (.inl s)).as.len)) = hs.indices :=
      funext hs.no_indices.elim
    have hvar : E₂[(CtxCat.recr hd (.inl s)).as.ctx] ⊢ .var (RecrBinder.major (s := .inl s)).resolve :
        .ind η s ls (fun p => .var (RecrBinder.param p).resolve) hs.indices := by
      have hm := gen.major
      rwa [hi] at hm
    rw [← Tm.label_eq_var hvar rfl]
    have hrec : inst.recFds = hs.recursive := funext (hs.no_recursive _ _).elim
    have hmaj : E₂[Γ₁.as.ctx] ⊢ .ctor η s c ls ps inst.fds hs.recursive :
        .ind η s ls ps hs.indices := by
      have hm := hr.major
      rwa [hrec, show (fun i => ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i) = hs.indices from
        funext hs.no_indices.elim] at hm
    let msect := (Raw.ContextSection.ofTerm hA hvar).pullbackId σ'
    let sect := CtorSection.ofMajor (h := gen.toRecData) (s := .inl s) (c := c) hs msect
    have heq : sect = (inst.section gen.toRecData hr.recrHom hps).pullback σ₁ := by
      apply CtorSection.eq_of_names_eq
      funext i
      dsimp only [allCtorHead, CtorHead.arity, CtorHead.sig] at i
      cases i using Fin.addCases with
      | right f => exact (hs.no_recursive _ _).elim f
      | left f =>
        change sect.names (Fin.castAdd (ι.ctors s c).nrecFields f) = _
        rw [sect.proj_name hs hvar ⟨msect, rfl⟩ f,
          CtorSection.names_pullback, CtorInstance.names_section]
        change (Tm E₂ ℓ).map (σ₁ ≫ RawCtx.toCtx.map hr.recrHom).op _ = _
        rw [op_comp, Functor.map_comp_apply, Tm.map_label]
        apply congrArg ((Tm E₂ ℓ).map σ₁.op)
        trans Tm.proj hs h.block ls ps h.param f (Tm.label Γ₁.as hmaj) rfl
        · congr 1
          · rw [Inductive.IsStructure.projType_subst]
            congr 1
            · funext p; exact hps p
            · change (Expr.var (RecrBinder.major (s := .inl s)).resolve).subst hr.recrHom.subst = _
              rw [Expr.subst_var]; dsimp only [RecTyping.recrHom]
              rw [Inductive.recrSubst_major, hrec]
          · rw [Inductive.IsStructure.projTerm_subst]
            congr 1
            · funext p; exact hps p
            · change (Expr.var (RecrBinder.major (s := .inl s)).resolve).subst hr.recrHom.subst = _
              rw [Expr.subst_var]; dsimp only [RecTyping.recrHom]
              rw [Inductive.recrSubst_major, hrec]
        · simpa [CtorTyping.names] using
            Tm.proj_ctor_label hs h.block ls ps h.param inst.fds hmaj inst.typed.ordinary f
    exact heq ▸ (show sect.ProjectsFrom hs _ from ⟨msect, rfl⟩)
  have hX : (recoverMajor gen.toRecData (.inl s) (𝟙 (CtxCat.recr hd (.inl s)))
      (fun i => Tm.varLabel (CtxCat.recr hd (.inl s)) (RecrBinder.index i).resolve)
      (fun i => RawFamily.lookup (Var.db (RecrBinder.index i).resolve))
      (RawFamily.lookup (Var.db (RecrBinder.major (s := .inl s)).resolve))).app _ σ'.op ρ' =
      RawValue.ctor (allCtorHead E₂ η (.inl s) c)
        ((inst.section gen.toRecData hr.recrHom hps).pullback σ₁).names xs := by
    rw [CtorSection.names_pullback, CtorInstance.names_section]
    by_cases hcar : Level.rel ((E₂.get η).block.level{ls}) = true
    · simp only [recoverMajor, hcar]
      change ρ' (Var.db (RecrBinder.major (s := .inl s)).resolve) = _
      dsimp only [ρ']
      rw [RawValuation.pushFin_variable, Inductive.recrSubst_major, rawInterpret_ctor_typed _ inst.typed hcar]
      rfl
    · have hz : (E₂.get η).block.level{ls} = .zero := by simpa using hcar
      have hnames : (fun i => (Tm E₂ ℓ).map σ'.op
          (Tm.varLabel (CtxCat.recr hd (.inl s)) (RecrBinder.index (s := .inl s) i).resolve)) =
          fun i => (Tm E₂ ℓ).map σ₁.op (Tm.label Γ₁.as (hr.index i)) := by
        funext i
        rw [op_comp, Functor.map_comp_apply,
          ← Tm.label_eq_var (hsoundF.genericTyped hE₀ hI₀ hη hd (.inl s) (.index i)).typed rfl, Tm.map_label]
        congr 2
        · change (E₂.allIndexType η ls (.inl s)
            (fun p => .var (RecrBinder.param (s := .inl s) p).resolve)
            (fun j => .var (RecrBinder.index j).resolve) i).subst hr.recrHom.subst = _
          rw [Env.allIndexType_subst]
          congr 1
          · funext p; exact hps p
          · funext j; exact Inductive.recrSubst_index ps ms mins _ _ j
        · exact Inductive.recrSubst_index ps ms mins _ _ i
      have hvals : (fun i => ρ' (Var.db (RecrBinder.index (s := .inl s) i).resolve)) =
          fun i => (rawInterpret (piLimit E₂ ℓ) Γ₁ (((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)).app _ σ₁.op ρ₁ := by
        funext i
        dsimp only [ρ']
        rw [RawValuation.pushFin_variable, Inductive.recrSubst_index]
      simp only [recoverMajor, hcar]
      change proofConstructor gen.toRecData s (σ' ≫ 𝟙 _)
        (fun i => (Tm E₂ ℓ).map σ'.op (Tm.varLabel _ (RecrBinder.index (s := .inl s) i).resolve))
        (fun i => ρ' (Var.db (RecrBinder.index (s := .inl s) i).resolve)) = _
      rw [Category.comp_id]
      refine (congrArg₂ (proofConstructor gen.toRecData s σ') hnames hvals).trans ?_
      refine (proofConstructor_instance inst hr.recrHom hps hr.index gen.toRecData hrel hz σ₁ _).trans ?_
      rw [recoveredField_eq_instance hsoundF hI₀ hη h hrel hz inst pps pf prf σ₁ ρ₁ hρ]
      rfl
  have hpayload : (recursorPayload (piLimit E₂ ℓ) (fun Γ₁ e _ => rawInterpret (piLimit E₂ ℓ) Γ₁ e) hd
      (recursor (piLimit E₂ ℓ) hd) (.inl s)).app _ σ'.op ρ' =
      (rawInterpret (piLimit E₂ ℓ) Γ₁ ((E₂.get η).block.iotaRhs η ls l ps ms mins s c inst.fds inst.recFds)).app _
        σ₁.op ρ₁ := by
    unfold recursorPayload
    rw [RawActionFamily.apply_app, rawRecCaseFamily_value, hX,
      rawRecCase_ctor gen.toRecData _ _ σ' ρ' _ xs hxs _ hname,
      rawInterpret_iotaRhs hsoundF hE₀ hI₀ hη h hR pps pms
        pmins inst pf prf pih σ₁ ρ₁ hρ]
    simp only [CtorSection.names_pullback, CtorInstance.names_section, CtorSection.ihName_pullback,
      inst.ihName_section gen.toRecData hr.recrHom hps hms hmins h, caseArgs]
    congr 1
    · change ρ' (Var.db (RecrBinder.case (s := .inl s) (.inl s) c).resolve) = _
      dsimp only [ρ']
      rw [RawValuation.pushFin_variable, Inductive.recrSubst_case]
    · congr 1
      funext f
      exact hcase f
  have hn : Tm.label (t := Inductive.motiveResult (ms (.inl s))
      (fun i => ((E₂.get η).block.ctors s c).targetIndex ls ps inst.fds i)
      (.ctor η s c ls ps inst.fds inst.recFds)) Γ₁.as heq.left = Tm.label Γ₁.as prhs.typed :=
    Tm.label_eq (IsType.typeEq heq.left.regular) heq
  rw [hsoundF.recr_value hE₀ hI₀ hη hr pargs fargs hrel σ₁ ρ₁ hρ, hpayload, hn]
  exact prhs.fixed prhs.typed σ₁ ρ₁ hρ

/-! ### Auxiliary-Sort Iota Soundness (Lemma 3.13) -/

omit hsoundF hE₀ hI₀ hη in
theorem CoherentShape.AuxCtorInstance.fields_admissible
    {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    (inst : AuxCtorInstance Γ₂ η a ca ls ps₂)
    (h : IndData Γ₁ η ls ps) (σ₁ : Γ₂.as ⟶ Γ₁.as)
    (hps : ∀ p, (ps p).subst σ₁.subst = ps₂ p)
    (pfield : RawTeleProperties E₂ Γ₁.as.ctx (E₂.allFieldTele η ls ps (.inr a) ca))
    (pf : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₂ (inst.fds f)
        ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
          (I.auxParams η a ls ps₂) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).1.symm)))
    (prf : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₂ (inst.recFds f)
        ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps₂) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).2.symm)))
    (σ₂ : Γ₃ ⟶ Γ₂) (ρ₁ ρ₂ : RawValuation Γ₃) (hsub : SemanticSubstitution σ₁ σ₂ ρ₁ ρ₂)
    (hsource : SourceAdmissible (σ₂ ≫ RawCtx.toCtx.map σ₁) ρ₁) (hρ : SourceAdmissible σ₂ ρ₂) :
    SemanticSubstitution (inst.fieldsHom h σ₁ hps) σ₂
        (ρ₁.pushFin fun i : Fin (allCtorHead E₂ η (.inr a) ca).arity =>
          (rawInterpret (piLimit E₂ ℓ) Γ₂
            (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i)).app _ σ₂.op ρ₂)
        ρ₂ ∧
      SourceAdmissible (σ₂ ≫ RawCtx.toCtx.map (inst.fieldsHom h σ₁ hps))
        (ρ₁.pushFin fun i : Fin (allCtorHead E₂ η (.inr a) ca).arity =>
          (rawInterpret (piLimit E₂ ℓ) Γ₂
            (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i)).app _ σ₂.op ρ₂) := by
  let I := (E₂.get η).block
  let aux := I.auxSorts a
  let I_a := (E₂.get aux.head).block
  let c' := ca.cast aux.nctors_eq.symm
  have hΔ := h.block.allFieldTele (.inr a) ca Γ₁.as.wf h.param
  have hproj : inst.fieldsHom h σ₁ hps ≫ RawCtx.Hom.teleProjection hΔ = σ₁ := by
    apply RawCtx.Hom.ext; funext v
    change (Expr.var ((v.castAdd _).castAdd _)).subst (inst.fieldsHom h σ₁ hps).subst = σ₁.subst v
    rw [Expr.subst_var, inst.fieldsHom_subst, AuxCtorInstance.fieldsSubst, Fin.append_left, Fin.append_left]
  have hk : Γ₁.as.len + (allCtorHead E₂ η (.inr a) ca).arity =
      (CtxCat.allCtorFields h (.inr a) ca).as.len := by
    rw [allCtorHead_arity]; dsimp [CtxCat.allCtorFields, CtxCat.extendTele]; omega
  have hvar (i : Fin (allCtorHead E₂ η (.inr a) ca).arity) :
      (inst.fieldsHom h σ₁ hps).subst ⟨Γ₁.as.len + i.val, by rw [← hk]; omega⟩ =
        Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i := by
    rw [inst.fieldsHom_subst, AuxCtorInstance.fieldsSubst]
    have hcore : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (fds : Fin no → Expr ζ₂ ℓ Γ₂.as.len) (recFds : Fin nr → Expr ζ₂ ℓ Γ₂.as.len)
        (i : Fin ((aux.containerSig.ctors aux.sort c').nfields + (aux.containerSig.ctors aux.sort c').nrecFields)),
        Fin.append (Fin.append σ₁.subst fds) recFds ⟨Γ₁.as.len + i.val, by omega⟩ =
          Fin.append (fun f => fds (f.cast ho)) (fun f => recFds (f.cast hr)) i := by
      rintro _ _ rfl rfl fds recFds i
      cases i using Fin.addCases with
      | left f =>
        rw [Fin.append_left]
        have hidx : (⟨Γ₁.as.len + ↑(f.castAdd (aux.containerSig.ctors aux.sort c').nrecFields),
            by omega⟩ :
            Fin (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
              (aux.containerSig.ctors aux.sort c').nrecFields)) =
            (Fin.natAdd Γ₁.as.len f).castAdd (aux.containerSig.ctors aux.sort c').nrecFields := by
          ext; simp [Fin.natAdd]
        rw [hidx, Fin.append_left, Fin.append_right]
        rfl
      | right f =>
        rw [Fin.append_right]
        have hidx : (⟨Γ₁.as.len + ↑(Fin.natAdd (aux.containerSig.ctors aux.sort c').nfields f),
            by omega⟩ :
            Fin (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
              (aux.containerSig.ctors aux.sort c').nrecFields)) =
            Fin.natAdd (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields) f := by
          ext; simp [Fin.natAdd, Nat.add_assoc]
        rw [hidx, Fin.append_right]
        rfl
    exact hcore (aux.ctorArity_eq ca).1 (aux.ctorArity_eq ca).2 inst.fds inst.recFds i
  have hget_fixed (i : Fin (allCtorHead E₂ η (.inr a) ca).arity) :
      HasFixedness Γ₂ ((inst.fieldsHom h σ₁ hps).subst ⟨Γ₁.as.len + i.val, by rw [← hk]; omega⟩)
        ((Ctx.get ⟨Γ₁.as.len + i.val, by rw [← hk]; omega⟩ (CtxCat.allCtorFields h (.inr a) ca).as.ctx).subst
          (inst.fieldsHom h σ₁ hps).subst) := by
    rw [hvar i, inst.fieldsHom_subst]
    have hcore : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (fds : Fin no → Expr ζ₂ ℓ Γ₂.as.len) (recFds : Fin nr → Expr ζ₂ ℓ Γ₂.as.len)
        (hpf : ∀ f : Fin no, HasFixedness Γ₂ (fds f)
          ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls) (I.auxParams η a ls ps₂)
            (fun g => fds (g.cast ho)) (f.cast ho.symm)))
        (hprf : ∀ f : Fin nr, HasFixedness Γ₂ (recFds f)
          ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps₂) (fun g => fds (g.cast ho)) (f.cast hr.symm)))
        (i : Fin ((aux.containerSig.ctors aux.sort c').nfields + (aux.containerSig.ctors aux.sort c').nrecFields)),
        HasFixedness Γ₂ (Fin.append (fun f => fds (f.cast ho)) (fun f => recFds (f.cast hr)) i)
          ((Ctx.get ⟨Γ₁.as.len + i.val, by omega⟩
            (Γ₁.as.ctx ++ Tele.castEnd (b' := Γ₁.as.len + no + nr) (by rw [ho, hr])
              ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
                (I.auxParams η a ls ps)))).subst
            (Fin.append (Fin.append σ₁.subst fds) recFds)) := by
      rintro _ _ rfl rfl fds recFds hpf hprf i
      rw [Tele.castEnd_rfl]
      let τ := Fin.append (Fin.append σ₁.subst fds) recFds
      have hpa : (fun q => (((I.auxParams η a ls ps q).wkN (aux.containerSig.ctors aux.sort c').nfields).wkN
          (aux.containerSig.ctors aux.sort c').nrecFields).subst τ) = I.auxParams η a ls ps₂ := by
        funext q
        dsimp only [τ]
        rw [Expr.wkN_subst_append, Expr.wkN_subst_append, Inductive.auxParams_subst]
        simp [hps]
      have hfo : (fun g => ((Expr.var (Fin.natAdd Γ₁.as.len g)).wkN
          (aux.containerSig.ctors aux.sort c').nrecFields).subst τ) = fds := by
        funext g
        dsimp only [τ]
        rw [Expr.wkN_subst_append, Expr.subst_var, Fin.append_right]
      cases i using Fin.addCases with
      | left f =>
        rw [Fin.append_left]
        have hget := CtxCat.ctorFields_get_ordinary (h.auxIndData a) aux.sort c' f
        dsimp only [fieldVar, allFieldVar, CtxCat.ctorFields, CtxCat.allCtorFields,
          CtxCat.extendTele, Env.allFieldTele, IndData.auxIndData,
          CtorSig.fieldParams, CtorSig.fieldOrdinary] at hget
        change HasFixedness Γ₂ (fds f) ((Ctx.get ⟨Γ₁.as.len + ↑(f.castAdd _), _⟩ _).subst τ)
        rw [hget, Ctor.ordinaryFieldExpr_subst]
        dsimp only [CtorSig.fieldParams, CtorSig.fieldOrdinary]
        rw [hpa, hfo]
        exact hpf f
      | right f =>
        rw [Fin.append_right]
        have hget := CtxCat.ctorFields_get_recursive (h.auxIndData a) aux.sort c' f
        dsimp only [fieldVar, allFieldVar, CtxCat.ctorFields, CtxCat.allCtorFields,
          CtxCat.extendTele, Env.allFieldTele, IndData.auxIndData,
          CtorSig.fieldParams, CtorSig.fieldOrdinary] at hget
        change HasFixedness Γ₂ (recFds f)
          ((Ctx.get ⟨Γ₁.as.len + ↑(Fin.natAdd _ f), _⟩ _).subst τ)
        rw [hget, Ctor.recursiveFieldExpr_subst]
        dsimp only [CtorSig.fieldParams, CtorSig.fieldOrdinary]
        rw [hpa, hfo]
        exact hprf f
    exact hcore (aux.ctorArity_eq ca).1 (aux.ctorArity_eq ca).2 inst.fds inst.recFds
      (fun f => (pf f).fixed) (fun f => (prf f).fixed) i
  have ⟨hs, ha⟩ := pfield.extend_admissible (k := (allCtorHead E₂ η (.inr a) ca).arity) _ hk hΔ
    (inst.fieldsHom h σ₁ hps)
    (fun i => by
      change RawInterpretationProperties Γ₂ ((inst.fieldsHom h σ₁ hps).subst ⟨Γ₁.as.len + i.val, _⟩)
      rw [hvar i]
      dsimp only [allCtorHead, CtorHead.arity, CtorHead.sig] at i
      cases i using Fin.addCases with
      | left f =>
        change RawInterpretationProperties Γ₂
          (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds (f.castAdd _))
        rw [Fin.append_left]; exact (pf _).term
      | right f =>
        change RawInterpretationProperties Γ₂
          (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds (Fin.natAdd _ f))
        rw [Fin.append_right]; exact (prf _).term)
    hget_fixed σ₂ ρ₁ ρ₂ (by rwa [hproj]) (by rwa [hproj]) hρ
  have hv : (fun i : Fin (allCtorHead E₂ η (.inr a) ca).arity =>
      (rawInterpret (piLimit E₂ ℓ) Γ₂ ((inst.fieldsHom h σ₁ hps).subst ⟨Γ₁.as.len + i.val, by rw [← hk]; omega⟩)).app _ σ₂.op ρ₂) =
      fun i => (rawInterpret (piLimit E₂ ℓ) Γ₂
        (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i)).app _ σ₂.op ρ₂ :=
    funext fun i => by rw [hvar i]
  rw [hv] at hs ha
  exact ⟨hs, ha⟩

omit hsoundF hE₀ hI₀ hη in
private theorem auxCtor_forall_caseSubst
    {n : Nat} {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    {Γ : Ctx ζ₂ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ₂ ℓ n}
    {ms : ι.SortIdx → Expr ζ₂ ℓ n}
    {fds : Fin (ι.auxCtors a ca).ctorNfields → Expr ζ₂ ℓ n}
    {recFds : Fin (ι.auxCtors a ca).ctorNrecFields → Expr ζ₂ ℓ n}
    {ihs : Fin (ι.auxCtors a ca).nIhs → Expr ζ₂ ℓ n}
    {motive : Fin (n + (ι.auxCtors a ca).ctorNfields + (ι.auxCtors a ca).ctorNrecFields +
        (ι.auxCtors a ca).nIhs) → Expr ζ₂ ℓ n → Expr ζ₂ ℓ n → Prop}
    (hΓ : ∀ v, motive (((v.castAdd (ι.auxCtors a ca).ctorNfields).castAdd
        (ι.auxCtors a ca).ctorNrecFields).castAdd (ι.auxCtors a ca).nIhs) (.var v) (Γ.get v))
    (hfds : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      motive (((f.natAdd n).castAdd (ι.auxCtors a ca).ctorNrecFields).castAdd (ι.auxCtors a ca).nIhs)
        (fds f)
        ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).1.symm)))
    (hrec : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      motive ((f.natAdd (n + (ι.auxCtors a ca).ctorNfields)).castAdd (ι.auxCtors a ca).nIhs)
        (recFds f)
        ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).2.symm)))
    (hih : ∀ f : Fin (ι.auxCtors a ca).nIhs,
      motive (f.natAdd (n + (ι.auxCtors a ca).ctorNfields + (ι.auxCtors a ca).ctorNrecFields))
        (ihs f)
        ((((E₂.get η).block.auxSorts a).ctors ca).ihTypeWith η ls ps ms fds recFds f))
    (v : Fin (n + (ι.auxCtors a ca).ctorNfields + (ι.auxCtors a ca).ctorNrecFields +
        (ι.auxCtors a ca).nIhs)) :
    let σ := Fin.append (Fin.append (Fin.append Subst.id fds) recFds) ihs
    motive v (σ v) ((Ctx.get v (Γ ++ E₂.allCaseTele η ls ps ms (.inr a) ca)).subst σ) := by
  intro σ
  simp only [Env.allCaseTele, Env.allIhTele, ← Tele.append_assoc]
  cases v using Fin.addCases with
  | right f =>
    dsimp only [σ]
    rw [Fin.append_right]
    simpa [AuxCtor.ihTypesTele, AuxCtor.ihType, AuxCtorSig.fieldParams,
      AuxCtorSig.fieldOrdinary, AuxCtorSig.fieldRecursive] using hih f
  | left v =>
    dsimp only [σ]
    rw [Ctx.get_append, Fin.append_left, Expr.wkN_subst_append]
    let I := (E₂.get η).block
    let aux := I.auxSorts a
    let I_a := (E₂.get aux.head).block
    let c' := ca.cast aux.nctors_eq.symm
    have hcore : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (fds : Fin no → Expr ζ₂ ℓ n) (recFds : Fin nr → Expr ζ₂ ℓ n)
        (v : Fin (n + no + nr))
        (motive' : Fin (n + no + nr) → Expr ζ₂ ℓ n → Expr ζ₂ ℓ n → Prop),
        (∀ w, motive' ((w.castAdd no).castAdd nr) (.var w) (Γ.get w)) →
        (∀ f : Fin no, motive' ((f.natAdd n).castAdd nr) (fds f)
          ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
            (I.auxParams η a ls ps) (fun g => fds (g.cast ho)) (f.cast ho.symm))) →
        (∀ f : Fin nr, motive' (f.natAdd (n + no)) (recFds f)
          ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps) (fun g => fds (g.cast ho)) (f.cast hr.symm))) →
        motive' v (Fin.append (Fin.append Subst.id fds) recFds v)
          ((Ctx.get v (Γ ++ Tele.castEnd (b' := n + no + nr) (by rw [ho, hr])
            ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
              (I.auxParams η a ls ps)))).subst (Fin.append (Fin.append Subst.id fds) recFds)) := by
      rintro _ _ rfl rfl fds recFds v motive' hΓ' hfds' hrec'
      rw [Tele.castEnd_rfl]
      simp only [Ctor.fieldTele, ← Tele.append_assoc]
      cases v using Fin.addCases with
      | right f =>
        have hsub : Subst.comp
            (fun w => (Fin.append (fun i => (I.auxParams η a ls ps i).wkN (aux.containerSig.ctors aux.sort c').nfields)
              (Expr.boundVars n (aux.containerSig.ctors aux.sort c').nfields 0) w).wkN
              (aux.containerSig.ctors aux.sort c').nrecFields)
            (Fin.append (Fin.append Subst.id fds) recFds) =
            Fin.append (I.auxParams η a ls ps) fds := by
          funext w
          cases w using Fin.addCases with
          | left q =>
            simp [Subst.comp, Expr.wkN_subst_append, Expr.subst_id]
          | right g =>
            simp [Subst.comp, Expr.boundVars, Fin.append_right]
        dsimp only [Ctor.recursiveFieldExpr] at hrec'
        simp [Ctor.recursiveFieldTeleAux]
        rw [hsub]
        exact hrec' f
      | left v =>
        simp only [Ctx.get_append, Fin.append_left, Expr.wkN_subst_append]
        cases v using Fin.addCases with
        | left w =>
          simp only [Ctx.get_append, Expr.wkN_subst_append, Expr.subst_id, Fin.append_left]
          exact hΓ' w
        | right f =>
          rw [Ctx.get_subst _ _ _ (n + f.val) (by omega) rfl,
            Ctx.entry_append_right Γ _ (by omega) (by simp) (by omega)]
          simpa [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldExpr, Subst.liftN_eq_append,
            Subst.comp, Expr.boundVars] using hfds' f
    exact hcore (aux.ctorArity_eq ca).1 (aux.ctorArity_eq ca).2 fds recFds v
      (fun v e t => motive (v.castAdd (ι.auxCtors a ca).nIhs) e t) hΓ hfds hrec

theorem rawInterpret_auxIotaRhs
    {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    (h : RecData Γ₁ η ls l ps ms mins) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ₁ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c, RawTyped Γ₁ (mins t c) (E₂.allCaseFnType η ls ps ms t c))
    (inst : AuxCtorInstance Γ₁ η a ca ls ps)
    (pf : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₁ (inst.fds f)
        ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).1.symm)))
    (prf : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₁ (inst.recFds f)
        ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).2.symm)))
    (pih : ∀ f : Fin (ι.auxCtors a ca).nIhs, RawTyped Γ₁ (inst.ih l ms mins f)
      ((((E₂.get η).block.auxSorts a).ctors ca).ihTypeWith η ls ps ms inst.fds inst.recFds f))
    (σ₁ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂) (hρ : SourceAdmissible σ₁ ρ) :
    (rawInterpret (piLimit E₂ ℓ) Γ₁
      ((E₂.get η).block.auxIotaRhs η ls l ps ms mins a ca inst.fds inst.recFds)).app _ σ₁.op ρ =
      rawApps ((rawInterpret (piLimit E₂ ℓ) Γ₁ (mins (.inr a) ca)).app _ σ₁.op ρ)
        (Fin.append (fun i => (Tm E₂ ℓ).map σ₁.op (inst.typed.names i))
          (fun f => (Tm E₂ ℓ).map σ₁.op (inst.ihName h f)))
        (Fin.append
          (fun i => (rawInterpret (piLimit E₂ ℓ) Γ₁
            (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i)).app _ σ₁.op ρ)
          (fun f => (rawInterpret (piLimit E₂ ℓ) Γ₁ (inst.ih l ms mins f)).app _ σ₁.op ρ)) := by
  let Δ := E₂.allCaseTele η ls ps ms (.inr a) ca
  have hΔ := h.block.allCaseTele (.inr a) ca Γ₁.as.wf h.param h.motive
  have pΔ := hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inr a) ca h.toIndData hR pps pms
  have ⟨_, _, hsort⟩ := Ctx.pi_isType_inv Δ Γ₁.as.wf (h.case (.inr a) ca).regular.choose_spec
  have pt := hsoundF.allCaseTypeProperties hE₀ hI₀ hη h.toIndData hR pps pms (.inr a) ca
  have pσ := auxCtor_forall_caseSubst (η := η) (ls := ls) (Γ := Γ₁.as.ctx) (ps := ps) (ms := ms)
    (fds := inst.fds) (recFds := inst.recFds) (ihs := inst.ih l ms mins)
    (motive := fun _ e t => RawTyped Γ₁ e t)
    (fun v => (RawJudgment.var hR v).toRawTyped) pf prf pih
  let σ : Γ₁.as ⟶ (CtxCat.extendTele Γ₁ Δ hΔ).as := ⟨_, fun v => (pσ v).typed⟩
  have hk : Γ₁.as.len + ((ι.auxCtors a ca).ctorNfields + (ι.auxCtors a ca).ctorNrecFields +
      (ι.auxCtors a ca).nIhs) = (CtxCat.extendTele Γ₁ Δ hΔ).as.len := by
    dsimp [Δ, Env.allCaseTele, Env.allFieldTele, Env.allIhTele,
      IndSig.allCtorNfields, IndSig.allCtorNrecFields, IndSig.allCtorNIhs]; omega
  have hbase : σ ≫ RawCtx.Hom.teleProjection hΔ = 𝟙 Γ₁.as := by
    apply RawCtx.Hom.ext
    funext v
    exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _))
  have q := RawTyped.apps Δ hk hΔ pΔ hsort (pt _) σ
    (by rw [hbase]; exact .id Γ₁) (fun i => pσ ((Fin.natAdd Γ₁.as.len i).cast hk))
    (by simp only [hbase, RawCtx.Hom.id_subst, Expr.subst_id]; exact pmins (.inr a) ca)
  let ns := Fin.append (Fin.append (Fin.append (Tm.varLabel Γ₁)
    (fun f => Tm.label Γ₁.as (pf f).typed)) (fun f => Tm.label Γ₁.as (prf f).typed))
      (fun f => Tm.label Γ₁.as (pih f).typed)
  have hn := auxCtor_forall_caseSubst (η := η) (ls := ls) (Γ := Γ₁.as.ctx) (ps := ps) (ms := ms)
    (fds := inst.fds) (recFds := inst.recFds) (ihs := inst.ih l ms mins)
    (motive := fun v e t => ∀ ht : E₂[Γ₁.as.ctx] ⊢ e : t, Tm.label Γ₁.as ht = ns v)
    (by intro v ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_left, Fin.append_left]; exact Tm.label_eq_var ht rfl)
    (by intro f; dsimp only; intro ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_left, Fin.append_right])
    (by intro f; dsimp only; intro ht; dsimp only [ns]; rw [Fin.append_left, Fin.append_right])
    (by intro f ht; dsimp only [ns]; rw [Fin.append_right])
  have hargs : (fun i => σ.subst ((Fin.natAdd Γ₁.as.len i).cast hk)) =
      Fin.append (Fin.append inst.fds inst.recFds) (inst.ih l ms mins) := by
    funext i
    dsimp only [σ]
    rw [Fin.append_assoc, Fin.append_assoc]
    simp only [Function.comp_def, Fin.append_assoc]
    exact Fin.append_right _ _ (i.cast (Nat.add_assoc ..))
  have hnσ : (fun i => Tm.label Γ₁.as (σ.typed ((Fin.natAdd Γ₁.as.len i).cast hk))) =
      Fin.append (Fin.append (fun f => Tm.label Γ₁.as (pf f).typed)
        (fun f => Tm.label Γ₁.as (prf f).typed)) (fun f => Tm.label Γ₁.as (pih f).typed) := by
    funext i
    refine (hn _ (σ.typed _)).trans ?_
    dsimp only [ns]
    rw [Fin.append_assoc, Fin.append_assoc]
    simp only [Function.comp_def, Fin.append_assoc]
    exact Fin.append_right _ _ (i.cast (Nat.add_assoc ..))
  have he := q.2 σ₁ ρ hρ
  rw [congrArg (fun ns => fun i => (Tm E₂ ℓ).map σ₁.op (ns i)) hnσ] at he
  simp only [congrFun hargs] at he
  rw [Fin.append_comp _ _ (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ₁.op ρ),
    Fin.append_comp _ _ ((Tm E₂ ℓ).map σ₁.op)] at he
  have hcore : ∀ {no nr : Nat}
      (ho : (((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nfields = no)
      (hr : (((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nrecFields = nr)
      (F : RawValue Γ₂) (nsO : Fin no → Tm_ Γ₂) (nsR : Fin nr → Tm_ Γ₂)
      (nsO' : Fin (((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nfields → Tm_ Γ₂)
      (nsR' : Fin (((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nrecFields → Tm_ Γ₂)
      (xs : Fin (no + nr) → RawValue Γ₂)
      (xs' : Fin ((((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nfields +
        (((E₂.get η).block.auxSorts a).containerSig.ctors ((E₂.get η).block.auxSorts a).sort
        (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nrecFields) → RawValue Γ₂)
      (_ : ∀ f, nsO (f.cast ho) = nsO' f) (_ : ∀ f, nsR (f.cast hr) = nsR' f)
      (_ : ∀ i, xs (i.cast (by rw [ho, hr])) = xs' i),
      rawApps F (Fin.append nsO nsR) xs =
        rawApps F (Fin.append nsO' nsR') xs' := by
    rintro _ _ rfl rfl F nsO nsR nsO' nsR' xs xs' hO hR hxs
    congr 1
    · funext i
      cases i using Fin.addCases with
      | left f => rw [Fin.append_left, Fin.append_left]; exact hO f
      | right f => rw [Fin.append_right, Fin.append_right]; exact hR f
    · funext i
      exact hxs i
  have hih_eq : inst.ih l ms mins =
      (E₂.get η).block.auxIotaIHs η ls l ps ms mins a ca inst.fds inst.recFds := rfl
  simp only [Inductive.auxIotaRhs, Expr.apps_append, rawApps_append, Fin.append_comp, ← hih_eq] at he ⊢
  rw [he, rawApps_append]
  refine congrArg₂ (fun X ns => rawApps X ns
    (fun f => (rawInterpret (piLimit E₂ ℓ) Γ₁ (inst.ih l ms mins f)).app _ σ₁.op ρ)) ?_ ?_
  · dsimp only [CtorTyping.names, AuxCtorInstance.toCtorInstance]
    simp only [Fin.append_comp]
    refine hcore (((E₂.get η).block.auxSorts a).ctorArity_eq ca).1
      (((E₂.get η).block.auxSorts a).ctorArity_eq ca).2 _ _ _ _ _ _ _ ?_ ?_ ?_
    · intro f
      apply congrArg ((Tm E₂ ℓ).map σ₁.op)
      exact Tm.label_eq (IsType.typeEq (pf _).typed.regular) (pf _).typed
    · intro f
      apply congrArg ((Tm E₂ ℓ).map σ₁.op)
      exact Tm.label_eq (IsType.typeEq (prf _).typed.regular) (prf _).typed
    · intro i
      apply congrArg (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ₁.op ρ)
      cases i using Fin.addCases with
      | left f =>
        have hidx : (Fin.cast (by rw [(((E₂.get η).block.auxSorts a).ctorArity_eq ca).1,
            (((E₂.get η).block.auxSorts a).ctorArity_eq ca).2])
            (f.castAdd (((E₂.get η).block.auxSorts a).containerSig.ctors
              ((E₂.get η).block.auxSorts a).sort (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nrecFields)) =
            (f.cast (((E₂.get η).block.auxSorts a).ctorArity_eq ca).1).castAdd (ι.auxCtors a ca).ctorNrecFields := by
          ext; simp
        rw [hidx, Fin.append_left, Fin.append_left]
      | right f =>
        have hidx : (Fin.cast (by rw [(((E₂.get η).block.auxSorts a).ctorArity_eq ca).1,
            (((E₂.get η).block.auxSorts a).ctorArity_eq ca).2])
            (Fin.natAdd (((E₂.get η).block.auxSorts a).containerSig.ctors
              ((E₂.get η).block.auxSorts a).sort (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nfields f)) =
            Fin.natAdd (ι.auxCtors a ca).ctorNfields (f.cast (((E₂.get η).block.auxSorts a).ctorArity_eq ca).2) := by
          ext; simp [Fin.natAdd, (((E₂.get η).block.auxSorts a).ctorArity_eq ca).1]
        rw [hidx, Fin.append_right, Fin.append_right]
  · funext f
    rfl

omit hsoundF hE₀ hI₀ hη in
private theorem CoherentShape.CtorSection.proj_name_aux
    {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    {h : RecData Γ₁ η ls l ps ms mins} {σ₁ : Γ₂ ⟶ Γ₁}
    (sect : CtorSection h (.inr a) ca σ₁)
    (hstruct : (E₂.get ((E₂.get η).block.auxSorts a).head).block.IsStructure
      ((E₂.get η).block.auxSorts a).sort (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm))
    {maj : Expr ζ₂ ℓ Γ₁.as.len}
    (hmaj : E₂[Γ₁.as.ctx] ⊢ maj :
      .ind ((E₂.get η).block.auxSorts a).head ((E₂.get η).block.auxSorts a).sort
        ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxParams η a ls ps) hstruct.indices)
    (hp : sect.ProjectsFrom hstruct ((Tm E₂ ℓ).map σ₁.op (Tm.label Γ₁.as hmaj)))
    (f : Fin (((E₂.get η).block.auxSorts a).containerSig.ctors
      ((E₂.get η).block.auxSorts a).sort
      (ca.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)).nfields) :
    sect.names (Fin.castAdd _ f) =
      (Tm E₂ ℓ).map σ₁.op (Tm.label Γ₁.as
        (hstruct.projTerm_hasType (h.block.auxInductiveWF a) f Γ₁.as.wf
          (h.toIndData.auxIndData a).param hmaj)) := by
  let aux := (E₂.get η).block.auxSorts a
  let c' := ca.cast aux.nctors_eq.symm
  let hA := hstruct.indType (h.toIndData.auxIndData a).param
  let ν := RawCtx.Hom.one (⟨_, hA⟩ : E₂[Γ₁.as.ctx] ⊢ _ typ) hmaj
  let mcanon := (Raw.ContextSection.ofTerm hA hmaj).pullbackId σ₁
  have ⟨msect, hm⟩ := hp
  have hhom : sect.hom =
      (σ₁ ≫ RawCtx.toCtx.map (ν ≫ projHom (h.toIndData.auxIndData a) aux.sort c' hstruct)) ≫
        RawCtx.toCtx.map (castEndFieldsHom h.toIndData a ca) := by
    rw [hm, TypeTheory.NaturalModel.Section.hom_eq msect mcanon]
    dsimp only [mcanon, Raw.ContextSection.ofTerm, TypeTheory.NaturalModel.Section.pullbackId, allProjHom, ν]
    change (σ₁ ≫ RawCtx.toCtx.map (RawCtx.Hom.one _ hmaj)) ≫
      RawCtx.toCtx.map (projHom (h.toIndData.auxIndData a) aux.sort c' hstruct ≫ castEndFieldsHom h.toIndData a ca) = _
    rw [RawCtx.toCtx.map_comp, RawCtx.toCtx.map_comp, Category.assoc, Category.assoc, Category.assoc]
  change (Tm E₂ ℓ).map sect.hom.op
    (Tm.varLabel (CtxCat.allCtorFields h.toIndData (.inr a) ca)
      (allFieldVar h.toIndData (.inr a) ca (Fin.castAdd _ f))) = _
  rw [hhom, op_comp, Functor.map_comp_apply, map_castEndFieldsHom_fieldVar,
    op_comp, Functor.map_comp_apply, Tm.map_varLabel]
  apply congrArg ((Tm E₂ ℓ).map σ₁.op)
  congr 1
  · refine (Expr.subst_subst (projHom (h.toIndData.auxIndData a) aux.sort c' hstruct).subst
      ν.subst _).symm.trans ?_
    have hpg := projHom_get_ordinary (h.toIndData.auxIndData a) aux.sort c' hstruct f
    dsimp only [IndData.auxIndData, allCtorHead, CtorHead.sig, aux, c'] at hpg ⊢
    rw [hpg]
    change (((E₂.get aux.head).block.ctors aux.sort c').ordinaryFieldExpr
      ((E₂.get η).block.auxLevels a ls)
      (fun q => ((E₂.get η).block.auxParams η a ls ps q).wk)
      (fun current => hstruct.projTerm aux.head ((E₂.get η).block.auxLevels a ls)
        (fun q => ((E₂.get η).block.auxParams η a ls ps q).wk) current
        (.var (Fin.last Γ₁.as.len))) f).subst (Subst.id.extend maj) = _
    rw [← Inductive.IsStructure.projType_eq]
    simp [Expr.wk_subst_extend]
    rfl
  · change ((projHom (h.toIndData.auxIndData a) aux.sort c' hstruct).subst
      (fieldVar (h.toIndData.auxIndData a) aux.sort c' (Fin.castAdd _ f))).subst
      (Subst.id.extend maj) = _
    have hpo := projHom_ordinary (h.toIndData.auxIndData a) aux.sort c' hstruct f
    dsimp only [IndData.auxIndData, allCtorHead, CtorHead.sig, aux, c'] at hpo ⊢
    rw [hpo, Inductive.IsStructure.projTerm_subst]
    simp [Expr.wk_subst_extend]

omit hsoundF hE₀ hI₀ hη in
private theorem auxIota_projectsFrom
    {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    {Γ₁ Γ₂ : CtxCat E₂ ℓ}
    {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len}
    {ms : ι.SortIdx → Expr ζ₂ ℓ Γ₁.as.len}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ ℓ Γ₁.as.len}
    (h : RecData Γ₁ η ls l ps ms mins)
    (inst : AuxCtorInstance Γ₁ η a ca ls ps)
    (hr : RecTyping Γ₁ η (.inr a) ls l ps ms mins
      (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds)
      ((E₂.get η).block.auxCtorTerm η ls ps a ca inst.fds inst.recFds))
    (σ₁ : Γ₂ ⟶ Γ₁)
    (hps : ∀ p : Fin ι.nparams,
      (Expr.var (RecrBinder.param (s := .inr a) p).resolve).subst hr.recrHom.subst = ps p)
    (hstruct : AllIsStructure E₂ η (.inr a) ca) :
    ((inst.section (RecTyping.generic hr.toRecDecl (.inr a)).toRecData hr.recrHom hps).pullback σ₁).ProjectsFrom hstruct
      ((Tm E₂ ℓ).map (σ₁ ≫ RawCtx.toCtx.map hr.recrHom).op
        (Tm.varLabel (CtxCat.recr hr.toRecDecl (.inr a)) (RecrBinder.major (s := .inr a)).resolve)) := by
  let I := (E₂.get η).block
  let aux := I.auxSorts a
  let c' := ca.cast aux.nctors_eq.symm
  let hd := hr.toRecDecl
  let gen := RecTyping.generic hd (.inr a)
  let σ' := σ₁ ≫ RawCtx.toCtx.map hr.recrHom
  have hs : (E₂.get aux.head).block.IsStructure aux.sort c' := hstruct
  have hA := hs.indType (gen.toIndData.auxIndData a).param
  have hi : (fun i => (Expr.var (RecrBinder.index (s := .inr a)
      (i.cast aux.nindices_eq)).resolve :
      Expr ζ₂ ℓ (CtxCat.recr hd (.inr a)).as.len)) = hs.indices :=
    funext hs.no_indices.elim
  have hvar : E₂[(CtxCat.recr hd (.inr a)).as.ctx] ⊢
      .var (RecrBinder.major (s := .inr a)).resolve :
      .ind aux.head aux.sort (I.auxLevels a ls)
        (I.auxParams η a ls (fun p => .var (RecrBinder.param p).resolve)) hs.indices := by
    have hm := gen.major
    dsimp only [Inductive.sortType, I, aux] at hm ⊢
    rwa [hi] at hm
  rw [← Tm.label_eq_var hvar rfl]
  have hrec : inst.toCtorInstance.recFds = hs.recursive := funext (hs.no_recursive _ _).elim
  have hmaj : E₂[Γ₁.as.ctx] ⊢
      .ctor aux.head aux.sort c' (I.auxLevels a ls) (I.auxParams η a ls ps)
        inst.toCtorInstance.fds hs.recursive :
      .ind aux.head aux.sort (I.auxLevels a ls) (I.auxParams η a ls ps) hs.indices := by
    have hm := hr.major
    dsimp only [Inductive.auxCtorTerm, Inductive.sortType, I, aux, c',
      AuxCtorInstance.toCtorInstance] at hm hrec ⊢
    have his_eq : (fun i => E₂.allTargetIndex η ls ps (.inr a) ca inst.fds
        (i.cast aux.nindices_eq)) = hs.indices :=
      funext hs.no_indices.elim
    rw [hrec, his_eq] at hm
    exact hm
  let msect := (Raw.ContextSection.ofTerm hA hvar).pullbackId σ'
  let sect := CtorSection.ofMajor (h := gen.toRecData) (s := .inr a) (c := ca) hs msect
  have heq : sect = (inst.section gen.toRecData hr.recrHom hps).pullback σ₁ := by
    apply CtorSection.eq_of_names_eq
    funext i
    dsimp only [allCtorHead, CtorHead.arity, CtorHead.sig] at i
    cases i using Fin.addCases with
    | right f => exact (hs.no_recursive _ _).elim f
    | left f =>
      change sect.names (Fin.castAdd (allCtorHead E₂ η (.inr a) ca).sig.nrecFields f) = _
      rw [CoherentShape.CtorSection.proj_name_aux sect hs hvar ⟨msect, rfl⟩ f,
        CtorSection.names_pullback, AuxCtorInstance.names_section]
      change (Tm E₂ ℓ).map (σ₁ ≫ RawCtx.toCtx.map hr.recrHom).op _ = _
      rw [op_comp, Functor.map_comp_apply, Tm.map_label]
      apply congrArg ((Tm E₂ ℓ).map σ₁.op)
      trans Tm.proj hs (h.block.auxInductiveWF a) (I.auxLevels a ls)
        (I.auxParams η a ls ps) (h.toIndData.auxIndData a).param f (Tm.label Γ₁.as hmaj) rfl
      · congr 1
        · rw [Inductive.IsStructure.projType_subst]
          congr 1
          · funext q; rw [Inductive.auxParams_subst]; congr 1; funext p; exact hps p
          · change (Expr.var (RecrBinder.major (s := .inr a)).resolve).subst hr.recrHom.subst = _
            rw [Expr.subst_var]; dsimp only [RecTyping.recrHom]
            rw [Inductive.recrSubst_major]
            dsimp only [Inductive.auxCtorTerm, I, aux, c', AuxCtorInstance.toCtorInstance] at hrec ⊢
            rw [hrec]
        · rw [Inductive.IsStructure.projTerm_subst]
          congr 1
          · funext q; rw [Inductive.auxParams_subst]; congr 1; funext p; exact hps p
          · change (Expr.var (RecrBinder.major (s := .inr a)).resolve).subst hr.recrHom.subst = _
            rw [Expr.subst_var]; dsimp only [RecTyping.recrHom]
            rw [Inductive.recrSubst_major]
            dsimp only [Inductive.auxCtorTerm, I, aux, c', AuxCtorInstance.toCtorInstance] at hrec ⊢
            rw [hrec]
      · refine (Tm.proj_ctor_label hs (h.block.auxInductiveWF a) (I.auxLevels a ls)
          (I.auxParams η a ls ps) (h.toIndData.auxIndData a).param
          inst.toCtorInstance.fds hmaj inst.typed.ordinary f).trans ?_
        change Tm.label Γ₁.as (inst.typed.ordinary f) =
          Fin.append (fun g => Tm.label Γ₁.as (inst.typed.ordinary g))
            (fun g => Tm.label Γ₁.as (inst.typed.recursive g)) (Fin.castAdd _ f)
        rw [Fin.append_left]
  exact heq ▸ (show sect.ProjectsFrom hs _ from ⟨msect, rfl⟩)

theorem RawSoundR.auxIota
    {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
    (h : RecData Γ₁ η ls l ps ms mins)
    (hrel : l.rel = true) (hR : RawTeleProperties E₂ .nil Γ₁.as.ctx)
    (inst : AuxCtorInstance Γ₁ η a ca ls ps)
    (pps : ∀ p, RawTyped Γ₁ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ₁ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c, RawTyped Γ₁ (mins t c) (E₂.allCaseFnType η ls ps ms t c))
    (pf : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₁ (inst.fds f)
        ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).1.symm)))
    (prf : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
      let I := (E₂.get η).block
      let aux := I.auxSorts a
      let I_a := (E₂.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      RawTyped Γ₁ (inst.recFds f)
        ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) (fun g => inst.fds (g.cast (aux.ctorArity_eq ca).1))
          (f.cast (aux.ctorArity_eq ca).2.symm)))
    (heq : E₂[Γ₁.as.ctx] ⊢ .recr η (.inr a) ls l ps ms mins
        (fun i => E₂.allTargetIndex η ls ps (.inr a) ca inst.fds i)
        ((E₂.get η).block.auxCtorTerm η ls ps a ca inst.fds inst.recFds) ≡
      (E₂.get η).block.auxIotaRhs η ls l ps ms mins a ca inst.fds inst.recFds :
      E₂.auxIotaType η ls ps ms a ca inst.fds inst.recFds)
    (prhs : RawTyped Γ₁
      ((E₂.get η).block.auxIotaRhs η ls l ps ms mins a ca inst.fds inst.recFds)
      (E₂.auxIotaType η ls ps ms a ca inst.fds inst.recFds)) :
    HasEquality Γ₁
      (.recr η (.inr a) ls l ps ms mins
        (fun i => E₂.allTargetIndex η ls ps (.inr a) ca inst.fds i)
        ((E₂.get η).block.auxCtorTerm η ls ps a ca inst.fds inst.recFds))
      ((E₂.get η).block.auxIotaRhs η ls l ps ms mins a ca inst.fds inst.recFds) := by
  let I := (E₂.get η).block
  let aux := I.auxSorts a
  let c' := ca.cast aux.nctors_eq.symm
  -- Lemma 1.5(2): container carrier is relevant whenever l is relevant and ι.nnested > 0
  have hcar : Level.rel ((E₂.get aux.head).block.level{I.auxLevels a ls}) = true := by
    rcases h.allowed with hsub | hle
    · exact Fin.elim0 (a.cast hsub.no_nested)
    · by_contra hc
      have hauxz : (E₂.get aux.head).block.level{I.auxLevels a ls} = .zero := by simpa using hc
      have hrel_a := h.block.auxRelevance a (Nat.zero_lt_of_lt ca.isLt)
      refine absurd (Level.ext fun ν => ?_) (by simpa using hrel)
      have haux_eval : ((E₂.get aux.head).block.level{aux.levels}).eval (fun i => (ls i).eval ν) = 0 := by
        have h := congrArg (fun u => u.eval ν) hauxz
        simpa [Inductive.auxLevels, Level.eval_inst, Function.comp_def] using h
      have hI_eval : I.level.eval (fun i => (ls i).eval ν) = 0 :=
        Level.le_imax_iff.mp hrel_a (fun i => (ls i).eval ν) haux_eval
      have hIls_eval : I.level{ls}.eval ν = 0 := by
        simpa [Level.eval_inst, Function.comp_def] using hI_eval
      exact Level.le_imax_iff.mp hle ν hIls_eval
  intro Γ₂ σ₁ ρ₁ hρ
  obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_eq, _, hI_a, hsoundF_a, hsound_a⟩ :=
    hsoundF.auxContainer hE₀ hη a
  let step_a : E_a.as ⟶ (E_a.snoc (.inductive I_a)).as := Env.Prefix.step Env.Prefix.refl
  have hblock_a : (E₂.get aux.head).block = I_a.map (step_a ≫ pre_a).sigs := by
    rw [show aux.head = Head.here.map pre_a.sigs from hhead_eq, Env.get_block_eq_map pre_a]; rfl
  have paux (q) := hsoundF.auxParamsProperties hI₀ hη h.block pps a q
  have pf_a (f : Fin (aux.containerSig.ctors aux.sort c').nfields) :
      RawTyped Γ₁ (inst.toCtorInstance.fds f)
        (((E₂.get aux.head).block.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
          (I.auxParams η a ls ps) inst.toCtorInstance.fds f) := by
    simpa [AuxCtorInstance.toCtorInstance] using pf (f.cast (aux.ctorArity_eq ca).1)
  have prf_a (f : Fin (aux.containerSig.ctors aux.sort c').nrecFields) :
      RawTyped Γ₁ (inst.toCtorInstance.recFds f)
        (((E₂.get aux.head).block.ctors aux.sort c').recursiveFieldExpr
          (E₂.get aux.head).block aux.head (I.auxLevels a ls)
          (I.auxParams η a ls ps) inst.toCtorInstance.fds f) := by
    simpa [AuxCtorInstance.toCtorInstance] using prf (f.cast (aux.ctorArity_eq ca).2)
  have pσ := Ctor.forall_ordinarySubst (ctor := (E₂.get aux.head).block.ctors aux.sort c')
    (motive := fun e _ t => RawTyped Γ₁ e t)
    (ps₂ := I.auxParams η a ls ps) (fds₂ := inst.toCtorInstance.fds) le_rfl paux pf_a
  let σsrc : Γ₁.as ⟶ (CtxCat.ctorSource (h.toIndData.auxIndData a) aux.sort c').as :=
    ⟨_, fun v => (pσ v).typed⟩
  have hsrc := SemanticHom.ofImages (CtxCat.ctorSource (h.toIndData.auxIndData a) aux.sort c').as.wf
    (RawSound.ordinaryPrefixProperties _ hsound_a hI_a hblock_a aux.sort c' _ _ le_rfl) σsrc
    (fun v => (pσ v).term) (fun v => (pσ v).fixed)
  have pis (i : Fin (ι.allNindices (.inr a))) :
      RawTyped Γ₁ (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds i)
        (E₂.allIndexType η ls (.inr a) ps
          (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds) i) := by
    have q := hsrc.typed (hsoundF_a.sourceIndexProperties hI_a hhead_eq aux.sort c'
      (h.toIndData.auxIndData a) (i.cast aux.nindices_eq.symm))
    simp only [Inductive.indexType_subst, Expr.subst_var, σsrc] at q
    dsimp only [Env.allTargetIndex, Env.allIndexType, Ctor.targetIndex, I, aux, c',
      AuxCtorInstance.toCtorInstance] at q ⊢
    simpa only [Fin.append_left, Fin.cast_cast, Fin.cast_eq_self, InstLevel.inst_tuple] using q
  have pmaj : RawTyped Γ₁ (I.auxCtorTerm η ls ps a ca inst.fds inst.recFds)
      (I.sortType η (.inr a) ls ps (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds)) := by
    have q := RawTyped.ctor hsound_a hI_a hblock_a (h.block.auxInductiveWF a) paux pf_a prf_a
    simpa [Inductive.auxCtorTerm, Inductive.sortType, Env.allTargetIndex,
      AuxCtorInstance.toCtorInstance, aux, c'] using q
  have hr := RecTyping.auxIota h.block h.allowed Γ₁.as.wf h.param h.motive h.case
    (fun f => by simpa [Ctor.ordinaryFieldExpr] using (pf f).typed)
    (fun f => by simpa [Ctor.recursiveFieldExpr] using (prf f).typed)
  have pargs := Inductive.forall_recrSubst_image (s := .inr a)
    (motive := fun e => RawInterpretationProperties Γ₁ e)
    (fun p => (pps p).term) (fun t => (pms t).term) (fun t c => (pmins t c).term)
    (fun i => (pis i).term) pmaj.term
  have fargs := Env.forall_recrSubst (s := .inr a)
    (motive := fun _ e _ t => HasFixedness Γ₁ e t)
    (ps₂ := ps) (ms₂ := ms) (mins₂ := mins)
    (is₂ := E₂.allTargetIndex η ls ps (.inr a) ca inst.fds)
    (maj₂ := I.auxCtorTerm η ls ps a ca inst.fds inst.recFds)
    (fun p => @(pps p).fixed) (fun t => @(pms t).fixed) (fun t c => @(pmins t c).fixed)
    (fun i => (pis i).fixed) @pmaj.fixed
  let hd := hr.toRecDecl
  let gen := RecTyping.generic hd (.inr a)
  let σ' := σ₁ ≫ RawCtx.toCtx.map hr.recrHom
  let ρ' := RawValuation.pushFin (fun _ => ⊥) fun v =>
    (rawInterpret (piLimit E₂ ℓ) Γ₁ (Inductive.recrSubst ps ms mins
      (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds)
      (I.auxCtorTerm η ls ps a ca inst.fds inst.recFds) v)).app _ σ₁.op ρ₁
  let xs : Fin (allCtorHead E₂ η (.inr a) ca).arity → RawValue Γ₂ := fun i =>
    (rawInterpret (piLimit E₂ ℓ) Γ₁
      (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds i)).app _ σ₁.op ρ₁
  have hps (p : Fin ι.nparams) :
      (Expr.var (RecrBinder.param (s := .inr a) p).resolve).subst hr.recrHom.subst = ps p :=
    Inductive.recrSubst_param ps ms mins _ _ p
  have hms (t : ι.SortIdx) :
      (Expr.var (RecrBinder.motive (s := .inr a) t).resolve).subst hr.recrHom.subst = ms t :=
    Inductive.recrSubst_motive ps ms mins _ _ t
  have hmins (t : ι.SortIdx) (c₁ : Fin (ι.allNctors t)) :
      (Expr.var (RecrBinder.case (s := .inr a) t c₁).resolve).subst hr.recrHom.subst = mins t c₁ :=
    Inductive.recrSubst_case ps ms mins _ _ t c₁
  have ppsG := fun p => hsoundF.genericTyped hE₀ hI₀ hη hd (.inr a) (.param p)
  have pmsG := fun t => hsoundF.genericTyped hE₀ hI₀ hη hd (.inr a) (.motive t)
  have pminsG := fun t c => hsoundF.genericTyped hE₀ hI₀ hη hd (.inr a) (.case t c)
  have hRG := RawTeleProperties.append .nil (hsoundF.recrTeleProperties hE₀ hI₀ hη hd (.inr a))
  have pfieldG := hsoundF.allFieldTeleProperties hE₀ hI₀ hη (.inr a) ca gen.toIndData ppsG
  have hadmRecr := hsoundF.recrHom_admissible hE₀ hI₀ hη hr pargs fargs σ₁ ρ₁ hρ
  have hsubRecr := SemanticSubstitution.ofHom (CtxCat.recr hd (.inr a)).as.wf hr.recrHom σ₁ ρ₁
    (fun v => (pargs v).subst) hρ
  have ⟨hsubF, hadmF⟩ := inst.fields_admissible gen.toIndData hr.recrHom hps pfieldG pf prf σ₁ ρ' ρ₁
    hsubRecr hadmRecr hρ
  have hxs (i : Fin (allCtorHead E₂ η (.inr a) ca).arity) : (xs i).IsDirected := by
    dsimp only [allCtorHead, CtorHead.arity, CtorHead.sig] at i
    cases i using Fin.addCases with
    | left f =>
      change ((rawInterpret (piLimit E₂ ℓ) Γ₁
        (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds (f.castAdd _))).app _ σ₁.op ρ₁).IsDirected
      rw [Fin.append_left]
      exact (pf_a f).term.ideal σ₁ ρ₁ hρ
    | right f =>
      change ((rawInterpret (piLimit E₂ ℓ) Γ₁
        (Fin.append inst.toCtorInstance.fds inst.toCtorInstance.recFds (Fin.natAdd _ f))).app _ σ₁.op ρ₁).IsDirected
      rw [Fin.append_right]
      exact (prf_a f).term.ideal σ₁ ρ₁ hρ
  have hfields : SemanticHom (inst.fieldsHom gen.toIndData hr.recrHom hps) := {
    image v := by
      rw [inst.fieldsHom_subst]
      cases v using Fin.addCases with
      | left v =>
        cases v using Fin.addCases <;> simp [AuxCtorInstance.fieldsSubst]
        · exact (pargs _).subst
        · exact (pf _).term.subst
      | right f => simpa [AuxCtorInstance.fieldsSubst] using (prf f).term.subst
    admissible _ τ ρ hρ := ⟨_, inst.fields_admissible gen.toIndData hr.recrHom hps pfieldG pf prf
      τ _ ρ (SemanticSubstitution.ofHom (CtxCat.recr hd (.inr a)).as.wf hr.recrHom τ ρ
        (fun v => (pargs v).subst) hρ)
      (hsoundF.recrHom_admissible hE₀ hI₀ hη hr pargs fargs τ ρ hρ) hρ⟩ }
  have pih (f : Fin (ι.auxCtors a ca).nIhs) :
      RawTyped Γ₁ (inst.ih l ms mins f)
        (((I.auxSorts a).ctors ca).ihTypeWith η ls ps ms inst.fds inst.recFds f) := by
    rw [← inst.ih_fieldsSubst gen.toRecData hr.recrHom hps hms hmins f,
      ← inst.ihType_fieldsSubst gen.toRecData hr.recrHom hps hms f,
      ← inst.fieldsHom_subst gen.toIndData hr.recrHom hps]
    exact hfields.typed (hsoundF.genericIHProperties hE₀ hI₀ hη gen.toRecData hRG ppsG pmsG pminsG (.inr a) ca f)
  have hcase (f : Fin (ι.auxCtors a ca).nIhs) :
      rawApps ((recursorHyp (piLimit E₂ ℓ) (fun Γ₁ e _ => rawInterpret (piLimit E₂ ℓ) Γ₁ e) hd
          (recursor (piLimit E₂ ℓ) hd) (.inr a) ca f).app _ σ'.op ρ')
        (fun i => (Tm E₂ ℓ).map σ₁.op (inst.typed.names i)) xs =
      (rawInterpret (piLimit E₂ ℓ) Γ₁ (inst.ih l ms mins f)).app _ σ₁.op ρ₁ := by
    have hproj : inst.fieldsHom gen.toIndData hr.recrHom hps ≫
        RawCtx.Hom.teleProjection (gen.block.allFieldTele (.inr a) ca (CtxCat.recr hd (.inr a)).as.wf gen.param) =
          hr.recrHom := by
      apply RawCtx.Hom.ext; funext v
      change (Expr.var ((v.castAdd _).castAdd _)).subst (inst.fieldsHom gen.toIndData hr.recrHom hps).subst = _
      rw [Expr.subst_var, inst.fieldsHom_subst, AuxCtorInstance.fieldsSubst, Fin.append_left, Fin.append_left]
    have pe := (hsoundF.genericIHProperties hE₀ hI₀ hη gen.toRecData hRG ppsG pmsG pminsG (.inr a) ca f).term
    rw [recursorHyp_eq (piLimit E₂ ℓ) hd hrel (.inr a) ca f]
    have hβ := RawFamily.ctxLam_openBeta (Γ₁ := CtxCat.recr hd (.inr a)) (E₂.allFieldTele η ls
        (fun p => .var (RecrBinder.param (s := .inr a) p).resolve) (.inr a) ca)
      (k := (allCtorHead E₂ η (.inr a) ca).arity)
      (by rw [allCtorHead_arity]; dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega)
      (gen.block.allFieldTele (.inr a) ca (CtxCat.recr hd (.inr a)).as.wf gen.param)
      pfieldG
      (allFieldTele_headRank_lt (CtxCat.recr hd (.inr a))
        (fun p => .var (RecrBinder.param p).resolve) (fun _ => Expr.headRank_var_le _) (.inr a) ca)
      (rawInterpret (piLimit E₂ ℓ) (CtxCat.allCtorFields gen.toIndData (.inr a) ca)
        (genericIH gen.toIndData l (fun t => .var (RecrBinder.motive t).resolve)
          (fun t c₁ => .var (RecrBinder.case t c₁).resolve) (.inr a) ca f))
      (rawInterpret_isFinitary _ _ _)
      pe.ideal (σ₁ ≫ RawCtx.toCtx.map (inst.fieldsHom gen.toIndData hr.recrHom hps)) ρ' xs hadmF
    simp only [Category.assoc, ← RawCtx.toCtx.map_comp, hproj] at hβ
    refine Eq.trans ?_ (hβ.trans ?_)
    · congr 1
      funext i
      rw [op_comp, Functor.map_comp_apply]
      exact congrArg _ (inst.map_fieldsHom_fieldVar gen.toIndData hr.recrHom hps i).symm
    · rw [← pe.subst (inst.fieldsHom gen.toIndData hr.recrHom hps) σ₁ _ ρ₁ hsubF hadmF,
        inst.fieldsHom_subst]
      exact congrArg (fun e => (rawInterpret (piLimit E₂ ℓ) Γ₁ e).app _ σ₁.op ρ₁)
        (inst.ih_fieldsSubst gen.toRecData hr.recrHom hps hms hmins f)
  have hname (hstruct : AllIsStructure E₂ η (.inr a) ca) :
      ((inst.section gen.toRecData hr.recrHom hps).pullback σ₁).ProjectsFrom hstruct
        ((Tm E₂ ℓ).map σ'.op
          (Tm.varLabel (CtxCat.recr hd (.inr a)) (RecrBinder.major (s := .inr a)).resolve)) :=
    auxIota_projectsFrom h inst hr σ₁ hps hstruct
  have hX : (recoverMajor gen.toRecData (.inr a) (𝟙 (CtxCat.recr hd (.inr a)))
      (fun i => Tm.varLabel (CtxCat.recr hd (.inr a)) (RecrBinder.index i).resolve)
      (fun i => RawFamily.lookup (Var.db (RecrBinder.index i).resolve))
      (RawFamily.lookup (Var.db (RecrBinder.major (s := .inr a)).resolve))).app _ σ'.op ρ' =
      RawValue.ctor (allCtorHead E₂ η (.inr a) ca)
        ((inst.section gen.toRecData hr.recrHom hps).pullback σ₁).names xs := by
    rw [CtorSection.names_pullback, AuxCtorInstance.names_section]
    change ρ' (Var.db (RecrBinder.major (s := .inr a)).resolve) = _
    dsimp only [ρ']
    rw [RawValuation.pushFin_variable, Inductive.recrSubst_major]
    change (rawInterpret (piLimit E₂ ℓ) Γ₁
      (.ctor aux.head aux.sort c' (I.auxLevels a ls) (I.auxParams η a ls ps)
        inst.toCtorInstance.fds inst.toCtorInstance.recFds)).app _ σ₁.op ρ₁ = _
    rw [rawInterpret_ctor_typed _ inst.toCtorInstance.typed hcar]
    rfl
  have hpayload : (recursorPayload (piLimit E₂ ℓ) (fun Γ₁ e _ => rawInterpret (piLimit E₂ ℓ) Γ₁ e) hd
      (recursor (piLimit E₂ ℓ) hd) (.inr a)).app _ σ'.op ρ' =
      (rawInterpret (piLimit E₂ ℓ) Γ₁
        (I.auxIotaRhs η ls l ps ms mins a ca inst.fds inst.recFds)).app _ σ₁.op ρ₁ := by
    unfold recursorPayload
    rw [RawActionFamily.apply_app, rawRecCaseFamily_value, hX,
      rawRecCase_ctor gen.toRecData _ _ σ' ρ' _ xs hxs _ hname,
      rawInterpret_auxIotaRhs hsoundF hE₀ hI₀ hη h hR pps pms pmins inst pf prf pih σ₁ ρ₁ hρ]
    simp only [CtorSection.names_pullback, AuxCtorInstance.names_section, CtorSection.ihName_pullback,
      inst.ihName_section gen.toRecData hr.recrHom hps hms hmins h, caseArgs]
    congr 1
    · change ρ' (Var.db (RecrBinder.case (s := .inr a) (.inr a) ca).resolve) = _
      dsimp only [ρ']
      rw [RawValuation.pushFin_variable, Inductive.recrSubst_case]
    · congr 1
      funext f
      exact hcase f
  have hn : Tm.label (t := Inductive.motiveResult (ms (.inr a))
      (E₂.allTargetIndex η ls ps (.inr a) ca inst.fds)
      (I.auxCtorTerm η ls ps a ca inst.fds inst.recFds)) Γ₁.as heq.left =
      Tm.label Γ₁.as prhs.typed :=
    Tm.label_eq (IsType.typeEq heq.left.regular) heq
  rw [hsoundF.recr_value hE₀ hI₀ hη hr pargs fargs hrel σ₁ ρ₁ hρ, hpayload, hn]
  exact prhs.fixed prhs.typed σ₁ ρ₁ hρ

end Metalean
