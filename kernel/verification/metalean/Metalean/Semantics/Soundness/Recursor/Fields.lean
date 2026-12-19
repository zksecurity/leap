/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Interpretation.Recursor.Fields
public import Metalean.Semantics.Soundness.Telescope.Application
public import Metalean.Semantics.Soundness.Function.Motive
public import Metalean.Semantics.Soundness.Rules.Inductive
public import Metalean.Semantics.Soundness.Telescope.Transport
import Metalean.Typing.InstLevel
import Metalean.Semantics.Soundness.Rules.Core
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CoherentShape CodeAssignment CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {pre : E₁.as ⟶ E₂.as} {ℓ : Nat}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {Γ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ.as.len}
  {ms : ι.SortIdx → Expr ζ₂ ℓ Γ.as.len}
  {mins : (s : ι.SortIdx) → Fin (ι.allNctors s) → Expr ζ₂ ℓ Γ.as.len}
  {e t : Expr ζ₂ ℓ Γ.as.len}

namespace CoherentShape

theorem RawTyped.allCtorFields (p : RawTyped Γ e t)
    (h : IndData Γ η ls ps) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    RawTyped (CtxCat.allCtorFields h s c)
      ((e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c))
      ((t.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)) := by
  have hp := (SemanticHom.teleProjection (h.block.allFieldTele s c Γ.as.wf h.param)).typed p
  simp only [RawCtx.Hom.teleProjection, Expr.subst_vars] at hp
  simp only [Expr.wkN_eq_rename, Expr.rename_rename]
  exact hp

theorem RawTyped.ctorFields (p : RawTyped Γ e t)
    (h : IndData Γ η ls ps) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    RawTyped (CtxCat.ctorFields h s c)
      ((e.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      ((t.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields) :=
  p.allCtorFields h (.inl s) c

theorem SemanticHom.allCtorFieldTarget (h : IndData Γ η ls ps)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    SemanticHom (CtxCat.allCtorFieldTargetHom h s c f) := by
  have hp := (SemanticHom.teleProjection (h.block.allFieldTele s c Γ.as.wf h.param)).comp
    (SemanticHom.teleProjection (allFieldTelescope_wf h s c f))
  have he : RawCtx.Hom.teleProjection (allFieldTelescope_wf h s c f) ≫
      CtxCat.allCtorFieldsProjection h s c = CtxCat.allCtorFieldTargetHom h s c f := by
    apply RawCtx.Hom.ext
    funext v
    exact (Expr.wkN_eq_subst _ _).symm
  exact he ▸ hp

theorem SemanticHom.ctorFieldTarget (h : IndData Γ η ls ps)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    SemanticHom (CtxCat.ctorFieldTargetHom h s c f) :=
  SemanticHom.allCtorFieldTarget h (.inl s) c f

end CoherentShape

section SoundBlock

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {I₀ : Inductive ζ₀ ι}
  {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
  (hη : η = Head.here.map pre₀.sigs)

private abbrev stepInd {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} (I₀ : Inductive ζ₀ ι) :
    E₀.as ⟶ (E₀.snoc (.inductive I₀)).as :=
  Env.Prefix.step Env.Prefix.refl

private theorem block_eq_map (hη : η = Head.here.map pre₀.sigs) :
    (E₂.get η).block = I₀.map (stepInd I₀ ≫ pre₀).sigs := by
  rw [hη, Env.get_block_eq_map pre₀]; rfl

private theorem prefix_comp_sigs :
    ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) =
      (stepInd I₀ ≫ pre₀).sigs :=
  (Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc (.inductive I₀)).as) (Z := E₂.as)
    (stepInd I₀) pre₀).symm

private theorem ctx_map_comp_step {a b : Nat} (Δ : Ctx ζ₀ ℓ a b) :
    Ctx.map pre₀.sigs (Ctx.map (Sigs.Prefix.step (sig := .inductive ι) .refl) Δ) =
      Ctx.map (stepInd I₀ ≫ pre₀).sigs Δ := by
  rw [← prefix_comp_sigs (pre₀ := pre₀)]
  exact ((Ctx.functor ℓ a b).map_comp_apply _ _ Δ).symm

include hsoundF hE₀ hI₀ hη in
private theorem sortType_properties
    (hB : InductiveWF E₂ η)
    {Ξ : CtxCat E₂ ℓ} {qs : Fin ι.nparams → Expr ζ₂ ℓ Ξ.as.len}
    {t : ι.SortIdx} {is : Fin (ι.allNindices t) → Expr ζ₂ ℓ Ξ.as.len}
    (pqs : ∀ p, RawTyped Ξ (qs p) ((E₂.get η).block.paramType ls qs p))
    (his : ∀ i, E₂[Ξ.as.ctx] ⊢ is i : E₂.allIndexType η ls t qs is i) :
    RawInterpretationProperties Ξ ((E₂.get η).block.sortType η t ls qs is) := by
  have hblock := block_eq_map hη
  cases t with
  | inl s' =>
    dsimp only [Inductive.sortType]
    have hI : IndTyping Ξ η s' ls qs is := ⟨fun p => (pqs p).typed, his⟩
    exact ⟨HasIdeality.ind hI hB
        (fun c' => (RawSound.ctorTypeFnProperties η hsoundF.pred hI₀ hblock s' c' ls).ideal)
        (fun p => (pqs p).term.ideal),
      HasSubstitution.ind hI hB fun p => (pqs p).term.subst⟩
  | inr a =>
    dsimp only [Inductive.sortType]
    have paux (q) := hsoundF.auxParamsProperties hI₀ hη hB pqs a q
    obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_eq, _, hI_a, _, hsound_a⟩ :=
      hsoundF.auxContainer hE₀ hη a
    let step_a : E_a.as ⟶ (E_a.snoc (.inductive I_a)).as := Env.Prefix.step Env.Prefix.refl
    have hblock_a : (E₂.get ((E₂.get η).block.auxSorts a).head).block =
        I_a.map (step_a ≫ pre_a).sigs := by
      rw [hhead_eq, Env.get_block_eq_map pre_a]; rfl
    have hI : IndTyping Ξ ((E₂.get η).block.auxSorts a).head ((E₂.get η).block.auxSorts a).sort
        ((E₂.get η).block.auxLevels a ls) ((E₂.get η).block.auxParams η a ls qs)
        (fun j => is (j.cast ((E₂.get η).block.auxSorts a).nindices_eq)) :=
      ⟨fun q => (paux q).typed, fun j => by
        simpa [Env.allIndexType] using his (j.cast ((E₂.get η).block.auxSorts a).nindices_eq)⟩
    exact ⟨HasIdeality.ind hI (hB.auxInductiveWF a)
        (fun c' => (RawSound.ctorTypeFnProperties _ hsound_a hI_a hblock_a _ c' _).ideal)
        (fun q => (paux q).term.ideal),
      HasSubstitution.ind hI (hB.auxInductiveWF a) fun q => (paux q).term.subst⟩

include hsoundF hI₀ hη in
theorem RawSoundR.recursiveArgumentProperties
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : IndData Γ η ls ps)
    (f : Fin (ι.ctors s c).nrecFields) :
    RawTeleProperties E₂ (CtxCat.ctorSource h s c).as.ctx
      (((E₂.get η).block.ctors s c).recursive f).tele{ls} := by
  have hblock := block_eq_map hη
  have hΔ := ((hI₀.ctors s c).recursive f).tele.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hord : E₀[(I₀.params ++ (I₀.ctors s c).ordinaryTele){ls}] ⊢ ok := by
    rw [Ctx.instL_append]
    exact (((hI₀.ctors s c).ordinaryTeleAux _ le_rfl).instLevel (Q := fun _ => True) ls
      fun _ => trivial).appendCtxWF
        (by simpa [Ctx.instL] using (hI₀.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil)
  simpa [CtxCat.ctorSource, hblock, Inductive.map, Ctor.map, RecField.map, Ctor.ordinaryTele] using
    RawSound.teleProperties hsoundF.pred hord hΔ

include hsoundF hI₀ hη in
theorem RawSoundR.recursiveIndexProperties
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : IndData Γ η ls ps)
    (f : Fin (ι.ctors s c).nrecFields)
    (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    RawJudgment (CtxCat.sourceFieldTarget h s c f)
      ((((E₂.get η).block.ctors s c).recursive f).indices i |>.instSelf η){ls}
      ((((E₂.get η).block.ctors s c).recursive f).indices i |>.instSelf η){ls}
      (E₂.allIndexType η ls ((ι.ctors s c).recursiveTarget f)
        (fun p => ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f))
        (fun j => ((((E₂.get η).block.ctors s c).recursive f).indices j |>.instSelf η){ls}) i) := by
  subst hη
  have hblock := block_eq_map (pre₀ := pre₀) rfl
  have hcomp := prefix_comp_sigs (pre₀ := pre₀)
  have psrc : RawTeleProperties E₂ .nil (CtxCat.sourceFieldTarget h s c f).as.ctx :=
    (RawSound.ordinaryPrefixProperties _ hsoundF.pred hI₀ hblock s c ls _ le_rfl).append
      (by simpa [CtxCat.ctorSource] using hsoundF.recursiveArgumentProperties hI₀ rfl s c h f)
  have hraw : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (stepInd I₀ ≫ pre₀).sigs →
      ∀ (wf : E₂[(I'.params ++ (I'.ctors s c).ordinaryTele){ls} ++
          ((I'.ctors s c).recursive f).tele{ls}] ⊢ ok),
      RawTeleProperties E₂ .nil ((I'.params ++ (I'.ctors s c).ordinaryTele){ls} ++
          ((I'.ctors s c).recursive f).tele{ls}) →
      RawJudgment ⟨_, wf⟩
        ((((I'.ctors s c).recursive f).indices i).instSelf (Head.here.map pre₀.sigs)){ls}
        ((((I'.ctors s c).recursive f).indices i).instSelf (Head.here.map pre₀.sigs)){ls}
        (E₂.allIndexType (Head.here.map pre₀.sigs) ls ((ι.ctors s c).recursiveTarget f)
          (fun p => ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f))
          (fun j => ((((I'.ctors s c).recursive f).indices j).instSelf (Head.here.map pre₀.sigs)){ls}) i) := by
    rintro _ rfl wf psrc'
    have hd := (((hI₀.ctors s c).recursive f).indices i).instLevel ls
    have hctx : Ctx.map pre₀.sigs
        ((((I₀.params ++ (I₀.ctors s c).ordinaryTele) ++
          ((I₀.ctors s c).recursive f).tele).map (.step .refl)){ls}) =
        ((I₀.map (stepInd I₀ ≫ pre₀).sigs).params ++
          ((I₀.map (stepInd I₀ ≫ pre₀).sigs).ctors s c).ordinaryTele){ls} ++
        (((I₀.map (stepInd I₀ ≫ pre₀).sigs).ctors s c).recursive f).tele{ls} := by
      rw [Ctx.map_instL, ctx_map_comp_step]
      simp [Inductive.map, Ctor.map, RecField.map, Ctor.ordinaryTele, Ctx.instL_append]
    have hidx (j : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
        ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).ctors s c).recursive f).indices j).instSelf
          (Head.here.map pre₀.sigs) = (((I₀.ctors s c).recursive f).indices j).map pre₀.sigs := by
      dsimp [Inductive.map, Ctor.map, RecField.map]
      rw [← hcomp]
      exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
    have hj : RawJudgment ⟨_, wf⟩
        ((((I₀.ctors s c).recursive f).indices i){ls}.map pre₀.sigs)
        ((((I₀.ctors s c).recursive f).indices i){ls}.map pre₀.sigs)
        ((((E₀.snoc (.inductive I₀)).allIndexType .here Level.param ((ι.ctors s c).recursiveTarget f)
          (fun p => .var ⟨p.val, by omega⟩) ((I₀.ctors s c).recursive f).indices i){ls}).map pre₀.sigs) := by
      revert wf psrc'
      rw [← hctx]
      intro wf psrc'
      exact hsoundF hd wf psrc'
    have hls : (Level.param : Fin ι.nlevels → Level ι.nlevels){ls} = ls := funext fun _ => rfl
    have hps_eq : (fun p : Fin ι.nparams => Expr.map pre₀.sigs
          ((fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
            Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
              (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f))){ls} p)) =
        fun p : Fin ι.nparams => ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN
          ((ι.ctors s c).recursiveArity f) := by
      funext p
      change Expr.var ⟨p.val, _⟩ = ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN _
      simp
      rfl
    have hjs_eq : (fun j : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)) =>
          Expr.map pre₀.sigs ((((I₀.ctors s c).recursive f).indices){ls} j)) =
        fun j => ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).ctors s c).recursive f).indices j |>.instSelf
          (Head.here.map pre₀.sigs)){ls} :=
      funext fun j => by
        change Expr.map pre₀.sigs ((((I₀.ctors s c).recursive f).indices j){ls}) = _
        rw [Expr.map_instL, ← hidx]
    rw [Expr.map_instL, ← hidx, Env.allIndexType_instL, Env.allIndexType_map,
      hls, hps_eq, hjs_eq] at hj
    exact hj
  exact hraw (E₂.get (Head.here.map pre₀.sigs)).block hblock (CtxCat.sourceFieldTarget h s c f).as.wf psrc

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.recursiveSourceProperties
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : IndData Γ η ls ps) :
    RawTeleProperties E₂ (CtxCat.ctorSource h s c).as.ctx (recursiveSourceTele E₂ η ls s c) := by
  have hblock := block_eq_map hη
  apply RawTeleProperties.ofTypes (recursiveSourceTele_wf h s c)
  intro f
  rw [← Subst.liftN_eq_append, Subst.liftN_id]
  let Δ := (((E₂.get η).block.ctors s c).recursive f).tele{ls}
  have hΔ := sourceTelescope_wf h s c f
  have pΔ := hsoundF.recursiveArgumentProperties hI₀ hη s c h f
  let T := CtxCat.sourceFieldTarget h s c f
  have psrc : RawTeleProperties E₂ .nil (CtxCat.ctorSource h s c).as.ctx :=
    RawSound.ordinaryPrefixProperties _ hsoundF.pred hI₀ hblock s c ls _ le_rfl
  have hp_var (p : Fin ι.nparams) :
      RawTyped T (((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f))
        ((E₂.get η).block.paramType ls
          (fun q => ((Expr.var (q.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f)) p) := by
    have hv := (RawJudgment.var psrc (p.castAdd (ι.ctors s c).nfields)).toRawTyped
    have hgt : Ctx.get (p.castAdd (ι.ctors s c).nfields) (CtxCat.ctorSource h s c).as.ctx =
        (E₂.get η).block.paramType ls (fun q => .var (q.castAdd (ι.ctors s c).nfields)) p := by
      change Ctx.get (p.castAdd (ι.ctors s c).nfields)
        (((E₂.get η).block.params ++ ((E₂.get η).block.ctors s c).ordinaryTele){ls}) = _
      have hrestrict : (fun w : Var p.val =>
          (Subst.id : Subst ζ₂ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields))
            (w.castLE (show p.val ≤ ι.nparams + (ι.ctors s c).nfields by omega))) =
          fun w : Var p.val =>
            (Expr.var ((w.castLE (show p.val ≤ ι.nparams by omega)).castAdd (ι.ctors s c).nfields) :
              Expr ζ₂ ℓ (ι.nparams + (ι.ctors s c).nfields)) :=
        funext fun _ => congrArg Expr.var (Fin.ext rfl)
      rw [← Expr.subst_id (Ctx.get _ _), Ctx.get_subst _ _ (p.castAdd (ι.ctors s c).nfields) p.val (by omega) rfl,
        hrestrict]
      simp [Inductive.paramType]
    rw [hgt] at hv
    have hw := (SemanticHom.teleProjection hΔ).typed hv
    rw [Inductive.paramType_subst] at hw
    have hsub_var (q : Fin ι.nparams) :
        (Expr.var (q.castAdd (ι.ctors s c).nfields) : Expr ζ₂ ℓ _).subst (RawCtx.Hom.teleProjection hΔ).subst =
          (Expr.var (q.castAdd (ι.ctors s c).nfields)).wkN ((ι.ctors s c).recursiveArity f) := by
      simp [RawCtx.Hom.teleProjection]
      rfl
    simp only [hsub_var] at hw
    exact hw
  have hps_typed (p) := (hp_var p).typed
  have his_typed := sourceIndexTyping h s c f
  rw [RecField.instantiatedType, RecField.instantiatedTelescope_id,
    RecField.instantiatedIndices_id]
  have hsort : E₂[T.as.ctx] ⊢
      (E₂.get η).block.sortType η ((ι.ctors s c).recursiveTarget f) ls
        (fun p => ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f))
        (fun j => ((((E₂.get η).block.ctors s c).recursive f).indices j |>.instSelf η){ls}) :
      .sort (E₂.viewLevel η ls ((ι.ctors s c).recursiveTarget f)) :=
    h.block.sortType_congr ((ι.ctors s c).recursiveTarget f) hps_typed his_typed
  have pbody := sortType_properties hsoundF hE₀ hI₀ hη h.block hp_var his_typed
  simpa [Δ, Subst.id] using RawInterpretationProperties.pi (Src := CtxCat.ctorSource h s c)
    Δ hΔ pΔ _ hsort pbody

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.fieldTeleProperties
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : IndData Γ η ls ps)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p)) :
    RawTeleProperties E₂ Γ.as.ctx (((E₂.get η).block.ctors s c).fieldTele (E₂.get η).block η ls ps) ∧
      SemanticHom (CtxCat.ctorFieldsHom h s c) := by
  have hblock := block_eq_map hη
  let := Subst.category ζ₂ ℓ
  let Src : CtxCat E₂ ℓ := ⟨(E₂.get η).block.params{ls}, h.block.paramClosedWF ls⟩
  let O := ((E₂.get η).block.ctors s c).ordinaryTele{ls}
  have hparams := RawSound.paramTeleProperties hsoundF.pred hI₀ hblock ls
  have hO := (h.block.ordinaryTeleAux s c _ le_rfl).instLevel (Q := fun _ => True) ls fun _ => trivial
  have pO := RawSound.ordinaryTeleProperties η hsoundF.pred hI₀ hblock s c ls
  let σ : Γ.as ⟶ Src.as := ⟨ps, (Inductive.paramSubstEq h.param).left⟩
  have pf (p : Fin ι.nparams) : HasFixedness Γ (σ.subst p) ((Src.as.ctx.get p).subst σ.subst) := by
    rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst]
    exact (pps p).fixed
  have hσ := SemanticHom.ofImages Src.as.wf hparams σ (fun p => (pps p).term) pf
  have pO' := hσ.tele hO pO
  have hg := hσ.liftTele hO pO
  let R := recursiveSourceTele E₂ η ls s c
  have hctx : Src.as.ctx ++ O = (CtxCat.ctorSource h s c).as.ctx :=
    (Ctx.instL_append _ _ _).symm
  have hR : TeleWF E₂ (fun _ => True) (Src.as.ctx ++ O) R := by
    rw [hctx]
    exact recursiveSourceTele_wf h s c
  have pR : RawTeleProperties E₂ (Src.as.ctx ++ O) R := by
    rw [hctx]
    exact hsoundF.recursiveSourceProperties hE₀ hI₀ hη s c h
  have pR' := hg.tele hR pR
  have pall := pO'.append pR'
  change RawTeleProperties E₂ Γ.as.ctx
    (Ctx.substN ps (ι.ctors s c).nfields O ++
      Ctx.substN (Subst.liftN ps (ι.ctors s c).nfields) (ι.ctors s c).nrecFields R) at pall
  rw [recursiveSourceTele_subst] at pall
  have pp p := (pps p).ctorFields h s c
  simp only [Inductive.paramType_wkN] at pp
  have pf (f : Fin (ι.ctors s c).nfields) :
      RawTyped (CtxCat.ctorFields h s c) ((ι.ctors s c).fieldOrdinary f)
        (((E₂.get η).block.ctors s c).ordinaryFieldExpr ls
          ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary f) := by
    rw [← CtxCat.ctorFields_get_ordinary h s c f]
    convert pall.var (h.block.fieldTele s c Γ.as.wf h.param)
      (fieldVar h s c (f.castAdd (ι.ctors s c).nrecFields)) (by dsimp [fieldVar, allFieldVar]; omega) using 1
    simp [CtorSig.fieldOrdinary, fieldVar, allFieldVar, Fin.natAdd]
  have pa := Ctor.forall_ordinarySubst (ctor := (E₂.get η).block.ctors s c)
    (motive := fun e _ t => RawTyped (CtxCat.ctorFields h s c) e t)
    (ps₂ := (ι.ctors s c).fieldParams ps) (fds₂ := (ι.ctors s c).fieldOrdinary) le_rfl pp pf
  exact ⟨pall, SemanticHom.ofImages (CtxCat.ctorSource h s c).as.wf
    (RawSound.ordinaryPrefixProperties η hsoundF.pred hI₀ hblock s c ls _ le_rfl) _
    (fun v => (pa v).term) (fun v => (pa v).fixed)⟩

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allFieldTeleProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p)) :
    RawTeleProperties E₂ Γ.as.ctx (E₂.allFieldTele η ls ps s c) := by
  cases s with
  | inl s₀ => exact (hsoundF.fieldTeleProperties hE₀ hI₀ hη s₀ c h pps).1
  | inr a =>
    have paux (q) := hsoundF.auxParamsProperties hI₀ hη h.block pps a q
    obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_eq, hE_a, hI_a, hsoundF_a, _⟩ :=
      hsoundF.auxContainer hE₀ hη a
    have hft := (hsoundF_a.fieldTeleProperties hE_a hI_a hhead_eq
      ((E₂.get η).block.auxSorts a).sort
      (c.cast ((E₂.get η).block.auxSorts a).nctors_eq.symm)
      (h.auxIndData a) paux).1
    exact hft.castEnd _

private theorem auxCtorSource_get_field_subst (h : IndData Γ η ls ps)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (pos : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) :
    (Ctx.get ⟨ι.nparams + pos.val, by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
      (CtxCat.auxCtorSource h a c).as.ctx).subst (CtxCat.auxCtorFieldsHom h a c).subst =
    Ctx.get (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm))
      (CtxCat.allCtorFields h (.inr a) c).as.ctx := by
  let I := (E₂.get η).block
  let aux := I.auxSorts a
  let I_a := (E₂.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  have hB_a := h.block.auxInductiveWF a
  have hΓp := h.block.paramClosedWF ls
  have hvarp : ∀ p, E₂[I.params{ls}] ⊢ (.var p : Expr ζ₂ ℓ ι.nparams) : I.paramType ls .var p :=
    fun p => by simpa using hΓp.var p
  let hSrcA : IndData ⟨I.params{ls}, hΓp⟩ aux.head (I.auxLevels a ls) (I.auxParams η a ls .var) :=
    ⟨hB_a, fun q => h.block.auxParams_typed a q hvarp⟩
  let hTgtA : IndData Γ aux.head (I.auxLevels a ls) (I.auxParams η a ls ps) := h.auxIndData a
  have hwk_aux (q) (no nr : Nat) :
      ((I.auxParams η a ls ps q).wkN no).wkN nr =
        I.auxParams η a ls (fun p => ((ps p).wkN no).wkN nr) q := by
    rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Inductive.auxParams_subst, Inductive.auxParams_subst]
    congr 1; funext p; simp [Expr.wkN_eq_subst]
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (pos : Fin (no + nr)),
      (Ctx.get ⟨ι.nparams + pos.val, by omega⟩
        (I.params{ls} ++ Tele.castEnd (b' := ι.nparams + no + nr) (by rw [ho, hr])
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls .var)))).subst
        (Fin.append (Fin.append (fun p => ((ps p).wkN no).wkN nr)
            (fun f => Expr.boundVars Γ.as.len no nr f))
          (fun f => Expr.boundVars (Γ.as.len + no) nr 0 f)) =
      Ctx.get ⟨Γ.as.len + pos.val, by omega⟩
        (Γ.as.ctx ++ Tele.castEnd (b' := Γ.as.len + no + nr) (by rw [ho, hr])
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls ps))) := by
    rintro _ _ rfl rfl pos
    rw [Tele.castEnd_rfl, Tele.castEnd_rfl]
    let σ := Fin.append (Fin.append (fun p => ((ps p).wkN (aux.containerSig.ctors aux.sort c').nfields).wkN
        (aux.containerSig.ctors aux.sort c').nrecFields)
      (fun f => Expr.boundVars Γ.as.len (aux.containerSig.ctors aux.sort c').nfields
        (aux.containerSig.ctors aux.sort c').nrecFields f))
      (fun f => Expr.boundVars (Γ.as.len + (aux.containerSig.ctors aux.sort c').nfields)
        (aux.containerSig.ctors aux.sort c').nrecFields 0 f)
    have hcomp_aux :
        (fun q => (((I.auxParams η a ls .var q).wkN
            (aux.containerSig.ctors aux.sort c').nfields).wkN
            (aux.containerSig.ctors aux.sort c').nrecFields).subst σ) =
        fun q => ((I.auxParams η a ls ps q).wkN
            (aux.containerSig.ctors aux.sort c').nfields).wkN
            (aux.containerSig.ctors aux.sort c').nrecFields := by
      funext q
      rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, Expr.subst_subst,
        Inductive.auxParams_subst, hwk_aux]
      congr 1; funext p
      simp only [Subst.comp, Expr.subst_var, Ren.wkN]
      have hidx : (⟨p.val, by omega⟩ :
          Fin (ι.nparams + (aux.containerSig.ctors aux.sort c').nfields +
            (aux.containerSig.ctors aux.sort c').nrecFields)) =
          (p.castAdd (aux.containerSig.ctors aux.sort c').nfields).castAdd
            (aux.containerSig.ctors aux.sort c').nrecFields := by ext; rfl
      change σ ⟨p.val, by omega⟩ = _
      dsimp only [σ]
      rw [hidx, Fin.append_left, Fin.append_left]
    have hcomp_ord :
        (fun g : Fin (aux.containerSig.ctors aux.sort c').nfields =>
          ((Expr.var (Fin.natAdd ι.nparams g)).wkN
            (aux.containerSig.ctors aux.sort c').nrecFields).subst σ) =
        fun g => (Expr.var (Fin.natAdd Γ.as.len g)).wkN
          (aux.containerSig.ctors aux.sort c').nrecFields := by
      funext g
      simp only [Expr.wkN_eq_subst, Expr.subst_var, Ren.wkN]
      have hidx : (⟨ι.nparams + g.val, by omega⟩ :
          Fin (ι.nparams + (aux.containerSig.ctors aux.sort c').nfields +
            (aux.containerSig.ctors aux.sort c').nrecFields)) =
          (Fin.natAdd ι.nparams g).castAdd (aux.containerSig.ctors aux.sort c').nrecFields := by
        ext; simp [Fin.natAdd]
      change σ ⟨ι.nparams + g.val, by omega⟩ = _
      dsimp only [σ]
      rw [hidx, Fin.append_left, Fin.append_right]
      simp [Expr.boundVars]
    cases pos using Fin.addCases with
    | left f =>
      have hlhs := CtxCat.ctorFields_get_ordinary hSrcA aux.sort c' f
      have hrhs := CtxCat.ctorFields_get_ordinary hTgtA aux.sort c' f
      dsimp only [fieldVar, allFieldVar, CtxCat.ctorFields, CtxCat.allCtorFields,
        CtxCat.extendTele, Env.allFieldTele, CtorSig.fieldParams, CtorSig.fieldOrdinary,
        hSrcA, hTgtA, IndData.auxIndData] at hlhs hrhs
      dsimp only [I_a]
      change (Ctx.get ⟨ι.nparams + ↑(f.castAdd (aux.containerSig.ctors aux.sort c').nrecFields), _⟩ _).subst σ =
        Ctx.get ⟨Γ.as.len + ↑(f.castAdd (aux.containerSig.ctors aux.sort c').nrecFields), _⟩ _
      rw [hlhs, hrhs, Ctor.ordinaryFieldExpr_subst]
      dsimp only [CtorSig.fieldParams, CtorSig.fieldOrdinary]
      rw [hcomp_aux, hcomp_ord]
      rfl
    | right f =>
      have hlhs := CtxCat.ctorFields_get_recursive hSrcA aux.sort c' f
      have hrhs := CtxCat.ctorFields_get_recursive hTgtA aux.sort c' f
      dsimp only [fieldVar, allFieldVar, CtxCat.ctorFields, CtxCat.allCtorFields,
        CtxCat.extendTele, Env.allFieldTele, CtorSig.fieldParams, CtorSig.fieldOrdinary,
        hSrcA, hTgtA, IndData.auxIndData] at hlhs hrhs
      dsimp only [I_a]
      change (Ctx.get ⟨ι.nparams + ↑(Fin.natAdd (aux.containerSig.ctors aux.sort c').nfields f), _⟩ _).subst σ =
        Ctx.get ⟨Γ.as.len + ↑(Fin.natAdd (aux.containerSig.ctors aux.sort c').nfields f), _⟩ _
      rw [hlhs, hrhs, Ctor.recursiveFieldExpr_subst]
      dsimp only [CtorSig.fieldParams, CtorSig.fieldOrdinary]
      rw [hcomp_aux, hcomp_ord]
      rfl
  have hctx_src : (CtxCat.auxCtorSource h a c).as.ctx =
      I.params{ls} ++ E₂.allFieldTele η ls .var (.inr a) c := by
    change ((I.params ++ E₂.allFieldTele η Level.param .var (.inr a) c){ls}) = _
    rw [Ctx.instL_append, Env.allFieldTele_instL]
    rfl
  rw [hctx_src]
  have hσ_eq : (CtxCat.auxCtorFieldsHom h a c).subst =
      Fin.append (Fin.append (fun p => ((ps p).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields)
          (fun f => Expr.boundVars Γ.as.len (ι.auxCtors a c).ctorNfields (ι.auxCtors a c).ctorNrecFields f))
        (fun f => Expr.boundVars (Γ.as.len + (ι.auxCtors a c).ctorNfields) (ι.auxCtors a c).ctorNrecFields 0 f) := by
    funext v
    dsimp only [CtxCat.auxCtorFieldsHom]
    cases v using Fin.addCases with
    | left v =>
      rw [Fin.append_left, Fin.append_left]
      cases v using Fin.addCases with
      | left p => rw [Fin.append_left, Fin.append_left]; rfl
      | right f =>
        rw [Fin.append_right, Fin.append_right]
        simp [AuxCtorSig.fieldOrdinary, Expr.boundVars]
    | right f =>
      rw [Fin.append_right, Fin.append_right]
      simp [AuxCtorSig.fieldRecursive, Expr.boundVars]
  rw [hσ_eq]
  have hfin := hcore (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 pos
  dsimp only [allFieldVar, CtxCat.allCtorFields, CtxCat.extendTele, Env.allFieldTele]
  exact hfin

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.auxCtorSourceProperties (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (h : IndData Γ η ls ps) :
    RawTeleProperties E₂ .nil (CtxCat.auxCtorSource h a c).as.ctx := by
  have hblock := block_eq_map hη
  let SrcP : CtxCat E₂ ℓ := ⟨(E₂.get η).block.params{ls}, h.block.paramClosedWF ls⟩
  have pSrcP : RawTeleProperties E₂ .nil SrcP.as.ctx :=
    RawSound.paramTeleProperties hsoundF.pred hI₀ hblock ls
  have pvarP (p : Fin ι.nparams) :
      RawTyped SrcP (.var p) ((E₂.get η).block.paramType ls .var p) := by
    have hv := (RawJudgment.var pSrcP p).toRawTyped
    have hgt : Ctx.get p SrcP.as.ctx = (E₂.get η).block.paramType ls .var p := by
      change Ctx.get p (E₂.get η).block.params{ls} = _
      rw [← Ctx.get_instL, ← Inductive.paramType_eq_get_subst]
      exact (Expr.subst_id _).symm
    rwa [hgt] at hv
  have pft := hsoundF.allFieldTeleProperties hE₀ hI₀ hη (.inr a) c
    ⟨h.block, fun p => (pvarP p).typed⟩ pvarP
  change RawTeleProperties E₂ .nil
    (((E₂.get η).block.params ++ E₂.allFieldTele η Level.param .var (.inr a) c){ls})
  rw [Ctx.instL_append, Env.allFieldTele_instL]
  exact pSrcP.append (by rw [Tele.nil_append]; exact pft)

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.auxCtorFieldsHom_semantic (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (h : IndData Γ η ls ps) (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p)) :
    SemanticHom (CtxCat.auxCtorFieldsHom h a c) := by
  have psrc := hsoundF.auxCtorSourceProperties hE₀ hI₀ hη a c h
  have pft := hsoundF.allFieldTeleProperties hE₀ hI₀ hη (.inr a) c h pps
  have hR_f : RawTeleProperties E₂ .nil (CtxCat.allCtorFields h (.inr a) c).as.ctx :=
    hR.append (by rw [Tele.nil_append]; exact pft)
  have pp (p : Fin ι.nparams) :
      RawTyped (CtxCat.allCtorFields h (.inr a) c) ((ι.auxCtors a c).fieldParams ps p)
        ((E₂.get η).block.paramType ls ((ι.auxCtors a c).fieldParams ps) p) := by
    unfold AuxCtorSig.fieldParams
    simpa [Inductive.paramType_wkN] using (pps p).allCtorFields h (.inr a) c
  have hterm : ∀ v : Var (CtxCat.auxCtorSource h a c).as.len,
      RawTyped (CtxCat.allCtorFields h (.inr a) c) ((CtxCat.auxCtorFieldsHom h a c).subst v)
        ((Ctx.get v (CtxCat.auxCtorSource h a c).as.ctx).subst (CtxCat.auxCtorFieldsHom h a c).subst) := by
    intro v
    cases v using Fin.addCases with
    | left v =>
      cases v using Fin.addCases with
      | left p =>
        have hgt : (Ctx.get ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields)
            (CtxCat.auxCtorSource h a c).as.ctx).subst (CtxCat.auxCtorFieldsHom h a c).subst =
            (E₂.get η).block.paramType ls ((ι.auxCtors a c).fieldParams ps) p := by
          have hrestrict : (fun w : Var p.val =>
              (CtxCat.auxCtorFieldsHom h a c).subst
                (w.castLE (show p.val ≤ ι.nparams + (ι.auxCtors a c).ctorNfields +
                  (ι.auxCtors a c).ctorNrecFields by omega))) =
              fun w : Var p.val =>
                (ι.auxCtors a c).fieldParams ps (w.castLE (show p.val ≤ ι.nparams by omega)) := by
            funext w
            have hidx : (w.castLE (show p.val ≤ ι.nparams + (ι.auxCtors a c).ctorNfields +
                (ι.auxCtors a c).ctorNrecFields by omega)) =
                ((w.castLE (show p.val ≤ ι.nparams by omega)).castAdd (ι.auxCtors a c).ctorNfields).castAdd
                  (ι.auxCtors a c).ctorNrecFields := by ext; rfl
            dsimp only [CtxCat.auxCtorFieldsHom]
            rw [hidx, Fin.append_left, Fin.append_left]
          change (Ctx.get ((p.castAdd _).castAdd _)
            (((E₂.get η).block.params ++ E₂.allFieldTele η Level.param .var (.inr a) c){ls})).subst _ = _
          rw [Ctx.get_subst _ _ ((p.castAdd _).castAdd _) p.val (by omega) rfl, hrestrict]
          simp [Inductive.paramType, Ctx.entry_append_left]
        rw [hgt]
        dsimp only [CtxCat.auxCtorFieldsHom]
        rw [Fin.append_left, Fin.append_left]
        exact pp p
      | right f =>
        let pos : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
          f.castAdd (ι.auxCtors a c).ctorNrecFields
        have hpos_idx : (Fin.natAdd ι.nparams f).castAdd (ι.auxCtors a c).ctorNrecFields =
            ⟨ι.nparams + pos.val, by dsimp [pos]; omega⟩ := by ext; simp [pos]
        have hgt := auxCtorSource_get_field_subst h a c pos
        rw [hpos_idx, hgt]
        have pv := (RawJudgment.var hR_f
          (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm))).toRawTyped
        have hval : (CtxCat.auxCtorFieldsHom h a c).subst ⟨ι.nparams + pos.val, by dsimp [pos]; omega⟩ =
            .var (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm)) := by
          rw [← hpos_idx]
          dsimp only [CtxCat.auxCtorFieldsHom]
          rw [Fin.append_left, Fin.append_right]
          simp [AuxCtorSig.fieldOrdinary, allFieldVar, pos]; rfl
        rwa [hval]
    | right f =>
      let pos : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
        Fin.natAdd (ι.auxCtors a c).ctorNfields f
      have hpos_idx : Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields) f =
          ⟨ι.nparams + pos.val, by dsimp [pos, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ := by
        ext; simp [pos]; omega
      have hgt := auxCtorSource_get_field_subst h a c pos
      rw [hpos_idx, hgt]
      have pv := (RawJudgment.var hR_f
        (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm))).toRawTyped
      have hval : (CtxCat.auxCtorFieldsHom h a c).subst
            ⟨ι.nparams + pos.val, by dsimp [pos, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ =
          .var (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm)) := by
        rw [← hpos_idx]
        dsimp only [CtxCat.auxCtorFieldsHom]
        rw [Fin.append_right]
        simp [AuxCtorSig.fieldRecursive, allFieldVar, pos]
        ext; dsimp [Fin.natAdd, Fin.cast]; omega
      rwa [hval]
  exact SemanticHom.ofImages (CtxCat.auxCtorSource h a c).as.wf psrc
    (CtxCat.auxCtorFieldsHom h a c) (fun v => (hterm v).term) (fun v => (hterm v).fixed)

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allFieldTelescopeProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (f : Fin (ι.allCtorNIhs s c))
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p)) :
    RawTeleProperties E₂ (CtxCat.allCtorFields h s c).as.ctx (allFieldTelescope h s c f) := by
  cases s with
  | inl s₀ =>
    exact (hsoundF.fieldTeleProperties hE₀ hI₀ hη s₀ c h pps).2.tele
      (sourceTelescope_wf h s₀ c f) (hsoundF.recursiveArgumentProperties hI₀ hη s₀ c h f)
  | inr a =>
    have hcomp := prefix_comp_sigs (pre₀ := pre₀)
    have psrc := hsoundF.auxCtorSourceProperties hE₀ hI₀ hη a c h
    have hhom := hsoundF.auxCtorFieldsHom_semantic hE₀ hI₀ hη a c h hR pps
    have hΔ_src : TeleWF E₂ (fun _ => True) (CtxCat.auxCtorSource h a c).as.ctx
        ((((E₂.get η).block.auxSorts a).ctors c).ihTele f |>.instSelf η){ls} :=
      (h.block.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls fun _ => trivial
    have pΔ_src : RawTeleProperties E₂ (CtxCat.auxCtorSource h a c).as.ctx
        ((((E₂.get η).block.auxSorts a).ctors c).ihTele f |>.instSelf η){ls} := by
      subst hη
      have hblock := block_eq_map (pre₀ := pre₀) rfl
      have hcore : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (stepInd I₀ ≫ pre₀).sigs →
          RawTeleProperties E₂ .nil
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}) →
          RawTeleProperties E₂
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls})
            ((((I'.auxSorts a).ctors c).ihTele f).instSelf (Head.here.map pre₀.sigs)){ls} := by
        rintro _ rfl psrc'
        have hΘ := (((hI₀.auxSorts a).ctors c).ihTele f).instLevel (Q := fun _ => True) ls
          fun _ => trivial
        have hctx : Ctx.map pre₀.sigs
            ((I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
              (E₀.snoc (.inductive I₀)).allFieldTele .here Level.param .var (.inr a) c){ls}) =
            ((I₀.map (stepInd I₀ ≫ pre₀).sigs).params ++
              E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls} := by
          rw [Ctx.map_instL, Ctx.map_append, ctx_map_comp_step, Env.allFieldTele_map]
          rfl
        have hih : ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
            (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
        have hres := hsoundF.teleProperties_of_ctx (hctx.symm ▸ psrc') hΘ
        rw [hctx, Ctx.map_instL, ← hih] at hres
        exact hres
      exact hcore (E₂.get (Head.here.map pre₀.sigs)).block hblock psrc
    exact hhom.tele hΔ_src pΔ_src

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allFieldIndexProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (f : Fin (ι.allCtorNIhs s c))
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (i : Fin (ι.allNindices (ι.allCtorIhTarget s c f))) :
    RawTyped (CtxCat.allCtorFieldTarget h s c f) (allFieldIndices h s c f i)
      (E₂.allIndexType η ls (ι.allCtorIhTarget s c f)
        (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
        (allFieldIndices h s c f) i) := by
  cases s with
  | inl s₀ =>
    have pargs := hsoundF.recursiveArgumentProperties hI₀ hη s₀ c h f
    have hg := (hsoundF.fieldTeleProperties hE₀ hI₀ hη s₀ c h pps).2.liftTele
      (sourceTelescope_wf h s₀ c f) pargs
    have pi := hsoundF.recursiveIndexProperties hI₀ hη s₀ c h f i
    have hp := hg.typed pi.toRawTyped
    simp only [Env.allIndexType_subst, RawCtx.Hom.liftTele, Expr.wkN_subst,
      Expr.subst_var, CtxCat.ctorFieldsHom, Fin.append_left] at hp
    exact hp
  | inr a =>
    subst hη
    have hblock := block_eq_map (pre₀ := pre₀) rfl
    have hcomp := prefix_comp_sigs (pre₀ := pre₀)
    have psrc := hsoundF.auxCtorSourceProperties hE₀ hI₀ rfl a c h
    have hhom := hsoundF.auxCtorFieldsHom_semantic hE₀ hI₀ rfl a c h hR pps
    have hΔ_src : TeleWF E₂ (fun _ => True) (CtxCat.auxCtorSource h a c).as.ctx
        ((((E₂.get (Head.here.map pre₀.sigs)).block.auxSorts a).ctors c).ihTele f |>.instSelf
          (Head.here.map pre₀.sigs)){ls} :=
      (h.block.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls fun _ => trivial
    have pΔ_src : RawTeleProperties E₂ (CtxCat.auxCtorSource h a c).as.ctx
        ((((E₂.get (Head.here.map pre₀.sigs)).block.auxSorts a).ctors c).ihTele f |>.instSelf
          (Head.here.map pre₀.sigs)){ls} := by
      have hcore : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (stepInd I₀ ≫ pre₀).sigs →
          RawTeleProperties E₂ .nil
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}) →
          RawTeleProperties E₂
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls})
            ((((I'.auxSorts a).ctors c).ihTele f).instSelf (Head.here.map pre₀.sigs)){ls} := by
        rintro _ rfl psrc'
        have hΘ := (((hI₀.auxSorts a).ctors c).ihTele f).instLevel (Q := fun _ => True) ls
          fun _ => trivial
        have hctx : Ctx.map pre₀.sigs
            ((I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
              (E₀.snoc (.inductive I₀)).allFieldTele .here Level.param .var (.inr a) c){ls}) =
            ((I₀.map (stepInd I₀ ≫ pre₀).sigs).params ++
              E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls} := by
          rw [Ctx.map_instL, Ctx.map_append, ctx_map_comp_step, Env.allFieldTele_map]
          rfl
        have hih : ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
            (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
        have hres := hsoundF.teleProperties_of_ctx (hctx.symm ▸ psrc') hΘ
        rw [hctx, Ctx.map_instL, ← hih] at hres
        exact hres
      exact hcore (E₂.get (Head.here.map pre₀.sigs)).block hblock psrc
    let Tsrc := CtxCat.extendTele (CtxCat.auxCtorSource h a c) _ hΔ_src
    have pTsrc : RawTeleProperties E₂ .nil Tsrc.as.ctx := psrc.append (by simpa using pΔ_src)
    have hsrc_idx : RawTyped Tsrc
        (((((E₂.get (Head.here.map pre₀.sigs)).block.auxSorts a).ctors c).ihIndices f i).instSelf
          (Head.here.map pre₀.sigs)){ls}
        (E₂.allIndexType (Head.here.map pre₀.sigs) ls ((ι.auxCtors a c).ihTarget f)
          (fun p => .var ⟨p.val, by dsimp [Tsrc, CtxCat.extendTele, CtxCat.auxCtorSource]; omega⟩)
          (fun j => (((((E₂.get (Head.here.map pre₀.sigs)).block.auxSorts a).ctors c).ihIndices f j).instSelf
            (Head.here.map pre₀.sigs)){ls}) i) := by
      have hcore : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (stepInd I₀ ≫ pre₀).sigs →
          ∀ (wf : E₂[((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}) ++
              ((((I'.auxSorts a).ctors c).ihTele f).instSelf (Head.here.map pre₀.sigs)){ls}] ⊢ ok),
          RawTeleProperties E₂ .nil
            (((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}) ++
              ((((I'.auxSorts a).ctors c).ihTele f).instSelf (Head.here.map pre₀.sigs)){ls}) →
          RawTyped ⟨_, wf⟩
            ((((I'.auxSorts a).ctors c).ihIndices f i).instSelf (Head.here.map pre₀.sigs)){ls}
            (E₂.allIndexType (Head.here.map pre₀.sigs) ls ((ι.auxCtors a c).ihTarget f)
              (fun p => .var ⟨p.val, by dsimp; omega⟩)
              (fun j => ((((I'.auxSorts a).ctors c).ihIndices f j).instSelf (Head.here.map pre₀.sigs)){ls}) i) := by
        rintro _ rfl wf pT
        have hd := (((hI₀.auxSorts a).ctors c).ihIndices f i).instLevel ls
        have hih : ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
            (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
        have hidx (j : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))) :
            ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihIndices f j).instSelf
              (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihIndices f j).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
        have hctx : Ctx.map pre₀.sigs
            (((I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
              (E₀.snoc (.inductive I₀)).allFieldTele .here Level.param .var (.inr a) c) ++
              ((I₀.auxSorts a).ctors c).ihTele f){ls}) =
            ((I₀.map (stepInd I₀ ≫ pre₀).sigs).params ++
              E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls} ++
            ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihTele f |>.instSelf
              (Head.here.map pre₀.sigs)){ls} := by
          rw [Ctx.instL_append, Ctx.map_append, Ctx.map_instL, Ctx.map_instL, Ctx.map_append,
            ctx_map_comp_step, Env.allFieldTele_map, ← hih]
          rfl
        have hj : RawTyped ⟨_, wf⟩
            ((((I₀.auxSorts a).ctors c).ihIndices f i){ls}.map pre₀.sigs)
            ((((E₀.snoc (.inductive I₀)).allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
              (fun p => .var ⟨p.val, by omega⟩) (((I₀.auxSorts a).ctors c).ihIndices f) i){ls}).map pre₀.sigs) := by
          revert wf pT
          rw [← hctx]
          intro wf pT
          exact (hsoundF hd wf pT).toRawTyped
        have hls : (Level.param : Fin ι.nlevels → Level ι.nlevels){ls} = ls := funext fun _ => rfl
        have hps_eq : (fun p : Fin ι.nparams => Expr.map pre₀.sigs
              ((fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
                Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
                  (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
                    (ι.auxCtors a c).ihArity f))){ls} p)) =
            fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ₂ ℓ _) :=
          funext fun _ => rfl
        have hjs_eq : (fun j : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)) =>
              Expr.map pre₀.sigs ((((I₀.auxSorts a).ctors c).ihIndices f){ls} j)) =
            fun j => ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihIndices f j |>.instSelf
              (Head.here.map pre₀.sigs)){ls} :=
          funext fun j => by
            change Expr.map pre₀.sigs ((((I₀.auxSorts a).ctors c).ihIndices f j){ls}) = _
            rw [Expr.map_instL, ← hidx]
        rw [Expr.map_instL, ← hidx, Env.allIndexType_instL, Env.allIndexType_map,
          hls, hps_eq, hjs_eq] at hj
        exact hj
      exact hcore (E₂.get (Head.here.map pre₀.sigs)).block hblock Tsrc.as.wf pTsrc
    have hp := (hhom.liftTele hΔ_src pΔ_src).typed hsrc_idx
    have hpsEq :
        (fun p : Fin ι.nparams =>
          Subst.liftN (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
            (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive)
            ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
          fun p => ((ι.auxCtors a c).fieldParams ps p).wkN ((ι.auxCtors a c).ihArity f) := by
      funext p
      rw [show (⟨p.val, by omega⟩ :
        Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
          (ι.auxCtors a c).ihArity f)) =
          ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
            ((ι.auxCtors a c).ihArity f) by ext; rfl,
        Subst.liftN_castAdd]
      simp
    simp only [Env.allIndexType_subst, RawCtx.Hom.liftTele, CtxCat.auxCtorFieldsHom,
      Expr.subst_var, hpsEq] at hp
    exact hp

include hsoundF hI₀ hη in
theorem RawSoundR.sourceIndexProperties
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : IndData Γ η ls ps) (i : Fin (ι.nindices s)) :
    RawTyped (CtxCat.ctorSource h s c) (((E₂.get η).block.ctors s c).targetIndices i){ls}
      ((E₂.get η).block.indexType ls s (fun p => .var (p.castAdd (ι.ctors s c).nfields))
        ((E₂.get η).block.ctors s c).targetIndices{ls} i) := by
  have hblock := block_eq_map hη
  have hi := ((hI₀.ctors s c).targetIndices i).instLevel ls
  rw [Inductive.indexType_instL] at hi
  have hord : E₀[(I₀.params ++ (I₀.ctors s c).ordinaryTele){ls}] ⊢ ok := by
    rw [Ctx.instL_append]
    exact (((hI₀.ctors s c).ordinaryTeleAux _ le_rfl).instLevel (Q := fun _ => True) ls
      fun _ => trivial).appendCtxWF
        (by simpa [Ctx.instL] using (hI₀.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil)
  convert (RawSound.properties hsoundF.pred hord hi).toRawTyped using 1 <;>
    simp [CtxCat.ctorSource, hblock, Inductive.map, Ctor.map]
  rfl

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allAppliedMajorProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (f : Fin (ι.allCtorNIhs s c)) :
    RawTyped (CtxCat.allCtorFieldTarget h s c f) (allAppliedMajor h s c f)
      ((E₂.get η).block.sortType η (ι.allCtorIhTarget s c f) ls
        (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
        (allFieldIndices h s c f)) := by
  have pΔ := hsoundF.allFieldTelescopeProperties hE₀ hI₀ hη s c h hR f pps
  have pp (p : Fin ι.nparams) :
      RawTyped (CtxCat.allCtorFieldTarget h s c f)
        ((allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
        ((E₂.get η).block.paramType ls
          (fun q => (allFieldParams s c ps q).wkN (ι.allCtorIhArity s c f)) p) := by
    have q := (SemanticHom.allCtorFieldTarget h s c f).typed (pps p)
    rw [Inductive.paramType_subst, allCtorFieldTargetHom_params, CtxCat.allCtorFieldTargetHom_param] at q
    exact q
  have hbody := h.block.sortType_congr (ι.allCtorIhTarget s c f)
    (fun p => (pp p).typed) (allIndexTyping h s c f)
  have pbody := sortType_properties hsoundF hE₀ hI₀ hη h.block pp (allIndexTyping h s c f)
  cases s with
  | inl s₀ =>
    have pv := RawJudgment.var (Γ₁ := CtxCat.ctorFields h s₀ c)
      (hR.append (by simpa using (hsoundF.fieldTeleProperties hE₀ hI₀ hη s₀ c h pps).1))
      (fieldVar h s₀ c (Fin.natAdd (ι.ctors s₀ c).nfields f))
    rw [CtxCat.ctorFields_get_recursive, Ctor.recursiveFieldExpr_eq, fieldVar_natAdd] at pv
    exact pv.toRawTyped.applyBound (fieldTelescope_wf h s₀ c f) pΔ hbody pbody
  | inr a =>
    have pft := hsoundF.allFieldTeleProperties hE₀ hI₀ hη (.inr a) c h pps
    let pos := (ι.auxCtors a c).ihFieldPos f
    have pv := RawJudgment.var (Γ₁ := CtxCat.allCtorFields h (.inr a) c)
      (hR.append (by simpa using pft)) (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm))
    have hvar_eq : (Expr.var (allFieldVar h (.inr a) c (pos.cast (allCtorHead_arity E₂ η (.inr a) c).symm)) :
          Expr ζ₂ ℓ (CtxCat.allCtorFields h (.inr a) c).as.len) =
        Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive pos := by
      cases pos using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        simp [AuxCtorSig.fieldOrdinary, allFieldVar]
        rfl
      | right j =>
        rw [Fin.append_right]
        simp [AuxCtorSig.fieldRecursive, allFieldVar]
        ext; dsimp [Fin.natAdd, Fin.cast]; omega
    have hhom := hsoundF.auxCtorFieldsHom_semantic hE₀ hI₀ hη a c h hR pps
    have psrc := hsoundF.auxCtorSourceProperties hE₀ hI₀ hη a c h
    have hconv_src :
        let ac := ((E₂.get η).block.auxSorts a).ctors c
        let lhs := Ctx.get ⟨ι.nparams + pos.val,
            by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
          (CtxCat.auxCtorSource h a c).as.ctx
        let rhs := Ctx.pi ((E₂.get η).block.sortType η ((ι.auxCtors a c).ihTarget f) ls
            (fun p => .var ⟨p.val, by omega⟩)
            (fun i => ((ac.ihIndices f i).instSelf η){ls}))
          ((ac.ihTele f).instSelf η){ls}
        RawInterpretationProperties (CtxCat.auxCtorSource h a c) lhs ∧
        RawInterpretationProperties (CtxCat.auxCtorSource h a c) rhs ∧
        HasEquality (CtxCat.auxCtorSource h a c) lhs rhs := by
      subst hη
      have hblock := block_eq_map (pre₀ := pre₀) rfl
      have hcomp := prefix_comp_sigs (pre₀ := pre₀)
      have hcore : ∀ (I' : Inductive ζ₂ ι), I' = I₀.map (stepInd I₀ ≫ pre₀).sigs →
          ∀ (wf : E₂[(I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}] ⊢ ok),
          RawTeleProperties E₂ .nil
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls}) →
          let ac := (I'.auxSorts a).ctors c
          let lhs := Ctx.get ⟨ι.nparams + pos.val,
              by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
            ((I'.params ++ E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls})
          let rhs := Ctx.pi (I'.sortType (Head.here.map pre₀.sigs) ((ι.auxCtors a c).ihTarget f) ls
              (fun p => .var ⟨p.val, by omega⟩)
              (fun i => ((ac.ihIndices f i).instSelf (Head.here.map pre₀.sigs)){ls}))
            ((ac.ihTele f).instSelf (Head.here.map pre₀.sigs)){ls}
          RawInterpretationProperties ⟨_, wf⟩ lhs ∧
          RawInterpretationProperties ⟨_, wf⟩ rhs ∧
          HasEquality ⟨_, wf⟩ lhs rhs := by
        rintro _ rfl wf psrc'
        have hte := (((hI₀.auxSorts a).ctors c).ihConv f).instLevel ls
        have hctx : Ctx.map pre₀.sigs
            ((I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
              (E₀.snoc (.inductive I₀)).allFieldTele .here Level.param .var (.inr a) c){ls}) =
            ((I₀.map (stepInd I₀ ≫ pre₀).sigs).params ++
              E₂.allFieldTele (Head.here.map pre₀.sigs) Level.param .var (.inr a) c){ls} := by
          rw [Ctx.map_instL, Ctx.map_append, ctx_map_comp_step, Env.allFieldTele_map]
          rfl
        have hih : ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihTele f).instSelf
            (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihTele f).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Ctx.instSelf_prefix_liftSelf pre₀.sigs _
        have hidx (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))) :
            ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihIndices f i).instSelf
              (Head.here.map pre₀.sigs) = (((I₀.auxSorts a).ctors c).ihIndices f i).map pre₀.sigs := by
          dsimp [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [← hcomp]
          exact Expr.instSelf_prefix_liftSelf pre₀.sigs _
        have hblk' : (I₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).map pre₀.sigs =
            I₀.map (stepInd I₀ ≫ pre₀).sigs := by
          rw [Inductive.map_comp]
          change Inductive.map ((Sigs.Prefix.step (sig := .inductive ι) .refl).trans pre₀.sigs) I₀ = _
          rw [hcomp]
        have hres :
            let lhs₀ := Expr.map pre₀.sigs ((Ctx.get ⟨ι.nparams + pos.val,
                by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
              (I₀.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
                (E₀.snoc (.inductive I₀)).allFieldTele .here Level.param .var (.inr a) c)){ls})
            let rhs₀ := Expr.map pre₀.sigs ((Ctx.pi (((E₀.snoc (.inductive I₀)).get .here).block.sortType .here
                ((ι.auxCtors a c).ihTarget f) Level.param
                (fun p => .var ⟨p.val, by omega⟩) (((I₀.auxSorts a).ctors c).ihIndices f))
              (((I₀.auxSorts a).ctors c).ihTele f)){ls})
            RawInterpretationProperties ⟨_, wf⟩ lhs₀ ∧
            RawInterpretationProperties ⟨_, wf⟩ rhs₀ ∧
            HasEquality ⟨_, wf⟩ lhs₀ rhs₀ := by
          revert wf psrc'
          rw [← hctx]
          intro wf psrc'
          exact hsoundF.typeEq hte wf psrc'
        have hls : (Level.param : Fin ι.nlevels → Level ι.nlevels){ls} = ls := funext fun _ => rfl
        have hvar_ls : (fun p : Fin ι.nparams => Expr.map pre₀.sigs
              ((fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
                Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
                  (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
                    (ι.auxCtors a c).ihArity f))){ls} p)) =
            fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
              Expr ζ₂ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
                (ι.auxCtors a c).ihArity f)) :=
          funext fun _ => rfl
        have hjs_ls : (fun i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)) =>
              Expr.map pre₀.sigs ((((I₀.auxSorts a).ctors c).ihIndices f){ls} i)) =
            fun i => ((((I₀.map (stepInd I₀ ≫ pre₀).sigs).auxSorts a).ctors c).ihIndices f i |>.instSelf
              (Head.here.map pre₀.sigs)){ls} :=
          funext fun i => by
            change Expr.map pre₀.sigs ((((I₀.auxSorts a).ctors c).ihIndices f i){ls}) = _
            rw [Expr.map_instL, ← hidx]
        have hget_here : ((E₀.snoc (.inductive I₀)).get .here).block =
            I₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := rfl
        dsimp only at hres
        rw [Ctx.get_instL, ← Ctx.get_map, hctx,
          Ctx.pi_instL, Ctx.map_pi, Ctx.map_instL, Inductive.sortType_instL,
          Inductive.sortType_map, hget_here, hblk', ← hih,
          hls, hvar_ls, hjs_ls] at hres
        exact hres
      exact hcore (E₂.get (Head.here.map pre₀.sigs)).block hblock (CtxCat.auxCtorSource h a c).as.wf psrc
    have heq_sub := hhom.equal hconv_src.1.subst hconv_src.2.1.subst hconv_src.2.2
    have hconv_ty := ((h.block.auxCtor_ihConv_raw a c f).instLevel ls).substitution
      (CtxCat.auxCtorFieldsHom h a c).typed
    have hpsEq :
        (fun p : Fin ι.nparams =>
          Subst.liftN (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
            (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive)
            ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
          fun p => ((ι.auxCtors a c).fieldParams ps p).wkN ((ι.auxCtors a c).ihArity f) := by
      funext p
      rw [show (⟨p.val, by omega⟩ :
        Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
          (ι.auxCtors a c).ihArity f)) =
          ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
            ((ι.auxCtors a c).ihArity f) by ext; rfl,
        Subst.liftN_castAdd]
      simp
    have hlhs_eq := auxCtorSource_get_field_subst h a c pos
    have hrhs_eq :
        (Ctx.pi ((E₂.get η).block.sortType η ((ι.auxCtors a c).ihTarget f) ls
            (fun p => .var ⟨p.val, by omega⟩)
            (fun i => ((((E₂.get η).block.auxSorts a).ctors c).ihIndices f i |>.instSelf η){ls}))
          ((((E₂.get η).block.auxSorts a).ctors c).ihTele f |>.instSelf η){ls}).subst
          (CtxCat.auxCtorFieldsHom h a c).subst =
        Ctx.pi ((E₂.get η).block.sortType η (ι.allCtorIhTarget (.inr a) c f) ls
            (fun p => (allFieldParams (.inr a) c ps p).wkN (ι.allCtorIhArity (.inr a) c f))
            (allFieldIndices h (.inr a) c f))
          (allFieldTelescope h (.inr a) c f) := by
      dsimp only [allFieldTelescope, allFieldIndices, allFieldParams,
        IndSig.allCtorIhTarget, IndSig.allCtorIhArity, CtxCat.auxCtorFieldsHom]
      unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
      simp [hpsEq, AuxCtorSig.fieldParams, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
    rw [hlhs_eq, hrhs_eq] at heq_sub
    have hls_eq : (Level.param : Fin ι.nlevels → Level ι.nlevels){ls} = ls := funext fun _ => rfl
    have hvar_eq' : (InstLevel.inst ls (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
            Expr ζ₂ ι.nlevels
              (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
                (ι.auxCtors a c).ihArity f)))) =
        fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
          Expr ζ₂ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f)) :=
      funext fun _ => rfl
    have hjs_eq' : (InstLevel.inst ls (fun i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)) =>
            Expr.instSelf η ((((E₂.get η).block.auxSorts a).ctors c).ihIndices f i))) =
        fun i => (Expr.instSelf η ((((E₂.get η).block.auxSorts a).ctors c).ihIndices f i)){ls} :=
      funext fun _ => rfl
    rw [Ctx.get_instL, Ctx.pi_instL, Inductive.sortType_instL, hls_eq, hvar_eq', hjs_eq',
      hlhs_eq, hrhs_eq] at hconv_ty
    have pv' : RawTyped (CtxCat.allCtorFields h (.inr a) c)
        (Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive pos)
        (Ctx.pi ((E₂.get η).block.sortType η (ι.allCtorIhTarget (.inr a) c f) ls
            (fun p => (allFieldParams (.inr a) c ps p).wkN (ι.allCtorIhArity (.inr a) c f))
            (allFieldIndices h (.inr a) c f))
          (allFieldTelescope h (.inr a) c f)) := by
      rw [← hvar_eq]
      exact ⟨hconv_ty.conv pv.toRawTyped.typed,
        .pi _ (allFieldTelescope_wf h (.inr a) c f) pΔ _ hbody pbody,
        pv.toRawTyped.term,
        pv.toRawTyped.fixed.convert hconv_ty heq_sub⟩
    exact pv'.applyBound (allFieldTelescope_wf h (.inr a) c f) pΔ hbody pbody

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allRecursiveMotiveResult
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ (ms t) (E₂.allMotiveType η ls ps l t))
    (f : Fin (ι.allCtorNIhs s c)) :
    RawTyped (CtxCat.allCtorFieldTarget h s c f)
      (Inductive.motiveResult
        ((ms (ι.allCtorIhTarget s c f)).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
        (allFieldIndices h s c f) (allAppliedMajor h s c f)) (.sort l) := by
  have pp (p) := (SemanticHom.allCtorFieldTarget h s c f).typed (pps p)
  have pm := (SemanticHom.allCtorFieldTarget h s c f).typed (pms (ι.allCtorIhTarget s c f))
  simp only [Inductive.paramType_subst] at pp
  simp only [Env.allMotiveType_subst] at pm
  have pi := hsoundF.allFieldIndexProperties hE₀ hI₀ hη s c h hR f pps
  have pmaj := hsoundF.allAppliedMajorProperties hE₀ hI₀ hη s c h hR pps f
  rw [← allCtorFieldTargetHom_params h s c f] at pi pmaj
  exact RawTyped.motiveResult h.block (fun p => (pp p).typed) (fun i => (pi i).typed)
    pmaj.typed pm.typed
    (hsoundF.allMotiveTeleProperties hE₀ hI₀ hη h.block pp _)
    pm.term pm.fixed (fun i => (pi i).term) (fun i => (pi i).fixed) pmaj.term pmaj.fixed

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allFieldTargetArgProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ (ms t) (E₂.allMotiveType η ls ps l t))
    (pmins : ∀ t c₁, RawTyped Γ (mins t c₁) (E₂.allCaseFnType η ls ps ms t c₁))
    (f : Fin (ι.allCtorNIhs s c)) :
    let σ := Inductive.recrSubst
      (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
      (fun t => (ms t).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
      (fun t c₁ => (mins t c₁).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
      (allFieldIndices h s c f) (allAppliedMajor h s c f)
    ∀ v, RawTyped (CtxCat.allCtorFieldTarget h s c f) (σ v)
      ((Ctx.get v (E₂.allRecrTele η (ι.allCtorIhTarget s c f) ls l)).subst σ) :=
  Env.forall_recrSubst (motive := fun _ _ e t => RawTyped _ e t)
    (fun p => by simpa [allCtorFieldTargetHom_params,
      CtxCat.allCtorFieldTargetHom_param, allFieldParams] using
        (SemanticHom.allCtorFieldTarget h s c f).typed (pps p))
    (fun t => by simpa [allCtorFieldTargetHom_params] using
      (SemanticHom.allCtorFieldTarget h s c f).typed (pms t))
    (fun t c₁ => by simpa [allCtorFieldTargetHom_params] using
      (SemanticHom.allCtorFieldTarget h s c f).typed (pmins t c₁))
    (hsoundF.allFieldIndexProperties hE₀ hI₀ hη s c h hR f pps)
    (hsoundF.allAppliedMajorProperties hE₀ hI₀ hη s c h hR pps f)

include hsoundF hE₀ hI₀ hη in
theorem RawSoundR.allCaseTeleProperties
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ (ms t) (E₂.allMotiveType η ls ps l t)) :
    RawTeleProperties E₂ Γ.as.ctx (E₂.allCaseTele η ls ps ms s c) := by
  have pih (f : Fin (ι.allCtorNIhs s c)) :
      RawInterpretationProperties (CtxCat.allCtorFields h s c) (genericIHType h ms s c f) := by
    have pm := hsoundF.allRecursiveMotiveResult hE₀ hI₀ hη s c h hR pps pms f
    have hp := RawInterpretationProperties.pi (allFieldTelescope h s c f)
      (allFieldTelescope_wf h s c f)
      (hsoundF.allFieldTelescopeProperties hE₀ hI₀ hη s c h hR f pps)
      _ pm.typed pm.term
    rw [genericIHType_eq_pi]
    exact hp
  refine (hsoundF.allFieldTeleProperties hE₀ hI₀ hη s c h pps).append ?_
  cases s with
  | inl s₀ =>
    exact RawTeleProperties.ofTypes
      (h.block.allIhTele (.inl s₀) c Γ.as.wf h.param fun t => (pms t).typed) pih
  | inr a =>
    exact RawTeleProperties.ofTypes
      (h.block.allIhTele (.inr a) c Γ.as.wf h.param fun t => (pms t).typed) pih

end SoundBlock

end Metalean
