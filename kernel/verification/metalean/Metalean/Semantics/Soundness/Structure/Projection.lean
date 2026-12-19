/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.TypeTheory.Syntactic.Section
public import Metalean.Typing.Structure
public import Metalean.Semantics.Soundness.Recursor.Typing
public import Metalean.Semantics.Soundness.Structure.Case

@[expose] public section

namespace Metalean.CoherentShape

open CategoryTheory Presheaf CodeAssignment IndSig

variable {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂} {ℓ : Nat}
  {ι : IndSig} {I₀ : Inductive ζ₀ ι} {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {η : Head ζ₂ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {Γ₁ Γ₂ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ₁.as.len}
  {ms : ι.SortIdx → Expr ζ₂ ℓ Γ₁.as.len}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ ℓ Γ₁.as.len}
  {maj : Expr ζ₂ ℓ Γ₁.as.len} {h : RecData Γ₁ η ls l ps ms mins}

theorem rawApps_append_no_recursive {k : Nat}
    (hs : (E₂.get η).block.IsStructure s c) (F : RawValue Γ₁)
    (ns : Fin k → Tm_ Γ₁) (args : Fin k → RawValue Γ₁)
    (ns' : Fin (ι.ctors s c).nrecFields → Tm_ Γ₁)
    (args' : Fin (ι.ctors s c).nrecFields → RawValue Γ₁) :
    rawApps F (Fin.append ns ns') (Fin.append args args') = rawApps F ns args := by
  revert ns' args'
  rw [Fin.eq_zero_of_isEmpty (hs.no_recursive s c)]
  intro ns' args'
  rw [rawApps_append, rawApps_zero]

theorem RecTyping.structure_projection (hs : (E₂.get η).block.IsStructure s c)
    (hB : InductiveWF E₂ η)
    (hps : ∀ p, E₂[Γ₁.as.ctx] ⊢ ps p : (E₂.get η).block.paramType ls ps p)
    (hmaj : E₂[Γ₁.as.ctx] ⊢ maj : .ind η s ls ps hs.indices)
    (f : Fin (ι.ctors s c).nfields) :
    RecTyping Γ₁ η (.inl s) ls ((((E₂.get η).block.ctors s c).ordinary f).level{ls})
      ps (hs.projectionMotives η ls ps f maj)
      (hs.projectionCases η ls ps f maj (hs.projectionMotives η ls ps f maj)) hs.indices maj := by
  have hp := hs.projection_spec hB Γ₁.as.wf hps hmaj f
  exact {
    block := hB
    allowed := hs.recAllowed_field ls f
    param := hps
    motive := hp.motive
    case := hp.case
    index := hs.no_indices.elim
    major := hmaj }

theorem rawRecCase_of_structural (hs : (E₂.get η).block.IsStructure s c)
    (minValue : (d : Fin (ι.nctors s)) → RawFamily Γ₁)
    (ih : (d : Fin (ι.nctors s)) → Fin (ι.ctors s d).nrecFields → RawFamily Γ₁)
    (σ₁ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂)
    (majorName : Tm_ Γ₂) (X : RawValue Γ₂)
    (sect : CtorSection h (.inl s) c σ₁) (hp : sect.ProjectsFrom hs majorName) :
    rawRecCase (s := .inl s) h minValue ih σ₁ ρ majorName X =
      rawApps ((minValue c).app _ σ₁.op ρ) sect.names fun i => RawValue.proj ⟨η, s, c⟩ i X := by
  ext Γ₃ σ₂ y
  constructor
  · rintro (hy | ⟨d, sect', fields, hobs, hy⟩)
    · exact (ΩLower.app _ σ₂).lower hy (ΩLower.bottom _ σ₂)
    · have hd : d = c := hs.ctor_unique d
      subst d
      have hfields : ∀ i, ((fields i) ∈ (RawValue.proj ⟨η, s, c⟩ i X).app σ₂) := by
        rcases hobs with ⟨hns, _⟩ | ⟨_, _, hf⟩
        · exact (hns hs).elim
        · exact hf
      have hn : sect'.names = fun i => (Tm E₂ ℓ).map σ₂.op (sect.names i) := by
        rcases hobs with ⟨hns, _⟩ | ⟨_, hp', _⟩
        · exact (hns hs).elim
        · simpa using congrArg CtorSection.names (CtorSection.eq_of_projectsFrom sect' (sect.pullback σ₂) hp' (hp.pullback σ₂))
      rw [caseArgs, rawApps_append_no_recursive hs, hn] at hy
      rw [← ΩLower.presheaf_map_mem_id, pullback_rawApps, RawFamily.app_pullback]
      exact rawApps_mono (fun _ _ h => h) _ (fun i =>
        ΩLower.principal_le_iff.mpr ((ΩLower.presheaf_map_mem_id _ σ₂ _).mpr (hfields i)))
        (𝟙 Γ₃) y hy
  · intro hy
    have ⟨fields, hf, hy⟩ := exists_shapes_of_mem_rawApps ((minValue c).app _ σ₁.op ρ) σ₂ sect.names
      (fun i => RawValue.proj ⟨η, s, c⟩ i X) y hy
    rw [RawFamily.app_pullback] at hy
    refine Or.inr ⟨c, sect.pullback σ₂, fields, Or.inr ⟨hs, hp.pullback σ₂, hf⟩, ?_⟩
    rw [caseArgs, rawApps_append_no_recursive hs]
    simpa using hy

theorem RawSoundR.recr_structural
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hs : (E₂.get η).block.IsStructure s c)
    (h : RecTyping Γ₁ η (.inl s) ls l ps ms mins hs.indices maj) (hrel : l.rel = true)
    (hcarrier : Level.rel ((E₂.get η).block.level{ls}) = true)
    (pargs : ∀ v, RawInterpretationProperties Γ₁ (Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj v))
    (fargs : ∀ v, HasFixedness Γ₁ (Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj v)
      ((Ctx.get v (E₂.allRecrTele η (.inl s) ls l)).subst (Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj)))
    (σ : Γ₂ ⟶ Γ₁) (ρ : RawValuation Γ₂) (hρ : SourceAdmissible σ ρ) :
    (rawInterpret (piLimit E₂ ℓ) Γ₁ (.recr η (.inl s) ls l ps ms mins hs.indices maj)).app _ σ.op ρ =
      (piLimit E₂ ℓ).rawExtend
        ((rawInterpret (piLimit E₂ ℓ) Γ₁ (Inductive.motiveResult (ms (.inl s)) hs.indices maj)).app _ σ.op ρ)
        ((Tm E₂ ℓ).map σ.op (Tm.label Γ₁.as h.typed))
        (rawApps ((rawInterpret (piLimit E₂ ℓ) Γ₁ (mins (.inl s) c)).app _ σ.op ρ)
          (Fin.append (fun f => (Tm E₂ ℓ).map σ.op (Tm.label Γ₁.as
              (hs.projTerm_hasType h.block f Γ₁.as.wf h.param h.major)))
            (hs.no_recursive s c).elim)
          fun i => RawValue.proj ⟨η, s, c⟩ i ((rawInterpret (piLimit E₂ ℓ) Γ₁ maj).app _ σ.op ρ)) := by
  let hd := h.toRecDecl
  let gen := RecTyping.generic hd (.inl s)
  have hA := hs.indType gen.param
  have hvar : E₂[(CtxCat.recr hd (.inl s)).as.ctx] ⊢ .var (RecrBinder.major (s := .inl s)).resolve :
      .ind η s ls (fun p => .var (RecrBinder.param p).resolve) hs.indices := by
    have hm := gen.major
    rwa [show (fun i => (Expr.var (RecrBinder.index (s := .inl s) i).resolve :
      Expr ζ₂ ℓ (CtxCat.recr hd (.inl s)).as.len)) = hs.indices from funext hs.no_indices.elim] at hm
  let msect : Raw.ContextSection hA (σ ≫ RawCtx.toCtx.map h.recrHom)
      ((Tm E₂ ℓ).map (σ ≫ RawCtx.toCtx.map h.recrHom).op
        (Tm.label (CtxCat.recr hd (.inl s)).as hvar)) :=
    (Raw.ContextSection.ofTerm hA hvar).pullbackId (σ ≫ RawCtx.toCtx.map h.recrHom)
  let sect := CtorSection.ofMajor (h := gen.toRecData) (s := .inl s) (c := c) hs msect
  have hp : sect.ProjectsFrom hs _ := ⟨msect, rfl⟩
  rw [hsoundF.recr_value hE₀ hI₀ hη h pargs fargs hrel σ ρ hρ]
  congr 1
  unfold recursorPayload
  rw [RawActionFamily.apply_app, rawRecCaseFamily_value]
  simp only [recoverMajor, hcarrier, ite_true]
  rw [← Tm.label_eq_var hvar rfl, rawRecCase_of_structural hs _ _ _ _ _ _ sect hp]
  congr 1
  · change (RawValuation.pushFin (fun _ => ⊥) fun v =>
      (rawInterpret (piLimit E₂ ℓ) Γ₁ (Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj v)).app _ σ.op ρ)
        (Var.db (RecrBinder.case (s := .inl s) (.inl s) c).resolve) = _
    rw [RawValuation.pushFin_variable, Inductive.recrSubst_case]
  · funext i
    dsimp only [allCtorHead, CtorHead.arity, CtorHead.sig] at i
    cases i using Fin.addCases with
    | left f =>
      change sect.names (Fin.castAdd (ι.ctors s c).nrecFields f) =
        Fin.append (fun f => (Tm E₂ ℓ).map σ.op (Tm.label Γ₁.as
            (hs.projTerm_hasType h.block f Γ₁.as.wf h.param h.major)))
          (hs.no_recursive s c).elim (Fin.castAdd (ι.ctors s c).nrecFields f)
      rw [Fin.append_left, sect.proj_name hs hvar hp f, op_comp, Functor.map_comp_apply, Tm.map_label]
      refine congrArg _ (Quotient.sound ⟨?_, ?_⟩) <;> dsimp only [Tm.Repr.ty, Tm.Repr.val]
      · rw [Inductive.IsStructure.projType_subst]
        simp only [RecTyping.recrHom, Expr.subst_var]
        rw [show (fun p => Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj
            (RecrBinder.param (s := .inl s) p).resolve) = ps from
            funext (Inductive.recrSubst_param (s := .inl s) ps ms mins hs.indices maj),
          Inductive.recrSubst_major]
        exact IsType.typeEq (hs.projTerm_hasType h.block f Γ₁.as.wf h.param h.major).regular
      · rw [Inductive.IsStructure.projType_subst, Inductive.IsStructure.projTerm_subst]
        simp only [RecTyping.recrHom, Expr.subst_var]
        rw [show (fun p => Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj
            (RecrBinder.param (s := .inl s) p).resolve) = ps from
            funext (Inductive.recrSubst_param (s := .inl s) ps ms mins hs.indices maj),
          Inductive.recrSubst_major]
        exact hs.projTerm_hasType h.block f Γ₁.as.wf h.param h.major
    | right f => exact (hs.no_recursive s c).elim f
  · funext i
    change RawValue.proj ⟨η, s, c⟩ i ((RawValuation.pushFin (fun _ => ⊥) fun v =>
      (rawInterpret (piLimit E₂ ℓ) Γ₁ (Inductive.recrSubst (s := .inl s) ps ms mins hs.indices maj v)).app _ σ.op ρ)
        (Var.db (RecrBinder.major (s := .inl s)).resolve)) = _
    rw [RawValuation.pushFin_variable, Inductive.recrSubst_major]

end Metalean.CoherentShape
