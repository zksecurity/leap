/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Soundness.Recursor.Fields
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CoherentShape CategoryTheory

variable {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂} {ℓ : Nat}
  {ι : IndSig} {I₀ : Inductive ζ₀ ι} {η : Head ζ₂ (.inductive ι)}
  {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {Γ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ.as.len}
  {ms : ι.SortIdx → Expr ζ₂ ℓ Γ.as.len}

theorem RawSoundR.allCaseTypeProperties
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (h : IndData Γ η ls ps)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pms : ∀ t, RawTyped Γ (ms t) (E₂.allMotiveType η ls ps l t))
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (wf : E₂[Γ.as.ctx ++ E₂.allCaseTele η ls ps ms s c] ⊢ ok) :
    RawInterpretationProperties
      (⟨Γ.as.ctx ++ E₂.allCaseTele η ls ps ms s c, wf⟩ : CtxCat E₂ ℓ)
      (E₂.allCaseType η ls ps ms s c) := by
  let T := CtxCat.allCtorFields h s c
  have pp (p) := (pps p).allCtorFields h s c
  have pm := (pms s).allCtorFields h s c
  simp only [Inductive.paramType_wkN] at pp
  simp only [Env.allMotiveType_wkN] at pm
  have pΔ := hsoundF.allMotiveTeleProperties hE₀ hI₀ hη h.block pp s
  have hΔ := h.block.allIhTele s c Γ.as.wf h.param fun t => (pms t).typed
  cases s with
  | inl s₀ =>
    let inst := CtorInstance.generic h s₀ c
    have pi i := (hsoundF.fieldTeleProperties hE₀ hI₀ hη s₀ c h pps).2.typed
      (hsoundF.sourceIndexProperties hI₀ hη s₀ c h i)
    simp only [Inductive.indexType_subst, Expr.subst_var, CtxCat.ctorFieldsHom, Fin.append_left] at pi
    simp only [← Ctor.targetIndex.eq_def] at pi
    have hindex (i : Fin (ι.nindices s₀)) :
        E₂[(CtxCat.allCtorFields h (.inl s₀) c).as.ctx] ⊢
          ((E₂.get η).block.ctors s₀ c).targetIndex ls ((ι.ctors s₀ c).fieldParams ps)
            (ι.ctors s₀ c).fieldOrdinary i :
          E₂.allIndexType η ls (.inl s₀)
            (fun p => ((ps p).wkN (ι.ctors s₀ c).nfields).wkN (ι.ctors s₀ c).nrecFields)
            (((E₂.get η).block.ctors s₀ c).targetIndex ls ((ι.ctors s₀ c).fieldParams ps)
              (ι.ctors s₀ c).fieldOrdinary) i :=
      (pi i).typed
    have hmajor := Defeq.ctorDF (fun p => (pp p).typed) inst.typed.ordinary inst.typed.recursive
      (h.block.ordinaryFieldExpr s₀ c · (fun p => (pp p).typed) inst.typed.ordinary)
      (fun f => (h.block.recursiveFieldExpr s₀ c f T.as.wf (fun p => (pp p).typed)
        inst.typed.ordinary).choose_spec)
      (.indDF (fun p => (pp p).typed) hindex)
    have pc := RawInterpretationProperties.ctor inst.typed
      (fun f => by
        simpa [inst, CtorInstance.generic, CtorSig.fieldOrdinary] using
          RawInterpretationProperties.var (CtxCat.ctorFields h s₀ c)
            ((Fin.natAdd Γ.as.len f).castAdd (ι.ctors s₀ c).nrecFields))
      fun f => RawInterpretationProperties.var (CtxCat.ctorFields h s₀ c) _
    have pr := RawInterpretationProperties.motiveResult (s := .inl s₀) h.block
      (fun p => (pp p).typed) hindex hmajor pm.typed pΔ pm.term pm.fixed
      (fun i => (pi i).term) (fun i => (pi i).fixed) pc
    let Δ := ((E₂.get η).block.ctors s₀ c).ihTele η ls ps ms
    convert pr.wkN Δ hΔ using 1 <;>
      simp only [Δ, CtxCat.allCtorFields, CtxCat.extendTele, Env.allCaseTele, Env.allFieldTele,
        Env.allIhTele, Tele.append_assoc]
    symm
    rw [Expr.wkN_eq_subst, Inductive.motiveResult_subst]
    simp only [Ctor.targetIndex_subst, Expr.subst_ctor, ← Expr.wkN_eq_subst]
    rfl
  | inr a =>
    let inst := AuxCtorInstance.generic h a c
    have paux (q) := hsoundF.auxParamsProperties hI₀ hη h.block pp a q
    obtain ⟨ζ_a, E_a, I_a, pre_a, hhead_eq, _, hI_a, hsoundF_a, hsound_a⟩ :=
      hsoundF.auxContainer hE₀ hη a
    let step_a : E_a.as ⟶ (E_a.snoc (.inductive I_a)).as := Env.Prefix.step Env.Prefix.refl
    have hblock_a : (E₂.get ((E₂.get η).block.auxSorts a).head).block =
        I_a.map (step_a ≫ pre_a).sigs := by
      rw [hhead_eq, Env.get_block_eq_map pre_a]; rfl
    have pft := hsoundF.allFieldTeleProperties hE₀ hI₀ hη (.inr a) c h pps
    let aux := (E₂.get η).block.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    have hord_var (f : Fin (aux.containerSig.ctors aux.sort c').nfields) :
        RawTyped T ((ι.auxCtors a c).fieldOrdinary (f.cast (aux.ctorArity_eq c).1))
          (((E₂.get aux.head).block.ctors aux.sort c').ordinaryFieldExpr
            ((E₂.get η).block.auxLevels a ls)
            ((E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
            (fun g => (ι.auxCtors a c).fieldOrdinary (g.cast (aux.ctorArity_eq c).1)) f) := by
      have pord := (RawJudgment.var (Γ₁ := T) (hR.append (by simpa using pft))
        (allFieldVar h (.inr a) c
          ((f.cast (aux.ctorArity_eq c).1).castAdd (ι.auxCtors a c).ctorNrecFields
            |>.cast (allCtorHead_arity E₂ η (.inr a) c).symm))).toRawTyped
      have hty := h.block.auxFieldOrdinary a c (f.cast (aux.ctorArity_eq c).1) h.param
      have hvar_eq : (Expr.var (allFieldVar h (.inr a) c
          (((f.cast (aux.ctorArity_eq c).1).castAdd (ι.auxCtors a c).ctorNrecFields).cast
            (allCtorHead_arity E₂ η (.inr a) c).symm)) : Expr ζ₂ ℓ T.as.len) =
          (ι.auxCtors a c).fieldOrdinary (f.cast (aux.ctorArity_eq c).1) := by
        simp [AuxCtorSig.fieldOrdinary, allFieldVar]; rfl
      have hgt : Ctx.get (allFieldVar h (.inr a) c
          (((f.cast (aux.ctorArity_eq c).1).castAdd (ι.auxCtors a c).ctorNrecFields).cast
            (allCtorHead_arity E₂ η (.inr a) c).symm)) T.as.ctx =
          (((E₂.get aux.head).block.ctors aux.sort c').ordinaryFieldExpr
            ((E₂.get η).block.auxLevels a ls)
            ((E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
            (fun g => (ι.auxCtors a c).fieldOrdinary (g.cast (aux.ctorArity_eq c).1)) f) := by
        have h1 : ∀ {no nr : Nat}
            (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
            (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
            (f : Fin (aux.containerSig.ctors aux.sort c').nfields),
            Ctx.get ⟨Γ.as.len + (f.cast ho).val, by omega⟩
              (Γ.as.ctx ++ Tele.castEnd (b' := Γ.as.len + no + nr) (by rw [ho, hr])
                (((E₂.get aux.head).block.ctors aux.sort c').fieldTele
                  (E₂.get aux.head).block aux.head ((E₂.get η).block.auxLevels a ls)
                  ((E₂.get η).block.auxParams η a ls ps))) =
            ((E₂.get aux.head).block.ctors aux.sort c').ordinaryFieldExpr
              ((E₂.get η).block.auxLevels a ls)
              (fun q => (((E₂.get η).block.auxParams η a ls ps q).wkN no).wkN nr)
              (fun g => (Expr.var (Fin.natAdd Γ.as.len (g.cast ho))).wkN nr) f := by
          rintro _ _ rfl rfl f
          rw [Tele.castEnd_rfl]
          have hget := CtxCat.ctorFields_get_ordinary (h.auxIndData a) aux.sort c' f
          dsimp only [fieldVar, allFieldVar, CtxCat.ctorFields, CtxCat.allCtorFields,
            CtxCat.extendTele, Env.allFieldTele, IndData.auxIndData,
            CtorSig.fieldParams, CtorSig.fieldOrdinary] at hget
          exact hget
        have hwk (q) : ((E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps) q) =
            (((E₂.get η).block.auxParams η a ls ps q).wkN (ι.auxCtors a c).ctorNfields).wkN
              (ι.auxCtors a c).ctorNrecFields := by
          rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Inductive.auxParams_subst, Inductive.auxParams_subst]
          congr 1; funext p
          simp [AuxCtorSig.fieldParams, Expr.wkN_eq_subst]
        have hwk_fun : (E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps) =
            fun q => (((E₂.get η).block.auxParams η a ls ps q).wkN (ι.auxCtors a c).ctorNfields).wkN
              (ι.auxCtors a c).ctorNrecFields := funext hwk
        rw [hwk_fun]
        dsimp only [T, CtxCat.allCtorFields, CtxCat.extendTele, Env.allFieldTele, allFieldVar,
          IndSig.allCtorNfields, IndSig.allCtorNrecFields, Fin.val_cast, Fin.val_castAdd]
        simpa [AuxCtorSig.fieldOrdinary] using h1 (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 f
      rw [hvar_eq, hgt] at pord
      exact pord
    have pa := Ctor.forall_ordinarySubst (ctor := (E₂.get aux.head).block.ctors aux.sort c')
      (motive := fun e _ t => RawTyped T e t)
      (ps₂ := (E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
      (fds₂ := fun g => (ι.auxCtors a c).fieldOrdinary (g.cast (aux.ctorArity_eq c).1))
      le_rfl paux hord_var
    let σsrc : T.as ⟶ (CtxCat.ctorSource (h.auxIndData a) aux.sort c').as :=
      ⟨_, fun v => (pa v).typed⟩
    have hsrc := SemanticHom.ofImages (CtxCat.ctorSource (h.auxIndData a) aux.sort c').as.wf
      (RawSound.ordinaryPrefixProperties _ hsound_a hI_a hblock_a aux.sort c' _ _ le_rfl)
      σsrc (fun v => (pa v).term) (fun v => (pa v).fixed)
    have pi (i : Fin (ι.allNindices (.inr a))) :
        RawTyped T (E₂.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c
          (ι.auxCtors a c).fieldOrdinary i)
          (E₂.allIndexType η ls (.inr a) ((ι.auxCtors a c).fieldParams ps)
            (E₂.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c
              (ι.auxCtors a c).fieldOrdinary) i) := by
      have q := hsrc.typed (hsoundF_a.sourceIndexProperties hI_a hhead_eq aux.sort c'
        (h.auxIndData a) (i.cast aux.nindices_eq.symm))
      simp only [Inductive.indexType_subst, Expr.subst_var, σsrc] at q
      dsimp only [aux, c', Env.allTargetIndex, Env.allIndexType, Ctor.targetIndex,
        IndSig.allCtorNfields, IndSig.allCtorNrecFields] at q ⊢
      have hfp : (fun p => ((ps p).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields) =
          (ι.auxCtors a c).fieldParams ps := rfl
      rw [hfp] at q
      simpa only [Fin.append_left, Fin.cast_cast, Fin.cast_eq_self, InstLevel.inst_tuple] using q
    have hindex (i) := (pi i).typed
    have hmajor : E₂[T.as.ctx] ⊢
        .ctor aux.head aux.sort c' ((E₂.get η).block.auxLevels a ls)
          ((E₂.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
          (fun f => (ι.auxCtors a c).fieldOrdinary (f.cast (aux.ctorArity_eq c).1))
          (fun f => (ι.auxCtors a c).fieldRecursive (f.cast (aux.ctorArity_eq c).2)) :
        (E₂.get η).block.sortType η (.inr a) ls ((ι.auxCtors a c).fieldParams ps)
          (E₂.allTargetIndex η ls ((ι.auxCtors a c).fieldParams ps) (.inr a) c
            (ι.auxCtors a c).fieldOrdinary) :=
      Defeq.ctorDF (fun q => (paux q).typed) inst.toCtorInstance.typed.ordinary
        inst.toCtorInstance.typed.recursive
        ((h.block.auxInductiveWF a).ordinaryFieldExpr aux.sort c' ·
          (fun q => (paux q).typed) inst.toCtorInstance.typed.ordinary)
        (fun f => ((h.block.auxInductiveWF a).recursiveFieldExpr aux.sort c' f T.as.wf
          (fun q => (paux q).typed) inst.toCtorInstance.typed.ordinary).choose_spec)
        (.indDF (fun q => (paux q).typed) fun j => by
          simpa [Env.allIndexType, Env.allTargetIndex, aux, c'] using
            hindex (j.cast aux.nindices_eq))
    have pc := RawInterpretationProperties.ctor inst.toCtorInstance.typed
      (fun f => by
        change RawInterpretationProperties T
          ((ι.auxCtors a c).fieldOrdinary (f.cast (aux.ctorArity_eq c).1))
        simpa [AuxCtorSig.fieldOrdinary, Expr.boundVars] using
          RawInterpretationProperties.var T
            (((f.cast (aux.ctorArity_eq c).1).natAdd Γ.as.len).castAdd (ι.auxCtors a c).ctorNrecFields))
      (fun f => RawInterpretationProperties.var T _)
    have pr := RawInterpretationProperties.motiveResult h.block (fun p => (pp p).typed) hindex
      hmajor pm.typed pΔ pm.term pm.fixed (fun i => (pi i).term) (fun i => (pi i).fixed) pc
    let Δ := (((E₂.get η).block.auxSorts a).ctors c).ihTypesTele η ls ps ms
    convert pr.wkN Δ hΔ using 1 <;>
      simp only [Δ, T, CtxCat.allCtorFields, CtxCat.extendTele, Env.allCaseTele, Env.allFieldTele,
        Env.allIhTele, Tele.append_assoc]
    symm
    rw [Expr.wkN_eq_subst, Inductive.motiveResult_subst]
    simp only [Env.allCaseType, Env.allTargetIndex_subst, Expr.subst_ctor, ← Expr.wkN_eq_subst]
    congr 1
    · congr 1
      · funext q
        rw [Expr.wkN_eq_subst, Inductive.auxParams_subst]
        congr 1; funext p; simp [AuxCtorSig.fieldParams, AuxCtorSig.caseParams, Expr.wkN_eq_subst]

end Metalean
