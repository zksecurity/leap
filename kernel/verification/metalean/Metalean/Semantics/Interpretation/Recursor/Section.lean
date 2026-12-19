/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.TypeTheory.Syntactic.Section
public import Metalean.Typing.Structure
public import Metalean.Semantics.Interpretation.Recursor.Fields
public import Metalean.TypeTheory.Syntactic.Telescope
import Metalean.TypeTheory.Syntactic.Comprehension
public import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.CoherentShape

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

open CategoryTheory Presheaf TypeTheory NaturalModel

variable {Γ₁ Γ₂ Γ₃ : CtxCat E ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s₀ : Fin ι.nsorts} {c₀ : Fin (ι.nctors s₀)}
  {s : ι.SortIdx} {c : Fin (ι.allNctors s)}
  {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len}
  {ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len}

section Fields

variable (h : IndData Γ₁ η ls ps)

def allBaseVar (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (v : Var Γ₁.as.len) :
    Var (CtxCat.allCtorFields h s c).as.len :=
  (v.castAdd (ι.allCtorNfields s c)).castAdd (ι.allCtorNrecFields s c)

def allFieldVar (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (i : Fin (allCtorHead E η s c).arity) : Var (CtxCat.allCtorFields h s c).as.len :=
  ⟨Γ₁.as.len + i.val, by
    have hi : i.val < ι.allCtorNfields s c + ι.allCtorNrecFields s c :=
      allCtorHead_arity E η s c ▸ i.isLt
    change Γ₁.as.len + i.val < Γ₁.as.len + ι.allCtorNfields s c + ι.allCtorNrecFields s c
    omega⟩

abbrev baseVar (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀)) (v : Var Γ₁.as.len) :
    Var (CtxCat.ctorFields h s₀ c₀).as.len :=
  allBaseVar h (.inl s₀) c₀ v

abbrev fieldVar (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (i : Fin (CtorHead.mk η s₀ c₀).arity) : Var (CtxCat.ctorFields h s₀ c₀).as.len :=
  allFieldVar h (.inl s₀) c₀ i

theorem fieldVar_natAdd (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    fieldVar h s₀ c₀ (Fin.natAdd (ι.ctors s₀ c₀).nfields f) =
      Fin.natAdd (Γ₁.as.len + (ι.ctors s₀ c₀).nfields) f := by
  ext
  simp [fieldVar, allFieldVar, Nat.add_assoc]

theorem CtxCat.ctorFields_get_ordinary (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (f : Fin (ι.ctors s₀ c₀).nfields) :
    Ctx.get (fieldVar h s₀ c₀ (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f))
        (CtxCat.ctorFields h s₀ c₀).as.ctx =
      ((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls ((ι.ctors s₀ c₀).fieldParams ps)
        (ι.ctors s₀ c₀).fieldOrdinary f := by
  change Ctx.get ⟨Γ₁.as.len + f.val, by omega⟩
    (Γ₁.as.ctx ++ ((E.get η).block.ctors s₀ c₀).fieldTele (E.get η).block η ls ps) = _
  rw [← Expr.subst_id (Ctx.get _ _), Ctx.get_subst _ Subst.id _ (Γ₁.as.len + f.val) (by omega) rfl,
    Ctx.entry_append_right Γ₁.as.ctx _ (Nat.zero_le _) (by omega) (by omega), Ctor.fieldTele,
    Ctx.entry_append_left _ _ (by omega) (by omega) (by omega), Ctor.ordinaryFieldTele,
    Ctor.ordinaryFieldTeleAux_entry, Subst.liftN_eq_append, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left param =>
    simp only [Subst.comp, Fin.append_left, CtorSig.fieldParams,
      Expr.wkN_eq_rename, Expr.rename_subst, Expr.rename_rename]
    rw [← Expr.subst_vars]
    rfl
  | right prior =>
    simp only [Subst.comp, Fin.append_right, CtorSig.fieldOrdinary, Expr.var_wkN]
    rfl

theorem CtxCat.ctorFields_get_recursive (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    Ctx.get (fieldVar h s₀ c₀ (Fin.natAdd (ι.ctors s₀ c₀).nfields f))
        (CtxCat.ctorFields h s₀ c₀).as.ctx =
      ((E.get η).block.ctors s₀ c₀).recursiveFieldExpr (E.get η).block η ls
        ((ι.ctors s₀ c₀).fieldParams ps) (ι.ctors s₀ c₀).fieldOrdinary f := by
  rw [fieldVar_natAdd]
  change Ctx.get (Fin.natAdd (Γ₁.as.len + (ι.ctors s₀ c₀).nfields) f)
    (Γ₁.as.ctx ++ ((E.get η).block.ctors s₀ c₀).fieldTele (E.get η).block η ls ps) = _
  rw [Ctor.fieldTele, ← Tele.append_assoc,
    Ctor.recursiveFieldTeleAux, Ctx.get_append_ofTypes, RecField.instantiatedType_wkN]
  have hsubst :
      (fun v => ((Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c₀).nfields)
          (Expr.boundVars Γ₁.as.len (ι.ctors s₀ c₀).nfields 0)) v).wkN
            (ι.ctors s₀ c₀).nrecFields) =
        Fin.append ((ι.ctors s₀ c₀).fieldParams ps)
          (ι.ctors s₀ c₀).fieldOrdinary := by
    rw [CtorSig.targetSubst_fields]
    funext v
    exact Expr.wkN_eq_rename _ _
  rw [hsubst]
  rfl

theorem CtxCat.ctorFields_get_base (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (v : Var Γ₁.as.len) :
    Ctx.get (baseVar h s₀ c₀ v) (CtxCat.ctorFields h s₀ c₀).as.ctx =
      ((Γ₁.as.ctx.get v).wkN (ι.ctors s₀ c₀).nfields).wkN (ι.ctors s₀ c₀).nrecFields := by
  change Ctx.get ((v.castAdd _).castAdd _)
    (Γ₁.as.ctx ++ (((E.get η).block.ctors s₀ c₀).ordinaryFieldTele η ls ps ++
      ((E.get η).block.ctors s₀ c₀).recursiveFieldTele (E.get η).block η ls
        (fun p => (ps p).wkN (ι.ctors s₀ c₀).nfields)
        (Expr.boundVars Γ₁.as.len (ι.ctors s₀ c₀).nfields 0))) = _
  rw [← Tele.append_assoc, Ctx.get_append, Ctx.get_append]

/-- Canonical variable-casting morphism from the container's primary field context
to the unified `allCtorFields` context for auxiliary `(a, ca)`. -/
def castEndFieldsHom (a : Fin ι.nnested) (ca : Fin (ι.auxNctors a)) :
    (CtxCat.ctorFields (h.auxIndData a) ((E.get η).block.auxSorts a).sort
        (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).as ⟶
      (CtxCat.allCtorFields h (.inr a) ca).as where
  subst v := .var (v.cast (by
    have hEq := ((E.get η).block.auxSorts a).ctorArity_eq ca
    change Γ₁.as.len + _ + _ = Γ₁.as.len + _ + _
    dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *
    omega))
  typed := by
    let aux := (E.get η).block.auxSorts a
    let I_a := (E.get aux.head).block
    let c' := ca.cast aux.nctors_eq.symm
    have hEq := aux.ctorArity_eq ca
    have hcore : ∀ {no nr : Nat}
        (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
        (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
        (Δ : Ctx ζ ℓ Γ₁.as.len (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
          (aux.containerSig.ctors aux.sort c').nrecFields))
        (hΔ : TeleWF E (fun _ => True) Γ₁.as.ctx Δ)
        (v : Var (Γ₁.as.len + no + nr)),
        E[Γ₁.as.ctx ++ Δ] ⊢ (.var (v.cast (by omega)) :
            Expr ζ ℓ (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
              (aux.containerSig.ctors aux.sort c').nrecFields)) :
          (Ctx.get v (Γ₁.as.ctx ++ Δ.castEnd (by omega))).subst
            (fun w => .var (w.cast (by omega))) := by
      rintro _ _ rfl rfl Δ hΔ v
      rw [Tele.castEnd_rfl]
      change E[Γ₁.as.ctx ++ Δ] ⊢ Expr.var v : (Ctx.get v (Γ₁.as.ctx ++ Δ)).subst Subst.id
      rw [Expr.subst_id]
      exact (hΔ.appendCtxWF Γ₁.as.wf).var v
    intro v
    exact hcore hEq.1 hEq.2
      ((I_a.ctors aux.sort c').fieldTele I_a aux.head ((E.get η).block.auxLevels a ls)
        ((E.get η).block.auxParams η a ls ps))
      ((h.auxIndData a).block.fieldTele aux.sort c' Γ₁.as.wf (h.auxIndData a).param) v

theorem map_castEndFieldsHom_baseVar (a : Fin ι.nnested) (ca : Fin (ι.auxNctors a))
    (v : Var Γ₁.as.len) :
    (Tm E ℓ).map (RawCtx.toCtx.map (castEndFieldsHom h a ca)).op
        (Tm.varLabel (CtxCat.allCtorFields h (.inr a) ca) (allBaseVar h (.inr a) ca v)) =
      Tm.varLabel (CtxCat.ctorFields (h.auxIndData a) ((E.get η).block.auxSorts a).sort
        (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm))
        (baseVar (h.auxIndData a) ((E.get η).block.auxSorts a).sort
          (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm) v) := by
  let aux := (E.get η).block.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := ca.cast aux.nctors_eq.symm
  have hEq := aux.ctorArity_eq ca
  rw [Tm.map_varLabel]
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (Δ : Ctx ζ ℓ Γ₁.as.len (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
        (aux.containerSig.ctors aux.sort c').nrecFields)),
      (Ctx.get ((v.castAdd no).castAdd nr) (Γ₁.as.ctx ++ Δ.castEnd (by omega))).subst
        (fun w => .var (w.cast (by omega))) =
        Ctx.get ((v.castAdd (aux.containerSig.ctors aux.sort c').nfields).castAdd
          (aux.containerSig.ctors aux.sort c').nrecFields) (Γ₁.as.ctx ++ Δ) ∧
      ((v.castAdd no).castAdd nr).cast (by omega) =
        (v.castAdd (aux.containerSig.ctors aux.sort c').nfields).castAdd
          (aux.containerSig.ctors aux.sort c').nrecFields := by
    rintro _ _ rfl rfl Δ
    exact ⟨by rw [Tele.castEnd_rfl]; exact Expr.subst_id _, by ext; rfl⟩
  have ⟨ht, hv⟩ := hcore hEq.1 hEq.2
    ((I_a.ctors aux.sort c').fieldTele I_a aux.head ((E.get η).block.auxLevels a ls)
      ((E.get η).block.auxParams η a ls ps))
  exact congr(Tm.label _ (t := $ht) (e := $(congrArg Expr.var hv)) _)

theorem map_castEndFieldsHom_fieldVar (a : Fin ι.nnested) (ca : Fin (ι.auxNctors a))
    (i : Fin (allCtorHead E η (.inr a) ca).arity) :
    (Tm E ℓ).map (RawCtx.toCtx.map (castEndFieldsHom h a ca)).op
        (Tm.varLabel (CtxCat.allCtorFields h (.inr a) ca) (allFieldVar h (.inr a) ca i)) =
      Tm.varLabel (CtxCat.ctorFields (h.auxIndData a) ((E.get η).block.auxSorts a).sort
        (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm))
        (fieldVar (h.auxIndData a) ((E.get η).block.auxSorts a).sort
          (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm) i) := by
  let aux := (E.get η).block.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := ca.cast aux.nctors_eq.symm
  have hEq := aux.ctorArity_eq ca
  rw [Tm.map_varLabel]
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (Δ : Ctx ζ ℓ Γ₁.as.len (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
        (aux.containerSig.ctors aux.sort c').nrecFields))
      (hi : Γ₁.as.len + i.val < Γ₁.as.len + no + nr),
      (Ctx.get ⟨Γ₁.as.len + i.val, hi⟩ (Γ₁.as.ctx ++ Δ.castEnd (by omega))).subst
        (fun w => .var (w.cast (by omega))) =
        Ctx.get (⟨Γ₁.as.len + i.val, by omega⟩ :
          Fin (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
            (aux.containerSig.ctors aux.sort c').nrecFields)) (Γ₁.as.ctx ++ Δ) ∧
      (⟨Γ₁.as.len + i.val, hi⟩ : Fin (Γ₁.as.len + no + nr)).cast (by omega) =
        (⟨Γ₁.as.len + i.val, by omega⟩ :
          Fin (Γ₁.as.len + (aux.containerSig.ctors aux.sort c').nfields +
            (aux.containerSig.ctors aux.sort c').nrecFields)) := by
    rintro _ _ rfl rfl Δ hi
    exact ⟨by rw [Tele.castEnd_rfl]; exact Expr.subst_id _, by ext; rfl⟩
  have ⟨ht, hv⟩ := hcore hEq.1 hEq.2
    ((I_a.ctors aux.sort c').fieldTele I_a aux.head ((E.get η).block.auxLevels a ls)
      ((E.get η).block.auxParams η a ls ps))
    (allFieldVar h (.inr a) ca i).isLt
  exact congr(Tm.label _ (t := $ht) (e := $(congrArg Expr.var hv)) _)

include h in
noncomputable abbrev CtxCat.majorCtx (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (hstruct : (E.get η).block.IsStructure s₀ c₀) : CtxCat E ℓ :=
  Γ₁.extension (hstruct.indType h.param)

def allMajorType (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hstruct : AllIsStructure E η s c) : Expr ζ ℓ Γ₁.as.len :=
  match s with
  | .inl s₀ => .ind η s₀ ls ps hstruct.indices
  | .inr a =>
    let aux := (E.get η).block.auxSorts a
    .ind aux.head aux.sort ((E.get η).block.auxLevels a ls)
      ((E.get η).block.auxParams η a ls ps) hstruct.indices

include h in
theorem allMajorIndType (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hstruct : AllIsStructure E η s c) :
    E[Γ₁.as.ctx] ⊢ allMajorType (E := E) (η := η) (ls := ls) (ps := ps) s c hstruct :
      .sort (E.viewLevel η ls s) :=
  match s with
  | .inl _ => hstruct.indType h.param
  | .inr a => hstruct.indType (h.auxIndData a).param

noncomputable abbrev CtxCat.allMajorCtx (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hstruct : AllIsStructure E η s c) : CtxCat E ℓ :=
  Γ₁.extension (allMajorIndType h s c hstruct)

end Fields

namespace CtorInstance

variable {ps₂ : Fin ι.nparams → Expr ζ ℓ Γ₂.as.len} (inst : CtorInstance Γ₂ η s₀ c₀ ls ps₂)

section Subst

variable (h : IndData Γ₁ η ls ps) (σ : Γ₂.as ⟶ Γ₁.as) (hps : ∀ p, (ps p).subst σ.subst = ps₂ p)

def fieldsSubst :
    Subst ζ ℓ (Γ₁.as.len + (ι.ctors s₀ c₀).nfields + (ι.ctors s₀ c₀).nrecFields) Γ₂.as.len :=
  Fin.append (Fin.append σ.subst inst.fds) inst.recFds

theorem fieldsSubst_base (v : Var Γ₁.as.len) : inst.fieldsSubst σ (baseVar h s₀ c₀ v) = σ.subst v :=
  (Fin.append_left _ inst.recFds (v.castAdd (ι.ctors s₀ c₀).nfields)).trans
    (Fin.append_left σ.subst inst.fds v)

theorem fieldsSubst_ordinary (f : Fin (ι.ctors s₀ c₀).nfields) :
    inst.fieldsSubst σ (fieldVar h s₀ c₀ (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f)) = inst.fds f :=
  (Fin.append_left _ inst.recFds ⟨Γ₁.as.len + f.val, by omega⟩).trans
    (Fin.append_right σ.subst inst.fds f)

theorem fieldsSubst_recursive (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    inst.fieldsSubst σ (fieldVar h s₀ c₀ (Fin.natAdd (ι.ctors s₀ c₀).nfields f)) = inst.recFds f := by
  rw [fieldVar_natAdd]
  exact Fin.append_right _ inst.recFds f

include hps

theorem ordinaryFieldExpr_fieldsSubst (f : Fin (ι.ctors s₀ c₀).nfields) :
    (((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls ((ι.ctors s₀ c₀).fieldParams ps)
        (ι.ctors s₀ c₀).fieldOrdinary f).subst (inst.fieldsSubst σ) =
      ((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls ps₂ inst.fds f := by
  simp [fieldsSubst, CtorSig.fieldParams, CtorSig.fieldOrdinary, hps]

theorem recursiveFieldExpr_fieldsSubst (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    (((E.get η).block.ctors s₀ c₀).recursiveFieldExpr (E.get η).block η ls
        ((ι.ctors s₀ c₀).fieldParams ps) (ι.ctors s₀ c₀).fieldOrdinary f).subst
        (inst.fieldsSubst σ) =
      ((E.get η).block.ctors s₀ c₀).recursiveFieldExpr (E.get η).block η ls ps₂ inst.fds f := by
  simp [fieldsSubst, CtorSig.fieldParams, CtorSig.fieldOrdinary, hps]

def fieldsHom : Γ₂.as ⟶ (CtxCat.ctorFields h s₀ c₀).as where
  subst := inst.fieldsSubst σ
  typed := by
    intro v
    cases v using Fin.addCases with
    | left v =>
      cases v using Fin.addCases with
      | left v =>
        change E[Γ₂.as.ctx] ⊢ inst.fieldsSubst σ (baseVar h s₀ c₀ v) :
          (Ctx.get (baseVar h s₀ c₀ v) (CtxCat.ctorFields h s₀ c₀).as.ctx).subst
            (inst.fieldsSubst σ)
        rw [inst.fieldsSubst_base h σ v, CtxCat.ctorFields_get_base, fieldsSubst,
          Expr.wkN_subst_append, Expr.wkN_subst_append]
        exact σ.typed v
      | right f =>
        change E[Γ₂.as.ctx] ⊢ inst.fieldsSubst σ (fieldVar h s₀ c₀ (Fin.castAdd _ f)) :
          (Ctx.get (fieldVar h s₀ c₀ (Fin.castAdd _ f)) (CtxCat.ctorFields h s₀ c₀).as.ctx).subst
            (inst.fieldsSubst σ)
        rw [inst.fieldsSubst_ordinary h σ f, CtxCat.ctorFields_get_ordinary,
          inst.ordinaryFieldExpr_fieldsSubst σ hps]
        exact inst.typed.ordinary f
    | right f =>
      rw [← fieldVar_natAdd h s₀ c₀ f, inst.fieldsSubst_recursive h σ f,
        CtxCat.ctorFields_get_recursive, inst.recursiveFieldExpr_fieldsSubst σ hps]
      exact inst.typed.recursive f

theorem map_fieldsHom_baseVar (v : Var Γ₁.as.len) :
    (Tm E ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h σ hps)).op
        (Tm.varLabel (CtxCat.ctorFields h s₀ c₀) (baseVar h s₀ c₀ v)) =
      (Tm E ℓ).map (RawCtx.toCtx.map σ).op (Tm.varLabel Γ₁ v) := by
  rw [Tm.map_varLabel, Tm.map_varLabel]
  congr 1
  · rw [CtxCat.ctorFields_get_base]
    simp [fieldsHom, fieldsSubst]
  · exact inst.fieldsSubst_base h σ v

theorem map_fieldsHom_fieldVar (i : Fin (CtorHead.mk η s₀ c₀).arity) :
    (Tm E ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h σ hps)).op
        (Tm.varLabel (CtxCat.ctorFields h s₀ c₀) (fieldVar h s₀ c₀ i)) = inst.typed.names i := by
  rw [Tm.map_varLabel]
  cases i using Fin.addCases with
  | left f =>
    simp only [CtorTyping.names, Fin.append_left]
    congr 1
    · rw [fieldsHom, CtxCat.ctorFields_get_ordinary, inst.ordinaryFieldExpr_fieldsSubst σ hps]
    · exact inst.fieldsSubst_ordinary h σ f
  | right f =>
    simp only [CtorTyping.names, Fin.append_right]
    congr 1
    · rw [fieldsHom, CtxCat.ctorFields_get_recursive, inst.recursiveFieldExpr_fieldsSubst σ hps]
    · exact inst.fieldsSubst_recursive h σ f

end Subst

noncomputable def ofStructure (hstruct : (E.get η).block.IsStructure s₀ c₀)
    (h : IndData Γ₂ η ls ps₂)
    {maj : Expr ζ ℓ Γ₂.as.len} (hmaj : E[Γ₂.as.ctx] ⊢ maj : .ind η s₀ ls ps₂ hstruct.indices) :
    CtorInstance Γ₂ η s₀ c₀ ls ps₂ where
  fds f := hstruct.projTerm η ls ps₂ f maj
  recFds := hstruct.recursive
  typed := ⟨fun f => hstruct.projType_eq η ls ps₂ f maj ▸
    hstruct.projTerm_hasType h.block f Γ₂.as.wf h.param hmaj, (hstruct.no_recursive _ _).elim⟩

end CtorInstance

noncomputable def projHom (h : IndData Γ₁ η ls ps) (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (hstruct : (E.get η).block.IsStructure s₀ c₀) :
    (CtxCat.majorCtx h s₀ c₀ hstruct).as ⟶ (CtxCat.ctorFields h s₀ c₀).as :=
  (CtorInstance.ofStructure hstruct ⟨h.block, hstruct.wkParams h.param⟩
    (hstruct.varMajor Γ₁.as.wf h.param)).fieldsHom h (CtxCat.projectionRaw Γ₁ _)
    fun p => Expr.subst_wk (ps p)

theorem map_projHom_baseVar (h : IndData Γ₁ η ls ps) (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (hstruct : (E.get η).block.IsStructure s₀ c₀) (v : Var Γ₁.as.len) :
    (Tm E ℓ).map (RawCtx.toCtx.map (projHom h s₀ c₀ hstruct)).op
        (Tm.varLabel (CtxCat.ctorFields h s₀ c₀) (baseVar h s₀ c₀ v)) =
      (Tm E ℓ).map (CtxCat.rawProjection Γ₁ (hstruct.indType h.param)).op (Tm.varLabel Γ₁ v) :=
  CtorInstance.map_fieldsHom_baseVar _ h _ _ v

theorem projHom_ordinary (h : IndData Γ₁ η ls ps) (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (hstruct : (E.get η).block.IsStructure s₀ c₀) (f : Fin (ι.ctors s₀ c₀).nfields) :
    (projHom h s₀ c₀ hstruct).subst (fieldVar h s₀ c₀ (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f)) =
      hstruct.projTerm η ls (fun p => (ps p).wk) f (.var (Fin.last Γ₁.as.len)) :=
  CtorInstance.fieldsSubst_ordinary _ h _ f

theorem projHom_get_ordinary (h : IndData Γ₁ η ls ps) (s₀ : Fin ι.nsorts) (c₀ : Fin (ι.nctors s₀))
    (hstruct : (E.get η).block.IsStructure s₀ c₀) (f : Fin (ι.ctors s₀ c₀).nfields) :
    (Ctx.get (fieldVar h s₀ c₀ (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f))
        (CtxCat.ctorFields h s₀ c₀).as.ctx).subst (projHom h s₀ c₀ hstruct).subst =
      ((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls (fun p => (ps p).wk)
        (fun current => hstruct.projTerm η ls (fun p => (ps p).wk) current
          (.var (Fin.last Γ₁.as.len))) f := by
  rw [CtxCat.ctorFields_get_ordinary]
  exact CtorInstance.ordinaryFieldExpr_fieldsSubst _ _ (fun p => Expr.subst_wk (ps p)) f

noncomputable def allProjHom (h : IndData Γ₁ η ls ps) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hstruct : AllIsStructure E η s c) :
    (CtxCat.allMajorCtx h s c hstruct).as ⟶ (CtxCat.allCtorFields h s c).as :=
  match s with
  | .inl s₀ => projHom h s₀ c hstruct
  | .inr a =>
    projHom (h.auxIndData a) ((E.get η).block.auxSorts a).sort
        (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) hstruct ≫
      castEndFieldsHom h a c

theorem map_allProjHom_baseVar (h : IndData Γ₁ η ls ps) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (hstruct : AllIsStructure E η s c) (v : Var Γ₁.as.len) :
    (Tm E ℓ).map (RawCtx.toCtx.map (allProjHom h s c hstruct)).op
        (Tm.varLabel (CtxCat.allCtorFields h s c) (allBaseVar h s c v)) =
      (Tm E ℓ).map (CtxCat.rawProjection Γ₁ (allMajorIndType h s c hstruct)).op
        (Tm.varLabel Γ₁ v) := by
  cases s with
  | inl s₀ => exact map_projHom_baseVar h s₀ c hstruct v
  | inr a =>
    let hs : (E.get ((E.get η).block.auxSorts a).head).block.IsStructure
        ((E.get η).block.auxSorts a).sort (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm) :=
      hstruct
    change (Tm E ℓ).map
      (RawCtx.toCtx.map (projHom (h.auxIndData a) _ _ hs ≫ castEndFieldsHom h a c)).op
      (Tm.varLabel (CtxCat.allCtorFields h (.inr a) c) (allBaseVar h (.inr a) c v)) = _
    rw [RawCtx.toCtx.map_comp, op_comp, Functor.map_comp_apply, map_castEndFieldsHom_baseVar]
    exact map_projHom_baseVar (h.auxIndData a) _ _ hs v

structure CtorSection (h : RecData Γ₁ η ls l ps ms mins) (s : ι.SortIdx)
    (c : Fin (ι.allNctors s)) (σ : Γ₂ ⟶ Γ₁) where
  hom : Γ₂ ⟶ CtxCat.allCtorFields h.toIndData s c
  base (v : Var Γ₁.as.len) :
    (Tm E ℓ).map hom.op
        (Tm.varLabel (CtxCat.allCtorFields h.toIndData s c) (allBaseVar h.toIndData s c v)) =
      (Tm E ℓ).map σ.op (Tm.varLabel Γ₁ v)

namespace CtorSection

variable {h : RecData Γ₁ η ls l ps ms mins} {σ₁ σ₂ : Γ₂ ⟶ Γ₁}

noncomputable def names (sect : CtorSection h s c σ₁) :
    Fin (allCtorHead E η s c).arity → Tm_ Γ₂ :=
  fun i => (Tm E ℓ).map sect.hom.op
    (Tm.varLabel (CtxCat.allCtorFields h.toIndData s c) (allFieldVar h.toIndData s c i))

noncomputable def ihName (sect : CtorSection h s c σ₁) (f : Fin (ι.allCtorNIhs s c)) :
    Tm_ Γ₂ :=
  (Tm E ℓ).map sect.hom.op (genericIHName h s c f)

def congr (sect : CtorSection h s c σ₁) (hσ : σ₁ = σ₂) : CtorSection h s c σ₂ where
  hom := sect.hom
  base v := by cases hσ; exact sect.base v

@[simp] theorem names_congr (sect : CtorSection h s c σ₁) (hσ : σ₁ = σ₂) :
    (sect.congr hσ).names = sect.names := rfl

@[simp] theorem ihName_congr (sect : CtorSection h s c σ₁) (hσ : σ₁ = σ₂)
    (f : Fin (ι.allCtorNIhs s c)) : (sect.congr hσ).ihName f = sect.ihName f := rfl

def pullback (sect : CtorSection h s c σ₁) (σ₃ : Γ₃ ⟶ Γ₂) : CtorSection h s c (σ₃ ≫ σ₁) where
  hom := σ₃ ≫ sect.hom
  base v := by
    rw [op_comp, Functor.map_comp_apply, sect.base v, ← Functor.map_comp_apply, ← op_comp]

@[simp] theorem hom_pullback (sect : CtorSection h s c σ₁) (σ₃ : Γ₃ ⟶ Γ₂) :
    (sect.pullback σ₃).hom = σ₃ ≫ sect.hom :=
  rfl

@[simp] theorem names_pullback (sect : CtorSection h s c σ₁) (σ₃ : Γ₃ ⟶ Γ₂) :
    (sect.pullback σ₃).names = fun i => (Tm E ℓ).map σ₃.op (sect.names i) := by
  funext i
  simp [names]

@[simp] theorem ihName_pullback (sect : CtorSection h s c σ₁) (σ₃ : Γ₃ ⟶ Γ₂)
    (f : Fin (ι.allCtorNIhs s c)) :
    (sect.pullback σ₃).ihName f = (Tm E ℓ).map σ₃.op (sect.ihName f) := by
  rw [ihName, ihName, hom_pullback, op_comp, Functor.map_comp_apply]

@[ext] theorem ext {sect sect₁ : CtorSection h s c σ₁} (hhom : sect.hom = sect₁.hom) :
    sect = sect₁ := by
  cases sect
  cases sect₁
  cases hhom
  rfl

theorem eq_of_names_eq {sect sect₁ : CtorSection h s c σ₁} (hn : sect.names = sect₁.names) :
    sect = sect₁ := by
  apply CtorSection.ext
  apply Tm.hom_ext
  intro v
  cases v using Fin.addCases with
  | left v =>
    cases v using Fin.addCases with
    | left v => exact (sect.base v).trans (sect₁.base v).symm
    | right f =>
      have hi : f.val < (allCtorHead E η s c).arity := by
        rw [allCtorHead_arity]; omega
      exact congrFun hn ⟨f.val, hi⟩
  | right f =>
    have hi : ι.allCtorNfields s c + f.val < (allCtorHead E η s c).arity := by
      rw [allCtorHead_arity]; omega
    have hfv : allFieldVar h.toIndData s c ⟨ι.allCtorNfields s c + f.val, hi⟩ =
        Fin.natAdd (Γ₁.as.len + ι.allCtorNfields s c) f := by
      ext; simp [allFieldVar, Fin.natAdd, Nat.add_assoc]
    simpa [CtorSection.names, hfv] using congrFun hn ⟨ι.allCtorNfields s c + f.val, hi⟩

noncomputable def ofMajor (hstruct : AllIsStructure E η s c)
    {majorName : Tm_ Γ₂}
    (msect : Raw.ContextSection (allMajorIndType h.toIndData s c hstruct) σ₁ majorName) :
    CtorSection h s c σ₁ where
  hom := msect.hom ≫ RawCtx.toCtx.map (allProjHom h.toIndData s c hstruct)
  base v := by
    rw [op_comp, Functor.map_comp_apply, map_allProjHom_baseVar, ← Functor.map_comp_apply,
      ← op_comp]
    exact congrArg (fun τ => (Tm E ℓ).map τ.op (Tm.varLabel Γ₁ v)) msect.over

def ProjectsFrom (sect : CtorSection h s c σ₁) (hstruct : AllIsStructure E η s c)
    (majorName : Tm_ Γ₂) : Prop :=
  ∃ msect : Raw.ContextSection (allMajorIndType h.toIndData s c hstruct) σ₁ majorName,
    sect.hom = msect.hom ≫ RawCtx.toCtx.map (allProjHom h.toIndData s c hstruct)

theorem ProjectsFrom.pullback {sect : CtorSection h s c σ₁}
    {hstruct : AllIsStructure E η s c} {majorName : Tm_ Γ₂}
    (hp : sect.ProjectsFrom hstruct majorName) (σ₃ : Γ₃ ⟶ Γ₂) :
    (sect.pullback σ₃).ProjectsFrom hstruct ((Tm E ℓ).map σ₃.op majorName) :=
  have ⟨msect, hm⟩ := hp
  ⟨msect.pullback σ₃, by rw [CtorSection.hom_pullback, hm]; exact (Category.assoc _ _ _).symm⟩

theorem ProjectsFrom.congr {sect : CtorSection h s c σ₁}
    {hstruct : AllIsStructure E η s c} {majorName : Tm_ Γ₂}
    (hp : sect.ProjectsFrom hstruct majorName) (hσ : σ₁ = σ₂) :
    (sect.congr hσ).ProjectsFrom hstruct majorName := by
  subst hσ
  exact hp

theorem eq_of_projectsFrom {majorName : Tm_ Γ₂}
    {hstruct : AllIsStructure E η s c} (sect sect₁ : CtorSection h s c σ₁)
    (hp : sect.ProjectsFrom hstruct majorName) (hp₁ : sect₁.ProjectsFrom hstruct majorName) :
    sect = sect₁ := by
  have ⟨msect, hm⟩ := hp
  have ⟨msect₁, hm₁⟩ := hp₁
  exact CtorSection.ext (by rw [hm, hm₁, Section.hom_eq msect msect₁])

theorem proj_name (sect : CtorSection h (.inl s₀) c₀ σ₁)
    (hs : (E.get η).block.IsStructure s₀ c₀)
    {maj : Expr ζ ℓ Γ₁.as.len} (hmaj : E[Γ₁.as.ctx] ⊢ maj : .ind η s₀ ls ps hs.indices)
    (hp : sect.ProjectsFrom hs ((Tm E ℓ).map σ₁.op (Tm.label Γ₁.as hmaj)))
    (f : Fin (ι.ctors s₀ c₀).nfields) :
    sect.names (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f) =
      (Tm E ℓ).map σ₁.op (Tm.label Γ₁.as
        (hs.projTerm_hasType h.block f Γ₁.as.wf h.param hmaj)) := by
  let hA := hs.indType h.param
  let ν := RawCtx.Hom.one (⟨_, hA⟩ : E[Γ₁.as.ctx] ⊢ _ typ) hmaj
  let mcanon := (Raw.ContextSection.ofTerm hA hmaj).pullbackId σ₁
  have ⟨msect, hm⟩ := hp
  have hhom : (sect.hom : Γ₂ ⟶ CtxCat.ctorFields h.toIndData s₀ c₀) =
      σ₁ ≫ RawCtx.toCtx.map (ν ≫ projHom h.toIndData s₀ c₀ hs) := by
    rw [hm, Section.hom_eq msect mcanon]
    exact (Category.assoc ..).trans (congrArg (σ₁ ≫ ·) (RawCtx.toCtx.map_comp _ _).symm)
  refine (congrArg (fun τ : Γ₂ ⟶ CtxCat.ctorFields h.toIndData s₀ c₀ =>
    (Tm E ℓ).map τ.op (Tm.varLabel (CtxCat.ctorFields h.toIndData s₀ c₀)
      (fieldVar h.toIndData s₀ c₀ (Fin.castAdd (ι.ctors s₀ c₀).nrecFields f)))) hhom).trans ?_
  rw [op_comp, Functor.map_comp_apply, Tm.map_varLabel]
  apply congrArg ((Tm E ℓ).map σ₁.op)
  congr 1
  · refine (Expr.subst_subst (projHom h.toIndData s₀ c₀ hs).subst
      (RawCtx.Hom.one ⟨_, hs.indType h.param⟩ hmaj).subst _).symm.trans ?_
    rw [projHom_get_ordinary]
    change (((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls (fun p => (ps p).wk)
      (fun current => hs.projTerm η ls (fun p => (ps p).wk) current
        (.var (Fin.last Γ₁.as.len))) f).subst (Subst.id.extend maj) = _
    rw [← Inductive.IsStructure.projType_eq]
    simp [Expr.wk_subst_extend]
  · change ((projHom h.toIndData s₀ c₀ hs).subst (fieldVar h.toIndData s₀ c₀ (Fin.castAdd _ f))).subst
      (Subst.id.extend maj) = _
    rw [projHom_ordinary]
    simp [Expr.wk_subst_extend]

end CtorSection

namespace CtorInstance

variable {ps₂ : Fin ι.nparams → Expr ζ ℓ Γ₂.as.len} (inst : CtorInstance Γ₂ η s₀ c₀ ls ps₂)

variable (h : RecData Γ₁ η ls l ps ms mins) (σ : Γ₂.as ⟶ Γ₁.as)
  (hps : ∀ p, (ps p).subst σ.subst = ps₂ p)

noncomputable def «section» : CtorSection h (.inl s₀) c₀ (RawCtx.toCtx.map σ) where
  hom := RawCtx.toCtx.map (inst.fieldsHom h.toIndData σ hps)
  base := inst.map_fieldsHom_baseVar h.toIndData σ hps

@[simp] theorem names_section : (inst.section h σ hps).names = inst.typed.names :=
  funext (inst.map_fieldsHom_fieldVar h.toIndData σ hps)

variable {ms₂ : ι.SortIdx → Expr ζ ℓ Γ₂.as.len}
  {mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₂.as.len}
  (hms : ∀ t, (ms t).subst σ.subst = ms₂ t)
  (hmins : ∀ t c, (mins t c).subst σ.subst = mins₂ t c)

include hps hms

include hmins in
theorem ih_fieldsSubst (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    ((generic h.toIndData s₀ c₀).ih l
      (fun t => ((ms t).wkN (ι.ctors s₀ c₀).nfields).wkN (ι.ctors s₀ c₀).nrecFields)
      (fun t c₁ => ((mins t c₁).wkN (ι.ctors s₀ c₀).nfields).wkN (ι.ctors s₀ c₀).nrecFields) f).subst
      (inst.fieldsSubst σ) = inst.ih l ms₂ mins₂ f := by
  simp [ih, generic, fieldsSubst, CtorSig.fieldParams, CtorSig.fieldOrdinary,
    CtorSig.fieldRecursive, hps, hms, hmins]

theorem ihType_fieldsSubst (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    (((E.get η).block.ctors s₀ c₀).ihTypeWith η ls
      (fun t => ((ms t).wkN (ι.ctors s₀ c₀).nfields).wkN (ι.ctors s₀ c₀).nrecFields)
      ((ι.ctors s₀ c₀).fieldParams ps) (generic h.toIndData s₀ c₀).fds
      (generic h.toIndData s₀ c₀).recFds f).subst (inst.fieldsSubst σ) =
      ((E.get η).block.ctors s₀ c₀).ihTypeWith η ls ms₂ ps₂ inst.fds inst.recFds f := by
  simp [generic, fieldsSubst, CtorSig.fieldParams, CtorSig.fieldOrdinary,
    CtorSig.fieldRecursive, hps, hms]

include hmins in
theorem ihName_section (h₂ : RecData Γ₂ η ls l ps₂ ms₂ mins₂)
    (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    (inst.section h σ hps).ihName f = inst.ihName h₂ f := by
  refine (Tm.map_label (genericIH_typed h (.inl s₀) c₀ f) (inst.fieldsHom h.toIndData σ hps)).trans ?_
  congr 1
  · exact inst.ihType_fieldsSubst h σ hps hms f
  · exact inst.ih_fieldsSubst h σ hps hms hmins f

end CtorInstance

namespace AuxCtorInstance

variable {ps₂ : Fin ι.nparams → Expr ζ ℓ Γ₂.as.len} (inst : AuxCtorInstance Γ₂ η a ca ls ps₂)

section Subst

variable (h : IndData Γ₁ η ls ps) (σ : Γ₂.as ⟶ Γ₁.as) (hps : ∀ p, (ps p).subst σ.subst = ps₂ p)

def fieldsSubst :
    Subst ζ ℓ (Γ₁.as.len + (ι.auxCtors a ca).ctorNfields + (ι.auxCtors a ca).ctorNrecFields)
      Γ₂.as.len :=
  Fin.append (Fin.append σ.subst inst.fds) inst.recFds

include hps

theorem auxParams_subst (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    ((E.get η).block.auxParams η a ls ps q).subst σ.subst =
      (E.get η).block.auxParams η a ls ps₂ q := by
  simp [Inductive.auxParams_subst, hps]

def fieldsHom : Γ₂.as ⟶ (CtxCat.allCtorFields h (.inr a) ca).as :=
  inst.toCtorInstance.fieldsHom (h.auxIndData a) σ
    (fun q => by simp [Inductive.auxParams_subst, hps]) ≫
    castEndFieldsHom h a ca

theorem fieldsHom_subst : (inst.fieldsHom h σ hps).subst = inst.fieldsSubst σ := by
  funext v
  change (Expr.var (v.cast _)).subst (inst.toCtorInstance.fieldsSubst σ) = inst.fieldsSubst σ v
  simp only [Expr.subst_var, CtorInstance.fieldsSubst, fieldsSubst, toCtorInstance]
  have hEq := ((E.get η).block.auxSorts a).ctorArity_eq ca
  have hcore : ∀ {no nr : Nat}
      (ho : (((E.get η).block.auxSorts a).containerSig.ctors
        ((E.get η).block.auxSorts a).sort (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nfields = no)
      (hr : (((E.get η).block.auxSorts a).containerSig.ctors
        ((E.get η).block.auxSorts a).sort (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).nrecFields = nr)
      (fds : Fin no → Expr ζ ℓ Γ₂.as.len) (recFds : Fin nr → Expr ζ ℓ Γ₂.as.len)
      (v : Fin (Γ₁.as.len + no + nr)),
      Fin.append (Fin.append σ.subst fun f => fds (f.cast ho)) (fun f => recFds (f.cast hr))
          (v.cast (by omega)) =
        Fin.append (Fin.append σ.subst fds) recFds v := by
    rintro _ _ rfl rfl fds recFds v
    rfl
  exact hcore hEq.1 hEq.2 inst.fds inst.recFds v

theorem map_fieldsHom_baseVar (v : Var Γ₁.as.len) :
    (Tm E ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h σ hps)).op
        (Tm.varLabel (CtxCat.allCtorFields h (.inr a) ca) (allBaseVar h (.inr a) ca v)) =
      (Tm E ℓ).map (RawCtx.toCtx.map σ).op (Tm.varLabel Γ₁ v) := by
  rw [fieldsHom, RawCtx.toCtx.map_comp, op_comp, Functor.map_comp_apply,
    map_castEndFieldsHom_baseVar]
  exact inst.toCtorInstance.map_fieldsHom_baseVar (h.auxIndData a) σ
    (fun q => by simp [Inductive.auxParams_subst, hps]) v

theorem map_fieldsHom_fieldVar (i : Fin (allCtorHead E η (.inr a) ca).arity) :
    (Tm E ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h σ hps)).op
        (Tm.varLabel (CtxCat.allCtorFields h (.inr a) ca) (allFieldVar h (.inr a) ca i)) =
      inst.typed.names i := by
  rw [fieldsHom, RawCtx.toCtx.map_comp, op_comp, Functor.map_comp_apply,
    map_castEndFieldsHom_fieldVar]
  exact inst.toCtorInstance.map_fieldsHom_fieldVar (h.auxIndData a) σ
    (fun q => by simp [Inductive.auxParams_subst, hps]) i

end Subst

variable (h : RecData Γ₁ η ls l ps ms mins) (σ : Γ₂.as ⟶ Γ₁.as)
  (hps : ∀ p, (ps p).subst σ.subst = ps₂ p)

noncomputable def «section» : CtorSection h (.inr a) ca (RawCtx.toCtx.map σ) where
  hom := RawCtx.toCtx.map (inst.fieldsHom h.toIndData σ hps)
  base := inst.map_fieldsHom_baseVar h.toIndData σ hps

@[simp] theorem names_section : (inst.section h σ hps).names = inst.typed.names :=
  funext (inst.map_fieldsHom_fieldVar h.toIndData σ hps)

variable {ms₂ : ι.SortIdx → Expr ζ ℓ Γ₂.as.len}
  {mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₂.as.len}
  (hms : ∀ t, (ms t).subst σ.subst = ms₂ t)
  (hmins : ∀ t c, (mins t c).subst σ.subst = mins₂ t c)

include hps hms

include hmins in
theorem ih_fieldsSubst (f : Fin (ι.auxCtors a ca).nIhs) :
    (genericIH h.toIndData l ms mins (.inr a) ca f).subst (inst.fieldsSubst σ) =
      inst.ih l ms₂ mins₂ f := by
  simp [genericIH, ih, generic, fieldsSubst, AuxCtorSig.fieldParams, AuxCtorSig.fieldOrdinary,
    AuxCtorSig.fieldRecursive, Inductive.auxIotaIHs, hps, hms, hmins]

theorem ihType_fieldsSubst (f : Fin (ι.auxCtors a ca).nIhs) :
    (genericIHType h.toIndData ms (.inr a) ca f).subst (inst.fieldsSubst σ) =
      (((E.get η).block.auxSorts a).ctors ca).ihTypeWith η ls ps₂ ms₂ inst.fds inst.recFds f := by
  simp [genericIHType, AuxCtor.ihType, fieldsSubst, AuxCtorSig.fieldParams,
    AuxCtorSig.fieldOrdinary, AuxCtorSig.fieldRecursive, hps, hms]

include hmins in
theorem ihName_section (h₂ : RecData Γ₂ η ls l ps₂ ms₂ mins₂)
    (f : Fin (ι.auxCtors a ca).nIhs) :
    (inst.section h σ hps).ihName f = inst.ihName h₂ f := by
  change (Tm E ℓ).map (RawCtx.toCtx.map (inst.fieldsHom h.toIndData σ hps)).op
    (Tm.label (CtxCat.allCtorFields h.toIndData (.inr a) ca).as (genericIH_typed h (.inr a) ca f)) =
      Tm.label Γ₂.as (inst.ih_typed h₂ f)
  rw [Tm.map_label]
  congr 1
  · rw [inst.fieldsHom_subst]
    exact inst.ihType_fieldsSubst h σ hps hms f
  · rw [inst.fieldsHom_subst]
    exact inst.ih_fieldsSubst h σ hps hms hmins f

end AuxCtorInstance

end Metalean.CoherentShape
