/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Recursor
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {s : ι.SortIdx}
  (E : Env ζ) (η : Head ζ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
  (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n)
  (is : Fin (ι.allNindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)

def Inductive.recrSubst :
    Subst ζ ℓ (ι.recrEnd s) n :=
  Fin.snoc
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (Fin.append ps (fun t => ms (.inl t)))
            (fun a => ms (.inr a)))
          (fun tag => let ⟨s₁, c⟩ := Fin.decodeSigma ι.nctors tag; mins (.inl s₁) c))
        (fun tag => let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag; mins (.inr a) c))
      is)
    maj

@[simp] theorem Inductive.recrSubst_param (param : Fin ι.nparams) :
    Inductive.recrSubst ps ms mins is maj
      (IndSig.RecrBinder.param (s := s) param).resolve = ps param := by
  simp [Inductive.recrSubst, IndSig.RecrBinder.resolve]

@[simp] theorem Inductive.recrSubst_motive (t : ι.SortIdx) :
    Inductive.recrSubst ps ms mins is maj
      (IndSig.RecrBinder.motive (s := s) t).resolve = ms t := by
  cases t <;> simp [Inductive.recrSubst, IndSig.RecrBinder.resolve]

@[simp] theorem Inductive.recrSubst_case (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Inductive.recrSubst ps ms mins is maj
      (IndSig.RecrBinder.case (s := s) t c).resolve = mins t c := by
  cases t with
  | inl s₁ =>
    dsimp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.casesEnd, Inductive.recrSubst]
    simp only [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
    rw [Fin.decodeSigma_encodeSigma]
  | inr a =>
    dsimp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.casesEnd, Inductive.recrSubst]
    simp only [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
    rw [Fin.decodeSigma_encodeSigma]

@[simp] theorem Inductive.recrSubst_index (index : Fin (ι.allNindices s)) :
    Inductive.recrSubst ps ms mins is maj
      (IndSig.RecrBinder.index index).resolve = is index := by
  dsimp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.casesEnd, Inductive.recrSubst]
  simp only [Fin.snoc_castSucc, Fin.append_right]

@[simp] theorem Inductive.recrSubst_major :
    Inductive.recrSubst ps ms mins is maj
      (IndSig.RecrBinder.major (s := s)).resolve = maj := by
  dsimp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.casesEnd, Inductive.recrSubst]
  simp only [Fin.snoc_last]

def Env.recrBinderType : IndSig.RecrBinder ι s → Expr ζ ℓ n
  | .param p => (E.get η).block.paramType ls ps p
  | .motive t => E.allMotiveType η ls ps l t
  | .case t c => E.allCaseFnType η ls ps ms t c
  | .index i => E.allIndexType η ls s ps is i
  | .major => (E.get η).block.sortType η s ls ps is

theorem Env.allRecrTele_get_subst (b : IndSig.RecrBinder ι s) :
    (Ctx.get b.resolve (E.allRecrTele η s ls l)).subst (Inductive.recrSubst ps ms mins is maj) =
      E.recrBinderType η ls l ps ms is b := by
  cases b with
  | param param =>
    dsimp only [IndSig.RecrBinder.resolve, recrBinderType, IndSig.motivesEnd, IndSig.casesEnd]
    unfold allRecrTele
    rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by simp; omega)), Fin.castLT_castSucc,
      Ctx.get_append, Ctx.get_append, Ctx.get_append, Ctx.get_append, Ctx.get_append,
      Inductive.params_get]
    simp [Expr.wk_subst, Expr.wkN_eq_subst, Ren.wkN]
    congr 1; funext p
    simp [Inductive.recrSubst]
  | motive t =>
    cases t with
    | inl s₁ =>
      dsimp only [IndSig.RecrBinder.resolve, recrBinderType, IndSig.motivesEnd, IndSig.casesEnd]
      unfold allRecrTele
      rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by simp; omega)), Fin.castLT_castSucc,
        Ctx.get_append, Ctx.get_append, Ctx.get_append, Ctx.get_append,
        primaryMotiveBinders, Ctx.get_append_ofTypes]
      simp [Expr.wk_subst, Expr.wkN_eq_subst, Ren.wkN]
      congr 1; funext p
      simp [Inductive.recrSubst]
    | inr a =>
      dsimp only [IndSig.RecrBinder.resolve, recrBinderType, IndSig.motivesEnd, IndSig.casesEnd]
      unfold allRecrTele
      rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by simp; omega)), Fin.castLT_castSucc,
        Ctx.get_append, Ctx.get_append, Ctx.get_append,
        auxMotiveBinders, Ctx.get_append_ofTypes]
      simp [Expr.wk_subst, Expr.wkN_eq_subst, Ren.wkN]
      congr 1; funext p
      simp [Inductive.recrSubst]
  | case t c =>
    cases t with
    | inl s₁ =>
      dsimp only [IndSig.RecrBinder.resolve, recrBinderType, IndSig.motivesEnd, IndSig.casesEnd]
      unfold allRecrTele
      rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by
        simpa [Fin.val_castSucc] using (Fin.castAdd (ι.allNindices s)
          (Fin.castAdd (Fin.sum ι.auxNctors)
            (Fin.natAdd (ι.nparams + ι.nsorts + ι.nnested) (Fin.encodeSigma ι.nctors ⟨s₁, c⟩)))).isLt)),
        Fin.castLT_castSucc,
        Ctx.get_append, Ctx.get_append, primaryCaseBinders, Ctx.get_append_ofTypes,
        Fin.decodeSigma_encodeSigma]
      simp [Expr.wk_subst, Expr.wkN_eq_subst, Ren.wkN]
      congr 1
      · funext p; simp [Inductive.recrSubst]
      · funext u; cases u <;> simp [Inductive.recrSubst, Subst.comp, Subst.precomp, Subst.wk]
    | inr a =>
      dsimp only [IndSig.RecrBinder.resolve, recrBinderType, IndSig.motivesEnd, IndSig.casesEnd]
      unfold allRecrTele
      rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by
        simpa [Fin.val_castSucc] using (Fin.castAdd (ι.allNindices s)
          (Fin.natAdd (ι.nparams + ι.nsorts + ι.nnested + Fin.sum ι.nctors)
            (Fin.encodeSigma ι.auxNctors ⟨a, c⟩))).isLt)),
        Fin.castLT_castSucc,
        Ctx.get_append, auxCaseBinders, Ctx.get_append_ofTypes,
        Fin.decodeSigma_encodeSigma]
      simp [Expr.wk_subst, Expr.wkN_eq_subst, Ren.wkN]
      congr 1
      · funext p; simp [Inductive.recrSubst]
      · funext u; cases u <;> simp [Inductive.recrSubst, Subst.comp, Subst.precomp, Subst.wk]
  | index index =>
    dsimp only [IndSig.RecrBinder.resolve, recrBinderType]
    unfold allRecrTele
    rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (Fin.natAdd ι.casesEnd index).isLt),
      Expr.wk_subst, Fin.castLT_castSucc, E.allIndexTele_get]
    simp only [Env.allIndexType_subst]
    congr 2
    · funext p
      simp only [Expr.wkN_eq_rename, Expr.rename.var, Expr.subst_var]
      exact Inductive.recrSubst_param ps ms mins is maj p
    · exact funext (Inductive.recrSubst_index ps ms mins is maj)
  | major =>
    dsimp only [IndSig.RecrBinder.resolve, recrBinderType]
    unfold allRecrTele
    rw [Ctx.get_last, Expr.wk_subst, Inductive.sortType_subst]
    congr 2
    · funext p
      simp only [Expr.wkN_eq_rename, Expr.rename.var, Expr.subst_var]
      exact Inductive.recrSubst_param ps ms mins is maj p
    · exact funext (Inductive.recrSubst_index ps ms mins is maj)

@[simp] theorem IndSig.recrBody_subst :
    (ι.recrBody s).subst
        (Inductive.recrSubst ps ms mins is maj) =
      Inductive.motiveResult (ms s) is maj := by
  simp only [recrBody, Inductive.motiveResult_subst, Expr.subst_var]
  exact congr(Inductive.motiveResult $(Inductive.recrSubst_motive ps ms mins is maj s)
    $(funext (Inductive.recrSubst_index ps ms mins is maj)) $(Inductive.recrSubst_major ps ms mins is maj))

open IndSig

variable {E η ls l} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : ι.SortIdx → Expr ζ ℓ n}
  {mins₁ mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}

@[elab_as_elim]
theorem Env.forall_recrSubst
    {motive : Fin (ι.recrEnd s) → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop}
    (hps : ∀ p, motive (RecrBinder.param p).resolve (ps₁ p) (ps₂ p)
      ((E.get η).block.paramType ls ps₁ p))
    (hms : ∀ t, motive (RecrBinder.motive t).resolve (ms₁ t) (ms₂ t)
      (E.allMotiveType η ls ps₁ l t))
    (hmins : ∀ t c, motive (RecrBinder.case t c).resolve (mins₁ t c) (mins₂ t c)
      (E.allCaseFnType η ls ps₁ ms₁ t c))
    (his : ∀ i, motive (RecrBinder.index i).resolve (is₁ i) (is₂ i)
      (E.allIndexType η ls s ps₁ is₁ i))
    (hmaj : motive RecrBinder.major.resolve maj₁ maj₂
      ((E.get η).block.sortType η s ls ps₁ is₁))
    (v : Fin (ι.recrEnd s)) :
    motive v (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ v)
      (Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂ v)
      ((Ctx.get v (E.allRecrTele η s ls l)).subst
        (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁)) := by
  obtain ⟨b, rfl⟩ := RecrBinder.resolve_surjective v
  rw [allRecrTele_get_subst]
  cases b with
  | param p =>
    rw [Inductive.recrSubst_param, Inductive.recrSubst_param]; exact hps p
  | motive t =>
    rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]; exact hms t
  | case t c =>
    rw [Inductive.recrSubst_case, Inductive.recrSubst_case]; exact hmins t c
  | index i =>
    rw [Inductive.recrSubst_index, Inductive.recrSubst_index]; exact his i
  | major =>
    rw [Inductive.recrSubst_major, Inductive.recrSubst_major]; exact hmaj

@[elab_as_elim]
theorem Inductive.forall_recrSubst_image {motive : Expr ζ ℓ n → Prop} (hps : ∀ p, motive (ps₁ p))
    (hms : ∀ t, motive (ms₁ t)) (hmins : ∀ t c, motive (mins₁ t c)) (his : ∀ i, motive (is₁ i))
    (hmaj : motive maj₁) (v : Fin (ι.recrEnd s)) :
    motive (recrSubst ps₁ ms₁ mins₁ is₁ maj₁ v) := by
  obtain ⟨b, rfl⟩ := RecrBinder.resolve_surjective v
  cases b with
  | param p => rw [recrSubst_param]; exact hps p
  | motive t => rw [recrSubst_motive]; exact hms t
  | case t c => rw [recrSubst_case]; exact hmins t c
  | index i => rw [recrSubst_index]; exact his i
  | major => rw [recrSubst_major]; exact hmaj

theorem Inductive.recrSubst_comp {m : Nat} (σ : Subst ζ ℓ n m) :
    Subst.comp (recrSubst ps₁ ms₁ mins₁ is₁ maj₁) σ =
      recrSubst (fun p => (ps₁ p).subst σ) (fun t => (ms₁ t).subst σ)
        (fun t c => (mins₁ t c).subst σ) (fun i => (is₁ i).subst σ) (maj₁.subst σ) := by
  unfold recrSubst
  refine (Fin.comp_snoc (Expr.subst σ) _ _).trans ?_
  simp [Function.comp_def, Fin.append_comp]

theorem Inductive.recrSubst_vars :
    recrSubst (fun p => .var (RecrBinder.param p).resolve) (fun t => .var (RecrBinder.motive t).resolve)
      (fun t c => .var (RecrBinder.case (s := s) t c).resolve)
      (fun i => .var (RecrBinder.index i).resolve) (.var RecrBinder.major.resolve) =
      (Subst.id : Subst ζ ℓ (ι.recrEnd s) (ι.recrEnd s)) := by
  funext v
  obtain ⟨b, rfl⟩ := RecrBinder.resolve_surjective v
  cases b with
  | param p => exact recrSubst_param ..
  | motive t => exact recrSubst_motive ..
  | case t c => exact recrSubst_case ..
  | index i => exact recrSubst_index ..
  | major => exact recrSubst_major ..

end Metalean
