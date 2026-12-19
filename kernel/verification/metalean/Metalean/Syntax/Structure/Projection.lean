/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Inductive

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {I : Inductive ζ ι}
  (h : I.IsStructure s c)
  (η : Head ζ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n)
  (ms : ι.SortIdx → Expr ζ ℓ n)
  (f : Fin (ι.ctors s c).nfields)
  (maj : Expr ζ ℓ n)
  (σ : Subst ζ ℓ n m)
  (cut : Nat)

@[simp] theorem IsStructure.projTypeWith_subst
    (previous : Fin f.val → Expr ζ ℓ n)
    (σ : Subst ζ ℓ n m) :
    (projTypeWith I ls ps f previous).subst σ =
      projTypeWith I ls (fun param => (ps param).subst σ)
        f fun prior => (previous prior).subst σ := by
  simp [projTypeWith]

@[simp] theorem IsStructure.siblingMotiveBody_subst (type : Expr ζ ℓ n) (k : Nat) (σ : Subst ζ ℓ n m) :
    (IsStructure.siblingMotiveBody type k).subst (σ.liftN k) =
      IsStructure.siblingMotiveBody (type.subst σ) k := by
  simp [IsStructure.siblingMotiveBody, Expr.wk_subst_lift]

@[simp] theorem IsStructure.siblingMotiveBody_subst_append {k : Nat} (type : Expr ζ ℓ n)
    (xs : Fin k → Expr ζ ℓ n) :
    (IsStructure.siblingMotiveBody type k).subst (Fin.append Subst.id xs) =
      .forallE type type.wk := by
  unfold IsStructure.siblingMotiveBody
  simp only [Expr.subst_forallE, Expr.wkN_eq_rename]
  have h1 : (type.rename (Ren.wkN k)).subst (Fin.append Subst.id xs) = type := by
    rw [Expr.rename_subst]
    have hcomp : Subst.precomp (Fin.append Subst.id xs) (Ren.wkN k) = Subst.id := by
      funext v; simp [Subst.precomp, Ren.wkN, Fin.append_left]
    rw [hcomp, Expr.subst_id]
  have h2 : ((type.rename (Ren.wkN k)).wk).subst (Subst.lift (Fin.append Subst.id xs)) = type.wk := by
    rw [Expr.wk_subst_lift, h1]
  rw [h1, h2]

@[simp] theorem IsStructure.siblingCaseBody_subst (type : Expr ζ ℓ n) (nf nr : Nat)
    (σ : Subst ζ ℓ n m) :
    (IsStructure.siblingCaseBody type nf nr).subst (((σ.liftN nf).liftN nr).liftN nr) =
      IsStructure.siblingCaseBody (type.subst σ) nf nr := by
  simp [IsStructure.siblingCaseBody]

include h

theorem IsStructure.projection_subst :
    (h.projection η ls ps f maj).map (Expr.subst σ) (Expr.subst σ) =
      h.projection η ls (fun param => (ps param).subst σ)
        f (maj.subst σ) := by
  induction f using Fin.strong_induction_on generalizing n m with
  | h f ih =>
    have ihMajorTerm : ∀ previous : Fin f.val,
        ((h.projection η ls ps (previous.castLT (previous.isLt.trans f.isLt)) maj).2).subst σ =
          (h.projection η ls (fun param => (ps param).subst σ)
            (previous.castLT (previous.isLt.trans f.isLt)) (maj.subst σ)).2 :=
      fun previous => congrArg Prod.snd
        (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt ps maj σ)
    have ihMotiveTerm : ∀ previous : Fin f.val,
        ((h.projection (n := n + ι.nindices s + 1) η ls
          (fun param => (ps param).wkN (ι.nindices s + 1))
          (previous.castLT (previous.isLt.trans f.isLt))
          (.var (Fin.last (n + ι.nindices s)))).2).subst (σ.liftN (ι.nindices s + 1)) =
          (h.projection (n := m + ι.nindices s + 1) η ls
            (fun param => ((ps param).subst σ).wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (m + ι.nindices s)))).2 := by
      intro previous
      have h1 := congrArg Prod.snd
        (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt
          (fun param => (ps param).wkN (ι.nindices s + 1))
          (.var (Fin.last (n + ι.nindices s))) (σ.liftN (ι.nindices s + 1)))
      simpa using h1
    have hprojTypeSubst : (h.projType η ls ps f maj).subst σ =
        h.projType η ls (fun param => (ps param).subst σ) f (maj.subst σ) := by
      rw [projType, projection, projType, projection]
      dsimp only
      rw [projTypeWith_subst]
      congr 1; funext previous; exact ihMajorTerm previous
    have hms : ∀ other : ι.SortIdx,
        (h.projectionMotives η ls ps f maj other).subst σ =
          h.projectionMotives η ls (fun param => (ps param).subst σ) f (maj.subst σ) other := by
      intro other
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · simp only [projectionMotives, hEq, ↓reduceIte, Ctx.lam_subst, projTypeWith_subst, projTerm,
            Inductive.motiveTele_subst, Expr.wkN_subst]
          congr 2; funext previous; exact ihMotiveTerm previous
        · simp only [projectionMotives, hEq, ↓reduceIte, Ctx.lam_subst, siblingMotiveBody_subst,
            hprojTypeSubst, Inductive.motiveTele_subst]
    refine Prod.ext hprojTypeSubst ?_
    change (h.projTerm η ls ps f maj).subst σ =
      h.projTerm η ls (fun param => (ps param).subst σ) f (maj.subst σ)
    rw [projTerm_eq_recr, projTerm_eq_recr]
    simp only [Expr.subst_recr]
    congr 1
    · funext other; exact hms other
    · funext other otherCtor
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · subst other
          have hc := h.ctor_unique otherCtor; subst otherCtor
          simp only [projectionCases, ↓reduceDIte]
          rw [Ctx.lam_subst₃]
          change Ctx.lam
              (((ι.ctors s c).caseOrdinary f).subst ((ι.ctors s c).liftCaseSubst σ)) _ = _
          simp [hms]
        · simp only [projectionCases, hEq, ↓reduceDIte]
          rw [Ctx.lam_subst₃]
          simp [siblingCaseBody_subst, hprojTypeSubst, hms]
    · exact funext h.no_indices.elim

theorem IsStructure.motiveTeleHead :
    Expr.ind η s ls
        (fun param => (ps param).wkN (ι.nindices s))
        (fun index => .var ⟨n + index.val, by omega⟩) ≍
      Expr.ind η s ls ps h.indices := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  have hps : (fun param => (ps param).wkN (ι.nindices s)) ≍ ps := by
    refine Function.hfunext rfl ?_
    intro param param' hparam
    cases eq_of_heq hparam
    rw [hni]
    rfl
  have his :
      (fun index : Fin (ι.nindices s) =>
        (.var ⟨n + index.val, by omega⟩ : Expr ζ ℓ (n + ι.nindices s))) ≍
        (h.indices : Fin (ι.nindices s) → Expr ζ ℓ n) :=
    Function.hfunext rfl fun index => h.no_indices.elim index
  exact congr(Expr.ind (n := $(by omega)) $rfl $rfl $rfl $hps $his)

theorem IsStructure.foldr_indexTele
    {K : ∀ {k : Nat}, Expr ζ ℓ k → Expr ζ ℓ (k + 1) → Expr ζ ℓ k}
    {e₁ : Expr ζ ℓ (n + ι.nindices s)} {e₂ : Expr ζ ℓ n} (he : e₁ ≍ e₂) :
    Tele.foldr K e₁ (I.indexTele ls s ps) = e₂ := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  exact eq_of_heq
    (show Tele.foldr K e₁ (I.indexTele ls s ps) ≍ Tele.foldr K e₂ #t[] from
      congr(Tele.foldr (b := $(by omega)) $rfl $he
        $((I.indexTele ls s ps).heq_nil (by omega))))

theorem IsStructure.projectionMotiveLam :
    Ctx.lam
        (projTypeWith I ls
          (fun param => (ps param).wkN (ι.nindices s + 1)) f
          (fun previous => h.projTerm η ls
            (fun param => (ps param).wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (n + ι.nindices s)))))
        (I.motiveTele η ls ps s) =
      .lam (.ind η s ls ps h.indices)
        (projTypeWith I ls (fun param => (ps param).wk) f
          (fun previous => h.projTerm η ls
            (fun param => (ps param).wk)
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last n)))) := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  have hbody :
      projTypeWith I ls
          (fun param => (ps param).wkN (ι.nindices s + 1)) f
          (fun previous => h.projTerm η ls
            (fun param => (ps param).wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (n + ι.nindices s)))) ≍
        projTypeWith I ls (fun param => (ps param).wk) f
          (fun previous => h.projTerm η ls
            (fun param => (ps param).wk)
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last n))) := by
    have hps :
        (fun param => ((ps param).wkN (ι.nindices s)).wk) ≍
          (fun param => (ps param).wk) := by
      refine Function.hfunext rfl ?_
      intro param param' hparam
      cases eq_of_heq hparam
      rw [hni]
      rfl
    have hmaj :
        (Expr.var (Fin.last (n + ι.nindices s)) :
            Expr ζ ℓ (n + ι.nindices s + 1)) ≍
          (Expr.var (Fin.last n) : Expr ζ ℓ (n + 1)) := by
      have hv : Fin.last (n + ι.nindices s) ≍ Fin.last n :=
        (Fin.heq_ext_iff (by omega)).2 (by simp; exact hni)
      exact congr(Expr.var (n := $(by omega)) $hv)
    congr 1
    · omega
    · refine Function.hfunext rfl ?_
      intro previous previous' hprevious
      cases eq_of_heq hprevious
      congr 1
      omega
  exact h.foldr_indexTele ls ps
    congr(Expr.lam (n := $(by omega)) $(h.motiveTeleHead η ls ps) $hbody)

theorem IsStructure.projectionMotives_self :
    h.projectionMotives η ls ps f maj (.inl s) =
      .lam (.ind η s ls ps h.indices)
        (h.projType η ls (fun p => (ps p).wk) f (.var (Fin.last n))) := by
  simp only [projectionMotives, ↓reduceIte]
  rw [h.projectionMotiveLam, projType, projection]
  rfl

theorem IsStructure.projectionMotives_other {other : Fin ι.nsorts} (hne : other ≠ s) :
    h.projectionMotives η ls ps f maj (.inl other) =
      Ctx.lam (IsStructure.siblingMotiveBody (h.projType η ls ps f maj) (ι.nindices other + 1))
        (I.motiveTele η ls ps other) := by
  simp only [projectionMotives, hne, ↓reduceIte]

theorem IsStructure.caseTeleOrdinary :
    I.caseTele η ls ps ms s c ≍
      (I.ctors s c).ordinaryFieldTele η ls ps := by
  have hnr := Fin.eq_zero_of_isEmpty (h.no_recursive s c)
  unfold Inductive.caseTele Ctor.fieldTele
  rw [Tele.append_assoc]
  refine HEq.trans ?_ (heq_of_eq (Tele.append_nil _))
  simp only [HAppend.hAppend]
  congr 1
  · omega
  · apply Tele.heq_nil
    omega

theorem IsStructure.caseOrdinaryField :
    ((ι.ctors s c).caseOrdinary f :
        Expr ζ ℓ
          (n + (ι.ctors s c).nfields +
            (ι.ctors s c).nrecFields +
            (ι.ctors s c).nrecFields)) ≍
      (Expr.boundVars n (ι.ctors s c).nfields 0 f :
        Expr ζ ℓ (n + (ι.ctors s c).nfields)) := by
  have hnr := Fin.eq_zero_of_isEmpty (h.no_recursive s c)
  simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
  congr 1
  · omega
  · exact (Fin.heq_ext_iff (by omega)).2 rfl

theorem IsStructure.projectionCases_self :
    h.projectionCases η ls ps f maj ms (.inl s) c =
      Ctx.lam (Expr.boundVars n (ι.ctors s c).nfields 0 f)
        ((I.ctors s c).ordinaryFieldTele η ls ps) := by
  simp only [projectionCases, ↓reduceDIte]
  have hnr := Fin.eq_zero_of_isEmpty (h.no_recursive s c)
  exact eq_of_heq (congr(Ctx.lam (n := $(by omega))
    $(h.caseOrdinaryField f) $(h.caseTeleOrdinary η ls ps ms)))

theorem IsStructure.projectionCases_other {other : Fin ι.nsorts} (hne : other ≠ s)
    (otherCtor : Fin (ι.nctors other)) :
    h.projectionCases η ls ps f maj ms (.inl other) otherCtor =
      Ctx.lam
        (IsStructure.siblingCaseBody (h.projType η ls ps f maj)
          (ι.ctors other otherCtor).nfields (ι.ctors other otherCtor).nrecFields)
        (I.caseTele η ls ps ms other otherCtor) := by
  simp only [projectionCases, hne, ↓reduceDIte]

theorem IsStructure.projType_eq_projTypeWith :
    h.projType η ls ps f maj =
      projTypeWith I ls ps f fun prior =>
        h.projTerm η ls ps (prior.castLE f.isLt.le) maj := by
  rw [projType, projection]
  rfl

theorem IsStructure.projType_eq :
    h.projType η ls ps f maj =
      (I.ctors s c).ordinaryFieldExpr ls ps
        (fun current => h.projTerm η ls ps current maj) f := by
  rw [projType, projection]
  rfl

@[simp] theorem IsStructure.projType_subst :
    (h.projType η ls ps f maj).subst σ =
      h.projType η ls (fun param => (ps param).subst σ)
        f (maj.subst σ) :=
  congrArg Prod.fst (h.projection_subst η ls ps f maj σ)

@[simp] theorem IsStructure.projTerm_subst :
    (h.projTerm η ls ps f maj).subst σ =
      h.projTerm η ls (fun param => (ps param).subst σ)
        f (maj.subst σ) :=
  congrArg Prod.snd (h.projection_subst η ls ps f maj σ)

theorem IsStructure.projectionMotives_subst (other : ι.SortIdx) :
    (h.projectionMotives η ls ps f maj other).subst σ =
      h.projectionMotives η ls (fun param => (ps param).subst σ) f (maj.subst σ) other := by
  have he := h.projTerm_subst η ls ps f maj σ
  rw [projTerm_eq_recr, projTerm_eq_recr] at he
  injection he with _ _ _ _ _ _ _ hms
  exact congrFun hms other

theorem IsStructure.projectionMotives_wkN (k : Nat) (other : ι.SortIdx) :
    (h.projectionMotives η ls ps f maj other).wkN k =
      h.projectionMotives η ls (fun param => (ps param).wkN k) f (maj.wkN k) other := by
  rw [Expr.wkN_eq_subst, h.projectionMotives_subst]
  congr 1
  · funext param
    rw [Expr.wkN_eq_subst]
  · rw [Expr.wkN_eq_subst]

theorem IsStructure.motiveType_self (l : Level ℓ) :
    I.motiveType η ls ps l s = .forallE (.ind η s ls ps h.indices) (.sort l) := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  have hsort : (Expr.sort l : Expr ζ ℓ (n + ι.nindices s + 1)) ≍
      (Expr.sort l : Expr ζ ℓ (n + 1)) :=
    congr(Expr.sort (n := $(by omega)) $rfl)
  exact h.foldr_indexTele ls ps
    congr(Expr.forallE (n := $(by omega)) $(h.motiveTeleHead η ls ps) $hsort)

@[simp] theorem IsStructure.rebuildTerm_subst :
    (h.rebuildTerm η ls ps maj).subst σ =
      h.rebuildTerm η ls (fun param => (ps param).subst σ)
        (maj.subst σ) := by
  simp only [rebuildTerm, Expr.subst_ctor]
  congr 1
  · funext f
    exact h.projTerm_subst η ls ps f maj σ
  · exact funext (h.no_recursive s c).elim

end Metalean.Inductive
