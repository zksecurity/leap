/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.Typing.NestedSupported
import Metalean.SetTheory.ZFC.Aczel.Universe

/-! # Family-only soundness (`DefeqNoRec`) and semantic independence lemmas -/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-! ## Semantic variable avoidance (`Expr.denote_eq_of_avoidsVar`) -/

private theorem all_finRange_iff {k : Nat} {f : Fin k → Bool} :
    (List.finRange k).all f = true ↔ ∀ i : Fin k, f i = true := by
  simp [List.all_eq_true]

theorem Expr.denote_eq_of_avoidsVar {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}}
    {ν : Param ℓ → Nat} :
    ∀ {n : Nat} {p : Var n → Bool} {e : Expr ζ ℓ n}
      {γ₁ γ₂ : Slots.{u} n},
      e.avoidsVar p = true →
      (∀ v, p v = false → γ₁ v = γ₂ v) →
      ε[ν; γ₁]⟦e⟧ = ε[ν; γ₂]⟦e⟧
  | _, p, .var v, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.not_eq_true'] at h
      exact hγ v h
  | _, _, .sort _, _, _, _, _ => rfl
  | _, _, .const _ _, _, _, _, _ => rfl
  | _, p, .ind η s ls ps is, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (h.1 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.2 i) hγ
  | _, p, .ctor η s c ls ps fds recFds, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (h.1.1 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.1.2 i) hγ
      · funext i; exact denote_eq_of_avoidsVar (h.2 i) hγ
  | _, p, .recr η s ls l ps ms mins is maj, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true, all_finRange_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hps, hmsL⟩, hmsR⟩, hminsL⟩, hminsR⟩, his⟩, hmaj⟩ := h
      simp only [Expr.denote]
      apply congrArg ε; congr 1
      · funext i; exact denote_eq_of_avoidsVar (hps i) hγ
      · funext t
        cases t with
        | inl s' => exact denote_eq_of_avoidsVar (hmsL s') hγ
        | inr a' => exact denote_eq_of_avoidsVar (hmsR a') hγ
      · funext t c
        cases t with
        | inl s' => exact denote_eq_of_avoidsVar (hminsL s' c) hγ
        | inr a' => exact denote_eq_of_avoidsVar (hminsR a' c) hγ
      · funext i; exact denote_eq_of_avoidsVar (his i) hγ
      · exact denote_eq_of_avoidsVar hmaj hγ
  | _, p, .quot η l α r, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotMk η l α r a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1 hγ,
        denote_eq_of_avoidsVar h.1.2 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotLift η l₁ l₂ α r β f h' a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1.1.1.1 hγ,
        denote_eq_of_avoidsVar h.1.1.1.1.2 hγ, denote_eq_of_avoidsVar h.1.1.1.2 hγ,
        denote_eq_of_avoidsVar h.1.1.2 hγ, denote_eq_of_avoidsVar h.1.2 hγ,
        denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .quotInd η l α r β f a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1.1.1.1 hγ,
        denote_eq_of_avoidsVar h.1.1.1.2 hγ, denote_eq_of_avoidsVar h.1.1.2 hγ,
        denote_eq_of_avoidsVar h.1.2 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .app f a, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote, denote_eq_of_avoidsVar h.1 hγ, denote_eq_of_avoidsVar h.2 hγ]
  | _, p, .lam t b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1 hγ]
      refine Aczel.lam_congr fun x _ => denote_eq_of_avoidsVar h.2 ?_
      intro v hv
      cases v using Fin.lastCases with
      | last => simp
      | cast v =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hv
        simpa [Slots.snoc] using hγ v hv
  | _, p, .forallE t b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1 hγ]
      refine Aczel.pi_congr fun x _ => denote_eq_of_avoidsVar h.2 ?_
      intro v hv
      cases v using Fin.lastCases with
      | last => simp
      | cast v =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hv
        simpa [Slots.snoc] using hγ v hv
  | _, p, .letE t v b, γ₁, γ₂, h, hγ => by
      simp only [avoidsVar, Bool.and_eq_true] at h
      simp only [Expr.denote]
      rw [denote_eq_of_avoidsVar h.1.2 hγ]
      refine denote_eq_of_avoidsVar h.2 ?_
      intro w hw
      cases w using Fin.lastCases with
      | last => simp
      | cast w =>
        simp only [liftVarMask, Fin.lastCases_castSucc] at hw
        simpa [Slots.snoc] using hγ w hw

/-! ## Semantic uniform self-occurrences (`Expr.denote_eq_of_selfUniform`) -/

theorem Expr.denote_eq_of_selfUniform {ζ₀ : Sigs} {ι : IndSig}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {ε₀ : Atom ζ₀ 0 → ZFSet.{u}}
    (hm₁ : AtomsMap (.step .refl) ε₀ ε₁)
    (hm₂ : AtomsMap (.step .refl) ε₀ ε₂)
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    (hself : ∀ s vis, ε₁ (.ind .here s ls vps vis) = ε₂ (.ind .here s ls vps vis))
    {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    {hn : ι.nparams ≤ n} {γ : Slots.{u} n}
    (hsu : e.SelfUniform hn)
    (hγ : ∀ p : Fin ι.nparams, γ ⟨p.val, by omega⟩ = vps p) :
    ε₁[γ]⟦e{ls}⟧ = ε₂[γ]⟦e{ls}⟧ := by
  induction e with
  | var _ => rfl
  | sort _ => rfl
  | const η _ =>
      cases η with
      | there η₀ =>
        simp only [Expr.inst_const, Expr.denote]
        exact (congrFun hm₁ (.const η₀ _)).trans (congrFun hm₂ (.const η₀ _)).symm
  | ind η s ls' ps is ihp ihi =>
      cases η with
      | here =>
        obtain ⟨⟨rfl, hps⟩, his⟩ := hsu
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
        have hls : InstLevel.inst ls (Level.param (ℓ := ι.nlevels)) = ls := funext fun _ => rfl
        have hvps : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = vps := by
          funext p; rw [hps p]; exact hγ p
        have hvps₂ : (fun p => ε₂[γ]⟦(ps p){ls}⟧) = vps := by
          funext p; rw [hps p]; exact hγ p
        have hvis : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
          funext fun i => ihi i (his i) hγ
        rw [hls, hvps, hvps₂, hvis]
        exact hself s _
      | there η₀ =>
        obtain ⟨hη, his⟩ := hsu
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
        have hvps : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ :=
          funext fun p => ihp p (hη p) hγ
        have hvis : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
          funext fun i => ihi i (his i) hγ
        rw [hvps, hvis]
        exact (congrFun hm₁ (.ind η₀ s _ _ _)).trans (congrFun hm₂ (.ind η₀ s _ _ _)).symm
  | ctor η s c ls' ps fds recFds ihp ihf ihr =>
      obtain ⟨hη, hps, hfds, hrecs⟩ := hsu
      cases η with
      | here => exact hη.elim
      | there η₀ =>
        simp only [Expr.inst_ctor, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) hγ,
            show (fun f => ε₁[γ]⟦(fds f){ls}⟧) = fun f => ε₂[γ]⟦(fds f){ls}⟧ from
              funext fun f => ihf f (hfds f) hγ,
            show (fun r => ε₁[γ]⟦(recFds r){ls}⟧) = fun r => ε₂[γ]⟦(recFds r){ls}⟧ from
              funext fun r => ihr r (hrecs r) hγ]
        exact (congrFun hm₁ (.ctor η₀ s c _ _ _ _)).trans (congrFun hm₂ (.ctor η₀ s c _ _ _ _)).symm
  | recr η s ls' l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
      obtain ⟨hη, hps, hms, hmins, his, hmaj⟩ := hsu
      cases η with
      | here => exact hη.elim
      | there η₀ =>
        simp only [Expr.inst_recr, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) hγ,
            show (fun t => ε₁[γ]⟦InstLevel.inst ls ms t⟧) = fun t => ε₂[γ]⟦InstLevel.inst ls ms t⟧ from
              funext fun t => ihm t (hms t) hγ,
            show (fun t c => ε₁[γ]⟦(mins t c){ls}⟧) = fun t c => ε₂[γ]⟦(mins t c){ls}⟧ from
              funext fun t => funext fun c => ihmin t c (hmins t c) hγ,
            show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
              funext fun i => ihi i (his i) hγ,
            ihmaj hmaj hγ]
        exact (congrFun hm₁ (.recr η₀ s _ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.recr η₀ s _ _ _ _ _ _ _)).symm
  | quot η l α r ihα ihr =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr⟩ := hsu
        simp only [Expr.inst_quot, Expr.denote, ihα hα hγ, ihr hr hγ]
        exact (congrFun hm₁ (.quot η₀ _ _ _)).trans (congrFun hm₂ (.quot η₀ _ _ _)).symm
  | quotMk η l α r a ihα ihr iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, ha⟩ := hsu
        simp only [Expr.inst_quotMk, Expr.denote, ihα hα hγ, ihr hr hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotMk η₀ _ _ _ _)).trans (congrFun hm₂ (.quotMk η₀ _ _ _ _)).symm
  | quotLift η l₁ l₂ α r β f h' a ihα ihr ihβ ihf ihh iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, hβ, hf, hh, ha⟩ := hsu
        simp only [Expr.inst_quotLift, Expr.denote,
          ihα hα hγ, ihr hr hγ, ihβ hβ hγ, ihf hf hγ, ihh hh hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotLift η₀ _ _ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.quotLift η₀ _ _ _ _ _ _ _ _)).symm
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
      cases η with
      | there η₀ =>
        obtain ⟨hα, hr, hβ, hf, ha⟩ := hsu
        simp only [Expr.inst_quotInd, Expr.denote,
          ihα hα hγ, ihr hr hγ, ihβ hβ hγ, ihf hf hγ, iha ha hγ]
        exact (congrFun hm₁ (.quotInd η₀ _ _ _ _ _ _)).trans
          (congrFun hm₂ (.quotInd η₀ _ _ _ _ _ _)).symm
  | app f a ihf iha =>
      obtain ⟨hf, ha⟩ := hsu
      change Aczel.app ε₁[γ]⟦f{ls}⟧ ε₁[γ]⟦a{ls}⟧ = Aczel.app ε₂[γ]⟦f{ls}⟧ ε₂[γ]⟦a{ls}⟧
      rw [ihf hf hγ, iha ha hγ]
  | lam t b iht ihb =>
      obtain ⟨ht, hb⟩ := hsu
      simp only [Expr.inst_lam, Expr.denote, iht ht hγ]
      exact Aczel.lam_congr fun x _ =>
        ihb (hn := by omega) hb (fun p => by
          have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
          simpa [Slots.snoc, Fin.snoc, hp] using hγ p)
  | forallE t b iht ihb =>
      obtain ⟨ht, hb⟩ := hsu
      simp only [Expr.inst_forallE, Expr.denote, iht ht hγ]
      exact Aczel.pi_congr fun x _ =>
        ihb (hn := by omega) hb (fun p => by
          have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
          simpa [Slots.snoc, Fin.snoc, hp] using hγ p)
  | letE t v b iht ihv ihb =>
      obtain ⟨_, hv, hb⟩ := hsu
      simp only [Expr.inst_letE, Expr.denote, ihv hv hγ]
      exact ihb (hn := by omega) hb (fun p => by
        have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt hn
        simpa [Slots.snoc, Fin.snoc, hp] using hγ p)

/-! ## Soundness of `DefeqNoRec` for any family-only assignment extending `m : Env.Model E₀` -/

private theorem soundness_noRec_constDF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    {k : ConstKind} {l : Nat} (η₀ : Head ζ₀ (.const k l)) (ls : Fin l → Level 0)
    {n : Nat} (γ : Slots.{u} n) :
    ε[γ] ⊨ (.const (.there η₀) ls : Expr (ζ₀.snoc (.inductive ι)) 0 n) ≡
      .const (.there η₀) ls :
      (((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}).wkClosed := by
  let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
  refine ⟨rfl, ?_⟩
  have hmem := m.sound.constMem η₀ ls
  have hhat : ε (.const (.there η₀) ls) = m.atoms (.const η₀ ls) := congrFun hatoms (.const η₀ ls)
  have hty : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
      (E₀.get η₀).constType.map step.sigs :=
    (Entry.constTypeNatTrans _ _).naturality_apply step.sigs (E₀.get η₀)
  simp only [Expr.denote, Expr.denote_wkClosed, hty, ← Expr.map_instL,
    Expr.denote_map step.sigs hatoms, hhat]
  exact hmem

private theorem soundness_noRec_delta {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    {l : Nat} (η₀ : Head ζ₀ (.const .def l)) (ls : Fin l → Level 0)
    {n : Nat} (γ : Slots.{u} n) :
    ε[γ] ⊨ (.const (.there η₀) ls : Expr (ζ₀.snoc (.inductive ι)) 0 n) ≡
      (((E₀.snoc (.inductive I)).get (.there η₀)).defValue{ls}).wkClosed :
      (((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}).wkClosed := by
  let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
  have hmem := m.sound.constMem η₀ ls
  have hdef := m.sound.defEq η₀ ls
  have hhat : ε (.const (.there η₀) ls) = m.atoms (.const η₀ ls) := congrFun hatoms (.const η₀ ls)
  have hty : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
      (E₀.get η₀).constType.map step.sigs :=
    (Entry.constTypeNatTrans _ _).naturality_apply step.sigs (E₀.get η₀)
  have hval : ((E₀.snoc (.inductive I)).get (.there η₀)).defValue =
      (E₀.get η₀).defValue.map step.sigs :=
    (Entry.defValueNatTrans _).naturality_apply step.sigs (E₀.get η₀)
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote, Expr.denote_wkClosed, hval, ← Expr.map_instL,
      Expr.denote_map step.sigs hatoms, hhat]
    exact hdef
  · simp only [Expr.denote, Expr.denote_wkClosed, hty, ← Expr.map_instL,
      Expr.denote_map step.sigs hatoms, hhat]
    exact hmem

private theorem soundness_noRec_eta {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n : Nat} {γ : Slots.{u} n} {e t : Expr ζ 0 n} {bt : Expr ζ 0 (n + 1)}
    (he : ε[γ] ⊨ e ≡ e : .forallE t bt) :
    ε[γ] ⊨ Expr.lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t bt := by
  have heq : ε[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ = ε[γ]⟦e⟧ := by
    simp only [Expr.denote, Expr.denote_wk, Fin.snoc_last]
    exact Aczel.lam_app he.mem
  exact ⟨heq, heq ▸ he.mem⟩

private theorem soundness_noRec_forallE {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n : Nat} {γ : Slots.{u} n} {t₁ t₂ : Expr ζ 0 n} {b₁ b₂ : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0}
    (ht : ε[γ] ⊨ t₁ ≡ t₂ : .sort l₁)
    (hbody : ∀ x ∈ ε[γ]⟦t₁⟧, ε[γ.snoc x] ⊨ b₁ ≡ b₂ : .sort l₂) :
    ε[γ] ⊨ .forallE t₁ b₁ ≡ .forallE t₂ b₂ : .sort (.imax l₁ l₂) := by
  refine ⟨?_, ?_⟩
  · change Aczel.pi _ _ = Aczel.pi _ _
    rw [← ht.eq]
    exact Aczel.pi_congr fun x hx => (hbody x hx).eq
  · change Aczel.pi _ _ ∈ S_ _
    rw [Level.eval_imax]
    refine pi_mem_sort_imax ht.mem fun x hx => ?_
    rw [app_map hx]
    exact (hbody x hx).mem

private theorem soundness_noRec_lam {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n : Nat} {γ : Slots.{u} n} {t₁ t₂ : Expr ζ 0 n} {b₁ b₂ bt : Expr ζ 0 (n + 1)}
    {l : Level 0}
    (ht : ε[γ] ⊨ t₁ ≡ t₂ : .sort l)
    (hbody : ∀ x ∈ ε[γ]⟦t₁⟧, ε[γ.snoc x] ⊨ b₁ ≡ b₂ : bt) :
    ε[γ] ⊨ .lam t₁ b₁ ≡ .lam t₂ b₂ : .forallE t₁ bt := by
  refine ⟨?_, ?_⟩
  · change Aczel.lam _ _ = Aczel.lam _ _
    rw [← ht.eq]
    exact Aczel.lam_congr fun x hx => (hbody x hx).eq
  · refine Aczel.lam_mem_piMap fun x hx => ?_
    rw [app_map hx]
    exact (hbody x hx).mem

private theorem soundness_noRec_app {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n : Nat} {γ : Slots.{u} n} {f₁ f₂ a₁ a₂ t : Expr ζ 0 n} {bt : Expr ζ 0 (n + 1)}
    (hf : ε[γ] ⊨ f₁ ≡ f₂ : .forallE t bt)
    (ha : ε[γ] ⊨ a₁ ≡ a₂ : t) :
    ε[γ] ⊨ .app f₁ a₁ ≡ .app f₂ a₂ : bt.inst a₁ := by
  refine ⟨congr(Aczel.app $hf.eq $ha.eq), ?_⟩
  simp only [Expr.denote_inst]
  have h := Aczel.app_mem hf.mem ha.mem
  rwa [app_map ha.mem] at h

private theorem soundness_noRec_beta {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n : Nat} {γ : Slots.{u} n} {e t : Expr ζ 0 n} {body bt : Expr ζ 0 (n + 1)}
    (he : ε[γ] ⊨ e ≡ e : t)
    (hbody : ε[γ.snoc ε[γ]⟦e⟧] ⊨ body ≡ body : bt) :
    ε[γ] ⊨ Expr.app (.lam t body) e ≡ body.inst e : bt.inst e := by
  have heq : ε[γ]⟦Expr.app (.lam t body) e⟧ = ε[γ]⟦body.inst e⟧ := by
    simp only [Expr.denote, Expr.denote_inst]
    exact Aczel.app_lam he.mem
  exact ⟨heq, by rw [heq, Expr.denote_inst, Expr.denote_inst]; exact hbody.mem⟩

private theorem inductiveRules_of_noRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι₁ : IndSig}
    {I : Inductive ζ₀ ι} (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι₁)}
    {k : HeadRuleKind} (hk : k ≠ .indDF)
    (hK : HeadRuleSet.noRec.allow η k)
    (ls : Fin ι₁.nlevels → Level 0) :
    Inductive.SemRules (E₀.snoc (.inductive I)) ε ![] η ls := by
  cases η with
  | here => exact (hk hK).elim
  | there η₀ =>
    let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
    exact m.sound.inductiveRules η₀ ls step hatoms

private theorem quotientRules_of_snoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    (I : Inductive ζ₀ ι) (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) :
    Quot.SemRules ε ![] η ((E₀.snoc (.inductive I)).get η).eqHead := by
  cases η with
  | there η₀ =>
    let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
    exact ((m.sound.quotientRules η₀).map step hatoms).rules .refl
      (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a))

theorem soundness_noRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls vps vis, ε (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) 0 0 n}
    {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (h : DefeqNoRec E₀ I Γ e₁ e₂ t) :
    ∀ γ : Slots.{u} n, ε[![]] ⊨ γ : Γ → ε[γ] ⊨ e₁ ≡ e₂ : t := by
  let step : E₀.as ⟶ (E₀.snoc (.inductive I)).as := .step .refl
  intro γ hρ
  induction h with
  | var _ => exact ⟨rfl, hρ _⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | sortDF =>
    exact ⟨rfl, by simp only [Expr.denote, Level.eval_succ]; exact sort_mem_succ _⟩
  | defeqDF _ _ iht ihe =>
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩
  | forallEDF _ _ _ iht ihbody _ =>
    exact soundness_noRec_forallE (iht γ hρ) fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
  | lamDF _ _ _ _ _ iht _ _ ihbody _ =>
    exact soundness_noRec_lam (iht γ hρ) fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
  | appDF _ _ _ _ _ _ _ ihf iha _ =>
    exact soundness_noRec_app (ihf γ hρ) (iha γ hρ)
  | @beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    exact soundness_noRec_beta he (ihbody (γ.snoc _) (hρ.snoc he.mem))
  | zeta _ _ _ _ _ _ _ ihbody =>
    have hbody := ihbody γ hρ
    exact ⟨(Expr.denote_inst γ _ _).symm, (Expr.denote_inst γ _ _) ▸ hbody.mem⟩
  | eta _ _ _ _ _ _ _ _ _ ihe =>
    exact soundness_noRec_eta (ihe γ hρ)
  | @constDF _ _ _ _ η ls _ _ hK _ =>
    cases η with
    | there η₀ => exact soundness_noRec_constDF m hatoms η₀ ls γ
  | @indDF _ _ ι₁ η s ls ps₁ ps₂ is₁ is₂ _ _ hK ihps ihis =>
    cases η with
    | here =>
      refine ⟨?_, ?_⟩
      · simp only [Expr.denote]
        rw [funext fun p => (ihps p γ hρ).eq, funext fun i => (ihis i γ hρ).eq]
      · exact hself s ls _ _
    | there η₀ =>
      exact (m.sound.inductiveRules η₀ ls step hatoms).ind (fun p => ihps p γ hρ) (fun i => ihis i γ hρ)
  | @ctorDF _ _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihfields ihrecFields _ _ _ =>
    exact (inductiveRules_of_noRec m hatoms (by decide) hK ls).ctor
      (fun p => ihps p γ hρ) (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @recrDF _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ _ _ hallowed _ _ _ _ _ _ hK ihps ihms ihmins ihis ihmaj _ =>
    exact (inductiveRules_of_noRec m hatoms (by decide) hK ls).recr hallowed
      (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
      (fun i => ihis i γ hρ) (ihmaj γ hρ)
  | @iota _ _ _ _ _ _ ls _ _ _ _ _ _ hallowed _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    exact (inductiveRules_of_noRec m hatoms (by decide) hK ls).iota hallowed
      (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
      (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @auxIota _ _ _ _ _ _ ls _ _ _ _ _ _ hallowed _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    exact (inductiveRules_of_noRec m hatoms (by decide) hK ls).auxIota hallowed
      (fun p => ihps p γ hρ) (fun s => ihms s γ hρ) (fun s c => ihmins s c γ hρ)
      (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ)
  | @etaStruct _ _ _ _ _ _ ls _ _ _ hstruct _ _ _ hK ihps ihmaj _ =>
    exact (inductiveRules_of_noRec m hatoms (by decide) hK ls).etaStruct hstruct
      (fun p => ihps p γ hρ) (ihmaj γ hρ)
  | @quotDF _ _ _ η _ _ _ _ _ _ _ _ ihα ihr =>
    exact (quotientRules_of_snoc I m hatoms η).quot (ihα γ hρ) (ihr γ hρ)
  | @quotMkDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ ihα ihr iha =>
    exact (quotientRules_of_snoc I m hatoms η).quotMk (ihα γ hρ) (ihr γ hρ) (iha γ hρ)
  | quotLiftDF _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact (quotientRules_of_snoc I m hatoms ‹Head _ (.quot _)›).quotLift
      (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
  | quotIndDF _ _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact (quotientRules_of_snoc I m hatoms ‹Head _ (.quot _)›).quotInd
      (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (iha γ hρ)
  | quotIota _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    exact (quotientRules_of_snoc I m hatoms ‹Head _ (.quot _)›).quotIota
      (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
      (ihlhs γ hρ) (ihrhs γ hρ)
  | @delta _ _ _ η ls _ _ _ hK _ _ =>
    cases η with
    | there η₀ => exact soundness_noRec_delta m hatoms η₀ ls γ

theorem typeEq_noRec_denote {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls vps vis, ε (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) 0 0 n}
    {t₁ t₂ : Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (h : TypeEqNoRec E₀ I Γ t₁ t₂)
    (γ : Slots.{u} n) (hρ : ε[![]] ⊨ γ : Γ) :
    ε[γ]⟦t₁⟧ = ε[γ]⟦t₂⟧ := by
  induction h with
  | single h =>
    obtain ⟨_, hd⟩ := h
    exact (soundness_noRec m hatoms hself hd γ hρ).eq
  | tail _ h ih =>
    obtain ⟨_, hd⟩ := h
    exact ih.trans (soundness_noRec m hatoms hself hd γ hρ).eq

end Metalean
