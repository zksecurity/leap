/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.NestedInductive
public import Metalean.SetSemantics.Consistency.NestedZero
public import Metalean.Typing.Map
import Metalean.Typing.Inversion
import Metalean.Typing.Inductive

/-!
# Global carrier, unified recursor, and `Env.Model.addNestedInductive`

Assembles the per-slice fixed points from `NestedInductive` (at positive valuations) and
`NestedZero` (at level-0 valuations) into the global `Env.Model (E₀.snoc (.inductive I))`
for a nested inductive block `I` (`ι.nnested ≠ 0`) certified by `I.NestedSupported₀ E₀`.
-/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

namespace NestedModel

/-! ## Section 5: Global Carrier, Transfer, and Unified Recursor -/

/-- Expression containing no recursor atom of the newly added inductive head `.here`. -/
inductive NoSelfRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} :
    {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ n → Prop
  | var {n : Nat} (v : Var n) : NoSelfRecr (.var v)
  | sort {n : Nat} (l : Level ℓ) : NoSelfRecr (.sort (n := n) l)
  | const {n : Nat} {kind nlevels} (η : Head (ζ₀.snoc (.inductive ι)) (.const kind nlevels))
      (ls : Fin nlevels → Level ℓ) : NoSelfRecr (.const (n := n) η ls)
  | ind {n : Nat} {ι'} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')) (s : Fin ι'.nsorts)
      (ls : Fin ι'.nlevels → Level ℓ)
      {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      (∀ p, NoSelfRecr (ps p)) → (∀ i, NoSelfRecr (is i)) →
      NoSelfRecr (.ind η s ls ps is)
  | ctor {n : Nat} {ι'} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')) (s : Fin ι'.nsorts)
      (c : Fin (ι'.nctors s)) (ls : Fin ι'.nlevels → Level ℓ)
      {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      (∀ p, NoSelfRecr (ps p)) → (∀ f, NoSelfRecr (fds f)) → (∀ r, NoSelfRecr (recFds r)) →
      NoSelfRecr (.ctor η s c ls ps fds recFds)
  | recr {n : Nat} {ι'} (η : Head ζ₀ (.inductive ι')) (s : ι'.SortIdx)
      (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ)
      {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {is : Fin (ι'.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
      {maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      (∀ p, NoSelfRecr (ps p)) → (∀ t, NoSelfRecr (ms t)) →
      (∀ t c, NoSelfRecr (mins t c)) → (∀ i, NoSelfRecr (is i)) → NoSelfRecr maj →
      NoSelfRecr (.recr (.there η) s ls l ps ms mins is maj)
  | quot {n : Nat} (η : Head (ζ₀.snoc (.inductive ι)) .quot) (l : Level ℓ)
      {α r : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      NoSelfRecr α → NoSelfRecr r → NoSelfRecr (.quot η l α r)
  | quotMk {n : Nat} (η : Head (ζ₀.snoc (.inductive ι)) .quot) (l : Level ℓ)
      {α r a : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      NoSelfRecr α → NoSelfRecr r → NoSelfRecr a → NoSelfRecr (.quotMk η l α r a)
  | quotLift {n : Nat} (η : Head (ζ₀.snoc (.inductive ι)) .quot) (l₁ l₂ : Level ℓ)
      {α r β f h a : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      NoSelfRecr α → NoSelfRecr r → NoSelfRecr β → NoSelfRecr f → NoSelfRecr h → NoSelfRecr a →
      NoSelfRecr (.quotLift η l₁ l₂ α r β f h a)
  | quotInd {n : Nat} (η : Head (ζ₀.snoc (.inductive ι)) .quot) (l : Level ℓ)
      {α r β f a : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      NoSelfRecr α → NoSelfRecr r → NoSelfRecr β → NoSelfRecr f → NoSelfRecr a →
      NoSelfRecr (.quotInd η l α r β f a)
  | app {n : Nat} {f a : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      NoSelfRecr f → NoSelfRecr a → NoSelfRecr (.app f a)
  | lam {n : Nat} {t : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {b : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} :
      NoSelfRecr t → NoSelfRecr b → NoSelfRecr (.lam t b)
  | forallE {n : Nat} {t : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {b : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} :
      NoSelfRecr t → NoSelfRecr b → NoSelfRecr (.forallE t b)
  | letE {n : Nat} {t v : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {b : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} :
      NoSelfRecr t → NoSelfRecr v → NoSelfRecr b → NoSelfRecr (.letE t v b)

theorem denote_eq_of_noSelfRecr {ζ₀ : Sigs} {ι : IndSig}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {ε₀ : Atom ζ₀ 0 → ZFSet.{u}}
    (hm₁ : AtomsMap (.step .refl) ε₀ ε₁)
    (hm₂ : AtomsMap (.step .refl) ε₀ ε₂)
    (hind : ∀ s ls vps vis, ε₁ (.ind .here s ls vps vis) = ε₂ (.ind .here s ls vps vis))
    (hctor : ∀ s c ls vps vfds vrecFds,
      ε₁ (.ctor .here s c ls vps vfds vrecFds) = ε₂ (.ctor .here s c ls vps vfds vrecFds))
    {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) 0 n} (h : NoSelfRecr e) (γ : Slots.{u} n) :
    ε₁[γ]⟦e⟧ = ε₂[γ]⟦e⟧ := by
  induction h with
  | var _ | sort _ => rfl
  | const η _ =>
    cases η with
    | there η₀ => exact (congrFun hm₁ (.const η₀ _)).trans (congrFun hm₂ (.const η₀ _)).symm
  | ind η s ls _ _ ihp ihi =>
    have hps : (fun p => ε₁[γ]⟦_⟧) = (fun p => ε₂[γ]⟦_⟧) := funext fun p => ihp p γ
    have his : (fun i => ε₁[γ]⟦_⟧) = (fun i => ε₂[γ]⟦_⟧) := funext fun i => ihi i γ
    cases η with
    | here => simp only [Expr.denote, hps, his]; exact hind s ls _ _
    | there η₀ =>
      simp only [Expr.denote, hps, his]
      exact (congrFun hm₁ (.ind η₀ s ls _ _)).trans (congrFun hm₂ (.ind η₀ s ls _ _)).symm
  | ctor η s c ls _ _ _ ihp ihf ihr =>
    have hps : (fun p => ε₁[γ]⟦_⟧) = (fun p => ε₂[γ]⟦_⟧) := funext fun p => ihp p γ
    have hfds : (fun f => ε₁[γ]⟦_⟧) = (fun f => ε₂[γ]⟦_⟧) := funext fun f => ihf f γ
    have hrecs : (fun r => ε₁[γ]⟦_⟧) = (fun r => ε₂[γ]⟦_⟧) := funext fun r => ihr r γ
    cases η with
    | here => simp only [Expr.denote, hps, hfds, hrecs]; exact hctor s c ls _ _ _
    | there η₀ =>
      simp only [Expr.denote, hps, hfds, hrecs]
      exact (congrFun hm₁ (.ctor η₀ s c ls _ _ _)).trans (congrFun hm₂ (.ctor η₀ s c ls _ _ _)).symm
  | recr η₀ s ls l _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.denote, funext fun p => ihp p γ, funext fun t => ihm t γ,
      funext fun t => funext fun c => ihmin t c γ, funext fun i => ihi i γ, ihmaj γ]
    exact (congrFun hm₁ (.recr η₀ s ls l _ _ _ _ _)).trans (congrFun hm₂ (.recr η₀ s ls l _ _ _ _ _)).symm
  | quot η l _ _ ihα ihr =>
    cases η with
    | there η₀ =>
      simp only [Expr.denote, ihα γ, ihr γ]
      exact (congrFun hm₁ (.quot η₀ l _ _)).trans (congrFun hm₂ (.quot η₀ l _ _)).symm
  | quotMk η l _ _ _ ihα ihr iha =>
    cases η with
    | there η₀ =>
      simp only [Expr.denote, ihα γ, ihr γ, iha γ]
      exact (congrFun hm₁ (.quotMk η₀ l _ _ _)).trans (congrFun hm₂ (.quotMk η₀ l _ _ _)).symm
  | quotLift η l₁ l₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha =>
    cases η with
    | there η₀ =>
      simp only [Expr.denote, ihα γ, ihr γ, ihβ γ, ihf γ, ihfn γ, iha γ]
      exact (congrFun hm₁ (.quotLift η₀ l₁ l₂ _ _ _ _ _ _)).trans (congrFun hm₂ (.quotLift η₀ l₁ l₂ _ _ _ _ _ _)).symm
  | quotInd η l _ _ _ _ _ ihα ihr ihβ ihf iha =>
    cases η with
    | there η₀ =>
      simp only [Expr.denote, ihα γ, ihr γ, ihβ γ, ihf γ, iha γ]
      exact (congrFun hm₁ (.quotInd η₀ l _ _ _ _ _)).trans (congrFun hm₂ (.quotInd η₀ l _ _ _ _ _)).symm
  | app _ _ ihf iha => simp only [Expr.denote, ihf γ, iha γ]
  | lam _ _ iht ihb =>
    simp only [Expr.denote, iht γ]
    exact Aczel.lam_congr fun x _ => ihb (γ.snoc x)
  | forallE _ _ iht ihb =>
    simp only [Expr.denote, iht γ]
    exact Aczel.pi_congr fun x _ => ihb (γ.snoc x)
  | letE _ _ _ _ ihv ihb =>
    simp only [Expr.denote, ihv γ]
    exact ihb (γ.snoc _)

theorem noSelfRecr_of_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : e.NoSelfCtorRecr) : NoSelfRecr e := by
  induction e with
  | var v => exact .var v
  | sort l => exact .sort l
  | const η ls => exact .const η ls
  | ind η s ls _ _ ihp ihi => exact .ind η s ls (fun p => ihp p (h.1 p)) (fun i => ihi i (h.2 i))
  | ctor η s c ls _ _ _ ihp ihf ihr =>
    cases η with
    | here => exact h.elim
    | there η₀ => exact .ctor (.there η₀) s c ls (fun p => ihp p (h.1 p)) (fun f => ihf f (h.2.1 f)) (fun r => ihr r (h.2.2 r))
  | recr η s ls l _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    cases η with
    | here => exact h.elim
    | there η₀ =>
      exact .recr η₀ s ls l (fun p => ihp p (h.1 p)) (fun t => ihm t (h.2.1 t))
        (fun t c => ihmin t c (h.2.2.1 t c)) (fun i => ihi i (h.2.2.2.1 i)) (ihmaj h.2.2.2.2)
  | quot η l _ _ ihα ihr => exact .quot η l (ihα h.1) (ihr h.2)
  | quotMk η l _ _ _ ihα ihr iha => exact .quotMk η l (ihα h.1) (ihr h.2.1) (iha h.2.2)
  | quotLift η l₁ l₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha =>
    exact .quotLift η l₁ l₂ (ihα h.1) (ihr h.2.1) (ihβ h.2.2.1) (ihf h.2.2.2.1) (ihfn h.2.2.2.2.1) (iha h.2.2.2.2.2)
  | quotInd η l _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd η l (ihα h.1) (ihr h.2.1) (ihβ h.2.2.1) (ihf h.2.2.2.1) (iha h.2.2.2.2)
  | app _ _ ihf iha => exact .app (ihf h.1) (iha h.2)
  | lam _ _ iht ihb => exact .lam (iht h.1) (ihb h.2)
  | forallE _ _ iht ihb => exact .forallE (iht h.1) (ihb h.2)
  | letE _ _ _ iht ihv ihb => exact .letE (iht h.1) (ihv h.2.1) (ihb h.2.2)

theorem noSelfRecr_map_step {ζ₀ : Sigs} {ι : IndSig} {ℓ n : Nat}
    (e : Expr ζ₀ ℓ n) : NoSelfRecr (e.map (.step (sig := .inductive ι) .refl)) := by
  induction e with
  | var v => exact .var v
  | sort l => exact .sort l
  | const η ls => exact .const _ ls
  | ind η s ls _ _ ihp ihi => exact .ind _ s ls ihp ihi
  | ctor η s c ls _ _ _ ihp ihf ihr => exact .ctor _ s c ls ihp ihf ihr
  | recr η s ls l _ _ _ _ _ ihp ihm ihmin ihi ihmaj => exact .recr η s ls l ihp ihm ihmin ihi ihmaj
  | quot η l _ _ ihα ihr => exact .quot _ l ihα ihr
  | quotMk η l _ _ _ ihα ihr iha => exact .quotMk _ l ihα ihr iha
  | quotLift η l₁ l₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha => exact .quotLift _ l₁ l₂ ihα ihr ihβ ihf ihfn iha
  | quotInd η l _ _ _ _ _ ihα ihr ihβ ihf iha => exact .quotInd _ l ihα ihr ihβ ihf iha
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

theorem noSelfRecr_instL {ζ₀ : Sigs} {ι : IndSig} {ℓ ℓ' n : Nat}
    (ls : Param ℓ → Level ℓ') {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : NoSelfRecr e) : NoSelfRecr (e{ls}) := by
  induction h with
  | var v => exact .var v
  | sort l => exact .sort _
  | const η _ => exact .const η _
  | ind η s _ _ _ ihp ihi => exact .ind η s _ ihp ihi
  | ctor η s c _ _ _ _ ihp ihf ihr => exact .ctor η s c _ ihp ihf ihr
  | recr η s _ _ _ _ _ _ _ ihp ihm ihmin ihi ihmaj => exact .recr η s _ _ ihp ihm ihmin ihi ihmaj
  | quot η _ _ _ ihα ihr => exact .quot η _ ihα ihr
  | quotMk η _ _ _ _ ihα ihr iha => exact .quotMk η _ ihα ihr iha
  | quotLift η _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha => exact .quotLift η _ _ ihα ihr ihβ ihf ihfn iha
  | quotInd η _ _ _ _ _ _ ihα ihr ihβ ihf iha => exact .quotInd η _ ihα ihr ihβ ihf iha
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

theorem noSelfRecr_rename {ζ₀ : Sigs} {ι : IndSig} {ℓ n m : Nat}
    (r : Var n → Var m) {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : NoSelfRecr e) : NoSelfRecr (e.rename r) := by
  induction h generalizing m with
  | var v => exact .var _
  | sort l => exact .sort l
  | const η ls => exact .const η ls
  | ind η s ls _ _ ihp ihi => exact .ind η s ls (fun p => ihp p r) (fun i => ihi i r)
  | ctor η s c ls _ _ _ ihp ihf ihr => exact .ctor η s c ls (fun p => ihp p r) (fun f => ihf f r) (fun r' => ihr r' r)
  | recr η s ls l _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    exact .recr η s ls l (fun p => ihp p r) (fun t => ihm t r) (fun t c => ihmin t c r) (fun i => ihi i r) (ihmaj r)
  | quot η l _ _ ihα ihr => exact .quot η l (ihα r) (ihr r)
  | quotMk η l _ _ _ ihα ihr iha => exact .quotMk η l (ihα r) (ihr r) (iha r)
  | quotLift η l₁ l₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha =>
    exact .quotLift η l₁ l₂ (ihα r) (ihr r) (ihβ r) (ihf r) (ihfn r) (iha r)
  | quotInd η l _ _ _ _ _ ihα ihr ihβ ihf iha => exact .quotInd η l (ihα r) (ihr r) (ihβ r) (ihf r) (iha r)
  | app _ _ ihf iha => exact .app (ihf r) (iha r)
  | lam _ _ iht ihb => exact .lam (iht r) (ihb (Ren.lift r))
  | forallE _ _ iht ihb => exact .forallE (iht r) (ihb (Ren.lift r))
  | letE _ _ _ iht ihv ihb => exact .letE (iht r) (ihv r) (ihb (Ren.lift r))

theorem noSelfRecr_wk {ζ₀ : Sigs} {ι : IndSig} {ℓ n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : NoSelfRecr e) : NoSelfRecr e.wk :=
  noSelfRecr_rename _ h

theorem noSelfRecr_wkN {ζ₀ : Sigs} {ι : IndSig} {ℓ n : Nat} (k : Nat)
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : NoSelfRecr e) : NoSelfRecr (e.wkN k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact noSelfRecr_wk ih

theorem noSelfRecr_ctx_of_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ a b : Nat}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    (h : Δ.Forall fun _ t => Expr.NoSelfCtorRecr t) :
    Δ.Forall fun _ t => NoSelfRecr t := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (noSelfRecr_of_noSelfCtorRecr ht)

theorem noSelfRecr_liftN {ζ₀ : Sigs} {ι : IndSig} {ℓ a b : Nat} (m : Nat)
    {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ a b} (hσ : ∀ v, NoSelfRecr (σ v))
    (v : Var (a + m)) : NoSelfRecr ((σ.liftN m) v) := by
  induction m with
  | zero => exact hσ v
  | succ m ihm =>
    cases v using Fin.lastCases with
    | last => simpa [Subst.liftN, Subst.lift] using NoSelfRecr.var (Fin.last _)
    | cast v => simpa [Subst.liftN, Subst.lift] using noSelfRecr_wk (ihm v)

theorem noSelfRecr_subst {ζ₀ : Sigs} {ι : IndSig} {ℓ n m : Nat}
    {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ n m} (hσ : ∀ v, NoSelfRecr (σ v))
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : NoSelfRecr e) : NoSelfRecr (e.subst σ) := by
  induction h generalizing m with
  | var v => exact hσ v
  | sort l => exact .sort l
  | const η ls => exact .const η ls
  | ind η s ls _ _ ihp ihi => exact .ind η s ls (fun p => ihp p hσ) (fun i => ihi i hσ)
  | ctor η s c ls _ _ _ ihp ihf ihr => exact .ctor η s c ls (fun p => ihp p hσ) (fun f => ihf f hσ) (fun r' => ihr r' hσ)
  | recr η s ls l _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    exact .recr η s ls l (fun p => ihp p hσ) (fun t => ihm t hσ) (fun t c => ihmin t c hσ) (fun i => ihi i hσ) (ihmaj hσ)
  | quot η l _ _ ihα ihr => exact .quot η l (ihα hσ) (ihr hσ)
  | quotMk η l _ _ _ ihα ihr iha => exact .quotMk η l (ihα hσ) (ihr hσ) (iha hσ)
  | quotLift η l₁ l₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihfn iha =>
    exact .quotLift η l₁ l₂ (ihα hσ) (ihr hσ) (ihβ hσ) (ihf hσ) (ihfn hσ) (iha hσ)
  | quotInd η l _ _ _ _ _ ihα ihr ihβ ihf iha => exact .quotInd η l (ihα hσ) (ihr hσ) (ihβ hσ) (ihf hσ) (iha hσ)
  | app _ _ ihf iha => exact .app (ihf hσ) (iha hσ)
  | lam _ _ iht ihb =>
    refine .lam (iht hσ) (ihb fun v => ?_)
    cases v using Fin.lastCases with
    | last => simpa [Subst.lift] using NoSelfRecr.var (Fin.last m)
    | cast v => simpa [Subst.lift, Expr.wk, Expr.wkFrom] using noSelfRecr_rename _ (hσ v)
  | forallE _ _ iht ihb =>
    refine .forallE (iht hσ) (ihb fun v => ?_)
    cases v using Fin.lastCases with
    | last => simpa [Subst.lift] using NoSelfRecr.var (Fin.last m)
    | cast v => simpa [Subst.lift, Expr.wk, Expr.wkFrom] using noSelfRecr_rename _ (hσ v)
  | letE _ _ _ iht ihv ihb =>
    refine .letE (iht hσ) (ihv hσ) (ihb fun v => ?_)
    cases v using Fin.lastCases with
    | last => simpa [Subst.lift] using NoSelfRecr.var (Fin.last m)
    | cast v => simpa [Subst.lift, Expr.wk, Expr.wkFrom] using noSelfRecr_rename _ (hσ v)

section Global

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
  (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
  {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
  (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
  {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
    (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
    ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
  {auxIdx : Fin ι.nnested → Fin nStates}
  {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}

/-- Shifted universe level `I.level{ls} - 1` at ground valuation `ls`. -/
def levelOf (I : Inductive ζ₀ ι) (ls : Fin ι.nlevels → Level 0) : Nat :=
  I.level{ls}.eval ![] - 1

theorem level_eq_succ {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0) :
    I.level{ls}.eval ![] = levelOf I ls + 1 := by
  unfold levelOf; omega

/-- Per-slice fixed-point table at `(ls, vps)`. -/
noncomputable def fixTableAt (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  fixTable m hE₀ hB S hvalid ls vps (levelOf I ls)

theorem fixTableAt_eq (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) :
    fixTableAt m hE₀ hB S hvalid ls vps = fixTable m hE₀ hB S hvalid ls vps (levelOf I ls) := rfl

attribute [irreducible] fixTableAt

/-- Intermediate fresh atom interpretation: at level-0 valuations `ls` (`I.level{ls} = 0`),
uses `NestedZero.zeroSort` and `∅`; at positive valuations, uses global carriers (empty off
well-formed parameter tuples) and canonical constructor packing, with dummy `.recr .here = ∅`. -/
noncomputable def midFresh : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps vis =>
      open Classical in
      if I.level{ls}.eval ![] = 0 then
        NestedZero.zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis
      else if m.atoms[![]] ⊨ vps : I.params{ls} then
        fibreOp (fixTableAt m hE₀ hB S hvalid ls vps) (sortKey s.val (encode vis))
      else ∅
  | .ctor .here s c ls _ vfds vrecFds =>
      if I.level{ls}.eval ![] = 0 then ∅
      else entryValue (tagOf s c) (packFin vfds (tuple vrecFds))
  | _ => ∅

noncomputable def midAtoms : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u} :=
  atomBelow m.atoms (midFresh m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))

theorem midAtoms_map :
    AtomsMap (.step .refl) m.atoms
      (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) :=
  atomBelow.map m.atoms _

theorem midAtoms_ind_here (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) =
      open Classical in
      if I.level{ls}.eval ![] = 0 then
        NestedZero.zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis
      else if m.atoms[![]] ⊨ vps : I.params{ls} then
        fibreOp (fixTableAt m hE₀ hB S hvalid ls vps) (sortKey s.val (encode vis))
      else ∅ := rfl

theorem midAtoms_ind_here_of_zero {ls : Fin ι.nlevels → Level 0}
    (hzero : I.level{ls}.eval ![] = 0) (s : Fin ι.nsorts)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) =
      NestedZero.zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis := by
  classical
  rw [midAtoms_ind_here, ite_eq_left hzero]

theorem midAtoms_ind_here_of_mem {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) =
      fibreOp (fixTableAt m hE₀ hB S hvalid ls vps) (sortKey s.val (encode vis)) := by
  classical
  rw [midAtoms_ind_here, ite_eq_right hpos, ite_eq_left hvps]

theorem midAtoms_ctor_here_of_zero {ls : Fin ι.nlevels → Level 0}
    (hzero : I.level{ls}.eval ![] = 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots.{u} ι.nparams)
    (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds) = ∅ := by
  change (if I.level{ls}.eval ![] = 0 then ∅ else entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) = ∅
  rw [ite_eq_left hzero]

theorem midAtoms_ctor_here {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots.{u} ι.nparams)
    (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds) =
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) := by
  change (if I.level{ls}.eval ![] = 0 then ∅ else entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) = _
  rw [ite_eq_right hpos]

attribute [irreducible] midFresh midAtoms

theorem midAtoms_hself (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]) := by
  classical
  rw [midAtoms_ind_here]
  split
  · rename_i hzero
    rw [hzero]
    exact NestedZero.zeroSort_mem_S0 m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis
  · rename_i hpos
    rw [level_eq_succ hpos]
    split
    · rw [fixTableAt_eq]
      exact fixTable_fibre_mem_type m hE₀ hB S hvalid ls vps (levelOf I ls) _
    · exact empty_mem_type

theorem midAtoms_ind_eq_candAtoms {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) =
      candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps) (.ind .here s ls vps vis) := by
  rw [midAtoms_ind_here_of_mem m hE₀ hB S hvalid hpos hvps vis]
  rw [fixTableAt_eq]
  rw [candAtoms_here_of_mem m ls vps (levelOf I ls) s vis
    (fixTable_fibre_mem_type m hE₀ hB S hvalid ls vps (levelOf I ls) _)]

private theorem pi_substN_denote_congr {ζ : Sigs} {a b : Nat}
    {ε : Atom ζ 0 → ZFSet.{u}} {γ : Slots.{u} b}
    {σ₁ σ₂ : Subst ζ 0 a b}
    (hσ : (fun x => ε[γ]⟦σ₁ x⟧) = (fun x => ε[γ]⟦σ₂ x⟧))
    {k : Nat} (Δ : Ctx ζ 0 a (a + k))
    (body₁ body₂ : Expr ζ 0 (b + k))
    (hb : ∀ δ : Slots.{u} k, ε[Fin.append γ δ]⟦body₁⟧ = ε[Fin.append γ δ]⟦body₂⟧) :
    ε[γ]⟦Ctx.pi body₁ (Ctx.substN σ₁ k Δ)⟧ = ε[γ]⟦Ctx.pi body₂ (Ctx.substN σ₂ k Δ)⟧ := by
  induction Δ using Tele.addInduction with
  | nil => simpa using hb ![]
  | snoc k Δ' A ih =>
    change ε[γ]⟦Ctx.pi (.forallE (A.subst (σ₁.liftN k)) body₁) (Ctx.substN σ₁ k Δ')⟧ =
      ε[γ]⟦Ctx.pi (.forallE (A.subst (σ₂.liftN k)) body₂) (Ctx.substN σ₂ k Δ')⟧
    refine ih _ _ fun δ => ?_
    simp only [Expr.denote]
    have hA : ε[Fin.append γ δ]⟦A.subst (σ₁.liftN k)⟧ = ε[Fin.append γ δ]⟦A.subst (σ₂.liftN k)⟧ := by
      rw [Expr.denote_substLiftN_append, Expr.denote_substLiftN_append, hσ]
    rw [hA]
    exact Aczel.pi_congr fun x _ => by
      have hsn : Fin.snoc (Fin.append γ δ) x = Fin.append γ (Fin.snoc δ x) := by
        funext z; cases z using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          change x = Fin.append γ (Fin.snoc δ x) (Fin.natAdd b (Fin.last k))
          rw [Fin.append_right, Fin.snoc_last]
        | cast w =>
          rw [Fin.snoc_castSucc]
          cases w using Fin.addCases with
          | left l =>
            rw [Fin.append_left]
            change γ l = Fin.append γ (Fin.snoc δ x) (l.castAdd (k + 1))
            rw [Fin.append_left]
          | right j =>
            rw [Fin.append_right]
            change δ j = Fin.append γ (Fin.snoc δ x) (Fin.natAdd b j.castSucc)
            rw [Fin.append_right, Fin.snoc_castSucc]
      rw [hsn]
      exact hb (Fin.snoc δ x)

private theorem proj_there_iotaRhs_eq {ζ : Sigs} {E : Env ζ} {ι₀ : IndSig}
    (η : Head ζ (.inductive ι₀)) (s₀ : Fin ι₀.nsorts) (c₀ : Fin (ι₀.nctors s₀))
    {ls' : Fin ι₀.nlevels → Level 0} {v : Level 0} {n : Nat}
    {ε : Atom ζ 0 → ZFSet.{u}} {γ : Slots.{u} n}
    {ps : Fin ι₀.nparams → Expr ζ 0 n}
    {ms : ι₀.SortIdx → Expr ζ 0 n}
    {ps' : Fin ι₀.nparams → Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields)}
    {ms' : ι₀.SortIdx → Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields)}
    {mins' : (s : ι₀.SortIdx) → Fin (ι₀.allNctors s) → Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields)}
    {fds' : Fin (ι₀.ctors s₀ c₀).nfields → Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields)}
    {recFds' : Fin (ι₀.ctors s₀ c₀).nrecFields → Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields)}
    {vfds : Slots.{u} (ι₀.ctors s₀ c₀).nfields}
    {vrecFds : Slots.{u} (ι₀.ctors s₀ c₀).nrecFields}
    (hfds_den : ∀ f, ε[Fin.append (Fin.append γ vfds) vrecFds]⟦fds' f⟧ = vfds f)
    (hrec_den : ∀ r, ε[Fin.append (Fin.append γ vfds) vrecFds]⟦recFds' r⟧ = vrecFds r)
    (hreach_case : Reachable (· = γ)
      (Ctx.denote ε ![] ((E.get η).block.caseTele η ls' ps ms s₀ c₀))
      (Fin.append (Fin.append (Fin.append γ vfds) vrecFds)
        (fun r => ε[Fin.append (Fin.append γ vfds) vrecFds]⟦
          (E.get η).block.iotaIHs η ls' v ps' ms' mins' s₀ c₀ fds' recFds' r⟧)))
    (body : Expr ζ 0 (n + (ι₀.ctors s₀ c₀).nfields + (ι₀.ctors s₀ c₀).nrecFields + (ι₀.ctors s₀ c₀).nrecFields))
    (hmin_b : ε[Fin.append (Fin.append γ vfds) vrecFds]⟦mins' (.inl s₀) c₀⟧ =
      ε[γ]⟦Ctx.lam body ((E.get η).block.caseTele η ls' ps ms s₀ c₀)⟧) :
    ε[Fin.append (Fin.append γ vfds) vrecFds]⟦
        (E.get η).block.iotaRhs η ls' v ps' ms' mins' s₀ c₀ fds' recFds'⟧ =
      ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds)
        (fun r => ε[Fin.append (Fin.append γ vfds) vrecFds]⟦
          (E.get η).block.iotaIHs η ls' v ps' ms' mins' s₀ c₀ fds' recFds' r⟧)]⟦body⟧ := by
  let I₀' := (E.get η).block
  let nf := (ι₀.ctors s₀ c₀).nfields
  let nr := (ι₀.ctors s₀ c₀).nrecFields
  let γ_ext : Slots.{u} (n + nf + nr) := Fin.append (Fin.append γ vfds) vrecFds
  let ihs : Slots.{u} nr := fun r => ε[γ_ext]⟦I₀'.iotaIHs η ls' v ps' ms' mins' s₀ c₀ fds' recFds' r⟧
  simp only [Inductive.iotaRhs, Expr.denote_apps, hmin_b]
  rw [funext hfds_den, funext hrec_den]
  change Aczel.apps (Aczel.apps (Aczel.apps _ vfds) vrecFds) ihs = _
  rw [Realizes.denotes_lam rfl (fun _ _ => rfl) Realizes.denote]
  have happ := Reachable.app_lam (leaf := fun δ => ε[δ]⟦body⟧) hreach_case
  rw [Inductive.caseTele, NestedZero.ctx_denote_append, Ctor.fieldTele, NestedZero.ctx_denote_append,
    SemTele.app_append, SemTele.app_append,
    SemTele.app_eq_apps, SemTele.app_eq_apps, SemTele.app_eq_apps] at happ
  dsimp only [Inductive.caseTele, Ctor.fieldTele]
  rw [NestedZero.ctx_denote_append, NestedZero.ctx_denote_append]
  refine Eq.trans ?_ happ
  congr 1
  · congr 1
    · congr 1
      funext f
      change vfds f = Fin.append (Fin.append (Fin.append γ vfds) vrecFds) ihs (((Fin.natAdd n f).castAdd nr).castAdd nr)
      rw [Fin.append_left, Fin.append_left, Fin.append_right]
    · funext r
      change vrecFds r = Fin.append (Fin.append (Fin.append γ vfds) vrecFds) ihs ((Fin.natAdd (n + nf) r).castAdd nr)
      rw [Fin.append_left, Fin.append_right]
  · funext r
    change ihs r = Fin.append (Fin.append (Fin.append γ vfds) vrecFds) ihs (Fin.natAdd (n + nf + nr) r)
    rw [Fin.append_right]

private theorem proj_there_reach_field {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {m : Env.Model.{u} E₀}
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hm : AtomsMap (.step .refl) m.atoms ε)
    {ι₀ : IndSig} (η₀ : Head ζ₀ (.inductive ι₀)) (s₀ : Fin ι₀.nsorts) (c₀ : Fin (ι₀.nctors s₀))
    {ls' : Fin ι₀.nlevels → Level 0} {n : Nat} {γ : Slots.{u} n}
    {ps : Fin ι₀.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n}
    {vps : Slots.{u} ι₀.nparams}
    (hvps_eq : ∀ p, ε[γ]⟦ps p⟧ = vps p)
    {vfds : Slots.{u} (ι₀.ctors s₀ c₀).nfields}
    {vrecFds : Slots.{u} (ι₀.ctors s₀ c₀).nrecFields}
    (hord_mem : ∀ f : Fin (ι₀.ctors s₀ c₀).nfields,
      vfds f ∈ m.atoms[Fin.append vps (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le))]⟦
        (((E₀.get η₀).block.ctors s₀ c₀).ordinary f).type{ls'}⟧)
    (hvrecFds : ∀ r : Fin (ι₀.ctors s₀ c₀).nrecFields,
      vrecFds r ∈ m.atoms[Fin.append vps vfds]⟦
        (((E₀.get η₀).block.ctors s₀ c₀).recursive r).instantiatedType (E₀.get η₀).block η₀ ls'
          (fun p => .var (p.castAdd _)) Subst.id⟧) :
    let E' := E₀.snoc (.inductive I)
    let I₀' := (E'.get (.there η₀)).block
    Reachable (· = γ)
      (Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).fieldTele I₀' (.there η₀) ls' ps))
      (Fin.append (Fin.append γ vfds) vrecFds) := by
  let E' := E₀.snoc (.inductive I)
  let I₀ := (E₀.get η₀).block
  let I₀' := (E'.get (.there η₀)).block
  let nf := (ι₀.ctors s₀ c₀).nfields
  let nr := (ι₀.ctors s₀ c₀).nrecFields
  let γ_ext : Slots.{u} (n + nf + nr) := Fin.append (Fin.append γ vfds) vrecFds
  have hblk : I₀' = I₀.map (.step .refl) := Entry.block_map (E₀.get η₀) (.step .refl)
  have hft_eq : (I₀'.ctors s₀ c₀).fieldTele I₀' (.there η₀) ls' ps =
      ((I₀'.ctors s₀ c₀).ordinaryFieldTele (.there η₀) ls' ps) ++
        ((I₀'.ctors s₀ c₀).recursiveFieldTele I₀' (.there η₀) ls'
          (fun p => ((ps p).wkN nf)) (Expr.boundVars n nf 0)) := rfl
  dsimp only
  rw [hft_eq, NestedZero.ctx_denote_append]
  have hord_reach : ∀ (k : Nat) (hk : k ≤ nf),
      Reachable (· = γ)
        (Ctx.denote ε ![] (((I₀'.ctors s₀ c₀).ordinaryFieldTeleAux (.there η₀) ls' ps k hk)))
        (Fin.append γ (fun prev : Fin k => vfds (prev.castLE hk))) := by
    intro k hk
    induction k with
    | zero => exact .nil (by funext x; simp)
    | succ k ih =>
      rw [NestedZero.append_snoc_init]
      change Reachable (· = γ)
        ((Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).ordinaryFieldTeleAux (.there η₀) ls' ps k (Nat.le_of_succ_le hk))).snoc _) _
      rw [NestedZero.reachable_snoc_iff]
      refine ⟨ih (Nat.le_of_succ_le hk), ?_⟩
      change vfds ⟨k, hk⟩ ∈ ε[Fin.append γ (fun prev : Fin k => vfds (prev.castLE (Nat.le_of_succ_le hk)))]⟦
        (((I₀'.ctors s₀ c₀).ordinary ⟨k, hk⟩).type{ls'}).subst (Subst.liftN ps k)⟧
      rw [Expr.denote_substLiftN_append, hblk, Inductive.map]
      simp only [Ctor.map, Field.map, ← Expr.map_instL, Expr.denote_map (.step .refl) hm, funext hvps_eq]
      exact hord_mem ⟨k, hk⟩
  have hrec_reach : ∀ (k : Nat) (hk : k ≤ nr),
      Reachable (· = Fin.append γ vfds)
        (Ctx.denote ε ![] (((I₀'.ctors s₀ c₀).recursiveFieldTeleAux I₀' (.there η₀) ls'
          (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0) k hk)))
        (Fin.append (Fin.append γ vfds) (fun prev : Fin k => vrecFds (prev.castLE hk))) := by
    intro k hk
    induction k with
    | zero => exact .nil (by funext x; simp)
    | succ k ih =>
      rw [NestedZero.append_snoc_init]
      change Reachable (· = Fin.append γ vfds)
        ((Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).recursiveFieldTeleAux I₀' (.there η₀) ls'
          (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0) k (Nat.le_of_succ_le hk))).snoc _) _
      rw [NestedZero.reachable_snoc_iff]
      refine ⟨ih (Nat.le_of_succ_le hk), ?_⟩
      have hmem := hvrecFds ⟨k, hk⟩
      change vrecFds ⟨k, hk⟩ ∈ ε[Fin.append (Fin.append γ vfds) (fun prev : Fin k => vrecFds (prev.castLE (Nat.le_of_succ_le hk)))]⟦
        ((((I₀'.ctors s₀ c₀).recursive ⟨k, hk⟩).instantiatedType I₀' (.there η₀) ls'
          (fun p => (ps p).wkN nf) (Fin.append (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0))).wkN k)⟧
      rw [Expr.denote_wkN, hblk]
      have hcast1 : (fun v : Fin (n + nf) =>
          Fin.append (Fin.append γ vfds) (fun prev : Fin k => vrecFds (prev.castLE (Nat.le_of_succ_le hk))) (v.castAdd k)) =
          Fin.append γ vfds := by
        funext v; simp
      rw [hcast1]
      have hrt : (((I₀.map (.step .refl)).ctors s₀ c₀).recursive ⟨k, hk⟩).instantiatedType
          (I₀.map (.step .refl)) (.there η₀) ls'
          (fun p => (ps p).wkN nf) (Fin.append (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0)) =
          ((((I₀.ctors s₀ c₀).recursive ⟨k, hk⟩).instantiatedType I₀ η₀ ls'
            (fun p => .var (p.castAdd nf)) Subst.id).map (.step .refl)).subst
            (Fin.append (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0)) := by
        rw [RecField.instantiatedType_map, RecField.instantiatedType_subst]
        refine congrArg₂ (fun ps σ => (((I₀.map (.step .refl)).ctors s₀ c₀).recursive ⟨k, hk⟩).instantiatedType
          (I₀.map (.step .refl)) (.there η₀) ls' ps σ) ?_ ?_
        · funext p; simp [Expr.map.var, Expr.subst_var, Fin.append_left]
        · funext x; simp [Subst.comp, Subst.map, Subst.id]
      rw [hrt, Expr.denote_subst, Expr.denote_map (.step .refl) hm]
      have hsub : (fun x : Fin (ι₀.nparams + nf) =>
          ε[Fin.append γ vfds]⟦Fin.append (fun p => (ps p).wkN nf) (Expr.boundVars n nf 0) x⟧) =
          Fin.append vps vfds := by
        funext x; cases x using Fin.addCases with
        | left p =>
          rw [Fin.append_left, Fin.append_left, Expr.denote_wkN]
          have hcast2 : (fun v : Fin n => Fin.append γ vfds (v.castAdd nf)) = γ :=
            funext fun v => Fin.append_left γ vfds v
          rw [hcast2, hvps_eq p]
        | right f => simp [Expr.boundVars, Expr.denote]
      rwa [hsub]
  have hord_f : Reachable (· = γ)
      (Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).ordinaryFieldTele (.there η₀) ls' ps)) (Fin.append γ vfds) :=
    hord_reach nf le_rfl
  have hrec_f : Reachable (· = Fin.append γ vfds)
      (Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).recursiveFieldTele I₀' (.there η₀) ls'
        (fun p => ((ps p).wkN nf)) (Expr.boundVars n nf 0))) γ_ext := by
    simpa [γ_ext] using hrec_reach nr le_rfl
  exact Reachable.append (Reachable.mono hrec_f fun _ h => h ▸ hord_f)

include hE₀ in
private theorem proj_there_denote_eq_field
    {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hm : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls' vps' vis', ε (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    {ls : Fin ι.nlevels → Level 0}
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    {γ : Slots.{u} n} (hγ : ε[![]] ⊨ γ : Γ{ls})
    {ι₀ : IndSig} (η₀ : Head ζ₀ (.inductive ι₀)) (s₀ : Fin ι₀.nsorts) (c₀ : Fin (ι₀.nctors s₀))
    (hc₀ : ∀ c' : Fin (ι₀.nctors s₀), c' = c₀)
    (hi : IsEmpty (Fin (ι₀.nindices s₀)))
    (ls₀ : Fin ι₀.nlevels → Level ι.nlevels) (v : Level ι.nlevels)
    (ps ms mins maj T : _)
    (fieldIdx : Fin (ι₀.ctors s₀ c₀).nfields ⊕ Fin (ι₀.ctors s₀ c₀).nrecFields)
    (hpos₀ : ((E₀.get η₀).block.level{ls₀{ls}}).eval ![] ≠ 0)
    (hmaj : DefeqNoRec E₀ I Γ maj maj (.ind (.there η₀) s₀ ls₀ ps hi.elim))
    (hrec : DefeqNoRec E₀ I Γ (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj)
      (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj) T)
    (hmin : mins (.inl s₀) c₀ =
      Ctx.lam
        (match fieldIdx with
         | .inl f => (ι₀.ctors s₀ c₀).caseOrdinary f
         | .inr r => (ι₀.ctors s₀ c₀).caseRecursive r)
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.caseTele (.there η₀) ls₀ ps ms s₀ c₀)) :
    ∃ (vfds : Slots.{u} (ι₀.ctors s₀ c₀).nfields) (vrecFds : Slots.{u} (ι₀.ctors s₀ c₀).nrecFields),
      ε[γ]⟦maj{ls}⟧ = entryValue (tagOf s₀ c₀) (packFin vfds (tuple vrecFds)) ∧
      ε[γ]⟦(Expr.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj){ls}⟧ =
        match fieldIdx with | .inl f => vfds f | .inr r => vrecFds r := by
  let E' := E₀.snoc (.inductive I)
  let I₀ := (E₀.get η₀).block
  let I₀' := (E'.get (.there η₀)).block
  let ls' : Fin ι₀.nlevels → Level 0 := ls₀{ls}
  have hblk : I₀' = I₀.map (.step .refl) := by
    have h1 := Env.get_map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) η₀
    change (E'.get (.there η₀)) = (E₀.get η₀).map (.step .refl) at h1
    rw [show I₀' = (E'.get (.there η₀)).block from rfl, h1, Entry.block_map]
  have hrecL := hrec.instLevel ls
  have hmajL := hmaj.instLevel ls
  simp only [Expr.inst_recr] at hrecL
  simp only [Expr.inst_ind] at hmajL
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hRecAll, hps_def, hms_def, hmins_def, _, _⟩ := hrecL.recr_inv
  have hps_sem : ∀ p, ε[γ] ⊨ ps₁ p ≡ ps{ls} p : I₀'.paramType ls' ps₁ p := fun p =>
    soundness_noRec m hm hself (hps_def p) γ hγ
  have hms_sem : ∀ t, ε[γ] ⊨ ms₁ t ≡ ms{ls} t : E'.allMotiveType (.there η₀) ls' ps₁ (v{ls}) t := fun t =>
    soundness_noRec m hm hself (hms_def t) γ hγ
  have hmins_sem : ∀ t c, ε[γ] ⊨ mins₁ t c ≡ (mins t c){ls} : E'.allCaseFnType (.there η₀) ls' ps₁ ms₁ t c := fun t c =>
    soundness_noRec m hm hself (hmins_def t c) γ hγ
  have hmaj_sem := soundness_noRec m hm hself hmajL γ hγ
  let vps : Slots.{u} ι₀.nparams := fun p => ε[γ]⟦ps₁ p⟧
  have hvps_eq : (fun p => ε[γ]⟦ps{ls} p⟧) = vps := funext fun p => (hps_sem p).eq.symm
  have hvps_sem : m.atoms[![]] ⊨ vps : I₀.params{ls'} := by
    intro p
    have hp := (hps_sem p).mem
    change vps p ∈ ε[γ]⟦I₀'.paramType ls' ps₁ p⟧ at hp
    rw [hblk] at hp
    have hpt : (I₀.map (.step .refl)).paramType ls' ps₁ p =
        (((I₀.params.entry (Nat.zero_le p.val) p.isLt){ls'}).map (.step .refl)).subst
          (fun prev => ps₁ (prev.castLE p.isLt.le)) := by
      simp [Inductive.paramType, Inductive.map, Ctx.entry_map]
    rw [hpt, Expr.denote_subst, Expr.denote_map (.step .refl) hm] at hp
    have hprev : (fun prev : Fin p.val => ε[γ]⟦ps₁ (prev.castLE p.isLt.le)⟧) =
        fun prev : Fin p.val => vps (prev.castLE p.isLt.le) := rfl
    rw [hprev] at hp
    rw [← Ctx.get_instL, Ctx.get_eq_entry_rename _ _ p.val p.isLt rfl, Expr.instL_rename, Expr.denote_rename]
    exact hp
  have hmaj_mem : ε[γ]⟦maj{ls}⟧ ∈ m.atoms (.ind η₀ s₀ ls' vps hi.elim) := by
    have h1 := hmaj_sem.mem
    simp only [Expr.denote, hvps_eq] at h1
    have h2 : (fun x : Fin (ι₀.nindices s₀) =>
        ε[γ]⟦((fun a : Fin (ι₀.nindices s₀) => (hi.elim a : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)){ls}) x⟧) =
        hi.elim := funext fun i => hi.elim i
    rw [h2] at h1
    have hm_ind := congrFun hm (.ind η₀ s₀ ls' vps hi.elim)
    rw [← hm_ind]
    exact h1
  obtain ⟨c', vfds, vrecFds, hvfds, hvrecFds, _, hpack⟩ :=
    (m.sound.inductivePublic η₀ ls').posDecode s₀ vps hi.elim (ε[γ]⟦maj{ls}⟧) hpos₀ hvps_sem hmaj_mem
  have hc_eq : c' = c₀ := hc₀ c'
  subst c'
  refine ⟨vfds, vrecFds, hpack, ?_⟩
  have hctor_eq : m.atoms (.ctor η₀ s₀ c₀ ls' vps vfds vrecFds) = ε[γ]⟦maj{ls}⟧ :=
    ((m.sound.inductivePublic η₀ ls').ctorPack s₀ c₀ vps vfds vrecFds hpos₀ hvfds hvrecFds).trans hpack.symm
  let nf := (ι₀.ctors s₀ c₀).nfields
  let nr := (ι₀.ctors s₀ c₀).nrecFields
  let γ_ext : Slots.{u} (n + nf + nr) := Fin.append (Fin.append γ vfds) vrecFds
  let ps' : Fin ι₀.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr) :=
    fun p => ((ps₁ p).wkN nf).wkN nr
  let ms' : ι₀.SortIdx → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr) :=
    fun t => ((ms₁ t).wkN nf).wkN nr
  let mins' : (t : ι₀.SortIdx) → Fin (ι₀.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr) :=
    fun t c => ((mins₁ t c).wkN nf).wkN nr
  let fds' : Fin nf → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr) :=
    fun f => .var ((Fin.natAdd n f).castAdd nr)
  let recFds' : Fin nr → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr) :=
    fun r => .var (Fin.natAdd (n + nf) r)
  have hrules : Inductive.SemRules E' ε ![] (.there η₀) ls' :=
    (m.sound.inductivePublic η₀ ls').rules (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) hm
  have hγ_sub : (fun v : Fin n => γ_ext ((v.castAdd nf).castAdd nr)) = γ := by
    funext v; simp [γ_ext]
  have hord_mem : ∀ (f : Fin nf),
      vfds f ∈ m.atoms[Fin.append vps (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le))]⟦
        ((I₀.ctors s₀ c₀).ordinary f).type{ls'}⟧ := fun f => by
    have hmem := hvfds (Fin.natAdd ι₀.nparams f)
    have hentry : Ctx.get (Fin.natAdd ι₀.nparams f) (I₀.params ++ (I₀.ctors s₀ c₀).ordinaryTele){ls'} =
        (((I₀.ctors s₀ c₀).ordinary f).type{ls'}).rename
          fun slot : Var (ι₀.nparams + f.val) => slot.castLE (by omega) := by
      rw [Ctx.get_eq_entry_rename _ _ (ι₀.nparams + f.val) (by omega) rfl, Ctx.instL_append,
        Ctx.entry_append_right I₀.params{ls'} (I₀.ctors s₀ c₀).ordinaryTele{ls'} (by omega)
          (Nat.le_add_right ι₀.nparams f.val) (by omega),
        ← Ctx.entry_instL, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry]
      rfl
    rw [hentry, Expr.denote_rename, Fin.append_right] at hmem
    have hsub : (Fin.append vps vfds ∘ fun slot : Var (ι₀.nparams + f.val) => slot.castLE (by omega)) =
        Fin.append vps (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le)) := by
      funext slot; cases slot using Fin.addCases with
      | left p =>
        change Fin.append vps vfds (p.castAdd nf) = _
        rw [Fin.append_left, Fin.append_left]
      | right prev =>
        change Fin.append vps vfds (Fin.natAdd ι₀.nparams (prev.castLE f.isLt.le)) = _
        rw [Fin.append_right, Fin.append_right]
    rwa [hsub] at hmem
  have hps'_sem : ∀ p, ε[γ_ext] ⊨ ps' p ≡ ps' p : I₀'.paramType ls' ps' p := fun p => by
    have h1 := (hps_sem p).mem
    refine ⟨rfl, ?_⟩
    have hwk : ((I₀'.paramType ls' ps₁ p).wkN nf).wkN nr = I₀'.paramType ls' ps' p := by
      simp [ps']
    rw [← hwk, Expr.denote_wkN, Expr.denote_wkN]
    change ε[γ_ext]⟦((ps₁ p).wkN nf).wkN nr⟧ ∈ _
    rw [Expr.denote_wkN, Expr.denote_wkN, hγ_sub]
    exact h1
  have hms'_sem : ∀ t, ε[γ_ext] ⊨ ms' t ≡ ms' t : E'.allMotiveType (.there η₀) ls' ps' (v{ls}) t := fun t => by
    have h1 := (hms_sem t).mem
    refine ⟨rfl, ?_⟩
    have hwk : ((E'.allMotiveType (.there η₀) ls' ps₁ (v{ls}) t).wkN nf).wkN nr =
        E'.allMotiveType (.there η₀) ls' ps' (v{ls}) t := by
      simp [ps']
    rw [← hwk, Expr.denote_wkN, Expr.denote_wkN]
    change ε[γ_ext]⟦((ms₁ t).wkN nf).wkN nr⟧ ∈ _
    rw [Expr.denote_wkN, Expr.denote_wkN, hγ_sub]
    exact h1
  have hmins'_sem : ∀ t c, ε[γ_ext] ⊨ mins' t c ≡ mins' t c : E'.allCaseFnType (.there η₀) ls' ps' ms' t c := fun t c => by
    have h1 := (hmins_sem t c).mem
    refine ⟨rfl, ?_⟩
    have hwk : ((E'.allCaseFnType (.there η₀) ls' ps₁ ms₁ t c).wkN nf).wkN nr =
        E'.allCaseFnType (.there η₀) ls' ps' ms' t c := by
      simp [ps', ms']
    rw [← hwk, Expr.denote_wkN, Expr.denote_wkN]
    change ε[γ_ext]⟦((mins₁ t c).wkN nf).wkN nr⟧ ∈ _
    rw [Expr.denote_wkN, Expr.denote_wkN, hγ_sub]
    exact h1
  have hsub_pf : (fun x : Fin (ι₀.nparams + nf) => ε[γ_ext]⟦Fin.append ps' fds' x⟧) = Fin.append vps vfds := by
    funext x; cases x using Fin.addCases with
    | left p =>
      rw [Fin.append_left, Fin.append_left]
      simp only [ps', Expr.denote_wkN, hγ_sub, vps]
    | right f => simp [fds', γ_ext, Expr.denote]
  have hfds'_sem : ∀ f, ε[γ_ext] ⊨ fds' f ≡ fds' f :
      (((I₀'.ctors s₀ c₀).ordinary f).type{ls'}).subst (Fin.append ps' fun prev => fds' (prev.castLE f.isLt.le)) := fun f => by
    refine ⟨rfl, ?_⟩
    rw [hblk, Inductive.map]
    simp only [Ctor.map, Field.map, ← Expr.map_instL, Expr.denote_subst, Expr.denote_map (.step .refl) hm]
    have hsub : (fun x : Fin (ι₀.nparams + f.val) => ε[γ_ext]⟦Fin.append ps' (fun prev => fds' (prev.castLE f.isLt.le)) x⟧) =
        Fin.append vps (fun prev => vfds (prev.castLE f.isLt.le)) := by
      funext x; cases x using Fin.addCases with
      | left p =>
        rw [Fin.append_left, Fin.append_left]
        simp only [ps', Expr.denote_wkN, hγ_sub, vps]
      | right prev => simp [fds', γ_ext, Expr.denote]
    rw [hsub]
    simpa [fds', γ_ext, Expr.denote] using hord_mem f
  have hrecFds'_sem : ∀ r, ε[γ_ext] ⊨ recFds' r ≡ recFds' r :
      ((I₀'.ctors s₀ c₀).recursive r).instantiatedType I₀' (.there η₀) ls' ps' (Fin.append ps' fds') := fun r => by
    refine ⟨rfl, ?_⟩
    have hmem := hvrecFds r
    rw [hblk]
    have hrt : (((I₀.map (.step .refl)).ctors s₀ c₀).recursive r).instantiatedType
        (I₀.map (.step .refl)) (.there η₀) ls' ps' (Fin.append ps' fds') =
        ((((I₀.ctors s₀ c₀).recursive r).instantiatedType I₀ η₀ ls'
          (fun p => .var (p.castAdd nf)) Subst.id).map (.step .refl)).subst (Fin.append ps' fds') := by
      rw [RecField.instantiatedType_map, RecField.instantiatedType_subst]
      refine congrArg₂ (fun ps σ => (((I₀.map (.step .refl)).ctors s₀ c₀).recursive r).instantiatedType
        (I₀.map (.step .refl)) (.there η₀) ls' ps σ) ?_ ?_
      · funext p; simp [Expr.map.var, Expr.subst_var, Fin.append_left]
      · funext x; simp [Subst.comp, Subst.map, Subst.id]
    rw [hrt, Expr.denote_subst, Expr.denote_map (.step .refl) hm, hsub_pf]
    simpa [recFds', γ_ext, Expr.denote] using hmem
  have hiota := hrules.iota hRecAll hps'_sem hms'_sem hmins'_sem hfds'_sem hrecFds'_sem
  have hlhs : ε[γ_ext]⟦I₀'.iotaLhs (.there η₀) ls' (v{ls}) ps' ms' mins' s₀ c₀ fds' recFds'⟧ =
      ε[γ]⟦(Expr.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj){ls}⟧ := by
    simp only [Inductive.iotaLhs, Expr.inst_recr, Expr.denote, ps', ms', mins', fds', recFds', γ_ext,
      Expr.denote_wkN, Fin.append_left, Fin.append_right]
    have hp1 : (fun p => ε[γ]⟦ps₁ p⟧) = (fun p => ε[γ]⟦ps{ls} p⟧) := funext fun p => (hps_sem p).eq
    have hm1 : (fun t => ε[γ]⟦ms₁ t⟧) = (fun t => ε[γ]⟦ms{ls} t⟧) := funext fun t => (hms_sem t).eq
    have hmin1 : (fun t c => ε[γ]⟦mins₁ t c⟧) = (fun t c => ε[γ]⟦(mins t c){ls}⟧) := funext fun t => funext fun c => (hmins_sem t c).eq
    have hct1 : ε (.ctor (.there η₀) s₀ c₀ ls' (fun p => ε[γ]⟦ps₁ p⟧) vfds vrecFds) = ε[γ]⟦maj{ls}⟧ := by
      have hm_ct := congrFun hm (.ctor η₀ s₀ c₀ ls' vps vfds vrecFds)
      simpa [Atom.map, Head.map, vps] using hm_ct.trans hctor_eq
    rw [hct1, hp1, hm1, hmin1]
    congr 1; congr 1
    exact funext fun i => hi.elim i
  rw [← hlhs, hiota.eq]
  -- Evaluate `iotaRhs`: `mins'` applied to `(vfds, vrecFds, ihs)`.
  let ihs : Slots.{u} nr := fun r => ε[γ_ext]⟦I₀'.iotaIHs (.there η₀) ls' (v{ls}) ps' ms' mins' s₀ c₀ fds' recFds' r⟧
  have hih_mem : ∀ r, ihs r ∈ ε[γ_ext]⟦((I₀'.ctors s₀ c₀).recursive r).ihType (.there η₀) ls' ms' (Fin.append ps' fds') (recFds' r)⟧ := by
    intro r
    let rf' := (I₀'.ctors s₀ c₀).recursive r
    let rf₀ := (I₀.ctors s₀ c₀).recursive r
    let ar := (ι₀.ctors s₀ c₀).recursiveArity r
    let Δ_r := rf'.instantiatedTelescope ls' (Fin.append ps' fds')
    change ε[γ_ext]⟦rf'.iotaIH (.there η₀) ls' (v{ls}) ps' ms' mins' (Fin.append ps' fds') (recFds' r)⟧ ∈
      ε[γ_ext]⟦rf'.ihType (.there η₀) ls' ms' (Fin.append ps' fds') (recFds' r)⟧
    simp only [RecField.iotaIH, RecField.ihType,
      Realizes.denotes_lam rfl (fun _ _ => rfl) Realizes.denote,
      Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote]
    refine Reachable.lam_mem_pi (fun δ hreach => ?_) γ_ext rfl
    have hbase_eq := Reachable.base hreach
    have hbase : ∀ x : Fin (n + nf + nr), δ (x.castAdd ar) = γ_ext x :=
      fun x => (congrFun hbase_eq x).symm
    let δ_r : Slots.{u} ar := fun j => δ (Fin.natAdd (n + nf + nr) j)
    have hδ_eq : δ = Fin.append γ_ext δ_r := by
      funext x; cases x using Fin.addCases with
      | left a => simpa [ar, Fin.append_left] using hbase a
      | right j => simp [δ_r, Fin.append_right]
    have hcast_δ : (fun v : Fin (n + nf + nr) => Fin.append γ_ext δ_r (v.castAdd ar)) = γ_ext := by
      funext v; simp
    have hreach_m : Reachable (· = Fin.append vps vfds) (Ctx.denote m.atoms ![] rf₀.tele{ls'})
        (Fin.append (Fin.append vps vfds) δ_r) := by
      have htele_eq : Δ_r = Ctx.substN (Fin.append ps' fds') ar ((rf₀.tele{ls'}).map (.step .refl)) := by
        dsimp only [Δ_r, rf', rf₀, ar, RecField.instantiatedTelescope]
        rw [hblk]
        simp [Inductive.map, Ctor.map, RecField.map, Ctx.map_instL]
      change Reachable (Eq γ_ext) (Ctx.denote ε ![] Δ_r) δ at hreach
      rw [htele_eq] at hreach
      have hproj : ∀ {k : Nat} (Θ : Ctx ζ₀ 0 (ι₀.nparams + nf) (ι₀.nparams + nf + k))
          (η₁ : Slots.{u} (n + nf + nr + k)) (η₂ : Slots.{u} (ι₀.nparams + nf + k)),
          Reachable (Eq γ_ext) (Ctx.denote ε ![] (Ctx.substN (Fin.append ps' fds') k (Θ.map (.step .refl)))) η₁ →
          (∀ j : Fin k, η₁ (Fin.natAdd (n + nf + nr) j) = η₂ (Fin.natAdd (ι₀.nparams + nf) j)) →
          (∀ y : Fin (ι₀.nparams + nf), η₂ (y.castAdd k) = Fin.append vps vfds y) →
          Reachable (· = Fin.append vps vfds) (Ctx.denote m.atoms ![] Θ) η₂ := by
        intro k Θ
        induction Θ using Tele.addInduction with
        | nil =>
          intro η₁ η₂ _ _ h2
          exact .nil (funext h2)
        | snoc k Θ' A ih =>
          intro η₁ η₂ hrc h1 h2
          have hη₁ : η₁ = Slots.snoc (Fin.init η₁) (η₁ (Fin.last _)) := (Fin.snoc_init_self η₁).symm
          change Reachable (Eq γ_ext) ((Ctx.denote ε ![] (Ctx.substN (Fin.append ps' fds') k (Ctx.map (Sigs.Prefix.step .refl) Θ'))).snoc _) η₁ at hrc
          rw [hη₁, NestedZero.reachable_snoc_iff] at hrc
          obtain ⟨hprev, hlast⟩ := hrc
          refine .snoc (ih (Fin.init η₁) (Fin.init η₂) hprev (fun j => ?_) (fun y => ?_)) ?_
          · simpa [Fin.init] using h1 j.castSucc
          · exact h2 y
          · change η₁ (Fin.last _) ∈ ε[Fin.init η₁]⟦(A.map (.step .refl)).subst (Subst.liftN (Fin.append ps' fds') k)⟧ at hlast
            have hbase₁ := congrFun (Reachable.base hprev)
            have hinit₁ : Fin.init η₁ = Fin.append γ_ext (fun j : Fin k => η₁ (Fin.natAdd (n + nf + nr) j.castSucc)) := by
              funext z; cases z using Fin.addCases with
              | left a => rw [Fin.append_left]; exact (hbase₁ a).symm
              | right j => rw [Fin.append_right]; rfl
            have hinit₂ : Fin.init η₂ = Fin.append (Fin.append vps vfds) (fun j : Fin k => η₁ (Fin.natAdd (n + nf + nr) j.castSucc)) := by
              funext z; cases z using Fin.addCases with
              | left y => rw [Fin.append_left]; exact h2 y
              | right j => rw [Fin.append_right]; exact (h1 j.castSucc).symm
            rw [hinit₁, Expr.denote_substLiftN_append, hsub_pf, Expr.denote_map (.step .refl) hm, ← hinit₂] at hlast
            have hlast_eq : η₁ (Fin.last _) = η₂ (Fin.last _) := by
              simpa using h1 (Fin.last k)
            rw [hlast_eq] at hlast
            exact hlast
      exact hproj (rf₀.tele{ls'}) δ (Fin.append (Fin.append vps vfds) δ_r) hreach
        (fun j => by simp [δ_r]) (fun y => by simp)
    have hsem_r : m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) δ_r :
        (I₀.params ++ (I₀.ctors s₀ c₀).ordinaryTele ++ rf₀.tele){ls'} := by
      rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hvfds hreach_m
    have hrec_res := hrules.recr (γ := δ) (s := (ι₀.ctors s₀ c₀).recursiveTarget r) (l := v{ls})
      (ps₁ := fun p => (ps' p).wkN ar) (ps₂ := fun p => (ps' p).wkN ar)
      (ms₁ := fun t => (ms' t).wkN ar) (ms₂ := fun t => (ms' t).wkN ar)
      (mins₁ := fun t c => (mins' t c).wkN ar) (mins₂ := fun t c => (mins' t c).wkN ar)
      (is₁ := fun i => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i)
      (is₂ := fun i => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i)
      (maj₁ := (recFds' r).applyBound ar)
      (maj₂ := (recFds' r).applyBound ar)
      hRecAll
      (fun p => by
        refine ⟨rfl, ?_⟩
        rw [← Inductive.paramType_wkN, hδ_eq, Expr.denote_wkN, Expr.denote_wkN, hcast_δ]
        exact (hps'_sem p).mem)
      (fun t => by
        refine ⟨rfl, ?_⟩
        rw [← Env.allMotiveType_wkN, hδ_eq, Expr.denote_wkN, Expr.denote_wkN, hcast_δ]
        exact (hms'_sem t).mem)
      (fun t c => by
        refine ⟨rfl, ?_⟩
        rw [← Env.allCaseFnType_wkN, hδ_eq, Expr.denote_wkN, Expr.denote_wkN, hcast_δ]
        exact (hmins'_sem t c).mem)
      (fun i => by
        refine ⟨rfl, ?_⟩
        have hidx_wf := ((hE₀.inductiveWF η₀).recField_indices s₀ c₀ r i).instLevel ls'
        have hidx_sem := (soundness m.semDecls m.semDeclRules hE₀ hidx_wf _ hsem_r).mem
        have hlhs_i : ε[δ]⟦rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i⟧ =
            m.atoms[Fin.append (Fin.append vps vfds) δ_r]⟦((rf₀.indices i).instSelf η₀){ls'}⟧ := by
          have hi_eq : rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i =
              ((((rf₀.indices i).instSelf η₀){ls'}).map (.step .refl)).subst
                (Subst.liftN (Fin.append ps' fds') ar) := by
            rw [Expr.map_instL, Expr.map_instSelf]
            simp only [RecField.instantiatedIndices, rf', rf₀, ar, hblk, Inductive.map, Ctor.map, RecField.map]
            rfl
          rw [hi_eq, hδ_eq, Expr.denote_substLiftN_append, hsub_pf, Expr.denote_map (.step .refl) hm]
        have hrhs_i : ε[δ]⟦E'.allIndexType (.there η₀) ls' ((ι₀.ctors s₀ c₀).recursiveTarget r)
              (fun p => (ps' p).wkN ar) (fun j => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') j) i⟧ =
            m.atoms[Fin.append (Fin.append vps vfds) δ_r]⟦
              (E₀.allIndexType η₀ Level.param ((ι₀.ctors s₀ c₀).recursiveTarget r)
                (fun p => .var ⟨p.val, by omega⟩) (fun j => (rf₀.indices j).instSelf η₀) i){ls'}⟧ := by
          have hlift : ∀ (k : Nat) (x : Fin (ι₀.nparams + nf)),
              Subst.liftN (Fin.append ps' fds') k (x.castAdd k) = (Fin.append ps' fds' x).wkN k := by
            intro k; induction k with
            | zero => intro x; rfl
            | succ k ih =>
              intro x
              have hcast : x.castAdd (k + 1) = (x.castAdd k).castSucc := rfl
              rw [hcast, Subst.liftN, Subst.lift_castSucc, ih x]
              rfl
          have hait : E'.allIndexType (.there η₀) ls' ((ι₀.ctors s₀ c₀).recursiveTarget r)
              (fun p => (ps' p).wkN ar) (fun j => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') j) i =
              (((E₀.allIndexType η₀ Level.param ((ι₀.ctors s₀ c₀).recursiveTarget r)
                (fun p => .var ⟨p.val, by omega⟩) (fun j => (rf₀.indices j).instSelf η₀) i){ls'}).map
                (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs).subst
                (Subst.liftN (Fin.append ps' fds') ar) := by
            rw [Env.allIndexType_instL, Env.allIndexType_map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl),
              Env.allIndexType_subst]
            refine congrArg₂ (fun ps is => E'.allIndexType (.there η₀) ls' ((ι₀.ctors s₀ c₀).recursiveTarget r) ps is i) ?_ ?_
            · funext p
              change (ps' p).wkN ar = Subst.liftN (Fin.append ps' fds') ar ((p.castAdd nf).castAdd ar)
              rw [hlift ar (p.castAdd nf), Fin.append_left]
            · funext j
              rw [InstLevel.inst_apply, Expr.map_instL, Expr.map_instSelf]
              simp only [RecField.instantiatedIndices, rf', rf₀, ar, hblk, Inductive.map, Ctor.map, RecField.map]
              rfl
          rw [hait, hδ_eq, Expr.denote_substLiftN_append, hsub_pf,
            Expr.denote_map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs hm]
        rw [hlhs_i, hrhs_i]; exact hidx_sem)
      (by
        refine ⟨rfl, ?_⟩
        have hmem := hvrecFds r
        rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
          Realizes.denote.denotes_pi (reach := (· = Fin.append vps vfds)) rfl (fun _ _ => rfl)] at hmem
        have happ := Reachable.app_mem hreach_m hmem
        rw [SemTele.app_eq_apps] at happ
        have hmaj_lhs : ε[δ]⟦(recFds' r).applyBound ar⟧ = Aczel.apps (vrecFds r) δ_r := by
          rw [hδ_eq, Expr.denote_applyBound, hcast_δ]
          simp [recFds', γ_ext, Expr.denote]
        have hmaj_rhs : ε[δ]⟦I₀'.sortType (.there η₀) ((ι₀.ctors s₀ c₀).recursiveTarget r) ls'
              (fun p => (ps' p).wkN ar) (fun i => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i)⟧ =
            m.atoms[Fin.append (Fin.append vps vfds) δ_r]⟦
              I₀.sortType η₀ ((ι₀.ctors s₀ c₀).recursiveTarget r) ls'
                (fun p => (Expr.var (p.castAdd nf)).wkN ar) (fun i => ((rf₀.indices i).instSelf η₀){ls'})⟧ := by
          have hlift : ∀ (k : Nat) (x : Fin (ι₀.nparams + nf)),
              Subst.liftN (Fin.append ps' fds') k (x.castAdd k) = (Fin.append ps' fds' x).wkN k := by
            intro k; induction k with
            | zero => intro x; rfl
            | succ k ih =>
              intro x
              have hcast : x.castAdd (k + 1) = (x.castAdd k).castSucc := rfl
              rw [hcast, Subst.liftN, Subst.lift_castSucc, ih x]
              rfl
          have hvar : ∀ (k : Nat) (x : Fin (ι₀.nparams + nf)),
              (Expr.var x : Expr ζ₀ 0 (ι₀.nparams + nf)).wkN k = .var (x.castAdd k) := by
            intro k; induction k with
            | zero => intro x; rfl
            | succ k ih =>
              intro x
              change ((Expr.var x : Expr ζ₀ 0 (ι₀.nparams + nf)).wkN k).wk = _
              rw [ih x]; simp [Expr.wk]; split <;> first | rfl | omega
          have hst : I₀'.sortType (.there η₀) ((ι₀.ctors s₀ c₀).recursiveTarget r) ls'
                (fun p => (ps' p).wkN ar) (fun i => rf'.instantiatedIndices (.there η₀) ls' (Fin.append ps' fds') i) =
              ((I₀.sortType η₀ ((ι₀.ctors s₀ c₀).recursiveTarget r) ls'
                (fun p => (Expr.var (p.castAdd nf)).wkN ar)
                (fun i => ((rf₀.indices i).instSelf η₀){ls'})).map (.step .refl)).subst
                (Subst.liftN (Fin.append ps' fds') ar) := by
            simp only [hblk, Inductive.sortType_map, Inductive.sortType_subst, RecField.instantiatedIndices,
              rf', rf₀, ar, Inductive.map, Ctor.map, RecField.map]
            refine congrArg₂ (fun ps is => (I₀.map (.step .refl)).sortType (.there η₀) ((ι₀.ctors s₀ c₀).recursiveTarget r) ls' ps is) ?_ ?_
            · funext p
              rw [hvar]
              change (ps' p).wkN ar = Subst.liftN (Fin.append ps' fds') ar ((p.castAdd nf).castAdd ar)
              rw [hlift ar (p.castAdd nf), Fin.append_left]
            · funext j
              rw [Expr.map_instL, Expr.map_instSelf]
              rfl
          rw [hst, hδ_eq, Expr.denote_substLiftN_append, hsub_pf, Expr.denote_map (.step .refl) hm]
        rw [hmaj_lhs, hmaj_rhs]
        simpa [Fin.append_right] using happ)
    exact hrec_res.mem
  have hmin_eq : ε[γ_ext]⟦mins' (.inl s₀) c₀⟧ =
      ε[γ]⟦Ctx.lam
        (match fieldIdx with
         | .inl f => (ι₀.ctors s₀ c₀).caseOrdinary f
         | .inr r => (ι₀.ctors s₀ c₀).caseRecursive r)
        (I₀'.caseTele (.there η₀) ls' (ps{ls}) (ms{ls}) s₀ c₀)⟧ := by
    have h1 : ε[γ_ext]⟦mins' (.inl s₀) c₀⟧ = ε[γ]⟦mins₁ (.inl s₀) c₀⟧ := by
      simp [mins', γ_ext, Expr.denote_wkN]
    rw [h1, (hmins_sem (.inl s₀) c₀).eq, hmin, Ctx.lam_instL, Inductive.caseTele_instL]
    cases fieldIdx <;> simp [CtorSig.caseOrdinary, CtorSig.caseRecursive, CtorSig.fieldOrdinary, CtorSig.fieldRecursive, I₀', E', ls']
  -- Reachability of `γ_case := Fin.append γ_ext ihs` in `caseTele (.there η₀) ls' (ps{ls}) (ms{ls}) s₀ c₀`.
  have hreach_field : Reachable (· = γ)
      (Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).fieldTele I₀' (.there η₀) ls' (ps{ls}))) γ_ext :=
    proj_there_reach_field (I := I) (m := m) hm η₀ s₀ c₀ (fun p => (hps_sem p).eq.symm) hord_mem hvrecFds
  have hih_den_eq : ∀ r : Fin nr,
      ε[γ_ext]⟦((I₀'.ctors s₀ c₀).ihType (.there η₀) ls' (ps{ls}) (ms{ls}) r)⟧ =
      ε[γ_ext]⟦((I₀'.ctors s₀ c₀).recursive r).ihType (.there η₀) ls' ms' (Fin.append ps' fds') (recFds' r)⟧ := by
    intro r
    let rf := (I₀'.ctors s₀ c₀).recursive r
    let ar := (ι₀.ctors s₀ c₀).recursiveArity r
    let σ₁ : Subst (ζ₀.snoc (.inductive ι)) 0 (ι₀.nparams + nf) (n + nf + nr) :=
      Fin.append ((ι₀.ctors s₀ c₀).fieldParams (ps{ls})) (ι₀.ctors s₀ c₀).fieldOrdinary
    let σ₂ : Subst (ζ₀.snoc (.inductive ι)) 0 (ι₀.nparams + nf) (n + nf + nr) := Fin.append ps' fds'
    have hσ_eq : (fun x => ε[γ_ext]⟦σ₁ x⟧) = (fun x => ε[γ_ext]⟦σ₂ x⟧) := by
      funext x; cases x using Fin.addCases with
      | left p =>
        dsimp only [σ₁, σ₂, ps']
        rw [Fin.append_left, Fin.append_left]
        unfold CtorSig.fieldParams
        rw [Expr.denote_wkN, Expr.denote_wkN, Expr.denote_wkN, Expr.denote_wkN, hγ_sub]
        exact (hps_sem p).eq.symm
      | right f =>
        dsimp only [σ₁, σ₂, fds']
        rw [Fin.append_right, Fin.append_right]
        unfold CtorSig.fieldOrdinary
        rw [Expr.denote_wkN, Expr.denote, Expr.denote]
    have hm_eq : ∀ t, ε[γ_ext]⟦((ms{ls} t).wkN nf).wkN nr⟧ = ε[γ_ext]⟦ms' t⟧ := fun t => by
      simp only [ms', Expr.denote_wkN, hγ_sub]
      exact (hms_sem t).eq.symm
    refine pi_substN_denote_congr hσ_eq (rf.tele{ls'}) _ _ fun δ => ?_
    have hsub_ext : (fun v : Fin (n + nf + nr) => Fin.append γ_ext δ (v.castAdd ar)) = γ_ext :=
      funext fun v => Fin.append_left γ_ext δ v
    simp only [Inductive.motiveResult, Expr.denote_apps, Expr.denote, Expr.denote_wkN]
    change Aczel.app (Aczel.apps (ε[fun v : Fin (n + nf + nr) => Fin.append γ_ext δ (v.castAdd ar)]⟦((ms{ls} _).wkN nf).wkN nr⟧) _) _ =
      Aczel.app (Aczel.apps (ε[fun v : Fin (n + nf + nr) => Fin.append γ_ext δ (v.castAdd ar)]⟦ms' _⟧) _) _
    rw [hsub_ext, hm_eq]
    congr 2
    funext i
    simp only [RecField.instantiatedIndices]
    rw [Expr.denote_substLiftN_append, Expr.denote_substLiftN_append, hσ_eq]
  have hreach_ih : Reachable (· = γ_ext)
      (Ctx.denote ε ![] ((I₀'.ctors s₀ c₀).ihTele (.there η₀) ls' (ps{ls}) (ms{ls})))
      (Fin.append γ_ext ihs) := by
    have hofTypes : ∀ {k : Nat} (tys : Fin k → Expr (ζ₀.snoc (.inductive ι)) 0 (n + nf + nr))
        (vs : Slots.{u} k),
        (∀ i : Fin k, vs i ∈ ε[γ_ext]⟦tys i⟧) →
        Reachable (· = γ_ext) (Ctx.denote ε ![] (Ctx.ofTypes tys)) (Fin.append γ_ext vs) := by
      intro k
      induction k with
      | zero =>
        intro tys vs _
        have : vs = ![] := Subsingleton.elim _ _
        subst this
        exact .nil (by funext x; simp)
      | succ k ih =>
        intro tys vs hvs
        rw [NestedZero.append_snoc_init]
        change Reachable (· = γ_ext) ((Ctx.denote ε ![] (Ctx.ofTypes fun i => tys i.castSucc)).snoc _) _
        rw [NestedZero.reachable_snoc_iff]
        refine ⟨ih (fun prev => tys prev.castSucc) (Fin.init vs) (fun prev => hvs prev.castSucc), ?_⟩
        change vs (Fin.last k) ∈ ε[Fin.append γ_ext (Fin.init vs)]⟦(tys (Fin.last k)).wkN k⟧
        rw [Expr.denote_wkN]
        have hcast : (fun v : Fin (n + nf + nr) => Fin.append γ_ext (Fin.init vs) (v.castAdd k)) = γ_ext := by
          funext v; simp
        rw [hcast]
        exact hvs (Fin.last k)
    exact hofTypes _ ihs fun r => by rw [hih_den_eq r]; exact hih_mem r
  let γ_case : Slots.{u} (n + nf + nr + nr) := Fin.append γ_ext ihs
  have hreach_case : Reachable (· = γ)
      (Ctx.denote ε ![] (I₀'.caseTele (.there η₀) ls' (ps{ls}) (ms{ls}) s₀ c₀)) γ_case := by
    rw [Inductive.caseTele, NestedZero.ctx_denote_append]
    exact Reachable.append (Reachable.mono hreach_ih fun _ h => h ▸ hreach_field)
  rw [proj_there_iotaRhs_eq (E := E₀.snoc (.inductive I)) (.there η₀) s₀ c₀
    (fun f => by dsimp only [fds', Expr.denote]; exact (Fin.append_left (Fin.append γ vfds) vrecFds (Fin.natAdd n f)).trans (Fin.append_right γ vfds f))
    (fun r => by dsimp only [recFds', Expr.denote]; exact Fin.append_right (Fin.append γ vfds) vrecFds r)
    hreach_case _ hmin_eq]
  cases fieldIdx with
  | inl f =>
    unfold CtorSig.caseOrdinary CtorSig.fieldOrdinary
    rw [Expr.denote_wkN, Expr.denote_wkN, Expr.denote]
    change Fin.append (Fin.append (Fin.append γ vfds) vrecFds) ihs (((Fin.natAdd n f).castAdd nr).castAdd nr) = vfds f
    rw [Fin.append_left, Fin.append_left, Fin.append_right]
  | inr r =>
    unfold CtorSig.caseRecursive CtorSig.fieldRecursive
    rw [Expr.denote_wkN, Expr.denote]
    change Fin.append (Fin.append (Fin.append γ vfds) vrecFds) ihs ((Fin.natAdd (n + nf) r).castAdd nr) = vrecFds r
    rw [Fin.append_left, Fin.append_right]

theorem midAtoms_denote_eq_of_selfUniformNoRec
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {n : Nat} {hn : ι.nparams ≤ n}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (hsu : e.SelfUniformNoRec E₀ I hn Γ)
    {γ : Slots.{u} n}
    (hγ_p : ∀ p : Fin ι.nparams, γ ⟨p.val, by omega⟩ = vps p)
    (hγ_mid : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨ γ : Γ{ls})
    (hγ_cand : (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[![]] ⊨ γ : Γ{ls}) :
    (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦e{ls}⟧ =
      (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[γ]⟦e{ls}⟧ := by
  let ε₁ := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let ε₂ := candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps)
  have hm₁ := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm₂ := candAtoms_map m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps)
  have hs₁ := midAtoms_hself m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hs₂ := candAtoms_hself m ls vps (levelOf I ls) (level_eq_succ hpos) (fixTableAt m hE₀ hB S hvalid ls vps)
  induction hsu with
  | of_selfUniform h =>
    exact Expr.denote_eq_of_selfUniform hm₁ hm₂ (midAtoms_ind_eq_candAtoms m hE₀ hB S hvalid hpos hvps) h hγ_p
  | defeq hdef _ ih =>
    have h1 := (soundness_noRec m hm₁ hs₁ (hdef.instLevel ls) γ hγ_mid).eq
    have h2 := (soundness_noRec m hm₂ hs₂ (hdef.instLevel ls) γ hγ_cand).eq
    exact h1.trans ((ih hγ_p hγ_mid hγ_cand).trans h2.symm)
  | app _ _ ihf iha =>
    change Aczel.app (ε₁[γ]⟦_⟧) (ε₁[γ]⟦_⟧) = Aczel.app (ε₂[γ]⟦_⟧) (ε₂[γ]⟦_⟧)
    exact congrArg₂ Aczel.app (ihf hγ_p hγ_mid hγ_cand) (iha hγ_p hγ_mid hγ_cand)
  | lam _ _ iht ihb =>
    simp only [Expr.inst_lam, Expr.denote]
    have ht := iht hγ_p hγ_mid hγ_cand
    rw [ht]
    exact Aczel.lam_congr fun x hx =>
      ihb (fun p => by
            have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt ‹_›
            simpa [Slots.snoc, Fin.snoc, hp] using hγ_p p)
          (hγ_mid.snoc (ht ▸ hx)) (hγ_cand.snoc hx)
  | forallE _ _ iht ihb =>
    simp only [Expr.inst_forallE, Expr.denote]
    have ht := iht hγ_p hγ_mid hγ_cand
    rw [ht]
    exact Aczel.pi_congr fun x hx =>
      ihb (fun p => by
            have hp : p.val < _ := Nat.lt_of_lt_of_le p.isLt ‹_›
            simpa [Slots.snoc, Fin.snoc, hp] using hγ_p p)
          (hγ_mid.snoc (ht ▸ hx)) (hγ_cand.snoc hx)
  | letE _ ih =>
    simp only [Expr.inst_letE, Expr.denote]
    rw [← Expr.denote_inst, ← Expr.denote_inst]
    simpa [Expr.instL_inst] using ih hγ_p hγ_mid hγ_cand
  | ind_here s is _ ih =>
    simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply, Expr.inst_var]
    have hps_eq : (fun p : Fin ι.nparams => γ ⟨p.val, by omega⟩) = vps := funext hγ_p
    have his_eq : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
      funext fun i => ih i hγ_p hγ_mid hγ_cand
    rw [hps_eq, his_eq]
    exact midAtoms_ind_eq_candAtoms m hE₀ hB S hvalid hpos hvps s _
  | ind_there η₀ s ls₀ ps is _ _ ihp ihi =>
    simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
    have hps_eq : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ :=
      funext fun p => ihp p hγ_p hγ_mid hγ_cand
    have his_eq : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
      funext fun i => ihi i hγ_p hγ_mid hγ_cand
    rw [hps_eq, his_eq]
    exact (congrFun hm₁ (.ind η₀ s _ _ _)).trans (congrFun hm₂ (.ind η₀ s _ _ _)).symm
  | ctor_there η₀ s c ls₀ ps fds rfs _ _ _ ihp ihf ihr =>
    simp only [Expr.inst_ctor, Expr.denote, InstLevel.inst_apply]
    have hps_eq : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ :=
      funext fun p => ihp p hγ_p hγ_mid hγ_cand
    have hfd_eq : (fun f => ε₁[γ]⟦(fds f){ls}⟧) = fun f => ε₂[γ]⟦(fds f){ls}⟧ :=
      funext fun f => ihf f hγ_p hγ_mid hγ_cand
    have hrf_eq : (fun r => ε₁[γ]⟦(rfs r){ls}⟧) = fun r => ε₂[γ]⟦(rfs r){ls}⟧ :=
      funext fun r => ihr r hγ_p hγ_mid hγ_cand
    rw [hps_eq, hfd_eq, hrf_eq]
    exact (congrFun hm₁ (.ctor η₀ s c _ _ _ _)).trans (congrFun hm₂ (.ctor η₀ s c _ _ _ _)).symm
  | recr_there η₀ s ls₀ v ps ms mins is maj _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.inst_recr, Expr.denote, InstLevel.inst_apply]
    have hps_eq : (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ :=
      funext fun p => ihp p hγ_p hγ_mid hγ_cand
    have hms_eq : (fun t => ε₁[γ]⟦(ms{ls}) t⟧) = fun t => ε₂[γ]⟦(ms{ls}) t⟧ :=
      funext fun t => ihm t hγ_p hγ_mid hγ_cand
    have hmin_eq : (fun t c => ε₁[γ]⟦(mins t c){ls}⟧) = fun t c => ε₂[γ]⟦(mins t c){ls}⟧ :=
      funext fun t => funext fun c => ihmin t c hγ_p hγ_mid hγ_cand
    have his_eq : (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ :=
      funext fun i => ihi i hγ_p hγ_mid hγ_cand
    rw [hps_eq, hms_eq, hmin_eq, his_eq, ihmaj hγ_p hγ_mid hγ_cand]
    exact (congrFun hm₁ (.recr η₀ s _ _ _ _ _ _ _)).trans (congrFun hm₂ (.recr η₀ s _ _ _ _ _ _ _)).symm
  | quot_there η₀ l α r _ _ ihα ihr =>
    simp only [Expr.inst_quot, Expr.denote, ihα hγ_p hγ_mid hγ_cand, ihr hγ_p hγ_mid hγ_cand]
    exact (congrFun hm₁ (.quot η₀ _ _ _)).trans (congrFun hm₂ (.quot η₀ _ _ _)).symm
  | quotMk_there η₀ l α r a _ _ _ ihα ihr iha =>
    simp only [Expr.inst_quotMk, Expr.denote, ihα hγ_p hγ_mid hγ_cand, ihr hγ_p hγ_mid hγ_cand, iha hγ_p hγ_mid hγ_cand]
    exact (congrFun hm₁ (.quotMk η₀ _ _ _ _)).trans (congrFun hm₂ (.quotMk η₀ _ _ _ _)).symm
  | quotLift_there η₀ l₁ l₂ α r β f h' a _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.inst_quotLift, Expr.denote, ihα hγ_p hγ_mid hγ_cand, ihr hγ_p hγ_mid hγ_cand,
      ihβ hγ_p hγ_mid hγ_cand, ihf hγ_p hγ_mid hγ_cand, ihh hγ_p hγ_mid hγ_cand, iha hγ_p hγ_mid hγ_cand]
    exact (congrFun hm₁ (.quotLift η₀ _ _ _ _ _ _ _ _)).trans (congrFun hm₂ (.quotLift η₀ _ _ _ _ _ _ _ _)).symm
  | quotInd_there η₀ l α r β f a _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [Expr.inst_quotInd, Expr.denote, ihα hγ_p hγ_mid hγ_cand, ihr hγ_p hγ_mid hγ_cand,
      ihβ hγ_p hγ_mid hγ_cand, ihf hγ_p hγ_mid hγ_cand, iha hγ_p hγ_mid hγ_cand]
    exact (congrFun hm₁ (.quotInd η₀ _ _ _ _ _ _)).trans (congrFun hm₂ (.quotInd η₀ _ _ _ _ _ _)).symm
  | proj_there η₀ s₀ c₀ hc₀ hi ls₀ v ps ms mins maj T fieldIdx hlv hmaj hrec hT hmin _ ihmaj =>
    by_cases hv0 : v{ls}.eval ![] = 0
    · have h1 := (soundness_noRec m hm₁ hs₁ (hrec.instLevel ls) γ hγ_mid).mem
      have hT1 := (soundness_noRec m hm₁ hs₁ (hT.instLevel ls) γ hγ_mid).mem
      have h2 := (soundness_noRec m hm₂ hs₂ (hrec.instLevel ls) γ hγ_cand).mem
      have hT2 := (soundness_noRec m hm₂ hs₂ (hT.instLevel ls) γ hγ_cand).mem
      simp only [Expr.inst_sort, Expr.denote, hv0] at hT1 hT2
      exact (NestedZero.mem_truth_eq_empty hT1 h1).trans (NestedZero.mem_truth_eq_empty hT2 h2).symm
    · have hpos₀ : ((E₀.get η₀).block.level{ls₀{ls}}).eval ![] ≠ 0 := by
        have h := hlv (Level.eval ![] ∘ ls)
        rw [← Level.eval_inst] at h
        rcases h with h0 | hp
        · exact False.elim (hv0 h0)
        · simpa [Level.eval_inst, Function.comp_def] using hp
      obtain ⟨vfds₁, vrecFds₁, hpack₁, heval₁⟩ :=
        proj_there_denote_eq_field m hE₀ hm₁ hs₁ hγ_mid η₀ s₀ c₀ hc₀ hi ls₀ v ps ms mins maj T fieldIdx hpos₀ hmaj hrec hmin
      obtain ⟨vfds₂, vrecFds₂, hpack₂, heval₂⟩ :=
        proj_there_denote_eq_field m hE₀ hm₂ hs₂ hγ_cand η₀ s₀ c₀ hc₀ hi ls₀ v ps ms mins maj T fieldIdx hpos₀ hmaj hrec hmin
      have ⟨hfds, hrfs⟩ := entryValue_packFin_eq_fields (hpack₁.symm.trans ((ihmaj hγ_p hγ_mid hγ_cand).trans hpack₂))
      rw [heval₁, heval₂, hfds, hrfs]

theorem midAtoms_auxParams_eq
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) (a : Fin ι.nnested)
    (hunif : ∀ q', ((I.auxSorts a).params q').SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl)))
    (q : Fin (I.auxSorts a).containerSig.nparams) :
    (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧ =
      (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[vps]⟦((I.auxSorts a).params q){ls}⟧ := by
  have hm₁ := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm₂ := candAtoms_map m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps)
  have hγ_mid : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨
      vps : (I.params.map (.step .refl)){ls} := fun p => by
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hm₁]
    exact hvps p
  have hγ_cand : (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[![]] ⊨
      vps : (I.params.map (.step .refl)){ls} := fun p => by
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hm₂]
    exact hvps p
  exact midAtoms_denote_eq_of_selfUniformNoRec m hE₀ hB S hvalid hpos hvps (hunif q) (fun _ => rfl) hγ_mid hγ_cand

theorem ctx_denote_map_step_eq {ζ₀ : Sigs} {ι : IndSig} {a b : Nat}
    {ε₀ : Atom ζ₀ 0 → ZFSet.{u}}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hm₁ : AtomsMap (.step (sig := .inductive ι) .refl) ε₀ ε₁)
    (hm₂ : AtomsMap (.step (sig := .inductive ι) .refl) ε₀ ε₂)
    (Δ : Ctx ζ₀ 0 a b) :
    Ctx.denote ε₁ ![] (Δ.map (.step (sig := .inductive ι) .refl)) =
      Ctx.denote ε₂ ![] (Δ.map (.step (sig := .inductive ι) .refl)) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact congrArg₂ Tele.snoc ih (funext fun γ =>
      (Expr.denote_map (.step .refl) hm₁ γ t).trans (Expr.denote_map (.step .refl) hm₂ γ t).symm)

theorem midAtoms_recField_eq_candAtoms
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hauxUnif : ∀ s c r (a : Fin ι.nnested), (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q, ((I.auxSorts a).params q).SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl)))
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields)
    (vfds : Slots.{u} (ι.ctors s c).nfields) :
    (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[Fin.append vps vfds]⟦(((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
      (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧ =
    (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[Fin.append vps vfds]⟦
      (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
        (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧ := by
  let ε₁ := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let ε₂ := candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps)
  have hm₁ := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm₂ := candAtoms_map m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps)
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id]
  rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote,
      Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote]
  have htele : Ctx.denote ε₁ ![] (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}) =
      Ctx.denote ε₂ ![] (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}) := by
    have hmapTele : (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele =
        (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) := rfl
    rw [hmapTele, ← Ctx.map_instL]
    exact ctx_denote_map_step_eq hm₁ hm₂ _
  conv_lhs => rw [htele]
  refine SemTele.fold_congr _ Aczel.pi (fun _ _ _ h => Aczel.pi_congr h) (Fin.append vps vfds) fun d hd => ?_
  have hd_left : ∀ p : Fin ι.nparams,
      d ((p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity r)) = vps p := fun p => by
    have hp := congrFun hd.base (p.castAdd (ι.ctors s c).nfields)
    rw [Fin.append_left] at hp
    exact (congrArg d (Fin.ext rfl)).trans hp
  have hidxEq : ∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
      ε₁[d]⟦(((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧ =
      ε₂[d]⟦(((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧ := by
    intro i
    obtain ⟨e₀, he₀⟩ := hrecIdx s c r i
    have h1 : (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here) =
        e₀.map (.step .refl) := by
      change ((((I.ctors s c).recursive r).indices i).mapHead
        ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here = _
      rw [Expr.instSelf_liftSelf_step, he₀]
    rw [h1, ← Expr.map_instL, Expr.denote_map (.step .refl) hm₁, Expr.denote_map (.step .refl) hm₂]
  have hsort : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t)
      (idxs : Fin (ι.allNindices t) →
        Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
      (∀ i, ε₁[d]⟦idxs i⟧ = ε₂[d]⟦idxs i⟧) →
      ε₁[d]⟦(I.map (.step (sig := .inductive ι) .refl)).sortType .here t ls
        (fun p => (Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN ((ι.ctors s c).recursiveArity r)) idxs⟧ =
      ε₂[d]⟦(I.map (.step (sig := .inductive ι) .refl)).sortType .here t ls
        (fun p => (Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN ((ι.ctors s c).recursiveArity r)) idxs⟧ := by
    intro t ht idxs hidxs
    cases t with
    | inl s' =>
      simp only [Inductive.sortType, Expr.denote, Expr.denote_wkN]
      have hps₁ : (fun p : Fin ι.nparams => d ((p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity r))) = vps :=
        funext hd_left
      have his : (fun i => ε₁[d]⟦idxs i⟧) = (fun i => ε₂[d]⟦idxs i⟧) := funext hidxs
      simp only [hps₁, his]
      exact midAtoms_ind_eq_candAtoms m hE₀ hB S hvalid hpos hvps s' _
    | inr a =>
      simp only [Inductive.sortType, Expr.denote]
      have hps : (fun q : Fin ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).containerSig.nparams =>
          ε₁[d]⟦((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls (fun p => (Expr.var (p.castAdd _)).wkN _) q)⟧) =
        (fun q : Fin ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).containerSig.nparams =>
          ε₂[d]⟦((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls (fun p => (Expr.var (p.castAdd _)).wkN _) q)⟧) := by
        funext q
        simp only [Inductive.auxParams, Inductive.map, AuxSort.map]
        rw [Expr.instSelf_liftSelf_step, Expr.denote_subst, Expr.denote_subst]
        have hsub₁ : (fun p : Fin ι.nparams => ε₁[d]⟦(Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN _⟧) = vps := by
          funext p; simp only [Expr.denote_wkN, Expr.denote]; exact (congrArg d (Fin.ext rfl)).trans (hd_left p)
        have hsub₂ : (fun p : Fin ι.nparams => ε₂[d]⟦(Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN _⟧) = vps := by
          funext p; simp only [Expr.denote_wkN, Expr.denote]; exact (congrArg d (Fin.ext rfl)).trans (hd_left p)
        rw [hsub₁, hsub₂]
        exact midAtoms_auxParams_eq m hE₀ hB S hvalid hpos hvps a (hauxUnif s c r a ht) q
      have his : (fun i : Fin (((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).containerSig.nindices ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).sort) => ε₁[d]⟦idxs (i.cast ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).nindices_eq)⟧) =
          (fun i : Fin (((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).containerSig.nindices ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).sort) => ε₂[d]⟦idxs (i.cast ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).nindices_eq)⟧) :=
        funext fun i => hidxs (i.cast _)
      rw [hps, his]
      exact (congrFun hm₁ (.ind (I.auxSorts a).head _ _ _ _)).trans (congrFun hm₂ (.ind (I.auxSorts a).head _ _ _ _)).symm
  exact hsort ((ι.ctors s c).recursiveTarget r) rfl _ hidxEq

theorem midAtoms_emptySort
    (hsupp : I.NestedSupported₀ E₀)
    (s : Fin ι.nsorts) (h0 : ι.nctors s = 0)
    (ls : Fin ι.nlevels → Level 0) (hpos : I.level{ls}.eval ![] ≠ 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) = ∅ := by
  classical
  rw [midAtoms_ind_here, ite_eq_right hpos]
  split
  · rename_i hvps
    rw [fixTableAt_eq]
    exact fixTable_emptySort m hE₀ hB S hvalid ls vps (levelOf I ls)
      (level_eq_succ hpos) auxIdx haux hsupp.ordSmall hsupp.recSmall
      hsupp.recIdxNoHere hvps s h0 vis
  · rfl

theorem midAtoms_ctor_mem
    (hsupp : I.NestedSupported₀ E₀)
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields)
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    (hrecs : ∀ r, vrecFds r ∈ (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[Fin.append vps vfds]⟦(((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
        (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds) ∈
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps
          (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧)) := by
  rw [midAtoms_ctor_here m hE₀ hB S hvalid hpos, midAtoms_ind_here_of_mem m hE₀ hB S hvalid hpos hvps, fixTableAt_eq]
  exact fixTable_ctor_mem m hE₀ hB S hvalid ls vps (levelOf I ls)
    (level_eq_succ hpos) auxIdx haux hsupp.ordSmall hsupp.recSmall
    hsupp.recIdxNoHere hvps s c vfds vrecFds hctx
    (fun r => by
      have heq := midAtoms_recField_eq_candAtoms m hE₀ hB S hvalid
        (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        hsupp.recIdxNoHere hsupp.primAuxParamsUniform hpos hvps s c r vfds
      rw [fixTableAt_eq] at heq
      rw [← heq]
      exact hrecs r)

theorem midAtoms_posDecode
    (hsupp : I.NestedSupported₀ E₀)
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) (v : ZFSet.{u})
    (hv : v ∈ midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
      (.ind .here s ls vps vis)) :
    ∃ (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields)
      (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
      (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      (∀ r, vrecFds r ∈ (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[Fin.append vps vfds]⟦
        (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
          (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
      (∀ i, m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧ = vis i) ∧
      v = entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) := by
  rw [midAtoms_ind_here_of_mem m hE₀ hB S hvalid hpos hvps vis, fixTableAt_eq] at hv
  obtain ⟨c, vfds, vrecFds, hctx, hrecs, htgt, hpack⟩ :=
    fixTable_posDecode m hE₀ hB S hvalid ls vps (levelOf I ls)
      (level_eq_succ hpos) auxIdx haux hsupp.ordSmall hsupp.recSmall
      hsupp.recIdxNoHere hvps s vis v hv
  exact ⟨c, vfds, vrecFds, hctx,
    fun r => by
      have heq := midAtoms_recField_eq_candAtoms m hE₀ hB S hvalid
        (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        hsupp.recIdxNoHere hsupp.primAuxParamsUniform hpos hvps s c r vfds
      rw [fixTableAt_eq] at heq
      rw [heq]
      exact hrecs r,
    htgt, hpack⟩

/-- Auxiliary-view constructor decoding under `midAtoms`: for any member `v` of an auxiliary sort
`a` at well-formed parameters `vps`, `v` decodes into a constructor `c : Fin (ι.auxNctors a)`
with well-typed fields in the container head `(I.auxSorts a).head` and canonical `entryValue` packing. -/
theorem midAtoms_aux_posDecode
    {ls : Fin ι.nlevels → Level 0} (hposI : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (a : Fin ι.nnested) (vis : Slots.{u} (ι.auxNindices a)) (v : ZFSet.{u})
    (hv : v ∈ m.atoms (.ind (I.auxSorts a).head (I.auxSorts a).sort (I.auxLevels a ls)
      (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧)
      (fun i => vis (i.cast (I.auxSorts a).nindices_eq)))) :
    ∃ (c : Fin (ι.auxNctors a))
      (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
      (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields),
      let aux := I.auxSorts a
      let I_a := (E₀.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let h := aux.ctorArity_eq c
      let vps_a := fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦(aux.params q){ls}⟧
      (m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast h.1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){I.auxLevels a ls}) ∧
      (∀ r : Fin (aux.containerSig.ctors aux.sort c').nrecFields,
        vrecFds (r.cast h.2) ∈ m.atoms[Fin.append vps_a (fun f => vfds (f.cast h.1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
            (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
      (∀ i : Fin (ι.auxNindices a),
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast h.1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){I.auxLevels a ls}⟧ = vis i) ∧
      v = entryValue (tagOf aux.sort c') (packFin vfds (tuple vrecFds)) := by
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let vps_a : Slots.{u} aux.containerSig.nparams :=
    fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦(aux.params q){ls}⟧
  have hpub := m.sound.inductivePublic aux.head (I.auxLevels a ls)
  by_cases h0 : aux.containerSig.nctors aux.sort = 0
  · exact absurd (hpub.emptySort aux.sort h0 vps_a _ ▸ hv) (notMem_empty v)
  · have hpos : 0 < aux.containerSig.nctors aux.sort := Nat.pos_of_ne_zero h0
    have hnz : I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
      have hgen : ∀ (st : NestedState E₀ I) (hst : StateEqNoRec E₀ I st (NestedState.ofAux I a))
          (hval : NestedStateValid₀ S st),
          I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
        intro st hst hval
        obtain ⟨ps, rfl, _⟩ := hst
        exact hval.level_ne_zero_of_ne_zero hpos hposI
      exact hgen (S (auxIdx a)) (haux a) (hvalid (auxIdx a))
    have hvps_a : m.atoms[![]] ⊨ vps_a : I_a.params{I.auxLevels a ls} := by
      have hgen : ∀ (st : NestedState E₀ I) (hst : StateEqNoRec E₀ I st (NestedState.ofAux I a)),
          m.atoms[![]] ⊨ vps_a : I_a.params{I.auxLevels a ls} := by
        intro st hst
        obtain ⟨ps, rfl, hps⟩ := hst
        have hps' : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := fun v => by
          rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
            Expr.denote_map (.step .refl) (midAtoms_map m hE₀ hB S hvalid), Ctx.get_instL]
          exact hvps v
        intro q
        have hdq := (hps q).instLevel ls
        have hsr := soundness_noRec m (midAtoms_map m hE₀ hB S hvalid)
          (midAtoms_hself m hE₀ hB S hvalid) hdq vps hps'
        have hsem := hsr.mem
        rw [hsr.eq] at hsem
        dsimp only [NestedState.ofAux] at hsem
        have hblk : ((E₀.snoc (.inductive I)).get (.there aux.head)).block =
            I_a.map (.step .refl) := Entry.block_map (E₀.get aux.head) (.step .refl)
        change (midAtoms m hE₀ hB S hvalid)[vps]⟦(aux.params q){ls}⟧ ∈
          (midAtoms m hE₀ hB S hvalid)[vps]⟦((((E₀.snoc (.inductive I)).get (.there aux.head)).block.paramType
            aux.levels aux.params q)){ls}⟧ at hsem
        rw [hblk, Inductive.paramType_instL, ← Inductive.paramType_eq_get_subst, Expr.denote_subst] at hsem
        dsimp only [Inductive.map] at hsem
        rw [Ctx.get_map, ← Expr.map_instL,
          Expr.denote_map (.step .refl) (midAtoms_map m hE₀ hB S hvalid)] at hsem
        rw [← Ctx.get_instL]
        exact hsem
      exact hgen (S (auxIdx a)) (haux a)
    obtain ⟨c', vfds', vrecFds', hctx', hrecs', htgt', hpack'⟩ :=
      hpub.posDecode aux.sort vps_a (fun i => vis (i.cast aux.nindices_eq)) v hnz hvps_a hv
    let c : Fin (ι.auxNctors a) := c'.cast aux.nctors_eq
    have hcEq : c.cast aux.nctors_eq.symm = c' := by ext; rfl
    let h := aux.ctorArity_eq c
    let vfds : Slots.{u} (ι.auxCtors a c).ctorNfields :=
      fun f => vfds' (f.cast (by rw [← hcEq]; exact h.1.symm))
    let vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields :=
      fun r => vrecFds' (r.cast (by rw [← hcEq]; exact h.2.symm))
    have hpack : entryValue (tagOf aux.sort c') (packFin vfds' (tuple vrecFds')) =
        entryValue (tagOf aux.sort (c.cast aux.nctors_eq.symm)) (packFin vfds (tuple vrecFds)) := by
      rw [hcEq]
      congr 1
      have h1 : packFin vfds (tuple vrecFds) = packFin vfds' (tuple vrecFds) :=
        packFin_cast (by rw [← hcEq]; exact h.1) vfds' (tuple vrecFds)
      have h2 : tuple vrecFds = tuple vrecFds' :=
        tuple_cast (by rw [← hcEq]; exact h.2) vrecFds'
      rw [h1, h2]
    have hcSub : ∀ (c₁ c₂ : Fin (aux.containerSig.nctors aux.sort)) (hcc : c₁ = c₂)
        (hf₁ : (aux.containerSig.ctors aux.sort c₁).nfields = (ι.auxCtors a c).ctorNfields)
        (hr₁ : (aux.containerSig.ctors aux.sort c₁).nrecFields = (ι.auxCtors a c).ctorNrecFields)
        (vf : Slots.{u} (aux.containerSig.ctors aux.sort c₂).nfields)
        (vr : Slots.{u} (aux.containerSig.ctors aux.sort c₂).nrecFields),
        (m.atoms[![]] ⊨ Fin.append vps_a vf : (I_a.params ++ (I_a.ctors aux.sort c₂).ordinaryTele){I.auxLevels a ls}) →
        (∀ r, vr r ∈ m.atoms[Fin.append vps_a vf]⟦((I_a.ctors aux.sort c₂).recursive r).instantiatedType I_a aux.head (I.auxLevels a ls) (fun p => .var (p.castAdd _)) Subst.id⟧) →
        (∀ i, m.atoms[Fin.append vps_a vf]⟦((I_a.ctors aux.sort c₂).targetIndices i){I.auxLevels a ls}⟧ = vis (i.cast aux.nindices_eq)) →
        let vf' : Slots.{u} (ι.auxCtors a c).ctorNfields := fun f => vf (f.cast (by rw [← hcc]; exact hf₁.symm))
        let vr' : Slots.{u} (ι.auxCtors a c).ctorNrecFields := fun r => vr (r.cast (by rw [← hcc]; exact hr₁.symm))
        (m.atoms[![]] ⊨ Fin.append vps_a (fun f => vf' (f.cast hf₁)) : (I_a.params ++ (I_a.ctors aux.sort c₁).ordinaryTele){I.auxLevels a ls}) ∧
        (∀ r, vr' (r.cast hr₁) ∈ m.atoms[Fin.append vps_a (fun f => vf' (f.cast hf₁))]⟦((I_a.ctors aux.sort c₁).recursive r).instantiatedType I_a aux.head (I.auxLevels a ls) (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
        (∀ i : Fin (ι.auxNindices a), m.atoms[Fin.append vps_a (fun f => vf' (f.cast hf₁))]⟦((I_a.ctors aux.sort c₁).targetIndices (i.cast aux.nindices_eq.symm)){I.auxLevels a ls}⟧ = vis i) := by
      intro c₁ c₂ hcc hf₁ hr₁ vf vr hc hr ht
      subst hcc
      exact ⟨hc, hr, fun i => by simpa using ht (i.cast aux.nindices_eq.symm)⟩
    obtain ⟨hctx, hrecs, htgt⟩ := hcSub (c.cast aux.nctors_eq.symm) c' hcEq h.1 h.2 vfds' vrecFds' hctx' hrecs' htgt'
    exact ⟨c, vfds, vrecFds, hctx, hrecs, htgt, hpack'.trans hpack⟩

/-- One step of the unified rank-recursive recursor evaluator. -/
noncomputable def nestedRecFnStep
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (_vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (v : ZFSet.{u})
    (rec : (w : ZFSet.{u}) → ZFSet.rank w < ZFSet.rank v →
      (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u}) :
    (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} := fun t _vis =>
  open Classical in
  match t with
  | .inl s =>
    if h : ∃ (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields)
        (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
        v = entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) then
      let c := h.choose
      let vfds := h.choose_spec.choose
      let vrecFds := h.choose_spec.choose_spec.choose
      let hpack := h.choose_spec.choose_spec.choose_spec
      let vihs : Slots.{u} (ι.ctors s c).nrecFields := fun r =>
        SemTele.lam
          (fun d =>
            let w := Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))
            have hrank : ZFSet.rank w < ZFSet.rank v := by
              rw [hpack]
              exact lt_of_le_of_lt (rank_aczel_apps_le (vrecFds r) _)
                (rank_lt_entryValue_rec (tagOf s c) vfds vrecFds r)
            rec w hrank ((ι.ctors s c).recursiveTarget r)
              (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
          (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
            (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}))
          (Fin.append vps vfds)
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c) vfds) vrecFds) vihs
    else ∅
  | .inr a =>
    let aux := I.auxSorts a
    if h : ∃ (c : Fin (ι.auxNctors a)) (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
        (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields),
        v = entryValue (tagOf aux.sort (c.cast aux.nctors_eq.symm)) (packFin vfds (tuple vrecFds)) then
      let c := h.choose
      let vfds := h.choose_spec.choose
      let vrecFds := h.choose_spec.choose_spec.choose
      let hpack := h.choose_spec.choose_spec.choose_spec
      let vihs : Slots.{u} (ι.auxCtors a c).nIhs := fun f =>
        let pos := (ι.auxCtors a c).ihFieldPos f
        let fld := Fin.append vfds vrecFds pos
        SemTele.lam
          (fun d =>
            let w := Aczel.apps fld
              (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))
            have hrank : ZFSet.rank w < ZFSet.rank v := by
              rw [hpack]
              refine lt_of_le_of_lt (rank_aczel_apps_le fld _) ?_
              dsimp only [fld]
              cases pos using Fin.addCases with
              | left f0 =>
                rw [Fin.append_left]
                exact rank_lt_entryValue_ord (tagOf aux.sort (c.cast aux.nctors_eq.symm)) vfds vrecFds f0
              | right r0 =>
                rw [Fin.append_right]
                exact rank_lt_entryValue_rec (tagOf aux.sort (c.cast aux.nctors_eq.symm)) vfds vrecFds r0
            rec w hrank ((ι.auxCtors a c).ihTarget f)
              (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
          (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
            (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihTele f).instSelf .here){ls})
          (Fin.append (Fin.append vps vfds) vrecFds)
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds) vihs
    else ∅

/-- Unified recursor evaluator defined by well-founded recursion on `ZFSet.rank` of the major
argument, handling both primary (`.inl s`) and auxiliary (`.inr a`) majors uniformly at all
motive universes `l` (both `l > 0` and `l = 0`). -/
noncomputable def nestedRecFn
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}) :
    ZFSet.{u} → (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank Ordinal.lt_wf)
    (nestedRecFnStep m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins)

theorem nestedRecFn_eq
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (v : ZFSet.{u}) :
    nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins v =
      nestedRecFnStep m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins v
        (fun w _ => nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins w) :=
  WellFounded.fix_eq _ _ v

attribute [irreducible] nestedRecFn

theorem nestedRecFn_primary_eq
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vis : Slots.{u} (ι.nindices s))
    (vfds : Slots.{u} (ι.ctors s c).nfields)
    (vrecFds : Slots.{u} (ι.ctors s c).nrecFields) :
    nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
        (entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) (.inl s) vis =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c) vfds) vrecFds)
        (fun r =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)))
                ((ι.ctors s c).recursiveTarget r)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}))
            (Fin.append vps vfds)) := by
  classical
  rw [nestedRecFn_eq]
  unfold nestedRecFnStep
  have hex : ∃ (c' : Fin (ι.nctors s)) (vfds' : Slots.{u} (ι.ctors s c').nfields)
      (vrecFds' : Slots.{u} (ι.ctors s c').nrecFields),
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) =
        entryValue (tagOf s c') (packFin vfds' (tuple vrecFds')) :=
    ⟨c, vfds, vrecFds, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hcong : ∀ (c' : Fin (ι.nctors s)) (vfds' : Slots.{u} (ι.ctors s c').nfields)
      (vrecFds' : Slots.{u} (ι.ctors s c').nrecFields)
      (hpack : entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) =
        entryValue (tagOf s c') (packFin vfds' (tuple vrecFds'))),
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c') vfds') vrecFds')
        (fun r =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (vrecFds' r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c').nfields) j)))
                ((ι.ctors s c').recursiveTarget r)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c').recursive r).indices i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c').recursive r).tele){ls}))
            (Fin.append vps vfds')) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c) vfds) vrecFds)
        (fun r =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)))
                ((ι.ctors s c).recursiveTarget r)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}))
            (Fin.append vps vfds)) := by
    intro c' vfds' vrecFds' hpack
    obtain rfl : c = c' := entryValue_packFin_inj hpack
    obtain ⟨rfl, rfl⟩ := entryValue_packFin_eq_fields hpack
    rfl
  exact hcong hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec

theorem nestedRecFn_aux_eq
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vis : Slots.{u} (ι.auxNindices a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields) :
    nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
        (entryValue (tagOf (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm))
          (packFin vfds (tuple vrecFds))) (.inr a) vis =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds)
        (fun f =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
                  (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
                ((ι.auxCtors a c).ihTarget f)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihTele f).instSelf .here){ls})
            (Fin.append (Fin.append vps vfds) vrecFds)) := by
  classical
  rw [nestedRecFn_eq]
  unfold nestedRecFnStep
  let aux := I.auxSorts a
  have hex : ∃ (c' : Fin (ι.auxNctors a)) (vfds' : Slots.{u} (ι.auxCtors a c').ctorNfields)
      (vrecFds' : Slots.{u} (ι.auxCtors a c').ctorNrecFields),
      entryValue (tagOf aux.sort (c.cast aux.nctors_eq.symm)) (packFin vfds (tuple vrecFds)) =
        entryValue (tagOf aux.sort (c'.cast aux.nctors_eq.symm)) (packFin vfds' (tuple vrecFds')) :=
    ⟨c, vfds, vrecFds, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hcong : ∀ (c' : Fin (ι.auxNctors a)) (vfds' : Slots.{u} (ι.auxCtors a c').ctorNfields)
      (vrecFds' : Slots.{u} (ι.auxCtors a c').ctorNrecFields)
      (hpack : entryValue (tagOf aux.sort (c.cast aux.nctors_eq.symm)) (packFin vfds (tuple vrecFds)) =
        entryValue (tagOf aux.sort (c'.cast aux.nctors_eq.symm)) (packFin vfds' (tuple vrecFds'))),
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c') vfds') vrecFds')
        (fun f =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (Fin.append vfds' vrecFds' ((ι.auxCtors a c').ihFieldPos f))
                  (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c').ctorNfields + (ι.auxCtors a c').ctorNrecFields) j)))
                ((ι.auxCtors a c').ihTarget f)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c').ihIndices f i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c').ihTele f).instSelf .here){ls})
            (Fin.append (Fin.append vps vfds') vrecFds')) =
      Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds)
        (fun f =>
          SemTele.lam
            (fun d =>
              nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
                (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
                  (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
                ((ι.auxCtors a c).ihTarget f)
                (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
                  (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
            (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
              (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihTele f).instSelf .here){ls})
            (Fin.append (Fin.append vps vfds) vrecFds)) := by
    intro c' vfds' vrecFds' hpack
    have hcCast := entryValue_packFin_inj (s := aux.sort)
      (c₁ := c.cast aux.nctors_eq.symm) (c₂ := c'.cast aux.nctors_eq.symm) hpack
    obtain rfl : c = c' := Fin.ext (by simpa using congrArg Fin.val hcCast)
    obtain ⟨rfl, rfl⟩ := entryValue_packFin_eq_fields hpack
    rfl
  exact hcong hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec

/-! ### Telescope & Reachability Helpers for `nestedRecFn_mem` -/

theorem ctx_denote_append {ζ : Sigs} {a b c : Nat} (ε : Atom ζ 0 → ZFSet.{u})
    (Δ₁ : Ctx ζ 0 a b) (Δ₂ : Ctx ζ 0 b c) :
    Ctx.denote ε ![] (Δ₁ ++ Δ₂) = Ctx.denote ε ![] Δ₁ ++ Ctx.denote ε ![] Δ₂ := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂ t ih => exact congrArg₂ Tele.snoc ih rfl

theorem semTele_pi_append {a b c : Nat} (Δ₁ : SemTele.{u} a b) (Δ₂ : SemTele.{u} b c)
    (leaf : Dom.{u} c) (γ : Slots.{u} a) :
    SemTele.pi leaf (Δ₁ ++ Δ₂) γ = SemTele.pi (SemTele.pi leaf Δ₂) Δ₁ γ := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂ dom ih =>
    exact ih (fun s => Aczel.pi (dom s) fun x => leaf (s.snoc x))

theorem ctx_instSelf_liftSelf_step {ζ₀ : Sigs} {sig₀ : Sig} {ℓ a b : Nat}
    (Δ : Ctx (ζ₀.snoc sig₀) ℓ a b) :
    (Δ.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀)).instSelf .here = Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact congrArg₂ Tele.snoc ih (Expr.instSelf_liftSelf_step t)

theorem fin_init_append {a k : Nat} (γ : Slots.{u} a) (vals : Slots.{u} (k + 1)) :
    Fin.init (Fin.append (m := a) (n := k + 1) γ vals) = Fin.append γ (Fin.init vals) := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [Fin.init, Fin.append_left]
    rw [show (j.castAdd k).castSucc = j.castAdd (k + 1) from Fin.ext rfl, Fin.append_left]
  | right j =>
    simp only [Fin.init, Fin.append_right]
    rw [show (Fin.natAdd a j).castSucc = Fin.natAdd a j.castSucc from Fin.ext rfl, Fin.append_right]

theorem fin_append_eq_snoc {a k : Nat} (γ : Slots.{u} a) (vals : Slots.{u} (k + 1)) :
    Fin.append (m := a) (n := k + 1) γ vals = Fin.snoc (Fin.append γ (Fin.init vals)) (vals (Fin.last k)) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, show Fin.last (a.add k) = Fin.natAdd a (Fin.last k) from Fin.ext rfl, Fin.append_right]
  | cast i =>
    rw [Fin.snoc_castSucc, ← fin_init_append γ vals, Fin.init]

theorem reachable_ofTypes {ζ : Sigs} {a k : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    {types : Fin k → Expr ζ 0 a} {γ : Slots.{u} a} {vals : Slots.{u} k}
    (hvals : ∀ f : Fin k, vals f ∈ ε[γ]⟦types f⟧) :
    Reachable (· = γ) (Ctx.denote ε ![] (Ctx.ofTypes types)) (Fin.append γ vals) := by
  induction k with
  | zero =>
    refine .nil ?_
    funext i; exact Fin.append_left _ _ i
  | succ k ih =>
    have hprev := ih (types := fun f => types f.castSucc) (vals := Fin.init vals)
      (fun f => hvals f.castSucc)
    have hinit := fin_init_append γ vals
    refine .snoc (hinit ▸ hprev) ?_
    have hlast : Fin.append γ vals (Fin.last (a + k)) = vals (Fin.last k) := by
      simpa [Fin.natAdd_last] using Fin.append_right γ vals (Fin.last k)
    rw [hlast, hinit]
    change vals (Fin.last k) ∈ ε[Fin.append γ (Fin.init vals)]⟦(types (Fin.last k)).wkN k⟧
    rw [Expr.denote_wkN]
    have hbase : (fun v : Fin a => Fin.append γ (Fin.init vals) (v.castAdd k)) = γ :=
      funext fun v => Fin.append_left γ (Fin.init vals) v
    rw [hbase]
    exact hvals (Fin.last k)

theorem reachable_substN_ctx {ζ : Sigs} {a n k : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    {Δ : Ctx ζ 0 a (a + k)} {σ : Subst ζ 0 a n} {γ : Slots.{u} n} {δ : Slots.{u} a}
    (hσ : ∀ v, ε[γ]⟦σ v⟧ = δ v) {vals : Slots.{u} k}
    (hvals : Reachable (· = δ) (Ctx.denote ε ![] Δ) (Fin.append δ vals)) :
    Reachable (· = γ) (Ctx.denote ε ![] (Ctx.substN σ k Δ)) (Fin.append γ vals) := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil (funext fun i => Fin.append_left _ _ i)
  | snoc k Δ' t ih =>
    have hinit_δ := fin_init_append δ vals
    have hinit_γ := fin_init_append γ vals
    cases hvals with | snoc hprev hlast =>
    rw [hinit_δ] at hprev hlast
    refine .snoc (hinit_γ ▸ ih hprev) ?_
    rw [hinit_γ]
    have hlast_eq : Fin.append γ vals (Fin.last (n.add k)) = Fin.append δ vals (Fin.last (a.add k)) := by
      simp [← Fin.natAdd_last, Fin.append_right]
    rw [hlast_eq]
    change _ ∈ ε[Fin.append γ (Fin.init vals)]⟦t.subst (σ.liftN k)⟧
    rw [Expr.denote_subst, Expr.denote_substLiftN]
    simpa only [Fin.append_left, Fin.append_right, hσ] using hlast

theorem reachable_of_semCtx_append {ζ : Sigs} {a k : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)} {δ : Slots.{u} a} {vals : Slots.{u} k}
    (h : ε[![]] ⊨ Fin.append δ vals : (Γ ++ Δ)) :
    Reachable (· = δ) (Ctx.denote ε ![] Δ) (Fin.append δ vals) := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil (funext fun i => Fin.append_left _ _ i)
  | snoc k Δ' t ih =>
    have hinit : Fin.init (Fin.append (m := a) (n := k + 1) δ vals) = Fin.append δ (Fin.init vals) :=
      fin_init_append δ vals
    have hprev : ε[![]] ⊨ Fin.append δ (Fin.init vals) : (Γ ++ Δ') := fun v => by
      have hv := h v.castSucc
      change _ ∈ ε[Fin.append δ vals]⟦Ctx.get v.castSucc ((Γ ++ Δ').snoc t)⟧ at hv
      rw [Ctx.get_castSucc, fin_append_eq_snoc δ vals, Expr.denote_wk] at hv
      simpa [Fin.snoc_castSucc] using hv
    refine .snoc (hinit ▸ ih hprev) ?_
    have hlast := h (Fin.last (a + k))
    change _ ∈ ε[Fin.append δ vals]⟦Ctx.get (Fin.last (a + k)) ((Γ ++ Δ').snoc t)⟧ at hlast
    rw [Ctx.get_last, fin_append_eq_snoc δ vals, Expr.denote_wk] at hlast
    rw [← fin_append_eq_snoc δ vals] at hlast
    exact hinit.symm ▸ hlast

theorem semCtx_append_of_reachable {ζ : Sigs} {a k : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)} {δ : Slots.{u} a} {vals : Slots.{u} k}
    (hΓ : ε[![]] ⊨ δ : Γ)
    (hΔ : Reachable (· = δ) (Ctx.denote ε ![] Δ) (Fin.append δ vals)) :
    ε[![]] ⊨ Fin.append δ vals : (Γ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil =>
    intro v
    have h1 := hΓ v
    simpa [Fin.append_left] using h1
  | snoc k Δ' t ih =>
    have hinit : Fin.init (Fin.append (m := a) (n := k + 1) δ vals) = Fin.append δ (Fin.init vals) :=
      fin_init_append δ vals
    cases hΔ with | snoc hprev hlast =>
    rw [hinit] at hprev hlast
    have hpre := ih hprev
    intro v
    cases v using Fin.lastCases with
    | last =>
      change _ ∈ ε[Fin.append δ vals]⟦Ctx.get (Fin.last (a + k)) ((Γ ++ Δ').snoc t)⟧
      rw [Ctx.get_last, fin_append_eq_snoc δ vals, Expr.denote_wk]
      rw [← fin_append_eq_snoc δ vals]
      exact hlast
    | cast v =>
      change _ ∈ ε[Fin.append δ vals]⟦Ctx.get v.castSucc ((Γ ++ Δ').snoc t)⟧
      rw [Ctx.get_castSucc, fin_append_eq_snoc δ vals, Expr.denote_wk]
      simpa [Fin.snoc_castSucc] using hpre v

theorem ctx_denote_map_step {ζ₀ : Sigs} {ι : IndSig} {a b : Nat}
    {ε₁ : Atom ζ₀ 0 → ZFSet.{u}} {ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hm : AtomsMap (.step (sig := .inductive ι) .refl) ε₁ ε₂) (Δ : Ctx ζ₀ 0 a b) :
    Ctx.denote ε₂ ![] (Δ.map (.step (sig := .inductive ι) .refl)) = Ctx.denote ε₁ ![] Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact congrArg₂ Tele.snoc ih (funext fun γ => Expr.denote_map (.step .refl) hm γ t)

/-- Canonical slot vector `(vps, vms)` matching `ι.motivesEnd = ι.nparams + ι.nsorts + ι.nnested`. -/
def pmSlots (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u}) :
    Slots.{u} ι.motivesEnd :=
  Fin.append (Fin.append vps (fun s => vms (.inl s))) (fun a => vms (.inr a))

/-- Canonical parameter variables in scope `ι.motivesEnd`. -/
def psVar : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 ι.motivesEnd :=
  fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested)

/-- Canonical motive variables in scope `ι.motivesEnd`. -/
def msVar : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) 0 ι.motivesEnd
  | .inl s => .var ((s.natAdd ι.nparams).castAdd ι.nnested)
  | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts))

theorem pmSlots_ps (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) (p : Fin ι.nparams) :
    ε[pmSlots vps vms]⟦psVar p⟧ = vps p := by
  simp [pmSlots, psVar, Expr.denote, Fin.append_left]

theorem pmSlots_ms (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) (t : ι.SortIdx) :
    ε[pmSlots vps vms]⟦msVar t⟧ = vms t := by
  cases t with
  | inl s => simp [pmSlots, msVar, Expr.denote, Fin.append_left, Fin.append_right]
  | inr a => simp [pmSlots, msVar, Expr.denote, Fin.append_right]

/-- Semantic carrier of primary sort `.inl s` or auxiliary sort `.inr a` under `midAtoms`. -/
noncomputable def sortDenote (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) :
    (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u}
  | .inl s, vis =>
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis)
  | .inr a, vis =>
      m.atoms (.ind (I.auxSorts a).head (I.auxSorts a).sort (I.auxLevels a ls)
        (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧)
        (fun i => vis (i.cast (I.auxSorts a).nindices_eq)))

theorem denote_sortType_midAtoms (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) {n : Nat} (γ : Slots.{u} n)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n)
    (hps : ∀ p, (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦ps p⟧ = vps p)
    (t : ι.SortIdx) (is : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 n) :
    (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦(I.map (.step (sig := .inductive ι) .refl)).sortType .here t ls ps is⟧ =
      sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps t
        (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦is i⟧) := by
  cases t with
  | inl s =>
    simp only [Inductive.sortType, sortDenote, Expr.denote, funext hps]
  | inr a =>
    simp only [Inductive.sortType, sortDenote, Expr.denote]
    have hps_a : (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦
        (I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q⟧) =
        (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧) := by
      funext q
      simp only [Inductive.auxParams, Inductive.map, AuxSort.map]
      rw [Expr.instSelf_liftSelf_step, Expr.denote_subst, funext hps]
    rw [hps_a]
    exact congrFun (midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))
      (.ind (I.auxSorts a).head _ _ _ _)

/-- Helper to unpack a `Tele.castEnd`-wrapped container `fieldTele` in `allFieldTele (.inr a)`. -/
private theorem reachable_auxFieldTele_midAtoms
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    {n : Nat} (γ : Slots.{u} n) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n)
    (hps : ∀ p, (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦ps p⟧ = vps p)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hctx : m.atoms[![]] ⊨
      Fin.append (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧)
        (fun f => vfds (f.cast ((I.auxSorts a).ctorArity_eq c).1)) :
      ((E₀.get (I.auxSorts a).head).block.params ++
        ((E₀.get (I.auxSorts a).head).block.ctors (I.auxSorts a).sort
          (c.cast (I.auxSorts a).nctors_eq.symm)).ordinaryTele){I.auxLevels a ls})
    (hrecs : ∀ r : Fin ((I.auxSorts a).containerSig.ctors (I.auxSorts a).sort
          (c.cast (I.auxSorts a).nctors_eq.symm)).nrecFields,
      vrecFds (r.cast ((I.auxSorts a).ctorArity_eq c).2) ∈
        m.atoms[Fin.append (fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦((I.auxSorts a).params q){ls}⟧)
          (fun f => vfds (f.cast ((I.auxSorts a).ctorArity_eq c).1))]⟦
          (((E₀.get (I.auxSorts a).head).block.ctors (I.auxSorts a).sort
            (c.cast (I.auxSorts a).nctors_eq.symm)).recursive r).instantiatedType
            (E₀.get (I.auxSorts a).head).block (I.auxSorts a).head (I.auxLevels a ls)
            (fun p => .var (p.castAdd _)) Subst.id⟧) :
    Reachable (· = γ)
      (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
        ((E₀.snoc (.inductive I)).allFieldTele .here ls ps (.inr a) c))
      (Fin.append (Fin.append γ vfds) vrecFds) := by
  let ε := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ε[vps]⟦(aux.params q){ls}⟧
  have hps_a : ∀ q, ε[γ]⟦(I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q⟧ = vps_a q := fun q => by
    simp only [Inductive.auxParams, Inductive.map, AuxSort.map]
    rw [Expr.instSelf_liftSelf_step, Expr.denote_subst, funext hps]
  have hblk : ((E₀.snoc (.inductive I)).get (.there aux.head)).block = I_a.map (.step .refl) :=
    Entry.block_map (E₀.get aux.head) (.step .refl)
  have hgen : ∀ (k₁ k₂ : Nat) (hk₁ : (aux.containerSig.ctors aux.sort c').nfields = k₁)
      (hk₂ : (aux.containerSig.ctors aux.sort c').nrecFields = k₂)
      (vf : Slots.{u} k₁) (vr : Slots.{u} k₂),
      (m.atoms[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hk₁)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){I.auxLevels a ls}) →
      (∀ r, vr (r.cast hk₂) ∈ m.atoms[Fin.append vps_a (fun f => vf (f.cast hk₁))]⟦
        ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
          (fun p => .var (p.castAdd _)) Subst.id⟧) →
      Reachable (· = γ)
        (Ctx.denote ε ![]
          (Tele.castEnd (b' := n + k₁ + k₂) (by rw [hk₁, hk₂])
            ((((E₀.snoc (.inductive I)).get (.there aux.head)).block.ctors aux.sort c').fieldTele
              ((E₀.snoc (.inductive I)).get (.there aux.head)).block (.there aux.head)
              (I.auxLevels a ls) ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps))))
        (Fin.append (Fin.append γ vf) vr) := by
    rintro _ _ rfl rfl vf vr hctx' hrecs'
    rw [Tele.castEnd_rfl, hblk]
    change Reachable (· = γ)
      (Ctx.denote ε ![]
        (Ctx.substN ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps) _
            (((I_a.map (.step .refl)).ctors aux.sort c').ordinaryTele{I.auxLevels a ls}) ++
          Ctx.ofTypes (fun r =>
            (((I_a.map (.step .refl)).ctors aux.sort c').recursive r).instantiatedType
              (I_a.map (.step .refl)) (.there aux.head) (I.auxLevels a ls)
              (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
              (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
                (fun f => .var (Fin.natAdd n f))))))
      (Fin.append (Fin.append γ vf) vr)
    rw [ctx_denote_append]
    refine Reachable.append ?_
    have hordReach0 : Reachable (· = vps_a)
        (Ctx.denote m.atoms ![] ((I_a.ctors aux.sort c').ordinaryTele{I.auxLevels a ls}))
        (Fin.append vps_a vf) := by
      rw [Ctx.instL_append] at hctx'
      exact reachable_of_semCtx_append hctx'
    have hordMap : (((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele){I.auxLevels a ls} =
        (((I_a.ctors aux.sort c').ordinaryTele){I.auxLevels a ls}).map (.step (sig := .inductive ι) .refl) := by
      rw [show ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele =
          ((I_a.ctors aux.sort c').ordinaryTele).map (.step (sig := .inductive ι) .refl) from
        Ctor.ordinaryTele_map (.step (sig := .inductive ι) .refl) _, ← Ctx.map_instL]
    have hordReach : Reachable (· = γ)
        (Ctx.denote ε ![] (Ctx.substN ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps) _
          (((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele{I.auxLevels a ls})))
        (Fin.append γ vf) := by
      rw [hordMap]
      refine reachable_substN_ctx hps_a ?_
      exact (ctx_denote_map_step hm ((I_a.ctors aux.sort c').ordinaryTele{I.auxLevels a ls})).symm ▸ hordReach0
    refine Reachable.mono (reach₁ := (· = Fin.append γ vf)) ?_ (fun _ h => h ▸ hordReach)
    refine reachable_ofTypes fun r => ?_
    have hr := hrecs' r
    have hinst : (((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').recursive r).instantiatedType
        (I_a.map (.step (sig := .inductive ι) .refl)) (.there aux.head) (I.auxLevels a ls)
        (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
        (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
          (fun f => .var (Fin.natAdd n f))) =
        ((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
          (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).subst
          (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
            (fun f => .var (Fin.natAdd n f))) := by
      symm
      rw [RecField.instantiatedType_map]
      have hsub := RecField.instantiatedType_subst
        (((I_a.ctors aux.sort c').recursive r).map (.step (sig := .inductive ι) .refl))
        (I_a.map (.step (sig := .inductive ι) .refl)) (.there aux.head) (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id
        (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
          (fun f => .var (Fin.natAdd n f)))
      exact hsub.trans (by congr 1; funext p; simp [Fin.append_left])
    rw [hinst]
    have hden1 := Expr.denote_subst (ε := ε) (ν := ![]) (γ := Fin.append γ vf)
      (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
        (fun f => .var (Fin.natAdd n f)))
      ((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl))
    have hden2 := Expr.denote_map (.step (sig := .inductive ι) .refl) hm (ν := ![])
      (fun x => ε[Fin.append γ vf]⟦
        Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
          (fun f => .var (Fin.natAdd n f)) x⟧)
      (((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id)
    have hden : ε[Fin.append γ vf]⟦((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).subst
        (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
          (fun f => .var (Fin.natAdd n f)))⟧ =
        m.atoms[fun x => ε[Fin.append γ vf]⟦
          Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
            (fun f => .var (Fin.natAdd n f)) x⟧]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
            (fun p => .var (p.castAdd _)) Subst.id⟧ := hden1.trans hden2
    rw [hden]
    have hsub : (fun v => ε[Fin.append γ vf]⟦
        Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q).wkN _))
          (fun f => .var (Fin.natAdd n f)) v⟧) = Fin.append vps_a vf := by
      funext v
      cases v using Fin.addCases with
      | left q =>
        simp only [Fin.append_left, Expr.denote_wkN]
        exact (hps_a q).trans (Fin.append_left vps_a vf q).symm
      | right f =>
        simp only [Fin.append_right, Expr.denote]
        exact (Fin.append_right vps_a vf f).symm
    rw [hsub]
    exact hr
  exact hgen _ _ (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 vfds vrecFds hctx hrecs

/-- Main membership theorem for the unified rank-recursive recursor `nestedRecFn`:
at any well-formed parameter tuple `vps`, any motives `vms`, and any minor premises `vmins`
inhabiting `allCaseFnType`, `nestedRecFn ... v t vis ∈ Aczel.app (Aczel.apps (vms t) vis) v`
for every `v ∈ sortDenote ls vps t vis` (uniformly across primary `.inl s` and auxiliary `.inr a`
sorts and across all motive universes `l`, including `l = 0`). -/
private theorem semTele_app_append_append {n₁ k₁ k₂ : Nat} (Δ : SemTele.{u} n₁ (n₁ + k₁ + k₂))
    (fn : ZFSet.{u}) (g : Slots.{u} n₁) (u₁ : Slots.{u} k₁) (u₂ : Slots.{u} k₂) :
    SemTele.app Δ (Fin.append (Fin.append g u₁) u₂) fn = Aczel.apps (Aczel.apps fn u₁) u₂ := by
  induction k₂ with
  | zero =>
    rw [SemTele.app_eq_apps]
    change Aczel.apps fn _ = Aczel.apps fn u₁
    congr 1; funext i
    exact (Fin.append_left (Fin.append g u₁) u₂ (Fin.natAdd n₁ i)).trans (Fin.append_right g u₁ i)
  | succ k ih₂ =>
    cases Δ with
    | snoc Δ₀ dom =>
      let s := @Fin.append (n₁ + k₁) (k + 1) _ (Fin.append g u₁) u₂
      have hstep : SemTele.app (Δ₀.snoc dom) s fn =
          Aczel.app (SemTele.app Δ₀ (Fin.init s) fn) (s (Fin.last (n₁ + k₁ + k))) := rfl
      change SemTele.app (Δ₀.snoc dom) s fn = _
      rw [hstep]
      have hinit : Fin.init s = Fin.append (Fin.append g u₁) (Fin.init u₂) := by
        funext x; cases x using Fin.addCases with
        | left l =>
          change s (l.castAdd (k + 1)) = _
          rw [show s (l.castAdd (k + 1)) = Fin.append g u₁ l from Fin.append_left _ _ l,
            Fin.append_left]
        | right r =>
          change s (Fin.natAdd (n₁ + k₁) r.castSucc) = _
          rw [show s (Fin.natAdd (n₁ + k₁) r.castSucc) = u₂ r.castSucc from Fin.append_right _ _ r.castSucc,
            Fin.append_right]; rfl
      rw [hinit, ih₂ Δ₀ (Fin.init u₂),
        show s (Fin.last (n₁ + k₁ + k)) = u₂ (Fin.last k) from
          (congrArg s (Fin.ext rfl : Fin.last (n₁ + k₁ + k) = Fin.natAdd (n₁ + k₁) (Fin.last k))).trans
            (Fin.append_right _ _ (Fin.last k))]
      exact (Fin.foldl_succ_last (fun f i => Aczel.app f (u₂ i)) (Aczel.apps fn u₁)).symm

private theorem nestedRecFn_mem_aux_ih_leaf
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (v : ZFSet.{u})
    (ih : ∀ y, ZFSet.rank y < ZFSet.rank v → ∀ t vis,
      y ∈ sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps t vis →
      nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins y t vis ∈
        Aczel.app (Aczel.apps (vms t) vis) y)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hpack : v = entryValue (tagOf (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm))
      (packFin vfds (tuple vrecFds)))
    (hΓF : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨
      Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls})
    (f : Fin (ι.auxCtors a c).nIhs)
    (d : Slots.{u} (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f))
    (hd : Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
        (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihTele f).instSelf .here){ls}) d) :
    nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
        (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
      ((ι.auxCtors a c).ihTarget f)
      (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
        (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧) ∈
      Aczel.app
        (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
          (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
            (((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
          (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))) := by
  let ε := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  have hm := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let aux := I.auxSorts a
  let c' := c.cast aux.nctors_eq.symm
  let Γ_F := I.params.map (.step (sig := .inductive ι) .refl) ++
    E₁.allFieldTele .here Level.param .var (.inr a) c
  let γ_F := Fin.append (Fin.append vps vfds) vrecFds
  have hconv := ((hB.auxSorts a).ctors c).ihConv f |>.instLevel ls
  have hconvEq := typeEq_noRec_denote m hm (midAtoms_hself m hE₀ hB S hvalid) hconv γ_F hΓF
  let jPos := (ι.auxCtors a c).ihFieldPos f
  let idxJ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
    ⟨ι.nparams + jPos.val, by omega⟩
  have hfldMem0 := hΓF idxJ
  rw [← Ctx.get_instL] at hfldMem0
  have hγF_idxJ : γ_F idxJ = Fin.append vfds vrecFds jPos := by
    have hgen : ∀ (j : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)),
        γ_F ⟨ι.nparams + j.val, by omega⟩ = Fin.append vfds vrecFds j := fun j => by
      dsimp only [γ_F]
      cases j using Fin.addCases with
      | left f0 =>
        simp only [Fin.val_castAdd]
        have hlt : ι.nparams + f0.val < ι.nparams + (ι.auxCtors a c).ctorNfields := by omega
        have h1 : Fin.append (Fin.append vps vfds) vrecFds
            ⟨ι.nparams + f0.val, by omega⟩ =
            Fin.append vps vfds ⟨ι.nparams + f0.val, hlt⟩ :=
          Fin.append_left (Fin.append vps vfds) vrecFds ⟨ι.nparams + f0.val, hlt⟩
        rw [h1]
        rw [show (⟨ι.nparams + f0.val, hlt⟩ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields)) =
            Fin.natAdd ι.nparams f0 from Fin.ext rfl, Fin.append_right, Fin.append_left]
      | right r0 =>
        simp only [Fin.val_natAdd]
        have heq : (⟨ι.nparams + ((ι.auxCtors a c).ctorNfields + r0.val), by omega⟩ :
            Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) =
            Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields) r0 := by
          ext; dsimp [Fin.natAdd]; omega
        rw [heq, Fin.append_right, Fin.append_right]
    exact hgen jPos
  dsimp only [γ_F] at hγF_idxJ
  rw [hγF_idxJ, hconvEq] at hfldMem0
  have hteleEq : (((I₁.auxSorts a).ctors c).ihTele f).instSelf .here = ((I.auxSorts a).ctors c).ihTele f :=
    ctx_instSelf_liftSelf_step _
  have hidxEq' : ∀ i, (((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here =
      ((I.auxSorts a).ctors c).ihIndices f i := fun i => Expr.instSelf_liftSelf_step _
  rw [Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hfldMem0
  rw [hteleEq] at hd
  have hw_mem := Reachable.apps_mem_of_base hd (fun x => congrFun hd.base x) hfldMem0
  rw [Inductive.sortType_instL] at hw_mem
  have hd_ps : ∀ p : Fin ι.nparams,
      ε[d]⟦(Expr.var (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f))){ls}⟧ = vps p := fun p => by
    rw [Expr.denote_instL]; dsimp only [Expr.denote]
    have h1 := congrFun hd.base ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields)
    have heq : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)) =
        (((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castLE (by omega)) := by
      ext; rfl
    rw [heq]; simpa [γ_F, Fin.append_left] using h1
  have hblk1_here : ((E₀.snoc (.inductive I)).get .here).block = I₁ := Entry.block_map (.inductive I) (.step .refl)
  rw [hblk1_here, show InstLevel.inst ls Level.param = ls from funext fun p => (InstLevel.inst_apply ls Level.param p).trans (Level.inst_param ls p)] at hw_mem
  have hd_st := denote_sortType_midAtoms m hE₀ hB S hvalid ls vps d
    (fun p => (Expr.var (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f))){ls})
    (t := (ι.auxCtors a c).ihTarget f)
    (is := (((I.auxSorts a).ctors c).ihIndices f){ls}) hd_ps
  rw [show (midAtoms m hE₀ hB S hvalid)[d]⟦I₁.sortType .here ((ι.auxCtors a c).ihTarget f) ls
      (InstLevel.inst ls fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ :
        Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)))
      (InstLevel.inst ls (((I.auxSorts a).ctors c).ihIndices f))⟧ =
      sortDenote m hE₀ hB S hvalid ls vps ((ι.auxCtors a c).ihTarget f)
        (fun i => (midAtoms m hE₀ hB S hvalid)[d]⟦(((I.auxSorts a).ctors c).ihIndices f){ls} i⟧) from hd_st] at hw_mem
  have hrank : ZFSet.rank (Aczel.apps (Fin.append vfds vrecFds jPos) (fun k => d (Fin.natAdd _ k))) < ZFSet.rank v := by
    rw [hpack]
    refine lt_of_le_of_lt (rank_aczel_apps_le (Fin.append vfds vrecFds jPos) _) ?_
    cases jPos using Fin.addCases with
    | left f0 =>
      rw [Fin.append_left]
      exact rank_lt_entryValue_ord (tagOf aux.sort c') vfds vrecFds f0
    | right r0 =>
      rw [Fin.append_right]
      exact rank_lt_entryValue_rec (tagOf aux.sort c') vfds vrecFds r0
  have hw_mem' : Aczel.apps (Fin.append vfds vrecFds jPos) (fun k => d (Fin.natAdd _ k)) ∈
      sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps ((ι.auxCtors a c).ihTarget f)
        (fun i => ε[d]⟦((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧) := by
    simp only [hidxEq']; exact hw_mem
  exact ih _ hrank ((ι.auxCtors a c).ihTarget f) _ hw_mem'

private theorem nestedRecFn_mem_aux_ih
    (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (v : ZFSet.{u})
    (ih : ∀ y, ZFSet.rank y < ZFSet.rank v → ∀ t vis,
      y ∈ sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps t vis →
      nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins y t vis ∈
        Aczel.app (Aczel.apps (vms t) vis) y)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hpack : v = entryValue (tagOf (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm))
      (packFin vfds (tuple vrecFds)))
    (hΓF : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨
      Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls}) :
    let ε := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
    let I₁ := I.map (.step (sig := .inductive ι) .refl)
    let γ₀ := pmSlots vps vms
    let vihs : Slots.{u} (ι.auxCtors a c).nIhs := fun f =>
      SemTele.lam
        (fun d =>
          nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
            (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
              (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
            ((ι.auxCtors a c).ihTarget f)
            (fun i => ε[d]⟦((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
        (Ctx.denote ε ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}))
        (Fin.append (Fin.append vps vfds) vrecFds)
    Reachable (· = Fin.append (Fin.append γ₀ vfds) vrecFds)
      (Ctx.denote ε ![] (((I₁.auxSorts a).ctors c).ihTypesTele .here ls psVar msVar))
      (Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs) := by
  let ε := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  have hm := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let γ₀ := pmSlots vps vms
  let aux := I.auxSorts a
  let c' := c.cast aux.nctors_eq.symm
  let Γ_F := I.params.map (.step (sig := .inductive ι) .refl) ++
    E₁.allFieldTele .here Level.param .var (.inr a) c
  let γ_F := Fin.append (Fin.append vps vfds) vrecFds
  let vihs : Slots.{u} (ι.auxCtors a c).nIhs := fun f =>
    SemTele.lam
      (fun d =>
        nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
            (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
          ((ι.auxCtors a c).ihTarget f)
          (fun i => ε[d]⟦((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
      (Ctx.denote ε ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}))
      γ_F
  dsimp only
  refine reachable_ofTypes fun f => ?_
  let γ_f := Fin.append (Fin.append γ₀ vfds) vrecFds
  change vihs f ∈ ε[γ_f]⟦((I₁.auxSorts a).ctors c).ihTypeWith .here ls
    (AuxCtorSig.fieldParams (ι.auxCtors a c) psVar)
    (fun t => ((msVar t).wkN _).wkN _)
    (AuxCtorSig.fieldOrdinary (ι.auxCtors a c))
    (AuxCtorSig.fieldRecursive (ι.auxCtors a c)) f⟧
  unfold AuxCtor.ihTypeWith
  have hσ_eq : (fun x => ε[γ_f]⟦Fin.append
      (Fin.append (AuxCtorSig.fieldParams (ι.auxCtors a c) psVar)
        (AuxCtorSig.fieldOrdinary (ι.auxCtors a c)))
      (AuxCtorSig.fieldRecursive (ι.auxCtors a c)) x⟧) = γ_F := by
    funext x
    cases x using Fin.addCases with
    | left x0 =>
      cases x0 using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, AuxCtorSig.fieldParams, Expr.denote_wkN]
        have h1 : (fun i : Fin ι.motivesEnd => γ_f ((i.castAdd _).castAdd _)) = γ₀ :=
          funext fun i => by simp [γ_f, Fin.append_left]
        simpa [γ_F, h1] using pmSlots_ps vps vms ε p
      | right f0 =>
        simp [γ_F, γ_f, Fin.append_left, Fin.append_right, AuxCtorSig.fieldOrdinary, Expr.denote]
    | right r0 =>
      simp [γ_F, γ_f, Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote]
  unfold Ctx.pi AuxCtor.instantiatedIhTele
  rw [Realizes.denotes_fold_subst
    (Δsem := Ctx.denote ε ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}))
    Realizes.denote Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
    _ γ_f γ_F rfl hσ_eq
    (leaf := fun d => Aczel.app
      (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
        (fun i => ε[d]⟦((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
        (fun j => d (Fin.natAdd _ j))))
    (fun vals _ => by
      simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, Expr.denote_wkN,
        Expr.denote_applyBound, AuxCtor.instantiatedIhIndices, Expr.denote_substLiftN_append, hσ_eq]
      have hms : ε[fun v => Fin.append γ_f vals (((v.castAdd _).castAdd _).castAdd _)]⟦msVar ((ι.auxCtors a c).ihTarget f)⟧ =
          vms ((ι.auxCtors a c).ihTarget f) := by
        have h1 : (fun i : Fin ι.motivesEnd =>
            Fin.append γ_f vals (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
          funext fun i => by simp [γ_f, Fin.append_left]
        rw [h1]; exact pmSlots_ms vps vms ε ((ι.auxCtors a c).ihTarget f)
      have hfld : ε[fun x => Fin.append γ_f vals (x.castAdd _)]⟦
          Fin.append (AuxCtorSig.fieldOrdinary (ι.auxCtors a c))
            (AuxCtorSig.fieldRecursive (ι.auxCtors a c)) ((ι.auxCtors a c).ihFieldPos f)⟧ =
          Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) := by
        cases (ι.auxCtors a c).ihFieldPos f using Fin.addCases with
        | left f0 =>
          simp [Fin.append_left, AuxCtorSig.fieldOrdinary, Expr.denote, γ_f, Fin.append_right]
        | right r0 =>
          simp [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote, γ_f, Fin.append_left]
      have hvals_eq : (fun j => Fin.append γ_f vals (Fin.natAdd _ j)) =
          (fun j => Fin.append γ_F vals (Fin.natAdd _ j)) :=
        funext fun j => by simp [Fin.append_right]
      rw [hms, hfld, hvals_eq])]
  refine Reachable.lam_mem_pi (reach := (· = γ_F)) (fun d hd => ?_) _ rfl
  exact nestedRecFn_mem_aux_ih_leaf m hE₀ hB S hvalid ls vps vms vmins v ih a c vfds vrecFds hpack hΓF f d hd

theorem nestedRecFn_mem
    (hsupp : I.NestedSupported₀ E₀)
    (ls : Fin ι.nlevels → Level 0) (hposI : I.level{ls}.eval ![] ≠ 0)
    (vps : Slots.{u} ι.nparams) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u})
    (hmins : ∀ t c, vmins t c ∈ (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[pmSlots vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar msVar t c⟧)
    (v : ZFSet.{u}) (t : ι.SortIdx) (vis : Slots.{u} (ι.allNindices t))
    (hv : v ∈ sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps t vis) :
    nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins v t vis ∈
      Aczel.app (Aczel.apps (vms t) vis) v := by
  let ε := midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  have hm := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let γ₀ := pmSlots vps vms
  induction v using (InvImage.wf ZFSet.rank Ordinal.lt_wf).induction generalizing t with
  | h v ih =>
    cases t with
    | inl s =>
      obtain ⟨c, vfds, vrecFds, hctx, hrecs, htgt, hpack⟩ :=
        midAtoms_posDecode m hE₀ hB S hvalid hsupp hposI hvps s vis v hv
      rw [hpack, nestedRecFn_primary_eq]
      let vihs : Slots.{u} (ι.ctors s c).nrecFields := fun r =>
        SemTele.lam
          (fun d =>
            nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
              (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)))
              ((ι.ctors s c).recursiveTarget r)
              (fun i => ε[d]⟦(((I₁.ctors s c).recursive r).indices i |>.instSelf .here){ls}⟧))
          (Ctx.denote ε ![] ((((I₁.ctors s c).recursive r).tele){ls}))
          (Fin.append vps vfds)
      have hmin := hmins (.inl s) c
      change vmins (.inl s) c ∈ ε[γ₀]⟦(E₁.allCaseTele .here ls psVar msVar (.inl s) c).pi
        (E₁.allCaseType .here ls psVar msVar (.inl s) c)⟧ at hmin
      rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hmin
      change vmins (.inl s) c ∈
        SemTele.pi _ (Ctx.denote ε ![] (((I₁.ctors s c).fieldTele I₁ .here ls psVar) ++
          ((I₁.ctors s c).ihTele .here ls psVar msVar))) γ₀ at hmin
      rw [ctx_denote_append, semTele_pi_append] at hmin
      -- Unpack `fieldTele = ordinaryTele ++ recFieldTele`
      have hordMap : ((I₁.ctors s c).ordinaryTele){ls} =
          (((I.ctors s c).ordinaryTele){ls}).map (.step (sig := .inductive ι) .refl) := by
        rw [show (I₁.ctors s c).ordinaryTele = ((I.ctors s c).ordinaryTele).map (.step (sig := .inductive ι) .refl) from
          Ctor.ordinaryTele_map (.step (sig := .inductive ι) .refl) _, ← Ctx.map_instL]
      have hordReach : Reachable (· = γ₀)
          (Ctx.denote ε ![] (Ctx.substN psVar _ (((I₁.ctors s c).ordinaryTele){ls})))
          (Fin.append γ₀ vfds) := by
        rw [hordMap]
        refine reachable_substN_ctx (pmSlots_ps vps vms ε) ?_
        dsimp only [ε]
        rw [ctx_denote_map_step hm]
        rw [Ctx.instL_append] at hctx
        exact reachable_of_semCtx_append hctx
      have hrecReach : Reachable (· = Fin.append γ₀ vfds)
          (Ctx.denote ε ![] (Ctx.ofTypes fun r =>
            ((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls
              (fun p => (psVar p).wkN _)
              (Fin.append (fun p => (psVar p).wkN _) (fun f => .var (Fin.natAdd ι.motivesEnd f)))))
          (Fin.append (Fin.append γ₀ vfds) vrecFds) := by
        refine reachable_ofTypes fun r => ?_
        have hinst : ((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls
            (fun p => (psVar p).wkN _)
            (Fin.append (fun p => (psVar p).wkN _) (fun f => .var (Fin.natAdd ι.motivesEnd f))) =
            (((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls
              (fun p => .var (p.castAdd _)) Subst.id).subst
              (Fin.append (fun p => (psVar p).wkN _) (fun f => .var (Fin.natAdd ι.motivesEnd f))) := by
          symm
          rw [RecField.instantiatedType_subst]
          congr 1
          funext p; simp [Fin.append_left]
        rw [hinst, Expr.denote_subst]
        have hsub : (fun v => ε[Fin.append γ₀ vfds]⟦
            Fin.append (fun p => (psVar p).wkN _) (fun f => .var (Fin.natAdd ι.motivesEnd f)) v⟧) =
            Fin.append vps vfds := by
          funext v
          cases v using Fin.addCases with
          | left p =>
            simp only [Fin.append_left, Expr.denote_wkN]
            exact pmSlots_ps vps vms ε p
          | right f => simp [Fin.append_right, Expr.denote]
        rw [hsub]
        exact hrecs r
      have hihReach : Reachable (· = Fin.append (Fin.append γ₀ vfds) vrecFds)
          (Ctx.denote ε ![] ((I₁.ctors s c).ihTele .here ls psVar msVar))
          (Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs) := by
        refine reachable_ofTypes fun r => ?_
        let γ_f := Fin.append (Fin.append γ₀ vfds) vrecFds
        change vihs r ∈ ε[γ_f]⟦((I₁.ctors s c).recursive r).ihType .here ls
          (fun t => ((msVar t).wkN _).wkN _)
          (Fin.append (CtorSig.fieldParams (ι.ctors s c) psVar) (CtorSig.fieldOrdinary (ι.ctors s c)))
          (CtorSig.fieldRecursive (ι.ctors s c) r)⟧
        unfold RecField.ihType
        have hσ_eq : (fun x => ε[γ_f]⟦Fin.append (CtorSig.fieldParams (ι.ctors s c) psVar)
            (CtorSig.fieldOrdinary (ι.ctors s c)) x⟧) = Fin.append vps vfds := by
          funext x
          cases x using Fin.addCases with
          | left p =>
            simp only [Fin.append_left, CtorSig.fieldParams, Expr.denote_wkN]
            have h1 : (fun i : Fin ι.motivesEnd => γ_f ((i.castAdd _).castAdd _)) = γ₀ :=
              funext fun i => by simp [γ_f, Fin.append_left]
            simpa [h1] using pmSlots_ps vps vms ε p
          | right f =>
            simp only [Fin.append_right, CtorSig.fieldOrdinary, Expr.denote_wkN, Expr.denote]
            simp [γ_f, Fin.append_left, Fin.append_right]
        unfold Ctx.pi RecField.instantiatedTelescope
        rw [Realizes.denotes_fold_subst (Δsem := Ctx.denote ε ![] ((((I₁.ctors s c).recursive r).tele){ls}))
          Realizes.denote Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
          _ γ_f (Fin.append vps vfds) rfl hσ_eq
          (leaf := fun d => Aczel.app
            (Aczel.apps (vms ((ι.ctors s c).recursiveTarget r))
              (fun i => ε[d]⟦((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
            (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))))
          (fun vals _ => by
            simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, Expr.denote_wkN,
              Expr.denote_applyBound, RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ_eq]
            have hms : ε[fun v => Fin.append γ_f vals (((v.castAdd _).castAdd _).castAdd _)]⟦msVar ((ι.ctors s c).recursiveTarget r)⟧ =
                vms ((ι.ctors s c).recursiveTarget r) := by
              have h1 : (fun i : Fin ι.motivesEnd =>
                  Fin.append γ_f vals (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
                funext fun i => by simp [γ_f, Fin.append_left]
              rw [h1]; exact pmSlots_ms vps vms ε ((ι.ctors s c).recursiveTarget r)
            have hrec : ε[fun x => Fin.append γ_f vals (x.castAdd _)]⟦CtorSig.fieldRecursive (ι.ctors s c) r⟧ =
                vrecFds r := by
              simp [CtorSig.fieldRecursive, Expr.denote, γ_f, Fin.append_left, Fin.append_right]
            have hvals_eq : (fun j => Fin.append γ_f vals (Fin.natAdd _ j)) =
                (fun j => Fin.append (Fin.append vps vfds) vals (Fin.natAdd _ j)) :=
              funext fun j => by simp [Fin.append_right]
            rw [hms, hrec, hvals_eq])]
        refine Reachable.lam_mem_pi (reach := (· = Fin.append vps vfds)) (fun d hd => ?_) _ rfl
        have hrec_mem := hrecs r
        simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
          RecField.instantiatedIndices_id] at hrec_mem
        rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrec_mem
        have hw_mem := Reachable.apps_mem_of_base hd (fun j => congrFun hd.base j) hrec_mem
        have hd_ps : ∀ p, ε[d]⟦(Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN _⟧ = vps p := fun p => by
          simp only [Expr.denote_wkN, Expr.denote]
          have h1 := congrFun hd.base (p.castAdd (ι.ctors s c).nfields)
          rw [Fin.append_left] at h1
          exact (congrArg d (Fin.ext rfl)).trans h1
        rw [denote_sortType_midAtoms m hE₀ hB S hvalid ls vps d _ hd_ps] at hw_mem
        have hrank : ZFSet.rank (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd _ j))) < ZFSet.rank v := by
          rw [hpack]
          exact lt_of_le_of_lt (rank_aczel_apps_le (vrecFds r) _)
            (rank_lt_entryValue_rec (tagOf s c) vfds vrecFds r)
        exact ih _ hrank ((ι.ctors s c).recursiveTarget r) _ hw_mem
      -- Apply the three argument blocks `(vfds, vrecFds, vihs)` to `hmin`
      dsimp only [Ctor.fieldTele] at hmin
      rw [ctx_denote_append, semTele_pi_append] at hmin
      have h1 := Reachable.apps_mem_of_base hordReach (fun j => Fin.append_left γ₀ vfds j) hmin
      have h2 := Reachable.apps_mem_of_base hrecReach (fun j => Fin.append_left (Fin.append γ₀ vfds) vrecFds j) h1
      have h3 := Reachable.apps_mem_of_base hihReach (fun j => Fin.append_left (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs j) h2
      have hret : ε[Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs]⟦
          E₁.allCaseType .here ls psVar msVar (.inl s) c⟧ =
          Aczel.app (Aczel.apps (vms (.inl s)) vis) (entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) := by
        let γ_c := Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs
        simp only [Env.allCaseType_inl, Inductive.caseType, Inductive.motiveResult, Expr.denote,
          Expr.denote_apps, Expr.denote_wkN]
        have hms : ε[fun v => γ_c (((v.castAdd _).castAdd _).castAdd _)]⟦msVar (.inl s)⟧ = vms (.inl s) := by
          have hbase : (fun i : Fin ι.motivesEnd =>
              γ_c (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_c, Fin.append_left]
          rw [hbase]; exact pmSlots_ms vps vms ε (.inl s)
        have hps_c : ∀ p, ε[γ_c]⟦CtorSig.caseParams (ι.ctors s c) psVar p⟧ = vps p := fun p => by
          simp only [CtorSig.caseParams, CtorSig.fieldParams, Expr.denote_wkN]
          have hbase : (fun i : Fin ι.motivesEnd =>
              γ_c (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_c, Fin.append_left]
          rw [hbase]; exact pmSlots_ps vps vms ε p
        have hfds_c : ∀ f, ε[γ_c]⟦CtorSig.caseOrdinary (ι.ctors s c) f⟧ = vfds f := fun f => by
          simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.denote,
            γ_c, Fin.append_left, Fin.append_right]
        have hrecs_c : ∀ r, ε[γ_c]⟦CtorSig.caseRecursive (ι.ctors s c) r⟧ = vrecFds r := fun r => by
          simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.denote,
            γ_c, Fin.append_left, Fin.append_right]
        have hidx_c : (fun i => ε[γ_c]⟦((E₁.get .here).block.ctors s c).targetIndex ls
            (CtorSig.caseParams (ι.ctors s c) psVar) (CtorSig.caseOrdinary (ι.ctors s c)) i⟧) = vis := by
          funext i
          dsimp only [Ctor.targetIndex]
          rw [show ((E₁.get .here).block.ctors s c).targetIndices i =
              ((I.ctors s c).targetIndices i).map (.step (sig := .inductive ι) .refl) from rfl,
            ← Expr.map_instL, Expr.denote_subst]
          have hsub : (fun x => ε[γ_c]⟦Fin.append (CtorSig.caseParams (ι.ctors s c) psVar)
              (CtorSig.caseOrdinary (ι.ctors s c)) x⟧) = Fin.append vps vfds := by
            funext x; cases x using Fin.addCases with
            | left p => simp [Fin.append_left, hps_c p]
            | right f => simp [Fin.append_right, hfds_c f]
          rw [hsub]
          dsimp only [ε]
          rw [Expr.denote_map (.step .refl) hm]
          exact htgt i
        rw [hms, hidx_c]
        rw [funext hps_c, funext hfds_c, funext hrecs_c]
        exact congrArg (Aczel.app _) (midAtoms_ctor_here m hE₀ hB S hvalid hposI s c vps vfds vrecFds)
      simpa only [hret, Fin.append_right] using h3
    | inr a =>
      let aux := I.auxSorts a
      let I_a := (E₀.get aux.head).block
      obtain ⟨c, vfds, vrecFds, hctx, hrecs, htgt, hpack⟩ :=
        midAtoms_aux_posDecode m hE₀ hB S hvalid hposI hvps a vis v hv
      let c' := c.cast aux.nctors_eq.symm
      rw [hpack, nestedRecFn_aux_eq]
      let vihs : Slots.{u} (ι.auxCtors a c).nIhs := fun f =>
        SemTele.lam
          (fun d =>
            nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls vps vms vmins
              (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
                (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
              ((ι.auxCtors a c).ihTarget f)
              (fun i => ε[d]⟦((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
          (Ctx.denote ε ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}))
          (Fin.append (Fin.append vps vfds) vrecFds)
      have hmin := hmins (.inr a) c
      change vmins (.inr a) c ∈ ε[γ₀]⟦(E₁.allCaseTele .here ls psVar msVar (.inr a) c).pi
        (E₁.allCaseType .here ls psVar msVar (.inr a) c)⟧ at hmin
      rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hmin
      change vmins (.inr a) c ∈
        SemTele.pi _ (Ctx.denote ε ![] (E₁.allFieldTele .here ls psVar (.inr a) c ++
          ((I₁.auxSorts a).ctors c).ihTypesTele .here ls psVar msVar)) γ₀ at hmin
      rw [ctx_denote_append, semTele_pi_append] at hmin
      -- Reachability of `allFieldTele` at `(γ₀, vfds, vrecFds)` AND at `(vps, vfds, vrecFds)` for `ihConv`
      have hfldReach_γ₀ : Reachable (· = γ₀)
          (Ctx.denote ε ![] (E₁.allFieldTele .here ls psVar (.inr a) c))
          (Fin.append (Fin.append γ₀ vfds) vrecFds) :=
        reachable_auxFieldTele_midAtoms m hE₀ hB S hvalid ls vps γ₀ psVar
          (pmSlots_ps vps vms ε) a c vfds vrecFds hctx hrecs
      have hfldReach_vps : Reachable (· = vps)
          (Ctx.denote ε ![] (E₁.allFieldTele .here ls .var (.inr a) c))
          (Fin.append (Fin.append vps vfds) vrecFds) :=
        reachable_auxFieldTele_midAtoms m hE₀ hB S hvalid ls vps vps .var
          (fun _ => rfl) a c vfds vrecFds hctx hrecs
      -- Build `hΓF` in the dependent context `Γ_F{ls}` for `AuxCtorWF.ihConv`
      let Γ_F := I.params.map (.step (sig := .inductive ι) .refl) ++
        E₁.allFieldTele .here Level.param .var (.inr a) c
      let γ_F := Fin.append (Fin.append vps vfds) vrecFds
      have hps' : ε[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := fun x => by
        rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step (sig := .inductive ι) .refl) hm, Ctx.get_instL]
        exact hvps x
      have hΓF : ε[![]] ⊨ γ_F : Γ_F{ls} := by
        have hinstF : Γ_F{ls} = (I.params.map (.step (sig := .inductive ι) .refl)){ls} ++
            E₁.allFieldTele .here ls .var (.inr a) c := by
          dsimp only [Γ_F]
          rw [Ctx.instL_append, Env.allFieldTele_instL]
          rfl
        rw [hinstF]
        exact SemCtx.of_reachable_denote hps' hfldReach_vps
      -- Check `ihTypesTele` reachability using `AuxCtorWF.ihConv`
      have hihReach : Reachable (· = Fin.append (Fin.append γ₀ vfds) vrecFds)
          (Ctx.denote ε ![] (((I₁.auxSorts a).ctors c).ihTypesTele .here ls psVar msVar))
          (Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs) :=
        nestedRecFn_mem_aux_ih m hE₀ hB S hvalid ls vps vms vmins v ih a c vfds vrecFds hpack hΓF
      -- Apply the field block `(vfds, vrecFds)` and IH block `vihs` to `hmin`
      have h12 : Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds ∈
          (Ctx.denote ε ![] (((I₁.auxSorts a).ctors c).ihTypesTele .here ls psVar msVar)).pi
            (fun δ => ε[δ]⟦E₁.allCaseType .here ls psVar msVar (.inr a) c⟧)
            (Fin.append (Fin.append γ₀ vfds) vrecFds) := by
        have h12' := Reachable.app_mem hfldReach_γ₀ hmin
        rwa [semTele_app_append_append] at h12'
      have h3 := Reachable.apps_mem_of_base hihReach
        (fun j => Fin.append_left (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs j) h12
      -- Evaluate `E₁.allCaseType .here ls psVar msVar (.inr a) c`
      have hret : ε[Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs]⟦
          E₁.allCaseType .here ls psVar msVar (.inr a) c⟧ =
          Aczel.app (Aczel.apps (vms (.inr a)) vis)
            (entryValue (tagOf aux.sort c') (packFin vfds (tuple vrecFds))) := by
        let γ_c := Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs
        simp only [Env.allCaseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps, Expr.denote_wkN]
        have hms : ε[fun v => γ_c (((v.castAdd _).castAdd _).castAdd _)]⟦msVar (.inr a)⟧ = vms (.inr a) := by
          have hbase : (fun i : Fin ι.motivesEnd =>
              γ_c (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_c, Fin.append_left]
          rw [hbase]; exact pmSlots_ms vps vms ε (.inr a)
        have hps_c : ∀ p, ε[γ_c]⟦AuxCtorSig.caseParams (ι.auxCtors a c) psVar p⟧ = vps p := fun p => by
          simp only [AuxCtorSig.caseParams, AuxCtorSig.fieldParams, Expr.denote_wkN]
          have hbase : (fun i : Fin ι.motivesEnd =>
              γ_c (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_c, Fin.append_left]
          rw [hbase]; exact pmSlots_ps vps vms ε p
        have hps_a_c : ∀ q, ε[γ_c]⟦I₁.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar) q⟧ =
            ε[vps]⟦(aux.params q){ls}⟧ := fun q => by
          simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map]
          rw [Expr.instSelf_liftSelf_step, Expr.denote_subst, funext hps_c]
        have hfds_c : ∀ f, ε[γ_c]⟦AuxCtorSig.caseOrdinary (ι.auxCtors a c) f⟧ = vfds f := fun f => by
          simp [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary, Expr.denote,
            γ_c, Fin.append_left, Fin.append_right]
        have hrecs_c : ∀ r, ε[γ_c]⟦AuxCtorSig.caseRecursive (ι.auxCtors a c) r⟧ = vrecFds r := fun r => by
          simp [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive, Expr.denote,
            γ_c, Fin.append_left, Fin.append_right]
        have hblk : (E₁.get (.there aux.head)).block = I_a.map (.step (sig := .inductive ι) .refl) :=
          Entry.block_map (E₀.get aux.head) (.step .refl)
        have hblk1_here : (E₁.get .here).block = I₁ := Entry.block_map (.inductive I) (.step .refl)
        have hidx_c : (fun i => ε[γ_c]⟦E₁.allTargetIndex .here ls
            (AuxCtorSig.caseParams (ι.auxCtors a c) psVar) (.inr a) c
            (AuxCtorSig.caseOrdinary (ι.auxCtors a c)) i⟧) = vis := by
          funext i
          dsimp only [Env.allTargetIndex, Ctor.targetIndex]
          change ε[γ_c]⟦((((E₁.get (.there aux.head)).block.ctors aux.sort c').targetIndices
              (i.cast aux.nindices_eq.symm)){I.auxLevels a ls}).subst
            (Fin.append (I₁.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
              (fun f => AuxCtorSig.caseOrdinary (ι.auxCtors a c) (f.cast (aux.ctorArity_eq c).1)))⟧ = vis i
          rw [hblk, show ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm) =
              ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)).map (.step (sig := .inductive ι) .refl) from rfl,
            ← Expr.map_instL]
          have hds := Expr.denote_subst (ε := ε) (ν := ![]) (γ := γ_c)
            (Fin.append (I₁.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
              (fun f => AuxCtorSig.caseOrdinary (ι.auxCtors a c) (f.cast (aux.ctorArity_eq c).1)))
            (((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){I.auxLevels a ls}.map (.step (sig := .inductive ι) .refl))
          have hdm := Expr.denote_map (.step (sig := .inductive ι) .refl) hm (ν := ![])
            (fun x => ε[γ_c]⟦Fin.append
              (I₁.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
              (fun f => AuxCtorSig.caseOrdinary (ι.auxCtors a c) (f.cast (aux.ctorArity_eq c).1)) x⟧)
            (((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){I.auxLevels a ls})
          refine (hds.trans hdm).trans ?_
          have hsub : (fun x => ε[γ_c]⟦Fin.append
              (I₁.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
              (fun f => AuxCtorSig.caseOrdinary (ι.auxCtors a c) (f.cast (aux.ctorArity_eq c).1)) x⟧) =
              Fin.append (fun q => ε[vps]⟦(aux.params q){ls}⟧) (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) := by
            funext x; cases x using Fin.addCases with
            | left q =>
              exact (congrArg (ε[γ_c]⟦·⟧) (Fin.append_left _ _ q)).trans
                ((hps_a_c q).trans (Fin.append_left (fun q => ε[vps]⟦(aux.params q){ls}⟧) _ q).symm)
            | right f =>
              exact (congrArg (ε[γ_c]⟦·⟧) (Fin.append_right _ _ f)).trans
                ((hfds_c _).trans (Fin.append_right (fun q => ε[vps]⟦(aux.params q){ls}⟧)
                  (fun g => vfds (g.cast (aux.ctorArity_eq c).1)) f).symm)
          rw [hsub]; exact htgt i
        have hctor_c : ε[γ_c]⟦I₁.auxCtorTerm .here ls
            (AuxCtorSig.caseParams (ι.auxCtors a c) psVar) a c
            (AuxCtorSig.caseOrdinary (ι.auxCtors a c)) (AuxCtorSig.caseRecursive (ι.auxCtors a c))⟧ =
            entryValue (tagOf aux.sort c') (packFin vfds (tuple vrecFds)) := by
          simp only [Inductive.auxCtorTerm, Expr.denote, hps_a_c, hfds_c, hrecs_c]
          have hm_ctor : ε (.ctor (.there aux.head) aux.sort c' (I.auxLevels a ls)
              (fun q => ε[vps]⟦(aux.params q){ls}⟧)
              (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
              (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))) =
              m.atoms (.ctor aux.head aux.sort c' (I.auxLevels a ls)
                (fun q => ε[vps]⟦(aux.params q){ls}⟧)
                (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
                (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))) :=
            congrFun hm (.ctor aux.head aux.sort c' (I.auxLevels a ls)
              (fun q => ε[vps]⟦(aux.params q){ls}⟧)
              (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
              (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)))
          refine hm_ctor.trans ?_
          have hpub := m.sound.inductivePublic aux.head (I.auxLevels a ls)
          have hpos : 0 < aux.containerSig.nctors aux.sort := Nat.lt_of_le_of_lt (Nat.zero_le _) c'.isLt
          have hnz : I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
            have hgen : ∀ (st : NestedState E₀ I) (hst : StateEqNoRec E₀ I st (NestedState.ofAux I a))
                (hval : NestedStateValid₀ S st), I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
              intro st hst hval
              obtain ⟨ps, rfl, _⟩ := hst
              exact hval.level_ne_zero_of_ne_zero hpos hposI
            exact hgen (S (auxIdx a)) (haux a) (hvalid (auxIdx a))
          rw [hpub.ctorPack aux.sort c' _ _ _ hnz hctx hrecs]
          congr 1
          rw [packFin_cast (aux.ctorArity_eq c).1.symm vfds, tuple_cast (aux.ctorArity_eq c).2.symm vrecFds]
        rw [hblk1_here, hms, hidx_c, hctor_c]
      simpa only [hret, Fin.append_right] using h3

/-! ## Section 6: Global Nested Atoms, `Inductive.RulesSound`, `PublicSound`, and `addNestedInductive` -/

/-- Final fresh atom interpretation for a nested inductive block:
carriers and constructors agree identically with `midFresh`, and `.recr .here` uses `∅` at
level-0 valuations and `nestedRecFn` at positive valuations. -/
noncomputable def nestedFresh : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps vis =>
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis)
  | .ctor .here s c ls vps vfds vrecFds =>
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds)
  | .recr .here t ls _l vps vms vmins vis vmaj =>
      if I.level{ls}.eval ![] = 0 then ∅
      else nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        ls vps vms vmins vmaj t vis
  | _ => ∅

noncomputable def nestedAtoms : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u} :=
  atomBelow m.atoms (nestedFresh m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))

theorem nestedAtoms_map :
    AtomsMap (.step .refl) m.atoms
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) :=
  atomBelow.map m.atoms _

theorem nestedAtoms_ind_eq_mid (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) =
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ind .here s ls vps vis) := rfl

theorem nestedAtoms_ctor_eq_mid (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields) :
    nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds) =
      midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.ctor .here s c ls vps vfds vrecFds) := rfl

theorem nestedAtoms_recr_here_of_zero {ls : Fin ι.nlevels → Level 0}
    (hzero : I.level{ls}.eval ![] = 0)
    (t : ι.SortIdx) (l : Level 0)
    (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → ZFSet.{u})
    (vis : Slots.{u} (ι.allNindices t)) (vmaj : ZFSet.{u}) :
    nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.recr .here t ls l vps vms vmins vis vmaj) = ∅ := by
  change (if I.level{ls}.eval ![] = 0 then ∅
    else nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
      ls vps vms vmins vmaj t vis) = ∅
  rw [ite_eq_left hzero]

theorem nestedAtoms_recr_here {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    (t : ι.SortIdx) (l : Level 0)
    (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (vmins : (t' : ι.SortIdx) → Fin (ι.allNctors t') → ZFSet.{u})
    (vis : Slots.{u} (ι.allNindices t)) (vmaj : ZFSet.{u}) :
    nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        (.recr .here t ls l vps vms vmins vis vmaj) =
      nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
        ls vps vms vmins vmaj t vis := by
  change (if I.level{ls}.eval ![] = 0 then ∅
    else nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
      ls vps vms vmins vmaj t vis) = _
  rw [ite_eq_right hpos]

theorem nestedAtoms_eq :
    nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) =
      atomBelow m.atoms (nestedFresh m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) := rfl

attribute [irreducible] nestedFresh nestedAtoms

theorem nestedAtoms_denote_eq_mid {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (h : NoSelfRecr e) (γ : Slots.{u} n) :
    (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦e⟧ =
      (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[γ]⟦e⟧ :=
  denote_eq_of_noSelfRecr
    (nestedAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))
    (midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))
    (nestedAtoms_ind_eq_mid m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))
    (nestedAtoms_ctor_eq_mid m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))
    h γ

/-! ### `NoSelfRecr` Witnesses for Inductive Block Syntax -/

theorem noSelfRecr_pi {ζ₀ : Sigs} {ι : IndSig} {ℓ a b : Nat}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ b}
    (hΔ : Δ.Forall fun _ t => NoSelfRecr t) (he : NoSelfRecr e) :
    NoSelfRecr (Δ.pi e) := by
  induction hΔ with
  | nil => exact he
  | snoc _ ht ih => exact ih (.forallE ht he)

theorem noSelfRecr_apps {ζ₀ : Sigs} {ι : IndSig} {ℓ n k : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {args : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (he : NoSelfRecr e) (hargs : ∀ i, NoSelfRecr (args i)) :
    NoSelfRecr (e.apps args) := by
  induction args using Fin.snocInduction generalizing e with
  | elim0 => exact he
  | snoc args arg ih =>
    rw [Expr.apps_last]
    exact .app (by simpa [Fin.snoc_castSucc] using ih he fun i => by simpa [Fin.snoc_castSucc] using hargs i.castSucc)
      (by simpa [Fin.snoc_last] using hargs (Fin.last _))

theorem noSelfRecr_ofTypes {ζ₀ : Sigs} {ι : IndSig} {ℓ a k : Nat}
    {types : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ a}
    (h : ∀ f, NoSelfRecr (types f)) :
    (Ctx.ofTypes types).Forall fun _ t => NoSelfRecr t := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    exact .snoc (ih fun f => h f.castSucc) (noSelfRecr_wkN k (h (Fin.last k)))

theorem noSelfRecr_append {ζ₀ : Sigs} {ι : IndSig} {ℓ a b c : Nat}
    {Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b} {Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ b c}
    (h₁ : Δ₁.Forall fun _ t => NoSelfRecr t) (h₂ : Δ₂.Forall fun _ t => NoSelfRecr t) :
    (Δ₁ ++ Δ₂).Forall fun _ t => NoSelfRecr t := by
  induction h₂ with
  | nil => exact h₁
  | snoc _ ht ih => exact .snoc ih ht

theorem noSelfRecr_substN {ζ₀ : Sigs} {ι : IndSig} {ℓ a n k : Nat}
    {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n} (hσ : ∀ v, NoSelfRecr (σ v))
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a (a + k)}
    (hΔ : Δ.Forall fun _ t => NoSelfRecr t) :
    (Ctx.substN σ k Δ).Forall fun _ t => NoSelfRecr t := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ' t ih =>
    cases hΔ with | snoc hΔ' ht =>
    exact .snoc (ih hΔ') (noSelfRecr_subst (noSelfRecr_liftN k hσ) ht)

theorem noSelfRecr_ctx_map_step {ζ₀ : Sigs} {ι : IndSig} {ℓ a b : Nat}
    (Δ : Ctx ζ₀ ℓ a b) :
    (Δ.map (.step (sig := .inductive ι) .refl)).Forall fun _ t => NoSelfRecr t := by
  induction Δ with
  | nil => exact .nil
  | snoc Δ t ih => exact .snoc ih (noSelfRecr_map_step t)

theorem noSelfRecr_ctx_instL {ζ₀ : Sigs} {ι : IndSig} {ℓ ℓ' a b : Nat}
    (ls : Param ℓ → Level ℓ') {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    (h : Δ.Forall fun _ t => NoSelfRecr t) :
    (Δ{ls}).Forall fun _ t => NoSelfRecr t := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (noSelfRecr_instL ls ht)

theorem noSelfRecr_auxParams (ls : Fin ι.nlevels → Level 0) {n : Nat}
    {ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n} (hps : ∀ p, NoSelfRecr (ps p))
    (a : Fin ι.nnested) (q : Fin (I.auxSorts a).containerSig.nparams) :
    NoSelfRecr ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls ps q) := by
  simp only [Inductive.auxParams, Inductive.map, AuxSort.map]
  rw [Expr.instSelf_liftSelf_step]
  exact noSelfRecr_subst hps (noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr ((I.auxSorts a).params_noSelf q)))

theorem noSelfRecr_sortType (ls : Fin ι.nlevels → Level 0) {n : Nat}
    {ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n} (hps : ∀ p, NoSelfRecr (ps p))
    (t : ι.SortIdx) {is : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 n}
    (his : ∀ i, NoSelfRecr (is i)) :
    NoSelfRecr ((I.map (.step (sig := .inductive ι) .refl)).sortType .here t ls ps is) := by
  cases t with
  | inl s => exact .ind .here s ls hps his
  | inr a => exact .ind (.there (I.auxSorts a).head) _ _ (noSelfRecr_auxParams ls hps a) (fun i => his _)

theorem noSelfRecr_allCaseFnType (ls : Fin ι.nlevels → Level 0)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    NoSelfRecr ((E₀.snoc (.inductive I)).allCaseFnType .here ls psVar msVar t c) := by
  have hpsVar : ∀ p, NoSelfRecr (psVar (ζ₀ := ζ₀) (ι := ι) p) := fun _ => .var _
  have hmsVar : ∀ t', NoSelfRecr (msVar (ζ₀ := ζ₀) (ι := ι) t') := fun t' => by cases t' <;> exact .var _
  have hblkHere : ((E₀.snoc (.inductive I)).get .here).block = I.map (.step (sig := .inductive ι) .refl) := rfl
  refine noSelfRecr_pi ?_ ?_
  · refine noSelfRecr_append ?_ ?_
    · cases t with
      | inl s =>
        refine noSelfRecr_append ?_ ?_
        · refine noSelfRecr_substN hpsVar ?_
          change ((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele){ls}).Forall fun _ t => NoSelfRecr t
          rw [show ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele =
              ((I.ctors s c).ordinaryTele).map (.step (sig := .inductive ι) .refl) from
            Ctor.ordinaryTele_map (.step (sig := .inductive ι) .refl) _, ← Ctx.map_instL]
          exact noSelfRecr_ctx_map_step _
        · refine noSelfRecr_ofTypes fun r => ?_
          refine noSelfRecr_pi ?_ ?_
          · refine noSelfRecr_substN (fun v => by
              cases v using Fin.addCases with
              | left p => simpa [Fin.append_left] using noSelfRecr_wkN _ (hpsVar p)
              | right f => simpa [Fin.append_right, Expr.boundVars] using NoSelfRecr.var _) ?_
            change (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}).Forall fun _ t => NoSelfRecr t
            rw [show (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele =
                (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) from rfl, ← Ctx.map_instL]
            exact noSelfRecr_ctx_map_step _
          · rw [hblkHere]
            refine noSelfRecr_sortType ls (fun p => noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))) _ fun i => ?_
            simp only [RecField.instantiatedIndices, Inductive.map, Ctor.map, RecField.map]
            rw [Expr.instSelf_liftSelf_step]
            refine noSelfRecr_subst (noSelfRecr_liftN _ fun x => by
              cases x using Fin.addCases with
              | left p => simpa [Fin.append_left] using noSelfRecr_wkN _ (hpsVar p)
              | right f => simpa [Fin.append_right, Expr.boundVars] using NoSelfRecr.var _)
              (noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.ctors s c).recursive r).indices_noSelf i)))
      | inr a =>
        let aux := I.auxSorts a
        let I_a := (E₀.get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        have hblk : ((E₀.snoc (.inductive I)).get (.there aux.head)).block = I_a.map (.step (sig := .inductive ι) .refl) :=
          Entry.block_map (E₀.get aux.head) (.step .refl)
        have hgen : ∀ {k₁ k₂ : Nat} (hk₁ : (aux.containerSig.ctors aux.sort c').nfields = k₁)
            (hk₂ : (aux.containerSig.ctors aux.sort c').nrecFields = k₂),
            (Tele.castEnd (b' := ι.motivesEnd + k₁ + k₂) (by rw [hk₁, hk₂])
              ((((E₀.snoc (.inductive I)).get (.there aux.head)).block.ctors aux.sort c').fieldTele
                ((E₀.snoc (.inductive I)).get (.there aux.head)).block (.there aux.head)
                (I.auxLevels a ls) ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls psVar))).Forall fun _ t => NoSelfRecr t := by
          rintro _ _ rfl rfl
          rw [Tele.castEnd_rfl, hblk]
          have hpsA := noSelfRecr_auxParams (I := I) ls hpsVar a
          refine noSelfRecr_append ?_ ?_
          · refine noSelfRecr_substN hpsA ?_
            change ((((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele){I.auxLevels a ls}).Forall fun _ t => NoSelfRecr t
            rw [show ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele =
                ((I_a.ctors aux.sort c').ordinaryTele).map (.step (sig := .inductive ι) .refl) from
              Ctor.ordinaryTele_map (.step (sig := .inductive ι) .refl) _, ← Ctx.map_instL]
            exact noSelfRecr_ctx_map_step _
          · refine noSelfRecr_ofTypes fun r => ?_
            have hinst : (((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').recursive (r.castLE le_rfl)).instantiatedType
                (I_a.map (.step (sig := .inductive ι) .refl)) (.there aux.head) (I.auxLevels a ls)
                (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls psVar q).wkN _))
                (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls psVar q).wkN _))
                  (Expr.boundVars ι.motivesEnd (aux.containerSig.ctors aux.sort c').nfields 0)) =
                ((((I_a.ctors aux.sort c').recursive (r.castLE le_rfl)).instantiatedType I_a aux.head (I.auxLevels a ls)
                  (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).subst
                  (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls psVar q).wkN _))
                    (Expr.boundVars ι.motivesEnd (aux.containerSig.ctors aux.sort c').nfields 0)) := by
              symm
              rw [RecField.instantiatedType_map]
              have hsub := RecField.instantiatedType_subst
                (((I_a.ctors aux.sort c').recursive (r.castLE le_rfl)).map (.step (sig := .inductive ι) .refl))
                (I_a.map (.step (sig := .inductive ι) .refl)) (.there aux.head) (I.auxLevels a ls)
                (fun p => .var (p.castAdd _)) Subst.id
                (Fin.append (fun q => (((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls psVar q).wkN _))
                  (Expr.boundVars ι.motivesEnd (aux.containerSig.ctors aux.sort c').nfields 0))
              exact hsub.trans (by congr 1; funext p; simp [Fin.append_left])
            rw [hinst]
            exact noSelfRecr_subst
              (fun x => by
                cases x using Fin.addCases with
                | left q => simpa [Fin.append_left] using noSelfRecr_wkN _ (hpsA q)
                | right f => simpa [Fin.append_right, Expr.boundVars] using NoSelfRecr.var _)
              (noSelfRecr_map_step _)
        exact hgen (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2
    · cases t with
      | inl s =>
        refine noSelfRecr_ofTypes fun r => ?_
        refine noSelfRecr_pi ?_ ?_
        · refine noSelfRecr_substN (fun v => by
            cases v using Fin.addCases with
            | left p => simpa [Fin.append_left, CtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))
            | right f => simpa [Fin.append_right, CtorSig.fieldOrdinary, Expr.boundVars] using NoSelfRecr.var _) ?_
          change (((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele){ls}).Forall fun _ t => NoSelfRecr t
          rw [show (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele =
              (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) from rfl, ← Ctx.map_instL]
          exact noSelfRecr_ctx_map_step _
        · refine .app (noSelfRecr_apps (noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hmsVar _)))) fun i => ?_) ?_
          · rw [hblkHere]
            simp only [RecField.instantiatedIndices, Inductive.map, Ctor.map, RecField.map]
            rw [Expr.instSelf_liftSelf_step]
            refine noSelfRecr_subst (noSelfRecr_liftN _ fun x => by
              cases x using Fin.addCases with
              | left p => simpa [Fin.append_left, CtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))
              | right _ => simpa [Fin.append_right, CtorSig.fieldOrdinary, Expr.boundVars] using NoSelfRecr.var _)
              (noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.ctors s c).recursive r).indices_noSelf i)))
          · rw [Expr.applyBound_eq_apps]
            exact noSelfRecr_apps (by simpa [CtorSig.fieldRecursive, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _)) (fun _ => .var _)
      | inr a =>
        refine noSelfRecr_ofTypes fun f => ?_
        refine noSelfRecr_pi ?_ ?_
        · refine noSelfRecr_substN (fun v => by
            cases v using Fin.addCases with
            | left v0 =>
              rw [Fin.append_left]
              cases v0 using Fin.addCases with
              | left p => simpa [Fin.append_left, AuxCtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))
              | right _ => simpa [Fin.append_right, AuxCtorSig.fieldOrdinary, Expr.boundVars] using NoSelfRecr.var _
            | right _ => simpa [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.boundVars] using NoSelfRecr.var _) ?_
          change ((((((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).ctors c).ihTele f).instSelf .here){ls}).Forall fun _ t => NoSelfRecr t
          simp only [Inductive.map, AuxSort.map, AuxCtor.map]
          rw [ctx_instSelf_liftSelf_step]
          exact noSelfRecr_ctx_instL ls (noSelfRecr_ctx_of_noSelfCtorRecr (((I.auxSorts a).ctors c).ihTele_noSelf f))
        · refine .app (noSelfRecr_apps (noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hmsVar _)))) fun i => ?_) ?_
          · rw [hblkHere]
            simp only [AuxCtor.instantiatedIhIndices, Inductive.map, AuxSort.map, AuxCtor.map]
            rw [Expr.instSelf_liftSelf_step]
            refine noSelfRecr_subst (noSelfRecr_liftN _ fun x => by
              cases x using Fin.addCases with
              | left x0 =>
                rw [Fin.append_left]
                cases x0 using Fin.addCases with
                | left p => simpa [Fin.append_left, AuxCtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))
                | right _ => simpa [Fin.append_right, AuxCtorSig.fieldOrdinary, Expr.boundVars] using NoSelfRecr.var _
              | right _ => simpa [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.boundVars] using NoSelfRecr.var _)
              (noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.auxSorts a).ctors c).ihIndices_noSelf f i)))
          · rw [Expr.applyBound_eq_apps]
            refine noSelfRecr_apps (noSelfRecr_wkN _ ?_) (fun _ => .var _)
            cases (ι.auxCtors a c).ihFieldPos f using Fin.addCases with
            | left _ => simpa [Fin.append_left, AuxCtorSig.fieldOrdinary, Expr.boundVars] using NoSelfRecr.var _
            | right _ => simpa [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.boundVars] using NoSelfRecr.var _
  · cases t with
    | inl s =>
      refine .app (noSelfRecr_apps (noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hmsVar _)))) fun i => ?_) ?_
      · simp only [Ctor.targetIndex, hblkHere, Inductive.map, Ctor.map, ← Expr.map_instL]
        refine noSelfRecr_subst (fun x => by
          cases x using Fin.addCases with
          | left p => simpa [Fin.append_left, CtorSig.caseParams, CtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p)))
          | right _ => simpa [Fin.append_right, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _)) (noSelfRecr_map_step _)
      · exact .ctor .here s c ls
          (fun p => by simpa [CtorSig.caseParams, CtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p))))
          (fun _ => by simpa [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _))
          (fun _ => by simpa [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _))
    | inr a =>
      let aux := I.auxSorts a
      let I_a := (E₀.get aux.head).block
      have hblk : ((E₀.snoc (.inductive I)).get (.there aux.head)).block = I_a.map (.step (sig := .inductive ι) .refl) :=
        Entry.block_map (E₀.get aux.head) (.step .refl)
      have hpsC : ∀ p, NoSelfRecr (AuxCtorSig.caseParams (ι.auxCtors a c) psVar p) :=
        fun p => by simpa [AuxCtorSig.caseParams, AuxCtorSig.fieldParams] using noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hpsVar p)))
      refine .app (noSelfRecr_apps (noSelfRecr_wkN _ (noSelfRecr_wkN _ (noSelfRecr_wkN _ (hmsVar _)))) fun i => ?_) ?_
      · dsimp only [Env.allTargetIndex, Ctor.targetIndex]
        have hgen : ∀ (I' : Inductive (ζ₀.snoc (.inductive ι)) ι)
            (_hI' : I' = I.map (.step (sig := .inductive ι) .refl))
            (k₁ : Nat) (hk₁ : ((I'.auxSorts a).containerSig.ctors (I'.auxSorts a).sort (c.cast (I'.auxSorts a).nctors_eq.symm)).nfields = k₁)
            (fds : Fin k₁ → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.motivesEnd + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)),
            (∀ f, NoSelfRecr (fds f)) →
            NoSelfRecr (Expr.subst
              (Fin.append (I'.auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
                (fun f => fds (f.cast hk₁)))
              ((((E₀.snoc (.inductive I)).get (I'.auxSorts a).head).block.ctors (I'.auxSorts a).sort
                (c.cast (I'.auxSorts a).nctors_eq.symm)).targetIndices
                (i.cast (I'.auxSorts a).nindices_eq.symm)){I'.auxLevels a ls}) := by
          intro I' hI' k₁ hk₁ fds hfds
          subst hI'
          rw [show ((E₀.snoc (.inductive I)).get ((I.map (.step (sig := .inductive ι) .refl)).auxSorts a).head).block =
              I_a.map (.step (sig := .inductive ι) .refl) from hblk]
          change NoSelfRecr (Expr.subst
            (Fin.append ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a ls (AuxCtorSig.caseParams (ι.auxCtors a c) psVar))
              (fun f => fds (f.cast hk₁)))
            ((((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort (c.cast aux.nctors_eq.symm)).targetIndices
              (i.cast aux.nindices_eq.symm)){I.auxLevels a ls}))
          rw [show ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort (c.cast aux.nctors_eq.symm)).targetIndices (i.cast aux.nindices_eq.symm) =
              (((I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).targetIndices (i.cast aux.nindices_eq.symm)).map (.step (sig := .inductive ι) .refl)) from rfl,
            ← Expr.map_instL]
          refine noSelfRecr_subst (fun x => by
            cases x using Fin.addCases with
            | left q => simpa [Fin.append_left] using noSelfRecr_auxParams (I := I) ls hpsC a q
            | right f => simpa [Fin.append_right] using hfds (f.cast hk₁)) (noSelfRecr_map_step _)
        exact hgen _ hblkHere _ _ (AuxCtorSig.caseOrdinary (ι.auxCtors a c))
          (fun _ => by simpa [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _))
      · exact .ctor (.there aux.head) aux.sort (c.cast aux.nctors_eq.symm) (I.auxLevels a ls)
          (noSelfRecr_auxParams (I := I) ls hpsC a)
          (fun _ => by simpa [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _))
          (fun _ => by simpa [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive, Expr.boundVars] using noSelfRecr_wkN _ (NoSelfRecr.var _))

/-! ### `Inductive.RulesSound`, `Inductive.PublicSound`, and `Env.Model.addNestedInductive` -/

private theorem nestedAtoms_rulesSound_pos_auxFields
    {ls : Fin ι.nlevels → Level 0}
    {ζ₂ : Sigs} {E₂ : Env ζ₂}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as)
    {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    (hatoms : AtomsMap pre.sigs
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ε₂)
    {n : Nat} {γ : Slots.{u} n}
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {ps : Fin ι.nparams → Expr ζ₂ 0 n}
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₂ 0 n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₂ 0 n}
    (hvps : m.atoms[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : I.params{ls})
    (hfds : ∀ f, ε₂[![]; γ] ⊨ fds f ≡ fds f :
      (((E₂.get (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).head).block.ctors
        (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).sort
        (c.cast (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).nctors_eq.symm)).ordinary
        (f.cast ((((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).ctorArity_eq c).1.symm)).type{
          ((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxLevels a ls}.subst
        (Fin.append (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxParams (Head.here.map pre.sigs) a ls ps)
          fun prev : Fin f.val => fds (prev.castLE f.isLt.le)))
    (hrecs : ∀ r, ε₂[![]; γ] ⊨ recFds r ≡ recFds r :
      (((E₂.get (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).head).block.ctors
        (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).sort
        (c.cast (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).nctors_eq.symm)).recursive
        (r.cast ((((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).ctorArity_eq c).2.symm)).instantiatedType
        (E₂.get (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).head).block
        (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).head
        (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxLevels a ls)
        (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxParams (Head.here.map pre.sigs) a ls ps)
        (Fin.append (((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxParams (Head.here.map pre.sigs) a ls ps)
          fun g => fds (g.cast ((((I.map (.step (sig := .inductive ι) .refl)).map pre.sigs).auxSorts a).ctorArity_eq c).1))) :
    let I₁ := I.map (.step (sig := .inductive ι) .refl)
    let η₂ : Head ζ₂ (.inductive ι) := Head.here.map pre.sigs
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let hAr := aux.ctorArity_eq c
    let vps_a : Slots.{u} aux.containerSig.nparams :=
      fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(aux.params q){ls}⟧
    (∀ q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams,
      ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧ = vps_a q) ∧
    (E₂.get ((I₁.map pre.sigs).auxSorts a).head).block =
      (I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs ∧
    (m.atoms[![]] ⊨ Fin.append vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧) :
      (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){I.auxLevels a ls}) ∧
    (∀ r : Fin (aux.containerSig.ctors aux.sort c').nrecFields,
      ε₂[γ]⟦recFds (r.cast hAr.2)⟧ ∈
        m.atoms[Fin.append vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧)]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
            (fun p => .var (p.castAdd _)) Subst.id⟧) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  let η₂ : Head ζ₂ (.inductive ι) := Head.here.map pre.sigs
  have hm_mid := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm_n := nestedAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let hAr := aux.ctorArity_eq c
  let vps_a : Slots.{u} aux.containerSig.nparams :=
    fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(aux.params q){ls}⟧
  have hps_a_eq : ∀ q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams,
      ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧ = vps_a q := fun q => by
    have h1 : (I₁.map pre.sigs).auxParams η₂ a ls ps q =
        ((I₁.auxParams .here a ls Expr.var q).map pre.sigs).subst ps := by
      symm
      have hm1 := Inductive.auxParams_map (pre := pre.sigs) (I := I₁) .here a (ls := ls) (ps := Expr.var) q
      have hs1 := Inductive.auxParams_subst (I := I₁.map pre.sigs) (η := η₂) (ls := ls) (ps := fun p => (Expr.var p).map pre.sigs) a q ps
      simpa [Expr.map.var, Expr.subst_var] using (congrArg (Expr.subst ps) hm1).trans hs1
    rw [h1, Expr.denote_subst, Expr.denote_map pre.sigs hatoms,
      nestedAtoms_denote_eq_mid m hE₀ hB S hvalid (noSelfRecr_auxParams (I := I) ls (fun _ => .var _) a q)]
    simp only [Inductive.auxParams, Inductive.map, AuxSort.map]
    rw [Expr.instSelf_liftSelf_step]
    change (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(((I.auxSorts a).params q){ls}).subst Subst.id⟧ = _
    rw [Expr.subst_id]
  have hblk_a : (E₂.get ((I₁.map pre.sigs).auxSorts a).head).block =
      (I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs := by
    have hhd : ((I₁.map pre.sigs).auxSorts a).head = (Head.there aux.head).map pre.sigs := rfl
    rw [hhd]
    exact (congrArg Entry.block (Env.get_map pre (.there aux.head))).trans
      (by rw [Entry.block_map]; exact congrArg (Inductive.map pre.sigs) (Entry.block_map (E₀.get aux.head) (.step .refl)))
  have hvps_a : m.atoms[![]] ⊨ vps_a : I_a.params{I.auxLevels a ls} := by
    have hgen : ∀ (st : NestedState E₀ I) (hst : StateEqNoRec E₀ I st (NestedState.ofAux I a)),
        m.atoms[![]] ⊨ vps_a : I_a.params{I.auxLevels a ls} := by
      intro st hst
      obtain ⟨ps', rfl, hps⟩ := hst
      have hps' : (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : (I.params.map (.step .refl)){ls} := fun x => by
        rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hm_mid, Ctx.get_instL]
        exact hvps x
      intro q
      have hdq := (hps q).instLevel ls
      have hsr := soundness_noRec m hm_mid (midAtoms_hself m hE₀ hB S hvalid) hdq _ hps'
      have hsem := hsr.mem
      rw [hsr.eq] at hsem
      dsimp only [NestedState.ofAux] at hsem
      have hblk1 : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) := Entry.block_map (E₀.get aux.head) (.step .refl)
      change (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(aux.params q){ls}⟧ ∈
        (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(((E₁.get (.there aux.head)).block.paramType aux.levels aux.params q)){ls}⟧ at hsem
      rw [hblk1, Inductive.paramType_instL, ← Inductive.paramType_eq_get_subst, Expr.denote_subst] at hsem
      dsimp only [Inductive.map] at hsem
      rw [Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hm_mid] at hsem
      rw [← Ctx.get_instL]; exact hsem
    exact hgen (S (auxIdx a)) (haux a)
  have hctx_a : m.atoms[![]] ⊨ Fin.append vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧) :
      (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){I.auxLevels a ls} := by
    rw [Ctx.instL_append]
    refine semCtx_append_of_reachable hvps_a ?_
    have hordR : ∀ (k : Nat) (hk : k ≤ (aux.containerSig.ctors aux.sort c').nfields),
        Reachable (· = vps_a)
          (Ctx.denote m.atoms ![] (((I_a.ctors aux.sort c').ordinaryTeleAux k hk){I.auxLevels a ls}))
          (Fin.append vps_a (fun f : Fin k => ε₂[γ]⟦fds ((f.castLE hk).cast hAr.1)⟧)) := by
      intro k hk
      induction k with
      | zero => exact .nil (funext fun q => Fin.append_left _ _ q)
      | succ k ihk =>
        have hinit := fin_init_append vps_a (fun f : Fin (k + 1) => ε₂[γ]⟦fds ((f.castLE hk).cast hAr.1)⟧)
        refine .snoc (hinit ▸ ihk (Nat.le_of_succ_le hk)) ?_
        rw [hinit]
        have hf := (hfds ⟨k, hAr.1 ▸ hk⟩).mem
        dsimp only at hf
        rw [hblk_a] at hf
        have hty : (((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls}) =
            (((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls}).map (.step .refl)).map pre.sigs) := by
          simp [Inductive.map, Ctor.map, Field.map, Expr.map_instL]
        change ε₂[γ]⟦fds ⟨k, hAr.1 ▸ hk⟩⟧ ∈ ε₂[γ]⟦((((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls}).subst
            (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
              (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk))))))⟧ at hf
        rw [hty] at hf
        have hds := Expr.denote_subst (ε := ε₂) (ν := ![]) (γ := γ)
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))))
          (((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls}).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        have hdm₁ := Expr.denote_map pre.sigs hatoms (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧)
          ((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls}).map (.step (sig := .inductive ι) .refl))
        have hdm₂ := Expr.denote_map (.step (sig := .inductive ι) .refl) hm_n (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧)
          (((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{I.auxLevels a ls})
        have hfull := hds.trans (hdm₁.trans hdm₂)
        rw [hfull] at hf
        have hlast_eq : Fin.append vps_a (fun f : Fin (k + 1) => ε₂[γ]⟦fds ((f.castLE hk).cast hAr.1)⟧)
            (Fin.last (aux.containerSig.nparams + k)) = ε₂[γ]⟦fds ⟨k, hAr.1 ▸ hk⟩⟧ := by
          rw [← Fin.natAdd_last, Fin.append_right, show (Fin.castLE hk (Fin.last k)).cast hAr.1 = ⟨k, hAr.1 ▸ hk⟩ from Fin.ext rfl]
        rw [hlast_eq]
        have hsub_eq : (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧) =
            Fin.append vps_a (Fin.init (fun f : Fin (k + 1) => ε₂[γ]⟦fds ((f.castLE hk).cast hAr.1)⟧)) := by
          funext x; cases x using Fin.addCases with
          | left q =>
            exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_left _ _ q)).trans
              ((hps_a_eq q).trans (Fin.append_left vps_a _ q).symm)
          | right f =>
            exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_right _ _ f)).trans
              (Fin.append_right vps_a (Fin.init (fun g : Fin (k + 1) => ε₂[γ]⟦fds ((g.castLE hk).cast hAr.1)⟧)) f).symm
        rw [hsub_eq] at hf
        exact hf
    exact hordR _ le_rfl
  have hrecs_a : ∀ r : Fin (aux.containerSig.ctors aux.sort c').nrecFields,
      ε₂[γ]⟦recFds (r.cast hAr.2)⟧ ∈
        m.atoms[Fin.append vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧)]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
            (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    have hr := (hrecs (r.cast hAr.2)).mem
    rw [hblk_a] at hr
    change ε₂[γ]⟦recFds (r.cast hAr.2)⟧ ∈ ε₂[γ]⟦((((I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs).ctors aux.sort c').recursive r).instantiatedType
        ((I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs) ((aux.head.map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        (I.auxLevels a ls) ((I₁.map pre.sigs).auxParams η₂ a ls ps)
        (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1)))⟧ at hr
    have hinst : ((((I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs).ctors aux.sort c').recursive r).instantiatedType
        ((I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs) ((aux.head.map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        (I.auxLevels a ls) ((I₁.map pre.sigs).auxParams η₂ a ls ps)
        (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1))) =
        (((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
          (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).map pre.sigs).subst
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1))) := by
      symm
      rw [RecField.instantiatedType_map, RecField.instantiatedType_map]
      have hsub := RecField.instantiatedType_subst
        ((((I_a.ctors aux.sort c').recursive r).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        ((I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        ((aux.head.map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id
        (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1)))
      exact (congrArg (Expr.subst _) (by congr 1)).trans (hsub.trans (by
        congr 1
        funext p; exact Fin.append_left _ _ p))
    rw [hinst] at hr
    have hds := Expr.denote_subst (ε := ε₂) (ν := ![]) (γ := γ)
      (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1)))
      (((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
    have hdm₁ := Expr.denote_map pre.sigs hatoms (ν := ![])
      (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1)) x⟧)
      ((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl))
    have hdm₂ := Expr.denote_map (.step (sig := .inductive ι) .refl) hm_n (ν := ![])
      (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun g => fds (g.cast hAr.1)) x⟧)
      (((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head (I.auxLevels a ls)
        (fun p => .var (p.castAdd _)) Subst.id)
    have hfull := hds.trans (hdm₁.trans hdm₂)
    rw [hfull] at hr
    have hsub : (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
        (fun g => fds (g.cast hAr.1)) x⟧) =
        Fin.append vps_a (fun g => ε₂[γ]⟦fds (g.cast hAr.1)⟧) := by
      funext x; cases x using Fin.addCases with
      | left q =>
        exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_left _ _ q)).trans
          ((hps_a_eq q).trans (Fin.append_left vps_a _ q).symm)
      | right g =>
        exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_right _ _ g)).trans
          (Fin.append_right vps_a (fun g => ε₂[γ]⟦fds (g.cast hAr.1)⟧) g).symm
    rwa [hsub] at hr
  exact ⟨hps_a_eq, hblk_a, hctx_a, hrecs_a⟩

private theorem nestedAtoms_rulesSound_pos_auxIotaIH
    {ls : Fin ι.nlevels → Level 0} (hposI : I.level{ls}.eval ![] ≠ 0)
    {ζ₂ : Sigs} {E₂ : Env ζ₂}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as)
    {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    (hatoms : AtomsMap pre.sigs
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ε₂)
    {n : Nat} {γ : Slots.{u} n} {l : Level 0}
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {ps : Fin ι.nparams → Expr ζ₂ 0 n}
    {ms : ι.SortIdx → Expr ζ₂ 0 n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ 0 n}
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₂ 0 n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₂ 0 n}
    (f : Fin (ι.auxCtors a c).nIhs) :
    let I₁ := I.map (.step (sig := .inductive ι) .refl)
    let η₂ : Head ζ₂ (.inductive ι) := Head.here.map pre.sigs
    SemTele.lam
      (fun d =>
        nestedRecFn m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls
          (fun p => ε₂[γ]⟦ps p⟧) (fun t => ε₂[γ]⟦ms t⟧) (fun t c => ε₂[γ]⟦mins t c⟧)
          (Aczel.apps
            (Fin.append (fun f => ε₂[γ]⟦fds f⟧) (fun r => ε₂[γ]⟦recFds r⟧) ((ι.auxCtors a c).ihFieldPos f))
            (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)))
          ((ι.auxCtors a c).ihTarget f)
          (fun i => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[d]⟦
            ((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧))
      (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![]
        (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}))
      (Fin.append (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧)) (fun r => ε₂[γ]⟦recFds r⟧)) =
    ε₂[γ]⟦Inductive.auxIotaIHs (E₂.get η₂).block η₂ ls l ps ms mins a c fds recFds f⟧ := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  let η₂ : Head ζ₂ (.inductive ι) := Head.here.map pre.sigs
  have hblk₂ : (E₂.get η₂).block = I₁.map pre.sigs := by
    have h := Env.get_map pre (Head.here (sig := .inductive ι))
    change (E₂.get η₂).block = (E₁.get .here).block.map pre.sigs
    rw [h]; rfl
  have hatoms_recr : ∀ {ι' : IndSig} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι'))
      (s : ι'.SortIdx) (ls' : Fin ι'.nlevels → Level 0) (l' : Level 0) (vps vms vmins vis vmaj),
      ε₂ (.recr (η.map pre.sigs) s ls' l' vps vms vmins vis vmaj) =
        nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) (.recr η s ls' l' vps vms vmins vis vmaj) :=
    fun η s ls' l' vps vms vmins vis vmaj => congrFun hatoms (.recr η s ls' l' vps vms vmins vis vmaj)
  dsimp only
  simp only [Inductive.auxIotaIHs, AuxCtor.iotaIH]
  let σF := Fin.append (Fin.append ps fds) recFds
  have htele_eq : (((E₂.get η₂).block.auxSorts a).ctors c).instantiatedIhTele η₂ ls σF f =
      Ctx.substN σF _ ((((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}).map pre.sigs) := by
    rw [hblk₂]
    simp only [AuxCtor.instantiatedIhTele, Inductive.map, AuxSort.map, AuxCtor.map]
    rw [Ctx.map_instL, Ctx.map_instSelf]
  rw [htele_eq]
  have hσ_eq : (fun x => ε₂[γ]⟦σF x⟧) =
      Fin.append (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧)) (fun r => ε₂[γ]⟦recFds r⟧) := by
    funext x; cases x using Fin.addCases with
    | left x0 => cases x0 using Fin.addCases <;> simp [σF, Fin.append_left, Fin.append_right]
    | right r => simp [σF, Fin.append_right]
  have hreal : Realizes ε₂ ![] (· = Fin.append (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧)) (fun r => ε₂[γ]⟦recFds r⟧))
      ((((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}).map pre.sigs)
      (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls})) := by
    have hden : Ctx.denote ε₂ ![] ((((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}).map pre.sigs) =
        Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}) := by
      have hns : (((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls}).Forall fun _ t => NoSelfRecr t := by
        simp only [I₁, Inductive.map, AuxSort.map, AuxCtor.map]
        rw [ctx_instSelf_liftSelf_step]
        exact noSelfRecr_ctx_instL ls (noSelfRecr_ctx_of_noSelfCtorRecr (((I.auxSorts a).ctors c).ihTele_noSelf f))
      have hgen : ∀ {a b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) 0 a b),
          (Δ.Forall fun _ t => NoSelfRecr t) →
          Ctx.denote ε₂ ![] (Δ.map pre.sigs) = Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] Δ := by
        intro a b Δ hD; induction hD with
        | nil => rfl
        | snoc _ ht ih =>
          exact congrArg₂ Tele.snoc ih (funext fun δ => by
            dsimp only
            rw [Expr.denote_map pre.sigs hatoms, nestedAtoms_denote_eq_mid m hE₀ hB S hvalid ht])
      exact hgen _ hns
    rw [← hden]
    exact Realizes.denote
  symm
  unfold Ctx.lam
  refine Realizes.denotes_fold_subst hreal Expr.lam Aczel.lam (fun _ _ _ => rfl)
    (fun _ _ _ h => Aczel.lam_congr h) σF γ _ rfl hσ_eq (fun vals _ => ?_)
  simp only [Expr.denote, Expr.denote_wkN, Expr.denote_applyBound]
  rw [hatoms_recr .here ((ι.auxCtors a c).ihTarget f) ls l _ _ _ _ _,
    nestedAtoms_recr_here m hE₀ hB S hvalid hposI]
  have hbase' : (fun i : Fin n => Fin.append γ vals (i.castAdd _)) = γ :=
    funext fun i => Fin.append_left γ vals i
  have hfld_val : ε₂[γ]⟦Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos f)⟧ =
      Fin.append (fun f => ε₂[γ]⟦fds f⟧) (fun r => ε₂[γ]⟦recFds r⟧) ((ι.auxCtors a c).ihFieldPos f) := by
    cases (ι.auxCtors a c).ihFieldPos f using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  simp only [hbase', hfld_val, Fin.append_right]
  congr 1
  funext i
  rw [hblk₂]
  simp only [AuxCtor.instantiatedIhIndices, Inductive.map, AuxSort.map, AuxCtor.map,
    Expr.denote_substLiftN_append]
  have hidxMap : Expr.instSelf η₂ (Expr.mapHead ((Env.Prefix.sigs pre).toHeadRen.liftSelf (.inductive ι))
      (((I₁.auxSorts a).ctors c).ihIndices f i)) =
      ((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here).map pre.sigs :=
    (Expr.map_instSelf pre.sigs .here _).symm
  have hns : NoSelfRecr (((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}) := by
    simp only [I₁, Inductive.map, AuxSort.map, AuxCtor.map]
    rw [Expr.instSelf_liftSelf_step]
    exact noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.auxSorts a).ctors c).ihIndices_noSelf f i))
  rw [hidxMap, ← Expr.map_instL, Expr.denote_map pre.sigs hatoms,
    nestedAtoms_denote_eq_mid m hE₀ hB S hvalid hns]
  dsimp only [σF] at hσ_eq
  rw [hσ_eq]; rfl

theorem nestedAtoms_rulesSound_pos
    (hne : ι.nnested ≠ 0) (hsupp : I.NestedSupported₀ E₀)
    (ls : Fin ι.nlevels → Level 0) (hposI : I.level{ls}.eval ![] ≠ 0) :
    Inductive.RulesSound (E₀.snoc (.inductive I))
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) .here ls := by
  intro ζ₂ E₂ ε₂ pre hatoms
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (.step (sig := .inductive ι) .refl)
  let η₂ := Head.here.map pre.sigs
  have hm_n := nestedAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm_mid := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hatoms_ind : ∀ {ι'} (η : Head _ (.inductive ι')) s ls vps vis,
      ε₂ (.ind (η.map pre.sigs) s ls vps vis) = nestedAtoms m hE₀ hB S hvalid (.ind η s ls vps vis) :=
    fun _ _ _ _ _ => congrFun hatoms (.ind _ _ _ _ _)
  have hatoms_ctor : ∀ {ι'} (η : Head _ (.inductive ι')) s c ls vps vfds vrecFds,
      ε₂ (.ctor (η.map pre.sigs) s c ls vps vfds vrecFds) = nestedAtoms m hE₀ hB S hvalid (.ctor η s c ls vps vfds vrecFds) :=
    fun _ _ _ _ _ _ _ => congrFun hatoms (.ctor _ _ _ _ _ _ _)
  have hatoms_recr : ∀ {ι'} (η : Head _ (.inductive ι')) s ls l vps vms vmins vis vmaj,
      ε₂ (.recr (η.map pre.sigs) s ls l vps vms vmins vis vmaj) = nestedAtoms m hE₀ hB S hvalid (.recr η s ls l vps vms vmins vis vmaj) :=
    fun _ _ _ _ _ _ _ _ _ => congrFun hatoms (.recr _ _ _ _ _ _ _ _ _)
  have hm_n_ind : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s ls vps vis,
      nestedAtoms m hE₀ hB S hvalid (.ind (.there η) s ls vps vis) = m.atoms (.ind η s ls vps vis) :=
    fun _ _ _ _ _ => congrFun hm_n (.ind _ _ _ _ _)
  have hm_n_ctor : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s c ls vps vfds vrecFds,
      nestedAtoms m hE₀ hB S hvalid (.ctor (.there η) s c ls vps vfds vrecFds) = m.atoms (.ctor η s c ls vps vfds vrecFds) :=
    fun _ _ _ _ _ _ _ => congrFun hm_n (.ctor _ _ _ _ _ _ _)
  have hblk₂ : (E₂.get η₂).block = I₁.map pre.sigs := by
    rw [Env.get_map pre Head.here, Entry.block_map]; rfl
  have hcomp_sigs : (Sigs.Prefix.step (sig := .inductive ι) .refl ≫ pre.sigs) =
      ((Env.Prefix.step (entry := .inductive I) .refl).trans pre).sigs := by
    exact (Env.forget.map_comp (X := E₀.as) (Y := E₁.as) (Z := E₂.as) (.step .refl) pre).symm
  have hatoms₀ : AtomsMap (Sigs.Prefix.step (sig := .inductive ι) .refl ≫ pre.sigs) m.atoms ε₂ :=
    hm_n.trans hatoms
  -- Helper: extract `m.atoms[![]] ⊨ vps : I.params{ls}` from `hps` in `E₂`
  have extract_vps : ∀ {n : Nat} {γ : Slots.{u} n} {ps : Fin ι.nparams → Expr ζ₂ 0 n},
      (∀ p, ε₂[![]; γ] ⊨ ps p ≡ ps p : (E₂.get η₂).block.paramType ls ps p) →
      m.atoms[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : I.params{ls} := by
    intro n γ ps hps p
    have hp := (hps p).mem
    rw [hblk₂, ← Inductive.paramType_eq_get_subst, Expr.denote_subst] at hp
    have hget : (((I₁.map pre.sigs).params.get p){ls}) =
        (((I.params.get p){ls}).map (.step .refl)).map pre.sigs := by
      simp [I₁, Inductive.map, Ctx.get_map, Expr.map_instL]
    rw [hget, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hm_n, Ctx.get_instL] at hp
    exact hp
  -- Helper: transfer `allCaseFnType` from `E₂` to canonical `pmSlots` under `midAtoms`
  have extract_mins : ∀ {n : Nat} {γ : Slots.{u} n}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} {ms : ι.SortIdx → Expr ζ₂ 0 n}
      {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ 0 n},
      (∀ t c, ε₂[![]; γ] ⊨ mins t c ≡ mins t c : E₂.allCaseFnType η₂ ls ps ms t c) →
      ∀ t c, ε₂[γ]⟦mins t c⟧ ∈ (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[pmSlots (fun p => ε₂[γ]⟦ps p⟧) (fun t => ε₂[γ]⟦ms t⟧)]⟦
        E₁.allCaseFnType .here ls psVar msVar t c⟧ := by
    intro n γ ps ms mins hmins t c
    have hmc := (hmins t c).mem
    let σ : Subst ζ₂ 0 ι.motivesEnd n :=
      Fin.append (Fin.append ps (fun s => ms (.inl s))) (fun a => ms (.inr a))
    have hcaseEq : E₂.allCaseFnType η₂ ls ps ms t c =
        ((E₁.allCaseFnType .here ls psVar msVar t c).map pre.sigs).subst σ := by
      rw [Env.allCaseFnType_map pre, Env.allCaseFnType_subst]
      congr 1
      · funext p; simp [σ, psVar, Fin.append_left]
      · funext t'; cases t' <;> simp [σ, msVar, Fin.append_left, Fin.append_right]
    rw [hcaseEq, Expr.denote_subst, Expr.denote_map pre.sigs hatoms,
      nestedAtoms_denote_eq_mid m hE₀ hB S hvalid (noSelfRecr_allCaseFnType ls t c)] at hmc
    have hσ_den : (fun v => ε₂[γ]⟦σ v⟧) = pmSlots (fun p => ε₂[γ]⟦ps p⟧) (fun t => ε₂[γ]⟦ms t⟧) := by
      funext v
      cases v using Fin.addCases with
      | left v0 => cases v0 using Fin.addCases with
        | left p => simp [σ, pmSlots, Fin.append_left]
        | right s => simp [σ, pmSlots, Fin.append_left, Fin.append_right]
      | right a => simp [σ, pmSlots, Fin.append_right]
    rwa [hσ_den] at hmc
  -- Helper: evaluate `(E₂.get η₂).block.sortType` into `sortDenote`
  have eval_sortType : ∀ {n : Nat} {γ : Slots.{u} n}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} (t : ι.SortIdx)
      {is : Fin (ι.allNindices t) → Expr ζ₂ 0 n},
      ε₂[γ]⟦(E₂.get η₂).block.sortType η₂ t ls ps is⟧ =
        sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls (fun p => ε₂[γ]⟦ps p⟧) t (fun i => ε₂[γ]⟦is i⟧) := by
    intro n γ ps t is
    cases t with
    | inl s =>
      rw [hblk₂]
      simp only [Inductive.sortType, sortDenote, Expr.denote]
      exact (congrFun hatoms (.ind .here s ls _ _)).trans (nestedAtoms_ind_eq_mid m hE₀ hB S hvalid s ls _ _)
    | inr a =>
      rw [hblk₂]
      simp only [Inductive.sortType, sortDenote, Expr.denote]
      have hps_a : (fun q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams => ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧) =
          (fun q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦((I.auxSorts a).params q){ls}⟧) := by
        funext q
        have h1 : (I₁.map pre.sigs).auxParams η₂ a ls ps q =
            ((I₁.auxParams .here a ls Expr.var q).map pre.sigs).subst ps := by
          symm
          have hm1 := Inductive.auxParams_map (pre := pre.sigs) (I := I₁) .here a (ls := ls) (ps := Expr.var) q
          have hs1 := Inductive.auxParams_subst (I := I₁.map pre.sigs) (η := η₂) (ls := ls) (ps := fun p => (Expr.var p).map pre.sigs) a q ps
          simpa [Expr.map.var, Expr.subst_var] using (congrArg (Expr.subst ps) hm1).trans hs1
        rw [h1, Expr.denote_subst, Expr.denote_map pre.sigs hatoms]
        have hns : NoSelfRecr (I₁.auxParams .here a ls Expr.var q) :=
          noSelfRecr_auxParams (I := I) ls (fun _ => .var _) a q
        rw [nestedAtoms_denote_eq_mid m hE₀ hB S hvalid hns]
        simp only [I₁, Inductive.auxParams, Inductive.map, AuxSort.map]
        rw [Expr.instSelf_liftSelf_step]
        change (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(((I.auxSorts a).params q){ls}).subst Subst.id⟧ = _
        rw [Expr.subst_id]
      rw [hps_a]
      exact (hatoms_ind (.there (I.auxSorts a).head) _ _ _ _).trans
        (hm_n_ind (I.auxSorts a).head _ _ _ _)
  -- Helper: evaluate `ctor.ordinary` and `ctor.recursive` hypotheses in `E₂` into `midAtoms`
  have extract_primary_ctor : ∀ {n : Nat} {γ : Slots.{u} n} {s c}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n}
      {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n},
      (∀ p, ε₂[![]; γ] ⊨ ps p ≡ ps p : (E₂.get η₂).block.paramType ls ps p) →
      (∀ f, ε₂[![]; γ] ⊨ fds f ≡ fds f : (((E₂.get η₂).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) →
      (∀ r, ε₂[![]; γ] ⊨ recFds r ≡ recFds r :
        (((E₂.get η₂).block.ctors s c).recursive r).instantiatedType (E₂.get η₂).block η₂ ls ps (Fin.append ps fds)) →
      let vps := fun p => ε₂[γ]⟦ps p⟧
      let vfds := fun f => ε₂[γ]⟦fds f⟧
      let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
      (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      (∀ r, vrecFds r ∈ (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[Fin.append vps vfds]⟦
        ((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) := by
    intro n γ s c ps fds recFds hps hfds hrecs
    have hvps := extract_vps hps
    refine ⟨?_, ?_⟩
    · rw [Ctx.instL_append]
      refine semCtx_append_of_reachable hvps ?_
      have hordR : ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
          Reachable (· = fun p => ε₂[γ]⟦ps p⟧)
            (Ctx.denote m.atoms ![] (((I.ctors s c).ordinaryTeleAux k hk){ls}))
            (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin k => ε₂[γ]⟦fds (f.castLE hk)⟧)) := by
        intro k hk
        induction k with
        | zero => exact .nil (funext fun p => Fin.append_left _ _ p)
        | succ k ihk =>
          have hinit := fin_init_append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin (k + 1) => ε₂[γ]⟦fds (f.castLE hk)⟧)
          refine .snoc (hinit ▸ ihk (Nat.le_of_succ_le hk)) ?_
          rw [hinit]
          have hf := (hfds ⟨k, hk⟩).mem
          rw [hblk₂] at hf
          have hty : ((((I₁.map pre.sigs).ctors s c).ordinary ⟨k, hk⟩).type{ls}) =
              (((((I.ctors s c).ordinary ⟨k, hk⟩).type{ls}).map (.step .refl)).map pre.sigs) := by
            simp [I₁, Inductive.map, Ctor.map, Field.map, Expr.map_instL]
          rw [hty, Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hm_n] at hf
          have hlast_eq : Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin (k + 1) => ε₂[γ]⟦fds (f.castLE hk)⟧)
              (Fin.last (ι.nparams + k)) = ε₂[γ]⟦fds ⟨k, hk⟩⟧ := by
            rw [← Fin.natAdd_last, Fin.append_right, show Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ from Fin.ext rfl]
          rw [hlast_eq]
          have hsub_eq : (fun x => ε₂[γ]⟦Fin.append ps (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le hk))) x⟧) =
              Fin.append (fun p => ε₂[γ]⟦ps p⟧) (Fin.init (fun f : Fin (k + 1) => ε₂[γ]⟦fds (f.castLE hk)⟧)) := by
            funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, Fin.init]
          rw [hsub_eq] at hf
          exact hf
      exact hordR (ι.ctors s c).nfields le_rfl
    · intro r
      have hr := (hrecs r).mem
      rw [hblk₂] at hr
      have hinst : (((I₁.map pre.sigs).ctors s c).recursive r).instantiatedType (I₁.map pre.sigs) η₂ ls ps (Fin.append ps fds) =
          ((((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id).map pre.sigs).subst
            (Fin.append ps fds) := by
        symm
        rw [RecField.instantiatedType_map]
        have hsub := RecField.instantiatedType_subst
          (((I₁.ctors s c).recursive r).map pre.sigs) (I₁.map pre.sigs) η₂ ls
          (fun p => .var (p.castAdd _)) Subst.id (Fin.append ps fds)
        exact hsub.trans (by congr 1; funext p; simp [Fin.append_left])
      have hns : NoSelfRecr (((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id) := by
        refine noSelfRecr_pi ?_ ?_
        · rw [RecField.instantiatedTelescope_id]
          rw [show ((I₁.ctors s c).recursive r).tele = (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) from rfl, ← Ctx.map_instL]
          exact noSelfRecr_ctx_map_step _
        · rw [RecField.instantiatedIndices_id]
          refine noSelfRecr_sortType (I := I) ls (fun _ => noSelfRecr_wkN _ (.var _)) _ fun i => ?_
          simp only [I₁, Inductive.map, Ctor.map, RecField.map]
          rw [Expr.instSelf_liftSelf_step]
          exact noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.ctors s c).recursive r).indices_noSelf i))
      rw [hinst, Expr.denote_subst, Expr.denote_map pre.sigs hatoms,
        nestedAtoms_denote_eq_mid m hE₀ hB S hvalid hns] at hr
      have hsub : (fun v => ε₂[γ]⟦Fin.append ps fds v⟧) = Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧) := by
        funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      rwa [hsub] at hr
  -- Assemble the 6 fields of `Inductive.SemRules`
  refine
    { ind := fun {n γ s ps₁ ps₂ is₁ is₂} hps his => ?_
      ctor := fun {n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} hps hfds hrecs => ?_
      recr := fun {n γ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂} _ hps hms hmins his hmaj => ?_
      iota := fun {n γ l ps ms mins s c fds recFds} _ hps hms hmins hfds hrecs => ?_
      auxIota := fun {n γ l ps ms mins a c fds recFds} _ hps hms hmins hfds hrecs => ?_
      etaStruct := fun h => (hne h.no_nested).elim }
  · -- `ind`
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun i => (his i).eq]
    · simp only [Expr.denote]
      rw [hatoms_ind .here s ls _ _, nestedAtoms_ind_eq_mid, hblk₂]
      exact midAtoms_hself m hE₀ hB S hvalid s ls _ _
  · -- `ctor`
    have hps_refl : ∀ p, ε₂[![]; γ] ⊨ ps₁ p ≡ ps₁ p : (E₂.get η₂).block.paramType ls ps₁ p :=
      fun p => ⟨rfl, (hps p).mem⟩
    have hfds_refl : ∀ f, ε₂[![]; γ] ⊨ fds₁ f ≡ fds₁ f : (((E₂.get η₂).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun prev : Fin f.val => fds₁ (prev.castLE f.isLt.le)) :=
      fun f => ⟨rfl, (hfds f).mem⟩
    have hrecs_refl : ∀ r, ε₂[![]; γ] ⊨ recFds₁ r ≡ recFds₁ r :
        (((E₂.get η₂).block.ctors s c).recursive r).instantiatedType (E₂.get η₂).block η₂ ls ps₁ (Fin.append ps₁ fds₁) :=
      fun r => ⟨rfl, (hrecs r).mem⟩
    obtain ⟨hctx, hrec_mem⟩ := extract_primary_ctor hps_refl hfds_refl hrecs_refl
    have hvps := extract_vps hps_refl
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun f => (hfds f).eq,
        funext fun r => (hrecs r).eq]
    · simp only [Expr.denote]
      rw [hatoms_ctor .here s c ls _ _ _, hatoms_ind .here s ls _ _,
        nestedAtoms_ctor_eq_mid, nestedAtoms_ind_eq_mid]
      have htgt : (fun i => ε₂[γ]⟦((E₂.get η₂).block.ctors s c).targetIndex ls ps₁ fds₁ i⟧) =
          (fun i => m.atoms[Fin.append (fun p => ε₂[γ]⟦ps₁ p⟧) (fun f => ε₂[γ]⟦fds₁ f⟧)]⟦
            ((I.ctors s c).targetIndices i){ls}⟧) := by
        funext i
        rw [hblk₂]
        simp only [Ctor.targetIndex, I₁, Inductive.map, Ctor.map, ← Expr.map_instL,
          Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hm_n]
        congr 1; funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      rw [htgt]
      exact midAtoms_ctor_mem m hE₀ hB S hvalid hsupp hposI hvps s c _ _ hctx hrec_mem
  · -- `recr`
    have hvps := extract_vps (fun p => ⟨rfl, (hps p).mem⟩)
    have hmins' := extract_mins (fun t c => ⟨rfl, (hmins t c).mem⟩)
    have hmaj' := hmaj.mem
    rw [eval_sortType s] at hmaj'
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun t => (hms t).eq,
        funext fun t => funext fun c => (hmins t c).eq, funext fun i => (his i).eq, hmaj.eq]
    · simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here s ls l _ _ _ _ _, nestedAtoms_recr_here m hE₀ hB S hvalid hposI]
      exact nestedRecFn_mem m hE₀ hB S hvalid hsupp ls hposI _ hvps _ _ hmins' _ s _ hmaj'
  · -- `iota`
    obtain ⟨hctx, hrec_mem⟩ := extract_primary_ctor hps hfds hrecs
    have hvps := extract_vps hps
    have hmins' := extract_mins hmins
    have hctor_mem : ε₂[γ]⟦.ctor η₂ s c ls ps fds recFds⟧ ∈
        sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls (fun p => ε₂[γ]⟦ps p⟧) (.inl s)
          (fun i => ε₂[γ]⟦((E₂.get η₂).block.ctors s c).targetIndex ls ps fds i⟧) := by
      simp only [sortDenote, Expr.denote]
      rw [hatoms_ctor .here s c ls _ _ _, nestedAtoms_ctor_eq_mid]
      have htgt : (fun i => ε₂[γ]⟦((E₂.get η₂).block.ctors s c).targetIndex ls ps fds i⟧) =
          (fun i => m.atoms[Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧)]⟦
            ((I.ctors s c).targetIndices i){ls}⟧) := by
        funext i; rw [hblk₂]
        simp only [Ctor.targetIndex, I₁, Inductive.map, Ctor.map, ← Expr.map_instL,
          Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hm_n]
        congr 1; funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      rw [htgt]
      exact midAtoms_ctor_mem m hE₀ hB S hvalid hsupp hposI hvps s c _ _ hctx hrec_mem
    refine ⟨?_, ?_⟩
    · -- LHS = RHS by `nestedRecFn_primary_eq` + `Realizes.denotes_fold_subst` on `RecField.iotaIH`
      simp only [Inductive.iotaLhs, Inductive.iotaRhs, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inl s) ls l _ _ _ _ _,
        hatoms_ctor .here s c ls _ _ _,
        nestedAtoms_recr_here m hE₀ hB S hvalid hposI, nestedAtoms_ctor_eq_mid, midAtoms_ctor_here m hE₀ hB S hvalid hposI,
        nestedRecFn_primary_eq]
      congr 1; funext r
      simp only [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH]
      have htele_eq : (((E₂.get η₂).block.ctors s c).recursive r).instantiatedTelescope ls (Fin.append ps fds) =
          Ctx.substN (Fin.append ps fds) _ (((((I₁.ctors s c).recursive r).tele){ls}).map pre.sigs) := by
        rw [hblk₂]; simp [RecField.instantiatedTelescope, Inductive.map, Ctor.map, RecField.map, Ctx.map_instL]
      rw [htele_eq]
      have hσ_eq : (fun x => ε₂[γ]⟦Fin.append ps fds x⟧) =
          Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧) := by
        funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      have hreal : Realizes ε₂ ![] (· = Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧))
          (((((I₁.ctors s c).recursive r).tele){ls}).map pre.sigs)
          (Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] ((((I₁.ctors s c).recursive r).tele){ls})) := by
        have hmapTele : ((((I₁.ctors s c).recursive r).tele){ls}) =
            ((((I.ctors s c).recursive r).tele){ls}).map (.step (sig := .inductive ι) .refl) := by
          rw [show ((I₁.ctors s c).recursive r).tele = (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) from rfl, ← Ctx.map_instL]
        have hden : Ctx.denote ε₂ ![] (((((I₁.ctors s c).recursive r).tele){ls}).map pre.sigs) =
            Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] ((((I₁.ctors s c).recursive r).tele){ls}) := by
          rw [hmapTele]
          have hgen : ∀ {a b : Nat} (Δ : Ctx ζ₀ 0 a b),
              Ctx.denote ε₂ ![] ((Δ.map (.step (sig := .inductive ι) .refl)).map pre.sigs) =
              Ctx.denote (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) ![] (Δ.map (.step (sig := .inductive ι) .refl)) := by
            intro a b Δ; induction Δ with
            | nil => rfl
            | snoc Δ t ih =>
              exact congrArg₂ Tele.snoc ih (funext fun δ => by
                dsimp only
                rw [Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hm_n,
                  Expr.denote_map (.step .refl) hm_mid])
          exact hgen _
        rw [← hden]
        exact Realizes.denote
      symm
      unfold Ctx.lam
      refine Realizes.denotes_fold_subst hreal Expr.lam Aczel.lam (fun _ _ _ => rfl)
        (fun _ _ _ h => Aczel.lam_congr h) (Fin.append ps fds) γ _ rfl hσ_eq (fun vals _ => ?_)
      simp only [Expr.denote, Expr.denote_wkN, Expr.denote_applyBound]
      rw [hatoms_recr .here ((ι.ctors s c).recursiveTarget r) ls l _ _ _ _ _,
        nestedAtoms_recr_here m hE₀ hB S hvalid hposI]
      have hbase' : (fun i : Fin n => Fin.append γ vals (i.castAdd _)) = γ :=
        funext fun i => Fin.append_left γ vals i
      simp only [hbase', Fin.append_right]
      congr 1
      funext i
      rw [hblk₂]
      simp only [RecField.instantiatedIndices, Inductive.map, Ctor.map, RecField.map,
        Expr.denote_substLiftN_append, hσ_eq]
      have hidxMap : Expr.instSelf η₂ (Expr.mapHead ((Env.Prefix.sigs pre).toHeadRen.liftSelf (.inductive ι))
          (((I₁.ctors s c).recursive r).indices i)) =
          ((((I₁.ctors s c).recursive r).indices i).instSelf .here).map pre.sigs :=
        (Expr.map_instSelf pre.sigs .here _).symm
      have hns : NoSelfRecr (((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls}) := by
        simp only [I₁, Inductive.map, Ctor.map, RecField.map]
        rw [Expr.instSelf_liftSelf_step]
        exact noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.ctors s c).recursive r).indices_noSelf i))
      rw [hidxMap, ← Expr.map_instL, Expr.denote_map pre.sigs hatoms,
        nestedAtoms_denote_eq_mid m hE₀ hB S hvalid hns]
      rfl
    · -- Membership directly from `nestedRecFn_mem`
      simp only [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inl s) ls l _ _ _ _ _, nestedAtoms_recr_here m hE₀ hB S hvalid hposI]
      exact nestedRecFn_mem m hE₀ hB S hvalid hsupp ls hposI _ hvps _ _ hmins' _ (.inl s) _ hctor_mem
  · -- `auxIota`
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let hAr := aux.ctorArity_eq c
    have hvps := extract_vps hps
    have hmins' := extract_mins hmins
    rw [hblk₂] at hfds hrecs
    let vps_a : Slots.{u} aux.containerSig.nparams :=
      fun q => (midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun p => ε₂[γ]⟦ps p⟧]⟦(aux.params q){ls}⟧
    obtain ⟨hps_a_eq, hblk_a, hctx_a, hrecs_a⟩ :=
      nestedAtoms_rulesSound_pos_auxFields m hE₀ hB S hvalid pre hatoms a c hvps hfds hrecs
    have hpub := m.sound.inductivePublic aux.head (I.auxLevels a ls)
    have hpos : 0 < aux.containerSig.nctors aux.sort := Nat.lt_of_le_of_lt (Nat.zero_le _) c'.isLt
    have hnz : I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
      have hgen : ∀ (st : NestedState E₀ I) (hst : StateEqNoRec E₀ I st (NestedState.ofAux I a))
          (hval : NestedStateValid₀ S st), I_a.level{I.auxLevels a ls}.eval ![] ≠ 0 := by
        intro st hst hval
        obtain ⟨ps, rfl, _⟩ := hst
        exact hval.level_ne_zero_of_ne_zero hpos hposI
      exact hgen (S (auxIdx a)) (haux a) (hvalid (auxIdx a))
    have hps_a_fun : (fun q => ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧) = vps_a := funext hps_a_eq
    have hauxCtor_eq : ε₂[γ]⟦(E₂.get η₂).block.auxCtorTerm η₂ ls ps a c fds recFds⟧ =
        entryValue (tagOf aux.sort c') (packFin (fun f => ε₂[γ]⟦fds f⟧) (tuple (fun r => ε₂[γ]⟦recFds r⟧))) := by
      rw [hblk₂]
      simp only [Inductive.auxCtorTerm, Expr.denote]
      rw [hps_a_fun]
      refine (hatoms_ctor (.there aux.head) aux.sort c' (I.auxLevels a ls) vps_a
        (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧) (fun r => ε₂[γ]⟦recFds (r.cast hAr.2)⟧)).trans ?_
      rw [hm_n_ctor aux.head aux.sort c' (I.auxLevels a ls) _ _ _,
        hpub.ctorPack aux.sort c' _ _ _ hnz hctx_a hrecs_a]
      congr 1
      rw [packFin_cast hAr.1.symm (fun f => ε₂[γ]⟦fds f⟧), tuple_cast hAr.2.symm (fun r => ε₂[γ]⟦recFds r⟧)]
    have hauxCtor_mem : ε₂[γ]⟦(E₂.get η₂).block.auxCtorTerm η₂ ls ps a c fds recFds⟧ ∈
        sortDenote m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) ls (fun p => ε₂[γ]⟦ps p⟧) (.inr a)
          (fun i => ε₂[γ]⟦E₂.allTargetIndex η₂ ls ps (.inr a) c fds i⟧) := by
      simp only [sortDenote]
      have htgt : (fun i => ε₂[γ]⟦E₂.allTargetIndex η₂ ls ps (.inr a) c fds (i.cast aux.nindices_eq)⟧) =
          (fun i => m.atoms[Fin.append vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧)]⟦
            ((I_a.ctors aux.sort c').targetIndices i){I.auxLevels a ls}⟧) := by
        funext i
        have hallTgt : E₂.allTargetIndex η₂ ls ps (.inr a) c fds (i.cast aux.nindices_eq) =
            ((E₁.allTargetIndex .here ls (fun p => Expr.var (p.castAdd _)) (.inr a) c (fun f => .var (Fin.natAdd ι.nparams f))
              (i.cast aux.nindices_eq)).map pre.sigs).subst (Fin.append ps fds) := by
          symm
          rw [Env.allTargetIndex_map pre, Env.allTargetIndex_subst]
          congr 1 <;> funext x <;> simp [Fin.append_left, Fin.append_right]
        rw [hallTgt, Expr.denote_subst, Expr.denote_map pre.sigs hatoms]
        have hblk1 : (E₁.get (.there aux.head)).block = I_a.map (.step (sig := .inductive ι) .refl) :=
          Entry.block_map (E₀.get aux.head) (.step .refl)
        dsimp only [Env.allTargetIndex, Ctor.targetIndex]
        change (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun x => ε₂[γ]⟦Fin.append ps fds x⟧]⟦
          ((((E₁.get (.there aux.head)).block.ctors aux.sort c').targetIndices i){I.auxLevels a ls}).subst
            (Fin.append (I₁.auxParams .here a ls (fun p => Expr.var (p.castAdd _))) (fun f => .var (Fin.natAdd ι.nparams (f.cast hAr.1))))⟧ = _
        rw [hblk1, show ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').targetIndices i =
            ((I_a.ctors aux.sort c').targetIndices i).map (.step (sig := .inductive ι) .refl) from rfl,
          ← Expr.map_instL]
        have hds := Expr.denote_subst (ε := nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) (ν := ![])
          (γ := fun x => ε₂[γ]⟦Fin.append ps fds x⟧)
          (Fin.append (I₁.auxParams .here a ls (fun p => Expr.var (p.castAdd _)))
            (fun f => .var (Fin.natAdd ι.nparams (f.cast hAr.1))))
          (((I_a.ctors aux.sort c').targetIndices i){I.auxLevels a ls}.map (.step (sig := .inductive ι) .refl))
        have hdm := Expr.denote_map (.step (sig := .inductive ι) .refl) hm_n (ν := ![])
          (fun x => (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[fun y => ε₂[γ]⟦Fin.append ps fds y⟧]⟦
            Fin.append (I₁.auxParams .here a ls (fun p => Expr.var (p.castAdd _)))
              (fun f => .var (Fin.natAdd ι.nparams (f.cast hAr.1))) x⟧)
          (((I_a.ctors aux.sort c').targetIndices i){I.auxLevels a ls})
        refine (hds.trans hdm).trans ?_
        congr 1; funext x; cases x using Fin.addCases with
        | left q =>
          simp only [Fin.append_left]
          refine (?_ : _ = vps_a q).trans (Fin.append_left vps_a (fun g => ε₂[γ]⟦fds (g.cast hAr.1)⟧) q).symm
          have hq := hps_a_eq q
          have h1 : (I₁.map pre.sigs).auxParams η₂ a ls ps q = ((I₁.auxParams .here a ls Expr.var q).map pre.sigs).subst ps := by
            symm
            have hm1 := Inductive.auxParams_map (pre := pre.sigs) (I := I₁) .here a (ls := ls) (ps := Expr.var) q
            have hs1 := Inductive.auxParams_subst (I := I₁.map pre.sigs) (η := η₂) (ls := ls) (ps := fun p => (Expr.var p).map pre.sigs) a q ps
            simpa [Expr.map.var, Expr.subst_var] using (congrArg (Expr.subst ps) hm1).trans hs1
          rw [h1, Expr.denote_subst, Expr.denote_map pre.sigs hatoms] at hq
          dsimp only [vps_a, aux]
          dsimp only at hq
          rw [← hq]
          simp only [I₁, Inductive.auxParams, Inductive.map, AuxSort.map]
          rw [Expr.instSelf_liftSelf_step, Expr.denote_subst, Expr.denote_subst]
          congr 1; funext p; simp [Expr.denote, Fin.append_left]
        | right f =>
          simp only [Fin.append_right, Expr.denote]
          exact (Fin.append_right vps_a (fun g => ε₂[γ]⟦fds (g.cast hAr.1)⟧) f).symm
      rw [htgt]
      have hctor_a : ε₂[γ]⟦(E₂.get η₂).block.auxCtorTerm η₂ ls ps a c fds recFds⟧ =
          m.atoms (.ctor aux.head aux.sort c' (I.auxLevels a ls) vps_a
            (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧) (fun r => ε₂[γ]⟦recFds (r.cast hAr.2)⟧)) := by
        rw [hblk₂]
        simp only [Inductive.auxCtorTerm, Expr.denote]
        rw [hps_a_fun]
        refine (hatoms_ctor (.there aux.head) aux.sort c' (I.auxLevels a ls) vps_a
          (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧) (fun r => ε₂[γ]⟦recFds (r.cast hAr.2)⟧)).trans ?_
        exact hm_n_ctor aux.head aux.sort c' (I.auxLevels a ls) _ _ _
      rw [hctor_a]
      exact hpub.ctor_mem aux.sort c' vps_a (fun f => ε₂[γ]⟦fds (f.cast hAr.1)⟧)
        (fun r => ε₂[γ]⟦recFds (r.cast hAr.2)⟧) hctx_a hrecs_a
    refine ⟨?_, ?_⟩
    · -- LHS = RHS by `hauxCtor_eq` + `nestedRecFn_aux_eq` + `Realizes.denotes_fold_subst` on `AuxCtor.iotaIH`
      simp only [Env.auxIotaLhs, Inductive.auxIotaRhs, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inr a) ls l _ _ _ _ _,
        nestedAtoms_recr_here m hE₀ hB S hvalid hposI, hauxCtor_eq, nestedRecFn_aux_eq]
      congr 1; funext f
      exact nestedAtoms_rulesSound_pos_auxIotaIH m hE₀ hB S hvalid hposI pre hatoms a c f
    · -- Membership directly from `nestedRecFn_mem`
      simp only [Env.auxIotaLhs, Env.auxIotaType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inr a) ls l _ _ _ _ _, nestedAtoms_recr_here m hE₀ hB S hvalid hposI]
      exact nestedRecFn_mem m hE₀ hB S hvalid hsupp ls hposI _ hvps _ _ hmins' _ (.inr a) _ hauxCtor_mem

theorem nestedAtoms_publicSound_pos
    (hne : ι.nnested ≠ 0) (hsupp : I.NestedSupported₀ E₀)
    (ls : Fin ι.nlevels → Level 0) (hposI : I.level{ls}.eval ![] ≠ 0) :
    Inductive.PublicSound (E₀.snoc (.inductive I))
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) .here ls := by
  have hm_n := nestedAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  have hm_mid := midAtoms_map m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
  refine
    { rules := nestedAtoms_rulesSound_pos m hE₀ hB S hvalid hne hsupp ls hposI
      ordSmall := fun s c f => hsupp.ordSmall s c f
      recSmall := fun s c r => by
        change TeleWF (E₀.snoc (.inductive I)) (I.map (.step (sig := .inductive ι) .refl)).LevelOK
          ((I.map (.step (sig := .inductive ι) .refl)).params ++ ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele)
          (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele
        have h' := TeleWF.map (E₂ := E₀.snoc (.inductive I)) (.step .refl) (hsupp.recSmall s c r)
        rw [Ctx.map_append, ← Ctor.ordinaryTele_map] at h'
        exact h'
      emptySort := fun s h0 vps vis =>
        (nestedAtoms_ind_eq_mid m hE₀ hB S hvalid s ls vps vis).trans
          (midAtoms_emptySort m hE₀ hB S hvalid hsupp s h0 ls hposI vps vis)
      ctorPack := fun s c vps vfds vrecFds _ _ _ =>
        (nestedAtoms_ctor_eq_mid m hE₀ hB S hvalid s c ls vps vfds vrecFds).trans
          (midAtoms_ctor_here m hE₀ hB S hvalid hposI s c vps vfds vrecFds)
      posDecode := fun s vps vis v _ hvps hv => by
        have hvps₀ : m.atoms[![]] ⊨ vps : I.params{ls} := fun p => by
          have hp := hvps p
          change vps p ∈ (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux))[vps]⟦Ctx.get p ((I.params.map (.step .refl)){ls})⟧ at hp
          rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hm_n, Ctx.get_instL] at hp
          exact hp
        have hv' : v ∈ midAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) (.ind .here s ls vps vis) :=
          nestedAtoms_ind_eq_mid m hE₀ hB S hvalid s ls vps vis ▸ hv
        obtain ⟨c, vfds, vrecFds, hctx, hrecs, htgt, hpack⟩ :=
          midAtoms_posDecode m hE₀ hB S hvalid hsupp hposI hvps₀ s vis v hv'
        refine ⟨c, vfds, vrecFds, ?_, ?_, ?_, hpack⟩
        · intro x
          change Fin.append vps vfds x ∈ (nestedAtoms m hE₀ hB S hvalid)[Fin.append vps vfds]⟦
            Ctx.get x (((I.map (.step (sig := .inductive ι) .refl)).params ++ ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele){ls})⟧
          have hmap : ((I.map (.step (sig := .inductive ι) .refl)).params ++
              ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele){ls} =
              ((I.params ++ (I.ctors s c).ordinaryTele){ls}).map (.step (sig := .inductive ι) .refl) := by
            rw [show ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele =
                ((I.ctors s c).ordinaryTele).map (.step (sig := .inductive ι) .refl) from
              Ctor.ordinaryTele_map (.step (sig := .inductive ι) .refl) _,
              show (I.map (.step (sig := .inductive ι) .refl)).params =
                I.params.map (.step (sig := .inductive ι) .refl) from rfl,
              ← Ctx.map_append, ← Ctx.map_instL]
          rw [hmap, Ctx.get_map, Expr.denote_map (.step .refl) hm_n]
          exact hctx x
        · intro r
          have hns : NoSelfRecr ((((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
              (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id) := by
            refine noSelfRecr_pi ?_ ?_
            · rw [RecField.instantiatedTelescope_id]
              rw [show (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele =
                  (((I.ctors s c).recursive r).tele).map (.step (sig := .inductive ι) .refl) from rfl, ← Ctx.map_instL]
              exact noSelfRecr_ctx_map_step _
            · rw [RecField.instantiatedIndices_id]
              refine noSelfRecr_sortType (I := I) ls (fun _ => noSelfRecr_wkN _ (.var _)) _ fun i => ?_
              simp only [Inductive.map, Ctor.map, RecField.map]
              rw [Expr.instSelf_liftSelf_step]
              exact noSelfRecr_instL ls (noSelfRecr_of_noSelfCtorRecr (((I.ctors s c).recursive r).indices_noSelf i))
          change vrecFds r ∈ (nestedAtoms m hE₀ hB S hvalid)[Fin.append vps vfds]⟦
            (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
              (I.map (.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧
          rw [nestedAtoms_denote_eq_mid m hE₀ hB S hvalid hns]
          exact hrecs r
        · intro i
          change (nestedAtoms m hE₀ hB S hvalid)[Fin.append vps vfds]⟦
            ((((I.ctors s c).targetIndices i).map (.step .refl)){ls})⟧ = vis i
          rw [← Expr.map_instL, Expr.denote_map (.step .refl) hm_n]
          exact htgt i }

theorem nestedAtoms_publicSound
    (hne : ι.nnested ≠ 0) (hsupp : I.NestedSupported₀ E₀)
    (hzeroG : (∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) →
      NestedZeroGraph (E₀ := E₀) (I := I) S auxIdx hvalid haux)
    (ls : Fin ι.nlevels → Level 0) :
    Inductive.PublicSound (E₀.snoc (.inductive I))
      (nestedAtoms m hE₀ hB S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)) .here ls := by
  by_cases hzero : I.level{ls}.eval ![] = 0
  · exact NestedZero.zero_publicSound m hE₀ hB hne S hvalid
      (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)
      (hzeroG ⟨ls, hzero⟩) hsupp.ordSmall hsupp.recSmall hzero _
      (nestedAtoms_map m hE₀ hB S hvalid)
      (fun s ls' vps' vis' =>
        (nestedAtoms_ind_eq_mid m hE₀ hB S hvalid s ls' vps' vis').symm ▸
          midAtoms_hself m hE₀ hB S hvalid s ls' vps' vis')
      (fun s vps vis => (nestedAtoms_ind_eq_mid m hE₀ hB S hvalid s ls vps vis).trans
        (midAtoms_ind_here_of_zero m hE₀ hB S hvalid hzero s vps vis))
      (fun s c vps vfds vrecFds => (nestedAtoms_ctor_eq_mid m hE₀ hB S hvalid s c ls vps vfds vrecFds).trans
        (midAtoms_ctor_here_of_zero m hE₀ hB S hvalid hzero s c vps vfds vrecFds))
      (fun t l vps vms vmins vis vmaj =>
        nestedAtoms_recr_here_of_zero m hE₀ hB S hvalid hzero t l vps vms vmins vis vmaj)
  · exact nestedAtoms_publicSound_pos m hE₀ hB S hvalid hne hsupp ls hzero

end Global

end NestedModel

/-- Extends a set-theoretic environment model `m : Env.Model E₀` with a genuinely nested
inductive block `I` (`ι.nnested ≠ 0`) certified by `I.NestedSupported₀ E₀` (covering both
positive-level and level-0 / polymorphic `Sort u` nested blocks). -/
public noncomputable def Env.Model.addNestedInductive {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hwf : EntryWF E₀ (.inductive I))
    (hne : ι.nnested ≠ 0) (hsupp : I.NestedSupported₀ E₀) :
    Env.Model.{u} (E₀.snoc (.inductive I)) := by
  have hB : InductiveBlockWF E₀ I :=
    have .inductive hB := hwf
    hB
  let nStates : Nat := hsupp.graph.choose
  let S : Fin nStates → NestedState E₀ I := hsupp.graph.choose_spec.choose
  let auxIdx : Fin ι.nnested → Fin nStates := hsupp.graph.choose_spec.choose_spec.choose
  let hvalid : ∀ k, NestedStateValid₀ S (S k) := hsupp.graph.choose_spec.choose_spec.choose_spec.choose
  let haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a) :=
    hsupp.graph.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hzeroG : (∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) →
      NestedZeroGraph (E₀ := E₀) (I := I) S auxIdx hvalid haux :=
    hsupp.graph.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact m.snoc
    (NestedModel.nestedFresh m hE₀ hB S hvalid
      (hrecIdxNoHere := hsupp.recIdxNoHere) (auxIdx := auxIdx) (haux := haux))
    (.inductiveNested hne fun ls =>
      NestedModel.nestedAtoms_eq m hE₀ hB S hvalid
          (hrecIdxNoHere := hsupp.recIdxNoHere) (auxIdx := auxIdx) (haux := haux) ▸
        NestedModel.nestedAtoms_publicSound m hE₀ hB S hvalid
          (hrecIdxNoHere := hsupp.recIdxNoHere) (auxIdx := auxIdx) (haux := haux)
          hne hsupp hzeroG ls)

public theorem Env.Model.atomsMap_addNestedInductive {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hwf : EntryWF E₀ (.inductive I))
    (hne : ι.nnested ≠ 0) (hsupp : I.NestedSupported₀ E₀) :
    AtomsMap (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι)) m.atoms
      (m.addNestedInductive hE₀ hwf hne hsupp).atoms := by
  unfold Env.Model.addNestedInductive
  exact atomBelow.map m.atoms _

end Metalean
