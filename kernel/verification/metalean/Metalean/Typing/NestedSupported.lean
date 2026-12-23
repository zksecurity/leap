/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Typing.Env.Defs
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Map
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Typing.TypeEq

/-!
# Syntactic certificate for nested-inductive consistency (`Inductive.NestedSupported`)

Pure calculus definitions (independent of the set-theoretic model and fixed-point machinery):
- Variable avoidance (`Expr.avoidsVar`) and uniform self-occurrences (`Expr.SelfUniform`),
- Container states (`NestedState`) and positive-presentation certificates
  (`NestedPosField`, `NestedCtorValid`, `NestedStateValid`, `Inductive.NestedSupported`).

This module is imported by both the executable checker bridge (`Checker/Value/NestedSound.lean`)
and the set-theoretic model (`SetSemantics/Consistency/NestedInductive.lean`).
-/

@[expose] public section

namespace Metalean

open CategoryTheory

/-! ## Variable avoidance (`Expr.avoidsVar`) -/

/-- Lift a variable mask under one binder (the new innermost variable is NOT avoided). -/
@[reducible] def liftVarMask {n : Nat} (p : Var n → Bool) : Var (n + 1) → Bool :=
  Fin.lastCases false p

/-- `e.avoidsVar p = true` iff no free variable `v` occurring in `e` has `p v = true`. -/
def Expr.avoidsVar {ζ : Sigs} {ℓ : Nat} : {n : Nat} → (Var n → Bool) → Expr ζ ℓ n → Bool
  | _, p, .var v => !(p v)
  | _, _, .sort _ => true
  | _, _, .const _ _ => true
  | _, p, .ind _ _ _ ps is =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p)
  | _, p, .ctor _ _ _ _ ps fds recFds =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (fds i).avoidsVar p) &&
      (List.finRange _).all (fun i => (recFds i).avoidsVar p)
  | _, p, .recr _ _ _ _ ps ms mins is maj =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun s => (ms (.inl s)).avoidsVar p) &&
      (List.finRange _).all (fun a => (ms (.inr a)).avoidsVar p) &&
      (List.finRange _).all (fun s => (List.finRange _).all (fun c => (mins (.inl s) c).avoidsVar p)) &&
      (List.finRange _).all (fun a => (List.finRange _).all (fun c => (mins (.inr a) c).avoidsVar p)) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p) &&
      maj.avoidsVar p
  | _, p, .quot _ _ α r => α.avoidsVar p && r.avoidsVar p
  | _, p, .quotMk _ _ α r a => α.avoidsVar p && r.avoidsVar p && a.avoidsVar p
  | _, p, .quotLift _ _ _ α r β f h a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p &&
      f.avoidsVar p && h.avoidsVar p && a.avoidsVar p
  | _, p, .quotInd _ _ α r β f a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p && f.avoidsVar p && a.avoidsVar p
  | _, p, .app f a => f.avoidsVar p && a.avoidsVar p
  | _, p, .lam t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .forallE t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .letE t v b => t.avoidsVar p && v.avoidsVar p && b.avoidsVar (liftVarMask p)

theorem Expr.avoidsVar_instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n : Nat} {p : Var n → Bool} (e : Expr ζ ℓ n),
      (e{ls}).avoidsVar p = e.avoidsVar p
  | _, _, .var _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | _, p, .ind _ _ _ ps is => by
      simp only [Expr.inst_ind, avoidsVar, InstLevel.inst_apply]
      congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
  | _, p, .ctor _ _ _ _ ps fds recFds => by
      simp only [Expr.inst_ctor, avoidsVar, InstLevel.inst_apply]
      congr 1; congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (fds i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (recFds i))
  | _, p, .recr _ _ _ _ ps ms mins is maj => by
      simp only [Expr.inst_recr, avoidsVar, InstLevel.inst_apply]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
                · exact congrArg (List.finRange _).all (funext fun s => avoidsVar_instL ls (ms (.inl s)))
              · exact congrArg (List.finRange _).all (funext fun a => avoidsVar_instL ls (ms (.inr a)))
            · exact congrArg (List.finRange _).all (funext fun s =>
                congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inl s) c)))
          · exact congrArg (List.finRange _).all (funext fun a =>
              congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inr a) c)))
        · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
      · exact avoidsVar_instL ls maj
  | _, p, .quot _ _ α r => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotMk _ _ α r a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotLift _ _ _ α r β f h a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotInd _ _ α r β f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .app f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .lam t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .forallE t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .letE t v b => by simp [avoidsVar, avoidsVar_instL ls]

/-! ## Uniform self-occurrences (`Expr.SelfUniform`) -/

/-- Every occurrence of `Head.here` in `e` is `.ind .here s Level.param (fun p => .var p) is`
with uniformly self-uniform `is` (no `.ctor .here` or `.recr .here`). -/
def Expr.SelfUniform {ζ₀ : Sigs} {ι : IndSig} :
    {n : Nat} → (hn : ι.nparams ≤ n) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n → Prop
  | _, _, .var _ => True
  | _, _, .sort _ => True
  | _, _, .const _ _ => True
  | _, hn, .ind η _ ls ps is =>
      (match η with
      | .here => ls = Level.param ∧ ∀ p : Fin ι.nparams, ps p = .var ⟨p.val, by omega⟩
      | .there _ => ∀ p, (ps p).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn)
  | _, hn, .ctor η _ _ _ ps fds recFds =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ f, (fds f).SelfUniform hn) ∧
      (∀ r, (recFds r).SelfUniform hn)
  | _, hn, .recr η _ _ _ ps ms mins is maj =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ t, (ms t).SelfUniform hn) ∧
      (∀ t c, (mins t c).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn) ∧
      maj.SelfUniform hn
  | _, hn, .quot _ _ α r => α.SelfUniform hn ∧ r.SelfUniform hn
  | _, hn, .quotMk _ _ α r a => α.SelfUniform hn ∧ r.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotLift _ _ _ α r β f h a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧
      f.SelfUniform hn ∧ h.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotInd _ _ α r β f a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧ f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .app f a => f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .lam t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .forallE t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .letE t v b => t.SelfUniform hn ∧ v.SelfUniform hn ∧ b.SelfUniform (by omega)

theorem Expr.SelfUniform.wkFrom {ζ₀ : Sigs} {ι : IndSig} {cut : Nat}
    {n : Nat} {hn : ι.nparams ≤ n} (hcut : ι.nparams ≤ cut) (hcutn : cut ≤ n)
    {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (h : e.SelfUniform hn) :
    (e.wkFrom cut).SelfUniform (Nat.le_succ_of_le hn) := by
  induction e generalizing cut with
  | var v => trivial
  | sort _ => trivial
  | const _ _ => trivial
  | ind η s ls ps is ihp ihi =>
    rw [Expr.wkFrom_ind]
    cases η with
    | here =>
      refine ⟨⟨h.1.1, fun p => ?_⟩, fun i => ihi i hcut hcutn (h.2 i)⟩
      dsimp only
      rw [h.1.2 p, Expr.wkFrom_var, ite_eq_left (by dsimp only; omega)]
      rfl
    | there _ =>
      exact ⟨fun p => ihp p hcut hcutn (h.1 p), fun i => ihi i hcut hcutn (h.2 i)⟩
  | ctor η s c ls ps fds rfs ihp ihf ihr =>
    cases η with
    | here => exact False.elim h.1
    | there _ =>
      exact ⟨trivial, fun p => ihp p hcut hcutn (h.2.1 p),
        fun f => ihf f hcut hcutn (h.2.2.1 f), fun r => ihr r hcut hcutn (h.2.2.2 r)⟩
  | recr η s ls v ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    cases η with
    | here => exact False.elim h.1
    | there _ =>
      exact ⟨trivial, fun p => ihp p hcut hcutn (h.2.1 p),
        fun t => ihm t hcut hcutn (h.2.2.1 t), fun t c => ihmin t c hcut hcutn (h.2.2.2.1 t c),
        fun i => ihi i hcut hcutn (h.2.2.2.2.1 i), ihmaj hcut hcutn h.2.2.2.2.2⟩
  | quot _ _ α r ihα ihr =>
    exact ⟨ihα hcut hcutn h.1, ihr hcut hcutn h.2⟩
  | quotMk _ _ α r a ihα ihr iha =>
    exact ⟨ihα hcut hcutn h.1, ihr hcut hcutn h.2.1, iha hcut hcutn h.2.2⟩
  | quotLift _ _ _ α r β f h' a ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hcut hcutn h.1, ihr hcut hcutn h.2.1, ihβ hcut hcutn h.2.2.1,
      ihf hcut hcutn h.2.2.2.1, ihh hcut hcutn h.2.2.2.2.1, iha hcut hcutn h.2.2.2.2.2⟩
  | quotInd _ _ α r β f a ihα ihr ihβ ihf iha =>
    exact ⟨ihα hcut hcutn h.1, ihr hcut hcutn h.2.1, ihβ hcut hcutn h.2.2.1,
      ihf hcut hcutn h.2.2.2.1, iha hcut hcutn h.2.2.2.2⟩
  | app f a ihf iha =>
    exact ⟨ihf hcut hcutn h.1, iha hcut hcutn h.2⟩
  | lam t b iht ihb =>
    rw [Expr.wkFrom_lam hcutn]
    exact ⟨iht hcut hcutn h.1, ihb (hn := by omega) hcut (by omega) h.2⟩
  | forallE t b iht ihb =>
    rw [Expr.wkFrom_forallE hcutn]
    exact ⟨iht hcut hcutn h.1, ihb (hn := by omega) hcut (by omega) h.2⟩
  | letE t v b iht ihv ihb =>
    change (t.wkFrom cut).SelfUniform _ ∧ (v.wkFrom cut).SelfUniform _ ∧
      (b.rename (Ren.wkFrom cut).lift).SelfUniform _
    rw [Ren.wkFrom_lift cut hcutn]
    exact ⟨iht hcut hcutn h.1, ihv hcut hcutn h.2.1, ihb (hn := by omega) hcut (by omega) h.2.2⟩

/-- `Expr.SelfUniformNoRec E₀ I hn Γ e`: `e` in scope `n ≥ ι.nparams` over `Γ` is semantically
invariant between `midAtoms` and `candAtoms` at fixed `(ls, vps)` — closed under:
1. any syntactically `Expr.SelfUniform` expression (including all `.ind .here` with uniform
   levels/params and all predecessor constants/inductives),
2. `DefeqNoRec` conversion in `E₀.snoc (.inductive I)` over `Γ`,
3. structural term constructors (`app`, `lam`, `forallE`, `letE`, predecessor `.ind`/`.ctor`/`.recr`/`.quot*`),
4. 1-constructor, 0-index predecessor structure projections (`.recr (.there η₀)` whose unique
   constructor minor returns a single field variable `caseOrdinary f` or `caseRecursive r`,
   requiring `SelfUniformNoRec` on the major premise `maj` only — NOT on `ps`, `ms`, or `mins`). -/
inductive Expr.SelfUniformNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) :
    {n : Nat} → (hn : ι.nparams ≤ n) →
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n →
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n → Prop where
  | of_selfUniform {n : Nat} {hn : ι.nparams ≤ n}
      {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
      {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n} :
      e.SelfUniform hn → Expr.SelfUniformNoRec E₀ I hn Γ e
  | defeq {n : Nat} {hn : ι.nparams ≤ n}
      {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
      {e₁ e₂ T : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n} :
      DefeqNoRec E₀ I Γ e₁ e₂ T →
      Expr.SelfUniformNoRec E₀ I hn Γ e₂ →
      Expr.SelfUniformNoRec E₀ I hn Γ e₁
  | app {n : Nat} {hn : ι.nparams ≤ n} {Γ f a} :
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.app f a)
  | lam {n : Nat} {hn : ι.nparams ≤ n} {Γ t b} :
      Expr.SelfUniformNoRec E₀ I hn Γ t →
      Expr.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc t) b →
      Expr.SelfUniformNoRec E₀ I hn Γ (.lam t b)
  | forallE {n : Nat} {hn : ι.nparams ≤ n} {Γ t b} :
      Expr.SelfUniformNoRec E₀ I hn Γ t →
      Expr.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc t) b →
      Expr.SelfUniformNoRec E₀ I hn Γ (.forallE t b)
  | letE {n : Nat} {hn : ι.nparams ≤ n} {Γ t v b} :
      Expr.SelfUniformNoRec E₀ I hn Γ (b.inst v) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.letE t v b)
  | ind_here {n : Nat} {hn : ι.nparams ≤ n} {Γ} (s : Fin ι.nsorts)
      (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ
        (.ind .here s Level.param (fun p => .var ⟨p.val, by omega⟩) is)
  | ind_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : Fin ι₀.nsorts)
      (ls : Fin ι₀.nlevels → Level ι.nlevels)
      (ps : Fin ι₀.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
      (is : Fin (ι₀.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.ind (.there η₀) s ls ps is)
  | ctor_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : Fin ι₀.nsorts) (c : Fin (ι₀.nctors s))
      (ls : Fin ι₀.nlevels → Level ι.nlevels) (ps fds rfs) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ f, Expr.SelfUniformNoRec E₀ I hn Γ (fds f)) →
      (∀ r, Expr.SelfUniformNoRec E₀ I hn Γ (rfs r)) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.ctor (.there η₀) s c ls ps fds rfs)
  | recr_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : ι₀.SortIdx)
      (ls : Fin ι₀.nlevels → Level ι.nlevels) (v : Level ι.nlevels) (ps ms mins is maj) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ t, Expr.SelfUniformNoRec E₀ I hn Γ (ms t)) →
      (∀ t c, Expr.SelfUniformNoRec E₀ I hn Γ (mins t c)) →
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ maj →
      Expr.SelfUniformNoRec E₀ I hn Γ (.recr (.there η₀) s ls v ps ms mins is maj)
  | quot_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {qr : QuotRule} (η₀ : Head ζ₀ (.quot qr)) (l α r) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quot (.there η₀) l α r)
  | quotMk_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {qr : QuotRule} (η₀ : Head ζ₀ (.quot qr)) (l α r a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotMk (.there η₀) l α r a)
  | quotLift_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {qr : QuotRule} (η₀ : Head ζ₀ (.quot qr)) (l₁ l₂ α r β f h a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ β →
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ h →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotLift (.there η₀) l₁ l₂ α r β f h a)
  | quotInd_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {qr : QuotRule} (η₀ : Head ζ₀ (.quot qr)) (l α r β f a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ β →
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotInd (.there η₀) l α r β f a)
  /-- 1-constructor, 0-index predecessor structure projection (`canonicalProjTerm`-shape):
  only `maj` needs `SelfUniformNoRec`; `ps`, `ms`, `mins` are unconstrained apart from typing
  and the unique constructor branch returning a single field variable. -/
  | proj_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s₀ : Fin ι₀.nsorts) (c₀ : Fin (ι₀.nctors s₀))
      (hc₀ : ∀ c' : Fin (ι₀.nctors s₀), c' = c₀)
      (hi : IsEmpty (Fin (ι₀.nindices s₀)))
      (ls₀ : Fin ι₀.nlevels → Level ι.nlevels) (v : Level ι.nlevels)
      (ps ms mins maj T : _)
      (fieldIdx : Fin (ι₀.ctors s₀ c₀).nfields ⊕ Fin (ι₀.ctors s₀ c₀).nrecFields) :
      (∀ ν, v.eval ν = 0 ∨ ((E₀.get η₀).block.level{ls₀}).eval ν ≠ 0) →
      DefeqNoRec E₀ I Γ maj maj (.ind (.there η₀) s₀ ls₀ ps hi.elim) →
      DefeqNoRec E₀ I Γ (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj)
        (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj) T →
      DefeqNoRec E₀ I Γ T T (.sort v) →
      mins (.inl s₀) c₀ =
        Ctx.lam
          (match fieldIdx with
           | .inl f => (ι₀.ctors s₀ c₀).caseOrdinary f
           | .inr r => (ι₀.ctors s₀ c₀).caseRecursive r)
          (((E₀.snoc (.inductive I)).get (.there η₀)).block.caseTele (.there η₀) ls₀ ps ms s₀ c₀) →
      Expr.SelfUniformNoRec E₀ I hn Γ maj →
      Expr.SelfUniformNoRec E₀ I hn Γ (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj)

private theorem Expr.SelfUniformNoRec.wkFrom {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {cut n : Nat} {hn : ι.nparams ≤ n} (hcut : ι.nparams ≤ cut) (hcutn : cut ≤ n)
    (Γ₀ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 cut)
    (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels cut n)
    (A : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels cut)
    {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (h : e.SelfUniformNoRec E₀ I hn (Γ₀ ++ Δ)) :
    (e.wkFrom cut).SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Ctx.insert Γ₀ A Δ) := by
  generalize hΓ : Γ₀ ++ Δ = Γ at h
  induction h generalizing cut Γ₀ A with
  | of_selfUniform hu => exact .of_selfUniform (hu.wkFrom hcut hcutn)
  | defeq hdef _ ih =>
    subst hΓ
    exact .defeq (hdef.wkFrom Γ₀ Δ A) (ih hcut hcutn Γ₀ Δ A rfl)
  | app _ _ ihf iha => exact .app (ihf hcut hcutn Γ₀ Δ A hΓ) (iha hcut hcutn Γ₀ Δ A hΓ)
  | @lam n' hn' Γ' t b _ _ iht ihb =>
    subst hΓ
    rw [Expr.wkFrom_lam hcutn]
    exact .lam (iht hcut hcutn Γ₀ Δ A rfl)
      (ihb hcut (by omega) Γ₀ (Δ.snoc t) A rfl)
  | @forallE n' hn' Γ' t b _ _ iht ihb =>
    subst hΓ
    rw [Expr.wkFrom_forallE hcutn]
    exact .forallE (iht hcut hcutn Γ₀ Δ A rfl)
      (ihb hcut (by omega) Γ₀ (Δ.snoc t) A rfl)
  | @letE n' hn' Γ' t v b _ ih =>
    subst hΓ
    refine .letE ?_
    have heq : (b.rename (Ren.wkFrom cut).lift).inst (v.wkFrom cut) = (b.inst v).wkFrom cut := by
      simp only [Expr.inst, Expr.wkFrom, Expr.rename_subst, Expr.subst_rename]
      congr 1; funext x
      cases x using Fin.lastCases with
      | last => simp [Subst.precomp, Subst.rename, Subst.extend, Ren.lift]
      | cast y => simp [Subst.precomp, Subst.rename, Subst.extend, Subst.id, Ren.lift]
    change Expr.SelfUniformNoRec E₀ I _ _ ((b.rename (Ren.wkFrom cut).lift).inst (v.wkFrom cut))
    rw [heq]
    exact ih hcut hcutn Γ₀ Δ A rfl
  | @ind_here n' hn' Γ' s is _ ih =>
    rw [Expr.wkFrom_ind]
    have hps : (fun p : Fin ι.nparams => (Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels) (n := n') ⟨p.val, by omega⟩).wkFrom cut) =
        fun p : Fin ι.nparams => Expr.var ⟨p.val, by omega⟩ := by
      funext p; rw [Expr.wkFrom_var, ite_eq_left (by dsimp only; omega)]; rfl
    rw [hps]
    exact .ind_here s _ (fun i => ih i hcut hcutn Γ₀ Δ A hΓ)
  | ind_there η₀ s ls ps is _ _ ihp ihi =>
    rw [Expr.wkFrom_ind]
    exact .ind_there η₀ s ls _ _ (fun p => ihp p hcut hcutn Γ₀ Δ A hΓ) (fun i => ihi i hcut hcutn Γ₀ Δ A hΓ)
  | ctor_there η₀ s c ls ps fds rfs _ _ _ ihp ihf ihr =>
    exact .ctor_there η₀ s c ls _ _ _ (fun p => ihp p hcut hcutn Γ₀ Δ A hΓ)
      (fun f => ihf f hcut hcutn Γ₀ Δ A hΓ) (fun r => ihr r hcut hcutn Γ₀ Δ A hΓ)
  | recr_there η₀ s ls v ps ms mins is maj _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    exact .recr_there η₀ s ls v _ _ _ _ _ (fun p => ihp p hcut hcutn Γ₀ Δ A hΓ)
      (fun t => ihm t hcut hcutn Γ₀ Δ A hΓ) (fun t c => ihmin t c hcut hcutn Γ₀ Δ A hΓ)
      (fun i => ihi i hcut hcutn Γ₀ Δ A hΓ) (ihmaj hcut hcutn Γ₀ Δ A hΓ)
  | quot_there η₀ l α r _ _ ihα ihr =>
    exact .quot_there η₀ l _ _ (ihα hcut hcutn Γ₀ Δ A hΓ) (ihr hcut hcutn Γ₀ Δ A hΓ)
  | quotMk_there η₀ l α r a _ _ _ ihα ihr iha =>
    exact .quotMk_there η₀ l _ _ _ (ihα hcut hcutn Γ₀ Δ A hΓ) (ihr hcut hcutn Γ₀ Δ A hΓ) (iha hcut hcutn Γ₀ Δ A hΓ)
  | quotLift_there η₀ l₁ l₂ α r β f h' a _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLift_there η₀ l₁ l₂ _ _ _ _ _ _ (ihα hcut hcutn Γ₀ Δ A hΓ) (ihr hcut hcutn Γ₀ Δ A hΓ)
      (ihβ hcut hcutn Γ₀ Δ A hΓ) (ihf hcut hcutn Γ₀ Δ A hΓ) (ihh hcut hcutn Γ₀ Δ A hΓ) (iha hcut hcutn Γ₀ Δ A hΓ)
  | quotInd_there η₀ l α r β f a _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd_there η₀ l _ _ _ _ _ (ihα hcut hcutn Γ₀ Δ A hΓ) (ihr hcut hcutn Γ₀ Δ A hΓ)
      (ihβ hcut hcutn Γ₀ Δ A hΓ) (ihf hcut hcutn Γ₀ Δ A hΓ) (iha hcut hcutn Γ₀ Δ A hΓ)
  | @proj_there n' hn' Γ' ι₀ η₀ s₀ c₀ hc₀ hi ls₀ v ps ms mins maj T fieldIdx hlv hmaj hrec hT hmin _ ihmaj =>
    subst hΓ
    have hhi : (fun i => (hi.elim i : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n').wkFrom cut) = hi.elim :=
      funext fun i => hi.elim i
    have hmaj' := hmaj.wkFrom Γ₀ Δ A
    rw [Expr.wkFrom_ind, hhi] at hmaj'
    have hrec' := hrec.wkFrom Γ₀ Δ A
    change DefeqNoRec E₀ I (Ctx.insert Γ₀ A Δ)
      (.recr (.there η₀) (.inl s₀) ls₀ v (fun p => (ps p).wkFrom cut) (fun t => (ms t).wkFrom cut)
        (fun t c => (mins t c).wkFrom cut) (fun i => (hi.elim i : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n').wkFrom cut) (maj.wkFrom cut))
      (.recr (.there η₀) (.inl s₀) ls₀ v (fun p => (ps p).wkFrom cut) (fun t => (ms t).wkFrom cut)
        (fun t c => (mins t c).wkFrom cut) (fun i => (hi.elim i : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n').wkFrom cut) (maj.wkFrom cut))
      (T.wkFrom cut) at hrec'
    rw [hhi] at hrec'
    have hT' := hT.wkFrom Γ₀ Δ A
    rw [Expr.wkFrom_sort] at hT'
    have hmin' : (mins (.inl s₀) c₀).wkFrom cut =
        Ctx.lam
          (match fieldIdx with
           | .inl f => CtorSig.caseOrdinary _ f
           | .inr r => CtorSig.caseRecursive _ r)
          (((E₀.snoc (.inductive I)).get (.there η₀)).block.caseTele (.there η₀) ls₀
            (fun p => (ps p).wkFrom cut) (fun t => (ms t).wkFrom cut) s₀ c₀) := by
      rw [hmin, Expr.wkFrom_eq_subst, Ctx.lam_subst₃, Inductive.caseTele_subst]
      have hps' : (fun p => (ps p).subst (Subst.wkFrom cut)) = fun p => (ps p).wkFrom cut := by
        funext p; exact (Expr.wkFrom_eq_subst cut (ps p)).symm
      have hms' : (fun t => (ms t).subst (Subst.wkFrom cut)) = fun t => (ms t).wkFrom cut := by
        funext t; exact (Expr.wkFrom_eq_subst cut (ms t)).symm
      rw [hps', hms']
      cases fieldIdx with
      | inl f => exact congrArg (Ctx.lam · _) ((ι₀.ctors s₀ c₀).caseOrdinary_subst (Subst.wkFrom cut) f)
      | inr r => exact congrArg (Ctx.lam · _) ((ι₀.ctors s₀ c₀).caseRecursive_subst (Subst.wkFrom cut) r)
    change Expr.SelfUniformNoRec E₀ I _ _
      (.recr (.there η₀) (.inl s₀) ls₀ v (fun p => (ps p).wkFrom cut) (fun t => (ms t).wkFrom cut)
        (fun t c => (mins t c).wkFrom cut) (fun i => (hi.elim i : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n').wkFrom cut) (maj.wkFrom cut))
    rw [hhi]
    exact .proj_there η₀ s₀ c₀ hc₀ hi ls₀ v (fun p => (ps p).wkFrom cut) (fun t => (ms t).wkFrom cut)
      (fun t c => (mins t c).wkFrom cut) (maj.wkFrom cut) (T.wkFrom cut) fieldIdx
      hlv hmaj' hrec' hT' hmin' (ihmaj hcut hcutn Γ₀ Δ A rfl)

theorem Expr.SelfUniformNoRec.wk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {n : Nat} {hn : ι.nparams ≤ n}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    (A : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
    {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (h : e.SelfUniformNoRec E₀ I hn Γ) :
    e.wk.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc A) :=
  h.wkFrom hn le_rfl Γ .nil A

/-! ## Telescope prefix (`Ctx.take`) -/

/-- First `k` binders of a telescope `Δ` of length `d` (`k ≤ d`). -/
def Ctx.take {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d)) :
    (k : Nat) → (hk : k ≤ d) → Ctx ζ ℓ a (a + k)
  | 0, _ => .nil
  | k + 1, hk => (Ctx.take Δ k (by omega)).snoc (Δ.proj ⟨k, hk⟩)

@[simp] theorem Ctx.take_zero {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d)) (hk : 0 ≤ d) :
    Δ.take 0 hk = .nil := rfl

@[simp] theorem Ctx.take_succ {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    (k : Nat) (hk : k + 1 ≤ d) :
    Δ.take (k + 1) hk = (Δ.take k (by omega)).snoc (Δ.proj ⟨k, hk⟩) := rfl

theorem Ctx.take_proj {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    {k : Nat} (hk : k ≤ d) (j : Fin k) :
    (Δ.take k hk).proj j = Δ.proj (j.castLE hk) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.lastCases with
    | last => exact Ctx.proj_last _ _
    | cast j => exact (Ctx.proj_castSucc _ _ j).trans (ih (by omega) j)

private theorem Ctx.take_snoc_le {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    (t : Expr ζ ℓ (a + d)) (k : Nat) (hk : k ≤ d) :
    Ctx.take (d := d + 1) (Δ.snoc t) k (Nat.le_trans hk (Nat.le_succ d)) =
      Ctx.take (d := d) Δ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Ctx.take (d := d + 1) (Δ.snoc t) k _).snoc
        (Ctx.proj (k := d + 1) ⟨k, by omega⟩ (Δ.snoc t)) =
      (Ctx.take (d := d) Δ k _).snoc (Ctx.proj (k := d) ⟨k, hk⟩ Δ)
    rw [ih (by omega)]
    exact congrArg (Tele.snoc _) (Ctx.proj_castSucc Δ t ⟨k, hk⟩)

theorem Ctx.take_full {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d)) :
    Δ.take d le_rfl = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc d Δ' t ih =>
    change (Ctx.take (d := d + 1) (Δ'.snoc t) d (Nat.le_succ d)).snoc
      (Ctx.proj (Fin.last d) (Δ'.snoc t)) = Δ'.snoc t
    rw [Ctx.take_snoc_le Δ' t d le_rfl, ih, Ctx.proj_last]

theorem Ctx.take_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ a d : Nat} (Δ : Ctx ζ₁ ℓ a (a + d))
    (k : Nat) (hk : k ≤ d) :
    (Δ.take k hk).map pre = (Δ.map pre).take k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Δ.take k (by omega)).map pre).snoc ((Δ.proj ⟨k, hk⟩).map pre) =
      ((Δ.map pre).take k (by omega)).snoc ((Δ.map pre).proj ⟨k, hk⟩)
    rw [ih (by omega), Ctx.map_proj]

theorem Ctx.take_instL {ζ : Sigs} {ℓ ℓ' a d : Nat} (ls : Param ℓ → Level ℓ')
    (Δ : Ctx ζ ℓ a (a + d)) (k : Nat) (hk : k ≤ d) :
    (Δ.take k hk){ls} = (Δ{ls}).take k hk := by
  have hproj : ∀ {m : Nat} (Θ : Ctx ζ ℓ a (a + m)) (j : Fin m),
      (Θ.proj j){ls} = (Θ{ls}).proj j := by
    intro m Θ j
    induction Θ using Tele.addInduction with
    | nil => exact j.elim0
    | snoc m Θ' t ihm =>
      cases j using Fin.lastCases with
      | last => rw [Ctx.proj_last]; exact (Ctx.proj_last (Θ'{ls}) (t{ls})).symm
      | cast j =>
        rw [Ctx.proj_castSucc, ihm j]
        exact (Ctx.proj_castSucc (Θ'{ls}) (t{ls}) j).symm
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Δ.take k (by omega)){ls}).snoc ((Δ.proj ⟨k, hk⟩){ls}) =
      ((Δ{ls}).take k (by omega)).snoc ((Δ{ls}).proj ⟨k, hk⟩)
    rw [ih (by omega), hproj]

theorem TeleWFR.take {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ a d : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + d)}
    (hΔ : TeleWFR E K P Γ Δ) (k : Nat) (hk : k ≤ d) :
    TeleWFR E K P Γ (Δ.take k hk) := by
  induction Δ using Tele.addInduction with
  | nil =>
    obtain rfl : k = 0 := by omega
    exact .nil
  | snoc d Δ' t ih =>
    by_cases hkd : k = d + 1
    · subst hkd
      rw [Ctx.take_full]
      exact hΔ
    · have hle : k ≤ d := by omega
      rw [Ctx.take_snoc_le Δ' t k hle]
      have .snoc hΔ' _ := hΔ
      exact ih hΔ' hle

/-! ## Calculus nested-inductive admission (`Inductive.NestedSupported`) -/

section NestedSupportedDefs

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

/-- A container state in the closed positive presentation graph of a nested inductive block `I`. -/
structure NestedState (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) where
  sig : IndSig
  head : Head ζ₀ (.inductive sig)
  sort : Fin sig.nsorts
  levels : Fin sig.nlevels → Level ι.nlevels
  params : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams

/-- Container state corresponding to auxiliary sort `a` of `I`. -/
def NestedState.ofAux (I : Inductive ζ₀ ι) (a : Fin ι.nnested) : NestedState E₀ I where
  sig := (I.auxSorts a).containerSig
  head := (I.auxSorts a).head
  sort := (I.auxSorts a).sort
  levels := (I.auxSorts a).levels
  params := (I.auxSorts a).params

/-- Substitute `st`'s levels and parameters (lifted over `k` local variables) into an expression
from `E₀` in scope `st.sig.nparams + k`. -/
def NestedState.substParams (st : NestedState E₀ I) {k : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN st.params k)

/-- Substitute `st`'s levels and parameters lifted over `k₁` then `k₂` local variables. -/
def NestedState.substParams₂ (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN (Subst.liftN st.params k₁) k₂)

/-- Substitute `st`'s levels and parameters lifted over `k₁`, `k₂`, then `k₃` local variables. -/
def NestedState.substParams₃ (st : NestedState E₀ I) {k₁ k₂ k₃ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂ + k₃)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂ + k₃) :=
  (e.map (.step .refl)){st.levels}.subst
    (Subst.liftN (Subst.liftN (Subst.liftN st.params k₁) k₂) k₃)

/-- Substitute `st`'s levels and parameters (lifted over `k₁` local variables) into a telescope
of length `k₂` from `E₀`. -/
def NestedState.substTele₂ (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁) (st.sig.nparams + k₁ + k₂)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁) (ι.nparams + k₁ + k₂) :=
  Ctx.substN (Subst.liftN st.params k₁) k₂ ((Δ.map (.step .refl)){st.levels})

/-- Substitute `st`'s levels and parameters (lifted over `k₁` then `k₂` local variables) into a
telescope of length `k₃` from `E₀`. -/
def NestedState.substTele₃ (st : NestedState E₀ I) {k₁ k₂ k₃ : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂) (st.sig.nparams + k₁ + k₂ + k₃)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂) (ι.nparams + k₁ + k₂ + k₃) :=
  Ctx.substN (Subst.liftN (Subst.liftN st.params k₁) k₂) k₃ ((Δ.map (.step .refl)){st.levels})

/-- The family of container states induced by a state `st` across all its primary and auxiliary
sorts `t : st.sig.SortIdx`. -/
def NestedState.fam (st : NestedState E₀ I) (t : st.sig.SortIdx) : NestedState E₀ I :=
  match t with
  | .inl s₁ => ⟨st.sig, st.head, s₁, st.levels, st.params⟩
  | .inr a₁ =>
      let I_st := (E₀.get st.head).block
      let aux₁ := I_st.auxSorts a₁
      ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
        fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩

theorem NestedState.fam_nindices (st : NestedState E₀ I) (t : st.sig.SortIdx) :
    (st.fam t).sig.nindices (st.fam t).sort = st.sig.allNindices t := by
  cases t with
  | inl s₁ => rfl
  | inr a₁ => exact ((E₀.get st.head).block.auxSorts a₁).nindices_eq

/-- Full field context (outer params + instantiated auxiliary constructor ordinary & recursive
fields) for auxiliary sort `a₁` and constructor `c₁` of state `st₀`, in `E₀.snoc (.inductive I)`. -/
def NestedState.auxFieldCtx (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested)
    (c₁ : Fin (st₀.sig.auxNctors a₁)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0
      (ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN₂ st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
      (((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map (.step .refl)){st₀.levels})

/-- Ordinary-field context of constructor `c` of state `st` at prefix length `k`,
in `E₀.snoc (.inductive I)`. -/
def NestedState.ctorOrdCtx (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (k : Nat) (hk : k ≤ (st.sig.ctors st.sort c).nfields) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + k) :=
  let I_st := (E₀.get st.head).block
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN st.params k ((((I_st.ctors st.sort c).ordinaryTeleAux k hk).map (.step .refl)){st.levels})

/-- Variable-avoidance mask over `ι.nparams + k + extra` that forbids every earlier ordinary field
marked as a child by `isChild`. -/
def childAvoidMask {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k extra : Nat) (hk : k ≤ nOrd) : Fin (ι.nparams + k + extra) → Bool :=
  fun v =>
    if h1 : ι.nparams ≤ v.val then
      if h2 : v.val < ι.nparams + k then
        isChild ⟨v.val - ι.nparams, by omega⟩
      else false
    else false

/-- Every binder in telescope `Δ` avoids all child fields before `k`. -/
def TeleAvoidsChild {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k : Nat) (hk : k ≤ nOrd) {arity : Nat}
    (Δ : Ctx ζ₀ ι.nlevels (ι.nparams + k) (ι.nparams + k + arity)) : Prop :=
  ∀ j : Fin arity, (Δ.proj j).avoidsVar (childAvoidMask (ι := ι) isChild k j.val hk)

/-- Number of indices of a positive child target (either primary sort of `I` or state in `S`). -/
def NestedTarget.nindices {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Nat
  | .inl s' => ι.nindices s'
  | .inr k' => (S k').sig.nindices (S k').sort

/-- Whether a positive child target can have constructors (is live). -/
def NestedTarget.isLive {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Prop
  | .inl _ => True
  | .inr k' => 0 < (S k').sig.nctors (S k').sort

/-- Syntactic target sort expression of a positive child field in `E₀.snoc (.inductive I)`. -/
def NestedTarget.sortExpr {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (k arity : Nat) (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k + arity)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k + arity) :=
  match tgt with
  | .inl s' =>
      .ind .here s' Level.param (fun p => .var ⟨p.val, by omega⟩) (fun i => (is₀ i).map (.step .refl))
  | .inr k' =>
      .ind (.there (S k').head) (S k').sort (S k').levels
        (fun q => ((S k').params q).wkN k |>.wkN arity)
        (fun i => (is₀ i).map (.step .refl))

/-- Positive child ordinary field specification for field `f` of constructor `(st, c)`. -/
structure NestedPosField {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (isChild : Fin (st.sig.ctors st.sort c).nfields → Bool)
    (f : Fin (st.sig.ctors st.sort c).nfields) where
  arity : Nat
  tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity)
  teleAvoids : TeleAvoidsChild (ι := ι) isChild f.val (Nat.le_of_lt f.isLt) tele
  target : Sum (Fin ι.nsorts) (Fin nStates)
  indices : Fin (NestedTarget.nindices S target) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + arity)
  conv : TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
    (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
    (Ctx.pi (NestedTarget.sortExpr S f.val arity target indices)
      (tele.map (.step .refl)))
  teleSmall : NestedTarget.isLive S target →
    TeleWFNoRec E₀ I I.LevelOK (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
      (tele.map (.step .refl))

/-- Container states `st₁` and `st₂` share `(sig, head, sort, levels)` and have
`DefeqNoRec`-convertible parameters in `I.params.map (.step .refl)`. -/
def StateEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (st₁ st₂ : NestedState E₀ I) : Prop :=
  ∃ ps, st₁ = ⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps⟩ ∧
    ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps q) (st₂.params q)
      (((E₀.snoc (.inductive I)).get (.there st₂.head)).block.paramType st₂.levels st₂.params q)

namespace StateEqNoRec

theorem sig_eq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    st₁.sig = st₂.sig := by
  obtain ⟨_, rfl, _⟩ := h; rfl

theorem head_heq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    HEq st₁.head st₂.head := by
  obtain ⟨_, rfl, _⟩ := h; exact HEq.rfl

theorem sort_heq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    HEq st₁.sort st₂.sort := by
  obtain ⟨_, rfl, _⟩ := h; exact HEq.rfl

theorem levels_heq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    HEq st₁.levels st₂.levels := by
  obtain ⟨_, rfl, _⟩ := h; exact HEq.rfl

theorem nindices_eq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    st₁.sig.nindices st₁.sort = st₂.sig.nindices st₂.sort := by
  obtain ⟨_, rfl, _⟩ := h; rfl

theorem nctors_eq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂) :
    st₁.sig.nctors st₁.sort = st₂.sig.nctors st₂.sort := by
  obtain ⟨_, rfl, _⟩ := h; rfl

theorem nfields_eq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    (c : Fin (st₁.sig.nctors st₁.sort)) :
    (st₁.sig.ctors st₁.sort c).nfields =
      (st₂.sig.ctors st₂.sort (c.cast h.nctors_eq)).nfields := by
  obtain ⟨_, rfl, _⟩ := h; rfl

theorem nrecFields_eq {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    (c : Fin (st₁.sig.nctors st₁.sort)) :
    (st₁.sig.ctors st₁.sort c).nrecFields =
      (st₂.sig.ctors st₂.sort (c.cast h.nctors_eq)).nrecFields := by
  obtain ⟨_, rfl, _⟩ := h; rfl

theorem of_eq {st₁ st₂ : NestedState E₀ I} (heq : st₁ = st₂)
    (hpt : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (st₂.params q) (st₂.params q)
      (((E₀.snoc (.inductive I)).get (.there st₂.head)).block.paramType st₂.levels st₂.params q)) :
    StateEqNoRec E₀ I st₁ st₂ :=
  ⟨st₂.params, heq, hpt⟩

end StateEqNoRec

private theorem inductiveWF_there_noRec (hE₀ : EnvWF E₀) {sig : IndSig}
    (head : Head ζ₀ (.inductive sig)) :
    InductiveWF (E₀.snoc (.inductive I)) (.there head) .noRec :=
  (hE₀.inductiveWF head).map (.step (sig := .inductive ι) .refl)
    (fun _ _ _ => trivial) HeadRuleSet.noRec_quotRegular

private theorem paramSubstEq_of_hps {sig : IndSig} (head : Head ζ₀ (.inductive sig))
    (ls : Fin sig.nlevels → Level ι.nlevels)
    {ps₁ ps₂ : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps₁ q) (ps₂ q)
      (((E₀.snoc (.inductive I)).get (.there head)).block.paramType ls ps₂ q)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls})
      (I.params.map (.step .refl)) ps₂ ps₁ :=
  Inductive.paramSubstEq (fun q => (hps q).symm)

private theorem paramSubstEq_symm (hE₀ : EnvWF E₀) {sig : IndSig}
    (head : Head ζ₀ (.inductive sig)) (ls : Fin sig.nlevels → Level ι.nlevels)
    {ps₁ ps₂ : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps₁ q) (ps₂ q)
      (((E₀.snoc (.inductive I)).get (.there head)).block.paramType ls ps₂ q)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls})
      (I.params.map (.step .refl)) ps₁ ps₂ :=
  (paramSubstEq_of_hps head ls hps).symm HeadRuleSet.noRec_quotRegular
    ((inductiveWF_there_noRec (I := I) hE₀ head).paramClosedWF ls)

private theorem step_mapsTo_noRec :
    HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs .all .noRec := by
  intro sig η k _
  change HeadRuleSet.noRec.allow (.there η) k
  trivial

private theorem get_there_block {sig : IndSig} (head : Head ζ₀ (.inductive sig)) :
    ((E₀.snoc (.inductive I)).get (.there head)).block =
      (E₀.get head).block.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
  have h1 := Env.get_map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) head
  have h2 : head.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs = .there head := rfl
  rw [h2] at h1
  rw [h1, Entry.block_map]
  rfl

theorem StateEqNoRec.symm (hE₀ : EnvWF E₀) {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) :
    StateEqNoRec E₀ I st₂ st₁ := by
  obtain ⟨ps₁, rfl, hps⟩ := h
  refine ⟨st₂.params, rfl, fun q => ?_⟩
  have hsym := paramSubstEq_symm (I := I) hE₀ st₂.head st₂.levels hps
  have hq := hsym q
  have hget : ((((E₀.snoc (.inductive I)).get (.there st₂.head)).block.params{st₂.levels}).get q).subst ps₁ =
      (((E₀.snoc (.inductive I)).get (.there st₂.head)).block.paramType st₂.levels ps₁ q) := by
    rw [Ctx.get_subst _ _ q q.val q.isLt rfl, ← Ctx.entry_instL]
    rfl
  rw [hget] at hq
  exact hq.symm

theorem StateEqNoRec.trans (hE₀ : EnvWF E₀) {st₁ st₂ st₃ : NestedState E₀ I}
    (h₁ : StateEqNoRec E₀ I st₁ st₂) (h₂ : StateEqNoRec E₀ I st₂ st₃) :
    StateEqNoRec E₀ I st₁ st₃ := by
  obtain ⟨ps₂, rfl, hps₂⟩ := h₂
  obtain ⟨ps₁, rfl, hps₁⟩ := h₁
  refine ⟨ps₁, rfl, fun q => ?_⟩
  have hB := inductiveWF_there_noRec (I := I) hE₀ st₃.head
  have h1 := paramSubstEq_of_hps st₃.head st₃.levels hps₁
  have h2 := paramSubstEq_of_hps st₃.head st₃.levels hps₂
  have htr := h2.trans HeadRuleSet.noRec_quotRegular (hB.paramClosedWF st₃.levels) h1
  have hq := htr q
  have hget : ((((E₀.snoc (.inductive I)).get (.there st₃.head)).block.params{st₃.levels}).get q).subst st₃.params =
      (((E₀.snoc (.inductive I)).get (.there st₃.head)).block.paramType st₃.levels st₃.params q) := by
    rw [Ctx.get_subst _ _ q q.val q.isLt rfl, ← Ctx.entry_instL]
    rfl
  rw [hget] at hq
  exact hq.symm

theorem StateEqNoRec.fam (hE₀ : EnvWF E₀) {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (t : st₂.sig.SortIdx) :
    StateEqNoRec E₀ I (st₁.fam (h.sig_eq ▸ t)) (st₂.fam t) := by
  obtain ⟨ps₁, rfl, hps⟩ := h
  cases t with
  | inl s₁ => exact ⟨ps₁, rfl, hps⟩
  | inr a₁ =>
    have hB := inductiveWF_there_noRec (I := I) hE₀ st₂.head
    have hblk := get_there_block (E₀ := E₀) (I := I) st₂.head
    refine ⟨_, rfl, fun q => ?_⟩
    have hcongr_gen : ∀ (B₂ : Inductive (ζ₀.snoc (.inductive ι)) st₂.sig)
        (_hBeq : B₂ = (E₀.get st₂.head).block.map (Sigs.Prefix.step (sig := .inductive ι) .refl)),
        (∀ r, DefeqNoRec E₀ I (I.params.map (.step .refl))
          (B₂.auxParams (.there st₂.head) a₁ st₂.levels ps₁ r)
          (B₂.auxParams (.there st₂.head) a₁ st₂.levels st₂.params r)
          (((E₀.snoc (.inductive I)).get (B₂.auxSorts a₁).head).block.paramType
            (B₂.auxLevels a₁ st₂.levels)
            (B₂.auxParams (.there st₂.head) a₁ st₂.levels st₂.params) r)) →
        DefeqNoRec E₀ I (I.params.map (.step .refl))
          ((((((E₀.get st₂.head).block.auxSorts a₁).params q).instSelf st₂.head).map (.step .refl)){st₂.levels}.subst ps₁)
          ((((((E₀.get st₂.head).block.auxSorts a₁).params q).instSelf st₂.head).map (.step .refl)){st₂.levels}.subst st₂.params)
          (((E₀.snoc (.inductive I)).get (.there ((E₀.get st₂.head).block.auxSorts a₁).head)).block.paramType
            ((E₀.get st₂.head).block.auxLevels a₁ st₂.levels)
            (fun r => (((((E₀.get st₂.head).block.auxSorts a₁).params r).instSelf st₂.head).map (.step .refl)){st₂.levels}.subst st₂.params) q) := by
      rintro _ rfl hc
      have hq := hc q
      have hpar (ps : Fin st₂.sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams) :
          ((E₀.get st₂.head).block.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxParams
            (.there st₂.head) a₁ st₂.levels ps =
            fun r => (((((E₀.get st₂.head).block.auxSorts a₁).params r).instSelf st₂.head).map (.step .refl)){st₂.levels}.subst ps := by
        funext r
        unfold Inductive.auxParams
        simp only [Inductive.map, AuxSort.map]
        have hm : Expr.instSelf st₂.head.there
            (Expr.mapHead (Sigs.Prefix.refl.step.toHeadRen.liftSelf (Sig.inductive st₂.sig))
              (((E₀.get st₂.head).block.auxSorts a₁).params r)) =
            Expr.map Sigs.Prefix.refl.step
              (Expr.instSelf st₂.head (((E₀.get st₂.head).block.auxSorts a₁).params r)) :=
          (Expr.map_instSelf (Sigs.Prefix.step (sig := .inductive ι) .refl) st₂.head _).symm
        rw [hm]
      rw [hpar ps₁, hpar st₂.params] at hq
      exact hq
    exact hcongr_gen _ hblk (fun r => (hB.auxParams_congr a₁ (ls := st₂.levels) r (fun p => (hps p).symm)).symm)

/-- Substituting `DefeqNoRec`-equal container parameters (lifted over a well-formed predecessor
telescope `Δ`) into a predecessor `Defeq` judgment yields `DefeqNoRec`-equal results. -/
theorem defeqNoRec_subst_congr (hE₀ : EnvWF E₀)
    {sig : IndSig} (head : Head ζ₀ (.inductive sig))
    (ls : Fin sig.nlevels → Level ι.nlevels)
    {ps₁ ps₂ : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps₁ q) (ps₂ q)
      (((E₀.snoc (.inductive I)).get (.there head)).block.paramType ls ps₂ q))
    {k : Nat} {Δ : Ctx ζ₀ sig.nlevels sig.nparams (sig.nparams + k)}
    (hΔ : TeleWF E₀ (fun _ => True) (E₀.get head).block.params Δ)
    {e₁ e₂ t : Expr ζ₀ sig.nlevels (sig.nparams + k)}
    (he : E₀[(E₀.get head).block.params ++ Δ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I
      (I.params.map (.step (sig := .inductive ι) .refl) ++ Ctx.substN ps₁ k ((Δ.map (.step .refl)){ls}))
      ((e₁.map (.step .refl)){ls}.subst (Subst.liftN ps₁ k))
      ((e₂.map (.step .refl)){ls}.subst (Subst.liftN ps₂ k))
      ((t.map (.step .refl)){ls}.subst (Subst.liftN ps₁ k)) := by
  have hB := inductiveWF_there_noRec (I := I) hE₀ head
  have hblk := get_there_block (E₀ := E₀) (I := I) head
  have hΔ' : TeleWFNoRec E₀ I (fun _ => True)
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls})
      ((Δ.map (.step .refl)){ls}) := by
    have h1 := TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl)
      step_mapsTo_noRec hΔ
    have h2 : TeleWFNoRec E₀ I (fun _ => True)
        (((E₀.snoc (.inductive I)).get (.there head)).block.params)
        (Δ.map (.step .refl)) := by
      rw [hblk]; exact h1
    exact h2.instLevel ls (fun _ => trivial)
  have hΓ₁ : CtxWFR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls} ++
        (Δ.map (.step (sig := .inductive ι) .refl)){ls}) :=
    hΔ'.appendCtxWF (hB.paramClosedWF ls)
  have hσ := (paramSubstEq_symm (I := I) hE₀ head ls hps).liftN hΔ'
  have he' : DefeqNoRec E₀ I
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls} ++
        (Δ.map (.step (sig := .inductive ι) .refl)){ls})
      ((e₁.map (.step .refl)){ls}) ((e₂.map (.step .refl)){ls}) ((t.map (.step .refl)){ls}) := by
    have h1 := DefeqR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl)
      step_mapsTo_noRec he
    have h2 := h1.instLevel ls
    rw [hblk]
    simpa [Inductive.map, Ctx.map_append, Ctx.instL_append, Env.Prefix.sigs] using h2
  exact DefeqR.substitution_congr HeadRuleSet.noRec_quotRegular hΓ₁ hσ he'

/-- Substituting `DefeqNoRec`-equal container parameters (lifted over a well-formed predecessor
telescope `Δ`) into a predecessor `TypeEq` judgment yields `TypeEqNoRec`-equal types. -/
theorem typeEqNoRec_subst_congr (hE₀ : EnvWF E₀)
    {sig : IndSig} (head : Head ζ₀ (.inductive sig))
    (ls : Fin sig.nlevels → Level ι.nlevels)
    {ps₁ ps₂ : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps₁ q) (ps₂ q)
      (((E₀.snoc (.inductive I)).get (.there head)).block.paramType ls ps₂ q))
    {k : Nat} {Δ : Ctx ζ₀ sig.nlevels sig.nparams (sig.nparams + k)}
    (hΔ : TeleWF E₀ (fun _ => True) (E₀.get head).block.params Δ)
    {t₁ t₂ : Expr ζ₀ sig.nlevels (sig.nparams + k)}
    (ht : E₀[(E₀.get head).block.params ++ Δ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec E₀ I
      (I.params.map (.step (sig := .inductive ι) .refl) ++ Ctx.substN ps₁ k ((Δ.map (.step .refl)){ls}))
      ((t₁.map (.step .refl)){ls}.subst (Subst.liftN ps₁ k))
      ((t₂.map (.step .refl)){ls}.subst (Subst.liftN ps₂ k)) := by
  have hB := inductiveWF_there_noRec (I := I) hE₀ head
  have hblk := get_there_block (E₀ := E₀) (I := I) head
  have hΔ' : TeleWFNoRec E₀ I (fun _ => True)
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls})
      ((Δ.map (.step .refl)){ls}) := by
    have h1 := TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl)
      step_mapsTo_noRec hΔ
    have h2 : TeleWFNoRec E₀ I (fun _ => True)
        (((E₀.snoc (.inductive I)).get (.there head)).block.params)
        (Δ.map (.step .refl)) := by
      rw [hblk]; exact h1
    exact h2.instLevel ls (fun _ => trivial)
  have hΓ₁ : CtxWFR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls} ++
        (Δ.map (.step (sig := .inductive ι) .refl)){ls}) :=
    hΔ'.appendCtxWF (hB.paramClosedWF ls)
  have hσ := (paramSubstEq_symm (I := I) hE₀ head ls hps).liftN hΔ'
  have ht' : TypeEqNoRec E₀ I
      ((((E₀.snoc (.inductive I)).get (.there head)).block.params){ls} ++
        (Δ.map (.step (sig := .inductive ι) .refl)){ls})
      ((t₁.map (.step .refl)){ls}) ((t₂.map (.step .refl)){ls}) := by
    have h1 := TypeEqR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl)
      step_mapsTo_noRec ht
    have h2 := h1.instLevel ls
    rw [hblk]
    simpa [Inductive.map, Ctx.map_append, Ctx.instL_append, Env.Prefix.sigs] using h2
  exact TypeEqR.substitution_congr HeadRuleSet.noRec_quotRegular hΓ₁ hσ ht'

/-- Target state matching a recursive field `r` of container constructor `(st, c)`. -/
def NestedRecTargetMatches {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (r : Fin (st.sig.ctors st.sort c).nrecFields) (k' : Fin nStates) : Prop :=
  StateEqNoRec E₀ I (S k') (st.fam ((st.sig.ctors st.sort c).recursiveTarget r))

/-- Positive-presentation certificate for one constructor `c` of container state `st`. -/
structure NestedCtorValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort)) where
  isChild : Fin (st.sig.ctors st.sort c).nfields → Bool
  ordNonChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = false →
    ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val),
      TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
        (ty₀.map (.step .refl)) ∧
      ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt))
  ordChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = true →
    NestedPosField (E₀ := E₀) (I := I) S st c isChild f
  targetNoHere : ∀ i : Fin (st.sig.nindices st.sort),
    ∃ (ti₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields))
      (T : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields)),
      DefeqNoRec E₀ I
        (st.ctorOrdCtx c (st.sig.ctors st.sort c).nfields le_rfl)
        (st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i))
        (ti₀.map (.step .refl))
        T
  recTeleNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)),
    ∃ b₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + j.val),
      TypeEqNoRec E₀ I
        (st.ctorOrdCtx c (st.sig.ctors st.sort c).nfields le_rfl ++
          st.substTele₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.take j.val (Nat.le_of_lt j.isLt)))
        (st.substParams₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.proj j))
        (b₀.map (.step .refl)) ∧
      b₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields j.val le_rfl)
  recIdxNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))),
    ∃ (r₀ : Expr ζ₀ ι.nlevels
          (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r))
      (T : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
          (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r)),
      DefeqNoRec E₀ I
        (st.ctorOrdCtx c (st.sig.ctors st.sort c).nfields le_rfl ++
          st.substTele₂ (((E₀.get st.head).block.ctors st.sort c).recursive r).tele)
        (st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices i).instSelf st.head))
        (r₀.map (.step .refl))
        T
  recTargetIdx : Fin (st.sig.ctors st.sort c).nrecFields → Fin nStates
  recTargetMatch : ∀ r, NestedRecTargetMatches S st c r (recTargetIdx r)

theorem NestedCtorValid.recTarget {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} {c : Fin (st.sig.nctors st.sort)}
    (h : NestedCtorValid S st c) (r : Fin (st.sig.ctors st.sort c).nrecFields) :
    ∃ k', NestedRecTargetMatches S st c r k' :=
  ⟨_, h.recTargetMatch r⟩

/-- Positive-presentation certificate for one container state `st` in `S`. -/
structure NestedStateValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  levelPos : 0 < st.sig.nctors st.sort →
    Level.succ .zero ≤ (E₀.get st.head).block.level{st.levels}
  levelLe : 0 < st.sig.nctors st.sort →
    (E₀.get st.head).block.level{st.levels} ≤ I.level
  ctors : ∀ c : Fin (st.sig.nctors st.sort), NestedCtorValid (E₀ := E₀) (I := I) S st c

/-- Calculus-level admission certificate for a genuinely nested inductive block `I` over `E₀`,
sufficient (together with `InductiveBlockWF E₀ I` and `ι.nnested ≠ 0`) to construct a
set-theoretic model via `Env.Model.addNestedInductive`.

Scope: requires `1 ≤ I.level` under every level valuation (`levelPos`), bounded ordinary fields
and primary recursive binder telescopes (`ordSmall`, `recSmall`), predecessor-scoped primary
recursive indices (`recIdxNoHere`), `SelfUniform` parameters on advertised auxiliary views
targeted by a primary recursive field (`primAuxParamsUniform`), and a finite closed positive
presentation graph covering every advertised auxiliary view with `1 ≤ L_st ≤ I.level` on
nonempty states. Nothing is claimed for nested blocks that can live at level zero (such as
`Prop` or `Sort u`). -/
structure Inductive.NestedSupported (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  levelPos : Level.succ .zero ≤ I.level
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  primAuxParamsUniform : ∀ s c r (a : Fin ι.nnested),
    (ι.ctors s c).recursiveTarget r = .inr a →
    ∀ q, ((I.auxSorts a).params q).SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl))
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (_ : ∀ k, NestedStateValid (E₀ := E₀) (I := I) S (S k)),
      ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)

/-! ## Generalization to blocks that can live at level zero (`Inductive.NestedSupported₀`) -/

/-- Apply a renaming `ρ : Ren m n` across a telescope of length `k`, lifting `ρ` under each binder. -/
def Ctx.renameN {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    {k : Nat} → Ctx ζ ℓ m (m + k) → Ctx ζ ℓ n (n + k)
  | 0, _ => .nil
  | k + 1, .snoc Δ t => .snoc (Ctx.renameN ρ Δ) (t.rename (ρ.liftN k))

/-- Renaming that fixes the first `base` variables, shifts the `d₁` variables above `base` to
start at `nF`, and adapts the binder count along `hd : d₁ = d₂`. -/
def wkInsertCastRen {base nF d₁ d₂ : Nat} (h : base ≤ nF) (hd : d₁ = d₂) :
    Ren (base + d₁) (nF + d₂) :=
  fun v => Fin.cast (by omega) (Ren.liftN (Fin.castLE h) d₁ v)

/-- Binder-by-binder `TypeEqNoRec` agreement between two telescopes `Δ₁` and `Δ₂`
over base context `Γ`. -/
def TeleEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n m : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m) : Prop :=
  Tele.Forall₂ (fun Δ₁' _ A B => TypeEqNoRec E₀ I (Γ ++ Δ₁') A B) Δ₁ Δ₂

/-- Index-by-index `DefeqNoRec` agreement (and typing when `is₁ = is₂`) between two index tuples
`is₁, is₂` against an index telescope `Δ_idx` instantiated at `ls_t` and `ps_t`. -/
def TeleIdxEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n ℓ₀ a m : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (Δ_idx : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m))
    (ls_t : Fin ℓ₀ → Level ℓ)
    (ps_t : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is₁ is₂ : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∀ i : Fin m,
    DefeqNoRec E₀ I Γ (is₁ i) (is₂ i)
      (((Δ_idx.proj i){ls_t}).subst (Fin.append ps_t fun prev => is₁ (prev.castLE i.isLt.le)))

/-- Index-by-index `DefeqNoRec` agreement (or typing when `is₁ = is₂`) for a `NestedTarget`
`tgt` (primary sort of `I` or state in `S`) in scope `n ≥ ι.nparams`. -/
def NestedTarget.IdxEqNoRec {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    {n : Nat} (hn : ι.nparams ≤ n)
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n)
    (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₁ is₂ : Fin (NestedTarget.nindices S tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) : Prop :=
  match tgt with
  | .inl s' =>
      TeleIdxEqNoRec E₀ I Γ ((I.indices s').map (.step .refl)) Level.param
        (fun p => .var ⟨p.val, by omega⟩) is₁ is₂
  | .inr k' =>
      let st' := S k'
      TeleIdxEqNoRec E₀ I Γ (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
        st'.levels (fun q => (st'.params q).rename (Fin.castLE hn)) is₁ is₂

/-- Positive-presentation certificate for one container state `st` in `S`, using the
pointwise-at-positive-valuations level pair `(M6)` and `I.LevelOK` on nonempty states
(vacuous when `I.level{ls} = 0`, and equivalent to `1 ≤ L_st{ls} ≤ I.level{ls}` when
`I.level{ls} ≥ 1`). -/
structure NestedStateValid₀ {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  levelRel : 0 < st.sig.nctors st.sort →
    I.level ≤ Level.imax I.level ((E₀.get st.head).block.level{st.levels})
  levelOk : 0 < st.sig.nctors st.sort →
    I.LevelOK ((E₀.get st.head).block.level{st.levels})
  ctors : ∀ c : Fin (st.sig.nctors st.sort), NestedCtorValid (E₀ := E₀) (I := I) S st c

/-- Convert a positive-level `NestedStateValid` into `NestedStateValid₀`. -/
def NestedStateValid.toNestedStateValid₀ {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} (h : NestedStateValid (E₀ := E₀) (I := I) S st) :
    NestedStateValid₀ (E₀ := E₀) (I := I) S st where
  paramsTyping := h.paramsTyping
  levelRel hne := by
    intro ν
    have hpos := h.levelPos hne ν
    rw [Level.eval_succ, Level.eval_zero] at hpos
    rw [Level.eval_imax]
    simp only [Nat.imax]
    split
    · omega
    · exact Nat.le_max_left _ _
  levelOk hne := by
    intro ν
    have hle := h.levelLe hne ν
    rw [Level.eval_imax]
    simp only [Nat.imax]
    split
    · omega
    · exact Nat.max_le.mpr ⟨hle, le_rfl⟩
  ctors := h.ctors

/-- An ordinary-child edge `(st, fd, k')` at a state `st` `StateEqNoRec`-equivalent to
`st₀.fam (.inr a₁)` is backed by an `(M8)` IH slot `f` of `st₀` at `(a₁, c₁)`, with matching
field position, target state (up to `StateEqNoRec`), arity, and `TeleEqNoRec` /
`NestedTarget.IdxEqNoRec` agreement between `pf` and `st₀`'s substituted `ihTele f` /
`ihIndices f`. -/
def NestedOrdEdgeBacked {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I) (fam : st₀.sig.SortIdx → Fin nStates)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    {st : NestedState E₀ I} (hSk : StateEqNoRec E₀ I st (st₀.fam (.inr a₁)))
    {isChild : Fin (st.sig.ctors st.sort
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm)).nfields → Bool}
    {fd : Fin (st.sig.ctors st.sort
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm)).nfields}
    (pf : NestedPosField (E₀ := E₀) (I := I) S st
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm) isChild fd)
    (k' : Fin nStates) (htgt : pf.target = .inr k') : Prop :=
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let nF := ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  ∃ (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs),
    ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = fd.val ∧
    k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f) ∧
    ∃ (harity : pf.arity = (st₀.sig.auxCtors a₁ c₁).ihArity f),
      let hbase : ι.nparams + fd.val ≤ nF := by
        have hlt := fd.isLt
        have hnf := hSk.nfields_eq ((c₁.cast aux₁.nctors_eq.symm).cast hSk.nctors_eq.symm)
        have hcast : (((c₁.cast aux₁.nctors_eq.symm).cast hSk.nctors_eq.symm).cast hSk.nctors_eq) =
            c₁.cast aux₁.nctors_eq.symm := by ext; rfl
        rw [hcast] at hnf
        have heq := (aux₁.ctorArity_eq c₁).1
        dsimp only [NestedState.fam, aux₁, B, nF] at hlt hnf heq ⊢
        omega
      let Δ_pf : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (by omega)
      let Δ_ih : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        st₀.substTele₃ ((ac₁.ihTele f).instSelf st₀.head)
      TeleEqNoRec E₀ I Γ_F Δ_pf Δ_ih ∧
      ∃ (hidxEq : (S k').sig.nindices (S k').sort =
          st₀.sig.allNindices ((st₀.sig.auxCtors a₁ c₁).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_pf) (.inr k')
          (fun i => ((pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)).rename
            (wkInsertCastRen hbase harity))
          (fun i => st₀.substParams₃ ((ac₁.ihIndices f (i.cast hidxEq)).instSelf st₀.head))

/-- A native recursive-field edge `(st₀.fam (.inr a₁), r, k')` is backed by an `(M8)` IH slot `f`
of `st₀` at `(a₁, c₁)`, with matching field position, target state (`k' = fam (ihTarget f)`), arity,
and `TeleEqNoRec` / `NestedTarget.IdxEqNoRec` agreement between `r` (instantiated at
`st₀.fam (.inr a₁)`) and `st₀`'s substituted `ihTele f` / `ihIndices f`. -/
def NestedRecEdgeBacked {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I) (fam : st₀.sig.SortIdx → Fin nStates)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (k' : Fin nStates) : Prop :=
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let st := st₀.fam (.inr a₁)
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd := (st.sig.ctors st.sort c').nfields
  let nF := ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
  ∃ (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs),
    ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r.val ∧
    k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f) ∧
    ∃ (harity : (st.sig.ctors st.sort c').recursiveArity r = (st₀.sig.auxCtors a₁ c₁).ihArity f),
      let hbase : ι.nparams + nOrd ≤ nF := by
        have heq := (aux₁.ctorArity_eq c₁).1
        dsimp only [nOrd, st, c', aux₁, B, nF, NestedState.fam] at heq ⊢
        omega
      let Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (by omega)
      let Δ_ih : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        st₀.substTele₃ ((ac₁.ihTele f).instSelf st₀.head)
      TeleEqNoRec E₀ I Γ_F Δ_r Δ_ih ∧
      ∃ (hidxEqR : (S k').sig.nindices (S k').sort =
          st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r))
        (hidxEqI : (S k').sig.nindices (S k').sort =
          st₀.sig.allNindices ((st₀.sig.auxCtors a₁ c₁).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_r) (.inr k')
          (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxEqR)).instSelf st.head)).rename
            (wkInsertCastRen hbase harity))
          (fun i => st₀.substParams₃ ((ac₁.ihIndices f (i.cast hidxEqI)).instSelf st₀.head))

/-- `(M8)` IH slot `f` of advertised auxiliary constructor `(a, c)` of the new block `I`
corresponds to either an ordinary child field (`NestedPosField`) of `S (auxIdx a)` or a native
recursive field of `NestedState.ofAux I a`, with matching target, arity, and `TeleEqNoRec` /
`NestedTarget.IdxEqNoRec` agreement. -/
def NestedIhChild {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs) : Prop :=
  let aux := I.auxSorts a
  let st := NestedState.ofAux (E₀ := E₀) I a
  let st_k := S (auxIdx a)
  let c' := c.cast aux.nctors_eq.symm
  let c_k : Fin (st_k.sig.nctors st_k.sort) := c'.cast (haux a).nctors_eq.symm
  let hc := (hvalid (auxIdx a)).ctors c_k
  let ac := aux.ctors c
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
  let pos := (ι.auxCtors a c).ihFieldPos f
  let tgt : Sum (Fin ι.nsorts) (Fin nStates) :=
    match (ι.auxCtors a c).ihTarget f with
    | .inl s' => .inl s'
    | .inr a' => .inr (auxIdx a')
  if hpos : pos.val < (ι.auxCtors a c).ctorNfields then
    let fd : Fin (st_k.sig.ctors st_k.sort c_k).nfields :=
      ⟨pos.val, by
        have hnf := (haux a).nfields_eq c_k
        have hcast : c_k.cast (haux a).nctors_eq = c' := by ext; rfl
        rw [hcast] at hnf
        have heq := (aux.ctorArity_eq c).1
        rw [hnf]
        change pos.val < (aux.containerSig.ctors aux.sort c').nfields
        dsimp only [c']
        omega⟩
    ∃ (his : hc.isChild fd = true),
      let pf := hc.ordChild fd his
      pf.target = tgt ∧
      ∃ (harity : pf.arity = (ι.auxCtors a c).ihArity f),
        let hbase : ι.nparams + fd.val ≤ nF := by dsimp only [fd, nF]; omega
        let Δ_pf : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
          (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (by omega)
        TeleEqNoRec E₀ I Γ_F Δ_pf (ac.ihTele f) ∧
        ∃ (hidxPf : NestedTarget.nindices S tgt = NestedTarget.nindices S pf.target)
          (hidxIh : NestedTarget.nindices S tgt = ι.allNindices ((ι.auxCtors a c).ihTarget f)),
          NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_pf) tgt
            (fun i => ((pf.indices (i.cast hidxPf)).map (.step .refl)).rename
              (wkInsertCastRen hbase harity))
            (fun i => ac.ihIndices f (i.cast hidxIh))
  else
    let r : Fin (st.sig.ctors st.sort c').nrecFields :=
      ⟨pos.val - (ι.auxCtors a c).ctorNfields, by
        have hlt := pos.isLt
        have heq := (aux.ctorArity_eq c).2
        dsimp only [st, c', aux, NestedState.ofAux] at heq ⊢
        omega⟩
    let rfd := ((E₀.get st.head).block.ctors st.sort c').recursive r
    (∃ a' : Fin ι.nnested,
      (ι.auxCtors a c).ihTarget f = .inr a' ∧
      hc.recTargetIdx (r.cast ((haux a).nrecFields_eq c_k).symm) = auxIdx a') ∧
    ∃ (harity : (st.sig.ctors st.sort c').recursiveArity r = (ι.auxCtors a c).ihArity f),
      let hbase : ι.nparams + (st.sig.ctors st.sort c').nfields ≤ nF := by
        have heq := (aux.ctorArity_eq c).1
        dsimp only [st, c', aux, nF, NestedState.ofAux] at heq ⊢
        omega
      let Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (by omega)
      TeleEqNoRec E₀ I Γ_F Δ_r (ac.ihTele f) ∧
      ∃ (hidxR : NestedTarget.nindices S tgt =
            st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r))
        (hidxIh : NestedTarget.nindices S tgt = ι.allNindices ((ι.auxCtors a c).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_r) tgt
          (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxR)).instSelf st.head)).rename
            (wkInsertCastRen hbase harity))
          (fun i => ac.ihIndices f (i.cast hidxIh))

/-- Rank condition at one container state `k₀` for a family map `famIdx` and ranking function `rank`. -/
def NestedRankAt {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates) (rank : Fin nStates → Nat)
    (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t)) (k₀ : Fin nStates) : Prop :=
  (∀ (s₁ : Fin (S k₀).sig.nsorts) (c : Fin ((S k₀).sig.nctors s₁)),
     let k := famIdx k₀ (.inl s₁)
     let hSk := hstate k₀ (.inl s₁)
     let c_k : Fin ((S k).sig.nctors (S k).sort) := c.cast hSk.nctors_eq.symm
     let hc := (hvalid k).ctors c_k
     (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
        hc.recTargetIdx r_k =
          famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget (r_k.cast (hSk.nrecFields_eq c_k)))) ∧
     (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates),
        (hc.ordChild fd his).target = .inr k' → rank k' < rank k₀)) ∧
  (∀ (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁)),
     let k := famIdx k₀ (.inr a₁)
     let hSk := hstate k₀ (.inr a₁)
     let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
     let c' := c₁.cast aux₁.nctors_eq.symm
     let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
     let hc := (hvalid k).ctors c_k
     (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates)
        (htgt : (hc.ordChild fd his).target = .inr k'),
        NestedOrdEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ hSk (hc.ordChild fd his) k' htgt ∨
        rank k' < rank k₀) ∧
     (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
        NestedRecEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ (r_k.cast (hSk.nrecFields_eq c_k))
            (hc.recTargetIdx r_k) ∨
        rank (hc.recTargetIdx r_k) < rank k₀))

/-- Zero-level structural witnesses for a nested inductive block `I` over `E₀`,
required in `Inductive.NestedSupported₀` whenever `∃ ls, I.level{ls}.eval ![] = 0`. -/
structure NestedZeroGraph {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)) : Prop where
  /-- Every ordinary child targeting a state `.inr k'` has `DefeqNoRec`-typed indices. -/
  idxTyping : ∀ (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
      (fd : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (his : ((hvalid k).ctors c).isChild fd = true)
      (k' : Fin nStates)
      (htgt : (((hvalid k).ctors c).ordChild fd his).target = .inr k'),
      let pf := ((hvalid k).ctors c).ordChild fd his
      NestedTarget.IdxEqNoRec S (by omega)
        ((S k).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt) ++
          pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.inr k')
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
  /-- Family map and ranking function for strong induction on container instances: every unbacked edge
  strictly decreases `rank`. -/
  rank : ∃ (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates)
      (rank : Fin nStates → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t)),
    (∀ k₀, famIdx k₀ (.inl (S k₀).sort) = k₀) ∧
    ∀ k₀ : Fin nStates, NestedRankAt S hvalid famIdx rank hstate k₀
  /-- Every `(M8)` IH slot of the new block `I` matches a child or native recursive field
  of its auxiliary container state. -/
  ihChild : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
    NestedIhChild S auxIdx hvalid haux a c f

/-- Generalized calculus-level admission certificate for a genuinely nested inductive block `I`
over `E₀`, covering both positive-level and vanishing-level (`Prop`, `Sort u`, `imax`) blocks. -/
structure Inductive.NestedSupported₀ (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  primAuxParamsUniform : ∀ s c r (a : Fin ι.nnested),
    (ι.ctors s c).recursiveTarget r = .inr a →
    ∀ q, ((I.auxSorts a).params q).SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl))
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
      (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)),
      (∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) →
        NestedZeroGraph (E₀ := E₀) (I := I) S auxIdx hvalid haux

/-- Every positive-level `Inductive.NestedSupported` certificate yields `Inductive.NestedSupported₀`. -/
theorem Inductive.NestedSupported.toNestedSupported₀ (h : I.NestedSupported E₀) :
    I.NestedSupported₀ E₀ where
  ordSmall := h.ordSmall
  recSmall := h.recSmall
  recIdxNoHere := h.recIdxNoHere
  primAuxParamsUniform := h.primAuxParamsUniform
  graph := by
    obtain ⟨nStates, S, auxIdx, hvalid, haux⟩ := h.graph
    refine ⟨nStates, S, auxIdx, fun k => (hvalid k).toNestedStateValid₀, haux, fun ⟨ls, hzero⟩ => ?_⟩
    have hpos := h.levelPos (Level.eval ![] ∘ ls)
    rw [Level.eval_succ, Level.eval_zero] at hpos
    rw [Level.eval_inst] at hzero
    omega

/-- Pointwise container-level equality `L_st.eval ν = I.level.eval ν` unconditionally discharges
`NestedStateValid₀.levelRel` (`I.level ≤ imax I.level L_st`), even when `I.level` can vanish. -/
theorem levelRel_of_eval_eq {ℓ : Nat} {lI lSt : Level ℓ}
    (h : ∀ ν : Param ℓ → Nat, lSt.eval ν = lI.eval ν) :
    lI ≤ Level.imax lI lSt := by
  intro ν
  rw [Level.eval_imax, h ν]
  simp only [Nat.imax]
  split
  · rename_i hz; omega
  · exact Nat.le_max_left _ _

/-- Pointwise container-level equality `L_st.eval ν = I.level.eval ν` unconditionally discharges
`I.LevelOK lSt` (`imax lSt I.level ≤ I.level`), even when `I.level` can vanish. -/
theorem levelOk_of_eval_eq {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} {lSt : Level ι.nlevels}
    (h : ∀ ν : Param ι.nlevels → Nat, lSt.eval ν = I.level.eval ν) :
    I.LevelOK lSt := by
  intro ν
  rw [Level.eval_imax, h ν]
  simp only [Nat.imax]
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩

/-- Positive-level nested inductive admission yields `Inductive.NestedSupported₀` (the zero-level
branch is vacuous). -/
theorem nestedSupported₀_of_positive_states
    (hpos : Level.one ≤ I.level)
    (hord : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r,
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele)
    (hrecIdxNoHere : ∀ s c r i,
      ∃ e₀ : Expr ζ₀ ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
        ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hprimAuxUniform : ∀ s c r (a : Fin ι.nnested),
      (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q, ((I.auxSorts a).params q).SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl)))
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, Nonempty (NestedStateValid₀ (E₀ := E₀) (I := I) S (S k)))
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)) :
    I.NestedSupported₀ E₀ := by
  classical
  refine ⟨hord, hrecSmall, hrecIdxNoHere, hprimAuxUniform,
    nStates, S, auxIdx, fun k => (hvalid k).some, haux, fun ⟨ls, hzero⟩ => ?_⟩
  have h1 := hpos (Level.eval ![] ∘ ls)
  rw [Level.one, Level.eval_succ, Level.eval_zero] at h1
  rw [Level.eval_inst] at hzero
  omega

end NestedSupportedDefs

theorem Expr.instSelf_liftSelf_step {ζ₀ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (e : Expr (ζ₀.snoc sig₀) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀)).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := sig₀) (pre₀ := .refl) e
  have h1 : Head.map (Sigs.Prefix.refl (ζ := ζ₀.snoc sig₀)) (Head.here (sig := sig₀)) = .here := by
    change (Head.functor sig₀).map (𝟙 (ζ₀.snoc sig₀)) Head.here = Head.here
    exact (Head.functor sig₀).map_id_apply (ζ₀.snoc sig₀) Head.here
  have h2 : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply _ e
  simpa only [Sigs.Prefix.trans, h1, h2] using h

end Metalean
