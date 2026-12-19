/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure
public import Metalean.Typing.Env.Defs
import Metalean.Typing.Structure
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope
import Metalean.Typing.TypeEq
import Metalean.Typing.Map
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Unique

/-!
# Internal `PUnit` Seed and Generalized Derived Projections

Provides:
1. `PUnit`: an internal universe-polymorphic singleton inductive `PUnit.{u} : Sort u | unit : PUnit.{u}`,
   proved well-formed (`PUnit.wf`) and set-model supported (`PUnit.setSupported`). Used as the dummy
   motive/minor value for sibling primary sorts and auxiliary nested sorts in derived projections.
2. `Ctx.lam_apps_beta` and `Ctx.lam_congr_of_piEq`: iterated typed β-reduction and telescope
   extensionality for `Ctx.lam`.
3. `derivedProjTerm`: a unified derived projection via `Expr.recr` for any unindexed, single-constructor
   primary sort `(η, s, c)` — covering `IsStructure` (including `Wrapper.{u} : Sort u`), recursive
   owners, mutual owners, nested owners (`Tree | node : List Tree → Tree`), and Prop-masked owners
   (`Masked (P : Prop) : Prop | mk : Nat → P → Masked P`), guarded by `Inductive.RecAllowed ls v`
   (which rejects unsound projections such as `B`/`T`).
-/

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory

/-! ### Iterated typed β-reduction and extensionality for `Ctx.lam` -/

theorem apps_head_typed {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f : Expr ζ ℓ n} {xs : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ f.apps xs : T) : ∃ Tf, E[Γ] ⊢ f : Tf := by
  induction k generalizing T with
  | zero => exact ⟨T, h⟩
  | succ m ih =>
    rw [Expr.apps_last] at h
    have ⟨_, _, hf, _, _⟩ := Defeq.app_inv h
    exact ih hf

theorem apps_head_defeq {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ : Expr ζ ℓ n} {xs : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hf : ∀ {Tf}, E[Γ] ⊢ f₁ : Tf → E[Γ] ⊢ f₁ ≡ f₂ : Tf)
    (h : E[Γ] ⊢ f₁.apps xs : T) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : T := by
  induction k generalizing T with
  | zero => exact hf h
  | succ m ih =>
    rw [Expr.apps_last] at h
    rw [Expr.apps_last, Expr.apps_last]
    exact (Frame.app (xs (Fin.last m))).plug_defeq hE hΓ (fun h' => ih h') h

theorem Ctx.lam_apps_beta {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {body : Expr ζ ℓ (n + k)} {xs : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ (Δ.lam body).apps xs : T) :
    E[Γ] ⊢ (Δ.lam body).apps xs ≡ body.subst (Fin.append Subst.id xs) : T := by
  induction Δ using Tele.addInduction generalizing T with
  | nil =>
    have hsub : (Fin.append (Subst.id (ζ := ζ) (ℓ := ℓ) (n := n)) xs) = Subst.id := by
      funext v; cases v using Fin.addCases with
      | left w => simp [Subst.id]
      | right z => exact Fin.elim0 z
    simpa [Ctx.lam, Tele.foldr, Expr.apps, hsub, Expr.subst_id] using h
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last] at h ⊢
    change E[Γ] ⊢ .app ((Ctx.lam (.lam t body) Δ₀).apps (fun p : Fin m => xs p.castSucc)) (xs (Fin.last m)) : T at h
    have ⟨_, _, hf, _, _⟩ := Defeq.app_inv h
    have hfn := ih (body := .lam t body) (xs := fun p : Fin m => xs p.castSucc) hf
    have hstep1 : E[Γ] ⊢ .app ((Ctx.lam (.lam t body) Δ₀).apps (fun p : Fin m => xs p.castSucc)) (xs (Fin.last m)) ≡
        .app ((Expr.lam t body).subst (Fin.append Subst.id fun p : Fin m => xs p.castSucc)) (xs (Fin.last m)) : T :=
      (Frame.app (xs (Fin.last m))).plug_defeq hE hΓ (fun h' => Defeq.retype hE hΓ hfn h') h
    have hbeta : E[Γ] ⊢ .app (.lam (t.subst (Fin.append Subst.id fun p : Fin m => xs p.castSucc))
          (body.subst (Subst.lift (Fin.append Subst.id fun p : Fin m => xs p.castSucc)))) (xs (Fin.last m)) ≡
        (body.subst (Subst.lift (Fin.append Subst.id fun p : Fin m => xs p.castSucc))).inst (xs (Fin.last m)) : T :=
      WHRed.beta_defeq hE hΓ hstep1.right
    have heq : (body.subst (Subst.lift (Fin.append Subst.id fun p : Fin m => xs p.castSucc))).inst (xs (Fin.last m)) =
        body.subst (Fin.append Subst.id xs) := by
      rw [Expr.inst_subst_lift]
      congr 1
      funext v
      cases v using Fin.lastCases with
      | last =>
        have hfin : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by ext; simp
        rw [Subst.extend_last, hfin, Fin.append_right]
      | cast u =>
        rw [Subst.extend_castSucc]
        cases u using Fin.addCases with
        | left w =>
          have hfin : (Fin.castAdd m w).castSucc = Fin.castAdd (m + 1) w := by ext; rfl
          rw [Fin.append_left, hfin, Fin.append_left]
        | right p =>
          have hfin : (Fin.natAdd n p).castSucc = Fin.natAdd n p.castSucc := by ext; simp
          rw [Fin.append_right, hfin, Fin.append_right]
    rw [heq] at hbeta
    exact hstep1.trans hbeta

/-- Applying `e.wkN k` to the `k` telescope variables equals `e.applyBound k`. -/
private theorem applyBound_eq_apps {ζ : Sigs} {ℓ n k : Nat} (e : Expr ζ ℓ n) :
    e.applyBound k = (e.wkN k).apps (Expr.boundVars n k 0) := by
  induction k with
  | zero =>
    have hwk : e.wkN 0 = e := by
      rw [Expr.wkN_eq_subst]
      have h : (fun v : Var n => (Expr.var (Ren.wkN 0 v) : Expr ζ ℓ n)) = Subst.id := by
        funext v; rfl
      rw [h, Expr.subst_id]
    simp [Expr.applyBound, Expr.apps, hwk]
  | succ m ih =>
    rw [Expr.applyBound, Expr.apps_last, ih, ← Expr.subst_wk, Expr.subst_apps]
    refine congrArg (fun f => Expr.app f (.var (Fin.last (n + m)))) ?_
    apply congrArg₂ Expr.apps
    · rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst]; rfl
    · funext p
      change (Expr.var (Fin.natAdd n p)).subst Subst.wk = _
      change Subst.wk (Fin.natAdd n p) = _
      rfl

theorem Ctx.eta_congr {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {e₁ e₂ : Expr ζ ℓ n} {T : Expr ζ ℓ (n + k)}
    (hΔ : E[Γ ++ Δ] ⊢ ok) (hT : E[Γ ++ Δ] ⊢ T typ)
    (h1 : E[Γ] ⊢ e₁ : Δ.pi T) (h2 : E[Γ] ⊢ e₂ : Δ.pi T)
    (hbody : E[Γ ++ Δ] ⊢ e₁.applyBound k ≡ e₂.applyBound k : T) :
    E[Γ] ⊢ e₁ ≡ e₂ : Δ.pi T := by
  induction Δ using Tele.addInduction with
  | nil => exact hbody
  | snoc m Δ₀ A ih =>
    have .snoc hΓΔ₀ ⟨u, hA⟩ := hΔ
    have ⟨v, hTv⟩ := hT
    have hpi : E[Γ ++ Δ₀] ⊢ .forallE A T : .sort (.imax u v) := .forallEDF hA hTv hTv
    have h1' : E[Γ ++ Δ₀] ⊢ e₁.applyBound m : .forallE A T :=
      Ctx.pi_applyBound hΓΔ₀ hpi h1
    have h2' : E[Γ ++ Δ₀] ⊢ e₂.applyBound m : .forallE A T :=
      Ctx.pi_applyBound hΓΔ₀ hpi h2
    have hlam : E[Γ ++ Δ₀] ⊢ .lam A ((e₁.applyBound m).wk.app (.var (Fin.last (n + m)))) ≡
        .lam A ((e₂.applyBound m).wk.app (.var (Fin.last (n + m)))) : .forallE A T :=
      .lamDF hA hTv hTv hbody hbody
    have heta₁ : E[Γ ++ Δ₀] ⊢ .lam A ((e₁.applyBound m).wk.app (.var (Fin.last (n + m)))) ≡
        e₁.applyBound m : .forallE A T :=
      .eta hA hTv (hA.wk A) (by simpa [Expr.wk] using h1'.wk A) h1'
    have heta₂ : E[Γ ++ Δ₀] ⊢ .lam A ((e₂.applyBound m).wk.app (.var (Fin.last (n + m)))) ≡
        e₂.applyBound m : .forallE A T :=
      .eta hA hTv (hA.wk A) (by simpa [Expr.wk] using h2'.wk A) h2'
    exact ih hΓΔ₀ ⟨_, hpi⟩ h1 h2 (heta₁.symm.trans (hlam.trans heta₂))

/-- Two `Ctx.lam` terms over convertible telescopes (`Δ₁.pi T₁ ≡ Δ₂.pi T₂ typ`) whose bodies
are equal in `Γ ++ Δ₁` are definitionally equal at `Δ₁.pi T₁`. -/
theorem Ctx.lam_congr_of_piEq {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ₁ Δ₂ : Ctx ζ ℓ n m)
    {b₁ b₂ T₁ T₂ : Expr ζ ℓ m}
    (hE : EnvWF E) (hΔ₁ : E[Γ ++ Δ₁] ⊢ ok) (hΔ₂ : E[Γ ++ Δ₂] ⊢ ok)
    (hpi : E[Γ] ⊢ Δ₁.pi T₁ ≡ Δ₂.pi T₂ typ)
    (hb₁ : E[Γ ++ Δ₁] ⊢ b₁ : T₁) (hb₂ : E[Γ ++ Δ₂] ⊢ b₂ : T₂)
    (hbody : E[Γ ++ Δ₁] ⊢ b₁ ≡ b₂ : T₁) :
    E[Γ] ⊢ Δ₁.lam b₁ ≡ Δ₂.lam b₂ : Δ₁.pi T₁ := by
  have hm : m = n + (m - n) := by have := Δ₁.le; omega
  generalize hk : m - n = k at hm
  subst hm
  have h1 : E[Γ] ⊢ Δ₁.lam b₁ : Δ₁.pi T₁ := Ctx.lam_congr hΔ₁ hb₁
  have h2 : E[Γ] ⊢ Δ₂.lam b₂ : Δ₁.pi T₁ := hpi.symm.conv (Ctx.lam_congr hΔ₂ hb₂)
  have ⟨v, hT₁⟩ := hb₁.regular
  have happ₁ : E[Γ ++ Δ₁] ⊢ (Δ₁.lam b₁).applyBound k : T₁ := Ctx.pi_applyBound hΔ₁ hT₁ h1
  have happ₂ : E[Γ ++ Δ₁] ⊢ (Δ₂.lam b₂).applyBound k : T₁ := Ctx.pi_applyBound hΔ₁ hT₁ h2
  have hcomp : Subst.comp (Subst.liftN (fun v : Var n => (Expr.var (Ren.wkN k v) : Expr ζ ℓ (n + k))) k)
      (Fin.append (Subst.id (ζ := ζ) (ℓ := ℓ) (n := n + k)) (Expr.boundVars n k 0)) =
      Subst.id := by
    funext v
    cases v using Fin.addCases with
    | left w =>
      rw [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_subst]
      dsimp only [Expr.subst, Ren.wkN]
      rw [Fin.append_left]
    | right j =>
      rw [Subst.comp, Subst.liftN_var]
      dsimp only [Expr.subst]
      rw [Fin.append_right]; rfl
  have hbeta₁ : E[Γ ++ Δ₁] ⊢ (Δ₁.lam b₁).applyBound k ≡ b₁ : T₁ := by
    rw [applyBound_eq_apps] at happ₁ ⊢
    rw [Expr.wkN_eq_subst, Ctx.lam_subst] at happ₁ ⊢
    have hb := Ctx.lam_apps_beta hE hΔ₁ happ₁
    rwa [Expr.subst_subst, hcomp, Expr.subst_id] at hb
  have hbeta₂ : E[Γ ++ Δ₁] ⊢ (Δ₂.lam b₂).applyBound k ≡ b₂ : T₁ := by
    rw [applyBound_eq_apps] at happ₂ ⊢
    rw [Expr.wkN_eq_subst, Ctx.lam_subst] at happ₂ ⊢
    have hb := Ctx.lam_apps_beta hE hΔ₁ happ₂
    rwa [Expr.subst_subst, hcomp, Expr.subst_id] at hb
  exact Ctx.eta_congr hΔ₁ ⟨v, hT₁⟩ h1 h2 (hbeta₁.trans (hbody.trans hbeta₂.symm))

/-! ### Internal `PUnit.{u} : Sort u | unit : PUnit.{u}` -/

namespace PUnit

abbrev ctorSig : CtorSig 1 0 where
  nfields := 0
  nrecFields := 0
  recursiveArity := Fin.elim0
  recursiveTarget := Fin.elim0

abbrev sig : IndSig where
  nlevels := 1
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

def ctorDecl {ζ : Sigs} : Ctor ζ sig ⟨0, Nat.zero_lt_one⟩ ctorSig where
  ordinary := fun f => Fin.elim0 f
  recursive := fun f => Fin.elim0 f
  targetIndices := fun i => Fin.elim0 i

@[reducible] def block {ζ : Sigs} : Inductive ζ sig where
  params := .nil
  indices _ := .nil
  level := .param ⟨0, Nat.zero_lt_one⟩
  ctors | ⟨0, _⟩, ⟨0, _⟩ => ctorDecl
  auxSorts := fun a => Fin.elim0 a

def entry {ζ : Sigs} : Entry ζ (.inductive sig) := .inductive block

theorem wf {ζ : Sigs} (E : Env ζ) : EntryWF E (.inductive (block (ζ := ζ))) := by
  refine .inductive ⟨.nil, fun _ => .nil, ?_, fun a => Fin.elim0 a⟩
  intro s c
  cases s with | mk sv hs =>
  cases c with | mk cv hc =>
  have hs1 : sv < 1 := hs
  have hc1 : cv < 1 := hc
  have hsv : sv = 0 := by omega
  have hcv : cv = 0 := by omega
  subst hsv; subst hcv
  exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩

theorem isStructure {ζ : Sigs} :
    (block (ζ := ζ)).IsStructure ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ where
  ctor_unique c := by cases c with | mk cv hc => change cv < 1 at hc; exact Fin.ext (by simp; omega)
  no_nested := rfl
  no_indices := ⟨fun i => Fin.elim0 i⟩
  no_recursive s c := by
    cases s with | mk sv hs =>
    cases c with | mk cv hc =>
    have hsv : sv = 0 := by change sv < 1 at hs; omega
    subst hsv
    have hcv : cv = 0 := by change cv < 1 at hc; omega
    subst hcv
    exact ⟨fun r => Fin.elim0 r⟩
  projectable f := Fin.elim0 f

def type {ζ : Sigs} {ℓ n : Nat} (ηU : Head ζ (.inductive sig)) (v : Level ℓ) : Expr ζ ℓ n :=
  .ind ηU ⟨0, Nat.zero_lt_one⟩ (fun _ => v) Fin.elim0 Fin.elim0

def unit {ζ : Sigs} {ℓ n : Nat} (ηU : Head ζ (.inductive sig)) (v : Level ℓ) : Expr ζ ℓ n :=
  .ctor ηU ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (fun _ => v) Fin.elim0 Fin.elim0 Fin.elim0

@[simp] theorem type_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (ηU : Head ζ₁ (.inductive sig)) (v : Level ℓ) :
    (type (n := n) ηU v).map pre = type (ηU.map pre) v := by
  dsimp only [type, Expr.map]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem unit_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (ηU : Head ζ₁ (.inductive sig)) (v : Level ℓ) :
    (unit (n := n) ηU v).map pre = unit (ηU.map pre) v := by
  dsimp only [unit, Expr.map]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem type_instL {ζ : Sigs} {ℓ ℓ' n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (ls : Param ℓ → Level ℓ') :
    (type (n := n) ηU v){ls} = type ηU v{ls} := by
  dsimp only [type, InstLevel.inst, Expr.instL]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem unit_instL {ζ : Sigs} {ℓ ℓ' n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (ls : Param ℓ → Level ℓ') :
    (unit (n := n) ηU v){ls} = unit ηU v{ls} := by
  dsimp only [unit, InstLevel.inst, Expr.instL]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem type_subst {ζ : Sigs} {ℓ m n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (σ : Subst ζ ℓ m n) :
    (type (n := m) ηU v).subst σ = type ηU v := by
  dsimp only [type, Expr.subst]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem unit_subst {ζ : Sigs} {ℓ m n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (σ : Subst ζ ℓ m n) :
    (unit (n := m) ηU v).subst σ = unit ηU v := by
  dsimp only [unit, Expr.subst]
  congr 1 <;> exact funext fun i => Fin.elim0 i

@[simp] theorem type_wkN {ζ : Sigs} {ℓ n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (k : Nat) :
    (type (n := n) ηU v).wkN k = type ηU v := by
  rw [Expr.wkN_eq_subst, type_subst]

@[simp] theorem unit_wkN {ζ : Sigs} {ℓ n : Nat} (ηU : Head ζ (.inductive sig))
    (v : Level ℓ) (k : Nat) :
    (unit (n := n) ηU v).wkN k = unit ηU v := by
  rw [Expr.wkN_eq_subst, unit_subst]

theorem type_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ηU : Head ζ (.inductive sig)} (hU : (E.get ηU).block = block) (v : Level ℓ) :
    E[Γ] ⊢ type ηU v : .sort v := by
  have h : E[Γ] ⊢ type ηU v : .sort ((E.get ηU).block.level{fun _ => v}) :=
    Defeq.indDF (η := ηU) (s := ⟨0, Nat.zero_lt_one⟩) (ls := fun _ => v)
      (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
      (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
  simpa [hU, block] using h

theorem unit_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ηU : Head ζ (.inductive sig)} (_hU : (E.get ηU).block = block) (v : Level ℓ) :
    E[Γ] ⊢ unit ηU v : type ηU v := by
  have h : E[Γ] ⊢ unit ηU v :
      .ind ηU ⟨0, Nat.zero_lt_one⟩ (fun _ => v) Fin.elim0
        (fun i => ((E.get ηU).block.ctors ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).targetIndex (fun _ => v) Fin.elim0 Fin.elim0 i) :=
    Defeq.ctorDF (η := ηU) (s := ⟨0, Nat.zero_lt_one⟩) (c := ⟨0, Nat.zero_lt_one⟩)
      (ls := fun _ => v) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
      (fds₁ := Fin.elim0) (fds₂ := Fin.elim0) (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
      (fieldLevels := Fin.elim0) (recFieldLevels := Fin.elim0)
      (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun r => Fin.elim0 r)
      (fun f => Fin.elim0 f) (fun r => Fin.elim0 r)
      (.indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
  have heq : (fun i : Fin 0 =>
      ((E.get ηU).block.ctors ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).targetIndex (fun _ => v) Fin.elim0 Fin.elim0 i) =
      (Fin.elim0 : Fin 0 → Expr ζ ℓ n) := funext fun i => Fin.elim0 i
  rw [heq] at h; exact h

end PUnit

/-! ### Generalized Derived Projections (`derivedProjTerm`) -/

section DerivedProj

variable {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
  (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

/-- The variable selecting either ordinary field `f` or recursive field `r` inside `caseTele`. -/
def projCaseVar (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  match fieldIdx with
  | .inl f => (ι.ctors s c).caseOrdinary f
  | .inr r => (ι.ctors s c).caseRecursive r

/-- Motives for a generalized derived projection on unindexed primary sort `s`:
`s` gets `fun x => motiveBody`, while every sibling primary sort and auxiliary nested sort
gets `fun ... => PUnit.{v}`. -/
def derivedProjMotives (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1)) :
    ι.SortIdx → Expr ζ ℓ n := fun t =>
  if t = .inl s then
    .lam (.ind η s ls ps hi.elim) motiveBody
  else
    Ctx.lam (PUnit.type ηU v) (E.allMotiveTele η ls ps t)

/-- Minors for a generalized derived projection on unique constructor `c` of unindexed primary sort `s`:
`(inl s, c)` returns `projCaseVar fieldIdx`, while every other branch returns `PUnit.unit.{v}`. -/
def derivedProjMinors (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n := fun t d =>
  let ms := derivedProjMotives E η ηU s hi ls v ps motiveBody
  match t with
  | .inl s' =>
    if hs : s' = s then
      let d' : Fin (ι.nctors s) := hs ▸ d
      if _hd : d' = c then
        Ctx.lam (projCaseVar s c fieldIdx) ((E.get η).block.caseTele η ls ps ms s c)
      else
        Ctx.lam (PUnit.unit ηU v) (E.allCaseTele η ls ps ms (.inl s') d)
    else
      Ctx.lam (PUnit.unit ηU v) (E.allCaseTele η ls ps ms (.inl s') d)
  | .inr a =>
    Ctx.lam (PUnit.unit ηU v) (E.allCaseTele η ls ps ms (.inr a) d)

/-- Generalized derived projection term via `Expr.recr`. -/
def derivedProjTerm (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .recr η (.inl s) ls v ps
    (derivedProjMotives E η ηU s hi ls v ps motiveBody)
    (derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx)
    hi.elim maj

theorem derivedProjMotives_self (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1)) :
    derivedProjMotives E η ηU s hi ls v ps motiveBody (.inl s) =
      .lam (.ind η s ls ps hi.elim) motiveBody := by
  simp [derivedProjMotives]

theorem derivedProjMotives_other (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1))
    {t : ι.SortIdx} (ht : t ≠ .inl s) :
    derivedProjMotives E η ηU s hi ls v ps motiveBody t =
      Ctx.lam (PUnit.type ηU v) (E.allMotiveTele η ls ps t) := by
  simp [derivedProjMotives, ht]

theorem derivedProjMinors_self (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx (.inl s) c =
      Ctx.lam (projCaseVar s c fieldIdx)
        ((E.get η).block.caseTele η ls ps (derivedProjMotives E η ηU s hi ls v ps motiveBody) s c) := by
  simp [derivedProjMinors]

theorem derivedProjMinors_other (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    {t : ι.SortIdx} (d : Fin (ι.allNctors t)) (ht : t ≠ .inl s) :
    derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx t d =
      Ctx.lam (PUnit.unit ηU v)
        (E.allCaseTele η ls ps (derivedProjMotives E η ηU s hi ls v ps motiveBody) t d) := by
  cases t with
  | inl s' =>
    have hne : s' ≠ s := fun h => ht (congrArg Sum.inl h)
    simp [derivedProjMinors, hne]
  | inr a => rfl

private theorem motiveType_unindexed (I : Inductive ζ ι) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (v : Level ℓ) :
    I.motiveType η ls ps v s = .forallE (.ind η s ls ps hi.elim) (.sort v) := by
  have hni : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
  have hn0 : n + ι.nindices s = n := by omega
  have hn1 : n + ι.nindices s + 1 = n + 1 := by omega
  have hfold : ∀ {m : Nat} (hm : m = n) (Δ : Ctx ζ ℓ n m)
      (e₁ : Expr ζ ℓ m) (e₂ : Expr ζ ℓ n),
      e₁ ≍ e₂ → Tele.foldr Expr.forallE e₁ Δ = e₂ := by
    intro m hm Δ e₁ e₂ he
    subst hm
    cases Δ with
    | nil => cases he; rfl
    | snoc Δ₀ _ => have := Δ₀.le; omega
  have hwk0 : ∀ (e : Expr ζ ℓ n), e.wkN 0 = e := fun e => by
    rw [Expr.wkN_eq_subst]
    have h : (fun v : Var n => (Expr.var (Ren.wkN 0 v) : Expr ζ ℓ n)) = Subst.id := by
      funext v; rfl
    rw [h, Expr.subst_id]
  have hhead :
      (Expr.ind η s ls (fun p => (ps p).wkN (ι.nindices s))
        (fun i => .var ⟨n + i.val, by omega⟩) : Expr ζ ℓ (n + ι.nindices s)) ≍
      (Expr.ind η s ls ps hi.elim : Expr ζ ℓ n) := by
    have hps : (fun p : Fin ι.nparams => (ps p).wkN (ι.nindices s)) ≍ ps := by
      refine Function.hfunext rfl fun p₁ p₂ hp => ?_
      cases hp
      have h1 : (ps p₁).wkN (ι.nindices s) ≍ (ps p₁).wkN 0 :=
        congr(Expr.wkN (ps p₁) $hni)
      exact h1.trans (heq_of_eq (hwk0 (ps p₁)))
    have his : (fun i : Fin (ι.nindices s) => (Expr.var ⟨n + i.val, by omega⟩ : Expr ζ ℓ (n + ι.nindices s))) ≍
        (hi.elim : Fin (ι.nindices s) → Expr ζ ℓ n) :=
      Function.hfunext rfl fun i _ _ => hi.elim i
    exact congr(Expr.ind η s ls (n := $hn0) $hps $his)
  have hsort : (Expr.sort v : Expr ζ ℓ (n + ι.nindices s + 1)) ≍ (Expr.sort v : Expr ζ ℓ (n + 1)) :=
    congr(Expr.sort (n := $hn1) v)
  unfold Inductive.motiveType Inductive.motiveTele Ctx.pi
  exact hfold hn0 (I.indexTele ls s ps) _ _
    congr(Expr.forallE (n := $hn0) $hhead $hsort)

/-- Typing of all motives for `derivedProjTerm`. -/
theorem derivedProjMotives_typed {Γ : Ctx ζ ℓ 0 n}
    (hB : InductiveWF E η) (hU : (E.get ηU).block = PUnit.block)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {motiveBody : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmotive : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ motiveBody : .sort v) :
    ∀ t : ι.SortIdx,
      E[Γ] ⊢ derivedProjMotives E η ηU s hi ls v ps motiveBody t :
        E.allMotiveType η ls ps v t := by
  intro t
  by_cases ht : t = .inl s
  · subst ht
    rw [derivedProjMotives_self, Env.allMotiveType_inl, motiveType_unindexed η s _ hi]
    exact .lamDF (.indDF hps hi.elim) .sortDF .sortDF hmotive hmotive
  · rw [derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht, Env.allMotiveType]
    have hΔ := hB.allMotiveTele t hΓ hps
    exact Ctx.lam_congr (hΔ.appendCtxWF hΓ) (PUnit.type_typed hU v)

/-- Expected type of the selected field inside `caseTele` of constructor `(s, c)`. -/
def projCaseFieldType (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  match fieldIdx with
  | .inl f =>
    ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
      (Fin.append ((ι.ctors s c).caseParams ps) fun prev : Fin f.val =>
        (ι.ctors s c).caseOrdinary (prev.castLE f.isLt.le))
  | .inr r =>
    (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
      ((ι.ctors s c).caseParams ps)
      (Fin.append ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary)

/-- The target constructor's major expression inside `caseTele`. -/
def projCaseMajor (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  .ctor η s c ls ((ι.ctors s c).caseParams ps)
    (ι.ctors s c).caseOrdinary (ι.ctors s c).caseRecursive

/-- Weakened `motiveBody` inside `caseTele`, instantiated at `projCaseMajor`. -/
def projCaseMotiveInst (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (motiveBody : Expr ζ ℓ (n + 1)) :
    Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  let wkS : Subst ζ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
    fun v => .var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nfields v)))
  (motiveBody.subst (Subst.lift wkS)).inst (projCaseMajor η s c ls ps)

/-- Helper: applying `Ctx.lam (PUnit.type ηU v) (Δ.snoc T)` to `is` and `maj` β-reduces to `PUnit.type ηU v`. -/
private theorem motiveResult_punit_beta {m k : Nat} {Γ : Ctx ζ ℓ 0 m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {Δ : Ctx ζ ℓ m (m + k)} {T : Expr ζ ℓ (m + k)}
    {is : Fin k → Expr ζ ℓ m} {maj : Expr ζ ℓ m} {v : Level ℓ}
    (h : E[Γ] ⊢ Inductive.motiveResult (Ctx.lam (PUnit.type ηU v) (Δ.snoc T)) is maj : .sort v) :
    E[Γ] ⊢ Inductive.motiveResult (Ctx.lam (PUnit.type ηU v) (Δ.snoc T)) is maj ≡
      PUnit.type ηU v : .sort v := by
  unfold Inductive.motiveResult at h ⊢
  change E[Γ] ⊢ .app ((Ctx.lam (.lam T (PUnit.type ηU v)) Δ).apps is) maj : .sort v at h
  have ⟨_, _, hf, _, _⟩ := Defeq.app_inv h
  have h1 := Ctx.lam_apps_beta hE hΓ hf
  have hstep1 : E[Γ] ⊢ .app ((Ctx.lam (.lam T (PUnit.type ηU v)) Δ).apps is) maj ≡
      .app ((Expr.lam T (PUnit.type ηU v)).subst (Fin.append Subst.id is)) maj : .sort v :=
    (Frame.app maj).plug_defeq hE hΓ (fun h' => Defeq.retype hE hΓ h1 h') h
  have hbeta := WHRed.beta_defeq hE hΓ hstep1.right
  have h12 := hstep1.trans hbeta
  dsimp only [Expr.subst, Expr.inst] at h12
  rwa [PUnit.type_subst, PUnit.type_subst] at h12

/-- Helper: typing `PUnit.unit ηU v` at `E.allCaseType` for any non-target sort `t ≠ .inl s`. -/
private theorem punit_unit_other_case {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {motiveBody : Expr ζ ℓ (n + 1)}
    {t : ι.SortIdx} (d : Fin (ι.allNctors t)) (ht : t ≠ .inl s)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmotive : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ motiveBody : .sort v) :
    E[Γ ++ E.allCaseTele η ls ps (derivedProjMotives E η ηU s hi ls v ps motiveBody) t d] ⊢
      PUnit.unit ηU v :
      E.allCaseType η ls ps (derivedProjMotives E η ηU s hi ls v ps motiveBody) t d := by
  have hB := hE.inductiveWF η
  set ms := derivedProjMotives E η ηU s hi ls v ps motiveBody
  have hms := derivedProjMotives_typed E η ηU s hB hU hi v hΓ hps hmotive
  have hΓcase := (hB.allCaseTele t d hΓ hps hms).appendCtxWF hΓ
  have hmsOther : ms t = Ctx.lam (PUnit.type ηU v) (E.allMotiveTele η ls ps t) :=
    derivedProjMotives_other E η ηU s hi ls v ps motiveBody ht
  cases t with
  | inl s' =>
    have hct : E[Γ ++ (E.get η).block.caseTele η ls ps ms s' d] ⊢
        (E.get η).block.caseType η ls ps ms s' d : .sort v :=
      (hB.primaryCaseType_congr s' d hΓcase
        (fun p => InductiveWF.caseParams_congr s' d p (fun p => (hps p).left))
        (InductiveWF.caseMotives_congr s' d (.inl s') (fun t => (hms t).left))
        (hB.caseOrdinary_typed s' d · hps)
        (hB.caseRecursive_typed s' d · hΓ hps)).left
    change E[Γ ++ (E.get η).block.caseTele η ls ps ms s' d] ⊢ PUnit.unit ηU v :
      (E.get η).block.caseType η ls ps ms s' d
    have hcaseBeta : E[Γ ++ (E.get η).block.caseTele η ls ps ms s' d] ⊢
        (E.get η).block.caseType η ls ps ms s' d ≡ PUnit.type ηU v : .sort v := by
      unfold Inductive.caseType at hct ⊢
      rw [hmsOther] at hct ⊢
      let σwk : Subst ζ ℓ n (n + (ι.ctors s' d).nfields + (ι.ctors s' d).nrecFields + (ι.ctors s' d).nrecFields) :=
        fun w => .var (Ren.wkN (ι.ctors s' d).nrecFields (Ren.wkN (ι.ctors s' d).nrecFields (Ren.wkN (ι.ctors s' d).nfields w)))
      have hwk : (((Ctx.lam (PUnit.type ηU v) (E.allMotiveTele η ls ps (.inl s'))).wkN (ι.ctors s' d).nfields).wkN (ι.ctors s' d).nrecFields).wkN (ι.ctors s' d).nrecFields =
          Ctx.lam (PUnit.type ηU v)
            (((E.get η).block.indexTele ls s' ps).substN σwk (ι.nindices s') |>.snoc
              ((Expr.ind η s' ls (fun p => (ps p).wkN (ι.nindices s')) (fun i => .var ⟨n + i.val, by omega⟩)).subst
                (Subst.liftN σwk (ι.nindices s')))) := by
        rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, Expr.subst_subst]
        have hσ : Subst.comp (fun w => Expr.var (Ren.wkN (ι.ctors s' d).nfields w))
            (Subst.comp (fun w => Expr.var (Ren.wkN (ι.ctors s' d).nrecFields w))
              (fun w => Expr.var (Ren.wkN (ι.ctors s' d).nrecFields w))) = σwk := rfl
        rw [hσ]
        dsimp only [Env.allMotiveTele, Inductive.motiveTele]
        change (Ctx.lam (.lam _ (PUnit.type ηU v)) ((E.get η).block.indexTele ls s' ps)).subst σwk = _
        rw [Ctx.lam_subst]
        dsimp only [Expr.subst]
        rw [PUnit.type_subst]
        rfl
      rw [hwk] at hct ⊢
      exact motiveResult_punit_beta E ηU hE hΓcase hct
    exact .defeqDF hcaseBeta.symm (PUnit.unit_typed hU v)
  | inr a =>
    have hct : E[Γ ++ E.allCaseTele η ls ps ms (.inr a) d] ⊢
        E.allCaseType η ls ps ms (.inr a) d : .sort v :=
      (hB.auxCaseType_congr a d hΓ (fun p => (hps p).left) (fun t => (hms t).left)).left
    have hcaseBeta : E[Γ ++ E.allCaseTele η ls ps ms (.inr a) d] ⊢
        E.allCaseType η ls ps ms (.inr a) d ≡ PUnit.type ηU v : .sort v := by
      unfold Env.allCaseType at hct ⊢
      dsimp only at hct ⊢
      rw [hmsOther] at hct ⊢
      let asig := ι.auxCtors a d
      let σwk : Subst ζ ℓ n (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) :=
        fun w => .var (Ren.wkN asig.nIhs (Ren.wkN asig.ctorNrecFields (Ren.wkN asig.ctorNfields w)))
      have hwk : (((Ctx.lam (PUnit.type ηU v) (E.allMotiveTele η ls ps (.inr a))).wkN asig.ctorNfields).wkN asig.ctorNrecFields).wkN asig.nIhs =
          Ctx.lam (PUnit.type ηU v)
            ((Ctx.substN σwk (ι.auxNindices a) (((E.get ((E.get η).block.auxSorts a).head).block.indexTele
              ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
              ((E.get η).block.auxParams η a ls ps)).castEnd (by rw [((E.get η).block.auxSorts a).nindices_eq]))) |>.snoc
              ((Expr.ind ((E.get η).block.auxSorts a).head ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxLevels a ls)
                (fun q => ((E.get η).block.auxParams η a ls ps q).wkN (ι.auxNindices a))
                (fun i => .var ⟨n + i.val, by have := ((E.get η).block.auxSorts a).nindices_eq; omega⟩)).subst
                (Subst.liftN σwk (ι.auxNindices a)))) := by
        rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, Expr.subst_subst]
        have hσ : Subst.comp (fun w => Expr.var (Ren.wkN asig.ctorNfields w))
            (Subst.comp (fun w => Expr.var (Ren.wkN asig.ctorNrecFields w))
              (fun w => Expr.var (Ren.wkN asig.nIhs w))) = σwk := rfl
        rw [hσ]
        dsimp only [Env.allMotiveTele]
        change (Ctx.lam (.lam _ (PUnit.type ηU v)) _).subst σwk = _
        rw [Ctx.lam_subst]
        dsimp only [Expr.subst]
        rw [PUnit.type_subst]
        dsimp only [Inductive.sortType, Env.allIndexTele, IndSig.allNindices, Expr.subst]
        congr 3
        funext q
        congr 1
        unfold Inductive.auxParams
        rw [Expr.wkN_eq_subst, Expr.subst_subst]
        congr 1
        funext p
        rw [Expr.wkN_eq_subst]
      rw [hwk] at hct ⊢
      exact motiveResult_punit_beta E ηU hE hΓcase hct
    exact .defeqDF hcaseBeta.symm (PUnit.unit_typed hU v)

/-- Typing of all minor premises for `derivedProjTerm`. -/
theorem derivedProjMinors_typed {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {motiveBody : Expr ζ ℓ (n + 1)}
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmotive : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ motiveBody : .sort v)
    (hcaseEq : E[Γ ++ (E.get η).block.caseTele η ls ps
        (derivedProjMotives E η ηU s hi ls v ps motiveBody) s c] ⊢
      projCaseMotiveInst η s c ls ps motiveBody ≡
        projCaseFieldType E η s c ls ps fieldIdx : .sort v) :
    ∀ (t : ι.SortIdx) (d : Fin (ι.allNctors t)),
      E[Γ] ⊢ derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx t d :
        E.allCaseFnType η ls ps (derivedProjMotives E η ηU s hi ls v ps motiveBody) t d := by
  have hB := hE.inductiveWF η
  set ms := derivedProjMotives E η ηU s hi ls v ps motiveBody
  have hms := derivedProjMotives_typed E η ηU s hB hU hi v hΓ hps hmotive
  have hni : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
  intro t d
  by_cases ht : t = .inl s
  · subst ht
    have hd : d = c := hc d
    subst d
    rw [derivedProjMinors_self]
    have hΓcase := (hB.allCaseTele (.inl s) c hΓ hps hms).appendCtxWF hΓ
    have hvar : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
        projCaseVar s c fieldIdx : projCaseFieldType E η s c ls ps fieldIdx := by
      cases fieldIdx with
      | inl f => exact hB.caseOrdinary_typed s c f hps
      | inr r => exact hB.caseRecursive_typed s c r hΓ hps
    have hcaseTypeTy : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
        (E.get η).block.caseType η ls ps ms s c : .sort v :=
      (hB.primaryCaseType_congr s c hΓcase
        (fun p => InductiveWF.caseParams_congr s c p (fun p => (hps p).left))
        (InductiveWF.caseMotives_congr s c (.inl s) (fun t => (hms t).left))
        (hB.caseOrdinary_typed s c · hps)
        (hB.caseRecursive_typed s c · hΓ hps)).left
    let wkS : Subst ζ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
      fun w => .var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nfields w)))
    have hmsWk : (((ms (.inl s)).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
        .lam ((Expr.ind η s ls ps hi.elim).subst wkS) (motiveBody.subst (Subst.lift wkS)) := by
      change (((derivedProjMotives E η ηU s hi ls v ps motiveBody (.inl s)).wkN _).wkN _).wkN _ = _
      rw [derivedProjMotives_self, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst,
        Expr.subst_subst, Expr.subst_subst]
      rfl
    have hcaseBeta : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
        (E.get η).block.caseType η ls ps ms s c ≡
        projCaseMotiveInst η s c ls ps motiveBody : .sort v := by
      unfold Inductive.caseType Inductive.motiveResult at hcaseTypeTy ⊢
      rw [Expr.apps_eq_self_of_zero hni, hmsWk] at hcaseTypeTy ⊢
      exact WHRed.beta_defeq hE hΓcase hcaseTypeTy
    exact Ctx.lam_congr hΓcase (.defeqDF (hcaseBeta.trans hcaseEq).symm hvar)
  · rw [derivedProjMinors_other E η ηU s c hi ls v ps motiveBody fieldIdx d ht]
    have hΓcase := (hB.allCaseTele t d hΓ hps hms).appendCtxWF hΓ
    exact Ctx.lam_congr hΓcase (punit_unit_other_case E η ηU s hE hU hi v d ht hΓ hps hmotive)

/-- Main typing theorem for `derivedProjTerm`. -/
theorem derivedProjTerm_hasType {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {motiveBody : Expr ζ ℓ (n + 1)}
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    {maj : Expr ζ ℓ n}
    (hRec : (E.get η).block.RecAllowed ls v)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps hi.elim)
    (hmotive : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ motiveBody : .sort v)
    (hcaseEq : E[Γ ++ (E.get η).block.caseTele η ls ps
        (derivedProjMotives E η ηU s hi ls v ps motiveBody) s c] ⊢
      projCaseMotiveInst η s c ls ps motiveBody ≡
        projCaseFieldType E η s c ls ps fieldIdx : .sort v) :
    E[Γ] ⊢ derivedProjTerm E η ηU s c hi ls v ps motiveBody fieldIdx maj :
      motiveBody.inst maj := by
  have hB := hE.inductiveWF η
  set ms := derivedProjMotives E η ηU s hi ls v ps motiveBody
  set mins := derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx
  have hms := derivedProjMotives_typed E η ηU s hB hU hi v hΓ hps hmotive
  have hmins := derivedProjMinors_typed E η ηU s c hE hU hc hi v fieldIdx hΓ hps hmotive hcaseEq
  have hni : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
  have hresTy : E[Γ] ⊢ Inductive.motiveResult (ms (.inl s)) hi.elim maj : .sort v :=
    hB.motiveResult_congr (.inl s) hΓ (fun p => (hps p).left) (hms (.inl s)).left hi.elim hmaj.left
  have hresBeta : E[Γ] ⊢ Inductive.motiveResult (ms (.inl s)) hi.elim maj ≡
      motiveBody.inst maj : .sort v := by
    unfold Inductive.motiveResult at hresTy ⊢
    rw [Expr.apps_eq_self_of_zero hni] at hresTy ⊢
    have hms0 : ms (.inl s) = .lam (.ind η s ls ps hi.elim) motiveBody :=
      derivedProjMotives_self E η ηU s hi ls v ps motiveBody
    rw [hms0] at hresTy ⊢
    exact WHRed.beta_defeq hE hΓ hresTy
  exact .defeqDF hresBeta
    (.recrDF hRec (fun p => (hps p).left) (fun t => (hms t).left)
      (fun t d => (hmins t d).left) hi.elim hmaj.left hresTy)

/-- Constructor computation (`ι` + iterated β) for `derivedProjTerm` on BOTH ordinary and recursive fields. -/
theorem derivedProjTerm_iota {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {motiveBody : Expr ζ ℓ (n + 1)}
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hRec : (E.get η).block.RecAllowed ls v)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps hi.elim)
    (hmotive : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ motiveBody : .sort v)
    (hcaseEq : E[Γ ++ (E.get η).block.caseTele η ls ps
        (derivedProjMotives E η ηU s hi ls v ps motiveBody) s c] ⊢
      projCaseMotiveInst η s c ls ps motiveBody ≡
        projCaseFieldType E η s c ls ps fieldIdx : .sort v) :
    E[Γ] ⊢ derivedProjTerm E η ηU s c hi ls v ps motiveBody fieldIdx (.ctor η s c ls ps fds recFds) ≡
      fieldIdx.elim fds recFds :
      motiveBody.inst (.ctor η s c ls ps fds recFds) := by
  have hty := derivedProjTerm_hasType E η ηU s c hE hU hc hi v fieldIdx hRec hΓ hps hmaj hmotive hcaseEq
  set ms := derivedProjMotives E η ηU s hi ls v ps motiveBody
  set mins := derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx
  have hiota : E[Γ] ⊢ derivedProjTerm E η ηU s c hi ls v ps motiveBody fieldIdx (.ctor η s c ls ps fds recFds) ≡
      (E.get η).block.iotaRhs η ls v ps ms mins s c fds recFds :
      motiveBody.inst (.ctor η s c ls ps fds recFds) :=
    WHRed.iota_defeq hE hΓ hty
  have hbetaAll : E[Γ] ⊢ (E.get η).block.iotaRhs η ls v ps ms mins s c fds recFds ≡
      fieldIdx.elim fds recFds :
      motiveBody.inst (.ctor η s c ls ps fds recFds) := by
    have hrhsTy := hiota.right
    unfold Inductive.iotaRhs at hrhsTy ⊢
    change E[Γ] ⊢ (((derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx (.inl s) c).apps fds).apps recFds).apps _ : _ at hrhsTy
    change E[Γ] ⊢ (((derivedProjMinors E η ηU s c hi ls v ps motiveBody fieldIdx (.inl s) c).apps fds).apps recFds).apps _ ≡ _ : _
    rw [derivedProjMinors_self] at hrhsTy ⊢
    unfold Inductive.caseTele Ctor.fieldTele Ctx.lam at hrhsTy ⊢
    rw [Tele.foldr_append, Tele.foldr_append] at hrhsTy ⊢
    set Δord := ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps
    set Δrec := ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
      (fun p => (ps p).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0)
    set Δih := ((E.get η).block.ctors s c).ihTele η ls ps ms
    set ihs := (E.get η).block.iotaIHs η ls v ps ms mins s c fds recFds
    set vbody := projCaseVar (n := n) s c fieldIdx
    have hstep1 : E[Γ] ⊢ (((Ctx.lam (Ctx.lam (Ctx.lam vbody Δih) Δrec) Δord).apps fds).apps recFds).apps ihs ≡
        (((Ctx.lam (Ctx.lam vbody Δih) Δrec).subst (Fin.append Subst.id fds)).apps recFds).apps ihs :
        motiveBody.inst (.ctor η s c ls ps fds recFds) :=
      apps_head_defeq hE hΓ (fun h1 =>
        apps_head_defeq hE hΓ (fun h2 => Ctx.lam_apps_beta hE hΓ h2) h1) hrhsTy
    have hsub1 : (Ctx.lam (Ctx.lam vbody Δih) Δrec).subst (Fin.append Subst.id fds) =
        Ctx.lam ((Ctx.lam vbody Δih).subst (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields))
          (Δrec.substN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields) :=
      Ctx.lam_subst (Δ := Δrec) (e := Ctx.lam vbody Δih) (σ := Fin.append Subst.id fds)
    rw [hsub1] at hstep1
    have hstep2 : E[Γ] ⊢ ((Ctx.lam ((Ctx.lam vbody Δih).subst (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields))
          (Δrec.substN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields)).apps recFds).apps ihs ≡
        (((Ctx.lam vbody Δih).subst (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields)).subst
          (Fin.append Subst.id recFds)).apps ihs :
        motiveBody.inst (.ctor η s c ls ps fds recFds) :=
      apps_head_defeq hE hΓ (fun h1 => Ctx.lam_apps_beta hE hΓ h1) hstep1.right
    have hcomp12 : Subst.comp (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields)
        (Fin.append Subst.id recFds) =
        Fin.append (Fin.append Subst.id fds) recFds := by
      funext w
      cases w using Fin.addCases with
      | left u =>
        simp only [Subst.comp, Subst.liftN_castAdd, Fin.append_left, Expr.wkN_eq_subst, Expr.subst_subst]
        have hid : Subst.comp (fun z : Var n => (Expr.var (Ren.wkN (ι.ctors s c).nrecFields z) : Expr ζ ℓ (n + (ι.ctors s c).nrecFields)))
            (Fin.append Subst.id recFds) = Subst.id := by
          funext z
          change Fin.append Subst.id recFds (Fin.castAdd (ι.ctors s c).nrecFields z) = _
          rw [Fin.append_left]
        rw [hid, Expr.subst_id]
      | right r =>
        rw [Subst.comp, Subst.liftN_var]
        change Fin.append Subst.id recFds (Fin.natAdd n r) = _
        rw [Fin.append_right, Fin.append_right]
    have hsub2 : ((Ctx.lam vbody Δih).subst (Subst.liftN (Fin.append Subst.id fds) (ι.ctors s c).nrecFields)).subst
          (Fin.append Subst.id recFds) =
        Ctx.lam (vbody.subst (Subst.liftN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields))
          (Δih.substN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields) := by
      rw [Expr.subst_subst, hcomp12, Ctx.lam_subst]
    rw [hsub2] at hstep2
    have hstep3 := Ctx.lam_apps_beta hE hΓ hstep2.right
    rw [Expr.subst_subst] at hstep3
    have hval : vbody.subst (Subst.comp
        (Subst.liftN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields)
        (Fin.append Subst.id ihs)) =
        fieldIdx.elim fds recFds := by
      have hid : Subst.comp (fun z : Var n => (Expr.var (Ren.wkN (ι.ctors s c).nrecFields z) : Expr ζ ℓ (n + (ι.ctors s c).nrecFields)))
          (Fin.append Subst.id ihs) = Subst.id := by
        funext z
        change Fin.append Subst.id ihs (Fin.castAdd (ι.ctors s c).nrecFields z) = _
        rw [Fin.append_left]
      cases fieldIdx with
      | inl f =>
        have hv : (ι.ctors s c).caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := n) f =
            .var (Fin.castAdd (ι.ctors s c).nrecFields (Fin.castAdd (ι.ctors s c).nrecFields (Fin.natAdd n f))) := by
          unfold CtorSig.caseOrdinary CtorSig.fieldOrdinary
          rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst]
          rfl
        dsimp only [vbody, projCaseVar, Sum.elim]
        rw [hv]
        change Subst.comp (Subst.liftN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields)
          (Fin.append Subst.id ihs) _ = _
        rw [Subst.comp, Subst.liftN_castAdd, Fin.append_left, Fin.append_right,
          Expr.wkN_eq_subst, Expr.subst_subst, hid, Expr.subst_id]
      | inr r =>
        have hv : (ι.ctors s c).caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := n) r =
            .var (Fin.castAdd (ι.ctors s c).nrecFields (Fin.natAdd (n + (ι.ctors s c).nfields) r)) := by
          unfold CtorSig.caseRecursive CtorSig.fieldRecursive
          rw [Expr.wkN_eq_subst]; rfl
        dsimp only [vbody, projCaseVar, Sum.elim]
        rw [hv]
        change Subst.comp (Subst.liftN (Fin.append (Fin.append Subst.id fds) recFds) (ι.ctors s c).nrecFields)
          (Fin.append Subst.id ihs) _ = _
        rw [Subst.comp, Subst.liftN_castAdd, Fin.append_right,
          Expr.wkN_eq_subst, Expr.subst_subst, hid, Expr.subst_id]
    rw [hval] at hstep3
    exact hstep1.trans (hstep2.trans hstep3)
  exact hiota.trans hbetaAll

/-- Congruence of `derivedProjTerm` in convertible parameters, motive body, and major premise. -/
theorem derivedProjTerm_congr {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (hi : IsEmpty (Fin (ι.nindices s)))
    {ls : Fin ι.nlevels → Level ℓ} (v : Level ℓ)
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {mb₁ mb₂ : Expr ζ ℓ (n + 1)}
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    {maj₁ maj₂ : Expr ζ ℓ n}
    (hRec : (E.get η).block.RecAllowed ls v)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ hi.elim)
    (hmb : E[Γ.snoc (.ind η s ls ps₁ hi.elim)] ⊢ mb₁ ≡ mb₂ : .sort v)
    (hcaseEq₁ : E[Γ ++ (E.get η).block.caseTele η ls ps₁
        (derivedProjMotives E η ηU s hi ls v ps₁ mb₁) s c] ⊢
      projCaseMotiveInst η s c ls ps₁ mb₁ ≡
        projCaseFieldType E η s c ls ps₁ fieldIdx : .sort v)
    (hcaseEq₂ : E[Γ ++ (E.get η).block.caseTele η ls ps₂
        (derivedProjMotives E η ηU s hi ls v ps₂ mb₂) s c] ⊢
      projCaseMotiveInst η s c ls ps₂ mb₂ ≡
        projCaseFieldType E η s c ls ps₂ fieldIdx : .sort v) :
    E[Γ] ⊢ derivedProjTerm E η ηU s c hi ls v ps₁ mb₁ fieldIdx maj₁ ≡
      derivedProjTerm E η ηU s c hi ls v ps₂ mb₂ fieldIdx maj₂ :
      mb₁.inst maj₁ := by
  have hB := hE.inductiveWF η
  have hps₁ : ∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p := fun p => (hps p).left
  have hps₂ : ∀ p, E[Γ] ⊢ ps₂ p : (E.get η).block.paramType ls ps₂ p := fun p => hB.paramType_conv p hps
  have hindEq : E[Γ] ⊢ .ind η s ls ps₁ hi.elim ≡ .ind η s ls ps₂ hi.elim : .sort (E.get η).block.level{ls} :=
    .indDF hps hi.elim
  have hmb₂Eq : E[Γ.snoc (.ind η s ls ps₂ hi.elim)] ⊢ mb₁ ≡ mb₂ : .sort v := by
    have hσ := SubstWF.id (hΓ.snoc ⟨_, hindEq.right⟩)
    have hσ' : E[Γ.snoc (.ind η s ls ps₂ hi.elim)] ⊢ Subst.id ⊣ Γ.snoc (.ind η s ls ps₁ hi.elim) := by
      intro w; cases w using Fin.lastCases with
      | cast u =>
        have hv := hσ u.castSucc
        simp only [Subst.id, Ctx.get, Fin.val_castSucc, Nat.ne_of_lt u.isLt, ↓reduceDIte] at hv ⊢
        exact hv
      | last =>
        have hv := hσ (Fin.last n)
        simp only [Ctx.get_last, Expr.subst_id] at hv ⊢
        exact .defeqDF (hindEq.symm.wk _) hv
    simpa [Expr.subst_id] using hmb.substitution hσ'
  have hmb₂ := hmb₂Eq.right
  set ms₁ := derivedProjMotives E η ηU s hi ls v ps₁ mb₁
  set ms₂ := derivedProjMotives E η ηU s hi ls v ps₂ mb₂
  set mins₁ := derivedProjMinors E η ηU s c hi ls v ps₁ mb₁ fieldIdx
  set mins₂ := derivedProjMinors E η ηU s c hi ls v ps₂ mb₂ fieldIdx
  have hms₁ := derivedProjMotives_typed E η ηU s hB hU hi v hΓ hps₁ hmb.left
  have hms₂ := derivedProjMotives_typed E η ηU s hB hU hi v hΓ hps₂ hmb₂
  have hmsEq : ∀ t : ι.SortIdx, E[Γ] ⊢ ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ v t := by
    intro t
    by_cases ht : t = .inl s
    · subst ht
      change E[Γ] ⊢ derivedProjMotives E η ηU s hi ls v ps₁ mb₁ (.inl s) ≡
        derivedProjMotives E η ηU s hi ls v ps₂ mb₂ (.inl s) : E.allMotiveType η ls ps₁ v (.inl s)
      rw [derivedProjMotives_self, derivedProjMotives_self, Env.allMotiveType_inl, motiveType_unindexed η s _ hi]
      exact .lamDF hindEq .sortDF .sortDF hmb hmb₂Eq
    · change E[Γ] ⊢ derivedProjMotives E η ηU s hi ls v ps₁ mb₁ t ≡
        derivedProjMotives E η ηU s hi ls v ps₂ mb₂ t : E.allMotiveType η ls ps₁ v t
      rw [derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht, derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht,
        Env.allMotiveType]
      have hΔ₁ := (hB.allMotiveTele t hΓ hps₁).appendCtxWF hΓ
      have hΔ₂ := (hB.allMotiveTele t hΓ hps₂).appendCtxWF hΓ
      have hpi : E[Γ] ⊢ (E.allMotiveTele η ls ps₁ t).pi (.sort v) ≡
          (E.allMotiveTele η ls ps₂ t).pi (.sort v) typ :=
        hB.allMotiveType_congr t (l := v) hΓ hps
      exact Ctx.lam_congr_of_piEq (E.allMotiveTele η ls ps₁ t) (E.allMotiveTele η ls ps₂ t)
        hE hΔ₁ hΔ₂ hpi (PUnit.type_typed hU v) (PUnit.type_typed hU v) (PUnit.type_typed hU v)
  have hminsEq : ∀ (t : ι.SortIdx) (d : Fin (ι.allNctors t)),
      E[Γ] ⊢ mins₁ t d ≡ mins₂ t d : E.allCaseFnType η ls ps₁ ms₁ t d := by
    intro t d
    have hΔ₁ := (hB.allCaseTele t d hΓ hps₁ hms₁).appendCtxWF hΓ
    have hΔ₂ := (hB.allCaseTele t d hΓ hps₂ hms₂).appendCtxWF hΓ
    have hpi : E[Γ] ⊢ (E.allCaseTele η ls ps₁ ms₁ t d).pi (E.allCaseType η ls ps₁ ms₁ t d) ≡
        (E.allCaseTele η ls ps₂ ms₂ t d).pi (E.allCaseType η ls ps₂ ms₂ t d) typ :=
      hB.allCaseFnType_congr t d hΓ hps hmsEq
    by_cases ht : t = .inl s
    · subst ht
      have hd : d = c := hc d
      subst d
      change E[Γ] ⊢ derivedProjMinors E η ηU s c hi ls v ps₁ mb₁ fieldIdx (.inl s) c ≡
        derivedProjMinors E η ηU s c hi ls v ps₂ mb₂ fieldIdx (.inl s) c :
        E.allCaseFnType η ls ps₁ ms₁ (.inl s) c
      rw [derivedProjMinors_self, derivedProjMinors_self]
      have hvar₁ : E[Γ ++ (E.get η).block.caseTele η ls ps₁ ms₁ s c] ⊢
          projCaseVar s c fieldIdx : projCaseFieldType E η s c ls ps₁ fieldIdx := by
        cases fieldIdx with
        | inl f => exact hB.caseOrdinary_typed s c f hps₁
        | inr r => exact hB.caseRecursive_typed s c r hΓ hps₁
      have hvar₂ : E[Γ ++ (E.get η).block.caseTele η ls ps₂ ms₂ s c] ⊢
          projCaseVar s c fieldIdx : projCaseFieldType E η s c ls ps₂ fieldIdx := by
        cases fieldIdx with
        | inl f => exact hB.caseOrdinary_typed s c f hps₂
        | inr r => exact hB.caseRecursive_typed s c r hΓ hps₂
      have hni : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
      let wkS : Subst ζ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
        fun w => .var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nfields w)))
      have hbeta₁ : E[Γ ++ (E.get η).block.caseTele η ls ps₁ ms₁ s c] ⊢
          (E.get η).block.caseType η ls ps₁ ms₁ s c ≡ projCaseMotiveInst η s c ls ps₁ mb₁ : .sort v := by
        have hct := (hB.primaryCaseType_congr s c hΔ₁
          (fun p => InductiveWF.caseParams_congr s c p hps₁)
          (InductiveWF.caseMotives_congr s c (.inl s) hms₁)
          (hB.caseOrdinary_typed s c · hps₁) (hB.caseRecursive_typed s c · hΓ hps₁)).left
        unfold Inductive.caseType Inductive.motiveResult at hct ⊢
        rw [Expr.apps_eq_self_of_zero hni] at hct ⊢
        have hwk : (((ms₁ (.inl s)).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
            .lam ((Expr.ind η s ls ps₁ hi.elim).subst wkS) (mb₁.subst (Subst.lift wkS)) := by
          change (((derivedProjMotives E η ηU s hi ls v ps₁ mb₁ (.inl s)).wkN _).wkN _).wkN _ = _
          rw [derivedProjMotives_self, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst,
            Expr.subst_subst, Expr.subst_subst]; rfl
        rw [hwk] at hct ⊢; exact WHRed.beta_defeq hE hΔ₁ hct
      have hbeta₂ : E[Γ ++ (E.get η).block.caseTele η ls ps₂ ms₂ s c] ⊢
          (E.get η).block.caseType η ls ps₂ ms₂ s c ≡ projCaseMotiveInst η s c ls ps₂ mb₂ : .sort v := by
        have hct := (hB.primaryCaseType_congr s c hΔ₂
          (fun p => InductiveWF.caseParams_congr s c p hps₂)
          (InductiveWF.caseMotives_congr s c (.inl s) hms₂)
          (hB.caseOrdinary_typed s c · hps₂) (hB.caseRecursive_typed s c · hΓ hps₂)).left
        unfold Inductive.caseType Inductive.motiveResult at hct ⊢
        rw [Expr.apps_eq_self_of_zero hni] at hct ⊢
        have hwk : (((ms₂ (.inl s)).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
            .lam ((Expr.ind η s ls ps₂ hi.elim).subst wkS) (mb₂.subst (Subst.lift wkS)) := by
          change (((derivedProjMotives E η ηU s hi ls v ps₂ mb₂ (.inl s)).wkN _).wkN _).wkN _ = _
          rw [derivedProjMotives_self, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst,
            Expr.subst_subst, Expr.subst_subst]; rfl
        rw [hwk] at hct ⊢; exact WHRed.beta_defeq hE hΔ₂ hct
      have hb₁ := Defeq.defeqDF (hbeta₁.trans hcaseEq₁).symm hvar₁
      have hb₂ := Defeq.defeqDF (hbeta₂.trans hcaseEq₂).symm hvar₂
      exact Ctx.lam_congr_of_piEq (E.allCaseTele η ls ps₁ ms₁ (.inl s) c) (E.allCaseTele η ls ps₂ ms₂ (.inl s) c)
        hE hΔ₁ hΔ₂ hpi hb₁ hb₂ hb₁
    · change E[Γ] ⊢ derivedProjMinors E η ηU s c hi ls v ps₁ mb₁ fieldIdx t d ≡
        derivedProjMinors E η ηU s c hi ls v ps₂ mb₂ fieldIdx t d :
        E.allCaseFnType η ls ps₁ ms₁ t d
      rw [derivedProjMinors_other E η ηU s c hi ls v ps₁ mb₁ fieldIdx d ht,
        derivedProjMinors_other E η ηU s c hi ls v ps₂ mb₂ fieldIdx d ht]
      have hb₁ := punit_unit_other_case E η ηU s hE hU hi v d ht hΓ hps₁ hmb.left
      have hb₂ := punit_unit_other_case E η ηU s hE hU hi v d ht hΓ hps₂ hmb₂
      exact Ctx.lam_congr_of_piEq (E.allCaseTele η ls ps₁ ms₁ t d) (E.allCaseTele η ls ps₂ ms₂ t d)
        hE hΔ₁ hΔ₂ hpi hb₁ hb₂ hb₁
  have hni : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
  have hresEq := hB.motiveResult_congr (.inl s) (is₂ := hi.elim) hΓ hps (hmsEq (.inl s)) hi.elim hmaj
  have hresBeta : E[Γ] ⊢ Inductive.motiveResult (ms₁ (.inl s)) hi.elim maj₁ ≡
      mb₁.inst maj₁ : .sort v := by
    have hrt := hresEq.left
    unfold Inductive.motiveResult at hrt ⊢
    rw [Expr.apps_eq_self_of_zero hni] at hrt ⊢
    have hms0 : ms₁ (.inl s) = .lam (.ind η s ls ps₁ hi.elim) mb₁ :=
      derivedProjMotives_self E η ηU s hi ls v ps₁ mb₁
    rw [hms0] at hrt ⊢
    exact WHRed.beta_defeq hE hΓ hrt
  exact .defeqDF hresBeta (.recrDF hRec hps hmsEq hminsEq hi.elim hmaj hresEq)

/-! ### Structural commutation of `derivedProjTerm` (`map`, `instL`, `subst`) and `IsStructure.projTerm` bridge -/

private theorem ctx_lam_map {ζ₁ ζ₂ : Sigs} {ℓ a b : Nat} (pre : ζ₁ ⟶ ζ₂)
    (e : Expr ζ₁ ℓ b) (Δ : Ctx ζ₁ ℓ a b) :
    (Ctx.lam e Δ).map pre = Ctx.lam (e.map pre) (Δ.map pre) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => simp [Ctx.lam, Ctx.map, Tele.foldr, ih]

private theorem projCaseVar_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} {ι : IndSig}
    (pre : ζ₁ ⟶ ζ₂) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (projCaseVar (ζ := ζ₁) (ℓ := ℓ) (n := n) s c fieldIdx).map pre =
      projCaseVar s c fieldIdx := by
  cases fieldIdx <;> simp [projCaseVar]

private theorem projCaseVar_instL {ζ : Sigs} {ℓ ℓ' n : Nat} {ι : IndSig}
    (σL : Param ℓ → Level ℓ') (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (projCaseVar (ζ := ζ) (ℓ := ℓ) (n := n) s c fieldIdx){σL} =
      projCaseVar s c fieldIdx := by
  cases fieldIdx <;> simp [projCaseVar]

private theorem projCaseVar_subst {ζ : Sigs} {ℓ m n : Nat} {ι : IndSig}
    (σ : Subst ζ ℓ m n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (projCaseVar s c fieldIdx).subst
        (((σ.liftN (ι.ctors s c).nfields).liftN (ι.ctors s c).nrecFields).liftN (ι.ctors s c).nrecFields) =
      projCaseVar s c fieldIdx := by
  cases fieldIdx with
  | inl f =>
    exact (ι.ctors s c).caseOrdinary_subst σ f
  | inr r =>
    exact (ι.ctors s c).caseRecursive_subst σ r

theorem derivedProjMotives_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (mb : Expr ζ₁ ℓ (n + 1)) (t : ι.SortIdx) :
    (derivedProjMotives E₁ η ηU s hi ls v ps mb t).map pre.sigs =
      derivedProjMotives E₂ (η.map pre.sigs) (ηU.map pre.sigs) s hi ls v
        (fun p => (ps p).map pre.sigs) (mb.map pre.sigs) t := by
  by_cases ht : t = .inl s
  · subst ht
    rw [derivedProjMotives_self, derivedProjMotives_self]
    dsimp only [Expr.map]
    congr 1; congr 1; exact funext fun i => hi.elim i
  · rw [derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht,
      derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht,
      ctx_lam_map, PUnit.type_map, Env.allMotiveTele_map pre]

theorem derivedProjMinors_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (mb : Expr ζ₁ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (t : ι.SortIdx) (d : Fin (ι.allNctors t)) :
    (derivedProjMinors E₁ η ηU s c hi ls v ps mb fieldIdx t d).map pre.sigs =
      derivedProjMinors E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls v
        (fun p => (ps p).map pre.sigs) (mb.map pre.sigs) fieldIdx t d := by
  have hms : (fun u => (derivedProjMotives E₁ η ηU s hi ls v ps mb u).map pre.sigs) =
      derivedProjMotives E₂ (η.map pre.sigs) (ηU.map pre.sigs) s hi ls v
        (fun p => (ps p).map pre.sigs) (mb.map pre.sigs) :=
    funext fun u => derivedProjMotives_map pre η ηU s hi ls v ps mb u
  cases t with
  | inl s' =>
    by_cases hs : s' = s
    · subst hs
      by_cases hd : d = c
      · subst hd
        rw [derivedProjMinors_self, derivedProjMinors_self, ctx_lam_map, projCaseVar_map]
        have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
          have := Env.get_map pre η; cases h1 : E₁.get η; rw [h1] at this; exact congrArg Entry.block this
        rw [hblk, ← hms, Inductive.caseTele_map]
      · simp only [derivedProjMinors, ↓reduceDIte, hd, ctx_lam_map, PUnit.unit_map,
          Env.allCaseTele_map pre, hms]
    · simp only [derivedProjMinors, hs, ↓reduceDIte, ctx_lam_map, PUnit.unit_map,
        Env.allCaseTele_map pre, hms]
  | inr a =>
    simp only [derivedProjMinors, ctx_lam_map, PUnit.unit_map, Env.allCaseTele_map pre, hms]

theorem derivedProjTerm_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (mb : Expr ζ₁ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (derivedProjTerm E₁ η ηU s c hi ls v ps mb fieldIdx maj).map pre.sigs =
      derivedProjTerm E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls v
        (fun p => (ps p).map pre.sigs) (mb.map pre.sigs) fieldIdx (maj.map pre.sigs) := by
  dsimp only [derivedProjTerm, Expr.map]
  congr 1
  · exact funext fun t => derivedProjMotives_map pre η ηU s hi ls v ps mb t
  · exact funext fun t => funext fun d => derivedProjMinors_map pre η ηU s c hi ls v ps mb fieldIdx t d
  · exact funext fun i => hi.elim i

theorem derivedProjMotives_instL {ℓ' : Nat} (σL : Param ℓ → Level ℓ')
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1)) (t : ι.SortIdx) :
    (derivedProjMotives E η ηU s hi ls v ps mb t){σL} =
      derivedProjMotives E η ηU s hi (fun j => (ls j){σL}) v{σL}
        (fun p => (ps p){σL}) mb{σL} t := by
  by_cases ht : t = .inl s
  · subst ht
    rw [derivedProjMotives_self, derivedProjMotives_self]
    dsimp only [InstLevel.inst, Expr.instL]
    congr 1; congr 1; exact funext fun i => hi.elim i
  · rw [derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht,
      derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht]
    simp only [Ctx.lam_instL, PUnit.type_instL, Env.allMotiveTele_instL]; rfl

theorem derivedProjMinors_instL {ℓ' : Nat} (σL : Param ℓ → Level ℓ')
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (t : ι.SortIdx) (d : Fin (ι.allNctors t)) :
    (derivedProjMinors E η ηU s c hi ls v ps mb fieldIdx t d){σL} =
      derivedProjMinors E η ηU s c hi (fun j => (ls j){σL}) v{σL}
        (fun p => (ps p){σL}) mb{σL} fieldIdx t d := by
  have hms : (derivedProjMotives E η ηU s hi ls v ps mb){σL} =
      derivedProjMotives E η ηU s hi (fun j => (ls j){σL}) v{σL}
        (fun p => (ps p){σL}) mb{σL} :=
    funext fun u => derivedProjMotives_instL E η ηU s σL hi ls v ps mb u
  cases t with
  | inl s' =>
    by_cases hs : s' = s
    · subst hs
      by_cases hd : d = c
      · subst hd
        rw [derivedProjMinors_self, derivedProjMinors_self]
        rw [Ctx.lam_instL, projCaseVar_instL, Inductive.caseTele_instL, hms]; rfl
      · simp only [derivedProjMinors, ↓reduceDIte, hd]
        rw [Ctx.lam_instL, PUnit.unit_instL, Env.allCaseTele_instL, hms]; rfl
    · simp only [derivedProjMinors, hs, ↓reduceDIte]
      rw [Ctx.lam_instL, PUnit.unit_instL, Env.allCaseTele_instL, hms]; rfl
  | inr a =>
    simp only [derivedProjMinors]
    rw [Ctx.lam_instL, PUnit.unit_instL, Env.allCaseTele_instL, hms]; rfl

theorem derivedProjTerm_instL {ℓ' : Nat} (σL : Param ℓ → Level ℓ')
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (derivedProjTerm E η ηU s c hi ls v ps mb fieldIdx maj){σL} =
      derivedProjTerm E η ηU s c hi (fun j => (ls j){σL}) v{σL}
        (fun p => (ps p){σL}) mb{σL} fieldIdx maj{σL} := by
  dsimp only [derivedProjTerm, InstLevel.inst, Expr.instL]
  congr 1
  · exact funext fun t => derivedProjMotives_instL E η ηU s σL hi ls v ps mb t
  · exact funext fun t => funext fun d => derivedProjMinors_instL E η ηU s c σL hi ls v ps mb fieldIdx t d
  · exact funext fun i => hi.elim i

theorem derivedProjMotives_subst {m : Nat} (σ : Subst ζ ℓ n m)
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1)) (t : ι.SortIdx) :
    (derivedProjMotives E η ηU s hi ls v ps mb t).subst σ =
      derivedProjMotives E η ηU s hi ls v (fun p => (ps p).subst σ) (mb.subst (Subst.lift σ)) t := by
  by_cases ht : t = .inl s
  · subst ht
    rw [derivedProjMotives_self, derivedProjMotives_self]
    dsimp only [Expr.subst]
    congr 1; congr 1; exact funext fun i => hi.elim i
  · rw [derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht,
      derivedProjMotives_other _ _ _ _ _ _ _ _ _ ht]
    rw [Ctx.lam_subst (σ := σ) (k := ι.allNindices t + 1) (E.allMotiveTele η ls ps t) (PUnit.type ηU v),
      PUnit.type_subst, Env.allMotiveTele_subst]

theorem derivedProjMinors_subst {m : Nat} (σ : Subst ζ ℓ n m)
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (t : ι.SortIdx) (d : Fin (ι.allNctors t)) :
    (derivedProjMinors E η ηU s c hi ls v ps mb fieldIdx t d).subst σ =
      derivedProjMinors E η ηU s c hi ls v (fun p => (ps p).subst σ) (mb.subst (Subst.lift σ)) fieldIdx t d := by
  have hms : (fun u => (derivedProjMotives E η ηU s hi ls v ps mb u).subst σ) =
      derivedProjMotives E η ηU s hi ls v (fun p => (ps p).subst σ) (mb.subst (Subst.lift σ)) :=
    funext fun u => derivedProjMotives_subst E η ηU s σ hi ls v ps mb u
  cases t with
  | inl s' =>
    by_cases hs : s' = s
    · subst hs
      by_cases hd : d = c
      · subst hd
        rw [derivedProjMinors_self, derivedProjMinors_self, Ctx.lam_subst₃,
          projCaseVar_subst, Inductive.caseTele_subst, hms]
      · simp only [derivedProjMinors, ↓reduceDIte, hd]
        rw [Ctx.lam_subst₃, PUnit.unit_subst, Env.allCaseTele_subst, hms]
    · simp only [derivedProjMinors, hs, ↓reduceDIte]
      rw [Ctx.lam_subst₃, PUnit.unit_subst, Env.allCaseTele_subst, hms]
  | inr a =>
    simp only [derivedProjMinors]
    rw [Ctx.lam_subst₃, PUnit.unit_subst, Env.allCaseTele_subst, hms]

theorem derivedProjTerm_subst {m : Nat} (σ : Subst ζ ℓ n m)
    (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (mb : Expr ζ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (derivedProjTerm E η ηU s c hi ls v ps mb fieldIdx maj).subst σ =
      derivedProjTerm E η ηU s c hi ls v (fun p => (ps p).subst σ)
        (mb.subst (Subst.lift σ)) fieldIdx (maj.subst σ) := by
  dsimp only [derivedProjTerm, Expr.subst]
  congr 1
  · exact funext fun t => derivedProjMotives_subst E η ηU s σ hi ls v ps mb t
  · exact funext fun t => funext fun d => derivedProjMinors_subst E η ηU s c σ hi ls v ps mb fieldIdx t d
  · exact funext fun i => hi.elim i

/-- Bridge between generalized `derivedProjTerm` and `IsStructure.projTerm`:
for any structure `hst`, `derivedProjTerm` for ordinary field `f` is definitionally equal to
`hst.projTerm η ls ps f maj` (via `Defeq.etaStruct`, `derivedProjTerm_congr`, and `derivedProjTerm_iota`). -/
theorem derivedProjTerm_defeq_structProj
    {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hst : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {mb : Expr ζ ℓ (n + 1)}
    (f : Fin (ι.ctors s c).nfields) {maj : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hRec : (E.get η).block.RecAllowed ls v)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps hst.no_indices.elim)
    (hmb : E[Γ.snoc (.ind η s ls ps hst.no_indices.elim)] ⊢ mb : .sort v)
    (hcaseEq : E[Γ ++ (E.get η).block.caseTele η ls ps
        (derivedProjMotives E η ηU s hst.no_indices ls v ps mb) s c] ⊢
      projCaseMotiveInst η s c ls ps mb ≡ projCaseFieldType E η s c ls ps (.inl f) : .sort v) :
    E[Γ] ⊢ derivedProjTerm E η ηU s c hst.no_indices ls v ps mb (.inl f) maj ≡
      hst.projTerm η ls ps f maj : mb.inst maj := by
  have hB := hE.inductiveWF η
  have hreb : E[Γ] ⊢ hst.rebuildTerm η ls ps maj : .ind η s ls ps hst.no_indices.elim :=
    hst.rebuildTerm_hasType hB hst.no_indices.elim hΓ hps hmaj
  have heta : E[Γ] ⊢ maj ≡ hst.rebuildTerm η ls ps maj : .ind η s ls ps hst.no_indices.elim :=
    (Defeq.etaStruct hst hps hmaj hreb).symm
  have hcongr := derivedProjTerm_congr E η ηU s c hE hU hst.ctor_unique hst.no_indices
    v (.inl f) hRec hΓ hps heta hmb hcaseEq hcaseEq
  have hiota := derivedProjTerm_iota E η ηU s c hE hU hst.ctor_unique hst.no_indices
    v (.inl f) hRec hΓ hps hreb hmb hcaseEq
  exact hcongr.trans (Defeq.retype hE hΓ hiota hcongr.right)

/-! ### Variable occurrence test (`Expr.mentions`) -/

/-- Decidable check whether variable `v : Var m` occurs free in `e : Expr ζ ℓ m`. -/
def _root_.Metalean.Expr.mentions {ζ : Sigs} {ℓ : Nat} : {m : Nat} → Var m → Expr ζ ℓ m → Bool
  | _, v, .var w => w == v
  | _, _, .sort _ => false
  | _, _, .const _ _ => false
  | _, v, .ind _ _ _ ps is =>
    (List.finRange _).any (fun p => (ps p).mentions v) ||
      (List.finRange _).any (fun i => (is i).mentions v)
  | _, v, .ctor _ _ _ _ ps fds recs =>
    (List.finRange _).any (fun p => (ps p).mentions v) ||
      (List.finRange _).any (fun f => (fds f).mentions v) ||
      (List.finRange _).any (fun r => (recs r).mentions v)
  | _, v, .recr _ _ _ _ ps ms mins is maj =>
    (List.finRange _).any (fun p => (ps p).mentions v) ||
      (List.finRange _).any (fun s => (ms (.inl s)).mentions v) ||
      (List.finRange _).any (fun a => (ms (.inr a)).mentions v) ||
      (List.finRange _).any (fun s => (List.finRange _).any (fun c => (mins (.inl s) c).mentions v)) ||
      (List.finRange _).any (fun a => (List.finRange _).any (fun c => (mins (.inr a) c).mentions v)) ||
      (List.finRange _).any (fun i => (is i).mentions v) ||
      maj.mentions v
  | _, v, .quot _ _ α r => α.mentions v || r.mentions v
  | _, v, .quotMk _ _ α r a => α.mentions v || r.mentions v || a.mentions v
  | _, v, .quotLift _ _ _ α r β f h a =>
    α.mentions v || r.mentions v || β.mentions v || f.mentions v || h.mentions v || a.mentions v
  | _, v, .quotInd _ _ α r β f a =>
    α.mentions v || r.mentions v || β.mentions v || f.mentions v || a.mentions v
  | _, v, .app f a => f.mentions v || a.mentions v
  | _, v, .lam t b => t.mentions v || b.mentions v.castSucc
  | _, v, .forallE t b => t.mentions v || b.mentions v.castSucc
  | _, v, .letE t val b => t.mentions v || val.mentions v || b.mentions v.castSucc

theorem _root_.Metalean.Expr.mentions_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ m : Nat} (v : Var m) (e : Expr ζ₁ ℓ m) :
    (e.map pre).mentions v = e.mentions v := by
  induction e with
  | var _ | sort _ | const _ _ => rfl
  | ind _ _ _ _ _ ihp ihi =>
    dsimp only [Expr.map, Expr.mentions]; simp only [ihp, ihi]
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    dsimp only [Expr.map, Expr.mentions]; simp only [ihp, ihf, ihr]
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihM =>
    dsimp only [Expr.map, Expr.mentions]; simp only [ihp, ihm, ihmin, ihi, ihM]
  | quot _ _ _ _ ihα ihr => dsimp only [Expr.map, Expr.mentions]; rw [ihα, ihr]
  | quotMk _ _ _ _ _ ihα ihr iha => dsimp only [Expr.map, Expr.mentions]; rw [ihα, ihr, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.map, Expr.mentions]; rw [ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    dsimp only [Expr.map, Expr.mentions]; rw [ihα, ihr, ihβ, ihf, iha]
  | app _ _ ihf iha => dsimp only [Expr.map, Expr.mentions]; rw [ihf, iha]
  | lam _ _ iht ihb => dsimp only [Expr.map, Expr.mentions]; rw [iht, ihb]
  | forallE _ _ iht ihb => dsimp only [Expr.map, Expr.mentions]; rw [iht, ihb]
  | letE _ _ _ iht ihv ihb => dsimp only [Expr.map, Expr.mentions]; rw [iht, ihv, ihb]

theorem _root_.Metalean.Expr.mentions_instL {ζ : Sigs} {ℓ ℓ' m : Nat} (σL : Param ℓ → Level ℓ')
    (v : Var m) (e : Expr ζ ℓ m) :
    e{σL}.mentions v = e.mentions v := by
  change (Expr.instL σL e).mentions v = e.mentions v
  induction e with
  | var _ | sort _ | const _ _ => rfl
  | ind _ _ _ _ _ ihp ihi =>
    dsimp only [Expr.instL, Expr.mentions]; simp only [ihp, ihi]
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    dsimp only [Expr.instL, Expr.mentions]; simp only [ihp, ihf, ihr]
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihM =>
    dsimp only [Expr.instL, Expr.mentions]; simp only [ihp, ihm, ihmin, ihi, ihM]
  | quot _ _ _ _ ihα ihr => dsimp only [Expr.instL, Expr.mentions]; rw [ihα, ihr]
  | quotMk _ _ _ _ _ ihα ihr iha => dsimp only [Expr.instL, Expr.mentions]; rw [ihα, ihr, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.instL, Expr.mentions]; rw [ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    dsimp only [Expr.instL, Expr.mentions]; rw [ihα, ihr, ihβ, ihf, iha]
  | app _ _ ihf iha => dsimp only [Expr.instL, Expr.mentions]; rw [ihf, iha]
  | lam _ _ iht ihb => dsimp only [Expr.instL, Expr.mentions]; rw [iht, ihb]
  | forallE _ _ iht ihb => dsimp only [Expr.instL, Expr.mentions]; rw [iht, ihb]
  | letE _ _ _ iht ihv ihb => dsimp only [Expr.instL, Expr.mentions]; rw [iht, ihv, ihb]

theorem _root_.Metalean.Expr.subst_eq_of_agrees_on_mentions {ζ : Sigs} {ℓ m n : Nat} (e : Expr ζ ℓ m)
    {σ₁ σ₂ : Subst ζ ℓ m n}
    (h : ∀ v : Var m, e.mentions v = true → σ₁ v = σ₂ v) :
    e.subst σ₁ = e.subst σ₂ := by
  have hlift : ∀ {k n' : Nat} {τ₁ τ₂ : Subst ζ ℓ k n'} {b : Expr ζ ℓ (k + 1)},
      (∀ v : Var k, b.mentions v.castSucc = true → τ₁ v = τ₂ v) →
      ∀ v : Var (k + 1), b.mentions v = true → Subst.lift τ₁ v = Subst.lift τ₂ v := by
    intro k n' τ₁ τ₂ b hb v hv
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]
    | cast w =>
      simp only [Subst.lift_castSucc]
      exact congrArg Expr.wk (hb w hv)
  induction e generalizing n with
  | var w => exact h w (by simp [Expr.mentions])
  | sort _ | const _ _ => rfl
  | ind _ _ _ _ _ ihp ihi =>
    dsimp only [Expr.subst]; congr 1
    · funext p; exact ihp p fun v hv => h v (by simp [Expr.mentions]; left; exact ⟨p, hv⟩)
    · funext i; exact ihi i fun v hv => h v (by simp [Expr.mentions]; right; exact ⟨i, hv⟩)
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    dsimp only [Expr.subst]; congr 1
    · funext p; exact ihp p fun v hv => h v (by simp [Expr.mentions]; left; left; exact ⟨p, hv⟩)
    · funext f; exact ihf f fun v hv => h v (by simp [Expr.mentions]; left; right; exact ⟨f, hv⟩)
    · funext r; exact ihr r fun v hv => h v (by simp [Expr.mentions]; right; exact ⟨r, hv⟩)
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihM =>
    dsimp only [Expr.subst]; congr 1
    · funext p; exact ihp p fun v hv => h v (by simp [Expr.mentions]; left; left; left; left; left; left; exact ⟨p, hv⟩)
    · funext t; cases t with
      | inl s => exact ihm (.inl s) fun v hv => h v (by simp [Expr.mentions]; left; left; left; left; left; right; exact ⟨s, hv⟩)
      | inr a => exact ihm (.inr a) fun v hv => h v (by simp [Expr.mentions]; left; left; left; left; right; exact ⟨a, hv⟩)
    · funext t c; cases t with
      | inl s => exact ihmin (.inl s) c fun v hv => h v (by simp [Expr.mentions]; left; left; left; right; exact ⟨s, c, hv⟩)
      | inr a => exact ihmin (.inr a) c fun v hv => h v (by simp [Expr.mentions]; left; left; right; exact ⟨a, c, hv⟩)
    · funext i; exact ihi i fun v hv => h v (by simp [Expr.mentions]; left; right; exact ⟨i, hv⟩)
    · exact ihM fun v hv => h v (by simp [Expr.mentions]; right; exact hv)
  | quot _ _ _ _ ihα ihr =>
    dsimp only [Expr.subst]; congr 1
    · exact ihα fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihr fun v hv => h v (by simp [Expr.mentions, hv])
  | quotMk _ _ _ _ _ ihα ihr iha =>
    dsimp only [Expr.subst]; congr 1
    · exact ihα fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihr fun v hv => h v (by simp [Expr.mentions, hv])
    · exact iha fun v hv => h v (by simp [Expr.mentions, hv])
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.subst]; congr 1
    · exact ihα fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihr fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihβ fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihf fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihh fun v hv => h v (by simp [Expr.mentions, hv])
    · exact iha fun v hv => h v (by simp [Expr.mentions, hv])
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    dsimp only [Expr.subst]; congr 1
    · exact ihα fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihr fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihβ fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihf fun v hv => h v (by simp [Expr.mentions, hv])
    · exact iha fun v hv => h v (by simp [Expr.mentions, hv])
  | app _ _ ihf iha =>
    dsimp only [Expr.subst]; congr 1
    · exact ihf fun v hv => h v (by simp [Expr.mentions, hv])
    · exact iha fun v hv => h v (by simp [Expr.mentions, hv])
  | lam _ _ iht ihb =>
    dsimp only [Expr.subst]; congr 1
    · exact iht fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihb (hlift fun v hv => h v (by simp [Expr.mentions, hv]))
  | forallE _ _ iht ihb =>
    dsimp only [Expr.subst]; congr 1
    · exact iht fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihb (hlift fun v hv => h v (by simp [Expr.mentions, hv]))
  | letE _ _ _ iht ihv ihb =>
    dsimp only [Expr.subst]; congr 1
    · exact iht fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihv fun v hv => h v (by simp [Expr.mentions, hv])
    · exact ihb (hlift fun v hv => h v (by simp [Expr.mentions, hv]))

/-! ### Canonical Derived Projection Motives, Terms, and `GenericProjOK` -/

/-- Canonical motive body for ordinary field `f` of unindexed single-constructor `(η, s, c)`:
substitutes `derivedProjTerm` for each earlier ordinary field mentioned by `fd.type`, and
a dummy variable for unmentioned earlier fields (which is ignored by `subst`). -/
def canonicalOrdProjMotive {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) : Expr ζ ℓ (n + 1) :=
  let I := (E.get η).block
  let fd := (I.ctors s c).ordinary f
  let psWk : Fin ι.nparams → Expr ζ ℓ (n + 1) := fun p => (ps p).wk
  let σ : Fin f.val → Expr ζ ℓ (n + 1) := fun j =>
    if fd.type.mentions ⟨ι.nparams + j.val, by omega⟩ then
      let jf : Fin (ι.ctors s c).nfields := ⟨j.val, by omega⟩
      let mbj := canonicalOrdProjMotive E η ηU s c hi ls psWk jf
      derivedProjTerm E η ηU s c hi ls ((I.ctors s c).ordinary jf).level{ls} psWk mbj
        (.inl jf) (.var (Fin.last n))
    else .var (Fin.last n)
  fd.type{ls}.subst (Fin.append psWk σ)
termination_by f.val

/-- Closed syntactic type of recursive field `r` in `I.params ++ ordinaryTele` at level `ι.nlevels`. -/
def recFieldBaseType {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (r : Fin (ι.ctors s c).nrecFields) :
    Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields) :=
  let I := (E.get η).block
  ((I.ctors s c).recursive r).instantiatedType I η Level.param
    (fun p => .var (p.castAdd (ι.ctors s c).nfields)) Subst.id

theorem recFieldBaseType_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields) :
    (recFieldBaseType E₁ η s c r).map pre.sigs =
      recFieldBaseType E₂ (η.map pre.sigs) s c r := by
  unfold recFieldBaseType
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    have := Env.get_map pre η; cases h1 : E₁.get η; rw [h1] at this; exact congrArg Entry.block this
  rw [RecField.instantiatedType_map, hblk]
  simp only [Inductive.map, Ctor.map, Subst.map_id]; rfl

theorem recFieldBaseType_instL_subst {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (r : Fin (ι.ctors s c).nrecFields)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) :
    (recFieldBaseType E η s c r){ls}.subst (Fin.append ps fds) =
      (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls ps (Fin.append ps fds) := by
  unfold recFieldBaseType
  rw [RecField.instantiatedType_instL, RecField.instantiatedType_subst]
  congr 1
  · funext p; change Fin.append ps fds (p.castAdd _) = ps p; rw [Fin.append_left]

/-- Canonical motive body for recursive field `r` of unindexed single-constructor `(η, s, c)`. -/
def canonicalRecProjMotive {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (r : Fin (ι.ctors s c).nrecFields) : Expr ζ ℓ (n + 1) :=
  let I := (E.get η).block
  let baseTy := recFieldBaseType E η s c r
  let psWk : Fin ι.nparams → Expr ζ ℓ (n + 1) := fun p => (ps p).wk
  let σ : Fin (ι.ctors s c).nfields → Expr ζ ℓ (n + 1) := fun j =>
    if baseTy.mentions ⟨ι.nparams + j.val, by omega⟩ then
      let mbj := canonicalOrdProjMotive E η ηU s c hi ls psWk j
      derivedProjTerm E η ηU s c hi ls ((I.ctors s c).ordinary j).level{ls} psWk mbj
        (.inl j) (.var (Fin.last n))
    else .var (Fin.last n)
  baseTy{ls}.subst (Fin.append psWk σ)

/-- Unified canonical motive body for ordinary or recursive field `fieldIdx`. -/
def canonicalProjMotive {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) : Expr ζ ℓ (n + 1) :=
  match fieldIdx with
  | .inl f => canonicalOrdProjMotive E η ηU s c hi ls ps f
  | .inr r => canonicalRecProjMotive E η ηU s c hi ls ps r

/-- Unified canonical derived projection term for `fieldIdx` on receiver `maj`. -/
def canonicalProjTerm {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  derivedProjTerm E η ηU s c hi ls v ps (canonicalProjMotive E η ηU s c hi ls ps fieldIdx) fieldIdx maj

theorem canonicalOrdProjMotive_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields) :
    (canonicalOrdProjMotive E₁ η ηU s c hi ls ps f).map pre.sigs =
      canonicalOrdProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls
        (fun p => (ps p).map pre.sigs) f := by
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    have := Env.get_map pre η; cases h1 : E₁.get η; rw [h1] at this; exact congrArg Entry.block this
  unfold canonicalOrdProjMotive
  dsimp only
  rw [Expr.map_subst, Expr.map_instL]
  have hty : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary f).type =
      ((((E₁.get η).block.ctors s c).ordinary f).type).map pre.sigs := by
    rw [hblk]; rfl
  rw [hty]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p =>
    simp only [Subst.map, Fin.append_left, Expr.map_wk]
  | right j =>
    simp only [Subst.map, Fin.append_right, Expr.mentions_map]
    split
    · have ih := canonicalOrdProjMotive_map pre η ηU s c hi ls (fun p => (ps p).wk) ⟨j.val, by omega⟩
      have hlv : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary ⟨j.val, by omega⟩).level =
          (((E₁.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level := by
        rw [hblk]; rfl
      have hpw : (fun p => ((ps p).wk).map pre.sigs) = fun p => ((ps p).map pre.sigs).wk :=
        funext fun p => Expr.map_wk pre.sigs (ps p)
      rw [derivedProjTerm_map, ih, hpw, hlv]; rfl
    · rfl
termination_by f.val

theorem canonicalProjMotive_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (canonicalProjMotive E₁ η ηU s c hi ls ps fieldIdx).map pre.sigs =
      canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls
        (fun p => (ps p).map pre.sigs) fieldIdx := by
  cases fieldIdx with
  | inl f => exact canonicalOrdProjMotive_map pre η ηU s c hi ls ps f
  | inr r =>
    have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
      have := Env.get_map pre η; cases h1 : E₁.get η; rw [h1] at this; exact congrArg Entry.block this
    simp only [canonicalProjMotive, canonicalRecProjMotive]
    rw [Expr.map_subst, Expr.map_instL, recFieldBaseType_map pre]
    congr 1
    funext v
    cases v using Fin.addCases with
    | left p => simp only [Subst.map, Fin.append_left, Expr.map_wk]
    | right j =>
      simp only [Subst.map, Fin.append_right, ← recFieldBaseType_map pre, Expr.mentions_map]
      split
      · have hlv : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary j).level =
            (((E₁.get η).block.ctors s c).ordinary j).level := by
          rw [hblk]; rfl
        have hpw : (fun p => ((ps p).wk).map pre.sigs) = fun p => ((ps p).map pre.sigs).wk :=
          funext fun p => Expr.map_wk pre.sigs (ps p)
        rw [derivedProjTerm_map, canonicalOrdProjMotive_map pre, hpw, hlv]; rfl
      · rfl

theorem canonicalProjTerm_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (canonicalProjTerm E₁ η ηU s c hi ls v ps fieldIdx maj).map pre.sigs =
      canonicalProjTerm E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls v
        (fun p => (ps p).map pre.sigs) fieldIdx (maj.map pre.sigs) := by
  simp only [canonicalProjTerm, derivedProjTerm_map, canonicalProjMotive_map]

theorem canonicalOrdProjMotive_instL {ζ : Sigs} (E : Env ζ) {ℓ ℓ' n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σL : Param ℓ → Level ℓ') (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (f : Fin (ι.ctors s c).nfields) :
    (canonicalOrdProjMotive E η ηU s c hi ls ps f){σL} =
      canonicalOrdProjMotive E η ηU s c hi (fun j => (ls j){σL}) (fun p => (ps p){σL}) f := by
  unfold canonicalOrdProjMotive
  dsimp only
  rw [Expr.instL_subst, Expr.instL_instL]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p => simp [Expr.wk]
  | right j =>
    simp only [InstLevel.inst, Fin.append_right]
    split
    · have ih := canonicalOrdProjMotive_instL E η ηU s c hi σL ls (fun p => (ps p).wk) ⟨j.val, by omega⟩
      have hpw : (fun p => ((ps p).wk){σL}) = fun p => ((ps p){σL}).wk :=
        funext fun p => by simp [Expr.wk]
      change (derivedProjTerm E η ηU s c hi ls
          (((E.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level{ls}
          (fun p => (ps p).wk)
          (canonicalOrdProjMotive E η ηU s c hi ls (fun p => (ps p).wk) ⟨j.val, by omega⟩)
          (.inl ⟨j.val, by omega⟩) (.var (Fin.last n))){σL} = _
      rw [derivedProjTerm_instL, ih, hpw, Level.inst_inst]; rfl
    · rfl
termination_by f.val

theorem canonicalProjMotive_instL {ζ : Sigs} (E : Env ζ) {ℓ ℓ' n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σL : Param ℓ → Level ℓ') (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (canonicalProjMotive E η ηU s c hi ls ps fieldIdx){σL} =
      canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) (fun p => (ps p){σL}) fieldIdx := by
  cases fieldIdx with
  | inl f => exact canonicalOrdProjMotive_instL E η ηU s c hi σL ls ps f
  | inr r =>
    simp only [canonicalProjMotive, canonicalRecProjMotive]
    rw [Expr.instL_subst, Expr.instL_instL]
    congr 1
    funext v
    cases v using Fin.addCases with
    | left p => simp [Expr.wk]
    | right j =>
      simp only [InstLevel.inst, Fin.append_right]
      split
      · have hpw : (fun p => ((ps p).wk){σL}) = fun p => ((ps p){σL}).wk :=
          funext fun p => by simp [Expr.wk]
        change (derivedProjTerm E η ηU s c hi ls
            (((E.get η).block.ctors s c).ordinary j).level{ls}
            (fun p => (ps p).wk)
            (canonicalOrdProjMotive E η ηU s c hi ls (fun p => (ps p).wk) j)
            (.inl j) (.var (Fin.last n))){σL} = _
        rw [derivedProjTerm_instL, canonicalOrdProjMotive_instL, hpw, Level.inst_inst]; rfl
      · rfl

theorem canonicalProjTerm_instL {ζ : Sigs} (E : Env ζ) {ℓ ℓ' n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σL : Param ℓ → Level ℓ') (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj){σL} =
      canonicalProjTerm E η ηU s c hi (fun j => (ls j){σL}) v{σL}
        (fun p => (ps p){σL}) fieldIdx maj{σL} := by
  simp only [canonicalProjTerm, derivedProjTerm_instL, canonicalProjMotive_instL]

theorem canonicalOrdProjMotive_subst {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σ : Subst ζ ℓ n m) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (f : Fin (ι.ctors s c).nfields) :
    (canonicalOrdProjMotive E η ηU s c hi ls ps f).subst (Subst.lift σ) =
      canonicalOrdProjMotive E η ηU s c hi ls (fun p => (ps p).subst σ) f := by
  unfold canonicalOrdProjMotive
  dsimp only
  rw [Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_lift]
  | right j =>
    simp only [Subst.comp, Fin.append_right]
    split
    · have ih := canonicalOrdProjMotive_subst E η ηU s c hi (Subst.lift σ) ls (fun p => (ps p).wk) ⟨j.val, by omega⟩
      have hpw : (fun p => (ps p).wk.subst (Subst.lift σ)) = fun p => ((ps p).subst σ).wk :=
        funext fun p => Expr.wk_subst_lift σ (ps p)
      rw [derivedProjTerm_subst, ih, hpw]
      dsimp only [Expr.subst]; rw [Subst.lift_last]
    · dsimp only [Expr.subst]; rw [Subst.lift_last]
termination_by f.val

theorem canonicalProjMotive_subst {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σ : Subst ζ ℓ n m) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (canonicalProjMotive E η ηU s c hi ls ps fieldIdx).subst (Subst.lift σ) =
      canonicalProjMotive E η ηU s c hi ls (fun p => (ps p).subst σ) fieldIdx := by
  cases fieldIdx with
  | inl f => exact canonicalOrdProjMotive_subst E η ηU s c hi σ ls ps f
  | inr r =>
    simp only [canonicalProjMotive, canonicalRecProjMotive]
    rw [Expr.subst_subst]
    congr 1
    funext v
    cases v using Fin.addCases with
    | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_lift]
    | right j =>
      simp only [Subst.comp, Fin.append_right]
      split
      · have hpw : (fun p => (ps p).wk.subst (Subst.lift σ)) = fun p => ((ps p).subst σ).wk :=
          funext fun p => Expr.wk_subst_lift σ (ps p)
        rw [derivedProjTerm_subst, canonicalOrdProjMotive_subst, hpw]
        dsimp only [Expr.subst]; rw [Subst.lift_last]
      · dsimp only [Expr.subst]; rw [Subst.lift_last]

theorem canonicalProjTerm_subst {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (σ : Subst ζ ℓ n m) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj).subst σ =
      canonicalProjTerm E η ηU s c hi ls v (fun p => (ps p).subst σ) fieldIdx (maj.subst σ) := by
  simp only [canonicalProjTerm, derivedProjTerm_subst, canonicalProjMotive_subst]

theorem canonicalProjTerm_rename {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ρ : Ren n m) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj).rename ρ =
      canonicalProjTerm E η ηU s c hi ls v (fun p => (ps p).rename ρ) fieldIdx (maj.rename ρ) := by
  have hren : ∀ (x : Expr ζ ℓ n), x.rename ρ = x.subst (fun v => .var (ρ v)) := fun x => by
    conv_lhs => rw [← Expr.subst_id x]
    rw [Expr.subst_rename]; rfl
  rw [hren, canonicalProjTerm_subst]
  simp only [← hren]

/-- Context-independent generic validity certificate for `canonicalProjTerm` in the generic
parameter context `I.params{ls}.snoc (I ls Subst.id)`, closed downward over mentioned earlier fields. -/
inductive GenericProjOK {ζ : Sigs} (E : Env ζ) {ℓ : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    (ls : Fin ι.nlevels → Level ℓ) :
    Level ℓ → (Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) → Prop where
  | inl {v : Level ℓ} {f : Fin (ι.ctors s c).nfields}
      (punitBlock : (E.get ηU).block = PUnit.block)
      (ctorUnique : ∀ d : Fin (ι.nctors s), d = c)
      (recAllowed : (E.get η).block.RecAllowed ls v)
      (motiveTyped : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E η ηU s c hi ls Subst.id (.inl f) : .sort v)
      (caseEq : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E η ηU s hi ls v Subst.id
            (canonicalProjMotive E η ηU s c hi ls Subst.id (.inl f))) s c] ⊢
        projCaseMotiveInst η s c ls Subst.id (canonicalProjMotive E η ηU s c hi ls Subst.id (.inl f)) ≡
          projCaseFieldType E η s c ls Subst.id (.inl f) : .sort v)
      (earlier : ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
        ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)) :
      GenericProjOK E η ηU s c hi ls v (.inl f)
  | inr {v : Level ℓ} {r : Fin (ι.ctors s c).nrecFields}
      (punitBlock : (E.get ηU).block = PUnit.block)
      (ctorUnique : ∀ d : Fin (ι.nctors s), d = c)
      (recAllowed : (E.get η).block.RecAllowed ls v)
      (motiveTyped : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E η ηU s c hi ls Subst.id (.inr r) : .sort v)
      (caseEq : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E η ηU s hi ls v Subst.id
            (canonicalProjMotive E η ηU s c hi ls Subst.id (.inr r))) s c] ⊢
        projCaseMotiveInst η s c ls Subst.id (canonicalProjMotive E η ηU s c hi ls Subst.id (.inr r)) ≡
          projCaseFieldType E η s c ls Subst.id (.inr r) : .sort v)
      (earlier : ∀ (j : Fin (ι.ctors s c).nfields),
        ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)) :
      GenericProjOK E η ηU s c hi ls v (.inr r)

namespace GenericProjOK

theorem mk {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (punitBlock : (E.get ηU).block = PUnit.block)
    (ctorUnique : ∀ d : Fin (ι.nctors s), d = c)
    (recAllowed : (E.get η).block.RecAllowed ls v)
    (motiveTyped : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx : .sort v)
    (caseEq : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c] ⊢
      projCaseMotiveInst η s c ls Subst.id (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx) ≡
        projCaseFieldType E η s c ls Subst.id fieldIdx : .sort v)
    (earlier : match fieldIdx with
      | .inl f =>
        ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
          ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)
      | .inr r =>
        ∀ (j : Fin (ι.ctors s c).nfields),
          ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)) :
    GenericProjOK E η ηU s c hi ls v fieldIdx := by
  cases fieldIdx with
  | inl f => exact .inl punitBlock ctorUnique recAllowed motiveTyped caseEq earlier
  | inr r => exact .inr punitBlock ctorUnique recAllowed motiveTyped caseEq earlier

theorem punitBlock {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) : (E.get ηU).block = PUnit.block := by
  cases h with
  | inl h1 _ _ _ _ _ => exact h1
  | inr h1 _ _ _ _ _ => exact h1

theorem ctorUnique {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) : ∀ d : Fin (ι.nctors s), d = c := by
  cases h with
  | inl _ h2 _ _ _ _ => exact h2
  | inr _ h2 _ _ _ _ => exact h2

theorem recAllowed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) : (E.get η).block.RecAllowed ls v := by
  cases h with
  | inl _ _ h3 _ _ _ => exact h3
  | inr _ _ h3 _ _ _ => exact h3

theorem motiveTyped {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx : .sort v := by
  cases h with
  | inl _ _ _ h4 _ _ => exact h4
  | inr _ _ _ h4 _ _ => exact h4

theorem caseEq {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c] ⊢
      projCaseMotiveInst η s c ls Subst.id (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx) ≡
        projCaseFieldType E η s c ls Subst.id fieldIdx : .sort v := by
  cases h with
  | inl _ _ _ _ h5 _ => exact h5
  | inr _ _ _ _ h5 _ => exact h5

theorem earlier {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    match fieldIdx with
    | .inl f =>
      ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
        ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)
    | .inr r =>
      ∀ (j : Fin (ι.ctors s c).nfields),
        ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j) := by
  cases h with
  | inl _ _ _ _ _ h6 => exact h6
  | inr _ _ _ _ _ h6 => exact h6

private theorem generic_ctx_wf {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls}] ⊢ ok := by
  have hparams := (hE.inductiveWF η).params.instLevel (Q := fun _ => True) ls fun _ => trivial
  simpa using hparams.appendCtxWF (Γ := .nil) .nil

private theorem generic_ps_typed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
        (E.get η).block.paramType ls Subst.id p := by
  intro p
  have hΓ₀ := generic_ctx_wf (η := η) hE ls
  have hvar := hΓ₀.var p
  rw [← Ctx.get_instL] at hvar
  rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
  exact hvar

theorem level_unique {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v₁ v₂ : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E)
    (h1 : GenericProjOK E η ηU s c hi ls v₁ fieldIdx)
    (h2 : GenericProjOK E η ηU s c hi ls v₂ fieldIdx) : v₁ = v₂ := by
  have hΓ₀ := generic_ctx_wf (η := η) hE ls
  have hind : E[(E.get η).block.params{ls}] ⊢ .ind η s ls Subst.id hi.elim :
      .sort (E.get η).block.level{ls} :=
    .indDF (generic_ps_typed hE ls) hi.elim
  exact TypeEq.sort_inj hE (hΓ₀.snoc ⟨_, hind⟩)
    (Defeq.uniqTy hE (hΓ₀.snoc ⟨_, hind⟩) h1.motiveTyped h2.motiveTyped)

theorem map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.as ⟶ E₂.as)
    {ℓ : Nat} {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {ηU : Head ζ₁ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E₁ η ηU s c hi ls v fieldIdx) :
    GenericProjOK E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls v fieldIdx := by
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    have := Env.get_map pre η; cases h1 : E₁.get η; rw [h1] at this; exact congrArg Entry.block this
  have hUblk : (E₂.get (ηU.map pre.sigs)).block = PUnit.block := by
    have h1 := Env.get_map pre ηU
    have h2 : (E₂.get (ηU.map pre.sigs)).block = (E₁.get ηU).block.map pre.sigs := by
      cases he : E₁.get ηU; rw [he] at h1; exact congrArg Entry.block h1
    rw [h2, h.punitBlock]
    simp only [Inductive.map, PUnit.block]; congr 1
    · funext s₀ c₀; cases s₀ with | mk sv hs => cases c₀ with | mk cv hc =>
      have : sv = 0 := by omega
      have : cv = 0 := by omega
      subst_vars; simp only [PUnit.ctorDecl, Ctor.map]; congr 1 <;> (funext f; exact f.elim0)
    · funext a; exact a.elim0
  have hrec : (E₂.get (η.map pre.sigs)).block.RecAllowed ls v := by
    rw [hblk]
    rcases h.recAllowed with hs | hl
    · left
      rcases hs with ⟨hnn, hcu, hf⟩
      refine .intro hnn hcu fun s₀ c₀ => ⟨fun f => ?_, (hf s₀ c₀).2⟩
      rcases (hf s₀ c₀).1 f with h0 | ⟨i, hi_var⟩
      · exact Or.inl h0
      · right; refine ⟨i, ?_⟩
        simp only [Inductive.map, Ctor.map]
        cases hti : (((E₁.get η).block.ctors s₀ c₀).targetIndices i) <;> simp [hti, Expr.isVar] at hi_var ⊢
        exact hi_var
    · right; exact hl
  have hm : E₂[(E₂.get (η.map pre.sigs)).block.params{ls}.snoc (.ind (η.map pre.sigs) s ls Subst.id hi.elim)] ⊢
      canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls Subst.id fieldIdx : .sort v := by
    have hm := h.motiveTyped.map pre
    rw [canonicalProjMotive_map pre] at hm
    have hpsId : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ₁ ℓ ι.nparams ι.nparams) p).map pre.sigs) = Subst.id := by
      funext p; rfl
    have hctx : (((E₁.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)).map pre.sigs) =
        (E₂.get (η.map pre.sigs)).block.params{ls}.snoc (.ind (η.map pre.sigs) s ls Subst.id hi.elim) := by
      rw [hblk]
      change (((E₁.get η).block.params{ls}).map pre.sigs).snoc ((Expr.ind η s ls Subst.id hi.elim).map pre.sigs) = _
      rw [Ctx.map_instL]
      refine congrArg₂ Tele.snoc rfl ?_
      dsimp only [Expr.map]; rw [hpsId]
      congr 1; exact funext fun i => hi.elim i
    rw [hctx, hpsId] at hm
    exact hm
  have hc : E₂[(E₂.get (η.map pre.sigs)).block.params{ls} ++ (E₂.get (η.map pre.sigs)).block.caseTele (η.map pre.sigs) ls Subst.id
      (derivedProjMotives E₂ (η.map pre.sigs) (ηU.map pre.sigs) s hi ls v Subst.id
        (canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls Subst.id fieldIdx)) s c] ⊢
      projCaseMotiveInst (η.map pre.sigs) s c ls Subst.id
        (canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls Subst.id fieldIdx) ≡
      projCaseFieldType E₂ (η.map pre.sigs) s c ls Subst.id fieldIdx : .sort v := by
    have hc := h.caseEq.map pre
    have hpsId : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ₁ ℓ ι.nparams ι.nparams) p).map pre.sigs) = Subst.id := by
      funext p; rfl
    have hctx : (((E₁.get η).block.params{ls} ++ (E₁.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E₁ η ηU s hi ls v Subst.id
          (canonicalProjMotive E₁ η ηU s c hi ls Subst.id fieldIdx)) s c).map pre.sigs) =
        (E₂.get (η.map pre.sigs)).block.params{ls} ++ (E₂.get (η.map pre.sigs)).block.caseTele (η.map pre.sigs) ls Subst.id
          (derivedProjMotives E₂ (η.map pre.sigs) (ηU.map pre.sigs) s hi ls v Subst.id
            (canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls Subst.id fieldIdx)) s c := by
      rw [Ctx.map_append, hblk]
      simp only [Inductive.map, Ctx.map_instL, Inductive.caseTele_map, hpsId]
      congr 2; funext t; rw [derivedProjMotives_map pre, canonicalProjMotive_map pre, hpsId]
    have hlhs : (projCaseMotiveInst η s c ls Subst.id
        (canonicalProjMotive E₁ η ηU s c hi ls Subst.id fieldIdx)).map pre.sigs =
        projCaseMotiveInst (η.map pre.sigs) s c ls Subst.id
          (canonicalProjMotive E₂ (η.map pre.sigs) (ηU.map pre.sigs) s c hi ls Subst.id fieldIdx) := by
      unfold projCaseMotiveInst
      rw [Expr.map_inst, Expr.map_subst, canonicalProjMotive_map pre, hpsId]
      congr 1
      · congr 1
        funext w; cases w using Fin.lastCases with
        | last => simp [Subst.map, Subst.lift_last]
        | cast u => simp [Subst.map, Subst.lift_castSucc]
      · dsimp only [projCaseMajor, Expr.map]
        simp only [CtorSig.caseParams_map, CtorSig.caseOrdinary_map, CtorSig.caseRecursive_map, hpsId]
    have hrhs : (projCaseFieldType E₁ η s c ls Subst.id fieldIdx).map pre.sigs =
        projCaseFieldType E₂ (η.map pre.sigs) s c ls Subst.id fieldIdx := by
      cases fieldIdx with
      | inl f =>
        change ((((E₁.get η).block.ctors s c).ordinaryFieldExpr ls
          ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary f).map pre.sigs) = _
        rw [Ctor.ordinaryFieldExpr_map]
        simp only [projCaseFieldType, hblk, Inductive.map, CtorSig.caseParams_map,
          CtorSig.caseOrdinary_map, hpsId]; rfl
      | inr r =>
        change ((((E₁.get η).block.ctors s c).recursiveFieldExpr (E₁.get η).block η ls
          ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary r).map pre.sigs) = _
        rw [Ctor.recursiveFieldExpr_map]
        simp only [projCaseFieldType, hblk, Inductive.map, CtorSig.caseParams_map,
          CtorSig.caseOrdinary_map, hpsId]; rfl
    rw [hctx, hlhs, hrhs] at hc
    exact hc
  cases h with
  | @inl _ f _ hcu _ _ _ hearl =>
    refine .inl hUblk hcu hrec hm hc fun j hj hment => ?_
    have hment₁ : (((E₁.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
      have hty : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary f).type =
          ((((E₁.get η).block.ctors s c).ordinary f).type).map pre.sigs := by rw [hblk]; rfl
      rw [hty, Expr.mentions_map] at hment
      exact hment
    have hlv : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary j).level =
        (((E₁.get η).block.ctors s c).ordinary j).level := by rw [hblk]; rfl
    rw [hlv]
    exact (hearl j hj hment₁).map pre
  | @inr _ r _ hcu _ _ _ hearl =>
    refine .inr hUblk hcu hrec hm hc fun j hment => ?_
    have hment₁ : (recFieldBaseType E₁ η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
      rw [← recFieldBaseType_map pre η s c r, Expr.mentions_map] at hment
      exact hment
    have hlv : (((E₂.get (η.map pre.sigs)).block.ctors s c).ordinary j).level =
        (((E₁.get η).block.ctors s c).ordinary j).level := by rw [hblk]; rfl
    rw [hlv]
    exact (hearl j hment₁).map pre
termination_by match fieldIdx with | .inl f => f.val | .inr _ => (ι.ctors s c).nfields

theorem instL {ζ : Sigs} {E : Env ζ} {ℓ ℓ' : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    (σL : Param ℓ → Level ℓ') {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    GenericProjOK E η ηU s c hi (fun j => (ls j){σL}) v{σL} fieldIdx := by
  have hrec : (E.get η).block.RecAllowed (fun j => (ls j){σL}) v{σL} := by
    rcases h.recAllowed with hs | hl
    · left; exact hs
    · right
      intro ν
      have h1 := hl (Level.eval ν ∘ σL)
      have hcomp : (Level.eval (Level.eval ν ∘ σL)) ∘ ls =
          Level.eval ν ∘ fun j => (ls j){σL} :=
        funext fun j => (Level.eval_inst σL ν (ls j)).symm
      simpa only [Level.eval_imax, Level.eval_inst, hcomp] using h1
  have hm : E[(E.get η).block.params{fun j => (ls j){σL}}.snoc (.ind η s (fun j => (ls j){σL}) Subst.id hi.elim)] ⊢
      canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx : .sort v{σL} := by
    have hm := h.motiveTyped.instLevel σL
    have hpsId : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p){σL}) = Subst.id := by
      funext p; rfl
    rw [canonicalProjMotive_instL, hpsId] at hm
    have hctx : (((E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim))){σL} =
        (E.get η).block.params{fun j => (ls j){σL}}.snoc (.ind η s (fun j => (ls j){σL}) Subst.id hi.elim) := by
      change (((E.get η).block.params{ls}){σL}).snoc ((Expr.ind η s ls Subst.id hi.elim){σL}) = _
      rw [Ctx.instL_instL]
      refine congrArg₂ Tele.snoc rfl ?_
      dsimp only [InstLevel.inst, Expr.instL]
      congr 1; exact funext fun i => hi.elim i
    rw [hctx] at hm
    exact hm
  have hc : E[(E.get η).block.params{fun j => (ls j){σL}} ++ (E.get η).block.caseTele η (fun j => (ls j){σL}) Subst.id
      (derivedProjMotives E η ηU s hi (fun j => (ls j){σL}) v{σL} Subst.id
        (canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx)) s c] ⊢
      projCaseMotiveInst η s c (fun j => (ls j){σL}) Subst.id
        (canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx) ≡
      projCaseFieldType E η s c (fun j => (ls j){σL}) Subst.id fieldIdx : .sort v{σL} := by
    have hc := h.caseEq.instLevel σL
    have hpsId : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p){σL}) = Subst.id := by
      funext p; rfl
    have hctx : (((E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c)){σL} =
        (E.get η).block.params{fun j => (ls j){σL}} ++ (E.get η).block.caseTele η (fun j => (ls j){σL}) Subst.id
          (derivedProjMotives E η ηU s hi (fun j => (ls j){σL}) v{σL} Subst.id
            (canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx)) s c := by
      rw [Ctx.instL_append, Ctx.instL_instL, Inductive.caseTele_instL]
      congr 1
      have hms : (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)){σL} =
          derivedProjMotives E η ηU s hi (fun j => (ls j){σL}) v{σL} Subst.id
            (canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx) :=
        funext fun t => by
          change (derivedProjMotives E η ηU s hi ls v Subst.id
            (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx) t){σL} = _
          rw [derivedProjMotives_instL, canonicalProjMotive_instL, hpsId]
      rw [hms]; rfl
    have hcp : (fun i => ((ι.ctors s c).caseParams (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) i){σL}) =
        (ι.ctors s c).caseParams Subst.id := by
      funext i; rw [CtorSig.caseParams_instL]; exact congrArg (fun ps => (ι.ctors s c).caseParams ps i) hpsId
    have hco : (fun i => ((ι.ctors s c).caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := ι.nparams) i){σL}) =
        (ι.ctors s c).caseOrdinary := by
      funext i; exact (ι.ctors s c).caseOrdinary_instL (ls' := σL) i
    have hcr : (fun i => ((ι.ctors s c).caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := ι.nparams) i){σL}) =
        (ι.ctors s c).caseRecursive := by
      funext i; exact (ι.ctors s c).caseRecursive_instL (ls' := σL) i
    have hlhs : (projCaseMotiveInst η s c ls Subst.id
        (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)){σL} =
        projCaseMotiveInst η s c (fun j => (ls j){σL}) Subst.id
          (canonicalProjMotive E η ηU s c hi (fun j => (ls j){σL}) Subst.id fieldIdx) := by
      unfold projCaseMotiveInst
      rw [Expr.instL_inst, Expr.instL_subst, canonicalProjMotive_instL, hpsId]
      congr 1
      · congr 1
        funext w; cases w using Fin.lastCases with
        | last => simp [InstLevel.inst, Subst.lift_last]
        | cast u => simp [InstLevel.inst, Subst.lift_castSucc, Expr.wk]
      · unfold projCaseMajor
        dsimp only [InstLevel.inst, Expr.instL]
        exact congr (congr (congrArg (Expr.ctor η s c (fun a => Level.inst σL (ls a))) hcp) hco) hcr
    have hrhs : (projCaseFieldType E η s c ls Subst.id fieldIdx){σL} =
        projCaseFieldType E η s c (fun j => (ls j){σL}) Subst.id fieldIdx := by
      cases fieldIdx with
      | inl f =>
        change ((((E.get η).block.ctors s c).ordinaryFieldExpr ls
          ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary f){σL}) = _
        rw [Ctor.ordinaryFieldExpr_instL]
        exact congrArg₂ (fun ps' fds' => ((E.get η).block.ctors s c).ordinaryFieldExpr
          (fun j => (ls j){σL}) ps' fds' f) hcp hco
      | inr r =>
        change ((((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls
          ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary r){σL}) = _
        rw [Ctor.recursiveFieldExpr_instL]
        exact congrArg₂ (fun ps' fds' => ((E.get η).block.ctors s c).recursiveFieldExpr
          (E.get η).block η (fun j => (ls j){σL}) ps' fds' r) hcp hco
    rw [hctx, hlhs, hrhs] at hc
    exact hc
  cases h with
  | @inl _ f hpu hcu _ _ _ hearl =>
    exact .inl hpu hcu hrec hm hc fun j hj hment => by
      simpa only [Level.inst_inst] using (hearl j hj hment).instL σL
  | @inr _ r hpu hcu _ _ _ hearl =>
    exact .inr hpu hcu hrec hm hc fun j hment => by
      simpa only [Level.inst_inst] using (hearl j hment).instL σL
termination_by match fieldIdx with | .inl f => f.val | .inr _ => (ι.ctors s c).nfields

private theorem subst_motiveTyped {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E η ηU s c hi ls v fieldIdx)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢
      canonicalProjMotive E η ηU s c hi ls ps fieldIdx : .sort v := by
  have hind : E[Γ] ⊢ .ind η s ls ps hi.elim : .sort (E.get η).block.level{ls} := .indDF hps hi.elim
  have hΓ' : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢ ok := hΓ.snoc ⟨_, hind⟩
  have hσp : E[Γ.snoc (.ind η s ls ps hi.elim)] ⊢
      Subst.lift ps ⊣ (E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim) := by
    intro w
    cases w using Fin.lastCases with
    | last =>
      have hv := hΓ'.var (Fin.last n)
      simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift] at hv ⊢
      have heq : (Expr.ind η s ls Subst.id hi.elim).subst ps = .ind η s ls ps hi.elim := by
        dsimp only [Expr.subst]; congr 1; exact funext fun i => hi.elim i
      rwa [heq]
    | cast p =>
      have hp := (Inductive.paramSubstEq hps p).wk (.ind η s ls ps hi.elim)
      simpa [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift] using hp
  have hs := h.motiveTyped.substitution hσp
  rw [canonicalProjMotive_subst] at hs
  exact hs

private theorem substWF_liftN {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hΔ : TeleWF E (fun _ => True) Γ₁ Δ) (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) (hΓ₂ : E[Γ₂] ⊢ ok) :
    E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ ok ∧ E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ Γ₁ ++ Δ := by
  induction Δ using Tele.addInduction with
  | nil => exact ⟨hΓ₂, hσ⟩
  | snoc m Δ₀ t ih =>
    have .snoc hΔ₀ ⟨u, _, ht⟩ := hΔ
    obtain ⟨hΓ', hσ'⟩ := ih hΔ₀
    have ht' : E[Γ₂ ++ Ctx.substN σ m Δ₀] ⊢ t.subst (σ.liftN m) : .sort u := ht.substitution hσ'
    have hΓ'' : E[(Γ₂ ++ Ctx.substN σ m Δ₀).snoc (t.subst (σ.liftN m))] ⊢ ok := hΓ'.snoc ⟨_, ht'⟩
    refine ⟨hΓ'', fun w => ?_⟩
    cases w using Fin.lastCases with
    | last =>
      have hv := hΓ''.var (Fin.last (b + m))
      simpa [Subst.liftN, Subst.lift_last, Ctx.substN, Ctx.get_last, Expr.wk_subst_lift] using hv
    | cast v =>
      have hv := (hσ' v).wk (t.subst (σ.liftN m))
      simpa [Subst.liftN, Subst.lift_castSucc, Ctx.substN, Ctx.get, Expr.wk_subst_lift] using hv

private theorem teleWF_append_inv {ζ : Sigs} {E : Env ζ} {ℓ a b c : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h : TeleWF E P Γ (Δ₁ ++ Δ₂)) : TeleWF E P Γ Δ₁ ∧ TeleWF E P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨h, .nil⟩
  | snoc Δ₂ t ih =>
    have .snoc h' ht := h
    obtain ⟨h1, h2⟩ := ih h'
    exact ⟨h1, .snoc h2 (by rwa [Tele.append_assoc])⟩

private theorem subst_caseEq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hi ls v fieldIdx)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ ++ (E.get η).block.caseTele η ls ps
      (derivedProjMotives E η ηU s hi ls v ps
        (canonicalProjMotive E η ηU s c hi ls ps fieldIdx)) s c] ⊢
      projCaseMotiveInst η s c ls ps (canonicalProjMotive E η ηU s c hi ls ps fieldIdx) ≡
      projCaseFieldType E η s c ls ps fieldIdx : .sort v := by
  have hB := hE.inductiveWF η
  have hσp : E[Γ] ⊢ ps ⊣ (E.get η).block.params{ls} := Inductive.paramSubstEq hps
  have hΓ₀ := generic_ctx_wf (η := η) hE ls
  have hps₀ := generic_ps_typed (η := η) hE ls
  have hms₀ := derivedProjMotives_typed E η ηU s hB h.punitBlock hi v hΓ₀ hps₀ h.motiveTyped
  have hcaseWF : TeleWF E (fun _ => True) ((E.get η).block.params{ls})
      ((E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c) := by
    simpa [Env.allCaseTele_inl] using hB.allCaseTele (.inl s) c hΓ₀ hps₀ hms₀
  obtain ⟨hfieldWF, hihWF⟩ := teleWF_append_inv hcaseWF
  obtain ⟨hordWF, hrecWF⟩ := teleWF_append_inv hfieldWF
  obtain ⟨hΓ1, hσ1⟩ := substWF_liftN hordWF hσp hΓ
  obtain ⟨hΓ2, hσ2⟩ := substWF_liftN hrecWF hσ1 hΓ1
  rw [Tele.append_assoc] at hσ2
  obtain ⟨_, hσ3⟩ := substWF_liftN hihWF hσ2 hΓ2
  let σ3 : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
      (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
    Subst.liftN (Subst.liftN (Subst.liftN ps (ι.ctors s c).nfields) (ι.ctors s c).nrecFields) (ι.ctors s c).nrecFields
  have htele : Ctx.substN₃ ps (ι.ctors s c).nfields (ι.ctors s c).nrecFields (ι.ctors s c).nrecFields
      ((E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c) =
      (E.get η).block.caseTele η ls ps
        (derivedProjMotives E η ηU s hi ls v ps
          (canonicalProjMotive E η ηU s c hi ls ps fieldIdx)) s c := by
    rw [Inductive.caseTele_subst]
    congr 1; funext t; rw [derivedProjMotives_subst, canonicalProjMotive_subst]; rfl
  have hsub : E[Γ ++ (E.get η).block.caseTele η ls ps
      (derivedProjMotives E η ηU s hi ls v ps
        (canonicalProjMotive E η ηU s c hi ls ps fieldIdx)) s c] ⊢
      σ3 ⊣
      (E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c := by
    rw [Inductive.caseTele, Ctor.fieldTele, Ctx.substN₃_append, Ctx.substN₂_append] at htele
    rw [← htele]
    simpa only [Inductive.caseTele, Ctor.fieldTele, Tele.append_assoc] using hσ3
  have hs := h.caseEq.substitution hsub
  have hcp : (fun p => ((ι.ctors s c).caseParams (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).subst σ3) =
      (ι.ctors s c).caseParams ps := by
    funext p
    exact (ι.ctors s c).caseParams_subst Subst.id ps p
  have hco : (fun f => ((ι.ctors s c).caseOrdinary (ζ₁ := ζ) (ℓ := ℓ) (n := ι.nparams) f).subst σ3) =
      (ι.ctors s c).caseOrdinary := by
    funext f; exact (ι.ctors s c).caseOrdinary_subst ps f
  have hcr : (fun r => ((ι.ctors s c).caseRecursive (ζ₁ := ζ) (ℓ := ℓ) (n := ι.nparams) r).subst σ3) =
      (ι.ctors s c).caseRecursive := by
    funext r; exact (ι.ctors s c).caseRecursive_subst ps r
  have hlhs : (projCaseMotiveInst η s c ls Subst.id
      (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)).subst σ3 =
      projCaseMotiveInst η s c ls ps (canonicalProjMotive E η ηU s c hi ls ps fieldIdx) := by
    unfold projCaseMotiveInst
    rw [Expr.inst_subst, Expr.subst_subst]
    congr 1
    · have hpsEq : ps = fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).subst ps :=
        funext fun p => rfl
      conv_rhs => rw [hpsEq, ← canonicalProjMotive_subst E η ηU s c hi ps ls Subst.id fieldIdx]
      rw [Expr.subst_subst]
      congr 1
      funext w; cases w using Fin.lastCases with
      | last => simp [Subst.comp, Subst.lift_last]
      | cast u =>
        simp only [Subst.comp, Subst.lift_castSucc, Expr.wk_subst_lift]
        have hu : (Expr.var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields
            (Ren.wkN (ι.ctors s c).nfields u)))).subst σ3 =
            (((ps u).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields := by
          simpa [Ren.wkN, CtorSig.caseParams, CtorSig.fieldParams, Subst.id] using congrFun hcp u
        change (((Expr.var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields
            (Ren.wkN (ι.ctors s c).nfields u)))).subst σ3).wk) = _
        rw [hu]
        have hwk : (((ps u).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
            (ps u).subst (fun w => .var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields
              (Ren.wkN (ι.ctors s c).nfields w)))) := by
          rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, Expr.subst_subst]
          rfl
        rw [hwk]
    · dsimp only [projCaseMajor, Expr.subst]
      rw [hcp, hco, hcr]
  have hrhs : (projCaseFieldType E η s c ls Subst.id fieldIdx).subst σ3 =
      projCaseFieldType E η s c ls ps fieldIdx := by
    cases fieldIdx with
    | inl f =>
      change ((((E.get η).block.ctors s c).ordinaryFieldExpr ls
        ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary f).subst σ3) = _
      rw [Ctor.ordinaryFieldExpr_subst, hcp, hco]; rfl
    | inr r =>
      change ((((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls
        ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary r).subst σ3) = _
      rw [Ctor.recursiveFieldExpr_subst, hcp, hco]; rfl
  rwa [hlhs, hrhs] at hs

private theorem expr_wk_eq_subst {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.wk = e.subst Subst.wk := by
  rw [← Expr.subst_id e, Expr.subst_wk]

theorem generic_hasType {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hi ls v fieldIdx) :
    E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      canonicalProjTerm E η ηU s c hi ls v (fun p => (Subst.id p).wk) fieldIdx (.var (Fin.last ι.nparams)) :
      canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx := by
  have hΓ₀ := generic_ctx_wf (η := η) hE ls
  have hps₀ := generic_ps_typed (η := η) hE ls
  have hind : E[(E.get η).block.params{ls}] ⊢ .ind η s ls Subst.id hi.elim :
      .sort (E.get η).block.level{ls} := .indDF hps₀ hi.elim
  have hΓ₁ : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢ ok :=
    hΓ₀.snoc ⟨_, hind⟩
  have hps₁ : ∀ p, E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk :
      (E.get η).block.paramType ls (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk) p := by
    intro p
    have h1 := (hps₀ p).wk (.ind η s ls Subst.id hi.elim)
    rw [expr_wk_eq_subst ((E.get η).block.paramType ls Subst.id p), Inductive.paramType_subst] at h1
    have hpw : (fun q : Fin ι.nparams => (Subst.id q).subst Subst.wk) =
        fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk :=
      funext fun q => (expr_wk_eq_subst _).symm
    rwa [hpw] at h1
  have hmaj : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      .var (Fin.last ι.nparams) : .ind η s ls (fun p => (Subst.id p).wk) hi.elim := by
    have hv := hΓ₁.var (Fin.last ι.nparams)
    simp only [Ctx.get_last] at hv
    have heq : (Expr.ind η s ls Subst.id hi.elim).wk = .ind η s ls (fun p => (Subst.id p).wk) hi.elim := by
      dsimp only [Expr.wk, Expr.wkFrom, Expr.rename]; congr 1; exact funext fun i => hi.elim i
    rwa [heq] at hv
  have hmb₁ := h.subst_motiveTyped hΓ₁ hps₁
  have hcase₁ := h.subst_caseEq hE hΓ₁ hps₁
  have ht := derivedProjTerm_hasType E η ηU s c hE h.punitBlock h.ctorUnique hi v fieldIdx
    h.recAllowed hΓ₁ hps₁ hmaj hmb₁ hcase₁
  have hinst : (canonicalProjMotive E η ηU s c hi ls (fun p => (Subst.id p).wk) fieldIdx).inst
      (.var (Fin.last ι.nparams)) = canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx := by
    have hpw : (fun p : Fin ι.nparams => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk) =
        fun p => (Subst.id p).subst Subst.wk := funext fun p => expr_wk_eq_subst _
    rw [hpw, ← canonicalProjMotive_subst E η ηU s c hi Subst.wk ls Subst.id fieldIdx,
      Expr.inst_subst_lift]
    have hcomp : Subst.extend (Subst.wk : Subst ζ ℓ ι.nparams (ι.nparams + 1)) (.var (Fin.last ι.nparams)) = Subst.id := by
      funext w; cases w using Fin.lastCases with
      | last => simp [Subst.extend_last, Subst.id]
      | cast u => simp [Subst.extend_castSucc, Subst.wk, Subst.id]
    rw [hcomp, Expr.subst_id]
  rwa [hinst] at ht

theorem congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj₁ maj₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hi ls v fieldIdx)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ hi.elim) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps₁ fieldIdx maj₁ ≡
      canonicalProjTerm E η ηU s c hi ls v ps₂ fieldIdx maj₂ :
      (canonicalProjMotive E η ηU s c hi ls ps₁ fieldIdx).inst maj₁ := by
  have hparams : TeleWF E (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using (hE.inductiveWF η).params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hind : E[(E.get η).block.params{ls}] ⊢ .ind η s ls Subst.id hi.elim :
      .sort (E.get η).block.level{ls} := .indDF (generic_ps_typed hE ls) hi.elim
  have hΘ : TeleWF E (fun _ => True) .nil ((E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)) :=
    .snoc hparams ⟨_, trivial, by simpa using hind⟩
  have hmajSub : E[Γ] ⊢ maj₁ ≡ maj₂ : (Expr.ind η s ls Subst.id hi.elim).subst ps₁ := by
    have heq : (Expr.ind η s ls Subst.id hi.elim).subst ps₁ = .ind η s ls ps₁ hi.elim := by
      dsimp only [Expr.subst]; congr 1; exact funext fun i => hi.elim i
    rwa [heq]
  have hσ : E[Γ] ⊢ Subst.extend ps₁ maj₁ ≡ Subst.extend ps₂ maj₂ ⊣
      (E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim) :=
    SubstEq.extend hmajSub (Inductive.paramSubstEq hps)
  have hsub := hΘ.substitution_congr hσ (h.generic_hasType hE)
  have heq₁ : (canonicalProjTerm E η ηU s c hi ls v (fun p => (Subst.id p).wk) fieldIdx
      (.var (Fin.last ι.nparams))).subst (Subst.extend ps₁ maj₁) =
      canonicalProjTerm E η ηU s c hi ls v ps₁ fieldIdx maj₁ := by
    rw [canonicalProjTerm_subst]
    dsimp only [Expr.subst]; rw [Subst.extend_last]
    congr 1; funext p; simp [Subst.id]
  have heq₂ : (canonicalProjTerm E η ηU s c hi ls v (fun p => (Subst.id p).wk) fieldIdx
      (.var (Fin.last ι.nparams))).subst (Subst.extend ps₂ maj₂) =
      canonicalProjTerm E η ηU s c hi ls v ps₂ fieldIdx maj₂ := by
    rw [canonicalProjTerm_subst]
    dsimp only [Expr.subst]; rw [Subst.extend_last]
    congr 1; funext p; simp [Subst.id]
  have hty : (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx).subst (Subst.extend ps₁ maj₁) =
      (canonicalProjMotive E η ηU s c hi ls ps₁ fieldIdx).inst maj₁ := by
    rw [← Expr.inst_subst_lift, canonicalProjMotive_subst]
    rfl
  rwa [heq₁, heq₂, hty] at hsub

theorem hasType {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj : Expr ζ ℓ n}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hi ls v fieldIdx)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps hi.elim) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj :
      (canonicalProjMotive E η ηU s c hi ls ps fieldIdx).inst maj :=
  h.congr hE hps hmaj

theorem iota {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hi ls v fieldIdx)
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hctor : E[Γ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps hi.elim) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx (.ctor η s c ls ps fds recFds) ≡
      fieldIdx.elim fds recFds :
      (canonicalProjMotive E η ηU s c hi ls ps fieldIdx).inst (.ctor η s c ls ps fds recFds) := by
  exact derivedProjTerm_iota E η ηU s c hE h.punitBlock h.ctorUnique hi v fieldIdx
    h.recAllowed hΓ hps hctor (h.subst_motiveTyped hΓ hps) (h.subst_caseEq hE hΓ hps)

theorem defeq_structProj {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hst : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (f : Fin (ι.ctors s c).nfields) {maj : Expr ζ ℓ n}
    (hE : EnvWF E) (h : GenericProjOK E η ηU s c hst.no_indices ls v (.inl f))
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps hst.no_indices.elim) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hst.no_indices ls v ps (.inl f) maj ≡
      hst.projTerm η ls ps f maj :
      (canonicalProjMotive E η ηU s c hst.no_indices ls ps (.inl f)).inst maj := by
  have hB := hE.inductiveWF η
  have hreb : E[Γ] ⊢ hst.rebuildTerm η ls ps maj : .ind η s ls ps hst.no_indices.elim :=
    hst.rebuildTerm_hasType hB hst.no_indices.elim hΓ hps hmaj
  have heta : E[Γ] ⊢ maj ≡ hst.rebuildTerm η ls ps maj : .ind η s ls ps hst.no_indices.elim :=
    (Defeq.etaStruct hst hps hmaj hreb).symm
  have hcongr := h.congr hE hps heta
  have hiota := h.iota hE hΓ hps hreb
  exact hcongr.trans (Defeq.retype hE hΓ hiota hcongr.right)

/-- Construct `GenericProjOK` from `hmotive` and `GenericProjOK` of every earlier ordinary
field mentioned by `fieldIdx`'s base type. -/
theorem mk_of_earlier {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (hRec : (E.get η).block.RecAllowed ls v)
    (hmotive : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
      canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx : .sort v)
    (hearlier : match fieldIdx with
      | .inl f =>
        ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
          ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)
      | .inr r =>
        ∀ (j : Fin (ι.ctors s c).nfields),
          ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j)) :
    GenericProjOK E η ηU s c hi ls v fieldIdx := by
  suffices hce : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id
        (derivedProjMotives E η ηU s hi ls v Subst.id
          (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx)) s c] ⊢
      projCaseMotiveInst η s c ls Subst.id (canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx) ≡
        projCaseFieldType E η s c ls Subst.id fieldIdx : .sort v by
    cases fieldIdx with
    | inl f => exact .inl hU hc hRec hmotive hce hearlier
    | inr r => exact .inr hU hc hRec hmotive hce hearlier
  have hB := hE.inductiveWF η
  have hΓ₀ := generic_ctx_wf (η := η) hE ls
  have hps₀ := generic_ps_typed (η := η) hE ls
  set mb := canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx
  set ms := derivedProjMotives E η ηU s hi ls v Subst.id mb
  have hms := derivedProjMotives_typed E η ηU s hB hU hi v hΓ₀ hps₀ hmotive
  have hΓcase : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢ ok := by
    have hct : TeleWF E (fun _ => True) ((E.get η).block.params{ls})
        ((E.get η).block.caseTele η ls Subst.id ms s c) := by
      simpa [Env.allCaseTele_inl] using hB.allCaseTele (.inl s) c hΓ₀ hps₀ hms
    exact hct.appendCtxWF hΓ₀
  have hps_case : ∀ p, E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
      (ι.ctors s c).caseParams Subst.id p :
      (E.get η).block.paramType ls ((ι.ctors s c).caseParams Subst.id) p :=
    fun p => InductiveWF.caseParams_congr s c p (fun q => (hps₀ q).left)
  have hord_case : ∀ g, E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
      (ι.ctors s c).caseOrdinary g :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams Subst.id)
        (ι.ctors s c).caseOrdinary g :=
    fun g => hB.caseOrdinary_typed s c g hps₀
  have hrec_case : ∀ r, E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
      (ι.ctors s c).caseRecursive r :
      ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls
        ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary r :=
    fun r => hB.caseRecursive_typed s c r hΓ₀ hps₀
  have hctor_case : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
      projCaseMajor η s c ls Subst.id :
      .ind η s ls ((ι.ctors s c).caseParams Subst.id) hi.elim := by
    have hft := fun f => hB.ordinaryFieldExpr s c f hps_case hord_case
    have hrt := fun r => (hB.recursiveFieldExpr_congr s c r hps_case hord_case).choose_spec
    have ht : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
        .ind η s ls ((ι.ctors s c).caseParams Subst.id)
          (fun i => (((E.get η).block.ctors s c).targetIndices i){ls}.subst
            (Fin.append ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary)) :
        .sort (E.get η).block.level{ls} :=
      .indDF hps_case hi.elim
    have hc1 := Defeq.ctorDF hps_case hord_case hrec_case hft hrt ht
    have heq : ((E.get η).block.ctors s c).targetIndex ls
        ((ι.ctors s c).caseParams Subst.id) (ι.ctors s c).caseOrdinary = hi.elim :=
      funext fun i => hi.elim i
    rwa [heq] at hc1
  let wkS : Subst ζ ℓ ι.nparams (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
    fun w => .var (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nrecFields (Ren.wkN (ι.ctors s c).nfields w)))
  have hwkEq : (fun p : Fin ι.nparams => (Subst.id p).subst wkS) = (ι.ctors s c).caseParams Subst.id := by
    funext p
    simp [wkS, CtorSig.caseParams, CtorSig.fieldParams, Subst.id]
    rfl
  have hmb_ty : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
      projCaseMotiveInst η s c ls Subst.id mb : .sort v := by
    have hσ : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
        Subst.extend ((ι.ctors s c).caseParams Subst.id) (projCaseMajor η s c ls Subst.id) ⊣
        (E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim) := by
      have hmajSub : E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
          projCaseMajor η s c ls Subst.id :
          (Expr.ind η s ls Subst.id hi.elim).subst ((ι.ctors s c).caseParams Subst.id) := by
        have heq : (Expr.ind η s ls Subst.id hi.elim).subst ((ι.ctors s c).caseParams Subst.id) =
            .ind η s ls ((ι.ctors s c).caseParams Subst.id) hi.elim := by
          dsimp only [Expr.subst]; congr 1; exact funext fun i => hi.elim i
        rwa [heq]
      exact SubstEq.extend hmajSub (Inductive.paramSubstEq hps_case)
    have h1 := hmotive.substitution hσ
    have h2 : mb.subst (Subst.extend ((ι.ctors s c).caseParams Subst.id) (projCaseMajor η s c ls Subst.id)) =
        projCaseMotiveInst η s c ls Subst.id mb := by
      unfold projCaseMotiveInst
      rw [Expr.inst_subst_lift]
      congr 1; funext w; cases w using Fin.lastCases with
      | last => simp [Subst.extend_last]
      | cast u =>
        simp only [Subst.extend_castSucc]
        exact (congrFun hwkEq u).symm
    rwa [h2] at h1
  cases fieldIdx with
  | inl f =>
    let fds₁ : Fin (ι.ctors s c).nfields →
        Expr ζ ℓ (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
      fun g =>
        if hlt : g.val < f.val then
          if (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + g.val, by omega⟩ then
            canonicalProjTerm E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary g).level{ls}
              ((ι.ctors s c).caseParams Subst.id) (.inl g) (projCaseMajor η s c ls Subst.id)
          else (ι.ctors s c).caseOrdinary g
        else (ι.ctors s c).caseOrdinary g
    have hfields : ∀ (k : Nat) (g : Fin (ι.ctors s c).nfields), g.val < k → g < f →
        E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
          fds₁ g ≡ (ι.ctors s c).caseOrdinary g :
          ((((E.get η).block.ctors s c).ordinary g).type{ls}).subst
            (Fin.append ((ι.ctors s c).caseParams Subst.id) fun prev : Fin g.val =>
              fds₁ (prev.castLE g.isLt.le)) := by
      intro k
      induction k with
      | zero => intro g hk; omega
      | succ k ih =>
        intro g hk hgf
        have hcongr := hB.ordinaryFieldExpr_congr s c g hps_case fun g' hg' =>
          ih g' (by omega) (lt_trans hg' hgf)
        have hlt : g.val < f.val := hgf
        simp only [fds₁, hlt, ↓reduceDIte]
        split
        · rename_i hment
          have hgOK := hearlier g hlt hment
          have hiota := hgOK.iota hE hΓcase hps_case hctor_case
          have hretype := (Defeq.retype hE hΓcase hiota.symm (hord_case g)).symm
          exact .defeqDF hcongr.symm hretype
        · exact .defeqDF hcongr.symm (hord_case g)
    have hmain := hB.ordinaryFieldExpr_congr s c f hps_case fun g hg => hfields f.val g hg hg
    have hlhs : projCaseMotiveInst η s c ls Subst.id mb =
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams Subst.id) fds₁ f := by
      change ((canonicalOrdProjMotive E η ηU s c hi ls Subst.id f).subst (Subst.lift wkS)).inst
        (projCaseMajor η s c ls Subst.id) = _
      rw [canonicalOrdProjMotive_subst, hwkEq]
      unfold canonicalOrdProjMotive Ctor.ordinaryFieldExpr
      dsimp only
      change ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst _).subst
        (Subst.id.extend (projCaseMajor η s c ls Subst.id)) = _
      rw [Expr.subst_subst]
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Fin.append_left]
        exact Expr.inst_wk _ _
      | right j =>
        simp only [Subst.comp, Fin.append_right]
        have hlt : j.val < f.val := j.isLt
        have hment : (((E.get η).block.ctors s c).ordinary f).type.mentions
            ⟨ι.nparams + j.val, by omega⟩ = true := by
          simpa [Fin.natAdd] using hw
        simp only [fds₁, Fin.val_castLE, hlt, ↓reduceDIte, hment, ↓reduceIte]
        change (canonicalProjTerm E η ηU s c hi ls
            (((E.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level{ls}
            (fun p => ((ι.ctors s c).caseParams Subst.id p).wk)
            (.inl ⟨j.val, by omega⟩)
            (.var (Fin.last _))).subst (Subst.id.extend (projCaseMajor η s c ls Subst.id)) = _
        rw [canonicalProjTerm_subst]
        dsimp only [Expr.subst]; rw [Subst.extend_last]
        congr 1; funext p; exact Expr.inst_wk _ _
    rw [← hlhs] at hmain
    have hvEq : (((E.get η).block.ctors s c).ordinary f).level{ls} = v :=
      TypeEq.sort_inj hE hΓcase (Defeq.uniqTy hE hΓcase hmain.left hmb_ty)
    rw [hvEq] at hmain
    exact hmain
  | inr r =>
    let fds₁ : Fin (ι.ctors s c).nfields →
        Expr ζ ℓ (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
      fun g =>
        if (recFieldBaseType E η s c r).mentions ⟨ι.nparams + g.val, by omega⟩ then
          canonicalProjTerm E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary g).level{ls}
            ((ι.ctors s c).caseParams Subst.id) (.inl g) (projCaseMajor η s c ls Subst.id)
        else (ι.ctors s c).caseOrdinary g
    have hfields : ∀ (k : Nat) (g : Fin (ι.ctors s c).nfields), g.val < k →
        E[(E.get η).block.params{ls} ++ (E.get η).block.caseTele η ls Subst.id ms s c] ⊢
          fds₁ g ≡ (ι.ctors s c).caseOrdinary g :
          ((((E.get η).block.ctors s c).ordinary g).type{ls}).subst
            (Fin.append ((ι.ctors s c).caseParams Subst.id) fun prev : Fin g.val =>
              fds₁ (prev.castLE g.isLt.le)) := by
      intro k
      induction k with
      | zero => intro g hk; omega
      | succ k ih =>
        intro g hk
        have hcongr := hB.ordinaryFieldExpr_congr s c g hps_case fun g' hg' =>
          ih g' (by omega)
        dsimp only [fds₁]
        split
        · rename_i hment
          have hgOK := hearlier g hment
          have hiota := hgOK.iota hE hΓcase hps_case hctor_case
          have hretype := (Defeq.retype hE hΓcase hiota.symm (hord_case g)).symm
          exact .defeqDF hcongr.symm hretype
        · exact .defeqDF hcongr.symm (hord_case g)
    obtain ⟨u, hmain⟩ := hB.recursiveFieldExpr_congr s c r hps_case fun g =>
      hfields (ι.ctors s c).nfields g g.isLt
    have hlhs : projCaseMotiveInst η s c ls Subst.id mb =
        ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls
          ((ι.ctors s c).caseParams Subst.id) fds₁ r := by
      change ((canonicalRecProjMotive E η ηU s c hi ls Subst.id r).subst (Subst.lift wkS)).inst
        (projCaseMajor η s c ls Subst.id) = _
      have hrc : (canonicalRecProjMotive E η ηU s c hi ls Subst.id r).subst (Subst.lift wkS) =
          canonicalRecProjMotive E η ηU s c hi ls ((ι.ctors s c).caseParams Subst.id) r := by
        have := canonicalProjMotive_subst E η ηU s c hi wkS ls Subst.id (.inr r)
        simpa [canonicalProjMotive, hwkEq] using this
      rw [hrc]
      unfold canonicalRecProjMotive Ctor.recursiveFieldExpr
      dsimp only
      rw [← recFieldBaseType_instL_subst]
      change ((recFieldBaseType E η s c r){ls}.subst _).subst
        (Subst.id.extend (projCaseMajor η s c ls Subst.id)) = _
      rw [Expr.subst_subst]
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Fin.append_left]
        exact Expr.inst_wk _ _
      | right j =>
        simp only [Subst.comp, Fin.append_right]
        have hment : (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
          simpa [Fin.natAdd] using hw
        simp only [fds₁, hment, ↓reduceIte]
        change (canonicalProjTerm E η ηU s c hi ls
            (((E.get η).block.ctors s c).ordinary j).level{ls}
            (fun p => ((ι.ctors s c).caseParams Subst.id p).wk)
            (.inl j)
            (.var (Fin.last _))).subst (Subst.id.extend (projCaseMajor η s c ls Subst.id)) = _
        rw [canonicalProjTerm_subst]
        dsimp only [Expr.subst]; rw [Subst.extend_last]
        congr 1; funext p; exact Expr.inst_wk _ _
    rw [← hlhs] at hmain
    have hvEq : u = v := TypeEq.sort_inj hE hΓcase (Defeq.uniqTy hE hΓcase hmain.left hmb_ty)
    rw [hvEq] at hmain
    exact hmain

/-- Fast-path constructor for `GenericProjOK` on ordinary field `f` when all ordinary fields
`0 ≤ j ≤ f` satisfy `RecAllowed` (requires no motive re-typing!). -/
theorem of_allRecAllowed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ}
    (hE : EnvWF E) (hU : (E.get ηU).block = PUnit.block)
    (hc : ∀ d : Fin (ι.nctors s), d = c)
    (f : Fin (ι.ctors s c).nfields)
    (hRA : ∀ j : Fin (ι.ctors s c).nfields, j.val ≤ f.val →
      (E.get η).block.RecAllowed ls (((E.get η).block.ctors s c).ordinary j).level{ls}) :
    GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary f).level{ls} (.inl f) := by
  have hrec : ∀ (k : Nat) (g : Fin (ι.ctors s c).nfields), g.val < k → g.val ≤ f.val →
      GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary g).level{ls} (.inl g) := by
    intro k
    induction k with
    | zero => intro g hk; omega
    | succ k ih =>
      intro g hk hgf
      have hearl : ∀ (j : Fin (ι.ctors s c).nfields), j.val < g.val →
          GenericProjOK E η ηU s c hi ls (((E.get η).block.ctors s c).ordinary j).level{ls} (.inl j) :=
        fun j hj => ih j (by omega) (by omega)
      have hB := hE.inductiveWF η
      have hΓ₀ := generic_ctx_wf (η := η) hE ls
      have hps₀ := generic_ps_typed (η := η) hE ls
      have hps₁ : ∀ p, E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
          ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk :
          (E.get η).block.paramType ls (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk) p := by
        intro p
        have h1 := (hps₀ p).wk (.ind η s ls Subst.id hi.elim)
        rw [expr_wk_eq_subst ((E.get η).block.paramType ls Subst.id p), Inductive.paramType_subst] at h1
        have hpw : (fun q : Fin ι.nparams => (Subst.id q).subst Subst.wk) =
            fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk :=
          funext fun q => (expr_wk_eq_subst _).symm
        rwa [hpw] at h1
      let fds : Fin g.val → Expr ζ ℓ (ι.nparams + 1) := fun j =>
        canonicalProjTerm E η ηU s c hi ls
          (((E.get η).block.ctors s c).ordinary (j.castLE g.isLt.le)).level{ls}
          (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk)
          (.inl (j.castLE g.isLt.le)) (.var (Fin.last ι.nparams))
      have hσ : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
          Fin.append (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk) fds ⊣
          ((E.get η).block.params ++
            ((E.get η).block.ctors s c).ordinaryTeleAux g.val g.isLt.le){ls} := by
        refine Ctor.forall_ordinarySubst g.isLt.le hps₁ fun prior => ?_
        have hgt := (hearl (prior.castLE g.isLt.le) prior.isLt).generic_hasType hE
        have htyEq : canonicalOrdProjMotive E η ηU s c hi ls Subst.id (prior.castLE g.isLt.le) =
            ((((E.get η).block.ctors s c).ordinary (prior.castLE g.isLt.le)).type{ls}).subst
              (Fin.append (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk) fun prev : Fin prior.val =>
                fds (prev.castLE prior.isLt.le)) := by
          unfold canonicalOrdProjMotive
          apply Expr.subst_eq_of_agrees_on_mentions
          intro w hw
          rw [Expr.mentions_instL] at hw
          cases w using Fin.addCases with
          | left p => simp [Fin.append_left]
          | right j =>
            simp only [Fin.append_right]
            have hment : (((E.get η).block.ctors s c).ordinary (prior.castLE g.isLt.le)).type.mentions
                ⟨ι.nparams + j.val, by omega⟩ = true := by
              simpa [Fin.natAdd] using hw
            simp only [hment, ↓reduceIte]
            rfl
        change E[_] ⊢ _ : canonicalOrdProjMotive E η ηU s c hi ls Subst.id (prior.castLE g.isLt.le) at hgt
        rwa [htyEq] at hgt
      have hmtRaw := ((hB.ordinary s c g).instLevel ls).substitution hσ
      have hmotive : E[(E.get η).block.params{ls}.snoc (.ind η s ls Subst.id hi.elim)] ⊢
          canonicalOrdProjMotive E η ηU s c hi ls Subst.id g :
          .sort (((E.get η).block.ctors s c).ordinary g).level{ls} := by
        have htyEq : ((((E.get η).block.ctors s c).ordinary g).type{ls}).subst
            (Fin.append (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk) fds) =
            canonicalOrdProjMotive E η ηU s c hi ls Subst.id g := by
          unfold canonicalOrdProjMotive
          apply Expr.subst_eq_of_agrees_on_mentions
          intro w hw
          rw [Expr.mentions_instL] at hw
          cases w using Fin.addCases with
          | left p => simp [Fin.append_left]
          | right j =>
            simp only [Fin.append_right]
            have hment : (((E.get η).block.ctors s c).ordinary g).type.mentions
                ⟨ι.nparams + j.val, by omega⟩ = true := by
              simpa [Fin.natAdd] using hw
            simp only [hment, ↓reduceIte]
            rfl
        rwa [htyEq] at hmtRaw
      exact mk_of_earlier hE hU hc (hRA g hgf) hmotive fun j hj _ => hearl j hj
  exact hrec (f.val + 1) f (Nat.lt_succ_self _) (Nat.le_refl _)

end GenericProjOK

end DerivedProj

end Metalean.Checker.Value
