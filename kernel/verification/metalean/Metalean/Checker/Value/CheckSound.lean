/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.Soundness
public import Metalean.Checker.Value.NoRecSound
public import Metalean.Checker.Value.NestedSound
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope
import Metalean.Typing.Substitution
import Metalean.Typing.Map
public import Metalean.SetSemantics.Consistency.Main

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Helper lemmas for context-building with fresh neutral variables -/

private theorem envTyped_id {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : EnvTyped E Γ Subst.id :=
  fun v => ⟨_, hΓ.var v⟩

private theorem envRep_params_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    EnvRep E (.nil : Ctx ζ ℓ 0 0) (VEnv.mk (FLevel.params ℓ) List.nil) RawLevel.param Subst.id :=
  .mk (by simp) (fun j => by simpa using FLevel.denotes_params j) rfl (fun _ hi => absurd hi (by omega))

private theorem envRep_snoc_fresh {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {vs : List Val}
    {rls : Fin ℓ → RawLevel ℓ} (t : Expr ζ ℓ n)
    (hρ : EnvRep E Γ (VEnv.mk fls vs) rls Subst.id) :
    EnvRep E (Γ.snoc t) (VEnv.mk fls (Val.neutral (.var n) List.nil :: vs)) rls Subst.id := by
  cases hρ with | mk hls hdls hvs hdvs =>
  simp only [VEnv.levels_mk, VEnv.values_mk] at hls hdls hvs hdvs
  refine .mk (by simpa [VEnv.levels_mk] using hls) (by simpa [VEnv.levels_mk] using hdls)
    (by simp [VEnv.values_mk, hvs]) fun idx hidx => ?_
  simp only [VEnv.values_mk]
  cases idx with
  | zero =>
    simp only [List.getElem_cons_zero]
    have hfin : (⟨n + 1 - 1 - 0, by omega⟩ : Var (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hfin]
    exact .neutral (sp' := List.nil) (.var (Nat.lt_succ_self n)) rfl (fun _ hi => absurd hi (by simp))
  | succ k =>
    simp only [List.getElem_cons_succ]
    have hk : k < n := by omega
    have hprev := (hdvs k hk).wk t
    have hlt : n - 1 - k < n := by omega
    have hwk : (Expr.var ⟨n - 1 - k, by omega⟩ : Expr ζ ℓ n).wk = .var ⟨n + 1 - 1 - (k + 1), by omega⟩ := by
      dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      simp only [hlt, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp; omega)
    dsimp only [Subst.id]
    rwa [← hwk]

private theorem envRep_wkN_params {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} {fls : Array FLevel} {psVs : List Val}
    {rls : Fin ℓ → RawLevel ℓ}
    (hρ : EnvRep E Γ (VEnv.mk fls psVs) rls Subst.id) :
    EnvRep E (Γ ++ Δ) (VEnv.mk fls psVs) rls (fun p : Fin a => .var ⟨p.val, by have := Δ.le; omega⟩) := by
  induction Δ with
  | nil =>
    cases hρ with | mk h1 h2 h3 h4 =>
    exact .mk h1 h2 h3 fun idx hidx => by simpa [Subst.id] using h4 idx hidx
  | @snoc c Δ t ih =>
    cases ih with | mk h1 h2 h3 h4 =>
    have hle := Δ.le
    exact .mk h1 h2 h3 fun idx hidx => by
      have h := (h4 idx hidx).wk t
      have hlt : a - 1 - idx < c := by omega
      have hwk : (Expr.var ⟨a - 1 - idx, by omega⟩ : Expr ζ ℓ c).wk = .var ⟨a - 1 - idx, by omega⟩ := by
        dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
        simp only [hlt, ↓reduceDIte]
        rfl
      rwa [← hwk]

private theorem level_param_inst_eq {ℓ : Nat} :
    (fun j : Fin ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = Level.param := by
  funext j; rfl

private theorem expr_instL_param_eq {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.instL (fun j => (⟦RawLevel.param j⟧ : Level ℓ)) = e := by
  rw [level_param_inst_eq]
  change e{(Level.param : Param ℓ → Level ℓ)} = e
  exact Expr.instL_param e

private theorem expr_instL_param_subst_id {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (e.instL fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst Subst.id = e := by
  rw [expr_instL_param_eq, Expr.subst_id]

private theorem TypeEq.wk' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (t : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc t] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (d.wk t)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem TypeEq.map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Entrywise convertible contexts (`CtxConv`) -/

/-- Two well-formed contexts of the same length whose corresponding types are definitionally equal. -/
inductive CtxConv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxConv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxConv E Γ₁ Γ₂ →
      E[Γ₁] ⊢ t₁ ≡ t₂ typ →
      CtxConv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

theorem CtxConv.refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxConv E Γ Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih (.ofDefEq hty)

private theorem CtxConv.get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using TypeEq.wk' _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using TypeEq.wk' _ (ih w)

private theorem CtxConv.transport_and_symm {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁] ⊢ e₁ ≡ e₂ : t) ∧
    (E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok) ∧
    (E[Γ₂] ⊢ ok → E[Γ₁] ⊢ ok) := by
  induction h with
  | nil => exact ⟨id, id, id, id⟩
  | @snoc n Γ₁ Γ₂ t₁ t₂ hprev ht ih =>
    obtain ⟨h12, h21, hwf12, hwf21⟩ := ih
    have ht_in_2 : E[Γ₂] ⊢ t₁ ≡ t₂ typ := TypeEq.map_ctx h12 ht
    have hwf_snoc12 : E[Γ₁.snoc t₁] ⊢ ok → E[Γ₂.snoc t₂] ⊢ ok := by
      intro hok
      cases hok with | snoc hok1 _ =>
      exact .snoc (hwf12 hok1) ht_in_2.right
    have hwf_snoc21 : E[Γ₂.snoc t₂] ⊢ ok → E[Γ₁.snoc t₁] ⊢ ok := by
      intro hok
      cases hok with | snoc hok2 _ =>
      exact .snoc (hwf21 hok2) ht.left
    have h12_snoc : ∀ {e₁ e₂ t}, E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₁.snoc t₂] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht hd
      have hsub : E[Γ₂.snoc t₂] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₁.snoc t₂ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₂⟩ := ht_in_2.right
          have htwk : E[Γ₂.snoc t₂] ⊢ t₂.wk : .sort u := ht₂.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : t₂.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₂.snoc t₂) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : ((Γ₁.snoc t₂).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := hprev.get_eq w
          have hget2 : E[Γ₂] ⊢ Γ₁.get w ≡ Γ₂.get w typ := TypeEq.map_ctx h12 hget
          have ⟨u, hw2⟩ := hget2.right
          have hw2wk : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk : .sort u := hw2.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var w.castSucc : (Γ₂.get w).wk := by
            have h0 := Defeq.var (Γ := Γ₂.snoc t₂) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw2wk)
            simpa [Ctx.get, hne] using h0
          have hconv : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk ≡ (Γ₁.get w).wk typ := TypeEq.wk' t₂ hget2.symm
          change E[Γ₂.snoc t₂] ⊢ .var w.castSucc : ((Γ₁.snoc t₂).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    have h21_snoc : ∀ {e₁ e₂ t}, E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₂.snoc t₁] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht_in_2.symm hd
      have hsub : E[Γ₁.snoc t₁] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₂.snoc t₁ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₁⟩ := ht.left
          have htwk : E[Γ₁.snoc t₁] ⊢ t₁.wk : .sort u := ht₁.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₁.snoc t₁) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : ((Γ₂.snoc t₁).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := hprev.get_eq w
          have ⟨u, hw1⟩ := hget.left
          have hw1wk : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk : .sort u := hw1.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var w.castSucc : (Γ₁.get w).wk := by
            have h0 := Defeq.var (Γ := Γ₁.snoc t₁) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw1wk)
            simpa [Ctx.get, hne] using h0
          have hconv : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk ≡ (Γ₂.get w).wk typ := TypeEq.wk' t₁ hget
          change E[Γ₁.snoc t₁] ⊢ .var w.castSucc : ((Γ₂.snoc t₁).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    exact ⟨h12_snoc, h21_snoc, hwf_snoc12, hwf_snoc21⟩

theorem CtxConv.toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) {e₁ e₂ t} (hd : E[Γ₁] ⊢ e₁ ≡ e₂ : t) : E[Γ₂] ⊢ e₁ ≡ e₂ : t :=
  h.transport_and_symm.1 hd

theorem CtxConv.toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) {e₁ e₂ t} (hd : E[Γ₂] ⊢ e₁ ≡ e₂ : t) : E[Γ₁] ⊢ e₁ ≡ e₂ : t :=
  h.transport_and_symm.2.1 hd

private theorem checkKTeleTypesM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {levelBound? : Option FLevel}
    {vs outVs : List Val} {vctx outCtx : VCtx} {tele : Array KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : checkKTeleTypesM kE ka ℓ fuel levelBound? vs vctx tele st = .ok ((outVs, outCtx), st')) :
    StoreInv E ℓ st' := by
  unfold checkKTeleTypesM at h
  have hgo : ∀ i curVs curCtx st₁, StoreInv E ℓ st₁ →
      checkKTeleTypesM.go kE ka ℓ fuel levelBound? tele i curVs curCtx st₁ = .ok ((outVs, outCtx), st') →
      StoreInv E ℓ st' := by
    intro i
    induction hrem : tele.size - i generalizing i with
    | zero =>
      intro curVs curCtx st₁ hs hcall
      unfold checkKTeleTypesM.go at hcall
      have hge : ¬(i < tele.size) := by omega
      simp only [hge, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      exact hcall.2 ▸ hs
    | succ d ih =>
      intro curVs curCtx st₁ hs hcall
      unfold checkKTeleTypesM.go at hcall
      have hilt : i < tele.size := by omega
      simp only [hilt, ↓reduceDIte] at hcall
      cases hinf : inferM kE ka ℓ fuel curCtx tele[i] (VEnv.mk (FLevel.params ℓ) curVs) st₁ with
      | error _ => rw [hinf] at hcall; cases hcall
      | «ok» p1 =>
        obtain ⟨ty, s1⟩ := p1; rw [hinf] at hcall; dsimp only at hcall
        have hs1 := inferM_inv hE hkE hka hs hinf
        cases hwty : whnfM kE ka ℓ fuel true curCtx ty s1 with
        | error _ => rw [hwty] at hcall; cases hcall
        | «ok» p2 =>
          obtain ⟨wty, s2⟩ := p2; rw [hwty] at hcall; dsimp only at hcall
          have hs2 := whnfM_inv hE hkE hka hs1 hwty
          cases wty with
          | sort u =>
            dsimp only at hcall
            cases hlb : levelBound? with
            | none =>
              rw [hlb] at hcall; simp only [↓reduceIte] at hcall
              cases hev : evalM kE ka ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs) s2 with
              | error _ => rw [hev] at hcall; cases hcall
              | «ok» p3 =>
                obtain ⟨vty, s3⟩ := p3; rw [hev] at hcall; dsimp only at hcall
                exact ih (i + 1) (by omega) _ _ s3 (evalM_inv hE hkE hka hs2 hev) (hlb.symm ▸ hcall)
            | some lv =>
              rw [hlb] at hcall; dsimp only at hcall
              by_cases hok : kLevelLe ℓ (.imax u lv) lv = true
              · simp only [hok, ↓reduceIte] at hcall
                cases hev : evalM kE ka ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs) s2 with
                | error _ => rw [hev] at hcall; cases hcall
                | «ok» p3 =>
                  obtain ⟨vty, s3⟩ := p3; rw [hev] at hcall; dsimp only at hcall
                  exact ih (i + 1) (by omega) _ _ s3 (evalM_inv hE hkE hka hs2 hev) (hlb.symm ▸ hcall)
              · simp only [hok] at hcall; cases hcall
          | _ => cases hcall
  exact hgo 0 vs vctx st hst h

theorem checkKTeleTypesM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel n : Nat} {Γ_syn Γ_val : Ctx ζ ℓ 0 n} {levelBound? : Option FLevel}
    {vs outVs : List Val} {vctx outCtx : VCtx} {tele : Array KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ_syn : E[Γ_syn] ⊢ ok) (hΓ_val : E[Γ_val] ⊢ ok)
    (hctx : VCtxRep E Γ_val vctx)
    (hconv0 : CtxConv E Γ_syn Γ_val)
    (hρ : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) vs) RawLevel.param Subst.id)
    (h : checkKTeleTypesM kE ka ℓ fuel levelBound? vs vctx tele st = .ok ((outVs, outCtx), st')) :
    StoreInv E ℓ st' ∧
    ∃ (Δ_syn Δ_val : Ctx ζ ℓ n (n + tele.size)),
      KTele.Denotes E ℓ n (n + tele.size) tele Δ_syn ∧
      TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
        Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δ_syn ∧
      E[Γ_syn ++ Δ_syn] ⊢ ok ∧
      E[Γ_val ++ Δ_val] ⊢ ok ∧
      VCtxRep E (Γ_val ++ Δ_val) outCtx ∧
      CtxConv E (Γ_syn ++ Δ_syn) (Γ_val ++ Δ_val) ∧
      EnvRep E (Γ_val ++ Δ_val) (VEnv.mk (FLevel.params ℓ) outVs) RawLevel.param Subst.id := by
  refine ⟨checkKTeleTypesM_inv hE hkE hka hst h, ?_⟩
  unfold checkKTeleTypesM at h
  have hgo : ∀ (i : Nat) (hi : i ≤ tele.size) (curVs : List Val) (curCtx : VCtx) (st₁ : Store)
      (Δs Δv : Ctx ζ ℓ n (n + i)),
      StoreInv E ℓ st₁ →
      KTele.Denotes E ℓ n (n + i) (tele.extract 0 i) Δs →
      TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
        Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δs →
      E[Γ_syn ++ Δs] ⊢ ok →
      E[Γ_val ++ Δv] ⊢ ok →
      VCtxRep E (Γ_val ++ Δv) curCtx →
      CtxConv E (Γ_syn ++ Δs) (Γ_val ++ Δv) →
      EnvRep E (Γ_val ++ Δv) (VEnv.mk (FLevel.params ℓ) curVs) RawLevel.param Subst.id →
      checkKTeleTypesM.go kE ka ℓ fuel levelBound? tele i curVs curCtx st₁ = .ok ((outVs, outCtx), st') →
      ∃ (Δ_syn Δ_val : Ctx ζ ℓ n (n + tele.size)),
        KTele.Denotes E ℓ n (n + tele.size) tele Δ_syn ∧
        TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
          Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δ_syn ∧
        E[Γ_syn ++ Δ_syn] ⊢ ok ∧
        E[Γ_val ++ Δ_val] ⊢ ok ∧
        VCtxRep E (Γ_val ++ Δ_val) outCtx ∧
        CtxConv E (Γ_syn ++ Δ_syn) (Γ_val ++ Δ_val) ∧
        EnvRep E (Γ_val ++ Δ_val) (VEnv.mk (FLevel.params ℓ) outVs) RawLevel.param Subst.id := by
    intro i
    induction hrem : tele.size - i generalizing i with
    | zero =>
      intro hi curVs curCtx st₁ Δs Δv _ hΔs hwfs hΓs hΓv hctx₀ hcv hρ₀ hcall
      have hieq : i = tele.size := by omega
      subst hieq
      unfold checkKTeleTypesM.go at hcall
      simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      obtain ⟨⟨rfl, rfl⟩, _⟩ := hcall
      have hex : tele.extract 0 tele.size = tele := by
        apply Array.ext
        · simp
        · intro j _ _; simp
      rw [hex] at hΔs
      exact ⟨Δs, Δv, hΔs, hwfs, hΓs, hΓv, hctx₀, hcv, hρ₀⟩
    | succ d ih =>
      intro hi curVs curCtx st₁ Δs Δv hs₁ hΔs hwfs hΓs hΓv hctx₀ hcv hρ₀ hcall
      have hilt : i < tele.size := by omega
      unfold checkKTeleTypesM.go at hcall
      simp only [hilt, ↓reduceDIte] at hcall
      cases hinf : inferM kE ka ℓ fuel curCtx tele[i] (VEnv.mk (FLevel.params ℓ) curVs) st₁ with
      | error _ => rw [hinf] at hcall; cases hcall
      | «ok» p1 =>
        obtain ⟨ty, s1⟩ := p1; rw [hinf] at hcall; dsimp only at hcall
        cases hwty : whnfM kE ka ℓ fuel true curCtx ty s1 with
        | error _ => rw [hwty] at hcall; cases hcall
        | «ok» p2 =>
          obtain ⟨wty, s2⟩ := p2; rw [hwty] at hcall; dsimp only at hcall
          cases wty with
          | sort u =>
            obtain ⟨hs1', t', T', hdt', htyRep, ht'Ty⟩ :=
              inferM_sound hE hkE hka hs₁ hΓv hctx₀ hρ₀ (envTyped_id hΓv) hinf rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
            rw [expr_instL_param_subst_id] at ht'Ty
            have ⟨_, hTsort⟩ := ht'Ty.regular
            obtain ⟨hs2', rT, hrT, hdefT⟩ := whnfM_sound hE hkE hka hs1' hΓv hctx₀ htyRep ⟨_, hTsort⟩ hwty
            cases hrT with | sort hru =>
            rename_i rlu
            have htSort_v : E[Γ_val ++ Δv] ⊢ t' : .sort ⟦rlu⟧ :=
              (TypeEq.ofDefEq (hdefT _ hTsort)).conv ht'Ty
            have htSort_s : E[Γ_syn ++ Δs] ⊢ t' : .sort ⟦rlu⟧ := hcv.toLeft htSort_v
            dsimp only at hcall
            have ⟨hbound, hcall'⟩ :
                (∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
                  Level.imax ⟦rlu⟧ ⟦rlv⟧ ≤ ⟦rlv⟧) ∧
                (match evalM kE ka ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs) s2 with
                  | .error hf => Except.error hf
                  | .ok (vty, st3) =>
                    checkKTeleTypesM.go kE ka ℓ fuel levelBound? tele (i + 1)
                      (Val.neutral (.var curCtx.size) List.nil :: curVs) (curCtx.push vty) st3) = .ok ((outVs, outCtx), st') := by
              cases hlb : levelBound? with
              | none =>
                rw [hlb] at hcall; simp only [↓reduceIte] at hcall
                exact ⟨fun _ _ h => absurd h (by simp), hlb.symm ▸ hcall⟩
              | some lv =>
                rw [hlb] at hcall; dsimp only at hcall
                by_cases hok : kLevelLe ℓ (.imax u lv) lv = true
                · simp only [hok, ↓reduceIte] at hcall
                  exact ⟨fun lv' rlv hlv hrlv => by
                    obtain rfl := Option.some.inj hlv
                    exact kLevelLe_sound hok (.imax hru hrlv) hrlv, hlb.symm ▸ hcall⟩
                · simp only [hok] at hcall; cases hcall
            cases hvty : evalM kE ka ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs) s2 with
            | error _ => rw [hvty] at hcall'; cases hcall'
            | «ok» p3 =>
              obtain ⟨vty, s3⟩ := p3; rw [hvty] at hcall'; dsimp only at hcall'
              obtain ⟨hs3', rt', hrt'Rep, hdeft'⟩ := evalM_sound hE hkE hka hs2' hΓv hdt' hρ₀ hvty
              rw [expr_instL_param_subst_id] at hdeft'
              have hrt'Eq_v : E[Γ_val ++ Δv] ⊢ t' ≡ rt' : .sort _ := hdeft' _ htSort_v
              have hrt'Eq_s : E[Γ_syn ++ Δs] ⊢ t' ≡ rt' : .sort _ := hcv.toLeft hrt'Eq_v
              have hszCtx : curCtx.size = n + i := hctx₀.1
              rw [hszCtx] at hcall'
              have hextr : tele.extract 0 (i + 1) = (tele.extract 0 i).push tele[i] := by
                apply Array.ext
                · simp [Array.size_extract]
                · intro j hj₁ hj₂
                  simp only [Array.size_extract] at hj₁
                  by_cases hj : j < i
                  · rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
                    simp [Array.getElem_extract]
                  · have hjeq : j = i := by omega
                    subst j
                    have hpush : ((tele.extract 0 i).push tele[i])[i]'hj₂ = tele[i] := by simp
                    rw [hpush]
                    simp [Array.getElem_extract]
              exact ih (i + 1) (by omega) (by omega)
                (Val.neutral (.var (n + i)) List.nil :: curVs) (curCtx.push vty) s3
                (Δs.snoc t') (Δv.snoc rt') hs3'
                (by rw [hextr]; exact hΔs.snoc hdt')
                (.snoc hwfs ⟨_, hbound, htSort_s⟩)
                (.snoc hΓs ⟨_, htSort_s⟩)
                (.snoc hΓv ⟨_, hrt'Eq_v.right⟩)
                (hctx₀.push (.snoc hΓv ⟨_, hrt'Eq_v.right⟩) hrt'Rep)
                (.snoc hcv (.ofDefEq hrt'Eq_s))
                (envRep_snoc_fresh rt' hρ₀)
                hcall'
          | _ => cases hcall
  exact hgo 0 (Nat.zero_le _) vs vctx st .nil .nil hst ⟨by simp, fun _ hj => by omega⟩ .nil hΓ_syn hΓ_val hctx hconv0 hρ h

/-! ### Stage 2 Soundness for non-inductive declarations (`axiom`, `def`, `theorem`, `opaque`, `quot`) -/

theorem checkDecl_axiom_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ka : KAccel} {ty : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkDecl fuel kE₀ (.«axiom» nlevels ty) ka = some kE₁) :
    ∃ (ty' : Expr ζ₀ nlevels 0) (u : Level nlevels),
      KExpr.Denotes E₀ nlevels 0 ty ty' ∧
      (E₀[.nil] ⊢ ty' : .sort u) ∧
      EntryWF E₀ (.«axiom» ty') ∧
      EnvWF (E₀.snoc (.«axiom» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«axiom» ty')) ∧
      kE₁ = kE₀.push (.«axiom» nlevels ty) := by
  rw [← checkDeclRes_ok_iff] at h
  dsimp only [checkDeclRes] at h
  cases hinf : inferM kE₀ ka nlevels fuel VCtx.empty ty (VEnv.mk (FLevel.params nlevels) List.nil) Store.empty with
  | error _ => rw [hinf] at h; cases h
  | «ok» p1 =>
    obtain ⟨tTy, st1⟩ := p1; rw [hinf] at h; dsimp only at h
    cases hw : whnfM kE₀ ka nlevels fuel true VCtx.empty tTy st1 with
    | error _ => rw [hw] at h; cases h
    | «ok» p2 =>
      obtain ⟨wTy, st2⟩ := p2; rw [hw] at h
      cases wTy with
      | sort u =>
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hs1, ty', T', hdty', htTyRep, hty'Ty⟩ :=
          inferM_sound hE₀ hkE₀ hka (StoreInv.empty E₀ nlevels) .nil VCtxRep.empty envRep_params_nil (envTyped_id .nil) hinf
            rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
        rw [expr_instL_param_subst_id] at hty'Ty
        have ⟨_, hTsort⟩ := hty'Ty.regular
        obtain ⟨_, rT, hrT, hdefT⟩ := whnfM_sound hE₀ hkE₀ hka hs1 .nil VCtxRep.empty htTyRep ⟨_, hTsort⟩ hw
        cases hrT with | sort hru =>
        have htySort : E₀[.nil] ⊢ ty' : .sort _ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
        have hent : EntryWF E₀ (.«axiom» ty') := .«axiom» ⟨_, htySort⟩
        refine ⟨ty', _, hdty', htySort, hent, .snoc hE₀ hent, hkE₀.snoc ?_, rfl⟩
        have hlu : (ζ₀.snoc (.const .«axiom» nlevels)).lookup kE₀.size = some ⟨.const .«axiom» nlevels, .here⟩ := by
          rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
        exact .«axiom» hlu (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
      | _ => cases h

private theorem checkConstDecl_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ : KEnv} {ka : KAccel} {ty val : KExpr} {requireProp : Bool}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkConstDecl fuel kE₀ nlevels ty val requireProp ka = true) :
    ∃ (ty' val' : Expr ζ₀ nlevels 0) (u : Level nlevels),
      KExpr.Denotes E₀ nlevels 0 ty ty' ∧
      KExpr.Denotes E₀ nlevels 0 val val' ∧
      (E₀[.nil] ⊢ ty' : .sort u) ∧
      (requireProp = true → u = .zero) ∧
      (E₀[.nil] ⊢ val' : ty') := by
  have hok : checkConstDeclRes fuel kE₀ nlevels ty val requireProp ka = .ok () := by
    unfold checkConstDecl at h
    cases hres : checkConstDeclRes fuel kE₀ nlevels ty val requireProp ka with
    | error _ => rw [hres] at h; cases h
    | «ok» u => cases u; rfl
  unfold checkConstDeclRes at hok; dsimp only at hok
  cases hinfT : inferM kE₀ ka nlevels fuel VCtx.empty ty (VEnv.mk (FLevel.params nlevels) List.nil) Store.empty with
  | error _ => rw [hinfT] at hok; cases hok
  | «ok» p1 =>
    obtain ⟨tTy, st1⟩ := p1; rw [hinfT] at hok; dsimp only at hok
    cases hw : whnfM kE₀ ka nlevels fuel true VCtx.empty tTy st1 with
    | error _ => rw [hw] at hok; cases hok
    | «ok» p2 =>
      obtain ⟨wTy, st2⟩ := p2; rw [hw] at hok
      cases wTy with
      | sort u =>
        dsimp only at hok
        split at hok; swap; · cases hok
        rename_i hprop
        cases hev : evalM kE₀ ka nlevels fuel ty (VEnv.mk (FLevel.params nlevels) List.nil) st2 with
        | error _ => rw [hev] at hok; cases hok
        | «ok» p3 =>
          obtain ⟨vTy, st3⟩ := p3; rw [hev] at hok; dsimp only at hok
          cases hinfV : inferM kE₀ ka nlevels fuel VCtx.empty val (VEnv.mk (FLevel.params nlevels) List.nil) st3 with
          | error _ => rw [hinfV] at hok; cases hok
          | «ok» p4 =>
            obtain ⟨tVal, st4⟩ := p4; rw [hinfV] at hok; dsimp only at hok
            cases hc : convM kE₀ ka nlevels fuel VCtx.empty tVal vTy st4 with
            | mk b st5 =>
              rw [hc] at hok; dsimp only at hok
              cases b with
              | false => simp at hok
              | true =>
                obtain ⟨hs1, ty', T', hdty', htTyRep, hty'Ty⟩ :=
                  inferM_sound hE₀ hkE₀ hka (StoreInv.empty E₀ nlevels) .nil VCtxRep.empty envRep_params_nil (envTyped_id .nil) hinfT
                    rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                rw [expr_instL_param_subst_id] at hty'Ty
                have ⟨_, hTsort⟩ := hty'Ty.regular
                obtain ⟨hs2, rT, hrT, hdefT⟩ := whnfM_sound hE₀ hkE₀ hka hs1 .nil VCtxRep.empty htTyRep ⟨_, hTsort⟩ hw
                cases hrT with | sort hru =>
                have htySort : E₀[.nil] ⊢ ty' : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
                obtain ⟨hs3, rTy, hrTyRep, hdefTy⟩ := evalM_sound hE₀ hkE₀ hka hs2 .nil hdty' envRep_params_nil hev
                rw [expr_instL_param_subst_id] at hdefTy
                have htyEq := hdefTy _ htySort
                obtain ⟨hs4, val', TVal, hdval', htValRep, hval'Ty⟩ :=
                  inferM_sound hE₀ hkE₀ hka hs3 .nil VCtxRep.empty envRep_params_nil (envTyped_id .nil) hinfV
                    rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                rw [expr_instL_param_subst_id] at hval'Ty
                have ⟨_, hTValSort⟩ := hval'Ty.regular
                have hconv := (convM_sound hE₀ hkE₀ hka hs4 hc).2 rfl .nil VCtxRep.empty htValRep hrTyRep hTValSort htyEq.right
                have hvalTy : E₀[.nil] ⊢ val' : ty' :=
                  ((TypeEq.ofDefEq hconv).trans (TypeEq.ofDefEq htyEq.symm)).conv hval'Ty
                refine ⟨ty', val', _, hdty', hdval', htySort, fun hrp => ?_, hvalTy⟩
                simp only [hrp, Bool.not_true, Bool.false_or] at hprop
                exact kLevelEq_sound hprop hru .zero
      | _ => cases hok

theorem checkDecl_def_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ka : KAccel} {ty val : KExpr} {hintHeight? : Option Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkDecl fuel kE₀ (.«def» nlevels ty val hintHeight?) ka = some kE₁) :
    ∃ (ty' val' : Expr ζ₀ nlevels 0) (u : Level nlevels),
      KExpr.Denotes E₀ nlevels 0 ty ty' ∧
      KExpr.Denotes E₀ nlevels 0 val val' ∧
      (E₀[.nil] ⊢ ty' : .sort u) ∧
      (E₀[.nil] ⊢ val' : ty') ∧
      EntryWF E₀ (.«def» ty' val') ∧
      EnvWF (E₀.snoc (.«def» ty' val')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«def» ty' val')) ∧
      kE₁ = kE₀.push (.«def» nlevels ty val (hintHeight?.getD (kExprMaxHeight kE₀ val + 1))) := by
  rw [← checkDeclRes_ok_iff] at h
  dsimp only [checkDeclRes] at h
  cases hchk : checkConstDeclRes fuel kE₀ nlevels ty val false ka with
  | error _ => rw [hchk] at h; cases h
  | «ok» u =>
    cases u; rw [hchk] at h; simp only [Except.ok.injEq] at h; subst h
    have hchkB : checkConstDecl fuel kE₀ nlevels ty val false ka = true := by
      simp [checkConstDecl, hchk, Except.isOk, Except.toBool]
    obtain ⟨ty', val', u, hdty', hdval', htySort, _, hvalTy⟩ := checkConstDecl_sound hE₀ hkE₀ hka hchkB
    have hent : EntryWF E₀ (.«def» ty' val') := .«def» ⟨u, htySort⟩ hvalTy
    refine ⟨ty', val', u, hdty', hdval', htySort, hvalTy, hent, .snoc hE₀ hent, hkE₀.snoc ?_, rfl⟩
    have hlu : (ζ₀.snoc (.const .«def» nlevels)).lookup kE₀.size = some ⟨.const .«def» nlevels, .here⟩ := by
      rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
    exact .«def» hlu
      (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
      (by simpa [Env.get, Entry.defValue, Entry.map, Env.Prefix.sigs] using hdval'.map (.step .refl))

theorem checkDecl_theorem_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ka : KAccel} {ty val : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkDecl fuel kE₀ (.«theorem» nlevels ty val) ka = some kE₁) :
    ∃ (ty' val' : Expr ζ₀ nlevels 0),
      KExpr.Denotes E₀ nlevels 0 ty ty' ∧
      KExpr.Denotes E₀ nlevels 0 val val' ∧
      (E₀[.nil] ⊢ ty' : .sort .zero) ∧
      (E₀[.nil] ⊢ val' : ty') ∧
      EntryWF E₀ (.«opaque» ty') ∧
      EnvWF (E₀.snoc (.«opaque» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«opaque» ty')) ∧
      kE₁ = kE₀.push (.«theorem» nlevels ty) := by
  rw [← checkDeclRes_ok_iff] at h
  dsimp only [checkDeclRes] at h
  cases hchk : checkConstDeclRes fuel kE₀ nlevels ty val true ka with
  | error _ => rw [hchk] at h; cases h
  | «ok» u =>
    cases u; rw [hchk] at h; simp only [Except.ok.injEq] at h; subst h
    have hchkB : checkConstDecl fuel kE₀ nlevels ty val true ka = true := by
      simp [checkConstDecl, hchk, Except.isOk, Except.toBool]
    obtain ⟨ty', val', u, hdty', hdval', htySort, hu0, hvalTy⟩ := checkConstDecl_sound hE₀ hkE₀ hka hchkB
    have htyProp : E₀[.nil] ⊢ ty' : .sort .zero := hu0 rfl ▸ htySort
    have hent : EntryWF E₀ (.«opaque» ty') := .«opaque» hvalTy ⟨_, htyProp⟩
    refine ⟨ty', val', hdty', hdval', htyProp, hvalTy, hent, .snoc hE₀ hent, hkE₀.snoc ?_, rfl⟩
    have hlu : (ζ₀.snoc (.const .«opaque» nlevels)).lookup kE₀.size = some ⟨.const .«opaque» nlevels, .here⟩ := by
      rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
    have hpropSnoc : (E₀.snoc (.«opaque» ty'))[.nil] ⊢
        ((E₀.snoc (.«opaque» ty')).get .here).constType : .sort .zero := by
      simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using
        Defeq.map (E₁ := E₀) (E₂ := E₀.snoc (.«opaque» ty')) (.step .refl) htyProp
    exact .«theorem» hlu
      (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
      hpropSnoc

theorem checkDecl_opaque_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ka : KAccel} {ty val : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkDecl fuel kE₀ (.«opaque» nlevels ty val) ka = some kE₁) :
    ∃ (ty' val' : Expr ζ₀ nlevels 0) (u : Level nlevels),
      KExpr.Denotes E₀ nlevels 0 ty ty' ∧
      KExpr.Denotes E₀ nlevels 0 val val' ∧
      (E₀[.nil] ⊢ ty' : .sort u) ∧
      (E₀[.nil] ⊢ val' : ty') ∧
      EntryWF E₀ (.«opaque» ty') ∧
      EnvWF (E₀.snoc (.«opaque» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«opaque» ty')) ∧
      kE₁ = kE₀.push (.«opaque» nlevels ty) := by
  rw [← checkDeclRes_ok_iff] at h
  dsimp only [checkDeclRes] at h
  cases hchk : checkConstDeclRes fuel kE₀ nlevels ty val false ka with
  | error _ => rw [hchk] at h; cases h
  | «ok» u =>
    cases u; rw [hchk] at h; simp only [Except.ok.injEq] at h; subst h
    have hchkB : checkConstDecl fuel kE₀ nlevels ty val false ka = true := by
      simp [checkConstDecl, hchk, Except.isOk, Except.toBool]
    obtain ⟨ty', val', u, hdty', hdval', htySort, _, hvalTy⟩ := checkConstDecl_sound hE₀ hkE₀ hka hchkB
    have hent : EntryWF E₀ (.«opaque» ty') := .«opaque» hvalTy ⟨u, htySort⟩
    refine ⟨ty', val', u, hdty', hdval', htySort, hvalTy, hent, .snoc hE₀ hent, hkE₀.snoc ?_, rfl⟩
    have hlu : (ζ₀.snoc (.const .«opaque» nlevels)).lookup kE₀.size = some ⟨.const .«opaque» nlevels, .here⟩ := by
      rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
    exact .«opaque» hlu (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))

theorem checkDecl_quot_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel eqPos : Nat}
    {kE₀ kE₁ : KEnv} {ka : KAccel}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.quot eqPos) ka = some kE₁) :
    ∃ (ηEq : Head ζ₀ (.inductive Eq.sig)),
      EntryWF E₀ (.quot (qr := .legacy) ηEq) ∧
      EnvWF (E₀.snoc (.quot (qr := .legacy) ηEq)) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.quot (qr := .legacy) ηEq)) ∧
      kE₁ = kE₀.push (.quot eqPos .legacy) := by
  rw [← checkDeclRes_ok_iff] at h
  simp only [checkDeclRes] at h
  cases hke : kE₀[eqPos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kEq =>
      by_cases his : KEq.isEq kEq = true
      · simp only [his, ↓reduceIte, Except.ok.injEq] at h
        subst h
        obtain ⟨ι, η, hlu, hden⟩ := hkE₀.getInd hke
        obtain ⟨hι, hblock⟩ := KEq.isEq_sound hden his
        subst hι
        have hent : EntryWF E₀ (.quot (qr := .legacy) η) := .quot hblock
        refine ⟨η, hent, .snoc hE₀ hent, hkE₀.snoc ?_, rfl⟩
        have hluQ : (ζ₀.snoc (.quot .legacy)).lookup kE₀.size = some ⟨.quot .legacy, .here⟩ := by
          rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ (.quot .legacy)
        have hluEq : (ζ₀.snoc (.quot .legacy)).lookup eqPos = some ⟨.inductive Eq.sig, .there η⟩ :=
          Env.lookup_map (E₁ := E₀.as) (E₂ := (E₀.snoc (.quot (qr := .legacy) η)).as) (.step .refl) hlu
        exact .quot hluQ (by simpa [Env.get, Entry.eqHead, Entry.map, Head.map] using hluEq)
      · simp only [Bool.not_eq_true] at his; simp [his] at h
    | _ => cases h

/-! ### Stage 2 Soundness for ordinary inductive blocks (`InductiveBlockWF` + `SetSmall`) -/

private theorem checkKOrdFieldsM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {kI : KInductive} {fuel : Nat} {requireSmall : Bool}
    {psVs outVs : List Val} {psCtx outCtx : VCtx} {ords : Array KField} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E kI.nlevels st)
    (h : checkKOrdFieldsM kE ka kI fuel requireSmall psVs psCtx ords st = .ok ((outVs, outCtx), st')) :
    StoreInv E kI.nlevels st' := by
  unfold checkKOrdFieldsM at h
  have hgo : ∀ k curVs curCtx st₁, StoreInv E kI.nlevels st₁ →
      checkKOrdFieldsM.go kE ka kI fuel requireSmall ords k curVs curCtx st₁ = .ok ((outVs, outCtx), st') →
      StoreInv E kI.nlevels st' := by
    intro k
    induction hrem : ords.size - k generalizing k with
    | zero =>
      intro curVs curCtx st₁ hs call
      unfold checkKOrdFieldsM.go at call
      have hge : ¬(k < ords.size) := by omega
      simp only [hge, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at call
      exact call.2 ▸ hs
    | succ d ih =>
      intro curVs curCtx st₁ hs call
      unfold checkKOrdFieldsM.go at call
      have hklt : k < ords.size := by omega
      simp only [hklt, ↓reduceDIte] at call
      split at call; swap; cases call
      cases hinf : inferM kE ka kI.nlevels fuel curCtx ords[k].type (VEnv.mk (FLevel.params kI.nlevels) curVs) st₁ with
      | error _ => rw [hinf] at call; cases call
      | «ok» p1 =>
        obtain ⟨t, s1⟩ := p1; rw [hinf] at call; dsimp only at call
        have hs1 := inferM_inv hE hkE hka hs hinf
        cases hc : convM kE ka kI.nlevels fuel curCtx t (.sort ords[k].level) s1 with
        | mk b s2 =>
          rw [hc] at call; dsimp only at call
          have hs2 := convM_inv hE hkE hka hs1 hc
          cases b with
          | false => simp at call
          | true =>
            simp only [↓reduceIte] at call
            split at call; swap; cases call
            cases hev : evalM kE ka kI.nlevels fuel ords[k].type (VEnv.mk (FLevel.params kI.nlevels) curVs) s2 with
            | error _ => rw [hev] at call; cases call
            | «ok» p3 =>
              obtain ⟨vty, s3⟩ := p3; rw [hev] at call
              exact ih (k + 1) (by omega) _ _ s3 (evalM_inv hE hkE hka hs2 hev) call
  exact hgo 0 psVs psCtx st hst h

private theorem checkKOrdFieldsM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ι : IndSig} {kI : KInductive} {fuel : Nat} {requireSmall : Bool}
    {Γp_syn Γp_val : Ctx ζ ι.nlevels 0 ι.nparams}
    {psVs outVs : List Val} {psCtx outCtx : VCtx} {ords : Array KField} {rlI : RawLevel ι.nlevels} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hnl : kI.nlevels = ι.nlevels)
    (hst : StoreInv E ι.nlevels st)
    (hrlI : FLevel.Denotes kI.level rlI)
    (hΓs : E[Γp_syn] ⊢ ok) (hΓv : E[Γp_val] ⊢ ok)
    (hctx0 : VCtxRep E Γp_val psCtx)
    (hcv0 : CtxConv E Γp_syn Γp_val)
    (hρ0 : EnvRep E Γp_val (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param Subst.id)
    (h : checkKOrdFieldsM kE ka kI fuel requireSmall psVs psCtx ords st = .ok ((outVs, outCtx), st')) :
    StoreInv E ι.nlevels st' ∧
    ∃ (fds : (f : Fin ords.size) → Field ζ ι f.val)
      (Δ_syn Δ_val : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ords.size)),
      (∀ f : Fin ords.size, KField.Denotes E ords[f.val] (fds f)) ∧
      (∀ f : Fin ords.size, Δ_syn.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds f).type) ∧
      (∀ f : Fin ords.size,
        ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
          (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds ⟨g.val, by omega⟩).type) ∧
          FieldWF E (Γp_syn ++ Δpre) (fds f)) ∧
      (requireSmall = true → ∀ f : Fin ords.size, Level.imax (fds f).level ⟦rlI⟧ ≤ ⟦rlI⟧) ∧
      E[Γp_syn ++ Δ_syn] ⊢ ok ∧
      E[Γp_val ++ Δ_val] ⊢ ok ∧
      VCtxRep E (Γp_val ++ Δ_val) outCtx ∧
      CtxConv E (Γp_syn ++ Δ_syn) (Γp_val ++ Δ_val) ∧
      EnvRep E (Γp_val ++ Δ_val) (VEnv.mk (FLevel.params ι.nlevels) outVs) RawLevel.param Subst.id := by
  refine ⟨hnl ▸ checkKOrdFieldsM_inv hE hkE hka (hnl.symm ▸ hst) h, ?_⟩
  unfold checkKOrdFieldsM at h
  have hgo : ∀ (k : Nat) (hk : k ≤ ords.size) (curVs : List Val) (curCtx : VCtx) (st₁ : Store)
      (fds₀ : (f : Fin k) → Field ζ ι f.val)
      (Δs Δv : Ctx ζ ι.nlevels ι.nparams (ι.nparams + k)),
      StoreInv E ι.nlevels st₁ →
      (∀ f : Fin k, KField.Denotes E (ords[f.val]'(by omega)) (fds₀ f)) →
      (∀ f : Fin k, Δs.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds₀ f).type) →
      (∀ f : Fin k,
        ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
          (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds₀ ⟨g.val, by omega⟩).type) ∧
          FieldWF E (Γp_syn ++ Δpre) (fds₀ f)) →
      (requireSmall = true → ∀ f : Fin k, Level.imax (fds₀ f).level ⟦rlI⟧ ≤ ⟦rlI⟧) →
      E[Γp_syn ++ Δs] ⊢ ok →
      E[Γp_val ++ Δv] ⊢ ok →
      VCtxRep E (Γp_val ++ Δv) curCtx →
      CtxConv E (Γp_syn ++ Δs) (Γp_val ++ Δv) →
      EnvRep E (Γp_val ++ Δv) (VEnv.mk (FLevel.params ι.nlevels) curVs) RawLevel.param Subst.id →
      checkKOrdFieldsM.go kE ka kI fuel requireSmall ords k curVs curCtx st₁ = .ok ((outVs, outCtx), st') →
      ∃ (fds : (f : Fin ords.size) → Field ζ ι f.val)
        (Δ_syn Δ_val : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ords.size)),
        (∀ f : Fin ords.size, KField.Denotes E ords[f.val] (fds f)) ∧
        (∀ f : Fin ords.size, Δ_syn.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds f).type) ∧
        (∀ f : Fin ords.size,
          ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
            (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds ⟨g.val, by omega⟩).type) ∧
            FieldWF E (Γp_syn ++ Δpre) (fds f)) ∧
        (requireSmall = true → ∀ f : Fin ords.size, Level.imax (fds f).level ⟦rlI⟧ ≤ ⟦rlI⟧) ∧
        E[Γp_syn ++ Δ_syn] ⊢ ok ∧
        E[Γp_val ++ Δ_val] ⊢ ok ∧
        VCtxRep E (Γp_val ++ Δ_val) outCtx ∧
        CtxConv E (Γp_syn ++ Δ_syn) (Γp_val ++ Δ_val) ∧
        EnvRep E (Γp_val ++ Δ_val) (VEnv.mk (FLevel.params ι.nlevels) outVs) RawLevel.param Subst.id := by
    intro k
    induction hrem : ords.size - k generalizing k with
    | zero =>
      intro hk curVs curCtx st₁ fds₀ Δs Δv _ hdf hent hwf hsm hΓs₀ hΓv₀ hctx₀ hcv hρ call
      have hkeq : k = ords.size := by omega
      subst hkeq
      unfold checkKOrdFieldsM.go at call
      simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at call
      obtain ⟨⟨rfl, rfl⟩, _⟩ := call
      exact ⟨fds₀, Δs, Δv, hdf, hent, hwf, hsm, hΓs₀, hΓv₀, hctx₀, hcv, hρ⟩
    | succ d ih =>
      intro hk curVs curCtx st₁ fds₀ Δs Δv hs₁ hdf hent hwf hsm hΓs₀ hΓv₀ hctx₀ hcv hρ call
      have hklt : k < ords.size := by omega
      unfold checkKOrdFieldsM.go at call
      simp only [hklt, ↓reduceDIte, hnl] at call
      by_cases hlv : checkLevelValid ι.nlevels ords[k].level = true
      · simp only [hlv, ↓reduceIte] at call
        cases hinf : inferM kE ka ι.nlevels fuel curCtx ords[k].type (VEnv.mk (FLevel.params ι.nlevels) curVs) st₁ with
        | error _ => rw [hinf] at call; cases call
        | «ok» p1 =>
          obtain ⟨t, s1⟩ := p1; rw [hinf] at call; dsimp only at call
          cases hc : convM kE ka ι.nlevels fuel curCtx t (.sort ords[k].level) s1 with
          | mk b s2 =>
            rw [hc] at call; dsimp only at call
            cases b with
            | false => simp at call
            | true =>
              simp only [↓reduceIte] at call
              obtain ⟨rlf, hrlf⟩ := checkLevelValid_sound hlv
              obtain ⟨hs1', ft', T', hdft', htRep, hft'Ty⟩ :=
                inferM_sound hE hkE hka hs₁ hΓv₀ hctx₀ hρ (envTyped_id hΓv₀) hinf rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
              rw [expr_instL_param_subst_id] at hft'Ty
              have ⟨_, hTsort⟩ := hft'Ty.regular
              obtain ⟨hs2', hconvPost⟩ := convM_sound hE hkE hka hs1' hc
              have hconv := hconvPost rfl hΓv₀ hctx₀ htRep (.sort hrlf) hTsort .sortDF
              have hftSort_v : E[Γp_val ++ Δv] ⊢ ft' : .sort ⟦rlf⟧ := (TypeEq.ofDefEq hconv).conv hft'Ty
              have hftSort_s : E[Γp_syn ++ Δs] ⊢ ft' : .sort ⟦rlf⟧ := hcv.toLeft hftSort_v
              split at call; swap; cases call
              rename_i hsmCond
              have hsm_k : requireSmall = true → Level.imax ⟦rlf⟧ ⟦rlI⟧ ≤ ⟦rlI⟧ := by
                intro hrs
                simp only [hrs, Bool.not_true, Bool.false_or] at hsmCond
                exact kLevelLe_sound hsmCond (.imax hrlf hrlI) hrlI
              cases hev : evalM kE ka ι.nlevels fuel ords[k].type (VEnv.mk (FLevel.params ι.nlevels) curVs) s2 with
              | error _ => rw [hev] at call; cases call
              | «ok» p3 =>
                obtain ⟨vty, s3⟩ := p3; rw [hev] at call
                obtain ⟨hs3', rft', hrft'Rep, hdefft'⟩ := evalM_sound hE hkE hka hs2' hΓv₀ hdft' hρ hev
                rw [expr_instL_param_subst_id] at hdefft'
                have hrftEq_v : E[Γp_val ++ Δv] ⊢ ft' ≡ rft' : .sort ⟦rlf⟧ := hdefft' _ hftSort_v
                have hrftEq_s : E[Γp_syn ++ Δs] ⊢ ft' ≡ rft' : .sort ⟦rlf⟧ := hcv.toLeft hrftEq_v
                have hszCtx : curCtx.size = ι.nparams + k := hctx₀.1
                rw [hszCtx] at call
                let fd_k : Field ζ ι k := ⟨ft', ⟦rlf⟧⟩
                let fds₁ : (f : Fin (k + 1)) → Field ζ ι f.val :=
                  Fin.lastCases (motive := fun f : Fin (k + 1) => Field ζ ι f.val) fd_k fds₀
                refine ih (k + 1) (by omega) (by omega)
                  (Val.neutral (.var (ι.nparams + k)) List.nil :: curVs) (curCtx.push vty) s3 fds₁ (Δs.snoc ft') (Δv.snoc rft')
                  hs3' ?_ ?_ ?_ ?_ (.snoc hΓs₀ ⟨_, hftSort_s⟩) (.snoc hΓv₀ ⟨_, hrftEq_v.right⟩)
                  (hctx₀.push (.snoc hΓv₀ ⟨_, hrftEq_v.right⟩) hrft'Rep)
                  (.snoc hcv (.ofDefEq hrftEq_s)) (envRep_snoc_fresh rft' hρ) call
                · intro f
                  cases f using Fin.lastCases with
                  | last => simpa [fds₁, fd_k] using KField.Denotes.mk hdft' ⟨rlf, hrlf, rfl⟩
                  | cast g => simpa [fds₁] using hdf g
                · intro f
                  cases f using Fin.lastCases with
                  | last => simp [fds₁, fd_k]
                  | cast g => simpa [fds₁, Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left g.isLt ι.nparams)] using hent g
                · intro f
                  cases f using Fin.lastCases with
                  | last =>
                    refine ⟨Δs, fun g => ?_, ?_⟩
                    · change Δs.entry _ _ = (fds₁ g.castSucc).type
                      rw [show fds₁ g.castSucc = fds₀ g from Fin.lastCases_castSucc g]
                      exact hent g
                    · dsimp only [fds₁]; rw [Fin.lastCases_last]; exact ⟨hftSort_s⟩
                  | cast g =>
                    obtain ⟨Δpre, hpre, hwf'⟩ := hwf g
                    refine ⟨Δpre, fun j => ?_, by dsimp only [fds₁]; rw [Fin.lastCases_castSucc]; exact hwf'⟩
                    change Δpre.entry _ _ = (fds₁ (⟨j.val, by omega⟩ : Fin k).castSucc).type
                    rw [show fds₁ (⟨j.val, by omega⟩ : Fin k).castSucc = fds₀ ⟨j.val, by omega⟩ from
                      Fin.lastCases_castSucc ⟨j.val, by omega⟩]
                    exact hpre j
                · intro hrs f
                  cases f using Fin.lastCases with
                  | last => simpa [fds₁, fd_k] using hsm_k hrs
                  | cast g => simpa [fds₁] using hsm hrs g
      · simp only [Bool.not_eq_true] at hlv; simp [hlv] at call
  exact hgo 0 (Nat.zero_le _) psVs psCtx st (fun f => f.elim0) .nil .nil hst
    (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun _ f => f.elim0)
    hΓs hΓv hctx0 hcv0 hρ0 h

private theorem checkKIdxArgs_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ n a m : Nat} {fuel : Nat}
    {Γ_syn Γ_val : Ctx ζ ℓ 0 n} {Γ_p : Ctx ζ ℓ 0 a}
    {Δ_idx : Ctx ζ ℓ a (a + m)}
    {curVs psVs : List Val} {curCtx : VCtx} {idxTele args : Array KExpr} {vis : Array Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓv : E[Γ_val] ⊢ ok) (hctx : VCtxRep E Γ_val curCtx) (hcv : CtxConv E Γ_syn Γ_val)
    (hρ : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) curVs) RawLevel.param Subst.id)
    (hpa : a ≤ n)
    (hρp : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) psVs) RawLevel.param
      (fun p : Fin a => .var ⟨p.val, by omega⟩))
    (hσp : E[Γ_val] ⊢ (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ⊣ Γ_p)
    (hidxWF : TeleWF E (fun _ => True) Γ_p Δ_idx)
    (hidxDen : KTele.Denotes E ℓ a (a + m) idxTele Δ_idx)
    (h : checkTeleStore
      (inferM kE ka ℓ fuel curCtx · (VEnv.mk (FLevel.params ℓ) curVs))
      (evalM kE ka ℓ fuel · (VEnv.mk (FLevel.params ℓ) curVs))
      (evalM kE ka ℓ fuel)
      (convM kE ka ℓ fuel curCtx)
      (FLevel.params ℓ) psVs idxTele args st = .ok (vis, st')) :
    StoreInv E ℓ st' ∧
    ∃ (hsz : args.size = m) (is' : Fin m → Expr ζ ℓ n),
      (∀ i : Fin m, KExpr.Denotes E ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (is' i)) ∧
      (∀ i : Fin m,
        E[Γ_syn] ⊢ is' i :
          (Δ_idx.proj i).subst
            (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
              fun prev : Fin i.val => is' (prev.castLE i.isLt.le))) := by
  refine ⟨(checkTeleStore_eq_some hst
    (fun _ _ _ _ hs h1 => inferM_inv hE hkE hka hs h1)
    (fun _ _ _ _ hs h1 => evalM_inv hE hkE hka hs h1)
    (fun _ _ _ _ _ hs h1 => evalM_inv hE hkE hka hs h1)
    (fun _ _ _ _ _ hs h1 => convM_inv hE hkE hka hs h1) h).1, ?_⟩
  unfold checkTeleStore at h
  by_cases hsz : idxTele.size = args.size
  · simp only [hsz, ↓reduceDIte] at h
    have hm : idxTele.size = m := by have := hidxDen.size; omega
    have hargsSz : args.size = m := hsz.symm.trans hm
    have hgo : ∀ (i : Nat) (hi : i ≤ m) (curVals : List Val) (acc : Array Val) (st₁ : Store)
        (is₀ : Fin i → Expr ζ ℓ n) (ris₀ : Fin i → Expr ζ ℓ n),
        StoreInv E ℓ st₁ →
        (∀ j : Fin i, KExpr.Denotes E ℓ n (args[j.val]'(by omega)) (is₀ j)) →
        (∀ j : Fin i,
          E[Γ_val] ⊢ is₀ j ≡ ris₀ j :
            (Δ_idx.proj ⟨j.val, by omega⟩).subst
              (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
                fun prev : Fin j.val => is₀ ⟨prev.val, by omega⟩)) →
        EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) curVals) RawLevel.param
          (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₀) →
        checkTeleStore.go (inferM kE ka ℓ fuel curCtx · (VEnv.mk (FLevel.params ℓ) curVs))
          (evalM kE ka ℓ fuel · (VEnv.mk (FLevel.params ℓ) curVs))
          (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel curCtx)
          (FLevel.params ℓ) idxTele args hsz i curVals acc st₁ = .ok (vis, st') →
        ∃ (is' : Fin m → Expr ζ ℓ n),
          (∀ j : Fin m, KExpr.Denotes E ℓ n (args[j.val]'(hargsSz.symm ▸ j.isLt)) (is' j)) ∧
          (∀ j : Fin m,
            E[Γ_val] ⊢ is' j :
              (Δ_idx.proj j).subst
                (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
                  fun prev : Fin j.val => is' (prev.castLE j.isLt.le))) := by
      intro i
      induction hrem : m - i generalizing i with
      | zero =>
        intro hi _ _ _ is₀ _ _ hdis hisEq _ _
        have hieq : i = m := by omega
        subst hieq
        exact ⟨is₀, hdis, fun j => (hisEq j).left⟩
      | succ d ih =>
        intro hi curVals acc st₁ is₀ ris₀ hs₁ hdis hisEq hρ_i hcall
        have hilt : i < idxTele.size := by omega
        unfold checkTeleStore.go at hcall
        simp only [hilt, ↓reduceDIte] at hcall
        cases hinf : inferM kE ka ℓ fuel curCtx (args[i]'(by omega)) (VEnv.mk (FLevel.params ℓ) curVs) st₁ with
        | error _ => rw [hinf] at hcall; cases hcall
        | «ok» p1 =>
          obtain ⟨tArg, s1⟩ := p1; rw [hinf] at hcall; dsimp only at hcall
          cases hexp : evalM kE ka ℓ fuel idxTele[i] (VEnv.mk (FLevel.params ℓ) curVals) s1 with
          | error _ => rw [hexp] at hcall; cases hcall
          | «ok» p2 =>
            obtain ⟨tExp, s2⟩ := p2; rw [hexp] at hcall; dsimp only at hcall
            cases hc : convM kE ka ℓ fuel curCtx tArg tExp s2 with
            | mk b s3 =>
              rw [hc] at hcall; dsimp only at hcall
              cases b with
              | false => simp at hcall
              | true =>
                simp only [↓reduceIte] at hcall
                cases hev : evalM kE ka ℓ fuel (args[i]'(by omega)) (VEnv.mk (FLevel.params ℓ) curVs) s3 with
                | error _ => rw [hev] at hcall; cases hcall
                | «ok» p4 =>
                  obtain ⟨vArg, s4⟩ := p4; rw [hev] at hcall
                  obtain ⟨hs1', ei', Ti', hdei', htArgRep, hei'Ty⟩ :=
                    inferM_sound hE hkE hka hs₁ hΓv hctx hρ (envTyped_id hΓv) hinf rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                  rw [expr_instL_param_subst_id] at hei'Ty
                  have hentDen : KExpr.Denotes E ℓ (a + i) idxTele[i] (Δ_idx.proj ⟨i, by omega⟩) := by
                    rw [← ctx_entry_eq_proj' Δ_idx ⟨i, by omega⟩]
                    exact hidxDen.entries i (by omega)
                  obtain ⟨hs2', rExp, hrExpRep, hdefExp⟩ := evalM_sound hE hkE hka hs1' hΓv hentDen hρ_i hexp
                  rw [expr_instL_param_eq] at hdefExp
                  let xs : Fin m → Expr ζ ℓ n := fun q => if hq : q.val < i then is₀ ⟨q.val, hq⟩ else .sort .zero
                  have hExpIsType : E[Γ_val] ⊢ (Δ_idx.proj ⟨i, by omega⟩).subst
                      (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) typ := by
                    have h1 := hidxWF.entry_isType (p := ⟨i, by omega⟩) (xs := xs) hσp (fun q hq => by
                      have hqlt : q.val < i := hq
                      have hxq : xs q = is₀ ⟨q.val, hqlt⟩ := by simp [xs, hqlt]
                      have hprev : (fun prev : Fin q.val => xs (prev.castLE q.isLt.le)) =
                          (fun prev : Fin q.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                        funext prev
                        have hplt : prev.val < i := by have := prev.isLt; omega
                        simp [xs, hplt]
                      rw [hxq, hprev, ctx_entry_eq_proj' Δ_idx q]
                      exact (hisEq ⟨q.val, hqlt⟩).left)
                    have hprev : (fun prev : Fin i => xs (prev.castLE (by omega))) = is₀ := by
                      funext prev; simp [xs, prev.isLt]
                    rw [hprev, ctx_entry_eq_proj' Δ_idx ⟨i, by omega⟩] at h1
                    exact h1
                  obtain ⟨u, hExpTy_is⟩ := hExpIsType
                  have hExpCongr : E[Γ_val] ⊢
                      (Δ_idx.proj ⟨i, by omega⟩).subst
                        (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) ≡
                      (Δ_idx.proj ⟨i, by omega⟩).subst
                        (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₀) : .sort u := by
                    refine Defeq.subst_congr_or_eq hE hΓv ?_ hExpTy_is
                    intro v
                    cases v using Fin.addCases with
                    | left p =>
                      simp only [Fin.append_left]
                      exact .inl trivial
                    | right j =>
                      simp only [Fin.append_right]
                      exact .inr ⟨_, hisEq j⟩
                  have hExpEq := hdefExp (.sort u) hExpCongr.right
                  have ⟨_, hTiSort⟩ := hei'Ty.regular
                  obtain ⟨hs3', hconvPost⟩ := convM_sound hE hkE hka hs2' hc
                  have hconv := hconvPost rfl hΓv hctx htArgRep hrExpRep hTiSort hExpEq.right
                  have hei'Ty' : E[Γ_val] ⊢ ei' :
                      (Δ_idx.proj ⟨i, by omega⟩).subst
                        (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) :=
                    ((TypeEq.ofDefEq hconv).trans
                      ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq hExpCongr.symm))).conv hei'Ty
                  obtain ⟨hs4', rei', hrei'Rep, hdefei'⟩ := evalM_sound hE hkE hka hs3' hΓv hdei' hρ hev
                  rw [expr_instL_param_subst_id] at hdefei'
                  have hei'Eq := hdefei' _ hei'Ty'
                  let is₁ : Fin (i + 1) → Expr ζ ℓ n := fun j =>
                    if hlt : j.val < i then is₀ ⟨j.val, hlt⟩ else ei'
                  let ris₁ : Fin (i + 1) → Expr ζ ℓ n := fun j =>
                    if hlt : j.val < i then ris₀ ⟨j.val, hlt⟩ else rei'
                  have hρ_next : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) (vArg :: curVals)) RawLevel.param
                      (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₁) := by
                    cases hρ_i with | mk h1 h2 h3 h4 =>
                    refine .mk (by simp [VEnv.levels_mk])
                      (fun j => by simp only [VEnv.levels_mk]; exact FLevel.denotes_params j)
                      (by simp only [VEnv.values_mk, List.length_cons]; rw [VEnv.values_mk] at h3; omega)
                      fun idx hidx => ?_
                    cases idx with
                    | zero =>
                      simp only [VEnv.values_mk, List.getElem_cons_zero]
                      have hfin : (⟨a + (i + 1) - 1 - 0, by omega⟩ : Var (a + (i + 1))) =
                          Fin.natAdd a (Fin.last i) := Fin.ext (by simp)
                      rw [hfin, Fin.append_right]
                      have hdif : ris₁ (Fin.last i) = rei' := by simp [ris₁]
                      rw [hdif]
                      exact hrei'Rep
                    | succ k =>
                      simp only [VEnv.values_mk, List.getElem_cons_succ]
                      have hk : k < a + i := by omega
                      have hprev := h4 k hk
                      simp only [VEnv.values_mk] at hprev
                      by_cases hka : a + i - 1 - k < a
                      · have hfin1 : (⟨a + (i + 1) - 1 - (k + 1), by omega⟩ : Var (a + (i + 1))) =
                            Fin.castAdd (i + 1) ⟨a + i - 1 - k, hka⟩ := Fin.ext (by simp; omega)
                        have hfin2 : (⟨a + i - 1 - k, by omega⟩ : Var (a + i)) =
                            Fin.castAdd i ⟨a + i - 1 - k, hka⟩ := Fin.ext (by simp)
                        rw [hfin1, Fin.append_left]
                        rw [hfin2, Fin.append_left] at hprev
                        exact hprev
                      · have hfin1 : (⟨a + (i + 1) - 1 - (k + 1), by omega⟩ : Var (a + (i + 1))) =
                            Fin.natAdd a ⟨i - 1 - k, by omega⟩ := Fin.ext (by simp; omega)
                        have hfin2 : (⟨a + i - 1 - k, by omega⟩ : Var (a + i)) =
                            Fin.natAdd a ⟨i - 1 - k, by omega⟩ := Fin.ext (by simp; omega)
                        rw [hfin1, Fin.append_right]
                        rw [hfin2, Fin.append_right] at hprev
                        have hlt' : i - 1 - k < i := by omega
                        have hdif : ris₁ ⟨i - 1 - k, by omega⟩ = ris₀ ⟨i - 1 - k, hlt'⟩ := by
                          simp [ris₁, hlt']
                        rw [hdif]
                        exact hprev
                  refine ih (i + 1) (by omega) (by omega) (vArg :: curVals) (acc.push vArg) s4 is₁ ris₁ hs4'
                    ?_ ?_ hρ_next hcall
                  · intro j; dsimp only [is₁]; split
                    · rename_i hlt; exact hdis ⟨j.val, hlt⟩
                    · rename_i hge
                      have hjeq : j.val = i := by omega
                      simpa [hjeq] using hdei'
                  · intro j; dsimp only [is₁, ris₁]; split
                    · rename_i hlt
                      have hprev : (fun prev : Fin j.val => if h : prev.val < i then is₀ ⟨prev.val, h⟩ else ei') =
                          (fun prev : Fin j.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                        funext prev; simp [show prev.val < i by have := prev.isLt; omega]
                      rw [hprev]
                      exact hisEq ⟨j.val, hlt⟩
                    · rename_i hge
                      have hjeq : j.val = i := by omega
                      have hprev : (fun prev : Fin j.val => if h : prev.val < i then is₀ ⟨prev.val, h⟩ else ei') =
                          (fun prev : Fin j.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                        funext prev; simp [show prev.val < i by have := prev.isLt; omega]
                      rw [hprev]
                      cases j with | mk jv hjlt =>
                      dsimp only at hjeq; subst hjeq
                      exact hei'Eq
    have hρ_0 : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) psVs) RawLevel.param
        (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) (Fin.elim0 : Fin 0 → Expr ζ ℓ n)) := by
      cases hρp with | mk h1 h2 h3 h4 =>
      refine .mk h1 h2 h3 fun idx hidx => ?_
      have h5 := h4 idx hidx
      have hfin : (⟨a + 0 - 1 - idx, by omega⟩ : Var (a + 0)) = Fin.castAdd 0 ⟨a - 1 - idx, by omega⟩ := Fin.ext (by simp)
      rw [hfin, Fin.append_left]
      exact h5
    obtain ⟨is', hdis, hisTy⟩ := hgo 0 (Nat.zero_le _) psVs (Array.mkEmpty idxTele.size) st Fin.elim0 Fin.elim0
      hst (fun j => j.elim0) (fun j => j.elim0) hρ_0 h
    exact ⟨hargsSz, is', hdis, fun i => hcv.toLeft (hisTy i)⟩
  · simp [hsz] at h

/-! ### Helper lemmas for inductive block assembly -/

private theorem ctx_eq_of_entries {ζ : Sigs} {ℓ a b : Nat} {Δ₁ Δ₂ : Ctx ζ ℓ a b}
    (h : ∀ p (ha : a ≤ p) (hb : p < b), Δ₁.entry ha hb = Δ₂.entry ha hb) :
    Δ₁ = Δ₂ := by
  induction Δ₁ with
  | nil =>
    cases Δ₂ with
    | nil => rfl
    | snoc Δ₂' _ => have := Δ₂'.le; omega
  | @snoc c Δ₁' t₁ ih =>
    cases Δ₂ with
    | nil => have := Δ₁'.le; omega
    | snoc Δ₂' t₂ =>
      have ht : t₁ = t₂ := by
        have h0 := h c Δ₁'.le (Nat.lt_succ_self c)
        simpa [Ctx.entry_snoc_self] using h0
      have hΔ : Δ₁' = Δ₂' := ih fun p ha hb => by
        have h0 := h p ha (Nat.lt_succ_of_lt hb)
        simpa [Ctx.entry_snoc_of_lt _ _ _ _ hb] using h0
      rw [ht, hΔ]

private theorem ctx_eq_of_entries_add {ζ : Sigs} {ℓ a m : Nat} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + m)}
    (h : ∀ f : Fin m,
      Δ₁.entry (Nat.le_add_right a f.val) (Nat.add_lt_add_left f.isLt a) =
      Δ₂.entry (Nat.le_add_right a f.val) (Nat.add_lt_add_left f.isLt a)) :
    Δ₁ = Δ₂ := by
  apply ctx_eq_of_entries
  intro p ha hb
  have hfeq : a + (p - a) = p := Nat.add_sub_of_le ha
  have hlt : p - a < m := by omega
  have h1 := h ⟨p - a, hlt⟩
  have hcast : ∀ {q : Nat} (hq : q = p) (ha' : a ≤ q) (hb' : q < a + m),
      Δ₁.entry ha' hb' = Δ₂.entry ha' hb' → Δ₁.entry ha hb = Δ₂.entry ha hb := by
    intro q hq ha' hb' h0; subst hq; exact h0
  exact hcast hfeq (Nat.le_add_right a (p - a)) (Nat.add_lt_add_left hlt a) h1

private theorem checkKTeleTypesM_zero_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {levelBound? : Option FLevel}
    {outVs : List Val} {outCtx : VCtx} {tele : Array KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : checkKTeleTypesM kE ka ℓ fuel levelBound? List.nil VCtx.empty tele st = .ok ((outVs, outCtx), st')) :
    StoreInv E ℓ st' ∧
    ∃ (Γ_syn Γ_val : Ctx ζ ℓ 0 tele.size),
      KTele.Denotes E ℓ 0 tele.size tele Γ_syn ∧
      TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
        Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) .nil Γ_syn ∧
      E[Γ_syn] ⊢ ok ∧
      E[Γ_val] ⊢ ok ∧
      VCtxRep E Γ_val outCtx ∧
      CtxConv E Γ_syn Γ_val ∧
      EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) outVs) RawLevel.param Subst.id := by
  obtain ⟨hst', Δ_syn, Δ_val, hden, hwf, hokS, hokV, hctx, hcv, hρ⟩ :=
    checkKTeleTypesM_sound hE hkE hka hst .nil .nil VCtxRep.empty .nil envRep_params_nil h
  refine ⟨hst', ?_⟩
  have h0 : 0 + tele.size = tele.size := Nat.zero_add tele.size
  revert Δ_syn Δ_val hden hwf hokS hokV hctx hcv hρ
  rw [h0]
  intro Δ_syn Δ_val hden hwf hokS hokV hctx hcv hρ
  exact ⟨Δ_syn, Δ_val, hden, hwf, by simpa using hokS, by simpa using hokV, by simpa using hctx, by simpa using hcv, by simpa using hρ⟩

private theorem ctx_get_append_left {ζ : Sigs} {ℓ a b : Nat}
    (Γ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a b) (p : Fin a) :
    (Γ ++ Δ).get ⟨p.val, by have := Δ.le; omega⟩ =
      (Γ.get p).subst (fun q : Fin a => .var ⟨q.val, by have := Δ.le; omega⟩) := by
  induction Δ with
  | nil =>
    change Γ.get p = (Γ.get p).subst Subst.id
    exact (Expr.subst_id _).symm
  | @snoc c Δ t ih =>
    have hle := Δ.le
    have hne : p.val ≠ c := by omega
    have hget : (Γ ++ Δ.snoc t).get ⟨p.val, by omega⟩ =
        ((Γ ++ Δ).get ⟨p.val, by omega⟩).wk := by
      simp [hne]
    rw [hget, ih]
    rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
    congr 1
    funext q
    have hqlt : q.val < c := by omega
    dsimp only [Subst.rename, Expr.rename, Ren.wkFrom]
    simp only [hqlt, ↓reduceDIte]
    rfl

private theorem subst_params_wf {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (hΓΔ : E[Γ ++ Δ] ⊢ ok) :
    E[Γ ++ Δ] ⊢ (fun p : Fin a => (.var ⟨p.val, by have := Δ.le; omega⟩ : Expr ζ ℓ b)) ⊣ Γ := by
  intro p
  rw [← ctx_get_append_left Γ Δ p]
  exact hΓΔ.var ⟨p.val, by have := Δ.le; omega⟩

private theorem expr_instSelf_here_mapHead_step {ζ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (e : Expr (ζ.snoc sig₀) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀)).instSelf .here = e := by
  rw [Expr.instSelf, Expr.mapHead_comp]
  convert Expr.mapHead_id e
  ext sig η
  cases η <;> rfl

private theorem ctx_instSelf_here_mapHead_step {ζ : Sigs} {sig₀ : Sig} {ℓ a b : Nat}
    (Δ : Ctx (ζ.snoc sig₀) ℓ a b) :
    Ctx.instSelf .here (Ctx.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀) Δ) = Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    change (Ctx.instSelf .here (Ctx.mapHead _ Δ)).snoc ((t.mapHead _).instSelf .here) = Δ.snoc t
    rw [ih, expr_instSelf_here_mapHead_step]

private theorem ctx_proj_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ a m : Nat}
    (Δ : Ctx ζ₁ ℓ a (a + m)) (i : Fin m) :
    (Δ.map pre).proj i = (Δ.proj i).map pre := by
  rw [← ctx_entry_eq_proj' (Δ.map pre) i, ← ctx_entry_eq_proj' Δ i]
  exact ctx_entry_map pre Δ (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a)

private theorem snoc_ind_allIndexType_here_inl {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig}
    (I : Inductive ζ₀ ι) {n : Nat} (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₀ ι.nlevels n)
    (is : Fin (ι.nindices s) → Expr ζ₀ ι.nlevels n) (i : Fin (ι.nindices s)) :
    (E₀.snoc (.«inductive» I)).allIndexType .here Level.param (.inl s)
      (fun p => (ps p).map (.step .refl)) (fun j => (is j).map (.step .refl)) i =
    (((I.indices s).proj i).subst (Fin.append ps fun prev : Fin i.val => is (prev.castLE i.isLt.le))).map (.step .refl) := by
  simp only [Env.allIndexType, Env.get, Entry.block, Entry.map, Inductive.map, Inductive.indexType]
  rw [Expr.instL_param, ctx_proj_map, Expr.map_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p => simp [Fin.append_left]
  | right prev => simp [Fin.append_right]

private theorem teleWF_transport_ctxConv {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hcv : CtxConv E Γ₁ Γ₂) (hΔ : TeleWF E (fun _ => True) Γ₁ Δ) :
    CtxConv E (Γ₁ ++ Δ) (Γ₂ ++ Δ) ∧ TeleWF E (fun _ => True) Γ₂ Δ := by
  induction hΔ with
  | nil => exact ⟨hcv, .nil⟩
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact ⟨.snoc ih.1 (.ofDefEq hty), .snoc ih.2 ⟨u, trivial, ih.1.toRight hty⟩⟩

/-! ### Stage 2 Soundness for ordinary inductive blocks (`checkOrdinaryInductive_sound`) -/

private theorem checkOrdinaryRecField_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {rlI : RawLevel ι.nlevels}
    {Γp_syn Γp_val : Ctx ζ₀ ι.nlevels 0 ι.nparams}
    {nfields : Nat} {Δord_syn Δord_val : Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + nfields)}
    {psVs ordVs rfVs : List Val} {ordCtx rfCtx : VCtx} {visRf : Array Val} {st₁ st₂ st₃ : Store}
    {s₁ : Fin ι.nsorts} {Δidx₁ : Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s₁)}
    {idxTele₁ : Array KExpr} {krf : KRecField}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀) (hrlI : FLevel.Denotes kI.level rlI)
    (hst₁ : StoreInv E₀ ι.nlevels st₁)
    (hΓordOk_s : E₀[Γp_syn ++ Δord_syn] ⊢ ok) (hΓordOk_v : E₀[Γp_val ++ Δord_val] ⊢ ok)
    (hctx_ord : VCtxRep E₀ (Γp_val ++ Δord_val) ordCtx)
    (hcv_p : CtxConv E₀ Γp_syn Γp_val) (hcv_ord : CtxConv E₀ (Γp_syn ++ Δord_syn) (Γp_val ++ Δord_val))
    (hρ_p : EnvRep E₀ Γp_val (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param Subst.id)
    (hρ_ord : EnvRep E₀ (Γp_val ++ Δord_val) (VEnv.mk (FLevel.params ι.nlevels) ordVs) RawLevel.param Subst.id)
    (hΔidx₁Den : KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s₁) idxTele₁ Δidx₁)
    (hΔidx₁WF : TeleWF E₀ (fun _ => True) Γp_syn Δidx₁)
    (hrfT : checkKTeleTypesM kE₀ ka ι.nlevels fuel (some kI.level) ordVs ordCtx krf.tele st₁ = .ok ((rfVs, rfCtx), st₂))
    (hrfI : checkTeleStore
      (inferM kE₀ ka ι.nlevels fuel rfCtx · (VEnv.mk (FLevel.params ι.nlevels) rfVs))
      (evalM kE₀ ka ι.nlevels fuel · (VEnv.mk (FLevel.params ι.nlevels) rfVs))
      (evalM kE₀ ka ι.nlevels fuel)
      (convM kE₀ ka ι.nlevels fuel rfCtx)
      (FLevel.params ι.nlevels) psVs idxTele₁ krf.indices st₂ = .ok (visRf, st₃)) :
    ∃ (rf : RecField ζ₀ ι nfields krf.tele.size (.inl s₁)),
      KTele.Denotes E₀ ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + krf.tele.size) krf.tele rf.tele ∧
      TeleWF E₀ (fun u => Level.imax u ⟦rlI⟧ ≤ ⟦rlI⟧) (Γp_syn ++ Δord_syn) rf.tele ∧
      ∃ (hsz : krf.indices.size = ι.nindices s₁)
        (idx₀ : Fin (ι.nindices s₁) → Expr ζ₀ ι.nlevels (ι.nparams + nfields + krf.tele.size)),
        (∀ i : Fin (ι.nindices s₁), rf.indices i = (idx₀ i).map (.step .refl)) ∧
        (∀ i : Fin (ι.nindices s₁),
          KExpr.Denotes E₀ ι.nlevels (ι.nparams + nfields + krf.tele.size)
            (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (idx₀ i)) ∧
        (∀ i : Fin (ι.nindices s₁),
          E₀[(Γp_syn ++ Δord_syn) ++ rf.tele] ⊢ idx₀ i :
            (Δidx₁.proj i).subst
              (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _))
                fun prev : Fin i.val => idx₀ (prev.castLE i.isLt.le))) := by
  obtain ⟨hst₂, Δrf_syn, Δrf_val, hrfTeleDen, hrfTeleWF0, _, hΓrfOk_v, hctx_rf, hcv_rf, hρ_rf⟩ :=
    checkKTeleTypesM_sound hE₀ hkE₀ hka hst₁ hΓordOk_s hΓordOk_v hctx_ord hcv_ord hρ_ord hrfT
  have hrfTeleWF : TeleWF E₀ (fun u => Level.imax u ⟦rlI⟧ ≤ ⟦rlI⟧)
      (Γp_syn ++ Δord_syn) Δrf_syn :=
    hrfTeleWF0.mono fun h => h kI.level rlI rfl hrlI
  have hρp_rf : EnvRep E₀ ((Γp_val ++ Δord_val) ++ Δrf_val)
      (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param
      (fun p : Fin ι.nparams => .var ⟨p.val, by omega⟩) := by
    have h := envRep_wkN_params (Δ := Δord_val ++ Δrf_val) hρ_p
    rw [Tele.append_assoc]
    exact h
  have hσp_rf : E₀[(Γp_val ++ Δord_val) ++ Δrf_val] ⊢
      (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _)) ⊣ Γp_val := by
    have hΓok' : E₀[Γp_val ++ (Δord_val ++ Δrf_val)] ⊢ ok := by
      rw [← Tele.append_assoc]; exact hΓrfOk_v
    have h := subst_params_wf hΓok'
    rw [Tele.append_assoc]
    exact h
  have hidx1WF_v := (teleWF_transport_ctxConv hcv_p hΔidx₁WF).2
  obtain ⟨_, hrfIdxSz, idx₀, hrfIdxDen, hrfIdxTy⟩ :=
    checkKIdxArgs_sound hE₀ hkE₀ hka hst₂ hΓrfOk_v hctx_rf hcv_rf hρ_rf (by omega)
      hρp_rf hσp_rf hidx1WF_v hΔidx₁Den hrfI
  exact ⟨{ tele := Δrf_syn
           indices := fun i => (idx₀ i).map (.step .refl)
           indices_noSelf := fun _ => Expr.NoSelfCtorRecr.of_step },
    hrfTeleDen, hrfTeleWF, hrfIdxSz, idx₀, fun _ => rfl, hrfIdxDen, hrfIdxTy⟩

private def OrdCtorSpec {ζ₀ : Sigs} (E₀ : Env ζ₀) (ι : IndSig) (rlI : RawLevel ι.nlevels)
    (Γp_syn : Ctx ζ₀ ι.nlevels 0 ι.nparams)
    (Δidx : (s : Fin ι.nsorts) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s))
    (s : Fin ι.nsorts) (kc : KCtor) (targetOf : Fin kc.recursive.size → Fin ι.nsorts)
    (ctor : Ctor ζ₀ ι s {
      nfields := kc.ordinary.size
      nrecFields := kc.recursive.size
      recursiveArity := fun r => kc.recursive[r.val].tele.size
      recursiveTarget := fun r => .inl (targetOf r)
    }) : Prop :=
  (∀ f : Fin kc.ordinary.size, KField.Denotes E₀ kc.ordinary[f.val] (ctor.ordinary f)) ∧
  (∀ f : Fin kc.ordinary.size, FieldWF E₀ (Γp_syn ++ ctor.ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)) (ctor.ordinary f)) ∧
  (∀ f : Fin kc.ordinary.size, Level.imax (ctor.ordinary f).level ⟦rlI⟧ ≤ ⟦rlI⟧) ∧
  (∃ (htgtSz : kc.targetIndices.size = ι.nindices s),
    ∀ i : Fin (ι.nindices s),
      KExpr.Denotes E₀ ι.nlevels (ι.nparams + kc.ordinary.size)
        (kc.targetIndices[i.val]'(htgtSz.symm ▸ i.isLt)) (ctor.targetIndices i)) ∧
  (∀ i : Fin (ι.nindices s),
    E₀[Γp_syn ++ ctor.ordinaryTele] ⊢ ctor.targetIndices i :
      ((Δidx s).proj i).subst
        (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels (ι.nparams + kc.ordinary.size)))
          fun prev : Fin i.val => ctor.targetIndices (prev.castLE i.isLt.le))) ∧
  (∀ r : Fin kc.recursive.size,
    let krf := kc.recursive[r.val]
    let s₁ := targetOf r
    krf.target = .inl s₁.val ∧
    KTele.Denotes E₀ ι.nlevels (ι.nparams + kc.ordinary.size)
      (ι.nparams + kc.ordinary.size + krf.tele.size)
      krf.tele (ctor.recursive r).tele ∧
    TeleWF E₀ (fun u => Level.imax u ⟦rlI⟧ ≤ ⟦rlI⟧)
      (Γp_syn ++ ctor.ordinaryTele) (ctor.recursive r).tele ∧
    ∃ (hsz : krf.indices.size = ι.nindices s₁)
      (idx₀ : Fin (ι.nindices s₁) → Expr ζ₀ ι.nlevels (ι.nparams + kc.ordinary.size + krf.tele.size)),
      (∀ i : Fin (ι.nindices s₁), (ctor.recursive r).indices i = (idx₀ i).map (.step .refl)) ∧
      (∀ i : Fin (ι.nindices s₁),
        KExpr.Denotes E₀ ι.nlevels (ι.nparams + kc.ordinary.size + krf.tele.size)
          (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (idx₀ i)) ∧
      (∀ i : Fin (ι.nindices s₁),
        E₀[(Γp_syn ++ ctor.ordinaryTele) ++ (ctor.recursive r).tele] ⊢ idx₀ i :
          ((Δidx s₁).proj i).subst
            (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _))
              fun prev : Fin i.val => idx₀ (prev.castLE i.isLt.le))))

private theorem checkOrdinaryCtor_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {rlI : RawLevel ι.nlevels}
    {Γp_syn Γp_val : Ctx ζ₀ ι.nlevels 0 ι.nparams} {psVs : List Val} {psCtx : VCtx}
    {Δidx : (s : Fin ι.nsorts) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)}
    {s : Fin ι.nsorts} {kc : KCtor} {targetOf : Fin kc.recursive.size → Fin ι.nsorts}
    {ordVs : List Val} {ordCtx : VCtx} {visTgt : Array Val} {st₀ st₁ st₂ : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hnl : kI.nlevels = ι.nlevels)
    (hns : kI.indices.size = ι.nsorts) (hrlI : FLevel.Denotes kI.level rlI)
    (hst₀ : StoreInv E₀ ι.nlevels st₀)
    (hΓpOk_s : E₀[Γp_syn] ⊢ ok) (hΓpOk_v : E₀[Γp_val] ⊢ ok)
    (hctx_p : VCtxRep E₀ Γp_val psCtx)
    (hcv_p : CtxConv E₀ Γp_syn Γp_val)
    (hρ_p : EnvRep E₀ Γp_val (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param Subst.id)
    (hΔidxDen : ∀ s' : Fin ι.nsorts,
      KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s') (kI.indices[s'.val]'(hns.symm ▸ s'.isLt)) (Δidx s'))
    (hΔidxWF : ∀ s' : Fin ι.nsorts, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s'))
    (hord : checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary st₀ = .ok ((ordVs, ordCtx), st₁))
    (htgt : checkTeleStore
      (inferM kE₀ ka ι.nlevels fuel ordCtx · (VEnv.mk (FLevel.params ι.nlevels) ordVs))
      (evalM kE₀ ka ι.nlevels fuel · (VEnv.mk (FLevel.params ι.nlevels) ordVs))
      (evalM kE₀ ka ι.nlevels fuel)
      (convM kE₀ ka ι.nlevels fuel ordCtx)
      (FLevel.params ι.nlevels) psVs (kI.indices[s.val]'(hns.symm ▸ s.isLt)) kc.targetIndices st₁ = .ok (visTgt, st₂))
    (hrecs : ∀ r : Fin kc.recursive.size,
      let krf := kc.recursive[r.val]
      ∃ (rfVs : List Val) (rfCtx : VCtx) (visRf : Array Val) (sr₁ sr₂ sr₃ : Store),
        StoreInv E₀ ι.nlevels sr₁ ∧
        krf.target = .inl (targetOf r).val ∧
        checkKTeleTypesM kE₀ ka ι.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂) ∧
        checkTeleStore
          (inferM kE₀ ka ι.nlevels fuel rfCtx · (VEnv.mk (FLevel.params ι.nlevels) rfVs))
          (evalM kE₀ ka ι.nlevels fuel · (VEnv.mk (FLevel.params ι.nlevels) rfVs))
          (evalM kE₀ ka ι.nlevels fuel)
          (convM kE₀ ka ι.nlevels fuel rfCtx)
          (FLevel.params ι.nlevels) psVs (kI.indices[(targetOf r).val]'(hns.symm ▸ (targetOf r).isLt)) krf.indices sr₂ = .ok (visRf, sr₃)) :
    let csig : CtorSig ι.nsorts ι.nnested := {
      nfields := kc.ordinary.size
      nrecFields := kc.recursive.size
      recursiveArity := fun r => kc.recursive[r.val].tele.size
      recursiveTarget := fun r => .inl (targetOf r)
    }
    ∃ (ctor : Ctor ζ₀ ι s csig), OrdCtorSpec E₀ ι rlI Γp_syn Δidx s kc targetOf ctor := by
  intro csig
  obtain ⟨hst₁, fds0, Δord_syn0, Δord_val0, hfdDen0, hfdEnt0, hfdWF0, hfdSmall0,
    hΓordOk_s0, hΓordOk_v0, hctx_ord0, hcv_ord0, hρ_ord0⟩ :=
    checkKOrdFieldsM_sound (ι := ι) hE₀ hkE₀ hka hnl hst₀ hrlI hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hord
  have hρp_ord := envRep_wkN_params (Δ := Δord_val0) hρ_p
  have hσp_ord := subst_params_wf (Γ := Γp_val) (Δ := Δord_val0) hΓordOk_v0
  have hidxWF_v := (teleWF_transport_ctxConv hcv_p (hΔidxWF s)).2
  obtain ⟨_, htgtSz, tgtIdx, htgtDen, htgtTy⟩ :=
    checkKIdxArgs_sound hE₀ hkE₀ hka hst₁ hΓordOk_v0 hctx_ord0 hcv_ord0 hρ_ord0 (Nat.le_add_right _ _)
      hρp_ord hσp_ord hidxWF_v (hΔidxDen s) htgt
  have hrfBuild : ∀ r : Fin csig.nrecFields,
      let krf := kc.recursive[r.val]
      let s₁ := targetOf r
      ∃ (rf : RecField ζ₀ ι csig.nfields (csig.recursiveArity r) (.inl s₁)),
        krf.target = .inl s₁.val ∧
        KTele.Denotes E₀ ι.nlevels (ι.nparams + csig.nfields)
          (ι.nparams + csig.nfields + csig.recursiveArity r)
          krf.tele rf.tele ∧
        TeleWF E₀ (fun u => Level.imax u ⟦rlI⟧ ≤ ⟦rlI⟧)
          (Γp_syn ++ Δord_syn0) rf.tele ∧
        ∃ (hsz : krf.indices.size = ι.nindices s₁)
          (idx₀ : Fin (ι.nindices s₁) → Expr ζ₀ ι.nlevels (ι.nparams + csig.nfields + csig.recursiveArity r)),
          (∀ i : Fin (ι.nindices s₁), rf.indices i = (idx₀ i).map (.step .refl)) ∧
          (∀ i : Fin (ι.nindices s₁),
            KExpr.Denotes E₀ ι.nlevels (ι.nparams + csig.nfields + csig.recursiveArity r)
              (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (idx₀ i)) ∧
          (∀ i : Fin (ι.nindices s₁),
            E₀[(Γp_syn ++ Δord_syn0) ++ rf.tele] ⊢ idx₀ i :
              ((Δidx s₁).proj i).subst
                (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _))
                  fun prev : Fin i.val => idx₀ (prev.castLE i.isLt.le))) := by
    intro r
    obtain ⟨rfVs, rfCtx, visRf, sr₁, sr₂, sr₃, hsr₁, hkrfTgt, hrfT, hrfI⟩ := hrecs r
    obtain ⟨rf0, hrfTeleDen, hrfTeleWF, hrfIdxSz, idx₀, hrfIdxEq, hrfIdxDen, hrfIdxTy⟩ :=
      checkOrdinaryRecField_sound hE₀ hkE₀ hka hrlI hsr₁ hΓordOk_s0 hΓordOk_v0 hctx_ord0 hcv_p hcv_ord0
        hρ_p hρ_ord0 (hΔidxDen (targetOf r)) (hΔidxWF (targetOf r)) hrfT hrfI
    exact ⟨rf0, hkrfTgt, hrfTeleDen, hrfTeleWF, hrfIdxSz, idx₀, hrfIdxEq, hrfIdxDen, hrfIdxTy⟩
  obtain ⟨recFds, hrecFds⟩ := Classical.axiomOfChoice hrfBuild
  let ctor : Ctor ζ₀ ι s csig := {
    ordinary := fds0
    recursive := recFds
    targetIndices := tgtIdx
  }
  have hΔord_eq : Δord_syn0 = ctor.ordinaryTele :=
    ctx_eq_of_entries_add fun f => by rw [hfdEnt0 f, Ctor.ordinaryTeleAux_entry]; rfl
  refine ⟨ctor, hfdDen0, fun f => ?_, fun f => hfdSmall0 rfl f,
    ⟨htgtSz, htgtDen⟩, fun i => hΔord_eq ▸ htgtTy i, fun r => ?_⟩
  · obtain ⟨Δpre, hpreEnt, hpreWF⟩ := hfdWF0 f
    have hΔpre_eq : Δpre = ctor.ordinaryTeleAux f.val (Nat.le_of_lt f.isLt) :=
      ctx_eq_of_entries_add fun g => by rw [hpreEnt g, Ctor.ordinaryTeleAux_entry]; rfl
    rwa [← hΔpre_eq]
  · have hr := hrecFds r
    rw [← hΔord_eq]
    exact hr

private theorem except_map_isOk_eq_true {ε α β : Type} {f : α → β} {e : Except ε α}
    (h : (e.map f).isOk = true) : ∃ a, e = .ok a := by
  cases e with
  | error _ => cases h
  | «ok» a => exact ⟨a, rfl⟩

private theorem ordinaryRecStep_inv {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {psVs : List Val}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (ordVs : List Val) (ordCtx : VCtx) (krfArr : Array KRecField)
    (r : Nat) (sA sB : Store) (_ : r < krfArr.size) (hsA : StoreInv E₀ kI.nlevels sA)
    (hr : (do
        let krf ← StoreM.ofOption krfArr[r]?
        match krf.target with
        | Sum.inl s₁ => do
          let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
          let (rfVs, rfCtx) ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
          let _ ← checkTeleStore
            (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
            (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
            (evalM kE₀ ka kI.nlevels fuel)
            (convM kE₀ ka kI.nlevels fuel rfCtx)
            (FLevel.params kI.nlevels) psVs idxTele1 krf.indices
          pure ()
        | Sum.inr _ => StoreM.fail) sA = .ok ((), sB)) :
    StoreInv E₀ kI.nlevels sB := by
  obtain ⟨krf, _, hr⟩ := storeM_ofOption_bind_eq_some hr
  cases ht : krf.target with
  | inr _ => rw [ht] at hr; exact (storeM_fail_ne_some hr).elim
  | inl s₁ =>
    rw [ht] at hr
    obtain ⟨idxTele1, _, hr⟩ := storeM_ofOption_bind_eq_some hr
    obtain ⟨⟨rfVs, rfCtx⟩, sC, hrfT, hr⟩ := storeM_bind_eq_some hr
    have hsC := checkKTeleTypesM_inv hE₀ hkE₀ hka hsA hrfT
    obtain ⟨_, sD, hrfI, hr⟩ := storeM_bind_eq_some hr
    obtain ⟨_, rfl⟩ := storeM_pure_eq_some hr
    exact (checkTeleStore_eq_some hsC
      (fun _ _ _ _ h1 h2 => inferM_inv hE₀ hkE₀ hka h1 h2)
      (fun _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
      (fun _ _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
      (fun _ _ _ _ _ h1 h2 => convM_inv hE₀ hkE₀ hka h1 h2) hrfI).1

private theorem ordinaryCtorStep_inv {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {psVs : List Val} {psCtx : VCtx}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (cs : Array KCtor) (idxTeleS : Array KExpr)
    (c : Nat) (sA sB : Store) (_ : c < cs.size) (hsA : StoreInv E₀ kI.nlevels sA)
    (hc : (do
        let kc ← StoreM.ofOption cs[c]?
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary
        let _ ← checkTeleStore
          (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel)
          (convM kE₀ ka kI.nlevels fuel ordCtx)
          (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          match krf.target with
          | Sum.inl s₁ => do
            let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
            let (rfVs, rfCtx) ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
            let _ ← checkTeleStore
              (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
              (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
              (evalM kE₀ ka kI.nlevels fuel)
              (convM kE₀ ka kI.nlevels fuel rfCtx)
              (FLevel.params kI.nlevels) psVs idxTele1 krf.indices
            pure ()
          | Sum.inr _ => StoreM.fail) sA = .ok ((), sB)) :
    StoreInv E₀ kI.nlevels sB := by
  obtain ⟨kc, _, hc⟩ := storeM_ofOption_bind_eq_some hc
  obtain ⟨⟨ordVs, ordCtx⟩, sC, hord, hc⟩ := storeM_bind_eq_some hc
  have hsC := checkKOrdFieldsM_inv hE₀ hkE₀ hka hsA hord
  obtain ⟨_, sD, htgt, hc⟩ := storeM_bind_eq_some hc
  have hsD := (checkTeleStore_eq_some hsC
    (fun _ _ _ _ h1 h2 => inferM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ _ h1 h2 => convM_inv hE₀ hkE₀ hka h1 h2) htgt).1
  exact allMStore_inv hsD (ordinaryRecStep_inv hE₀ hkE₀ hka ordVs ordCtx kc.recursive) hc

private theorem unpackIndIndices_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive}
    {Γp_syn Γp_val : Ctx ζ₀ kI.nlevels 0 kI.params.size}
    {psVs : List Val} {psCtx : VCtx} {st1 st2 : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hst1 : StoreInv E₀ kI.nlevels st1)
    (hΓpOk_s : E₀[Γp_syn] ⊢ ok) (hΓpOk_v : E₀[Γp_val] ⊢ ok)
    (hctx_p : VCtxRep E₀ Γp_val psCtx) (hcv_p : CtxConv E₀ Γp_syn Γp_val)
    (hρ_p : EnvRep E₀ Γp_val (VEnv.mk (FLevel.params kI.nlevels) psVs) RawLevel.param Subst.id)
    (hidxAll : (allMStore kI.indices.size fun i => do
        let idxTele ← StoreM.ofOption kI.indices[i]?
        let _ ← checkKTeleTypesM kE₀ ka kI.nlevels fuel none psVs psCtx idxTele
        pure ()) st1 = .ok ((), st2)) :
    StoreInv E₀ kI.nlevels st2 ∧
    ∃ Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size),
      (∀ s : Fin kI.indices.size,
        KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size)
          kI.indices[s.val] (Δidx s)) ∧
      (∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s)) := by
  obtain ⟨hst2, hidxEach⟩ := allMStore_eq_some hst1 (fun i sA sB _ hsA hstep => by
    obtain ⟨idxTele, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨⟨_, _⟩, sC, hkt, hstep⟩ := storeM_bind_eq_some hstep
    obtain ⟨_, rfl⟩ := storeM_pure_eq_some hstep
    exact checkKTeleTypesM_inv hE₀ hkE₀ hka hsA hkt) hidxAll
  have hidxSpec : ∀ s : Fin kI.indices.size,
      ∃ Δidx : Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size),
        KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size)
          kI.indices[s.val] Δidx ∧
        TeleWF E₀ (fun _ => True) Γp_syn Δidx := by
    intro s
    obtain ⟨sA, sB, hsA, _, hs⟩ := hidxEach s.val s.isLt
    obtain ⟨idxTele, hidxEq, hs⟩ := storeM_ofOption_bind_eq_some hs
    rw [Array.getElem?_eq_getElem s.isLt] at hidxEq
    obtain rfl := Option.some.inj hidxEq
    obtain ⟨⟨outVs, outCtx⟩, sC, hkt, _⟩ := storeM_bind_eq_some hs
    obtain ⟨_, Δs, _, hΔsDen, hΔsWF, _, _, _, _, _⟩ :=
      checkKTeleTypesM_sound hE₀ hkE₀ hka hsA hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hkt
    exact ⟨Δs, hΔsDen, hΔsWF.mono fun _ => trivial⟩
  obtain ⟨Δidx, hΔidxSpec⟩ := Classical.axiomOfChoice hidxSpec
  exact ⟨hst2, Δidx, fun s => (hΔidxSpec s).1, fun s => (hΔidxSpec s).2⟩

private theorem unpackOrdinaryRec_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {psVs ordVs : List Val} {ordCtx : VCtx}
    {krfArr : Array KRecField} {sr₁ sr₂_end : Store}
    (hsr₁ : StoreInv E₀ kI.nlevels sr₁) {r : Fin krfArr.size}
    (hr : (do
        let krf ← StoreM.ofOption krfArr[r.val]?
        match krf.target with
        | Sum.inl s₁ => do
          let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
          let (rfVs, rfCtx) ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
          let _ ← checkTeleStore
            (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
            (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
            (evalM kE₀ ka kI.nlevels fuel)
            (convM kE₀ ka kI.nlevels fuel rfCtx)
            (FLevel.params kI.nlevels) psVs idxTele1 krf.indices
          pure ()
        | Sum.inr _ => StoreM.fail) sr₁ = .ok ((), sr₂_end)) :
    let krf := krfArr[r.val]
    ∃ (s₁ : Fin kI.indices.size) (rfVs : List Val) (rfCtx : VCtx) (visRf : Array Val) (sr₁' sr₂ sr₃ : Store),
      StoreInv E₀ kI.nlevels sr₁' ∧
      krf.target = .inl s₁.val ∧
      checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁' = .ok ((rfVs, rfCtx), sr₂) ∧
      checkTeleStore
        (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
        (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
        (evalM kE₀ ka kI.nlevels fuel)
        (convM kE₀ ka kI.nlevels fuel rfCtx)
        (FLevel.params kI.nlevels) psVs kI.indices[s₁.val] krf.indices sr₂ = .ok (visRf, sr₃) := by
  obtain ⟨krf, hkrfEq, hr⟩ := storeM_ofOption_bind_eq_some hr
  rw [Array.getElem?_eq_getElem r.isLt] at hkrfEq
  obtain rfl := Option.some.inj hkrfEq
  cases ht : (krfArr[r.val]).target with
  | inr a => rw [ht] at hr; exact (storeM_fail_ne_some hr).elim
  | inl s₁ =>
    rw [ht] at hr
    obtain ⟨idxTele1, hidx1, hr⟩ := storeM_ofOption_bind_eq_some hr
    have hs₁lt : s₁ < kI.indices.size := by
      by_contra hge
      have hnone : kI.indices[s₁]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hidx1; cases hidx1
    rw [Array.getElem?_eq_getElem hs₁lt] at hidx1
    obtain rfl := Option.some.inj hidx1
    obtain ⟨⟨rfVs, rfCtx⟩, sr₂, hrfT, hr⟩ := storeM_bind_eq_some hr
    obtain ⟨visRf, sr₃, hrfI, _⟩ := storeM_bind_eq_some hr
    exact ⟨⟨s₁, hs₁lt⟩, rfVs, rfCtx, visRf, sr₁, sr₂, sr₃, hsr₁, ht, hrfT, hrfI⟩

private structure OrdCtorCheckData {ζ₀ : Sigs} (E₀ : Env ζ₀) (fuel : Nat)
    (kE₀ : KEnv) (ka : KAccel) (kI : KInductive) (psVs : List Val) (psCtx : VCtx)
    (idxTeleS : Array KExpr) (kc : KCtor) where
  ordVs : List Val
  ordCtx : VCtx
  visTgt : Array Val
  st₀ : Store
  st₁ : Store
  st₂ : Store
  hst₀ : StoreInv E₀ kI.nlevels st₀
  hord : checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary st₀ = .ok ((ordVs, ordCtx), st₁)
  htgt : checkTeleStore
    (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
    (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
    (evalM kE₀ ka kI.nlevels fuel)
    (convM kE₀ ka kI.nlevels fuel ordCtx)
    (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices st₁ = .ok (visTgt, st₂)
  targetOf : Fin kc.recursive.size → Fin kI.indices.size
  hrecs : ∀ r : Fin kc.recursive.size,
    let krf := kc.recursive[r.val]
    ∃ (rfVs : List Val) (rfCtx : VCtx) (visRf : Array Val) (sr₁ sr₂ sr₃ : Store),
      StoreInv E₀ kI.nlevels sr₁ ∧
      krf.target = .inl (targetOf r).val ∧
      checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂) ∧
      checkTeleStore
        (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
        (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
        (evalM kE₀ ka kI.nlevels fuel)
        (convM kE₀ ka kI.nlevels fuel rfCtx)
        (FLevel.params kI.nlevels) psVs kI.indices[(targetOf r).val] krf.indices sr₂ = .ok (visRf, sr₃)

private theorem unpackOrdinaryOneCtor_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {psVs : List Val} {psCtx : VCtx}
    {idxTeleS : Array KExpr} {kc : KCtor} {st₀ stEnd : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hst₀ : StoreInv E₀ kI.nlevels st₀)
    (hc : (do
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary
        let _ ← checkTeleStore
          (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel)
          (convM kE₀ ka kI.nlevels fuel ordCtx)
          (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          match krf.target with
          | Sum.inl s₁ => do
            let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
            let (rfVs, rfCtx) ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
            let _ ← checkTeleStore
              (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
              (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
              (evalM kE₀ ka kI.nlevels fuel)
              (convM kE₀ ka kI.nlevels fuel rfCtx)
              (FLevel.params kI.nlevels) psVs idxTele1 krf.indices
            pure ()
          | Sum.inr _ => StoreM.fail) st₀ = .ok ((), stEnd)) :
    Nonempty (OrdCtorCheckData E₀ fuel kE₀ ka kI psVs psCtx idxTeleS kc) := by
  obtain ⟨⟨ordVs, ordCtx⟩, st₁, hord, hc⟩ := storeM_bind_eq_some hc
  have hst₁ := checkKOrdFieldsM_inv hE₀ hkE₀ hka hst₀ hord
  obtain ⟨visTgt, st₂, htgt, hc⟩ := storeM_bind_eq_some hc
  have hst₂ := (checkTeleStore_eq_some hst₁
    (fun _ _ _ _ h1 h2 => inferM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ _ h1 h2 => evalM_inv hE₀ hkE₀ hka h1 h2)
    (fun _ _ _ _ _ h1 h2 => convM_inv hE₀ hkE₀ hka h1 h2) htgt).1
  obtain ⟨_, hrAll⟩ := allMStore_eq_some hst₂
    (ordinaryRecStep_inv hE₀ hkE₀ hka ordVs ordCtx kc.recursive) hc
  have hrecsEx : ∀ r : Fin kc.recursive.size,
      let krf := kc.recursive[r.val]
      ∃ (s₁ : Fin kI.indices.size) (rfVs : List Val) (rfCtx : VCtx) (visRf : Array Val) (sr₁ sr₂ sr₃ : Store),
        StoreInv E₀ kI.nlevels sr₁ ∧
        krf.target = .inl s₁.val ∧
        checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂) ∧
        checkTeleStore
          (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
          (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
          (evalM kE₀ ka kI.nlevels fuel)
          (convM kE₀ ka kI.nlevels fuel rfCtx)
          (FLevel.params kI.nlevels) psVs kI.indices[s₁.val] krf.indices sr₂ = .ok (visRf, sr₃) := fun r => by
    obtain ⟨sr₁, _, hsr₁, _, hr⟩ := hrAll r.val r.isLt
    exact unpackOrdinaryRec_check hsr₁ hr
  obtain ⟨targetOf, hrecs⟩ := Classical.axiomOfChoice hrecsEx
  exact ⟨⟨ordVs, ordCtx, visTgt, st₀, st₁, st₂, hst₀, hord, htgt, targetOf, hrecs⟩⟩

private theorem unpackOrdinaryCtors_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {psVs : List Val} {psCtx : VCtx}
    {st2 stEnd : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (hst2 : StoreInv E₀ kI.nlevels st2)
    (h : (allMStore kI.ctors.size fun s => do
        let cs ← StoreM.ofOption kI.ctors[s]?
        let idxTeleS ← StoreM.ofOption kI.indices[s]?
        allMStore cs.size fun c => do
          let kc ← StoreM.ofOption cs[c]?
          let (ordVs, ordCtx) ← checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary
          let _ ← checkTeleStore
            (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
            (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
            (evalM kE₀ ka kI.nlevels fuel)
            (convM kE₀ ka kI.nlevels fuel ordCtx)
            (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices
          allMStore kc.recursive.size fun r => do
            let krf ← StoreM.ofOption kc.recursive[r]?
            match krf.target with
            | Sum.inl s₁ => do
              let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
              let (rfVs, rfCtx) ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
              let _ ← checkTeleStore
                (inferM kE₀ ka kI.nlevels fuel rfCtx · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
                (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) rfVs))
                (evalM kE₀ ka kI.nlevels fuel)
                (convM kE₀ ka kI.nlevels fuel rfCtx)
                (FLevel.params kI.nlevels) psVs idxTele1 krf.indices
              pure ()
            | Sum.inr _ => StoreM.fail) st2 = .ok ((), stEnd)) :
    ∀ (s : Fin kI.indices.size) (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size),
      Nonempty (OrdCtorCheckData E₀ fuel kE₀ ka kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val])) := by
  obtain ⟨_, hctorAll⟩ := allMStore_eq_some hst2 (fun s sA sB _ hsA hs => by
    obtain ⟨cs, _, hs⟩ := storeM_ofOption_bind_eq_some hs
    obtain ⟨idxTeleS, _, hs⟩ := storeM_ofOption_bind_eq_some hs
    exact allMStore_inv hsA (ordinaryCtorStep_inv hE₀ hkE₀ hka cs idxTeleS) hs) h
  intro s c
  have hs_ct : s.val < kI.ctors.size := hszIC_eq ▸ s.isLt
  obtain ⟨sA, _, hsA, _, hs⟩ := hctorAll s.val hs_ct
  obtain ⟨cs, hcsEq, hs⟩ := storeM_ofOption_bind_eq_some hs
  rw [Array.getElem?_eq_getElem hs_ct] at hcsEq
  obtain rfl := Option.some.inj hcsEq
  obtain ⟨idxTeleS, hidxSEq, hs⟩ := storeM_ofOption_bind_eq_some hs
  rw [Array.getElem?_eq_getElem s.isLt] at hidxSEq
  obtain rfl := Option.some.inj hidxSEq
  obtain ⟨_, hcAll⟩ := allMStore_eq_some hsA (ordinaryCtorStep_inv hE₀ hkE₀ hka (kI.ctors[s.val]'hs_ct) kI.indices[s.val]) hs
  obtain ⟨st₀, _, hst₀, _, hc⟩ := hcAll c.val c.isLt
  obtain ⟨kc, hkcEq, hc⟩ := storeM_ofOption_bind_eq_some hc
  rw [Array.getElem?_eq_getElem c.isLt] at hkcEq
  obtain rfl := Option.some.inj hkcEq
  exact unpackOrdinaryOneCtor_check hE₀ hkE₀ hka hst₀ hc

private theorem ordinaryInductive_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {kE₀ : KEnv} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (haux0 : kI.auxSorts.size = 0) (hrlI : FLevel.Denotes kI.level rlI)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (targetOf : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      Fin ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]).recursive.size → Fin kI.indices.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (hΓpDen : KTele.Denotes E₀ kI.nlevels 0 kI.params.size kI.params Γp_syn)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s)) :
    let ι : IndSig := {
      nlevels := kI.nlevels
      nparams := kI.params.size
      nsorts := kI.indices.size
      nnested := 0
      nindices := fun s => kI.indices[s.val].size
      nctors := fun s => (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size
      ctors := fun s c =>
        let kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]
        { nfields := kc.ordinary.size
          nrecFields := kc.recursive.size
          recursiveArity := fun r => kc.recursive[r.val].tele.size
          recursiveTarget := fun r => .inl (targetOf s c r) }
      auxNindices := fun a => a.elim0
      auxNctors := fun a => a.elim0
      auxCtors := fun a => a.elim0
    }
    ∀ (ctors : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → Ctor ζ₀ ι s (ι.ctors s c)),
      (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
        OrdCtorSpec E₀ ι rlI Γp_syn Δidx s ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]) (targetOf s c) (ctors s c)) →
      let I : Inductive ζ₀ ι := {
        params := Γp_syn
        indices := Δidx
        level := ⟦rlI⟧
        ctors := ctors
        auxSorts := fun a => a.elim0
      }
      KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  intro ι ctors hctors I
  have hlu : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
    rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
  refine hkE₀.snoc (.«inductive» hlu ?_)
  have hblk : ((E₀.snoc (.«inductive» I)).get .here).block = I.map (.step .refl) := rfl
  rw [hblk]
  refine ⟨rfl, hΓpDen.map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), rfl,
    fun s => (hΔidxDen s).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl),
    ⟨rlI, hrlI, rfl⟩, hszIC_eq.symm, fun _ => rfl, fun s c => ?_, haux0, fun a => a.elim0⟩
  have hcb := hctors s c
  refine ⟨rfl, fun f => (hcb.1 f).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), rfl,
    fun r => ?_, hcb.2.2.2.1.1, fun i => (hcb.2.2.2.1.2 i).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl)⟩
  obtain ⟨hkrfTgt, hrfTeleDen, _, hsz, idx₀, hidxEq, hidxDen, _⟩ := hcb.2.2.2.2.2 r
  refine ⟨hkrfTgt, hrfTeleDen.map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), hsz, fun i => ?_⟩
  change KExpr.Denotes _ _ _ _
    ((((I.ctors s c).recursive r).indices i).mapHead
      ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι)) |>.instSelf .here)
  rw [expr_instSelf_here_mapHead_step, hidxEq i]
  exact (hidxDen i).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl)

private theorem assembleOrdinaryInductive {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {kE₀ : KEnv} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (haux0 : kI.auxSorts.size = 0) (hrlI : FLevel.Denotes kI.level rlI)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (targetOf : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      Fin ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]).recursive.size → Fin kI.indices.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (hΓpDen : KTele.Denotes E₀ kI.nlevels 0 kI.params.size kI.params Γp_syn)
    (hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s))
    (hΔidxWF : ∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s)) :
    let ι : IndSig := {
      nlevels := kI.nlevels
      nparams := kI.params.size
      nsorts := kI.indices.size
      nnested := 0
      nindices := fun s => kI.indices[s.val].size
      nctors := fun s => (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size
      ctors := fun s c =>
        let kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]
        { nfields := kc.ordinary.size
          nrecFields := kc.recursive.size
          recursiveArity := fun r => kc.recursive[r.val].tele.size
          recursiveTarget := fun r => .inl (targetOf s c r) }
      auxNindices := fun a => a.elim0
      auxNctors := fun a => a.elim0
      auxCtors := fun a => a.elim0
    }
    ∀ (ctors : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → Ctor ζ₀ ι s (ι.ctors s c)),
      (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
        OrdCtorSpec E₀ ι rlI Γp_syn Δidx s ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]) (targetOf s c) (ctors s c)) →
      ∃ (I : Inductive ζ₀ ι),
        InductiveBlockWF E₀ I ∧
        I.SetSmall E₀ ∧
        EnvWF (E₀.snoc (.«inductive» I)) ∧
        KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  intro ι ctors hctors
  let I : Inductive ζ₀ ι := {
    params := Γp_syn
    indices := Δidx
    level := ⟦rlI⟧
    ctors := ctors
    auxSorts := fun a => a.elim0
  }
  have hIWF : InductiveBlockWF E₀ I := by
    refine ⟨hΓpWF, hΔidxWF, fun s c => ?_, fun a => a.elim0⟩
    have hcb := hctors s c
    refine ⟨hcb.2.1, fun r => ?_, fun i => ?_⟩
    · obtain ⟨_, _, hrfTeleWF, _, idx₀, hidxEq, _, hidxTy⟩ := hcb.2.2.2.2.2 r
      refine ⟨hrfTeleWF.mono fun _ => trivial, fun i => ?_⟩
      have hd := Defeq.toNoRec (I := I) (hidxTy i)
      rw [hidxEq i]
      have hidxEqFun : ((I.ctors s c).recursive r).indices = fun j => (idx₀ j).map (.step .refl) :=
        funext fun j => hidxEq j
      have htyEq :
          (E₀.snoc (.«inductive» I)).allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
            (fun p => .var ⟨p.val, by omega⟩) ((I.ctors s c).recursive r).indices i =
          (((Δidx (targetOf s c r)).proj i).subst
            (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _))
              fun prev : Fin i.val => idx₀ (prev.castLE i.isLt.le))).map (.step .refl) := by
        rw [hidxEqFun]
        exact snoc_ind_allIndexType_here_inl E₀ I (targetOf s c r)
          (fun p => .var ⟨p.val, by omega⟩) idx₀ i
      rw [htyEq]
      exact hd
    · have ht := hcb.2.2.2.2.1 i
      dsimp only [Inductive.indexType, I]
      rw [Expr.instL_param]
      exact ht
  have hISmall : I.SetSmall E₀ := by
    refine ⟨rfl, fun s c f => (hctors s c).2.2.1 f, fun s c r => ?_⟩
    obtain ⟨_, _, hrfTeleWF, _, idx₀, hidxEq, _, hidxTy⟩ := (hctors s c).2.2.2.2.2 r
    refine ⟨hrfTeleWF, idx₀, fun i => hidxEq i, fun i => ?_⟩
    dsimp only [Inductive.indexType, IndSig.primarySort, I]
    rw [Expr.instL_param]
    exact hidxTy i
  have hent : EntryWF E₀ (.«inductive» I) := .«inductive» hIWF
  exact ⟨I, hIWF, hISmall, .snoc hE₀ hent,
    ordinaryInductive_denotes hkE₀ haux0 hrlI hszIC_eq targetOf Γp_syn Δidx hΓpDen hΔidxDen ctors hctors⟩

theorem checkOrdinaryInductive_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel : Nat}
    {kE₀ : KEnv} {ka : KAccel} {kI : KInductive}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkOrdinaryInductive fuel kE₀ kI ka = true) :
    ∃ (ι : IndSig) (I : Inductive ζ₀ ι),
      InductiveBlockWF E₀ I ∧
      I.SetSmall E₀ ∧
      EnvWF (E₀.snoc (.«inductive» I)) ∧
      KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  unfold checkOrdinaryInductive checkOrdinaryInductiveRes at h
  obtain ⟨⟨⟨⟩, stEnd⟩, h⟩ := except_map_isOk_eq_true h
  obtain ⟨hauxEmpty, h⟩ := storeM_guard_bind_eq_some h
  have haux0 : kI.auxSorts.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hauxEmpty
  obtain ⟨hlv, h⟩ := storeM_guard_bind_eq_some h
  obtain ⟨rlI, hrlI⟩ := checkLevelValid_sound hlv
  obtain ⟨hszIC, h⟩ := storeM_guard_bind_eq_some h
  have hszIC_eq : kI.indices.size = kI.ctors.size := beq_iff_eq.mp hszIC
  obtain ⟨⟨psVs, psCtx⟩, st1, hps, h⟩ := storeM_bind_eq_some h
  obtain ⟨⟨⟩, st2, hidxAll, h⟩ := storeM_bind_eq_some h
  obtain ⟨hst1, Γp_syn, Γp_val, hΓpDen, hΓpWF0, hΓpOk_s, hΓpOk_v, hctx_p, hcv_p, hρ_p⟩ :=
    checkKTeleTypesM_zero_sound hE₀ hkE₀ hka (StoreInv.empty (E := E₀) (ℓ := kI.nlevels)) hps
  have hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn := hΓpWF0.mono fun _ => trivial
  obtain ⟨hst2, Δidx, hΔidxDen, hΔidxWF⟩ :=
    unpackIndIndices_check hE₀ hkE₀ hka hst1 hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hidxAll
  have hctorData := unpackOrdinaryCtors_check hE₀ hkE₀ hka hszIC_eq hst2 h
  let cd (s : Fin kI.indices.size) (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) :=
    Classical.choice (hctorData s c)
  let targetOf (s : Fin kI.indices.size) (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) :=
    (cd s c).targetOf
  let ι : IndSig := {
    nlevels := kI.nlevels
    nparams := kI.params.size
    nsorts := kI.indices.size
    nnested := 0
    nindices := fun s => kI.indices[s.val].size
    nctors := fun s => (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size
    ctors := fun s c =>
      let kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]
      { nfields := kc.ordinary.size
        nrecFields := kc.recursive.size
        recursiveArity := fun r => kc.recursive[r.val].tele.size
        recursiveTarget := fun r => .inl (targetOf s c r) }
    auxNindices := fun a => a.elim0
    auxNctors := fun a => a.elim0
    auxCtors := fun a => a.elim0
  }
  have hctorBuild := fun (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) =>
    checkOrdinaryCtor_sound (ι := ι) (s := s)
      (kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val])
      (targetOf := targetOf s c) hE₀ hkE₀ hka rfl rfl hrlI (cd s c).hst₀
      hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hΔidxDen hΔidxWF (cd s c).hord (cd s c).htgt (cd s c).hrecs
  obtain ⟨ctors, hctors⟩ := Classical.axiomOfChoice fun s => Classical.axiomOfChoice (hctorBuild s)
  obtain ⟨I, hI⟩ := assembleOrdinaryInductive hE₀ hkE₀ haux0 hrlI hszIC_eq targetOf Γp_syn Δidx hΓpDen hΓpWF hΔidxDen hΔidxWF ctors hctors
  exact ⟨ι, I, hI⟩

/-! ### Helper lemmas for general (nested / self-indexed) inductive blocks -/

private def dummyCtx {ζ : Sigs} {ℓ : Nat} (a : Nat) : (k : Nat) → Ctx ζ ℓ a (a + k)
  | 0 => .nil
  | k + 1 => (dummyCtx a k).snoc (.sort .zero)

private def dummyCtor {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested} :
    Ctor ζ ι s csig where
  ordinary _ := ⟨.sort .zero, .zero⟩
  recursive r := {
    tele := dummyCtx (ι.nparams + csig.nfields) (csig.recursiveArity r)
    indices := fun _ => .sort .zero
    indices_noSelf := fun _ => trivial
  }
  targetIndices _ := .sort .zero

private def dummyAuxCtor {ζ : Sigs} {ι : IndSig} {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested} :
    AuxCtor ζ ι a asig where
  ihTele f := dummyCtx (ι.nparams + asig.ctorNfields + asig.ctorNrecFields) (asig.ihArity f)
  ihIndices _ _ := .sort .zero
  ihTele_noSelf f := by
    have hgo : ∀ (k : Nat), (dummyCtx (ζ := ζ.snoc (.inductive ι)) (ℓ := ι.nlevels)
        (ι.nparams + asig.ctorNfields + asig.ctorNrecFields) k).Forall fun _ t => t.NoSelfCtorRecr := by
      intro k; induction k with
      | zero => exact .nil
      | succ k ih => exact .snoc ih trivial
    exact hgo (asig.ihArity f)
  ihIndices_noSelf _ _ := trivial

private theorem expr_wk_subst_lift {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    e.wk.subst σ.lift = (e.subst σ).wk := by
  rw [Expr.wk, Expr.wkFrom, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
  congr 1
  funext v
  simp [Subst.precomp, Subst.rename, Subst.lift, Ren.wkFrom, Expr.wk, Expr.wkFrom, v.isLt]

private theorem SubstWFR.lift {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ m n : Nat}
    {Γ₁ : Ctx ζ ℓ 0 m} {Γ₂ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ m n}
    {t : Expr ζ ℓ m} {u : Level ℓ}
    (hσ : SubstWFR E K Γ₁ Γ₂ σ) (ht : E[Γ₂] ⊢[K] t.subst σ : .sort u) :
    SubstWFR E K (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    have htwk : E[Γ₂.snoc (t.subst σ)] ⊢[K] (t.subst σ).wk : .sort u := ht.wk (t.subst σ)
    have hv := DefeqR.var (E := E) (K := K) (Γ := Γ₂.snoc (t.subst σ)) (v := Fin.last n)
      (by simpa [Ctx.get] using htwk)
    simpa [Subst.lift, Ctx.get, expr_wk_subst_lift] using hv
  | cast w =>
    have hne : w.val ≠ m := Nat.ne_of_lt w.isLt
    have hw := (hσ w).wk (t.subst σ)
    simpa [Subst.lift, Ctx.get, hne, expr_wk_subst_lift] using hw

private theorem SubstWFR.liftN_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b k : Nat} {P : Level ℓ → Prop}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hσ : SubstWFR E K Γ₀ Γ σ) (hΔ : TeleWFR E K P Γ₀ Δ) :
    TeleWFR E K P Γ (Ctx.substN σ k Δ) ∧
    SubstWFR E K (Γ₀ ++ Δ) (Γ ++ Ctx.substN σ k Δ) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact ⟨.nil, by simpa [Subst.liftN] using hσ⟩
  | snoc k Δ t ih =>
    cases hΔ with | snoc hΔ ht =>
    obtain ⟨u, hPu, hty⟩ := ht
    obtain ⟨hprev, hσlift⟩ := ih hΔ
    have hty' : E[Γ ++ Ctx.substN σ k Δ] ⊢[K] t.subst (σ.liftN k) : .sort u := hty.substitution hσlift
    exact ⟨.snoc hprev ⟨u, hPu, hty'⟩, by simpa [Ctx.substN, Subst.liftN] using SubstWFR.lift hσlift hty'⟩

private theorem TeleWFR.append_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b c : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h₁ : TeleWFR E K P Γ Δ₁) (h₂ : TeleWFR E K P (Γ ++ Δ₁) Δ₂) :
    TeleWFR E K P Γ (Δ₁ ++ Δ₂) := by
  induction h₂ with
  | nil => exact h₁
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    refine .snoc ih ⟨u, hPu, ?_⟩
    rwa [Tele.append_assoc] at hty

private theorem TeleWFR.split_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b c : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h : TeleWFR E K P Γ (Δ₁ ++ Δ₂)) :
    TeleWFR E K P Γ Δ₁ ∧ TeleWFR E K P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨h, .nil⟩
  | snoc Δ₂ t ih =>
    cases h with | snoc hprev ht =>
    obtain ⟨h₁, h₂⟩ := ih hprev
    obtain ⟨u, hPu, hty⟩ := ht
    refine ⟨h₁, .snoc h₂ ⟨u, hPu, ?_⟩⟩
    change DefeqR E K (Γ ++ (Δ₁ ++ Δ₂)) t t (.sort u) at hty
    rwa [← Tele.append_assoc] at hty

private theorem TeleWFR.substN₂_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b k₁ k₂ : Nat} {P : Level ℓ → Prop}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k₁ + k₂)}
    {σ : Subst ζ ℓ a b}
    (hσ : SubstWFR E K Γ₀ Γ σ) (hΔ : TeleWFR E K P Γ₀ Δ) :
    TeleWFR E K P Γ (Ctx.substN₂ σ k₁ k₂ Δ) := by
  have hsp : (Tele.split (Nat.le_add_right a k₁) k₂ Δ).1 ++ (Tele.split (Nat.le_add_right a k₁) k₂ Δ).2 = Δ :=
    Tele.append_split (Nat.le_add_right a k₁) Δ
  rw [← hsp] at hΔ ⊢
  obtain ⟨hΔ₁, hΔ₂⟩ := TeleWFR.split_wf hΔ
  obtain ⟨h1, hσ1⟩ := SubstWFR.liftN_wf hσ hΔ₁
  obtain ⟨h2, _⟩ := SubstWFR.liftN_wf hσ1 hΔ₂
  rw [Ctx.substN₂_append]
  exact TeleWFR.append_wf h1 h2

private theorem TeleWFR.appendCtxWF {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hΔ : TeleWFR E K P Γ Δ) (hΓ : CtxWFR E K Γ) :
    CtxWFR E K (Γ ++ Δ) := by
  induction hΔ with
  | nil => exact hΓ
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih ⟨u, hty⟩

/-- Well-formedness of an auxiliary constructor's container field telescope in `DefeqNoRec E₀ I_hdr`. -/
private theorem auxFieldTele_wf_noRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I_hdr : Inductive ζ₀ ι} {η_a : Head ζ₀ (.inductive ι_a)}
    {s_a : Fin ι_a.nsorts} {c_a : Fin (ι_a.nctors s_a)}
    {auxLevels : Fin ι_a.nlevels → Level ι.nlevels}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    (hE₀ : EnvWF E₀)
    (hauxP : ∀ q : Fin ι_a.nparams,
      DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (auxParams q) (auxParams q)
        (((E₀.snoc (.«inductive» I_hdr)).get (.there η_a)).block.paramType auxLevels auxParams q)) :
    let E' := E₀.snoc (.«inductive» I_hdr)
    let I_a := (E'.get (.there η_a)).block
    TeleWFNoRec E₀ I_hdr (fun _ => True) (I_hdr.params.map (.step .refl))
      ((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) auxLevels auxParams) := by
  intro E' I_a
  have hBa : InductiveWF E₀ η_a := hE₀.inductiveWF η_a
  have hΓa : E₀[(E₀.get η_a).block.params] ⊢ ok := by
    simpa using hBa.params.appendCtxWF .nil
  have hvarP : ∀ p : Fin ι_a.nparams,
      E₀[(E₀.get η_a).block.params] ⊢ .var p :
        (E₀.get η_a).block.paramType Level.param .var p := by
    intro p
    change E₀[(E₀.get η_a).block.params] ⊢ .var p : (E₀.get η_a).block.paramType Level.param Subst.id p
    rw [← Inductive.paramType_eq_get_subst, Expr.instL_param, Expr.subst_id]
    exact hΓa.var p
  have hFT0 := hBa.fieldTele s_a c_a hΓa hvarP
  have hFT1 : TeleWFNoRec E₀ I_hdr (fun _ => True)
      ((E₀.get η_a).block.params.map (.step .refl))
      (((E₀.get η_a).block.ctors s_a c_a).fieldTele (E₀.get η_a).block η_a Level.param .var |>.map (.step .refl)) :=
    TeleWF.toNoRec (I := I_hdr) hFT0
  have hFT2 := TeleWFR.instLevel (Q := fun _ => True) auxLevels (fun _ => trivial) hFT1
  have hblk : I_a = (E₀.get η_a).block.map (.step .refl) :=
    Entry.block_map (E₀.get η_a) (.step .refl)
  have hσ : SubstWFR E' .noRec
      (((E₀.get η_a).block.params.map (.step .refl)){auxLevels})
      (I_hdr.params.map (.step .refl)) auxParams := by
    intro q
    have hq := hauxP q
    change DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (auxParams q) (auxParams q)
      (I_a.paramType auxLevels auxParams q) at hq
    rw [hblk, ← Inductive.paramType_eq_get_subst] at hq
    dsimp only [Inductive.map] at hq
    rw [← Ctx.get_instL]
    exact hq
  have hFT3 := TeleWFR.substN₂_wf hσ hFT2
  have heq :
      Ctx.substN₂ auxParams (ι_a.ctors s_a c_a).nfields (ι_a.ctors s_a c_a).nrecFields
        ((((E₀.get η_a).block.ctors s_a c_a).fieldTele (E₀.get η_a).block η_a Level.param .var).map (.step .refl)){auxLevels} =
      (I_a.ctors s_a c_a).fieldTele I_a (.there η_a) auxLevels auxParams := by
    rw [Ctor.fieldTele_map, Ctor.fieldTele_instL, Ctor.fieldTele_subst, hblk]
    rfl
  rwa [heq] at hFT3

private theorem buildAuxFieldTele_denotes_ord {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I : Inductive ζ₀ ι} {kaux : KAuxSort} {kIa : KInductive}
    {η_a : Head ζ₀ (.inductive ι_a)} {s_a : Fin ι_a.nsorts} {c_a : Fin (ι_a.nctors s_a)}
    {rls_a : Fin ι_a.nlevels → RawLevel ι.nlevels}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    {kcA : KCtor} {j : Nat}
    (hls_sz : kaux.levels.size = ι_a.nlevels)
    (hdls : ∀ k : Fin ι_a.nlevels, FLevel.Denotes (kaux.levels[k.val]'(hls_sz.symm ▸ k.isLt)) (rls_a k))
    (hps_sz : kaux.params.size = ι_a.nparams)
    (hdps : ∀ q : Fin ι_a.nparams,
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
        (kaux.params[q.val]'(hps_sz.symm ▸ q.isLt)) (auxParams q))
    (hkcDen : KCtor.Denotes (E₀.snoc (.«inductive» I)) (.there η_a) kcA
      (((E₀.snoc (.«inductive» I)).get (.there η_a)).block.ctors s_a c_a))
    (hnf : kcA.ordinary.size = (ι_a.ctors s_a c_a).nfields)
    (hnr : kcA.recursive.size = (ι_a.ctors s_a c_a).nrecFields)
    (hjf : j < (ι_a.ctors s_a c_a).nfields) :
    let E' := E₀.snoc (.«inductive» I)
    let I_a := (E'.get (.there η_a)).block
    KExpr.Denotes E' ι.nlevels (ι.nparams + j)
      ((Array.ofFn (fun f : Fin kcA.ordinary.size =>
          (kcA.ordinary[f]).type.instSubst kaux.levels
            (kaux.params.map (·.lift 0 f.val) ++
              Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))) 0) ++
        Array.ofFn (fun r : Fin kcA.recursive.size =>
          (kRecFieldTypeExpr kaux.containerPos kIa kcA.ordinary.size kcA.recursive[r]).instSubst
            kaux.levels
            (kaux.params.map (·.lift 0 (kcA.ordinary.size + r.val)) ++
              Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size + r.val - 1 - q.val))) 0))[j]'(by simp [hnf, hnr]; omega))
      (((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) (fun k => ⟦rls_a k⟧) auxParams).entry
        (Nat.le_add_right ι.nparams j) (by omega)) := by
  intro E' I_a
  have hget : (Array.ofFn (fun f : Fin kcA.ordinary.size =>
        (kcA.ordinary[f]).type.instSubst kaux.levels
          (kaux.params.map (·.lift 0 f.val) ++
            Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))) 0) ++
      Array.ofFn (fun r : Fin kcA.recursive.size =>
        (kRecFieldTypeExpr kaux.containerPos kIa kcA.ordinary.size kcA.recursive[r]).instSubst
          kaux.levels
          (kaux.params.map (·.lift 0 (kcA.ordinary.size + r.val)) ++
            Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size + r.val - 1 - q.val))) 0))[j]'(by simp [hnf, hnr]; omega) =
      (kcA.ordinary[j]'(hnf.symm ▸ hjf)).type.instSubst kaux.levels
        (kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val))) 0 := by
    rw [Array.getElem_append_left (by rw [Array.size_ofFn, hnf]; exact hjf)]
    simp only [Array.getElem_ofFn]; rfl
  rw [hget]
  let f : Fin (ι_a.ctors s_a c_a).nfields := ⟨j, hjf⟩
  have hfdDen : KExpr.Denotes E' ι_a.nlevels (ι_a.nparams + j)
      (kcA.ordinary[j]'(hnf.symm ▸ hjf)).type ((I_a.ctors s_a c_a).ordinary f).type :=
    (hkcDen.ordinary f).type
  let σ_f : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι_a.nparams + j) (ι.nparams + j) :=
    Fin.append (fun p => (auxParams p).wkN j) (fun q : Fin j => .var ⟨ι.nparams + q.val, by omega⟩)
  have hargsSz : (kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val))).size = ι_a.nparams + j := by
    simp [hps_sz]
  have hargsDen : ∀ v : Fin (ι_a.nparams + j),
      KExpr.Denotes E' ι.nlevels (ι.nparams + j)
        ((kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val)))[v.val]'(hargsSz.symm ▸ v.isLt))
        (σ_f v) := by
    intro v
    cases v using Fin.addCases with
    | left p =>
      dsimp only [σ_f]
      rw [Fin.append_left]
      have hg : (kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val)))[p.val]'(by simp [hps_sz]; omega) =
          (kaux.params[p.val]'(hps_sz.symm ▸ p.isLt)).lift 0 j := by
        rw [Array.getElem_append_left (by simp [hps_sz]), Array.getElem_map]
      simpa [hg] using KExpr.lift0_denotes (d := j) (hdps p)
    | right q =>
      dsimp only [σ_f]
      rw [Fin.append_right]
      have hg : (kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val)))[ι_a.nparams + q.val]'(by simp [hps_sz]) =
          KExpr.bvar (j - 1 - q.val) := by
        rw [Array.getElem_append_right (by simp [hps_sz])]
        simp [hps_sz]
      rw [show (kaux.params.map (·.lift 0 j) ++ Array.ofFn (fun q : Fin j => KExpr.bvar (j - 1 - q.val)))[(Fin.natAdd ι_a.nparams q).val]'_ =
        KExpr.bvar (j - 1 - q.val) from hg]
      have hb : KExpr.Denotes E' ι.nlevels (ι.nparams + j) (.bvar (j - 1 - q.val))
          (.var ⟨ι.nparams + j - 1 - (j - 1 - q.val), by omega⟩) := .bvar (by omega)
      have hv : (⟨ι.nparams + j - 1 - (j - 1 - q.val), by omega⟩ : Var (ι.nparams + j)) =
          ⟨ι.nparams + q.val, by omega⟩ := Fin.ext (by simp; omega)
      rwa [hv] at hb
  have hinst := KExpr.instSubst0_denotes hls_sz hdls hargsSz hargsDen hfdDen
  have hent : (((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) (fun k => ⟦rls_a k⟧) auxParams).entry
      (Nat.le_add_right ι.nparams j) (by omega)) =
      Expr.subst σ_f (((I_a.ctors s_a c_a).ordinary f).type{fun k => (⟦rls_a k⟧ : Level ι.nlevels)}) := by
    unfold Ctor.fieldTele
    rw [Ctx.entry_append_left _ _ (Nat.le_add_right ι.nparams j)
      (by omega : ι.nparams + j < ι.nparams + (ι_a.ctors s_a c_a).nfields)]
    unfold Ctor.ordinaryFieldTele Ctor.ordinaryFieldTeleAux
    rw [Ctx.entry_substN _ _ _ j (by omega) (by omega) (by omega) (by omega), ← Ctx.entry_instL]
    have hentOrd : ∀ (h1 : ι_a.nparams ≤ ι_a.nparams + j)
        (h2 : ι_a.nparams + j < ι_a.nparams + (ι_a.ctors s_a c_a).nfields),
        (((I_a.ctors s_a c_a).ordinaryTeleAux (ι_a.ctors s_a c_a).nfields (Nat.le_refl _)).entry h1 h2) =
        ((I_a.ctors s_a c_a).ordinary f).type := fun _ _ => Ctor.ordinaryTeleAux_entry _ _ _ f
    rw [hentOrd]
    congr 1
    have hlift : ∀ k : Nat, Subst.liftN auxParams k =
        Fin.append (fun p : Fin ι_a.nparams => (auxParams p).wkN k)
          (fun q : Fin k => Expr.var ⟨ι.nparams + q.val, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        funext v
        cases v using Fin.addCases with
        | left p => simp [Subst.liftN, Expr.wkN]
        | right q => exact q.elim0
      | succ k ih =>
        rw [Subst.liftN, ih]
        funext v
        cases v using Fin.lastCases with
        | last =>
          rw [Subst.lift_last]
          have hlast : Fin.last (ι_a.nparams + k) = Fin.natAdd ι_a.nparams (Fin.last k) := Fin.ext (by simp)
          rw [hlast, Fin.append_right]
          rfl
        | cast v' =>
          rw [Subst.lift_castSucc]
          cases v' using Fin.addCases with
          | left p =>
            have h1 : (p.castAdd k).castSucc = p.castAdd (k + 1) := Fin.ext rfl
            rw [h1, Fin.append_left, Fin.append_left]
            rfl
          | right q =>
            have h1 : (Fin.natAdd ι_a.nparams q).castSucc = Fin.natAdd ι_a.nparams q.castSucc :=
              Fin.ext (by simp)
            rw [h1, Fin.append_right, Fin.append_right]
            simp [Expr.wk]
    exact hlift j
  rw [hent]
  exact hinst

private theorem buildAuxFieldTele_rec_entry {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I : Inductive ζ₀ ι} {η_a : Head ζ₀ (.inductive ι_a)}
    {s_a : Fin ι_a.nsorts} {c_a : Fin (ι_a.nctors s_a)}
    {rls_a : Fin ι_a.nlevels → RawLevel ι.nlevels}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    {j : Nat} (hj : j < (ι_a.ctors s_a c_a).nfields + (ι_a.ctors s_a c_a).nrecFields)
    (hjr : (ι_a.ctors s_a c_a).nfields ≤ j) :
    let E' := E₀.snoc (.«inductive» I)
    let I_a := (E'.get (.there η_a)).block
    let r : Fin (ι_a.ctors s_a c_a).nrecFields := ⟨j - (ι_a.ctors s_a c_a).nfields, by omega⟩
    (((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) (fun k => ⟦rls_a k⟧) auxParams).entry
      (Nat.le_add_right ι.nparams j) (by dsimp only; omega)) =
    (I_a.ctors s_a c_a).recursiveFieldExpr I_a (.there η_a) (fun k => ⟦rls_a k⟧)
      (fun p => (auxParams p).wkN j) (fun q => .var ⟨ι.nparams + q.val, by omega⟩) r := by
  intro E' I_a r
  have hjeq : j = (ι_a.ctors s_a c_a).nfields + r.val := by simp [r]; omega
  unfold Ctor.fieldTele
  rw [Ctx.entry_append_right _ _ _ (by omega : ι.nparams + (ι_a.ctors s_a c_a).nfields ≤ ι.nparams + j) _]
  unfold Ctor.recursiveFieldTeleAux
  have hcast : ∀ (n : Nat) (hn : n = ι.nparams + (ι_a.ctors s_a c_a).nfields + r.val)
      (ps₁ : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
      (fds₁ : Fin (ι_a.ctors s_a c_a).nfields → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
      (h1 : ι.nparams + (ι_a.ctors s_a c_a).nfields ≤ n)
      (h2 : n < ι.nparams + (ι_a.ctors s_a c_a).nfields + (ι_a.ctors s_a c_a).nrecFields),
      (∀ p, HEq (ps₁ p) (((auxParams p).wkN (ι_a.ctors s_a c_a).nfields).wkN r.val)) →
      (∀ q, HEq (fds₁ q) (Expr.var ⟨ι.nparams + q.val, by omega⟩ :
        Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + (ι_a.ctors s_a c_a).nfields + r.val))) →
      (Ctx.ofTypes (fun f : Fin (ι_a.ctors s_a c_a).nrecFields =>
        ((I_a.ctors s_a c_a).recursive (f.castLE (Nat.le_refl _))).instantiatedType I_a (.there η_a) (fun k => ⟦rls_a k⟧)
          (fun p => (auxParams p).wkN (ι_a.ctors s_a c_a).nfields)
          (Fin.append (fun p => (auxParams p).wkN (ι_a.ctors s_a c_a).nfields)
            (Expr.boundVars ι.nparams (ι_a.ctors s_a c_a).nfields 0)))).entry h1 h2 =
      (I_a.ctors s_a c_a).recursiveFieldExpr I_a (.there η_a) (fun k => ⟦rls_a k⟧) ps₁ fds₁ r := by
    intro n hn ps₁ fds₁ h1 h2 hpsEq hfdsEq
    subst hn
    rw [Ctx.entry_ofTypes]
    simp only [Ctor.recursiveFieldExpr, RecField.instantiatedType_wkN]
    congr 1
    · funext p; exact (eq_of_heq (hpsEq p)).symm
    · funext v
      cases v using Fin.addCases with
      | left p => simpa [Fin.append_left] using (eq_of_heq (hpsEq p)).symm
      | right q =>
        have hfv : Fin.castAdd r.val (Fin.castAdd 0 (Fin.natAdd ι.nparams q)) = ⟨ι.nparams + q.val, by omega⟩ :=
          Fin.ext (by simp)
        rw [Fin.append_right, Fin.append_right]
        dsimp only [Expr.boundVars]
        rw [Expr.wkN_eq_rename]
        dsimp only [Expr.rename, Ren.wkN]
        rw [hfv]
        exact (eq_of_heq (hfdsEq q)).symm
  refine hcast (ι.nparams + j) (by omega) _ _ _ _ (fun p => ?_) (fun q => ?_)
  · have hwkCongr : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
        {e₁ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₁}
        {e₂ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₂},
        HEq e₁ e₂ → HEq e₁.wk e₂.wk := by
      intro _ _ h _ _ he; subst h; cases eq_of_heq he; rfl
    have hwkAdd : ∀ (a b : Nat) (e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams),
        HEq (e.wkN (a + b)) ((e.wkN a).wkN b) := by
      intro a b e
      induction b with
      | zero => rfl
      | succ b ih => exact hwkCongr (Nat.add_assoc _ _ _).symm ih
    have hwkEq : ∀ (a b : Nat) (h : a = b) (e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams),
        HEq (e.wkN a) (e.wkN b) := by
      intro _ _ h _; subst h; rfl
    exact (hwkEq j _ hjeq (auxParams p)).trans (hwkAdd (ι_a.ctors s_a c_a).nfields r.val (auxParams p))
  · have hvar : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (k : Nat) (h1 : k < n₁) (h2 : k < n₂),
        HEq (Expr.var ⟨k, h1⟩ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₁)
            (Expr.var ⟨k, h2⟩ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₂) := by
      intro _ _ h; subst h; intros; rfl
    exact hvar (by omega) _ _ _

private theorem buildAuxFieldTele_rec_argsDen {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I : Inductive ζ₀ ι} {kaux : KAuxSort} {nOrd rVal j : Nat}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    {nfields : Nat}
    (hps_sz : kaux.params.size = ι_a.nparams)
    (hdps : ∀ q : Fin ι_a.nparams,
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
        (kaux.params[q.val]'(hps_sz.symm ▸ q.isLt)) (auxParams q))
    (hnf : nOrd = nfields) (hjeq : j = nfields + rVal) :
    let E' := E₀.snoc (.«inductive» I)
    let recArgs : Array KExpr :=
      kaux.params.map (·.lift 0 (nOrd + rVal)) ++
        Array.ofFn (fun q : Fin nOrd => KExpr.bvar (nOrd + rVal - 1 - q.val))
    let σ_r : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι_a.nparams + nfields) (ι.nparams + j) :=
      Fin.append (fun p => (auxParams p).wkN j)
        (fun q : Fin nfields => .var ⟨ι.nparams + q.val, by omega⟩)
    ∀ (hargsSz : recArgs.size = ι_a.nparams + nfields) (v : Fin (ι_a.nparams + nfields)),
      KExpr.Denotes E' ι.nlevels (ι.nparams + j) (recArgs[v.val]'(hargsSz.symm ▸ v.isLt)) (σ_r v) := by
  intro E' recArgs σ_r hargsSz v
  cases v using Fin.addCases with
  | left p =>
    dsimp only [σ_r]
    rw [Fin.append_left]
    have hg : recArgs[p.val]'(by simp [recArgs, hps_sz, hnf]; omega) =
        (kaux.params[p.val]'(hps_sz.symm ▸ p.isLt)).lift 0 j := by
      dsimp only [recArgs]
      rw [Array.getElem_append_left (by simp [hps_sz]), Array.getElem_map, hnf, ← hjeq]
    simpa [hg] using KExpr.lift0_denotes (d := j) (hdps p)
  | right q =>
    dsimp only [σ_r]
    rw [Fin.append_right]
    have hg : recArgs[ι_a.nparams + q.val]'(by simp [recArgs, hps_sz, hnf]) =
        KExpr.bvar (j - 1 - q.val) := by
      dsimp only [recArgs]
      rw [Array.getElem_append_right (by simp [hps_sz]), Array.getElem_ofFn]
      congr 1; simp only [Array.size_map, hps_sz, hnf]; omega
    rw [show recArgs[(Fin.natAdd ι_a.nparams q).val]'_ = KExpr.bvar (j - 1 - q.val) from hg]
    have hb : KExpr.Denotes E' ι.nlevels (ι.nparams + j) (.bvar (j - 1 - q.val))
        (.var ⟨ι.nparams + j - 1 - (j - 1 - q.val), by omega⟩) := .bvar (by omega)
    have hv : (⟨ι.nparams + j - 1 - (j - 1 - q.val), by omega⟩ : Var (ι.nparams + j)) =
        ⟨ι.nparams + q.val, by omega⟩ := Fin.ext (by simp; omega)
    rwa [hv] at hb

private theorem buildAuxFieldTele_denotes_rec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I : Inductive ζ₀ ι} {kaux : KAuxSort} {kIa : KInductive}
    {η_a : Head ζ₀ (.inductive ι_a)} {s_a : Fin ι_a.nsorts} {c_a : Fin (ι_a.nctors s_a)}
    {rls_a : Fin ι_a.nlevels → RawLevel ι.nlevels}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    {kcA : KCtor} {j : Nat}
    (hlu_a' : (ζ₀.snoc (.inductive ι)).lookup kaux.containerPos = some ⟨.inductive ι_a, .there η_a⟩)
    (hden_a' : KInductive.Denotes (E₀.snoc (.«inductive» I)) (.there η_a) kIa
      ((E₀.snoc (.«inductive» I)).get (.there η_a)).block)
    (hkcA_eq : kcA = (kIa.ctors[s_a.val]'(hden_a'.ctorsSize.symm ▸ s_a.isLt))[c_a.val]'((hden_a'.ctorsRow s_a).symm ▸ c_a.isLt))
    (hls_sz : kaux.levels.size = ι_a.nlevels)
    (hdls : ∀ k : Fin ι_a.nlevels, FLevel.Denotes (kaux.levels[k.val]'(hls_sz.symm ▸ k.isLt)) (rls_a k))
    (hps_sz : kaux.params.size = ι_a.nparams)
    (hdps : ∀ q : Fin ι_a.nparams,
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
        (kaux.params[q.val]'(hps_sz.symm ▸ q.isLt)) (auxParams q))
    (hnf : kcA.ordinary.size = (ι_a.ctors s_a c_a).nfields)
    (hnr : kcA.recursive.size = (ι_a.ctors s_a c_a).nrecFields)
    (hj : j < (ι_a.ctors s_a c_a).nfields + (ι_a.ctors s_a c_a).nrecFields)
    (hjr : (ι_a.ctors s_a c_a).nfields ≤ j) :
    let E' := E₀.snoc (.«inductive» I)
    let I_a := (E'.get (.there η_a)).block
    KExpr.Denotes E' ι.nlevels (ι.nparams + j)
      ((Array.ofFn (fun f : Fin kcA.ordinary.size =>
          (kcA.ordinary[f]).type.instSubst kaux.levels
            (kaux.params.map (·.lift 0 f.val) ++
              Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))) 0) ++
        Array.ofFn (fun r : Fin kcA.recursive.size =>
          (kRecFieldTypeExpr kaux.containerPos kIa kcA.ordinary.size kcA.recursive[r]).instSubst
            kaux.levels
            (kaux.params.map (·.lift 0 (kcA.ordinary.size + r.val)) ++
              Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size + r.val - 1 - q.val))) 0))[j]'(by simp [hnf, hnr]; omega))
      (((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) (fun k => ⟦rls_a k⟧) auxParams).entry
        (Nat.le_add_right ι.nparams j) (by dsimp only; omega)) := by
  intro E' I_a
  let r : Fin (ι_a.ctors s_a c_a).nrecFields := ⟨j - (ι_a.ctors s_a c_a).nfields, by omega⟩
  have hjeq : j = (ι_a.ctors s_a c_a).nfields + r.val := by simp [r]; omega
  let fRec : Fin kcA.recursive.size → KExpr := fun r' =>
    (kRecFieldTypeExpr kaux.containerPos kIa kcA.ordinary.size kcA.recursive[r']).instSubst
      kaux.levels
      (kaux.params.map (·.lift 0 (kcA.ordinary.size + r'.val)) ++
        Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size + r'.val - 1 - q.val))) 0
  have hgetR : (Array.ofFn (fun f : Fin kcA.ordinary.size =>
        (kcA.ordinary[f]).type.instSubst kaux.levels
          (kaux.params.map (·.lift 0 f.val) ++
            Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))) 0) ++
      Array.ofFn fRec)[j]'(by simp [hnf, hnr]; omega) = fRec ⟨r.val, hnr.symm ▸ r.isLt⟩ := by
    rw [Array.getElem_append_right (by rw [Array.size_ofFn, hnf]; exact hjr), Array.getElem_ofFn]
    exact congrArg fRec (Fin.ext (by simp [hnf, r]))
  change KExpr.Denotes E' ι.nlevels (ι.nparams + j)
    ((Array.ofFn (fun f : Fin kcA.ordinary.size =>
        (kcA.ordinary[f]).type.instSubst kaux.levels
          (kaux.params.map (·.lift 0 f.val) ++
            Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))) 0) ++
      Array.ofFn fRec)[j]'(by simp [hnf, hnr]; omega)) _
  rw [hgetR]
  dsimp only [fRec]
  let σ_r : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι_a.nparams + (ι_a.ctors s_a c_a).nfields) (ι.nparams + j) :=
    Fin.append (fun p => (auxParams p).wkN j)
      (fun q : Fin (ι_a.ctors s_a c_a).nfields => .var ⟨ι.nparams + q.val, by omega⟩)
  obtain ⟨rfE', hrfEDen, hrfEEq⟩ :=
    kRecFieldTypeExpr_spec hlu_a' hden_a' (s := s_a) (c := c_a) r (fun k => ⟦rls_a k⟧)
      (fun p => (auxParams p).wkN j) (fun q => .var ⟨ι.nparams + q.val, by omega⟩)
  have hrfEDen' : KExpr.Denotes E' ι_a.nlevels (ι_a.nparams + (ι_a.ctors s_a c_a).nfields)
      (kRecFieldTypeExpr kaux.containerPos kIa kcA.ordinary.size (kcA.recursive[r.val]'(hnr.symm ▸ r.isLt))) rfE' := by
    rw [hnf]
    simpa [hkcA_eq] using hrfEDen
  let recArgs : Array KExpr :=
    kaux.params.map (·.lift 0 (kcA.ordinary.size + r.val)) ++
      Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size + r.val - 1 - q.val))
  have hargsSz : recArgs.size = ι_a.nparams + (ι_a.ctors s_a c_a).nfields := by
    simp [recArgs, hps_sz, hnf]
  have hargsDen := buildAuxFieldTele_rec_argsDen hps_sz hdps hnf hjeq hargsSz
  have hinst := KExpr.instSubst0_denotes hls_sz hdls hargsSz hargsDen hrfEDen'
  rw [hrfEEq] at hinst
  rw [buildAuxFieldTele_rec_entry (I := I) (η_a := η_a) (s_a := s_a) (c_a := c_a) (rls_a := rls_a) (auxParams := auxParams) hj hjr]
  exact hinst

/-- Denotation of `buildAuxFieldTele` into the container's instantiated `fieldTele`. -/
private theorem buildAuxFieldTele_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {I : Inductive ζ₀ ι} {kE₀ : KEnv} {kaux : KAuxSort} {kIa : KInductive}
    {η_a : Head ζ₀ (.inductive ι_a)} {s_a : Fin ι_a.nsorts} {c_a : Fin (ι_a.nctors s_a)}
    {rls_a : Fin ι_a.nlevels → RawLevel ι.nlevels}
    {auxParams : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams}
    {auxFieldTele : Array KExpr}
    (hkIa : kE₀[kaux.containerPos]? = some (.«inductive» kIa))
    (hlu_a : ζ₀.lookup kaux.containerPos = some ⟨.inductive ι_a, η_a⟩)
    (hden_a : KInductive.Denotes E₀ η_a kIa (E₀.get η_a).block)
    (hs_eq : kaux.sort = s_a.val)
    (hls_sz : kaux.levels.size = ι_a.nlevels)
    (hdls : ∀ j : Fin ι_a.nlevels, FLevel.Denotes (kaux.levels[j.val]'(hls_sz.symm ▸ j.isLt)) (rls_a j))
    (hps_sz : kaux.params.size = ι_a.nparams)
    (hdps : ∀ q : Fin ι_a.nparams,
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
        (kaux.params[q.val]'(hps_sz.symm ▸ q.isLt)) (auxParams q))
    (hbuild : buildAuxFieldTele kE₀ kaux c_a.val = some auxFieldTele) :
    let E' := E₀.snoc (.«inductive» I)
    let I_a := (E'.get (.there η_a)).block
    KTele.Denotes E' ι.nlevels ι.nparams
      (ι.nparams + (ι_a.ctors s_a c_a).nfields + (ι_a.ctors s_a c_a).nrecFields)
      auxFieldTele
      ((I_a.ctors s_a c_a).fieldTele I_a (.there η_a) (fun j => ⟦rls_a j⟧) auxParams) := by
  intro E' I_a
  have hblk : I_a = (E₀.get η_a).block.map (.step .refl) :=
    Entry.block_map (E₀.get η_a) (.step .refl)
  have hlu_a' : (ζ₀.snoc (.inductive ι)).lookup kaux.containerPos = some ⟨.inductive ι_a, .there η_a⟩ :=
    Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu_a
  have hden_a' : KInductive.Denotes E' (.there η_a) kIa I_a := by
    rw [hblk]; exact hden_a.map (E₂ := E') (.step .refl)
  have hs_lt : kaux.sort < kIa.ctors.size := by rw [hs_eq, hden_a.ctorsSize]; exact s_a.isLt
  have hc_lt : c_a.val < (kIa.ctors[kaux.sort]'hs_lt).size := by
    have hrow := hden_a.ctorsRow s_a
    have : kIa.ctors[kaux.sort]'hs_lt = kIa.ctors[s_a.val]'(hden_a.ctorsSize.symm ▸ s_a.isLt) := by
      simp only [hs_eq]
    rw [this, hrow]; exact c_a.isLt
  unfold buildAuxFieldTele at hbuild
  simp only [hkIa, Array.getElem?_eq_getElem hs_lt, Array.getElem?_eq_getElem hc_lt,
    Bind.bind, pure, Option.bind_some, Option.some.injEq] at hbuild
  subst hbuild
  let kcA := (kIa.ctors[kaux.sort]'hs_lt)[c_a.val]'hc_lt
  have hkcA_eq : kcA = (kIa.ctors[s_a.val]'(hden_a.ctorsSize.symm ▸ s_a.isLt))[c_a.val]'((hden_a.ctorsRow s_a).symm ▸ c_a.isLt) := by
    dsimp only [kcA]; simp only [hs_eq]
  have hkcDen : KCtor.Denotes E' (.there η_a) kcA (I_a.ctors s_a c_a) :=
    hkcA_eq ▸ hden_a'.ctors s_a c_a
  have hnf : kcA.ordinary.size = (ι_a.ctors s_a c_a).nfields := hkcDen.ordinarySize
  have hnr : kcA.recursive.size = (ι_a.ctors s_a c_a).nrecFields := hkcDen.recursiveSize
  refine ⟨by simp [kcA, hnf, hnr]; omega, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j (ι_a.ctors s_a c_a).nfields with hjf | hjr
  · exact buildAuxFieldTele_denotes_ord (kIa := kIa) hls_sz hdls hps_sz hdps hkcDen hnf hnr hjf
  · exact buildAuxFieldTele_denotes_rec hlu_a' hden_a' hkcA_eq hls_sz hdls hps_sz hdps hnf hnr (by omega) hjr

/-- Helper: `buildSortTypeExpr` denotes `I.sortType .here target Level.param paramVars idxExprs`. -/
private theorem buildSortTypeExpr_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {kE₀ : KEnv} {kI : KInductive} {extraVars : Nat}
    {target : ι.SortIdx} {idxExprs : Array KExpr}
    {is' : Fin (ι.allNindices target) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + extraVars)}
    {sortExpr : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hnl : kI.nlevels = ι.nlevels) (hnp : kI.params.size = ι.nparams)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a : Fin ι.nnested,
      let kaux := kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)
      let aux := I.auxSorts a
      ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
      kaux.sort = aux.sort.val ∧
      (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
        ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
          FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
      (∃ hps : kaux.params.size = aux.containerSig.nparams,
        ∀ q : Fin aux.containerSig.nparams,
          KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
            (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    (hisSz : idxExprs.size = ι.allNindices target)
    (hdis : ∀ i : Fin (ι.allNindices target),
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels (ι.nparams + extraVars)
        (idxExprs[i.val]'(hisSz.symm ▸ i.isLt)) (is' i))
    (hbuild : buildSortTypeExpr kE₀ kI (IndSig.sortIdxToSum target) extraVars idxExprs = some sortExpr) :
    KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels (ι.nparams + extraVars) sortExpr
      (((E₀.snoc (.«inductive» I)).get .here).block.sortType .here target Level.param
        (fun p => .var ⟨p.val, by omega⟩) is') := by
  let E' := E₀.snoc (.«inductive» I)
  have hblk : (E'.get .here).block = I.map (.step .refl) := rfl
  rw [hblk]
  cases target with
  | inl s₀ =>
    unfold buildSortTypeExpr at hbuild
    simp only [IndSig.sortIdxToSum, Option.some.injEq] at hbuild
    subst hbuild
    have hlu : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
      rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
    refine .ind s₀.isLt hlu (by simp [hnl]) (fun j => by simpa [hnl] using FLevel.denotes_params j)
      (by simp [hnp]) (fun p => ?_) hisSz hdis
    have hget : (Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size + extraVars - 1 - p.val))[p.val]'(by simp [hnp]) =
        .bvar (ι.nparams + extraVars - 1 - p.val) := by
      simp only [Array.getElem_ofFn, hnp]
    rw [hget]
    have hb : KExpr.Denotes E' ι.nlevels (ι.nparams + extraVars) (.bvar (ι.nparams + extraVars - 1 - p.val))
        (.var ⟨ι.nparams + extraVars - 1 - (ι.nparams + extraVars - 1 - p.val), by omega⟩) := .bvar (by omega)
    have hv : (⟨ι.nparams + extraVars - 1 - (ι.nparams + extraVars - 1 - p.val), by omega⟩ : Var (ι.nparams + extraVars)) =
        ⟨p.val, by omega⟩ := Fin.ext (by simp; omega)
    rwa [hv] at hb
  | inr a =>
    unfold buildSortTypeExpr at hbuild
    have halt : a.val < kI.auxSorts.size := hauxSz.symm ▸ a.isLt
    simp only [IndSig.sortIdxToSum, Array.getElem?_eq_getElem halt, Bind.bind, Option.bind_some, Option.some.injEq] at hbuild
    subst hbuild
    obtain ⟨hlu_a, hs_eq, ⟨hls_sz, hdls⟩, ⟨hps_sz, hdps⟩⟩ := hauxMeta a
    have hlu_a' : (ζ₀.snoc (.inductive ι)).lookup (kI.auxSorts[a.val]'halt).containerPos =
        some ⟨.inductive (I.auxSorts a).containerSig, .there (I.auxSorts a).head⟩ :=
      Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu_a
    have hdls' : ∀ k : Fin (I.auxSorts a).containerSig.nlevels,
        FLevel.Denotes ((kI.auxSorts[a.val]'halt).levels[k.val]'(hls_sz.symm ▸ k.isLt))
          (Classical.choose (hdls k)) := fun k => (Classical.choose_spec (hdls k)).1
    have hlvEq : (fun k : Fin (I.auxSorts a).containerSig.nlevels => (⟦Classical.choose (hdls k)⟧ : Level ι.nlevels)) =
        (I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxLevels a Level.param := by
      funext k
      have h1 := (Classical.choose_spec (hdls k)).2
      simp only [Inductive.auxLevels, Inductive.map, AuxSort.map]
      exact h1.trans (Level.inst_id _).symm
    have hpsEq : (I.map (.step .refl)).auxParams .here a Level.param (fun p => .var ⟨p.val, by omega⟩) =
        fun q => ((I.auxSorts a).params q).wkN extraVars := by
      funext q
      dsimp only [Inductive.auxParams, Inductive.map, AuxSort.map]
      rw [expr_instSelf_here_mapHead_step, Expr.instL_param, Expr.wkN_eq_subst]
      congr 1
    dsimp only [Inductive.sortType]
    rw [← hlvEq, hpsEq]
    dsimp only [Inductive.map, AuxSort.map]
    rw [hs_eq]
    refine .ind (I.auxSorts a).sort.isLt hlu_a' hls_sz hdls' (by simp [hps_sz]) (fun q => ?_)
      (by rw [hisSz]; exact (I.auxSorts a).nindices_eq.symm)
      (fun i => hdis (i.cast (I.auxSorts a).nindices_eq))
    have hget : ((kI.auxSorts[a.val]'halt).params.map (·.lift 0 extraVars))[q.val]'(by simp [hps_sz]) =
        ((kI.auxSorts[a.val]'halt).params[q.val]'(hps_sz.symm ▸ q.isLt)).lift 0 extraVars := by simp [Array.getElem_map]
    rw [hget]
    exact KExpr.lift0_denotes (d := extraVars) (hdps q)

private theorem ctx_forall_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {E' : Env (ζ₀.snoc (.inductive ι))}
    {ℓ a b : Nat} {kt : Array KExpr} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    (hden : KTele.Denotes E' ℓ a b kt Δ)
    (hns : kt.all (·.noSelfCtorRecr ζ₀.length) = true) :
    Δ.Forall fun _ t => t.NoSelfCtorRecr := by
  rw [Array.all_eq_true] at hns
  have hgo : ∀ (c : Nat) (Δ' : Ctx (ζ₀.snoc (.inductive ι)) ℓ a c),
      (∀ p (ha : a ≤ p) (hc : p < c), (Δ'.entry ha hc).NoSelfCtorRecr) →
      Δ'.Forall fun _ t => t.NoSelfCtorRecr := by
    intro c Δ'
    induction Δ' with
    | nil => intro _; exact .nil
    | @snoc c' Δ' t ih =>
      intro hall
      refine .snoc (ih fun p ha hp => ?_) ?_
      · have h1 := hall p ha (Nat.lt_succ_of_lt hp)
        simpa [Ctx.entry_snoc_of_lt _ _ _ _ hp] using h1
      · have h1 := hall c' Δ'.le (Nat.lt_succ_self c')
        simpa [Ctx.entry_snoc_self] using h1
  apply hgo b Δ
  intro p ha hb
  have hjp : p - a < b - a := by omega
  have he := hden.entries (p - a) hjp
  have hpeq : a + (p - a) = p := Nat.add_sub_of_le ha
  have hns_j := hns (p - a) (hden.size.symm ▸ hjp)
  have hno := KExpr.noSelfCtorRecr_sound he hns_j
  have hcast : ∀ {q : Nat} (hq : q = p) (ha' : a ≤ q) (hb' : q < b),
      (Δ.entry ha' hb').NoSelfCtorRecr → (Δ.entry ha hb).NoSelfCtorRecr := by
    intro q hq _ _ h0; subst hq; exact h0
  exact hcast hpeq (Nat.le_add_right a (p - a)) (by omega) hno

private theorem mkPiFromTele_denotes {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} {body : KExpr} {body' : Expr ζ ℓ b}
    (hΔ : KTele.Denotes E ℓ a b kt Δ) (hb : KExpr.Denotes E ℓ b body body') :
    KExpr.Denotes E ℓ a (mkPiFromTele kt body) (Δ.pi body') := by
  induction Δ generalizing kt body with
  | nil =>
    have hsz : kt.size = 0 := by have := hΔ.size; omega
    have hk : kt = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst hk
    simpa [mkPiFromTele, Ctx.pi] using hb
  | @snoc c Δ t ih =>
    have hle := Δ.le
    have hsz : kt.size = c - a + 1 := by have := hΔ.size; omega
    have hkt_eq : kt = kt.pop.push (kt[kt.size - 1]'(by omega)) := by
      apply Array.ext
      · simp; omega
      · intro j hj₁ hj₂
        by_cases hlt : j < kt.size - 1
        · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_pop]
        · have hjeq : j = kt.size - 1 := by omega
          subst hjeq
          have hps : kt.pop.size = kt.size - 1 := by simp
          simpa [hps] using (Array.getElem_push_eq (xs := kt.pop) (x := kt[kt.size - 1])).symm
    have hlast : KExpr.Denotes E ℓ c (kt[kt.size - 1]'(by omega)) t := by
      have h0 := hΔ.entries (c - a) (by omega)
      have hidx : kt[c - a]'(by omega) = kt[kt.size - 1]'(by omega) := by congr 1; omega
      rw [hidx] at h0
      have hcast : ∀ {m : Nat} (hm : m = c) (h1 : a ≤ m) (h2 : m < c + 1),
          KExpr.Denotes E ℓ m (kt[kt.size - 1]'(by omega)) (Ctx.entry (Δ.snoc t) h1 h2) →
          KExpr.Denotes E ℓ c (kt[kt.size - 1]'(by omega)) t := by
        intro m hm _ _ h; subst hm; simpa [Ctx.entry_snoc_self] using h
      exact hcast (by omega) (Nat.le_add_right a (c - a)) (by omega) h0
    have hpop : KTele.Denotes E ℓ a c kt.pop Δ := {
      size := by simp [hsz]
      entries := fun j hj => by
        have h0 := hΔ.entries j (by omega)
        have hget : kt.pop[j]'(by simp [hsz]; omega) = kt[j]'(by omega) := by simp [Array.getElem_pop]
        rw [hget]
        simpa [Ctx.entry_snoc_of_lt _ _ _ _ (by omega : a + j < c)] using h0
    }
    unfold mkPiFromTele
    rw [hkt_eq, Array.foldr_push]
    exact ih hpop (.forallE hlast hb)

/-- Soundness of checking index arguments against `getTargetIndexSpec` in `DefeqNoRec E₀ I`. -/
private theorem getTargetIndexSpec_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {kE₀ : KEnv} {kI : KInductive} {fuel extraVars : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + extraVars)}
    {target : ι.SortIdx} {tLs : Array FLevel} {tPs tIdxTele idxArr : Array KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a : Fin ι.nnested,
      let kaux := kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)
      let aux := I.auxSorts a
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    (hΓ : CtxWFR (E₀.snoc (.«inductive» I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels 0 (ι.nparams + extraVars) ctx Γ)
    (hspec : getTargetIndexSpec kE₀ kI (IndSig.sortIdxToSum target) extraVars = some (tLs, tPs, tIdxTele))
    (hchk : noRecCheckTeleArgs kE₀ kI ι.nlevels fuel ctx tLs tPs tIdxTele idxArr = true) :
    ∃ (hsz : idxArr.size = ι.allNindices target)
      (is' : Fin (ι.allNindices target) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + extraVars)),
      (∀ i : Fin (ι.allNindices target),
        KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels (ι.nparams + extraVars)
          (idxArr[i.val]'(hsz.symm ▸ i.isLt)) (is' i)) ∧
      (∀ i : Fin (ι.allNindices target),
        DefeqNoRec E₀ I Γ (is' i) (is' i)
          ((E₀.snoc (.«inductive» I)).allIndexType .here Level.param target
            (fun p => .var ⟨p.val, by omega⟩) is' i)) := by
  let E' := E₀.snoc (.«inductive» I)
  have hnp : kI.params.size = ι.nparams := by have := hHdr.params.size; omega
  cases target with
  | inl s₀ =>
    unfold getTargetIndexSpec at hspec
    have hslt : s₀.val < kI.indices.size := hHdr.indicesSize.symm ▸ s₀.isLt
    simp only [IndSig.sortIdxToSum, Array.getElem?_eq_getElem hslt, Bind.bind, pure,
      Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hspec
    obtain ⟨rfl, rfl, rfl⟩ := hspec
    have hteleDen : KTele.Denotes E' ι.nlevels ι.nparams (ι.nparams + ι.nindices s₀)
        (kI.indices[s₀.val]'hslt) ((I.indices s₀).map (.step .refl)) :=
      (hHdr.indices s₀).map (E₂ := E') (.step .refl)
    have hdpre : ∀ p : Fin ι.nparams,
        KExpr.Denotes E' ι.nlevels (ι.nparams + extraVars)
          ((Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size + extraVars - 1 - p.val))[p.val]'(by rw [Array.size_ofFn, hnp]; exact p.isLt))
          (.var ⟨p.val, by omega⟩) := by
      intro p
      simp only [Array.getElem_ofFn, hnp]
      have hb : KExpr.Denotes E' ι.nlevels (ι.nparams + extraVars) (.bvar (ι.nparams + extraVars - 1 - p.val))
          (.var ⟨ι.nparams + extraVars - 1 - (ι.nparams + extraVars - 1 - p.val), by omega⟩) := .bvar (by omega)
      have hv : (⟨ι.nparams + extraVars - 1 - (ι.nparams + extraVars - 1 - p.val), by omega⟩ : Var (ι.nparams + extraVars)) =
          ⟨p.val, by omega⟩ := Fin.ext (by simp; omega)
      rwa [hv] at hb
    obtain ⟨hsz, is', hdis, hty⟩ := noRecCheckTeleArgs_sound
      (rls := RawLevel.param) (σ₀ := fun p : Fin ι.nparams => .var ⟨p.val, by omega⟩)
      hE₀ hkE₀ hHdr hΓ hctx
      (by simp [hHdr.nlevelsEq]) (fun j => by simpa [hHdr.nlevelsEq] using FLevel.denotes_params j)
      (by simp [hnp]) hdpre hteleDen hchk
    refine ⟨hsz, is', hdis, fun i => ?_⟩
    have h1 := hty i
    rw [level_param_inst_eq, Expr.instL_param] at h1
    have htyEq :
        E'.allIndexType .here Level.param (.inl s₀) (fun p => .var ⟨p.val, by omega⟩) is' i =
        (((I.indices s₀).map (.step .refl)).proj i).subst
          (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels _))
            fun prev : Fin i.val => is' (prev.castLE i.isLt.le)) := by
      dsimp only [Env.allIndexType]
      have hblkI : (E'.get .here).block = I.map (.step .refl) := rfl
      rw [hblkI]
      simp only [Inductive.map, Inductive.indexType, Expr.instL_param]
    rw [htyEq]
    exact h1
  | inr a =>
    unfold getTargetIndexSpec at hspec
    have halt : a.val < kI.auxSorts.size := hauxSz.symm ▸ a.isLt
    obtain ⟨kIa, hkIa, hlu_a, hden_a, hs_eq, ⟨hls_sz, hdls⟩, ⟨hps_sz, hdps⟩⟩ := hauxMeta a
    have hsa_lt : (kI.auxSorts[a.val]'halt).sort < kIa.indices.size := by
      rw [hs_eq, hden_a.indicesSize]; exact (I.auxSorts a).sort.isLt
    simp only [IndSig.sortIdxToSum, Array.getElem?_eq_getElem halt, hkIa,
      Array.getElem?_eq_getElem hsa_lt, Bind.bind, pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hspec
    obtain ⟨rfl, rfl, rfl⟩ := hspec
    let aux := I.auxSorts a
    have hidxDen0 := hden_a.indices aux.sort
    have hidxEq : kIa.indices[(kI.auxSorts[a.val]'halt).sort]'hsa_lt =
        kIa.indices[aux.sort.val]'(hden_a.indicesSize.symm ▸ aux.sort.isLt) := by simp only [hs_eq, aux]
    have hteleDen : KTele.Denotes E' aux.containerSig.nlevels aux.containerSig.nparams
        (aux.containerSig.nparams + aux.containerSig.nindices aux.sort)
        (kIa.indices[(kI.auxSorts[a.val]'halt).sort]'hsa_lt)
        (((E₀.get aux.head).block.indices aux.sort).map (.step .refl)) :=
      hidxEq ▸ hidxDen0.map (E₂ := E') (.step .refl)
    let rls_a : Fin aux.containerSig.nlevels → RawLevel ι.nlevels := fun k => Classical.choose (hdls k)
    have hdls_a : ∀ k : Fin aux.containerSig.nlevels,
        FLevel.Denotes ((kI.auxSorts[a.val]'halt).levels[k.val]'(hls_sz.symm ▸ k.isLt)) (rls_a k) :=
      fun k => (Classical.choose_spec (hdls k)).1
    have hlvEq : (fun k : Fin aux.containerSig.nlevels => (⟦rls_a k⟧ : Level ι.nlevels)) =
        (I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxLevels a Level.param := by
      funext k
      have h1 := (Classical.choose_spec (hdls k)).2
      simp only [Inductive.auxLevels, Inductive.map, AuxSort.map]
      exact h1.trans (Level.inst_id _).symm
    have hdpre : ∀ q : Fin aux.containerSig.nparams,
        KExpr.Denotes E' ι.nlevels (ι.nparams + extraVars)
          (((kI.auxSorts[a.val]'halt).params.map (·.lift 0 extraVars))[q.val]'(by simp [hps_sz, aux]))
          ((aux.params q).wkN extraVars) := by
      intro q
      rw [Array.getElem_map]
      exact KExpr.lift0_denotes (d := extraVars) (hdps q)
    obtain ⟨hsz0, is'0, hdis0, hty0⟩ := noRecCheckTeleArgs_sound
      (rls := rls_a) (σ₀ := fun q => (aux.params q).wkN extraVars)
      hE₀ hkE₀ hHdr hΓ hctx hls_sz hdls_a (by simp [hps_sz, aux]) hdpre hteleDen hchk
    have hni : aux.containerSig.nindices aux.sort = ι.auxNindices a := aux.nindices_eq
    refine ⟨hsz0.trans hni, fun i => is'0 (i.cast hni.symm), fun i => hdis0 (i.cast hni.symm), fun i => ?_⟩
    have h1 := hty0 (i.cast hni.symm)
    have hblk_a : (E'.get (.there (I.auxSorts a).head)).block = (E₀.get (I.auxSorts a).head).block.map (.step .refl) :=
      Entry.block_map (E₀.get (I.auxSorts a).head) (.step .refl)
    have hpsEq : (I.map (.step .refl)).auxParams .here a Level.param (fun p => .var ⟨p.val, by omega⟩) =
        fun q => (aux.params q).wkN extraVars := by
      funext q
      dsimp only [Inductive.auxParams, Inductive.map, AuxSort.map, aux]
      rw [expr_instSelf_here_mapHead_step, Expr.instL_param, Expr.wkN_eq_subst]
      congr 1
    have htyEq :
        E'.allIndexType .here Level.param (.inr a) (fun p => .var ⟨p.val, by omega⟩)
          (fun j => is'0 (j.cast hni.symm)) i =
        ((((E₀.get aux.head).block.indices aux.sort).map (.step .refl)).proj (i.cast hni.symm)){fun k => (⟦rls_a k⟧ : Level ι.nlevels)}.subst
          (Fin.append (fun q => (aux.params q).wkN extraVars)
            fun prev : Fin (i.cast hni.symm).val => is'0 (prev.castLE (i.cast hni.symm).isLt.le)) := by
      change ((E'.get ((I.map (.step .refl)).auxSorts a).head).block.indexType
          ((I.map (.step .refl)).auxLevels a Level.param)
          ((I.map (.step .refl)).auxSorts a).sort
          ((I.map (.step .refl)).auxParams .here a Level.param (fun p => .var ⟨p.val, by omega⟩))
          (fun j => is'0 ((j.cast ((I.map (.step .refl)).auxSorts a).nindices_eq).cast hni.symm))
          (i.cast ((I.map (.step .refl)).auxSorts a).nindices_eq.symm)) = _
      rw [← hlvEq, hpsEq]
      dsimp only [Inductive.map, AuxSort.map, Head.map, id, Inductive.indexType]
      rw [hblk_a]
      rfl
    rw [htyEq]
    exact h1

private theorem TeleWFNoRec.castEnd {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ a b₁ b₂ : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 a} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b₁}
    (h : b₁ = b₂) (hΔ : TeleWFNoRec E₀ I P Γ Δ) :
    TeleWFNoRec E₀ I P Γ (Δ.castEnd h) := by
  subst h; exact hΔ

private theorem buildSortTypeExpr_denotes' {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {kE₀ : KEnv} {kI : KInductive} {extraVars m : Nat}
    (hm : m = ι.nparams + extraVars)
    {target : ι.SortIdx} {idxExprs : Array KExpr}
    {is' : Fin (ι.allNindices target) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels m}
    {sortExpr : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hnl : kI.nlevels = ι.nlevels) (hnp : kI.params.size = ι.nparams)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a : Fin ι.nnested,
      let kaux := kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)
      let aux := I.auxSorts a
      ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
      kaux.sort = aux.sort.val ∧
      (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
        ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
          FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
      (∃ hps : kaux.params.size = aux.containerSig.nparams,
        ∀ q : Fin aux.containerSig.nparams,
          KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
            (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    (hisSz : idxExprs.size = ι.allNindices target)
    (hdis : ∀ i : Fin (ι.allNindices target),
      KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels m
        (idxExprs[i.val]'(hisSz.symm ▸ i.isLt)) (is' i))
    (hbuild : buildSortTypeExpr kE₀ kI (IndSig.sortIdxToSum target) extraVars idxExprs = some sortExpr) :
    KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels m sortExpr
      (((E₀.snoc (.«inductive» I)).get .here).block.sortType .here target Level.param
        (fun p => .var ⟨p.val, by omega⟩) is') := by
  subst hm
  exact buildSortTypeExpr_denotes hkE₀ hnl hnp hauxSz hauxMeta hisSz hdis hbuild

private theorem getTargetIndexSpec_sound' {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {kE₀ : KEnv} {kI : KInductive} {fuel extraVars m : Nat}
    (hm : m = ι.nparams + extraVars)
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 m}
    {target : ι.SortIdx} {tLs : Array FLevel} {tPs tIdxTele idxArr : Array KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a : Fin ι.nnested,
      let kaux := kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)
      let aux := I.auxSorts a
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    (hΓ : CtxWFR (E₀.snoc (.«inductive» I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels 0 m ctx Γ)
    (hspec : getTargetIndexSpec kE₀ kI (IndSig.sortIdxToSum target) extraVars = some (tLs, tPs, tIdxTele))
    (hchk : noRecCheckTeleArgs kE₀ kI ι.nlevels fuel ctx tLs tPs tIdxTele idxArr = true) :
    ∃ (hsz : idxArr.size = ι.allNindices target)
      (is' : Fin (ι.allNindices target) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels m),
      (∀ i : Fin (ι.allNindices target),
        KExpr.Denotes (E₀.snoc (.«inductive» I)) ι.nlevels m
          (idxArr[i.val]'(hsz.symm ▸ i.isLt)) (is' i)) ∧
      (∀ i : Fin (ι.allNindices target),
        DefeqNoRec E₀ I Γ (is' i) (is' i)
          ((E₀.snoc (.«inductive» I)).allIndexType .here Level.param target
            (fun p => .var ⟨p.val, by omega⟩) is' i)) := by
  subst hm
  exact getTargetIndexSpec_sound hE₀ hkE₀ hHdr hauxSz hauxMeta hΓ hctx hspec hchk

private theorem getTargetIndexSpec_valid {kE₀ : KEnv} {kI : KInductive}
    {tgt : Sum Nat Nat} {extraVars : Nat} {res : Array FLevel × Array KExpr × Array KExpr}
    (h : getTargetIndexSpec kE₀ kI tgt extraVars = some res) :
    ∃ t : Sum (Fin kI.indices.size) (Fin kI.auxSorts.size),
      match t with | .inl s => tgt = .inl s.val | .inr a => tgt = .inr a.val := by
  unfold getTargetIndexSpec at h
  cases tgt with
  | inl s =>
    dsimp only at h
    cases hs : kI.indices[s]? with
    | none => rw [hs] at h; cases h
    | some _ =>
      have hlt : s < kI.indices.size := by
        by_contra hge
        have hnone : kI.indices[s]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hs; cases hs
      exact ⟨.inl ⟨s, hlt⟩, rfl⟩
  | inr a =>
    dsimp only at h
    cases ha : kI.auxSorts[a]? with
    | none => rw [ha] at h; cases h
    | some _ =>
      have hlt : a < kI.auxSorts.size := by
        by_contra hge
        have hnone : kI.auxSorts[a]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at ha; cases ha
      exact ⟨.inr ⟨a, hlt⟩, rfl⟩

/-- Per-auxiliary-constructor soundness `(M8)` in `I_hdr1`. -/
private theorem checkGeneralAuxCtor_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I_hdr1 : Inductive ζ₀ ι} {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    {kac : KAuxCtor} {auxFieldTele : Array KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I_hdr1)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]'(hauxSz.symm ▸ a'.isLt)
      let aux := I_hdr1.auxSorts a'
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I_hdr1)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    (hΓp_noRec : CtxWFR (E₀.snoc (.«inductive» I_hdr1)) .noRec (I_hdr1.params.map (.step .refl)))
    (hauxP_noRec : ∀ q : Fin (I_hdr1.auxSorts a).containerSig.nparams,
      DefeqNoRec E₀ I_hdr1 (I_hdr1.params.map (.step .refl))
        ((I_hdr1.auxSorts a).params q) ((I_hdr1.auxSorts a).params q)
        (((E₀.snoc (.«inductive» I_hdr1)).get (.there (I_hdr1.auxSorts a).head)).block.paramType
          (I_hdr1.auxSorts a).levels (I_hdr1.auxSorts a).params q))
    (hbuildFT : buildAuxFieldTele kE₀ (kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)) c.val = some auxFieldTele)
    (hnf : kac.ctorNfields = (ι.auxCtors a c).ctorNfields)
    (hnr : kac.ctorNrecFields = (ι.auxCtors a c).ctorNrecFields)
    (hihTeleSz : kac.ihTele.size = (ι.auxCtors a c).nIhs)
    (hihArityEq : ∀ f : Fin (ι.auxCtors a c).nIhs,
      (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)).size = (ι.auxCtors a c).ihArity f)
    (hihIdxSz : kac.ihIndices.size = (ι.auxCtors a c).nIhs)
    (hihChk : ∀ f : Fin (ι.auxCtors a c).nIhs,
      let ihTele := kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)
      let ihIdx := kac.ihIndices[f.val]'(hihIdxSz.symm ▸ f.isLt)
      let ctxF := kI.params ++ auxFieldTele
      let nTotalFields := kac.ctorNfields + kac.ctorNrecFields
      ihTele.all (·.noSelfCtorRecr kE₀.size) = true ∧
      noRecCheckTele kE₀ kI ι.nlevels fuel ctxF ihTele = true ∧
      ihIdx.all (·.noSelfCtorRecr kE₀.size) = true ∧
      ∃ (tLs : Array FLevel) (tPs tIdxTele : Array KExpr) (fieldTy sortExpr : KExpr),
        getTargetIndexSpec kE₀ kI (IndSig.sortIdxToSum ((ι.auxCtors a c).ihTarget f)) (nTotalFields + ihTele.size) =
          some (tLs, tPs, tIdxTele) ∧
        noRecCheckTeleArgs kE₀ kI ι.nlevels fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx = true ∧
        ctxLookupType ctxF (nTotalFields - 1 - ((ι.auxCtors a c).ihFieldPos f).val) = some fieldTy ∧
        buildSortTypeExpr kE₀ kI (IndSig.sortIdxToSum ((ι.auxCtors a c).ihTarget f)) (nTotalFields + ihTele.size) ihIdx =
          some sortExpr ∧
        noRecConvType kE₀ kI ι.nlevels fuel ctxF fieldTy (mkPiFromTele ihTele sortExpr) = true) :
    let E' := E₀.snoc (.«inductive» I_hdr1)
    let Γ_F := I_hdr1.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c
    ∃ ac : AuxCtor ζ₀ ι a (ι.auxCtors a c),
      (∀ f : Fin (ι.auxCtors a c).nIhs,
        KTele.Denotes E' ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
          (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)) (ac.ihTele f)) ∧
      (∀ f : Fin (ι.auxCtors a c).nIhs,
        ∃ hsz : (kac.ihIndices[f.val]'(hihIdxSz.symm ▸ f.isLt)).size = ι.allNindices ((ι.auxCtors a c).ihTarget f),
          ∀ i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)),
            KExpr.Denotes E' ι.nlevels
              (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
              ((kac.ihIndices[f.val]'(hihIdxSz.symm ▸ f.isLt))[i.val]'(hsz.symm ▸ i.isLt))
              (ac.ihIndices f i)) ∧
      (∀ f : Fin (ι.auxCtors a c).nIhs,
        TeleWFNoRec E₀ I_hdr1 (fun _ => True) Γ_F (ac.ihTele f)) ∧
      (∀ (f : Fin (ι.auxCtors a c).nIhs) (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))),
        DefeqNoRec E₀ I_hdr1 (Γ_F ++ ac.ihTele f) (ac.ihIndices f i) (ac.ihIndices f i)
          (E'.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
            (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f) i)) ∧
      (∀ f : Fin (ι.auxCtors a c).nIhs,
        TypeEqNoRec E₀ I_hdr1 Γ_F
          (Γ_F.get ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
            have := ((ι.auxCtors a c).ihFieldPos f).isLt
            dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
          (Ctx.pi ((E'.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
            Level.param (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f))
            (ac.ihTele f))) := by
  intro E' Γ_F
  obtain ⟨kIa, hkIa, hlu_a, hden_a, hs_eq, ⟨hls_sz, hdls⟩, ⟨hps_sz, hdps⟩⟩ := hauxMeta a
  let aux := I_hdr1.auxSorts a
  let c_a : Fin (aux.containerSig.nctors aux.sort) := c.cast aux.nctors_eq.symm
  let rls_a : Fin aux.containerSig.nlevels → RawLevel ι.nlevels := fun k => Classical.choose (hdls k)
  have hdls_a : ∀ k : Fin aux.containerSig.nlevels,
      FLevel.Denotes ((kI.auxSorts[a.val]'(hauxSz.symm ▸ a.isLt)).levels[k.val]'(hls_sz.symm ▸ k.isLt)) (rls_a k) :=
    fun k => (Classical.choose_spec (hdls k)).1
  have hlv_eq : (fun k : Fin aux.containerSig.nlevels => (⟦rls_a k⟧ : Level ι.nlevels)) = aux.levels := by
    funext k; exact (Classical.choose_spec (hdls k)).2
  have harity : ι.nparams + (aux.containerSig.ctors aux.sort c_a).nfields +
      (aux.containerSig.ctors aux.sort c_a).nrecFields =
      ι.nparams + ι.allCtorNfields (.inr a) c + ι.allCtorNrecFields (.inr a) c := by
    have h := aux.ctorArity_eq c
    dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]
    dsimp only [c_a] at *
    rw [h.1, h.2]
  have hFT_wf0 := auxFieldTele_wf_noRec hE₀ (I_hdr := I_hdr1) (η_a := aux.head) (s_a := aux.sort) (c_a := c_a)
    (auxLevels := aux.levels) (auxParams := aux.params) hauxP_noRec
  have hFT_den0 := buildAuxFieldTele_denotes (I := I_hdr1) (c_a := c_a) (rls_a := rls_a)
    hkIa hlu_a hden_a hs_eq hls_sz hdls_a hps_sz hdps (by simpa [c_a] using hbuildFT)
  rw [hlv_eq] at hFT_den0
  have hFT_eq : E'.allFieldTele .here Level.param .var (.inr a) c =
      (((E'.get (.there aux.head)).block.ctors aux.sort c_a).fieldTele
        (E'.get (.there aux.head)).block (.there aux.head) aux.levels aux.params).castEnd harity := by
    dsimp only [Env.allFieldTele]
    have hblkI : (E'.get .here).block = I_hdr1.map (.step .refl) := rfl
    have hlvI : (I_hdr1.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxLevels a Level.param = aux.levels := by
      funext k
      simp only [Inductive.auxLevels, Inductive.map, AuxSort.map, aux]
      exact Level.inst_id _
    have hpsI : (I_hdr1.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxParams .here a Level.param .var = aux.params := by
      funext q
      dsimp only [Inductive.auxParams, Inductive.map, AuxSort.map, aux]
      rw [expr_instSelf_here_mapHead_step, Expr.instL_param]
      exact Expr.subst_id _
    change (((E'.get ((I_hdr1.map (.step .refl)).auxSorts a).head).block.ctors
        ((I_hdr1.map (.step .refl)).auxSorts a).sort (c.cast ((I_hdr1.map (.step .refl)).auxSorts a).nctors_eq.symm)).fieldTele
        (E'.get ((I_hdr1.map (.step .refl)).auxSorts a).head).block
        ((I_hdr1.map (.step .refl)).auxSorts a).head
        ((I_hdr1.map (.step .refl)).auxLevels a Level.param)
        ((I_hdr1.map (.step .refl)).auxParams .here a Level.param .var)).castEnd _ = _
    rw [hlvI, hpsI]
    rfl
  have hFT_wf : TeleWFNoRec E₀ I_hdr1 (fun _ => True) (I_hdr1.params.map (.step .refl))
      (E'.allFieldTele .here Level.param .var (.inr a) c) := by
    rw [hFT_eq]; exact TeleWFNoRec.castEnd harity hFT_wf0
  have hΓF_wf : CtxWFR E' .noRec Γ_F := TeleWFR.appendCtxWF hFT_wf hΓp_noRec
  have hFT_den : KTele.Denotes E' ι.nlevels ι.nparams
      (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      auxFieldTele (E'.allFieldTele .here Level.param .var (.inr a) c) := by
    rw [hFT_eq]; exact hFT_den0.castEnd harity
  have hctxF_den : KTele.Denotes E' ι.nlevels 0
      (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      (kI.params ++ auxFieldTele) Γ_F :=
    (hHdr.params.map (E₂ := E') (.step .refl)).append hFT_den
  have hnp : kI.params.size = ι.nparams := by have := hHdr.params.size; omega
  have hauxMeta_slim : ∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]'(hauxSz.symm ▸ a'.isLt)
      let aux' := I_hdr1.auxSorts a'
      ζ₀.lookup kaux.containerPos = some ⟨.inductive aux'.containerSig, aux'.head⟩ ∧
      kaux.sort = aux'.sort.val ∧
      (∃ hls : kaux.levels.size = aux'.containerSig.nlevels,
        ∀ k : Fin aux'.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
          FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux'.levels k) ∧
      (∃ hps : kaux.params.size = aux'.containerSig.nparams,
        ∀ q : Fin aux'.containerSig.nparams,
          KExpr.Denotes E' ι.nlevels ι.nparams
            (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux'.params q)) := by
    intro a'
    obtain ⟨_, _, h1, _, h2, h3, h4⟩ := hauxMeta a'
    exact ⟨h1, h2, h3, h4⟩
  have hperIh : ∀ f : Fin (ι.auxCtors a c).nIhs,
      ∃ (Δih : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f))
        (is' : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)) →
          Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
            (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)),
        (Δih.Forall fun _ t => t.NoSelfCtorRecr) ∧
        (∀ i, (is' i).NoSelfCtorRecr) ∧
        KTele.Denotes E' ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
          (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)) Δih ∧
        (∃ hsz : (kac.ihIndices[f.val]'(hihIdxSz.symm ▸ f.isLt)).size = ι.allNindices ((ι.auxCtors a c).ihTarget f),
          ∀ i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)),
            KExpr.Denotes E' ι.nlevels
              (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
              ((kac.ihIndices[f.val]'(hihIdxSz.symm ▸ f.isLt))[i.val]'(hsz.symm ▸ i.isLt)) (is' i)) ∧
        TeleWFNoRec E₀ I_hdr1 (fun _ => True) Γ_F Δih ∧
        (∀ i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)),
          DefeqNoRec E₀ I_hdr1 (Γ_F ++ Δih) (is' i) (is' i)
            (E'.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
              (fun p => .var ⟨p.val, by omega⟩) is' i)) ∧
        TypeEqNoRec E₀ I_hdr1 Γ_F
          (Γ_F.get ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
            dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
          (Ctx.pi ((E'.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
            Level.param (fun p => .var ⟨p.val, by omega⟩) is') Δih) := by
    intro f
    obtain ⟨hnsT, hchkT, hnsI, tLs, tPs, tIdxTele, fieldTy, sortExpr, hspecI, hchkI, hluF, hbuildS, hconv⟩ := hihChk f
    obtain ⟨Δih0, hΔihDen0, hΔihWF0⟩ := noRecCheckTele_sound hE₀ hkE₀ hHdr hΓF_wf hctxF_den hchkT
    have harEq : ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
        (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)).size =
        ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f := by
      rw [hihArityEq f]
    let Δih := Δih0.castEnd harEq
    have hΔihDen : KTele.Denotes E' ι.nlevels
        (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
        (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)) Δih := hΔihDen0.castEnd harEq
    have hΔihWF : TeleWFNoRec E₀ I_hdr1 (fun _ => True) Γ_F Δih := TeleWFNoRec.castEnd harEq hΔihWF0
    have hΔihNS : Δih.Forall fun _ t => t.NoSelfCtorRecr :=
      ctx_forall_noSelfCtorRecr hΔihDen (hkE₀.size ▸ hnsT)
    have hΓFΔ_wf : CtxWFR E' .noRec (Γ_F ++ Δih) := TeleWFR.appendCtxWF hΔihWF hΓF_wf
    have hctxFΔ_den : KTele.Denotes E' ι.nlevels 0
        (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
        ((kI.params ++ auxFieldTele) ++ kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)) (Γ_F ++ Δih) :=
      hctxF_den.append hΔihDen
    have hmEq : ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f =
        ι.nparams + (kac.ctorNfields + kac.ctorNrecFields + (kac.ihTele[f.val]'(hihTeleSz.symm ▸ f.isLt)).size) := by
      rw [hnf, hnr, hihArityEq f]; omega
    obtain ⟨hisSz, is', hdis, htyI⟩ := getTargetIndexSpec_sound' hmEq
      hE₀ hkE₀ hHdr hauxSz hauxMeta hΓFΔ_wf hctxFΔ_den hspecI hchkI
    have hisNS : ∀ i, (is' i).NoSelfCtorRecr := fun i => by
      rw [Array.all_eq_true] at hnsI
      exact KExpr.noSelfCtorRecr_sound (hdis i) (hkE₀.size ▸ hnsI i.val (hisSz.symm ▸ i.isLt))
    obtain ⟨_, hfieldDen⟩ := ctxLookupType_denotes hctxF_den hluF
    have hidxVar : (⟨ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields - 1 -
        (kac.ctorNfields + kac.ctorNrecFields - 1 - ((ι.auxCtors a c).ihFieldPos f).val), by omega⟩ :
        Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) =
        ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
          have := ((ι.auxCtors a c).ihFieldPos f).isLt; omega⟩ := by
      ext; dsimp only; have := ((ι.auxCtors a c).ihFieldPos f).isLt; omega
    rw [hidxVar] at hfieldDen
    have hsortDen := buildSortTypeExpr_denotes' hmEq hkE₀ hHdr.nlevelsEq hnp hauxSz hauxMeta_slim hisSz hdis hbuildS
    have hrhsDen := mkPiFromTele_denotes hΔihDen hsortDen
    obtain ⟨t₁', t₂', ht₁, ht₂, hteq⟩ := noRecConvType_sound hE₀ hkE₀ hHdr hΓF_wf hctxF_den hconv
    have ⟨hnp₁, hnp₂⟩ := noRecConvType_noProj hconv
    have ht₁eq := ht₁.unique_of_noProj hnp₁ hfieldDen
    have ht₂eq := ht₂.unique_of_noProj hnp₂ hrhsDen
    subst ht₁eq; subst ht₂eq
    exact ⟨Δih, is', hΔihNS, hisNS, hΔihDen, ⟨hisSz, hdis⟩, hΔihWF, htyI, hteq⟩
  obtain ⟨ΔihFn, hΔihFn⟩ := Classical.axiomOfChoice hperIh
  obtain ⟨isFn, hisFn⟩ := Classical.axiomOfChoice hΔihFn
  let ac : AuxCtor ζ₀ ι a (ι.auxCtors a c) := {
    ihTele := ΔihFn
    ihIndices := isFn
    ihTele_noSelf := fun f => (hisFn f).1
    ihIndices_noSelf := fun f => (hisFn f).2.1
  }
  exact ⟨ac,
    fun f => (hisFn f).2.2.1,
    fun f => (hisFn f).2.2.2.1,
    fun f => (hisFn f).2.2.2.2.1,
    fun f i => (hisFn f).2.2.2.2.2.1 i,
    fun f => (hisFn f).2.2.2.2.2.2⟩

/-- Per-primary-constructor soundness `(M3)`–`(M5)` in `checkGeneralInductive`. -/
private theorem checkGeneralCtor_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I_hdr1 : Inductive ζ₀ ι} {kE₀ : KEnv} {ka : KAccel} {kI : KInductive} {fuel : Nat}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {kc : KCtor} {psVs ordVs : List Val} {visTgt : Array Val}
    {Γp_v : Ctx ζ₀ ι.nlevels 0 ι.nparams}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀) (hHdr : KIndHeader.Denotes E₀ kI I_hdr1)
    (hauxSz : kI.auxSorts.size = ι.nnested)
    (hauxMeta : ∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]'(hauxSz.symm ▸ a'.isLt)
      let aux := I_hdr1.auxSorts a'
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I_hdr1)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)))
    {psCtx ordCtx : VCtx}
    (hΓpOk_s : E₀[I_hdr1.params] ⊢ ok) (hΓpOk_v : E₀[Γp_v] ⊢ ok)
    (hctx_p : VCtxRep E₀ Γp_v psCtx)
    (hcv_p : CtxConv E₀ I_hdr1.params Γp_v)
    (hρ_p : EnvRep E₀ Γp_v (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param Subst.id)
    (hΔidxDen : ∀ s' : Fin ι.nsorts,
      KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s')
        (kI.indices[s'.val]'(hHdr.indicesSize.symm ▸ s'.isLt)) (I_hdr1.indices s'))
    (hΔidxWF : ∀ s' : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I_hdr1.params (I_hdr1.indices s'))
    (hnf : kc.ordinary.size = (ι.ctors s c).nfields)
    (hnr : kc.recursive.size = (ι.ctors s c).nrecFields)
    {st₀ st₁ st₂ : Store} (hst₀ : StoreInv E₀ ι.nlevels st₀)
    (hord : checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary st₀ = .ok ((ordVs, ordCtx), st₁))
    (htgt : checkTeleStore
      (inferM kE₀ ka ι.nlevels fuel ordCtx · (VEnv.mk (FLevel.params ι.nlevels) ordVs))
      (evalM kE₀ ka ι.nlevels fuel · (VEnv.mk (FLevel.params ι.nlevels) ordVs))
      (evalM kE₀ ka ι.nlevels fuel)
      (convM kE₀ ka ι.nlevels fuel ordCtx)
      (FLevel.params ι.nlevels) psVs (kI.indices[s.val]'(hHdr.indicesSize.symm ▸ s.isLt)) kc.targetIndices st₁ = .ok (visTgt, st₂))
    (hrecs : ∀ r : Fin (ι.ctors s c).nrecFields,
      let krf := kc.recursive[r.val]'(hnr.symm ▸ r.isLt)
      krf.tele.size = (ι.ctors s c).recursiveArity r ∧
      krf.target = IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r) ∧
      (∃ rfVs rfCtx sr₁ sr₂, StoreInv E₀ ι.nlevels sr₁ ∧
        checkKTeleTypesM kE₀ ka ι.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂)) ∧
      krf.indices.all (·.noSelfCtorRecr kE₀.size) = true ∧
      ∃ (tLs : Array FLevel) (tPs tIdxTele : Array KExpr),
        getTargetIndexSpec kE₀ kI (IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r))
          ((ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) = some (tLs, tPs, tIdxTele) ∧
        noRecCheckTeleArgs kE₀ kI ι.nlevels fuel
          (kI.params ++ kc.ordinary.map KField.type ++ krf.tele) tLs tPs tIdxTele krf.indices = true) :
    let E' := E₀.snoc (.«inductive» I_hdr1)
    ∃ ctor : Ctor ζ₀ ι s (ι.ctors s c),
      (∀ f : Fin (ι.ctors s c).nfields,
        KField.Denotes E₀ (kc.ordinary[f.val]'(hnf.symm ▸ f.isLt)) (ctor.ordinary f)) ∧
      (∀ f : Fin (ι.ctors s c).nfields,
        FieldWF E₀ (I_hdr1.params ++ ctor.ordinaryTeleAux f.val (by omega)) (ctor.ordinary f)) ∧
      (∃ hsz : kc.targetIndices.size = ι.nindices s,
        ∀ i : Fin (ι.nindices s),
          KExpr.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
            (kc.targetIndices[i.val]'(hsz.symm ▸ i.isLt)) (ctor.targetIndices i)) ∧
      (∀ i : Fin (ι.nindices s),
        E₀[I_hdr1.params ++ ctor.ordinaryTele] ⊢ ctor.targetIndices i :
          ((I_hdr1.indices s).proj i).subst
            (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels _))
              fun prev : Fin i.val => ctor.targetIndices (prev.castLE i.isLt.le))) ∧
      (∀ r : Fin (ι.ctors s c).nrecFields,
        let krf := kc.recursive[r.val]'(hnr.symm ▸ r.isLt)
        let rf := ctor.recursive r
        krf.target = IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r) ∧
        KTele.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) krf.tele rf.tele ∧
        TeleWF E₀ (fun u => Level.imax u I_hdr1.level ≤ I_hdr1.level) (I_hdr1.params ++ ctor.ordinaryTele) rf.tele ∧
        ∃ hsz : krf.indices.size = ι.allNindices ((ι.ctors s c).recursiveTarget r),
          (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
            KExpr.Denotes E' ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)
              (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (rf.indices i)) ∧
          (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
            DefeqNoRec E₀ I_hdr1
              (((I_hdr1.params ++ ctor.ordinaryTele) ++ rf.tele).map (.step .refl))
              (rf.indices i) (rf.indices i)
              (E'.allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
                (fun p => .var ⟨p.val, by omega⟩) rf.indices i))) := by
  intro E'
  have hnp : kI.params.size = ι.nparams := by have := hHdr.params.size; omega
  obtain ⟨rlI, hrlI, hrlIEq⟩ := hHdr.level
  obtain ⟨hst₁, fds0, Δord_s0, Δord_v0, hfdsDen0, hordEq0, hfdsWF0, _, hΔordOk_s0, hΔordOk_v0, hctx_ord0, hcv_ord0, hρ_ord0⟩ :=
    checkKOrdFieldsM_sound (ι := ι) hE₀ hkE₀ hka hHdr.nlevelsEq hst₀ hrlI hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hord
  let fds : (f : Fin (ι.ctors s c).nfields) → Field ζ₀ ι f.val := fun f => fds0 (f.cast hnf.symm)
  let Δord_s : Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + (ι.ctors s c).nfields) := Δord_s0.castEnd (by rw [hnf])
  have hordEq : ∀ f : Fin (ι.ctors s c).nfields,
      Δord_s.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds f).type := by
    intro f
    have h1 := hordEq0 (f.cast hnf.symm)
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m) (h2 : ι.nparams + f.val < m),
        Ctx.entry (Δord_s0.castEnd hm) (Nat.le_add_right ι.nparams f.val) h2 =
        Δord_s0.entry (Nat.le_add_right ι.nparams f.val) (by omega) := by
      intro m hm _; subst hm; rfl
    rw [hcast (by rw [hnf])]; exact h1
  have hΔordOk_s : E₀[I_hdr1.params ++ Δord_s] ⊢ ok := by
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m),
        E₀[I_hdr1.params ++ Δord_s0] ⊢ ok → E₀[I_hdr1.params ++ Δord_s0.castEnd hm] ⊢ ok := by
      intro m hm h0; subst hm; exact h0
    exact hcast (by rw [hnf]) hΔordOk_s0
  have hΔordOk_v : E₀[Γp_v ++ Δord_v0.castEnd (by rw [hnf])] ⊢ ok := by
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m),
        E₀[Γp_v ++ Δord_v0] ⊢ ok → E₀[Γp_v ++ Δord_v0.castEnd hm] ⊢ ok := by
      intro m hm h0; subst hm; exact h0
    exact hcast (by rw [hnf]) hΔordOk_v0
  have hctx_ord : VCtxRep E₀ (Γp_v ++ Δord_v0.castEnd (by rw [hnf])) ordCtx := by
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m),
        VCtxRep E₀ (Γp_v ++ Δord_v0) ordCtx →
        VCtxRep E₀ (Γp_v ++ Δord_v0.castEnd hm) ordCtx := by
      intro m hm h0; subst hm; exact h0
    exact hcast (by rw [hnf]) hctx_ord0
  have hcv_ord : CtxConv E₀ (I_hdr1.params ++ Δord_s) (Γp_v ++ Δord_v0.castEnd (by rw [hnf])) := by
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m),
        CtxConv E₀ (I_hdr1.params ++ Δord_s0) (Γp_v ++ Δord_v0) →
        CtxConv E₀ (I_hdr1.params ++ Δord_s0.castEnd hm) (Γp_v ++ Δord_v0.castEnd hm) := by
      intro m hm h0; subst hm; exact h0
    exact hcast (by rw [hnf]) hcv_ord0
  have hρ_ord : EnvRep E₀ (Γp_v ++ Δord_v0.castEnd (by rw [hnf]))
      (VEnv.mk (FLevel.params ι.nlevels) ordVs) RawLevel.param Subst.id := by
    have hcast : ∀ {m : Nat} (hm : ι.nparams + kc.ordinary.size = m),
        EnvRep E₀ (Γp_v ++ Δord_v0) (VEnv.mk (FLevel.params ι.nlevels) ordVs) RawLevel.param Subst.id →
        EnvRep E₀ (Γp_v ++ Δord_v0.castEnd hm) (VEnv.mk (FLevel.params ι.nlevels) ordVs) RawLevel.param Subst.id := by
      intro m hm h0; subst hm; exact h0
    exact hcast (by rw [hnf]) hρ_ord0
  have hρp_ord := envRep_wkN_params (Δ := Δord_v0.castEnd (by rw [hnf])) hρ_p
  have hσp_ord := subst_params_wf (Γ := Γp_v) (Δ := Δord_v0.castEnd (by rw [hnf])) hΔordOk_v
  have hidxWF_v := (teleWF_transport_ctxConv hcv_p (hΔidxWF s)).2
  obtain ⟨_, htgtSz, tgtIs, htgtDen, htgtTy⟩ :=
    checkKIdxArgs_sound hE₀ hkE₀ hka hst₁ hΔordOk_v hctx_ord hcv_ord hρ_ord (Nat.le_add_right _ _)
      hρp_ord hσp_ord hidxWF_v (hΔidxDen s) htgt
  have hfdsDen : ∀ f : Fin (ι.ctors s c).nfields,
      KField.Denotes E₀ (kc.ordinary[f.val]'(hnf.symm ▸ f.isLt)) (fds f) :=
    fun f => hfdsDen0 (f.cast hnf.symm)
  have hordArrDen : KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + (ι.ctors s c).nfields)
      (kc.ordinary.map KField.type) Δord_s := by
    refine ⟨by simp [hnf], fun j hj => ?_⟩
    have hj' : j < (ι.ctors s c).nfields := by omega
    rw [Array.getElem_map, hordEq ⟨j, hj'⟩]
    exact (hfdsDen ⟨j, hj'⟩).type
  have hctxOrd_den : KTele.Denotes E' ι.nlevels 0 (ι.nparams + (ι.ctors s c).nfields)
      (kI.params ++ kc.ordinary.map KField.type) ((I_hdr1.params ++ Δord_s).map (.step .refl)) := by
    rw [Ctx.map_append]
    exact (hHdr.params.map (E₂ := E') (.step .refl)).append (hordArrDen.map (E₂ := E') (.step .refl))
  have hperRec : ∀ r : Fin (ι.ctors s c).nrecFields,
      let krf := kc.recursive[r.val]'(hnr.symm ▸ r.isLt)
      ∃ rf : RecField ζ₀ ι (ι.ctors s c).nfields ((ι.ctors s c).recursiveArity r) ((ι.ctors s c).recursiveTarget r),
        krf.target = IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r) ∧
        KTele.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) krf.tele rf.tele ∧
        TeleWF E₀ (fun u => Level.imax u I_hdr1.level ≤ I_hdr1.level) (I_hdr1.params ++ Δord_s) rf.tele ∧
        ∃ hsz : krf.indices.size = ι.allNindices ((ι.ctors s c).recursiveTarget r),
          (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
            KExpr.Denotes E' ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)
              (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (rf.indices i)) ∧
          (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
            DefeqNoRec E₀ I_hdr1 (((I_hdr1.params ++ Δord_s) ++ rf.tele).map (.step .refl))
              (rf.indices i) (rf.indices i)
              (E'.allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
                (fun p => .var ⟨p.val, by omega⟩) rf.indices i)) := by
    intro r
    obtain ⟨har, htgtEq, ⟨rfVs, rfCtx, sr₁, sr₂, hsr₁, hrfT⟩, hnsI, tLs, tPs, tIdxTele, hspecI, hchkI⟩ := hrecs r
    obtain ⟨_, Δrf_s0, _, hΔrfDen0, hΔrfWF0, hΔrfOk_s0, _, _, _, _⟩ :=
      checkKTeleTypesM_sound hE₀ hkE₀ hka hsr₁ hΔordOk_s hΔordOk_v hctx_ord hcv_ord hρ_ord hrfT
    let Δrf_s : Ctx ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) :=
      Δrf_s0.castEnd (by rw [har])
    have hΔrfDen : KTele.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)
        (kc.recursive[r.val]'(hnr.symm ▸ r.isLt)).tele Δrf_s :=
      hΔrfDen0.castEnd (by rw [har])
    have hΔrfWF : TeleWF E₀ (fun u => Level.imax u I_hdr1.level ≤ I_hdr1.level) (I_hdr1.params ++ Δord_s) Δrf_s :=
      (hΔrfWF0.mono fun h => hrlIEq ▸ h kI.level rlI rfl hrlI).castEnd (by rw [har])
    have hΔrfOk_s : E₀[(I_hdr1.params ++ Δord_s) ++ Δrf_s] ⊢ ok := by
      have hcast : ∀ {m : Nat} (hm : ι.nparams + (ι.ctors s c).nfields + (kc.recursive[r.val]'(hnr.symm ▸ r.isLt)).tele.size = m),
          E₀[(I_hdr1.params ++ Δord_s) ++ Δrf_s0] ⊢ ok →
          E₀[(I_hdr1.params ++ Δord_s) ++ Δrf_s0.castEnd hm] ⊢ ok := by
        intro m hm h0; subst hm; exact h0
      exact hcast (by rw [har]) hΔrfOk_s0
    have hΓrf_noRec : CtxWFR E' .noRec (((I_hdr1.params ++ Δord_s) ++ Δrf_s).map (.step .refl)) :=
      CtxWF.toNoRec (I := I_hdr1) hΔrfOk_s
    have hctxRf_den : KTele.Denotes E' ι.nlevels 0
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)
        (kI.params ++ kc.ordinary.map KField.type ++ (kc.recursive[r.val]'(hnr.symm ▸ r.isLt)).tele)
        (((I_hdr1.params ++ Δord_s) ++ Δrf_s).map (.step .refl)) := by
      rw [Ctx.map_append]
      exact hctxOrd_den.append (hΔrfDen.map (E₂ := E') (.step .refl))
    have hmEq : ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r =
        ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) := by omega
    obtain ⟨hisSz, is', hdis, htyI⟩ := getTargetIndexSpec_sound' hmEq
      hE₀ hkE₀ hHdr hauxSz hauxMeta hΓrf_noRec hctxRf_den hspecI hchkI
    have hisNS : ∀ i, (is' i).NoSelfCtorRecr := fun i => by
      rw [Array.all_eq_true] at hnsI
      exact KExpr.noSelfCtorRecr_sound (hdis i) (hkE₀.size ▸ hnsI i.val (hisSz.symm ▸ i.isLt))
    refine ⟨⟨Δrf_s, is', hisNS⟩, htgtEq, hΔrfDen, hΔrfWF, hisSz, hdis, htyI⟩
  obtain ⟨recs, hrecsOut⟩ := Classical.axiomOfChoice hperRec
  let ctor : Ctor ζ₀ ι s (ι.ctors s c) := {
    ordinary := fds
    recursive := recs
    targetIndices := tgtIs
  }
  have hordTeleEq : ctor.ordinaryTele = Δord_s := by
    apply ctx_eq_of_entries_add
    intro j
    rw [Ctor.ordinaryTeleAux_entry, hordEq j]
    rfl
  have hfdsWF : ∀ f : Fin (ι.ctors s c).nfields,
      FieldWF E₀ (I_hdr1.params ++ ctor.ordinaryTeleAux f.val (by omega)) (ctor.ordinary f) := by
    intro f
    obtain ⟨Δpre, hΔpreEnt, hΔpreWF⟩ := hfdsWF0 (f.cast hnf.symm)
    have hΔpreEq : ctor.ordinaryTeleAux f.val (by omega) = Δpre := by
      apply ctx_eq_of_entries_add
      intro j
      rw [Ctor.ordinaryTeleAux_entry, hΔpreEnt j]
      rfl
    rw [hΔpreEq]
    exact hΔpreWF
  refine ⟨ctor, hfdsDen, hfdsWF, ⟨htgtSz, htgtDen⟩, fun i => ?_, fun r => ?_⟩
  · rw [hordTeleEq]; exact htgtTy i
  · rw [hordTeleEq]; exact hrecsOut r

private theorem option_bind_some_m {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_guard_bind_eq_some {α : Type} {b : Bool} {k : Unit → Option α} {r : α}
    (h : (guard (b = true) >>= k) = some r) : b = true ∧ k () = some r := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private theorem option_guard_prop_bind_eq_some {α : Type} {p : Prop} [Decidable p]
    {k : Unit → Option α} {r : α}
    (h : (guard p >>= k) = some r) : p ∧ k () = some r := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp] using h⟩
  · exfalso; simp [guard, hp] at h

private theorem option_if_guard_bind_eq_some {α : Type} {c : Prop} [Decidable c] {p : Bool}
    {cont : Option α} {r : α}
    (h : (if c then guard (p = true) >>= fun _ => cont else cont) = some r) :
    (c → p = true) ∧ cont = some r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨hp, hk⟩ := option_guard_bind_eq_some h
    exact ⟨fun _ => hp, hk⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' hc, h⟩

private structure AuxIhCheckData (kE₀ : KEnv) (fuel : Nat) (kI : KInductive)
    (kac : KAuxCtor) (auxFieldTele : Array KExpr)
    (hszTgt : kac.ihTarget.size = kac.ihFieldPos.size)
    (hszTele : kac.ihTele.size = kac.ihFieldPos.size)
    (hszIdx : kac.ihIndices.size = kac.ihFieldPos.size)
    (f : Fin kac.ihFieldPos.size) where
  tgtFin : Sum (Fin kI.indices.size) (Fin kI.auxSorts.size)
  hj : kac.ihFieldPos[f.val]'f.isLt < kac.ctorNfields + kac.ctorNrecFields
  tLs : Array FLevel
  tPs : Array KExpr
  tIdxTele : Array KExpr
  fieldTy : KExpr
  sortExpr : KExpr
  htgtFin : match tgtFin with
    | .inl s => kac.ihTarget[f.val]'(hszTgt.symm ▸ f.isLt) = Sum.inl s.val
    | .inr a' => kac.ihTarget[f.val]'(hszTgt.symm ▸ f.isLt) = Sum.inr a'.val
  hnsT : (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)).all (·.noSelfCtorRecr kE₀.size) = true
  hchkT : noRecCheckTele kE₀ kI kI.nlevels fuel (kI.params ++ auxFieldTele)
    (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)) = true
  hnsI : (kac.ihIndices[f.val]'(hszIdx.symm ▸ f.isLt)).all (·.noSelfCtorRecr kE₀.size) = true
  hspecI : getTargetIndexSpec kE₀ kI (kac.ihTarget[f.val]'(hszTgt.symm ▸ f.isLt))
    (kac.ctorNfields + kac.ctorNrecFields + (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)).size) = some (tLs, tPs, tIdxTele)
  hchkI : noRecCheckTeleArgs kE₀ kI kI.nlevels fuel
    ((kI.params ++ auxFieldTele) ++ (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)))
    tLs tPs tIdxTele (kac.ihIndices[f.val]'(hszIdx.symm ▸ f.isLt)) = true
  hluF : ctxLookupType (kI.params ++ auxFieldTele)
    (kac.ctorNfields + kac.ctorNrecFields - 1 - kac.ihFieldPos[f.val]) = some fieldTy
  hbuildS : buildSortTypeExpr kE₀ kI (kac.ihTarget[f.val]'(hszTgt.symm ▸ f.isLt))
    (kac.ctorNfields + kac.ctorNrecFields + (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)).size)
    (kac.ihIndices[f.val]'(hszIdx.symm ▸ f.isLt)) = some sortExpr
  hconv : noRecConvType kE₀ kI kI.nlevels fuel (kI.params ++ auxFieldTele) fieldTy
    (mkPiFromTele (kac.ihTele[f.val]'(hszTele.symm ▸ f.isLt)) sortExpr) = true

private structure AuxCtorCheckData (kE₀ : KEnv) (fuel : Nat) (kI : KInductive)
    (kaux : KAuxSort) (ι_a : IndSig) (s_a : Fin ι_a.nsorts)
    (hnc : kaux.ctors.size = ι_a.nctors s_a) (c : Fin kaux.ctors.size) where
  auxFieldTele : Array KExpr
  hszTgt : (kaux.ctors[c.val]).ihTarget.size = (kaux.ctors[c.val]).ihFieldPos.size
  hszTele : (kaux.ctors[c.val]).ihTele.size = (kaux.ctors[c.val]).ihFieldPos.size
  hszIdx : (kaux.ctors[c.val]).ihIndices.size = (kaux.ctors[c.val]).ihFieldPos.size
  hnf : (kaux.ctors[c.val]).ctorNfields = (ι_a.ctors s_a (c.cast hnc)).nfields
  hnr : (kaux.ctors[c.val]).ctorNrecFields = (ι_a.ctors s_a (c.cast hnc)).nrecFields
  hFT : buildAuxFieldTele kE₀ kaux c.val = some auxFieldTele
  ihs : (f : Fin (kaux.ctors[c.val]).ihFieldPos.size) →
    AuxIhCheckData kE₀ fuel kI (kaux.ctors[c.val]) auxFieldTele hszTgt hszTele hszIdx f

private structure AuxSortCheckData {ζ₀ : Sigs} (E₀ : Env ζ₀) (kE₀ : KEnv)
    (fuel : Nat) (kI : KInductive) (rlI : RawLevel kI.nlevels) (kaux : KAuxSort) where
  ι_a : IndSig
  η_a : Head ζ₀ (.inductive ι_a)
  kIa : KInductive
  s_a : Fin ι_a.nsorts
  rls_a : Fin ι_a.nlevels → RawLevel kI.nlevels
  hnc : kaux.ctors.size = ι_a.nctors s_a
  hls : kaux.levels.size = ι_a.nlevels
  hpos : kE₀[kaux.containerPos]? = some (.«inductive» kIa)
  hlu : ζ₀.lookup kaux.containerPos = some ⟨.inductive ι_a, η_a⟩
  hden : KInductive.Denotes E₀ η_a kIa (E₀.get η_a).block
  hsort : kaux.sort = s_a.val
  hni : kaux.nindices = ι_a.nindices s_a
  hdls : ∀ k : Fin ι_a.nlevels, FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) (rls_a k)
  hps : kaux.params.size = ι_a.nparams
  hrel : 0 < kaux.ctors.size →
    (⟦rlI⟧ : Level kI.nlevels) ≤ Level.imax (⟦rlI⟧ : Level kI.nlevels) ((E₀.get η_a).block.level{fun k => (⟦rls_a k⟧ : Level kI.nlevels)})
  hnsP : kaux.params.all (·.noSelfCtorRecr kE₀.size) = true
  hchkP : noRecCheckTeleArgs kE₀ kI kI.nlevels fuel kI.params kaux.levels #[] kIa.params kaux.params = true
  ctors : (c : Fin kaux.ctors.size) → AuxCtorCheckData kE₀ fuel kI kaux ι_a s_a hnc c

private theorem unpackAuxSort_ctor_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv}
    {fuel : Nat} {kI : KInductive} {kaux : KAuxSort}
    {ι_a : IndSig} {η_a : Head ζ₀ (.inductive ι_a)} {kIa : KInductive}
    {s_a : Fin ι_a.nsorts} {csA : Array KCtor}
    (hden_a : KInductive.Denotes E₀ η_a kIa (E₀.get η_a).block)
    (hcsA_eq : csA = kIa.ctors[s_a.val]'(hden_a.ctorsSize.symm ▸ s_a.isLt))
    (hnc_eq : kaux.ctors.size = ι_a.nctors s_a)
    (ha' : allM kaux.ctors.size (fun c => do
        let kac ← kaux.ctors[c]?
        let kcA ← csA[c]?
        guard (kac.ctorNfields == kcA.ordinary.size)
        guard (kac.ctorNrecFields == kcA.recursive.size)
        let nIhs := kac.ihFieldPos.size
        guard (kac.ihTarget.size == nIhs && kac.ihTele.size == nIhs && kac.ihIndices.size == nIhs)
        let auxFieldTele ← buildAuxFieldTele kE₀ kaux c
        let ctxF := kI.params ++ auxFieldTele
        let nTotalFields := kac.ctorNfields + kac.ctorNrecFields
        allM nIhs fun f => do
          let j ← kac.ihFieldPos[f]?
          guard (j < nTotalFields)
          let tgt ← kac.ihTarget[f]?
          let ihTele ← kac.ihTele[f]?
          let ihIdx ← kac.ihIndices[f]?
          guard (ihTele.all (·.noSelfCtorRecr kE₀.size))
          guard (noRecCheckTele kE₀ kI kI.nlevels fuel ctxF ihTele)
          guard (ihIdx.all (·.noSelfCtorRecr kE₀.size))
          let (tLs, tPs, tIdxTele) ← getTargetIndexSpec kE₀ kI tgt (nTotalFields + ihTele.size)
          guard (noRecCheckTeleArgs kE₀ kI kI.nlevels fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx)
          let fieldTy ← ctxLookupType ctxF (nTotalFields - 1 - j)
          let sortExpr ← buildSortTypeExpr kE₀ kI tgt (nTotalFields + ihTele.size) ihIdx
          let rhsTy := mkPiFromTele ihTele sortExpr
          guard (noRecConvType kE₀ kI kI.nlevels fuel ctxF fieldTy rhsTy)
          pure ()) = some ())
    (c : Fin kaux.ctors.size) :
    Nonempty (AuxCtorCheckData kE₀ fuel kI kaux ι_a s_a hnc_eq c) := by
  have hc := allM_eq_some ha' c.val c.isLt
  let c_a : Fin (ι_a.nctors s_a) := c.cast hnc_eq
  have hcltA : c.val < csA.size := by rw [hcsA_eq, hden_a.ctorsRow s_a]; exact c_a.isLt
  rw [Array.getElem?_eq_getElem c.isLt, option_bind_some_m] at hc
  rw [Array.getElem?_eq_getElem hcltA, option_bind_some_m] at hc
  have hkcA_den : KCtor.Denotes E₀ η_a (csA[c.val]'hcltA) ((E₀.get η_a).block.ctors s_a c_a) := by
    have h1 := hden_a.ctors s_a c_a
    have h2 : csA[c.val]'hcltA = (kIa.ctors[s_a.val]'(hden_a.ctorsSize.symm ▸ s_a.isLt))[c_a.val]'((hden_a.ctorsRow s_a).symm ▸ c_a.isLt) := by
      subst hcsA_eq; rfl
    rwa [h2]
  obtain ⟨hnf, hc⟩ := option_guard_bind_eq_some hc
  have hnf_eq : (kaux.ctors[c.val]).ctorNfields = (ι_a.ctors s_a c_a).nfields :=
    (beq_iff_eq.mp hnf).trans hkcA_den.ordinarySize
  obtain ⟨hnr, hc⟩ := option_guard_bind_eq_some hc
  have hnr_eq : (kaux.ctors[c.val]).ctorNrecFields = (ι_a.ctors s_a c_a).nrecFields :=
    (beq_iff_eq.mp hnr).trans hkcA_den.recursiveSize
  dsimp only at hc
  obtain ⟨hihSz, hc⟩ := option_guard_bind_eq_some hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hihSz
  obtain ⟨⟨hszTgt, hszTele⟩, hszIdx⟩ := hihSz
  obtain ⟨auxFieldTele, hFT, hc⟩ := option_bind_eq_some hc
  have hihEx : ∀ f : Fin (kaux.ctors[c.val]).ihFieldPos.size,
      Nonempty (AuxIhCheckData kE₀ fuel kI (kaux.ctors[c.val]) auxFieldTele hszTgt hszTele hszIdx f) := by
    intro f
    have hf := allM_eq_some hc f.val f.isLt
    rw [Array.getElem?_eq_getElem f.isLt, option_bind_some_m] at hf
    obtain ⟨hj, hf⟩ := option_guard_prop_bind_eq_some hf
    rw [Array.getElem?_eq_getElem (hszTgt.symm ▸ f.isLt), option_bind_some_m] at hf
    rw [Array.getElem?_eq_getElem (hszTele.symm ▸ f.isLt), option_bind_some_m] at hf
    rw [Array.getElem?_eq_getElem (hszIdx.symm ▸ f.isLt), option_bind_some_m] at hf
    obtain ⟨hnsT, hf⟩ := option_guard_bind_eq_some hf
    obtain ⟨hchkT, hf⟩ := option_guard_bind_eq_some hf
    obtain ⟨hnsI, hf⟩ := option_guard_bind_eq_some hf
    obtain ⟨⟨tLs, tPs, tIdxTele⟩, hspecI, hf⟩ := option_bind_eq_some hf
    obtain ⟨tgtFin, htgtFin⟩ := getTargetIndexSpec_valid hspecI
    obtain ⟨hchkI, hf⟩ := option_guard_bind_eq_some hf
    obtain ⟨fieldTy, hluF, hf⟩ := option_bind_eq_some hf
    obtain ⟨sortExpr, hbuildS, hf⟩ := option_bind_eq_some hf
    obtain ⟨hconv, _⟩ := option_guard_bind_eq_some hf
    exact ⟨⟨tgtFin, hj, tLs, tPs, tIdxTele, fieldTy, sortExpr,
      htgtFin, hnsT, hchkT, hnsI, hspecI, hchkI, hluF, hbuildS, hconv⟩⟩
  exact ⟨⟨auxFieldTele, hszTgt, hszTele, hszIdx, hnf_eq, hnr_eq, hFT, fun f => Classical.choice (hihEx f)⟩⟩

/-- Unpack one auxiliary-sort entry from `checkGeneralInductive`. -/
private theorem unpackAuxSort_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (hrlI : FLevel.Denotes kI.level rlI)
    {kaux : KAuxSort}
    (ha : (do
        let some (.«inductive» kIa) := kE₀[kaux.containerPos]? | none
        let idxTeleA ← kIa.indices[kaux.sort]?
        let csA ← kIa.ctors[kaux.sort]?
        guard (kaux.nindices == idxTeleA.size)
        guard (kaux.ctors.size == csA.size)
        guard (kaux.levels.size == kIa.nlevels && checkLevelsValid kI.nlevels kaux.levels)
        guard (kaux.params.size == kIa.params.size)
        if kaux.ctors.size > 0 then
          guard (kLevelLe kI.nlevels kI.level (.imax kI.level (kIa.level.inst kaux.levels)))
        guard (kaux.params.all (·.noSelfCtorRecr kE₀.size))
        guard (noRecCheckTeleArgs kE₀ kI kI.nlevels fuel kI.params kaux.levels #[] kIa.params kaux.params)
        allM kaux.ctors.size fun c => do
          let kac ← kaux.ctors[c]?
          let kcA ← csA[c]?
          guard (kac.ctorNfields == kcA.ordinary.size)
          guard (kac.ctorNrecFields == kcA.recursive.size)
          let nIhs := kac.ihFieldPos.size
          guard (kac.ihTarget.size == nIhs && kac.ihTele.size == nIhs && kac.ihIndices.size == nIhs)
          let auxFieldTele ← buildAuxFieldTele kE₀ kaux c
          let ctxF := kI.params ++ auxFieldTele
          let nTotalFields := kac.ctorNfields + kac.ctorNrecFields
          allM nIhs fun f => do
            let j ← kac.ihFieldPos[f]?
            guard (j < nTotalFields)
            let tgt ← kac.ihTarget[f]?
            let ihTele ← kac.ihTele[f]?
            let ihIdx ← kac.ihIndices[f]?
            guard (ihTele.all (·.noSelfCtorRecr kE₀.size))
            guard (noRecCheckTele kE₀ kI kI.nlevels fuel ctxF ihTele)
            guard (ihIdx.all (·.noSelfCtorRecr kE₀.size))
            let (tLs, tPs, tIdxTele) ← getTargetIndexSpec kE₀ kI tgt (nTotalFields + ihTele.size)
            guard (noRecCheckTeleArgs kE₀ kI kI.nlevels fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx)
            let fieldTy ← ctxLookupType ctxF (nTotalFields - 1 - j)
            let sortExpr ← buildSortTypeExpr kE₀ kI tgt (nTotalFields + ihTele.size) ihIdx
            let rhsTy := mkPiFromTele ihTele sortExpr
            guard (noRecConvType kE₀ kI kI.nlevels fuel ctxF fieldTy rhsTy)
            pure ()) = some ()) :
    Nonempty (AuxSortCheckData E₀ kE₀ fuel kI rlI kaux) := by
  cases hpos : kE₀[kaux.containerPos]? with
  | none => rw [hpos] at ha; cases ha
  | some entry =>
    cases entry with
    | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «def» _ _ _ _ | quot _ _ => rw [hpos] at ha; cases ha
    | «inductive» kIa =>
      rw [hpos] at ha
      dsimp only at ha
      have hposLt : kaux.containerPos < kE₀.size := by
        by_contra hge
        have hnone : kE₀[kaux.containerPos]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hpos; cases hpos
      have hgetPos : kE₀[kaux.containerPos] = .«inductive» kIa := by
        rw [Array.getElem?_eq_getElem hposLt] at hpos; exact Option.some.inj hpos
      have hent := hkE₀.entries kaux.containerPos hposLt
      rw [hgetPos] at hent
      cases hent with
      | «inductive» hlu_a hden_a =>
        rename_i ι_a η_a
        obtain ⟨idxTeleA, hidxA, ha⟩ := option_bind_eq_some ha
        have hsa_lt : kaux.sort < kIa.indices.size := by
          by_contra hge
          have hnone := Array.getElem?_eq_none (xs := kIa.indices) (Nat.le_of_not_lt hge)
          rw [hnone] at hidxA; cases hidxA
        have hsa_lt' : kaux.sort < ι_a.nsorts := hden_a.indicesSize ▸ hsa_lt
        let s_a : Fin ι_a.nsorts := ⟨kaux.sort, hsa_lt'⟩
        have hidxA_eq : idxTeleA = kIa.indices[s_a.val]'(hden_a.indicesSize.symm ▸ s_a.isLt) := by
          rw [Array.getElem?_eq_getElem hsa_lt] at hidxA; exact (Option.some.inj hidxA).symm
        obtain ⟨csA, hcsA, ha⟩ := option_bind_eq_some ha
        have hcsA_lt : kaux.sort < kIa.ctors.size := hden_a.ctorsSize.symm ▸ hsa_lt'
        have hcsA_eq : csA = kIa.ctors[s_a.val]'(hden_a.ctorsSize.symm ▸ s_a.isLt) := by
          rw [Array.getElem?_eq_getElem hcsA_lt] at hcsA; exact (Option.some.inj hcsA).symm
        obtain ⟨hni, ha⟩ := option_guard_bind_eq_some ha
        have hni_eq : kaux.nindices = ι_a.nindices s_a := by
          have h1 := beq_iff_eq.mp hni
          rw [hidxA_eq] at h1
          have h2 := (hden_a.indices s_a).size
          omega
        obtain ⟨hnc, ha⟩ := option_guard_bind_eq_some ha
        have hnc_eq : kaux.ctors.size = ι_a.nctors s_a := by
          have h1 := beq_iff_eq.mp hnc
          rw [hcsA_eq, hden_a.ctorsRow s_a] at h1
          exact h1
        obtain ⟨hlvA, ha⟩ := option_guard_bind_eq_some ha
        simp only [Bool.and_eq_true, beq_iff_eq] at hlvA
        have hls_sz : kaux.levels.size = ι_a.nlevels := hlvA.1.trans hden_a.nlevelsEq
        obtain ⟨rls_a, hrls_a⟩ := checkLevelsValid_sound hls_sz hlvA.2
        obtain ⟨hpsA, ha⟩ := option_guard_bind_eq_some ha
        have hps_sz : kaux.params.size = ι_a.nparams := by
          have h1 := beq_iff_eq.mp hpsA
          have h2 := hden_a.params.size
          omega
        obtain ⟨hle0, ha'⟩ := option_if_guard_bind_eq_some ha
        have hrel : 0 < kaux.ctors.size →
            (⟦rlI⟧ : Level kI.nlevels) ≤ Level.imax (⟦rlI⟧ : Level kI.nlevels) ((E₀.get η_a).block.level{fun k => (⟦rls_a k⟧ : Level kI.nlevels)}) := by
          intro hposC
          have hle := hle0 hposC
          obtain ⟨rlIa, hrlIa, heqIa⟩ := hden_a.level
          have hinst := hrlIa.inst hls_sz hrls_a
          have hle' := kLevelLe_sound hle hrlI (.imax hrlI hinst)
          rw [← heqIa]
          change (⟦rlI⟧ : Level kI.nlevels) ≤ Level.imax ⟦rlI⟧ ⟦rlIa{rls_a}⟧ at hle'
          rwa [Level.mk_inst] at hle'
        obtain ⟨hnsP, ha'⟩ := option_guard_bind_eq_some ha'
        obtain ⟨hchkP, ha'⟩ := option_guard_bind_eq_some ha'
        exact ⟨⟨ι_a, η_a, kIa, s_a, rls_a, hnc_eq, hls_sz, hpos, hlu_a, hden_a, rfl, hni_eq,
          hrls_a, hps_sz, hrel, hnsP, hchkP,
          fun c => Classical.choice (unpackAuxSort_ctor_check hden_a hcsA_eq hnc_eq ha' c)⟩⟩

/-- Unpack one primary constructor entry from `checkGeneralInductive`. -/
private theorem unpackGeneralCtor_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel} {fuel : Nat} {kI : KInductive}
    {psVs : List Val} {psCtx : VCtx} {idxTeleS : Array KExpr} {kc : KCtor} {st₀ st_end : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀) (hst₀ : StoreInv E₀ kI.nlevels st₀)
    (hc : (do
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary
        let nfields := kc.ordinary.size
        let ordTele := kc.ordinary.map KField.type
        let _ ← checkTeleStore
          (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
          (evalM kE₀ ka kI.nlevels fuel)
          (convM kE₀ ka kI.nlevels fuel ordCtx)
          (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          let _ ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
          StoreM.guard (krf.indices.all (·.noSelfCtorRecr kE₀.size))
          let (tLs, tPs, tIdxTele) ← StoreM.ofOption (getTargetIndexSpec kE₀ kI krf.target (nfields + krf.tele.size))
          StoreM.guard (noRecCheckTeleArgs kE₀ kI kI.nlevels fuel (kI.params ++ ordTele ++ krf.tele) tLs tPs tIdxTele krf.indices)
          pure ()) st₀ = .ok ((), st_end)) :
    StoreInv E₀ kI.nlevels st_end ∧
    ∃ (ordVs : List Val) (ordCtx : VCtx) (visTgt : Array Val) (st₁ st₂ : Store),
      StoreInv E₀ kI.nlevels st₁ ∧
      checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary st₀ = .ok ((ordVs, ordCtx), st₁) ∧
      checkTeleStore
        (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
        (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
        (evalM kE₀ ka kI.nlevels fuel)
        (convM kE₀ ka kI.nlevels fuel ordCtx)
        (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices st₁ = .ok (visTgt, st₂) ∧
      ∀ r : Fin kc.recursive.size,
        let krf := kc.recursive[r.val]
        ∃ (tgtFin : Sum (Fin kI.indices.size) (Fin kI.auxSorts.size)),
          (∃ rfVs rfCtx sr₁ sr₂, StoreInv E₀ kI.nlevels sr₁ ∧
            checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂)) ∧
          krf.indices.all (·.noSelfCtorRecr kE₀.size) = true ∧
          (match tgtFin with | .inl s => krf.target = .inl s.val | .inr a => krf.target = .inr a.val) ∧
          ∃ (tLs : Array FLevel) (tPs tIdxTele : Array KExpr),
            getTargetIndexSpec kE₀ kI krf.target (kc.ordinary.size + krf.tele.size) = some (tLs, tPs, tIdxTele) ∧
            noRecCheckTeleArgs kE₀ kI kI.nlevels fuel
              (kI.params ++ kc.ordinary.map KField.type ++ krf.tele) tLs tPs tIdxTele krf.indices = true := by
  obtain ⟨⟨ordVs, ordCtx⟩, st₁, hord, hc⟩ := storeM_bind_eq_some hc
  have hst₁ := checkKOrdFieldsM_inv hE₀ hkE₀ hka hst₀ hord
  dsimp only at hc
  obtain ⟨visTgt, st₂, htgt, hc⟩ := storeM_bind_eq_some hc
  have hst₂ := (checkTeleStore_eq_some hst₁
    (fun _ _ _ _ hs h1 => inferM_inv hE₀ hkE₀ hka hs h1)
    (fun _ _ _ _ hs h1 => evalM_inv hE₀ hkE₀ hka hs h1)
    (fun _ _ _ _ _ hs h1 => evalM_inv hE₀ hkE₀ hka hs h1)
    (fun _ _ _ _ _ hs h1 => convM_inv hE₀ hkE₀ hka hs h1) htgt).1
  obtain ⟨hst_end, hrecAll⟩ := allMStore_eq_some hst₂ (fun r sA sB _ hsA hr => by
    obtain ⟨krf, _, hr⟩ := storeM_ofOption_bind_eq_some hr
    obtain ⟨⟨_, _⟩, sC, hrfT, hr⟩ := storeM_bind_eq_some hr
    obtain ⟨_, hr⟩ := storeM_guard_bind_eq_some hr
    obtain ⟨_, _, hr⟩ := storeM_ofOption_bind_eq_some hr
    obtain ⟨_, hr⟩ := storeM_guard_bind_eq_some hr
    obtain ⟨_, rfl⟩ := storeM_pure_eq_some hr
    exact checkKTeleTypesM_inv hE₀ hkE₀ hka hsA hrfT) hc
  refine ⟨hst_end, ordVs, ordCtx, visTgt, st₁, st₂, hst₁, hord, htgt, fun r => ?_⟩
  obtain ⟨sr₁, _, hsr₁, _, hr⟩ := hrecAll r.val r.isLt
  obtain ⟨krf, hkrf, hr⟩ := storeM_ofOption_bind_eq_some hr
  rw [Array.getElem?_eq_getElem r.isLt, Option.some.injEq] at hkrf; subst hkrf
  obtain ⟨⟨rfVs, rfCtx⟩, sr₂, hrfT, hr⟩ := storeM_bind_eq_some hr
  obtain ⟨hnsI, hr⟩ := storeM_guard_bind_eq_some hr
  obtain ⟨⟨tLs, tPs, tIdxTele⟩, hspecI, hr⟩ := storeM_ofOption_bind_eq_some hr
  obtain ⟨tgtFin, htgtFin⟩ := getTargetIndexSpec_valid hspecI
  obtain ⟨hchkI, _⟩ := storeM_guard_bind_eq_some hr
  exact ⟨tgtFin, ⟨rfVs, rfCtx, sr₁, sr₂, hsr₁, hrfT⟩, hnsI, htgtFin, tLs, tPs, tIdxTele, hspecI, hchkI⟩

private theorem noSelfCtorRecrArr_get' {selfPos : Nat} {xs : Array KExpr}
    (h : KExpr.noSelfCtorRecrArr selfPos xs = true) (i : Nat) (hi : i < xs.size) :
    xs[i].noSelfCtorRecr selfPos = true := by
  unfold KExpr.noSelfCtorRecrArr at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [KExpr.noSelfCtorRecrList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem lookup_snoc_ne_self {ζ₀ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ₀.snoc (.inductive ι)) sig}
    (hlu : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩) (hne : pos ≠ ζ₀.length) :
    ∃ η₀ : Head ζ₀ sig, η = .there η₀ ∧ ζ₀.lookup pos = some ⟨sig, η₀⟩ := by
  unfold Sigs.lookup at hlu
  split at hlu
  · rename_i heq; exact absurd heq hne
  · cases hlu' : ζ₀.lookup pos with
    | none => rw [hlu'] at hlu; cases hlu
    | some p =>
      rcases p with ⟨sig', η₀⟩
      rw [hlu'] at hlu
      simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hlu
      obtain ⟨rfl, hη⟩ := hlu
      cases eq_of_heq hη
      exact ⟨η₀, rfl, rfl⟩

private theorem khead_denotes_changeSnoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} {ℓ : Nat} {kh : KHead} {H : HeadSpec (ζ₀.snoc (.inductive ι)) ℓ}
    (hne : kh.pos ≠ ζ₀.length)
    (h : KHead.Denotes (E₀.snoc (.inductive I₁)) ℓ kh H) :
    KHead.Denotes (E₀.snoc (.inductive I₂)) ℓ kh H := by
  cases h with
  | @ind pos s ι' η fls rls hs hlu hls hdls =>
    obtain ⟨η₀, rfl, hlu₀⟩ := lookup_snoc_ne_self hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ind pos s fls) (indHeadSpec E₀ η₀ ⟨s, hs⟩ fun j => ⟦rls j⟧) :=
      .ind hs hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I₁)) (.step .refl)
    have heq := (KHead.Denotes.ind hs hlu hls hdls).unique h1
    rw [heq]
    exact hd₀.map (E₂ := E₀.snoc (.inductive I₂)) (.step .refl)
  | @ctor pos s c ι' η fls rls hs hc hlu hls hdls =>
    obtain ⟨η₀, rfl, hlu₀⟩ := lookup_snoc_ne_self hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ctor pos s c fls)
        (canonCtorHeadSpec E₀ η₀ ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧) :=
      .ctor hs hc hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I₁)) (.step .refl)
    have heq := (KHead.Denotes.ctor hs hc hlu hls hdls).unique h1
    rw [heq]
    exact hd₀.map (E₂ := E₀.snoc (.inductive I₂)) (.step .refl)
  | @recr pos sNat ι' η s fls fl rls rl hlu hs hls hdls hdl =>
    obtain ⟨η₀, rfl, hlu₀⟩ := lookup_snoc_ne_self hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.recr pos sNat fls fl)
        (recrHeadSpec E₀ η₀ s (fun j => ⟦rls j⟧) ⟦rl⟧) :=
      .recr hlu₀ hs hls hdls hdl
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I₁)) (.step .refl)
    have heq := (KHead.Denotes.recr hlu hs hls hdls hdl).unique h1
    rw [heq]
    exact hd₀.map (E₂ := E₀.snoc (.inductive I₂)) (.step .refl)
  | @quot pos _ η kind fls rls H hlu hls hdls hH =>
    obtain ⟨η₀, rfl, hlu₀⟩ := lookup_snoc_ne_self hlu hne
    cases hq₀ : quotHeadSpec E₀ η₀ kind (rls.map Quotient.mk') with
    | none =>
      cases kind <;> cases rls with
      | nil => simp [quotHeadSpec] at hH
      | cons _ r1 => cases r1 with
        | nil => simp [quotHeadSpec] at hq₀ hH
        | cons _ r2 => cases r2 <;> simp [quotHeadSpec] at hq₀ hH
    | some H₀ =>
      have hd₀ : KHead.Denotes E₀ ℓ (.quot pos kind fls) H₀ :=
        .quot hlu₀ hls hdls hq₀
      have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I₁)) (.step .refl)
      have heq := (KHead.Denotes.quot hlu hls hdls hH).unique h1
      rw [heq]
      exact hd₀.map (E₂ := E₀.snoc (.inductive I₂)) (.step .refl)

private theorem kexpr_denotes_changeEnv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} {ℓ k : Nat} {ke : KExpr} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ k}
    (hns : ke.noSelfCtorRecr ζ₀.length = true)
    (h : KExpr.Denotes (E₀.snoc (.inductive I₁)) ℓ k ke e) :
    KExpr.Denotes (E₀.snoc (.inductive I₂)) ℓ k ke e := by
  induction h with
  | bvar h => exact .bvar h
  | sort hl => exact .sort hl
  | const hlu hsz hls => exact .const hlu hsz hls
  | head hkh =>
    simp only [KExpr.noSelfCtorRecr, bne_iff_ne] at hns
    exact .head (khead_denotes_changeSnoc hns hkh)
  | ind hs hlu hls hdls hps _ his _ ihp ihi =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .ind hs hlu hls hdls hps (fun p => ihp p (noSelfCtorRecrArr_get' hns.1 p.val (hps.symm ▸ p.isLt)))
      his (fun i => ihi i (noSelfCtorRecrArr_get' hns.2 i.val (his.symm ▸ i.isLt)))
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihp ihf ihr =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .ctor hs hc hlu hls hdls hps (fun p => ihp p (noSelfCtorRecrArr_get' hns.1.1.2 p.val (hps.symm ▸ p.isLt)))
      hfds (fun f => ihf f (noSelfCtorRecrArr_get' hns.1.2 f.val (hfds.symm ▸ f.isLt)))
      hrec (fun r => ihr r (noSelfCtorRecrArr_get' hns.2 r.val (hrec.symm ▸ r.isLt)))
  | @recr _ _ _ ι' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihp ihm ihmin ihi ihj =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .recr hlu hs hls hdls hdl hps (fun p => ihp p (noSelfCtorRecrArr_get' hns.1.1.1.1.2 p.val (hps.symm ▸ p.isLt)))
      hms (fun m => ihm m (noSelfCtorRecrArr_get' hns.1.1.1.2 (ι'.motiveIdx m) (hms.symm ▸ ι'.motiveIdx_lt m)))
      hmins (fun t c => ihmin t c (noSelfCtorRecrArr_get' hns.1.1.2 (ι'.minorIdx t c) (hmins.symm ▸ ι'.minorIdx_lt t c)))
      his (fun i => ihi i (noSelfCtorRecrArr_get' hns.1.2 i.val (his.symm ▸ i.isLt)))
      (ihj hns.2)
  | quot hlu hdl _ _ ihα ihr =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .quot hlu hdl (ihα hns.1) (ihr hns.2)
  | quotMk hlu hdl _ _ _ ihα ihr iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .quotMk hlu hdl (ihα hns.1.1) (ihr hns.1.2) (iha hns.2)
  | quotLift hlu hdl₁ hdl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .quotLift hlu hdl₁ hdl₂ (ihα hns.1.1.1.1.1) (ihr hns.1.1.1.1.2)
      (ihβ hns.1.1.1.2) (ihf hns.1.1.2) (ihh hns.1.2) (iha hns.2)
  | quotInd hlu hdl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .quotInd hlu hdl (ihα hns.1.1.1.1) (ihr hns.1.1.1.2) (ihβ hns.1.1.2) (ihf hns.1.2) (iha hns.2)
  | natLit hlu => exact .natLit hlu
  | strLit hN hL hC hON hOL => exact .strLit hN hL hC hON hOL
  | proj => simp [KExpr.noSelfCtorRecr] at hns
  | app _ _ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .app (ihf hns.1) (iha hns.2)
  | lam _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .lam (iht hns.1) (ihb hns.2)
  | forallE _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .forallE (iht hns.1) (ihb hns.2)
  | letE _ _ _ iht ihv ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact .letE (iht hns.1.1) (ihv hns.1.2) (ihb hns.2)

private theorem ktele_denotes_changeEnv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} {ℓ a b : Nat} {ks : Array KExpr} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    (hns : ks.all (KExpr.noSelfCtorRecr ζ₀.length) = true)
    (h : KTele.Denotes (E₀.snoc (.inductive I₁)) ℓ a b ks Δ) :
    KTele.Denotes (E₀.snoc (.inductive I₂)) ℓ a b ks Δ :=
  ⟨h.size, fun j hj => kexpr_denotes_changeEnv (Array.all_eq_true.mp hns j (h.size.symm ▸ hj)) (h.entries j hj)⟩

private theorem ctx_entry_castEnd_heq {ζ : Sigs} {ℓ a b b' p q : Nat}
    (hb : b = b') (hp : p = q) (Γ : Ctx ζ ℓ a b)
    (h1 : a ≤ p) (h2 : p < b') (h3 : a ≤ q) (h4 : q < b) :
    HEq (Ctx.entry (Γ.castEnd hb) h1 h2) (Ctx.entry Γ h3 h4) := by
  subst hb; subst hp; rfl

/-- Universe branching bound on every recursive binder telescope of an inductive block:
each binder domain level `u` satisfies `imax u I.level ≤ I.level` at every valuation. -/
def RecBindersSmall {ζ : Sigs} {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields),
    TeleWF E (fun u => Level.imax u I.level ≤ I.level)
      (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele

private structure GenCtorCheckData {ζ₀ : Sigs} (E₀ : Env ζ₀) (kE₀ : KEnv) (ka : KAccel)
    (fuel : Nat) (kI : KInductive) (psVs : List Val) (psCtx : VCtx)
    (idxTeleS : Array KExpr) (kc : KCtor) where
  sc₀ : Store
  hsc₀ : StoreInv E₀ kI.nlevels sc₀
  ordVs : List Val
  ordCtx : VCtx
  visTgt : Array Val
  sc₁ : Store
  sc₂ : Store
  hord : checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary sc₀ = .ok ((ordVs, ordCtx), sc₁)
  htgt : checkTeleStore
    (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
    (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
    (evalM kE₀ ka kI.nlevels fuel)
    (convM kE₀ ka kI.nlevels fuel ordCtx)
    (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices sc₁ = .ok (visTgt, sc₂)
  recTargetOf : Fin kc.recursive.size → Sum (Fin kI.indices.size) (Fin kI.auxSorts.size)
  hrecs : ∀ r : Fin kc.recursive.size,
    let krf := kc.recursive[r.val]
    (∃ rfVs rfCtx sr₁ sr₂, StoreInv E₀ kI.nlevels sr₁ ∧
      checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele sr₁ = .ok ((rfVs, rfCtx), sr₂)) ∧
    krf.indices.all (·.noSelfCtorRecr kE₀.size) = true ∧
    (match recTargetOf r with | .inl s => krf.target = .inl s.val | .inr a => krf.target = .inr a.val) ∧
    ∃ (tLs : Array FLevel) (tPs tIdxTele : Array KExpr),
      getTargetIndexSpec kE₀ kI krf.target (kc.ordinary.size + krf.tele.size) = some (tLs, tPs, tIdxTele) ∧
      noRecCheckTeleArgs kE₀ kI kI.nlevels fuel
        (kI.params ++ kc.ordinary.map KField.type ++ krf.tele) tLs tPs tIdxTele krf.indices = true

private theorem unpackGeneralCtors_check {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {psVs : List Val} {psCtx : VCtx} {st2 st_final : Store}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (hst2 : StoreInv E₀ kI.nlevels st2)
    (h : (allMStore kI.ctors.size fun s => do
        let cs ← StoreM.ofOption kI.ctors[s]?
        let idxTeleS ← StoreM.ofOption kI.indices[s]?
        allMStore cs.size fun c => do
          let kc ← StoreM.ofOption cs[c]?
          let (ordVs, ordCtx) ← checkKOrdFieldsM kE₀ ka kI fuel true psVs psCtx kc.ordinary
          let nfields := kc.ordinary.size
          let ordTele := kc.ordinary.map KField.type
          let _ ← checkTeleStore
            (inferM kE₀ ka kI.nlevels fuel ordCtx · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
            (evalM kE₀ ka kI.nlevels fuel · (VEnv.mk (FLevel.params kI.nlevels) ordVs))
            (evalM kE₀ ka kI.nlevels fuel)
            (convM kE₀ ka kI.nlevels fuel ordCtx)
            (FLevel.params kI.nlevels) psVs idxTeleS kc.targetIndices
          allMStore kc.recursive.size fun r => do
            let krf ← StoreM.ofOption kc.recursive[r]?
            let _ ← checkKTeleTypesM kE₀ ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
            StoreM.guard (krf.indices.all (·.noSelfCtorRecr kE₀.size))
            let (tLs, tPs, tIdxTele) ← StoreM.ofOption (getTargetIndexSpec kE₀ kI krf.target (nfields + krf.tele.size))
            StoreM.guard (noRecCheckTeleArgs kE₀ kI kI.nlevels fuel (kI.params ++ ordTele ++ krf.tele) tLs tPs tIdxTele krf.indices)
            pure ()) st2 = .ok ((), st_final)) :
    ∀ (s : Fin kI.indices.size) (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size),
      Nonempty (GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val])) := by
  obtain ⟨_, hctorAll⟩ := allMStore_eq_some hst2 (fun s sA sB _ hsA hs => by
    obtain ⟨cs, _, hs⟩ := storeM_ofOption_bind_eq_some hs
    obtain ⟨idxTeleS, _, hs⟩ := storeM_ofOption_bind_eq_some hs
    exact allMStore_inv hsA (fun c sC sD _ hsC hc => by
      obtain ⟨kc, _, hc⟩ := storeM_ofOption_bind_eq_some hc
      exact (unpackGeneralCtor_check hE₀ hkE₀ hka hsC hc).1) hs) h
  intro s c
  have hs_ct : s.val < kI.ctors.size := hszIC_eq ▸ s.isLt
  obtain ⟨sA, _, hsA, _, hs⟩ := hctorAll s.val hs_ct
  obtain ⟨cs, hcs, hs⟩ := storeM_ofOption_bind_eq_some hs
  rw [Array.getElem?_eq_getElem hs_ct, Option.some.injEq] at hcs; subst hcs
  obtain ⟨idxTeleS, hidxS, hs⟩ := storeM_ofOption_bind_eq_some hs
  rw [Array.getElem?_eq_getElem s.isLt, Option.some.injEq] at hidxS; subst hidxS
  obtain ⟨_, hcsAll⟩ := allMStore_eq_some hsA (fun c' sC sD _ hsC hc' => by
    obtain ⟨kc', _, hc'⟩ := storeM_ofOption_bind_eq_some hc'
    exact (unpackGeneralCtor_check hE₀ hkE₀ hka hsC hc').1) hs
  obtain ⟨sc₀, _, hsc₀, _, hc⟩ := hcsAll c.val c.isLt
  obtain ⟨kc, hkc, hc⟩ := storeM_ofOption_bind_eq_some hc
  rw [Array.getElem?_eq_getElem c.isLt, Option.some.injEq] at hkc; subst hkc
  obtain ⟨ordVs, ordCtx, visTgt, sc₁, sc₂, _, hord, htgt, hrecEx⟩ :=
    (unpackGeneralCtor_check hE₀ hkE₀ hka hsc₀ hc).2
  obtain ⟨recTargetOf, hrecs⟩ := Classical.axiomOfChoice hrecEx
  exact ⟨⟨sc₀, hsc₀, ordVs, ordCtx, visTgt, sc₁, sc₂, hord, htgt, recTargetOf, hrecs⟩⟩

private theorem checkGeneralAuxParams_step {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι_a : IndSig}
    {kE₀ : KEnv} {fuel : Nat} {kI : KInductive} {I_hdr : Inductive ζ₀ ι}
    {kaux : KAuxSort} {kIa : KInductive} {η_a : Head ζ₀ (.inductive ι_a)}
    {rls_a : Fin ι_a.nlevels → RawLevel ι.nlevels}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hHdr0 : KIndHeader.Denotes E₀ kI I_hdr)
    (hΓp_noRec0 : CtxWFR (E₀.snoc (.«inductive» I_hdr)) .noRec (I_hdr.params.map (.step .refl)))
    (hΓpDen : KTele.Denotes E₀ ι.nlevels 0 ι.nparams kI.params I_hdr.params)
    (hden_a : KInductive.Denotes E₀ η_a kIa (E₀.get η_a).block)
    (hls_sz : kaux.levels.size = ι_a.nlevels)
    (hdls : ∀ k : Fin ι_a.nlevels, FLevel.Denotes (kaux.levels[k.val]'(hls_sz.symm ▸ k.isLt)) (rls_a k))
    (hps_sz : kaux.params.size = ι_a.nparams)
    (hnsP : kaux.params.all (·.noSelfCtorRecr kE₀.size) = true)
    (hchkP : noRecCheckTeleArgs kE₀ kI ι.nlevels fuel kI.params kaux.levels #[] kIa.params kaux.params = true) :
    ∃ (ps : Fin ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams),
      (∀ q, (ps q).NoSelfCtorRecr) ∧
      (∀ q, KExpr.Denotes (E₀.snoc (.«inductive» I_hdr)) ι.nlevels ι.nparams
        (kaux.params[q.val]'(hps_sz.symm ▸ q.isLt)) (ps q)) ∧
      (∀ q, DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (ps q) (ps q)
        (((E₀.snoc (.«inductive» I_hdr)).get (.there η_a)).block.paramType
          (fun k => ⟦rls_a k⟧) ps q)) := by
  let Δp : Ctx (ζ₀.snoc (.inductive ι)) ι_a.nlevels 0 (0 + ι_a.nparams) :=
    ((E₀.get η_a).block.params.map (.step .refl)).castEnd (Nat.zero_add _).symm
  have hteleDen : KTele.Denotes (E₀.snoc (.«inductive» I_hdr)) ι_a.nlevels 0 (0 + ι_a.nparams)
      kIa.params Δp :=
    (hden_a.params.map (E₂ := E₀.snoc (.«inductive» I_hdr)) (.step .refl)).castEnd (Nat.zero_add _).symm
  obtain ⟨hszP, ps', hdps', htyP⟩ := noRecCheckTeleArgs_sound
    (I := I_hdr) (rls := rls_a) (σ₀ := Fin.elim0)
    hE₀ hkE₀ hHdr0 hΓp_noRec0
    (hΓpDen.map (E₂ := E₀.snoc (.«inductive» I_hdr)) (.step .refl))
    hls_sz hdls rfl (fun v => v.elim0) hteleDen hchkP
  refine ⟨ps', fun q => ?_, fun q => hdps' q, fun q => ?_⟩
  · rw [Array.all_eq_true] at hnsP
    exact KExpr.noSelfCtorRecr_sound (hdps' q) (hkE₀.size ▸ hnsP q.val (hszP.symm ▸ q.isLt))
  · have h1 := htyP q
    have hblk : ((E₀.snoc (.«inductive» I_hdr)).get (.there η_a)).block =
        (E₀.get η_a).block.map (.step .refl) :=
      Entry.block_map (E₀.get η_a) (.step .refl)
    have htyEq :
        ((E₀.snoc (.«inductive» I_hdr)).get (.there η_a)).block.paramType
          (fun k => ⟦rls_a k⟧) ps' q =
        ((Δp.proj q){fun k => (⟦rls_a k⟧ : Level ι.nlevels)}).subst
          (Fin.append Fin.elim0 fun prev : Fin q.val => ps' (prev.castLE q.isLt.le)) := by
      rw [hblk]
      dsimp only [Inductive.paramType, Inductive.map]
      rw [Ctx.proj_eq_entry]
      have hcastSub : ∀ {m : Nat} (hm : 0 + q.val = m)
          (e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels m)
          (σ₁ : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (0 + q.val) ι.nparams)
          (σ₂ : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels m ι.nparams),
          (∀ i : Fin (0 + q.val), σ₁ i = σ₂ (i.cast hm)) →
          (hm ▸ e : Expr _ _ (0 + q.val)).subst σ₁ = e.subst σ₂ := by
        intro m hm; subst hm; intro e σ₁ σ₂ heq
        congr 1; funext i; exact heq i
      symm
      have hsub := hcastSub (Nat.zero_add q.val)
        ((((E₀.get η_a).block.params.map (.step .refl)).entry (Nat.zero_le q.val) q.isLt){fun k => (⟦rls_a k⟧ : Level ι.nlevels)})
        (Fin.append Fin.elim0 fun prev : Fin q.val => ps' (prev.castLE q.isLt.le))
        (fun prev : Fin q.val => ps' (prev.castLE (by omega)))
        (fun i => by
          cases i using Fin.addCases with
          | left z => exact z.elim0
          | right p =>
            simp only [Fin.append_right]
            exact congrArg ps' (Fin.ext (by simp)))
      have hEqExpr : ∀ {m : Nat} (hm : 0 + q.val = m)
          (a₁ : Expr (ζ₀.snoc (.inductive ι)) ι_a.nlevels (0 + q.val))
          (a₂ : Expr (ζ₀.snoc (.inductive ι)) ι_a.nlevels m),
          HEq a₁ a₂ →
          a₁{fun k => (⟦rls_a k⟧ : Level ι.nlevels)} = (hm ▸ (a₂{fun k => (⟦rls_a k⟧ : Level ι.nlevels)})) := by
        intro m hm; subst hm; intro a₁ a₂ hh; cases eq_of_heq hh; rfl
      rw [hEqExpr (Nat.zero_add q.val) _
        (((E₀.get η_a).block.params.map (.step .refl)).entry (Nat.zero_le q.val) q.isLt)
        (ctx_entry_castEnd_heq (Nat.zero_add _).symm (Nat.zero_add q.val)
          ((E₀.get η_a).block.params.map (.step .refl)) _ _ _ _)]
      exact hsub
    rw [htyEq]
    exact h1

private abbrev genIndSig {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} (kI : KInductive) {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val])) : IndSig where
  nlevels := kI.nlevels
  nparams := kI.params.size
  nsorts := kI.indices.size
  nnested := kI.auxSorts.size
  nindices := fun s => kI.indices[s.val].size
  nctors := fun s => (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size
  ctors := fun s c =>
    let kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]
    { nfields := kc.ordinary.size
      nrecFields := kc.recursive.size
      recursiveArity := fun r => kc.recursive[r.val].tele.size
      recursiveTarget := fun r => (cd s c).recTargetOf r }
  auxNindices := fun a => (kI.auxSorts[a.val]).nindices
  auxNctors := fun a => (kI.auxSorts[a.val]).ctors.size
  auxCtors := fun a c =>
    let kac := (kI.auxSorts[a.val]).ctors[c.val]
    let acd := (auxD a).ctors c
    { ctorNfields := kac.ctorNfields
      ctorNrecFields := kac.ctorNrecFields
      nIhs := kac.ihFieldPos.size
      ihFieldPos := fun f => ⟨kac.ihFieldPos[f.val], (acd.ihs f).hj⟩
      ihTarget := fun f => (acd.ihs f).tgtFin
      ihArity := fun f => (kac.ihTele[f.val]'(acd.hszTele.symm ▸ f.isLt)).size }

private abbrev genIndHdr1 {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} (kI : KInductive) (rlI : RawLevel kI.nlevels)
    {psVs : List Val} {psCtx : VCtx}
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParamsNoSelf : ∀ a q, (auxParams a q).NoSelfCtorRecr) :
    Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd) where
  params := Γp_syn
  indices := Δidx
  level := ⟦rlI⟧
  ctors := fun _ _ => dummyCtor
  auxSorts := fun a => {
    containerSig := (auxD a).ι_a
    head := (auxD a).η_a
    sort := (auxD a).s_a
    nindices_eq := (auxD a).hni.symm
    nctors_eq := (auxD a).hnc.symm
    ctorArity_eq := fun c => ⟨((auxD a).ctors c).hnf.symm, ((auxD a).ctors c).hnr.symm⟩
    levels := fun k => ⟦(auxD a).rls_a k⟧
    params := auxParams a
    params_noSelf := hauxParamsNoSelf a
    ctors := fun _ => dummyAuxCtor
  }

private def GenAuxCtorSpec {ζ₀ : Sigs} (E₀ : Env ζ₀) (kE₀ : KEnv) (ka : KAccel)
    (fuel : Nat) (kI : KInductive) (rlI : RawLevel kI.nlevels)
    (psVs : List Val) (psCtx : VCtx) (hszIC_eq : kI.indices.size = kI.ctors.size)
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (I_hdr1 : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd))
    (a : Fin (genIndSig kI hszIC_eq auxD cd).nnested)
    (c : Fin ((genIndSig kI hszIC_eq auxD cd).auxNctors a))
    (ac : AuxCtor ζ₀ (genIndSig kI hszIC_eq auxD cd) a ((genIndSig kI hszIC_eq auxD cd).auxCtors a c)) : Prop :=
  let ι := genIndSig kI hszIC_eq auxD cd
  let E' := E₀.snoc (.«inductive» I_hdr1)
  let Γ_F := I_hdr1.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
    E'.allFieldTele .here Level.param .var (.inr a) c
  let kac := (kI.auxSorts[a.val]).ctors[c.val]
  let acd := (auxD a).ctors c
  (∀ f : Fin (ι.auxCtors a c).nIhs,
    KTele.Denotes E' ι.nlevels
      (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
      (kac.ihTele[f.val]'(acd.hszTele.symm ▸ f.isLt)) (ac.ihTele f)) ∧
  (∀ f : Fin (ι.auxCtors a c).nIhs,
    ∃ hrow : (kac.ihIndices[f.val]'(acd.hszIdx.symm ▸ f.isLt)).size = ι.allNindices ((ι.auxCtors a c).ihTarget f),
      ∀ i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f)),
        KExpr.Denotes E' ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)
          ((kac.ihIndices[f.val]'(acd.hszIdx.symm ▸ f.isLt))[i.val]'(hrow.symm ▸ i.isLt)) (ac.ihIndices f i)) ∧
  (∀ f : Fin (ι.auxCtors a c).nIhs,
    TeleWFNoRec E₀ I_hdr1 (fun _ => True) Γ_F (ac.ihTele f)) ∧
  (∀ (f : Fin (ι.auxCtors a c).nIhs) (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))),
    DefeqNoRec E₀ I_hdr1 (Γ_F ++ ac.ihTele f) (ac.ihIndices f i) (ac.ihIndices f i)
      (E'.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f) i)) ∧
  (∀ f : Fin (ι.auxCtors a c).nIhs,
    TypeEqNoRec E₀ I_hdr1 Γ_F
      (Γ_F.get ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
        have := ((ι.auxCtors a c).ihFieldPos f).isLt
        dsimp only [ι, genIndSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢; omega⟩)
      (Ctx.pi ((E'.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
        Level.param (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f)) (ac.ihTele f)))

private def GenCtorSpec {ζ₀ : Sigs} (E₀ : Env ζ₀) (kE₀ : KEnv) (ka : KAccel)
    (fuel : Nat) (kI : KInductive) (rlI : RawLevel kI.nlevels)
    (psVs : List Val) (psCtx : VCtx) (hszIC_eq : kI.indices.size = kI.ctors.size)
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (I_hdr1 : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd))
    (s : Fin (genIndSig kI hszIC_eq auxD cd).nsorts)
    (c : Fin ((genIndSig kI hszIC_eq auxD cd).nctors s))
    (ctor : Ctor ζ₀ (genIndSig kI hszIC_eq auxD cd) s ((genIndSig kI hszIC_eq auxD cd).ctors s c)) : Prop :=
  let ι := genIndSig kI hszIC_eq auxD cd
  let kc := (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]'c.isLt
  let E' := E₀.snoc (.«inductive» I_hdr1)
  (∀ f : Fin (ι.ctors s c).nfields, KField.Denotes E₀ (kc.ordinary[f.val]'f.isLt) (ctor.ordinary f)) ∧
  (∀ f : Fin (ι.ctors s c).nfields,
    FieldWF E₀ (Γp_syn ++ ctor.ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)) (ctor.ordinary f)) ∧
  (∃ hsz : kc.targetIndices.size = ι.nindices s,
    ∀ i : Fin (ι.nindices s),
      KExpr.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
        (kc.targetIndices[i.val]'(hsz.symm ▸ i.isLt)) (ctor.targetIndices i)) ∧
  (∀ i : Fin (ι.nindices s),
    E₀[Γp_syn ++ ctor.ordinaryTele] ⊢ ctor.targetIndices i :
      ((Δidx s).proj i).subst
        (Fin.append (fun p : Fin ι.nparams => (.var ⟨p.val, by dsimp only [ι, genIndSig]; omega⟩ : Expr ζ₀ ι.nlevels _))
          fun prev : Fin i.val => ctor.targetIndices (prev.castLE i.isLt.le))) ∧
  (∀ r : Fin (ι.ctors s c).nrecFields,
    let krf := kc.recursive[r.val]'r.isLt
    let rf := ctor.recursive r
    krf.target = IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r) ∧
    KTele.Denotes E₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) krf.tele rf.tele ∧
    TeleWF E₀ (fun u => Level.imax u I_hdr1.level ≤ I_hdr1.level) (Γp_syn ++ ctor.ordinaryTele) rf.tele ∧
    ∃ hsz : krf.indices.size = ι.allNindices ((ι.ctors s c).recursiveTarget r),
      (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
        KExpr.Denotes E' ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)
          (krf.indices[i.val]'(hsz.symm ▸ i.isLt)) (rf.indices i)) ∧
      (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
        DefeqNoRec E₀ I_hdr1
          (((Γp_syn ++ ctor.ordinaryTele) ++ rf.tele).map (.step .refl))
          (rf.indices i) (rf.indices i)
          (E'.allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
            (fun p => .var ⟨p.val, by omega⟩) rf.indices i)))

private theorem assembleGeneralInductive_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (hrlI : FLevel.Denotes kI.level rlI)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (hΓpDen : KTele.Denotes E₀ kI.nlevels 0 kI.params.size kI.params Γp_syn)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (I_hdr I_hdr1 : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParams : ∀ a : Fin kI.auxSorts.size,
      (∀ q, (auxParams a q).NoSelfCtorRecr) ∧
      (∀ q, KExpr.Denotes (E₀.snoc (.«inductive» I_hdr)) kI.nlevels kI.params.size
        ((kI.auxSorts[a.val]'a.isLt).params[q.val]'((auxD a).hps.symm ▸ q.isLt)) (auxParams a q)) ∧
      (∀ q, DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (auxParams a q) (auxParams a q)
        (((E₀.snoc (.«inductive» I_hdr)).get (.there (auxD a).η_a)).block.paramType
          (fun k => ⟦(auxD a).rls_a k⟧) (auxParams a) q)))
    (auxCtors : (a : Fin (genIndSig kI hszIC_eq auxD cd).nnested) →
      (c : Fin ((genIndSig kI hszIC_eq auxD cd).auxNctors a)) →
      AuxCtor ζ₀ (genIndSig kI hszIC_eq auxD cd) a ((genIndSig kI hszIC_eq auxD cd).auxCtors a c))
    (hauxCtors : ∀ a c, GenAuxCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd I_hdr1 a c (auxCtors a c))
    (ctors : (s : Fin (genIndSig kI hszIC_eq auxD cd).nsorts) →
      (c : Fin ((genIndSig kI hszIC_eq auxD cd).nctors s)) →
      Ctor ζ₀ (genIndSig kI hszIC_eq auxD cd) s ((genIndSig kI hszIC_eq auxD cd).ctors s c))
    (hctors : ∀ s c, GenCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd Γp_syn Δidx I_hdr1 s c (ctors s c)) :
    let ι := genIndSig kI hszIC_eq auxD cd
    let I : Inductive ζ₀ ι := {
      params := Γp_syn
      indices := Δidx
      level := ⟦rlI⟧
      ctors := ctors
      auxSorts := fun a => {
        containerSig := (auxD a).ι_a
        head := (auxD a).η_a
        sort := (auxD a).s_a
        nindices_eq := (auxD a).hni.symm
        nctors_eq := (auxD a).hnc.symm
        ctorArity_eq := fun c => ⟨((auxD a).ctors c).hnf.symm, ((auxD a).ctors c).hnr.symm⟩
        levels := fun k => ⟦(auxD a).rls_a k⟧
        params := auxParams a
        params_noSelf := (hauxParams a).1
        ctors := auxCtors a
      }
    }
    KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI (I.map (.step .refl)) := by
  intro ι I
  have hrecNoProj : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields),
      (((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]'c.isLt).recursive[r.val]'r.isLt).indices.all (KExpr.noSelfCtorRecr ζ₀.length) = true :=
    fun s c r => hkE₀.size ▸ ((cd s c).hrecs r).2.1
  refine ⟨rfl, hΓpDen.map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), rfl,
    fun s => (hΔidxDen s).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl),
    ⟨rlI, hrlI, rfl⟩, hszIC_eq.symm, fun _ => rfl, fun s c => ?_, rfl, fun a => ?_⟩
  · have hcb := hctors s c
    refine ⟨rfl, fun f => (hcb.1 f).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), rfl,
      fun r => ?_, hcb.2.2.1.1, fun i => (hcb.2.2.1.2 i).map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl)⟩
    obtain ⟨hkrfTgt, hrfTeleDen, _, hsz, hidxDen, _⟩ := hcb.2.2.2.2 r
    refine ⟨hkrfTgt, hrfTeleDen.map (E₂ := E₀.snoc (.«inductive» I)) (.step .refl), hsz, fun i => ?_⟩
    change KExpr.Denotes _ _ _ _
      ((((I.ctors s c).recursive r).indices i).mapHead
        ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι)) |>.instSelf .here)
    rw [expr_instSelf_here_mapHead_step]
    exact kexpr_denotes_changeEnv (Array.all_eq_true.mp (hrecNoProj s c r) i.val (hsz.symm ▸ i.isLt)) (hidxDen i)
  · refine ⟨Env.lookup_map (E₁ := E₀.as) (E₂ := (E₀.snoc (.«inductive» I)).as) (.step .refl) (auxD a).hlu,
      (auxD a).hsort, rfl, (auxD a).hls, fun k => ⟨(auxD a).rls_a k, (auxD a).hdls k, rfl⟩,
      (auxD a).hps, fun q => ?_, rfl, fun c => ?_⟩
    · change KExpr.Denotes _ _ _ _
        ((((I.auxSorts a).params q).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here)
      rw [expr_instSelf_here_mapHead_step]
      exact kexpr_denotes_changeEnv (Array.all_eq_true.mp (hkE₀.size ▸ (auxD a).hnsP) q.val ((auxD a).hps.symm ▸ q.isLt)) ((hauxParams a).2.1 q)
    · let acd := (auxD a).ctors c
      obtain ⟨hteleDen, hidxDen, _, _, _⟩ := hauxCtors a c
      refine ⟨rfl, rfl, rfl, fun _ => rfl, acd.hszTgt, fun f => ?_, acd.hszTele, fun f => ?_, acd.hszIdx,
        fun f => (hidxDen f).1, fun f i => ?_⟩
      · have h1 := (acd.ihs f).htgtFin
        cases htf : ((auxD a).ctors c |>.ihs f).tgtFin <;> simpa [acd, htf, ι, genIndSig, IndSig.sortIdxToSum] using h1
      · change KTele.Denotes _ _ _ _ _
          (((((I.auxSorts a).ctors c).ihTele f).mapHead
            ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here)
        rw [ctx_instSelf_here_mapHead_step]
        exact ktele_denotes_changeEnv (hkE₀.size ▸ (acd.ihs f).hnsT) (hteleDen f)
      · change KExpr.Denotes _ _ _ _
          (((((I.auxSorts a).ctors c).ihIndices f i).mapHead
            ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here)
        rw [expr_instSelf_here_mapHead_step]
        exact kexpr_denotes_changeEnv (Array.all_eq_true.mp (hkE₀.size ▸ (acd.ihs f).hnsI) i.val ((hidxDen f).1.symm ▸ i.isLt))
          ((hidxDen f).2 i)

private theorem auxCtorWF_of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    (Γp : Ctx ζ₀ ι.nlevels 0 ι.nparams)
    (Δidx : (s : Fin ι.nsorts) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s))
    (lvl : Level ι.nlevels)
    (ctors₁ ctors₂ : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → Ctor ζ₀ ι s (ι.ctors s c))
    (containerSig : Fin ι.nnested → IndSig)
    (head : ∀ a, Head ζ₀ (.inductive (containerSig a)))
    (sort : ∀ a, Fin (containerSig a).nsorts)
    (nindices_eq : ∀ a, (containerSig a).nindices (sort a) = ι.auxNindices a)
    (nctors_eq : ∀ a, (containerSig a).nctors (sort a) = ι.auxNctors a)
    (ctorArity_eq : ∀ a c,
      ((containerSig a).ctors (sort a) (c.cast (nctors_eq a).symm)).nfields = (ι.auxCtors a c).ctorNfields ∧
      ((containerSig a).ctors (sort a) (c.cast (nctors_eq a).symm)).nrecFields = (ι.auxCtors a c).ctorNrecFields)
    (levels : ∀ a, Fin (containerSig a).nlevels → Level ι.nlevels)
    (params : ∀ a, Fin (containerSig a).nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams)
    (params_noSelf : ∀ a q, (params a q).NoSelfCtorRecr)
    (auxCtors₁ auxCtors₂ : ∀ a c, AuxCtor ζ₀ ι a (ι.auxCtors a c))
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    let mkI := fun cs acs => ({
      params := Γp, indices := Δidx, level := lvl, ctors := cs,
      auxSorts := fun a' => {
        containerSig := containerSig a', head := head a', sort := sort a',
        nindices_eq := nindices_eq a', nctors_eq := nctors_eq a', ctorArity_eq := ctorArity_eq a',
        levels := levels a', params := params a', params_noSelf := params_noSelf a', ctors := acs a'
      }
    } : Inductive ζ₀ ι)
    let I₁ := mkI ctors₁ auxCtors₁
    let I₂ := mkI ctors₂ auxCtors₂
    let E₁ := E₀.snoc (.«inductive» I₁)
    let Γ₁ := I₁.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ E₁.allFieldTele .here Level.param .var (.inr a) c
    (∀ f, TeleWFNoRec E₀ I₁ (fun _ => True) Γ₁ ((auxCtors₂ a c).ihTele f)) →
    (∀ f i, DefeqNoRec E₀ I₁ (Γ₁ ++ (auxCtors₂ a c).ihTele f)
      ((auxCtors₂ a c).ihIndices f i) ((auxCtors₂ a c).ihIndices f i)
      (E₁.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩) ((auxCtors₂ a c).ihIndices f) i)) →
    (∀ f, TypeEqNoRec E₀ I₁ Γ₁
      (Γ₁.get ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
        have := ((ι.auxCtors a c).ihFieldPos f).isLt
        dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
      (Ctx.pi ((E₁.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
        Level.param (fun p => .var ⟨p.val, by omega⟩) ((auxCtors₂ a c).ihIndices f))
        ((auxCtors₂ a c).ihTele f))) →
    AuxCtorWF E₀ I₂ a c := by
  intro mkI I₁ I₂ E₁ Γ₁ hwfT hwfI htyE
  exact ⟨fun f => TeleWFNoRec.of_header_eq (I₁ := I₁) (I₂ := I₂) rfl rfl rfl (hwfT f),
    fun f i => DefeqNoRec.of_header_eq (I₁ := I₁) (I₂ := I₂) rfl rfl rfl (hwfI f i),
    fun f => TypeEqNoRec.of_header_eq (I₁ := I₁) (I₂ := I₂) rfl rfl rfl (htyE f)⟩

private theorem assembleGeneralInductive_wf {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn)
    (hΔidxWF : ∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParamsNoSelf : ∀ a q, (auxParams a q).NoSelfCtorRecr) :
    let ι := genIndSig kI hszIC_eq auxD cd
    let I_hdr1 := genIndHdr1 kI rlI hszIC_eq Γp_syn Δidx auxD cd auxParams hauxParamsNoSelf
    (∀ (a : Fin ι.nnested) (q : Fin (auxD a).ι_a.nparams),
      DefeqNoRec E₀ I_hdr1 (Γp_syn.map (.step .refl))
        (auxParams a q) (auxParams a q)
        (((E₀.snoc (.«inductive» I_hdr1)).get (.there (auxD a).η_a)).block.paramType
          (fun k => ⟦(auxD a).rls_a k⟧) (auxParams a) q)) →
    ∀ (auxCtors : (a : Fin ι.nnested) → (c : Fin (ι.auxNctors a)) → AuxCtor ζ₀ ι a (ι.auxCtors a c)),
      (∀ a c, GenAuxCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd I_hdr1 a c (auxCtors a c)) →
    ∀ (ctors : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → Ctor ζ₀ ι s (ι.ctors s c)),
      (∀ s c, GenCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd Γp_syn Δidx I_hdr1 s c (ctors s c)) →
    let I : Inductive ζ₀ ι := {
      params := Γp_syn
      indices := Δidx
      level := ⟦rlI⟧
      ctors := ctors
      auxSorts := fun a => {
        containerSig := (auxD a).ι_a
        head := (auxD a).η_a
        sort := (auxD a).s_a
        nindices_eq := (auxD a).hni.symm
        nctors_eq := (auxD a).hnc.symm
        ctorArity_eq := fun c => ⟨((auxD a).ctors c).hnf.symm, ((auxD a).ctors c).hnr.symm⟩
        levels := fun k => ⟦(auxD a).rls_a k⟧
        params := auxParams a
        params_noSelf := hauxParamsNoSelf a
        ctors := auxCtors a
      }
    }
    InductiveBlockWF E₀ I := by
  intro ι I_hdr1 hauxP_noRec1 auxCtors hauxCtors ctors hctors I
  refine ⟨hΓpWF, hΔidxWF, fun s c => ?_, fun a => ?_⟩
  · have hcb := hctors s c
    refine ⟨hcb.2.1, fun r => ?_, fun i => ?_⟩
    · obtain ⟨_, _, hrfTeleWF, _, _, hidxTy⟩ := hcb.2.2.2.2 r
      exact ⟨hrfTeleWF.mono fun _ => trivial,
        fun i => DefeqNoRec.of_header_eq (I₁ := I_hdr1) (I₂ := I) rfl rfl rfl (hidxTy i)⟩
    · have ht := hcb.2.2.2.1 i
      dsimp only [Inductive.indexType, I]
      rw [Expr.instL_param]
      exact ht
  · refine ⟨(auxD a).hrel,
      fun q => DefeqNoRec.of_header_eq (I₁ := I_hdr1) (I₂ := I) rfl rfl rfl (hauxP_noRec1 a q),
      fun c => ?_⟩
    obtain ⟨_, _, hwfT, hwfI, htyE⟩ := hauxCtors a c
    exact auxCtorWF_of_header_eq (ι := ι) Γp_syn Δidx ⟦rlI⟧ (fun _ _ => dummyCtor) ctors
      (fun a' => (auxD a').ι_a) (fun a' => (auxD a').η_a) (fun a' => (auxD a').s_a)
      (fun a' => (auxD a').hni.symm) (fun a' => (auxD a').hnc.symm)
      (fun a' c' => ⟨((auxD a').ctors c').hnf.symm, ((auxD a').ctors c').hnr.symm⟩)
      (fun a' k => ⟦(auxD a').rls_a k⟧) auxParams hauxParamsNoSelf
      (fun _ _ => dummyAuxCtor) auxCtors a c hwfT hwfI htyE

private theorem assembleGeneralInductive_final {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hrlI : FLevel.Denotes kI.level rlI)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (hΓpDen : KTele.Denotes E₀ kI.nlevels 0 kI.params.size kI.params Γp_syn)
    (hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn)
    (hΓpOk_s : E₀[Γp_syn] ⊢ ok)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s))
    (hΔidxWF : ∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (I_hdr : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParams : ∀ a : Fin kI.auxSorts.size,
      (∀ q, (auxParams a q).NoSelfCtorRecr) ∧
      (∀ q, KExpr.Denotes (E₀.snoc (.«inductive» I_hdr)) kI.nlevels kI.params.size
        ((kI.auxSorts[a.val]'a.isLt).params[q.val]'((auxD a).hps.symm ▸ q.isLt)) (auxParams a q)) ∧
      (∀ q, DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (auxParams a q) (auxParams a q)
        (((E₀.snoc (.«inductive» I_hdr)).get (.there (auxD a).η_a)).block.paramType
          (fun k => ⟦(auxD a).rls_a k⟧) (auxParams a) q))) :
    let I_hdr1 := genIndHdr1 kI rlI hszIC_eq Γp_syn Δidx auxD cd auxParams (fun a => (hauxParams a).1)
    (∀ (a : Fin (genIndSig kI hszIC_eq auxD cd).nnested)
        (q : Fin (auxD a).ι_a.nparams),
      DefeqNoRec E₀ I_hdr1 (Γp_syn.map (.step .refl))
        (auxParams a q) (auxParams a q)
        (((E₀.snoc (.«inductive» I_hdr1)).get (.there (auxD a).η_a)).block.paramType
          (fun k => ⟦(auxD a).rls_a k⟧) (auxParams a) q)) →
    ∀ (auxCtors : (a : Fin (genIndSig kI hszIC_eq auxD cd).nnested) →
        (c : Fin ((genIndSig kI hszIC_eq auxD cd).auxNctors a)) →
        AuxCtor ζ₀ (genIndSig kI hszIC_eq auxD cd) a ((genIndSig kI hszIC_eq auxD cd).auxCtors a c)),
      (∀ a c, GenAuxCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd I_hdr1 a c (auxCtors a c)) →
    ∀ (ctors : (s : Fin (genIndSig kI hszIC_eq auxD cd).nsorts) →
        (c : Fin ((genIndSig kI hszIC_eq auxD cd).nctors s)) →
        Ctor ζ₀ (genIndSig kI hszIC_eq auxD cd) s ((genIndSig kI hszIC_eq auxD cd).ctors s c)),
      (∀ s c, GenCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd Γp_syn Δidx I_hdr1 s c (ctors s c)) →
    ∃ (I : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd)),
      InductiveBlockWF E₀ I ∧
      RecBindersSmall E₀ I ∧
      KIndHeader.Denotes E₀ kI I ∧
      CtxWFR (E₀.snoc (.«inductive» I)) .noRec (I.params.map (.step .refl)) ∧
      KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI (I.map (.step .refl)) ∧
      EnvWF (E₀.snoc (.«inductive» I)) ∧
      KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  intro I_hdr1 hauxP_noRec1 auxCtors hauxCtors ctors hctors
  let ι := genIndSig kI hszIC_eq auxD cd
  let I : Inductive ζ₀ ι := {
    params := Γp_syn
    indices := Δidx
    level := ⟦rlI⟧
    ctors := ctors
    auxSorts := fun a => {
      containerSig := (auxD a).ι_a
      head := (auxD a).η_a
      sort := (auxD a).s_a
      nindices_eq := (auxD a).hni.symm
      nctors_eq := (auxD a).hnc.symm
      ctorArity_eq := fun c => ⟨((auxD a).ctors c).hnf.symm, ((auxD a).ctors c).hnr.symm⟩
      levels := fun k => ⟦(auxD a).rls_a k⟧
      params := auxParams a
      params_noSelf := (hauxParams a).1
      ctors := auxCtors a
    }
  }
  have hIWF : InductiveBlockWF E₀ I :=
    assembleGeneralInductive_wf hszIC_eq Γp_syn Δidx hΓpWF hΔidxWF auxD cd auxParams
      (fun a => (hauxParams a).1) hauxP_noRec1 auxCtors hauxCtors ctors hctors
  have hRecSmall : RecBindersSmall E₀ I := fun s c r =>
    ((hctors s c).2.2.2.2 r).2.2.1
  have hHdrI : KIndHeader.Denotes E₀ kI I :=
    ⟨rfl, hΓpDen, rfl, hΔidxDen, ⟨rlI, hrlI, rfl⟩⟩
  have hIParamsWF : CtxWFR (E₀.snoc (.«inductive» I)) .noRec (I.params.map (.step .refl)) :=
    CtxWF.toNoRec (I := I) hΓpOk_s
  have hent : EntryWF E₀ (.«inductive» I) := .«inductive» hIWF
  have hlu : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
    rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
  have hdenI := assembleGeneralInductive_denotes hkE₀ hrlI hszIC_eq Γp_syn Δidx hΓpDen hΔidxDen
    auxD cd I_hdr I_hdr1 auxParams hauxParams auxCtors hauxCtors ctors hctors
  exact ⟨I, hIWF, hRecSmall, hHdrI, hIParamsWF, hdenI, .snoc hE₀ hent,
    hkE₀.snoc (.«inductive» hlu hdenI)⟩

private theorem assembleGeneralInductive_auxCtors {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (Γp_syn : Ctx ζ₀ kI.nlevels 0 kI.params.size)
    (Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParamsNoSelf : ∀ a q, (auxParams a q).NoSelfCtorRecr) :
    let ι := genIndSig kI hszIC_eq auxD cd
    let I_hdr1 := genIndHdr1 kI rlI hszIC_eq Γp_syn Δidx auxD cd auxParams hauxParamsNoSelf
    KIndHeader.Denotes E₀ kI I_hdr1 →
    (∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]
      let aux := I_hdr1.auxSorts a'
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I_hdr1)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q))) →
    CtxWFR (E₀.snoc (.«inductive» I_hdr1)) .noRec (I_hdr1.params.map (.step .refl)) →
    (∀ (a : Fin ι.nnested) (q : Fin (I_hdr1.auxSorts a).containerSig.nparams),
      DefeqNoRec E₀ I_hdr1 (I_hdr1.params.map (.step .refl))
        ((I_hdr1.auxSorts a).params q) ((I_hdr1.auxSorts a).params q)
        (((E₀.snoc (.«inductive» I_hdr1)).get (.there (I_hdr1.auxSorts a).head)).block.paramType
          (I_hdr1.auxSorts a).levels (I_hdr1.auxSorts a).params q)) →
    ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)),
      ∃ ac : AuxCtor ζ₀ ι a (ι.auxCtors a c),
        GenAuxCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd I_hdr1 a c ac := by
  intro ι I_hdr1 hHdr1 hauxMeta1 hΓp_noRec1 hauxP_noRec1 a c
  let acd := (auxD a).ctors c
  have htgtEq : ∀ f : Fin (ι.auxCtors a c).nIhs,
      ((kI.auxSorts[a.val]'a.isLt).ctors[c.val]'c.isLt).ihTarget[f.val]'(acd.hszTgt.symm ▸ f.isLt) =
      IndSig.sortIdxToSum ((ι.auxCtors a c).ihTarget f) := fun f => by
    have h1 := (acd.ihs f).htgtFin
    cases htf : ((auxD a).ctors c |>.ihs f).tgtFin <;> simpa [acd, htf, ι, genIndSig, IndSig.sortIdxToSum] using h1
  exact checkGeneralAuxCtor_sound (I_hdr1 := I_hdr1) (a := a) (c := c)
    hE₀ hkE₀ hHdr1 rfl hauxMeta1 hΓp_noRec1 (hauxP_noRec1 a) acd.hFT
    rfl rfl acd.hszTele (fun _ => rfl) acd.hszIdx
    (fun f => by
      let ihd := acd.ihs f
      refine ⟨ihd.hnsT, ihd.hchkT, ihd.hnsI, ihd.tLs, ihd.tPs, ihd.tIdxTele, ihd.fieldTy, ihd.sortExpr,
        ?_, ihd.hchkI, ihd.hluF, ?_, ihd.hconv⟩
      · simpa [htgtEq f] using ihd.hspecI
      · simpa [htgtEq f] using ihd.hbuildS)

private theorem assembleGeneralInductive_ctors {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    {Γp_syn Γp_v : Ctx ζ₀ kI.nlevels 0 kI.params.size}
    {Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size)}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hszIC_eq : kI.indices.size = kI.ctors.size)
    (hΓpOk_s : E₀[Γp_syn] ⊢ ok) (hΓpOk_v : E₀[Γp_v] ⊢ ok)
    (hctx_p : VCtxRep E₀ Γp_v psCtx) (hcv_p : CtxConv E₀ Γp_syn Γp_v)
    (hρ_p : EnvRep E₀ Γp_v (VEnv.mk (FLevel.params kI.nlevels) psVs) RawLevel.param Subst.id)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s))
    (hΔidxWF : ∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]))
    (auxParams : (a : Fin kI.auxSorts.size) →
      Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive (genIndSig kI hszIC_eq auxD cd))) kI.nlevels kI.params.size)
    (hauxParamsNoSelf : ∀ a q, (auxParams a q).NoSelfCtorRecr) :
    let ι := genIndSig kI hszIC_eq auxD cd
    let I_hdr1 := genIndHdr1 kI rlI hszIC_eq Γp_syn Δidx auxD cd auxParams hauxParamsNoSelf
    KIndHeader.Denotes E₀ kI I_hdr1 →
    (∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]
      let aux := I_hdr1.auxSorts a'
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I_hdr1)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q))) →
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      ∃ ctor : Ctor ζ₀ ι s (ι.ctors s c),
        GenCtorSpec E₀ kE₀ ka fuel kI rlI psVs psCtx hszIC_eq auxD cd Γp_syn Δidx I_hdr1 s c ctor := by
  intro ι I_hdr1 hHdr1 hauxMeta1 s c
  exact checkGeneralCtor_sound (I_hdr1 := I_hdr1) (s := s) (c := c)
    hE₀ hkE₀ hka hHdr1 rfl hauxMeta1 hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hΔidxDen hΔidxWF rfl rfl
    (cd s c).hsc₀ (cd s c).hord (cd s c).htgt
    (fun r => by
      obtain ⟨hrfT, hnsI, htgtFin, tLs, tPs, tIdxTele, hspecI, hchkI⟩ := (cd s c).hrecs r
      have htgtEq : (((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val]'c.isLt).recursive[r.val]'r.isLt).target =
          IndSig.sortIdxToSum ((ι.ctors s c).recursiveTarget r) := by
        cases htf : (cd s c).recTargetOf r <;> simpa [htf, ι, genIndSig, IndSig.sortIdxToSum] using htgtFin
      refine ⟨rfl, htgtEq, hrfT, hnsI, tLs, tPs, tIdxTele, ?_, hchkI⟩
      simpa [htgtEq] using hspecI)

private theorem assembleGeneralInductive {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive} {rlI : RawLevel kI.nlevels}
    {psVs : List Val} {psCtx : VCtx}
    {Γp_syn Γp_v : Ctx ζ₀ kI.nlevels 0 kI.params.size}
    {Δidx : (s : Fin kI.indices.size) → Ctx ζ₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size)}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (hrlI : FLevel.Denotes kI.level rlI) (hszIC_eq : kI.indices.size = kI.ctors.size)
    (hΓpDen : KTele.Denotes E₀ kI.nlevels 0 kI.params.size kI.params Γp_syn)
    (hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn)
    (hΓpOk_s : E₀[Γp_syn] ⊢ ok) (hΓpOk_v : E₀[Γp_v] ⊢ ok)
    (hctx_p : VCtxRep E₀ Γp_v psCtx) (hcv_p : CtxConv E₀ Γp_syn Γp_v)
    (hρ_p : EnvRep E₀ Γp_v (VEnv.mk (FLevel.params kI.nlevels) psVs) RawLevel.param Subst.id)
    (hΔidxDen : ∀ s : Fin kI.indices.size,
      KTele.Denotes E₀ kI.nlevels kI.params.size (kI.params.size + kI.indices[s.val].size) kI.indices[s.val] (Δidx s))
    (hΔidxWF : ∀ s : Fin kI.indices.size, TeleWF E₀ (fun _ => True) Γp_syn (Δidx s))
    (auxD : (a : Fin kI.auxSorts.size) → AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt))
    (cd : (s : Fin kI.indices.size) → (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) →
      GenCtorCheckData E₀ kE₀ ka fuel kI psVs psCtx kI.indices[s.val]
        ((kI.ctors[s.val]'(hszIC_eq ▸ s.isLt))[c.val])) :
    ∃ (I : Inductive ζ₀ (genIndSig kI hszIC_eq auxD cd)),
      InductiveBlockWF E₀ I ∧
      RecBindersSmall E₀ I ∧
      KIndHeader.Denotes E₀ kI I ∧
      CtxWFR (E₀.snoc (.«inductive» I)) .noRec (I.params.map (.step .refl)) ∧
      KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI (I.map (.step .refl)) ∧
      EnvWF (E₀.snoc (.«inductive» I)) ∧
      KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  let ι := genIndSig kI hszIC_eq auxD cd
  let I_hdr : Inductive ζ₀ ι := {
    params := Γp_syn
    indices := Δidx
    level := ⟦rlI⟧
    ctors := fun _ _ => dummyCtor
    auxSorts := fun a => {
      containerSig := (auxD a).ι_a
      head := (auxD a).η_a
      sort := (auxD a).s_a
      nindices_eq := (auxD a).hni.symm
      nctors_eq := (auxD a).hnc.symm
      ctorArity_eq := fun c => ⟨((auxD a).ctors c).hnf.symm, ((auxD a).ctors c).hnr.symm⟩
      levels := fun k => ⟦(auxD a).rls_a k⟧
      params := fun _ => .sort .zero
      params_noSelf := fun _ => trivial
      ctors := fun _ => dummyAuxCtor
    }
  }
  have hHdr0 : KIndHeader.Denotes E₀ kI I_hdr :=
    ⟨rfl, hΓpDen, rfl, hΔidxDen, ⟨rlI, hrlI, rfl⟩⟩
  have hΓp_noRec0 : CtxWFR (E₀.snoc (.«inductive» I_hdr)) .noRec (I_hdr.params.map (.step .refl)) :=
    CtxWF.toNoRec (I := I_hdr) hΓpOk_s
  have hauxParamsBuild : ∀ a : Fin ι.nnested,
      ∃ (ps : Fin (auxD a).ι_a.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams),
        (∀ q, (ps q).NoSelfCtorRecr) ∧
        (∀ q, KExpr.Denotes (E₀.snoc (.«inductive» I_hdr)) ι.nlevels ι.nparams
          ((kI.auxSorts[a.val]'a.isLt).params[q.val]'((auxD a).hps.symm ▸ q.isLt)) (ps q)) ∧
        (∀ q, DefeqNoRec E₀ I_hdr (I_hdr.params.map (.step .refl)) (ps q) (ps q)
          (((E₀.snoc (.«inductive» I_hdr)).get (.there (auxD a).η_a)).block.paramType
            (fun k => ⟦(auxD a).rls_a k⟧) ps q)) := fun a =>
    checkGeneralAuxParams_step hE₀ hkE₀ hHdr0 hΓp_noRec0 hΓpDen
      (auxD a).hden (auxD a).hls (auxD a).hdls (auxD a).hps (auxD a).hnsP (auxD a).hchkP
  obtain ⟨auxParams, hauxParams⟩ := Classical.axiomOfChoice hauxParamsBuild
  let I_hdr1 := genIndHdr1 kI rlI hszIC_eq Γp_syn Δidx auxD cd auxParams (fun a => (hauxParams a).1)
  have hHdr1 : KIndHeader.Denotes E₀ kI I_hdr1 :=
    ⟨rfl, hΓpDen, rfl, hΔidxDen, ⟨rlI, hrlI, rfl⟩⟩
  have hΓp_noRec1 : CtxWFR (E₀.snoc (.«inductive» I_hdr1)) .noRec (I_hdr1.params.map (.step .refl)) :=
    CtxWF.toNoRec (I := I_hdr1) hΓpOk_s
  have hauxP_noRec1 : ∀ (a : Fin ι.nnested) (q : Fin (I_hdr1.auxSorts a).containerSig.nparams),
      DefeqNoRec E₀ I_hdr1 (I_hdr1.params.map (.step .refl))
        ((I_hdr1.auxSorts a).params q) ((I_hdr1.auxSorts a).params q)
        (((E₀.snoc (.«inductive» I_hdr1)).get (.there (I_hdr1.auxSorts a).head)).block.paramType
          (I_hdr1.auxSorts a).levels (I_hdr1.auxSorts a).params q) := fun a q =>
    DefeqNoRec.of_header_eq (I₁ := I_hdr) (I₂ := I_hdr1) rfl rfl rfl ((hauxParams a).2.2 q)
  have hauxMeta1 : ∀ a' : Fin ι.nnested,
      let kaux := kI.auxSorts[a'.val]
      let aux := I_hdr1.auxSorts a'
      ∃ kIa : KInductive,
        kE₀[kaux.containerPos]? = some (.«inductive» kIa) ∧
        ζ₀.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩ ∧
        KInductive.Denotes E₀ aux.head kIa (E₀.get aux.head).block ∧
        kaux.sort = aux.sort.val ∧
        (∃ hls : kaux.levels.size = aux.containerSig.nlevels,
          ∀ k : Fin aux.containerSig.nlevels, ∃ rl : RawLevel ι.nlevels,
            FLevel.Denotes (kaux.levels[k.val]'(hls.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k) ∧
        (∃ hps : kaux.params.size = aux.containerSig.nparams,
          ∀ q : Fin aux.containerSig.nparams,
            KExpr.Denotes (E₀.snoc (.«inductive» I_hdr1)) ι.nlevels ι.nparams
              (kaux.params[q.val]'(hps.symm ▸ q.isLt)) (aux.params q)) := fun a' =>
    ⟨(auxD a').kIa, (auxD a').hpos, (auxD a').hlu, (auxD a').hden, (auxD a').hsort,
      ⟨(auxD a').hls, fun k => ⟨(auxD a').rls_a k, (auxD a').hdls k, rfl⟩⟩,
      ⟨(auxD a').hps, fun q => kexpr_denotes_changeEnv
        (hkE₀.size ▸ Array.all_eq_true.mp (auxD a').hnsP q.val ((auxD a').hps.symm ▸ q.isLt))
        ((hauxParams a').2.1 q)⟩⟩
  have hauxCtorsBuild := assembleGeneralInductive_auxCtors hE₀ hkE₀ hszIC_eq Γp_syn Δidx auxD cd
    auxParams (fun a => (hauxParams a).1) hHdr1 hauxMeta1 hΓp_noRec1 hauxP_noRec1
  obtain ⟨auxCtors, hauxCtors⟩ := Classical.axiomOfChoice fun a => Classical.axiomOfChoice (hauxCtorsBuild a)
  have hctorBuild := assembleGeneralInductive_ctors hE₀ hkE₀ hka hszIC_eq hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p
    hΔidxDen hΔidxWF auxD cd auxParams (fun a => (hauxParams a).1) hHdr1 hauxMeta1
  obtain ⟨ctors, hctors⟩ := Classical.axiomOfChoice fun s => Classical.axiomOfChoice (hctorBuild s)
  exact assembleGeneralInductive_final hE₀ hkE₀ hrlI hszIC_eq Γp_syn Δidx hΓpDen hΓpWF hΓpOk_s
    hΔidxDen hΔidxWF auxD cd I_hdr auxParams hauxParams hauxP_noRec1 auxCtors hauxCtors ctors hctors

-- Large dependent assembly of primary + auxiliary sorts with memoised store threading
/-- Soundness of `checkGeneralInductive` (full `(M1)`–`(M8)` including nested inductives),
also exporting `RecBindersSmall` for every primary recursive binder telescope. -/
theorem checkGeneralInductive_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {kE₀ : KEnv} {ka : KAccel}
    {fuel : Nat} {kI : KInductive}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hka : ka.Valid E₀)
    (h : checkGeneralInductive fuel kE₀ kI ka = true) :
    ∃ (ι : IndSig) (I : Inductive ζ₀ ι),
      InductiveBlockWF E₀ I ∧
      RecBindersSmall E₀ I ∧
      KIndHeader.Denotes E₀ kI I ∧
      CtxWFR (E₀.snoc (.«inductive» I)) .noRec (I.params.map (.step .refl)) ∧
      KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI (I.map (.step .refl)) ∧
      EnvWF (E₀.snoc (.«inductive» I)) ∧
      KEnv.Denotes (kE₀.push (.«inductive» kI)) (E₀.snoc (.«inductive» I)) := by
  unfold checkGeneralInductive checkGeneralInductiveRes at h
  obtain ⟨⟨⟨⟩, st_final⟩, h⟩ := except_map_isOk_eq_true h
  obtain ⟨hlv, h⟩ := storeM_guard_bind_eq_some h
  obtain ⟨rlI, hrlI⟩ := checkLevelValid_sound hlv
  obtain ⟨hszIC, h⟩ := storeM_guard_bind_eq_some h
  have hszIC_eq : kI.indices.size = kI.ctors.size := beq_iff_eq.mp hszIC
  dsimp only at h
  obtain ⟨⟨psVs, psCtx⟩, st1, hps, h⟩ := storeM_bind_eq_some h
  obtain ⟨hst1, Γp_syn, Γp_v, hΓpDen, hΓpWF0, hΓpOk_s, hΓpOk_v, hctx_p, hcv_p, hρ_p⟩ :=
    checkKTeleTypesM_zero_sound hE₀ hkE₀ hka (StoreInv.empty E₀ kI.nlevels) hps
  have hΓpWF : TeleWF E₀ (fun _ => True) .nil Γp_syn := hΓpWF0.mono fun _ => trivial
  obtain ⟨_, st2, hidxAllM, h⟩ := storeM_bind_eq_some h
  obtain ⟨hst2, Δidx, hΔidxDen, hΔidxWF⟩ :=
    unpackIndIndices_check hE₀ hkE₀ hka hst1 hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hidxAllM
  obtain ⟨_, hauxAllM, h⟩ := storeM_ofOption_bind_eq_some h
  have hctorData := unpackGeneralCtors_check hE₀ hkE₀ hka hszIC_eq hst2 h
  have hauxAll := allM_eq_some hauxAllM
  let auxD (a : Fin kI.auxSorts.size) : AuxSortCheckData E₀ kE₀ fuel kI rlI (kI.auxSorts[a.val]'a.isLt) :=
    Classical.choice (by
      have ha := hauxAll a.val a.isLt
      rw [Array.getElem?_eq_getElem a.isLt, option_bind_some_m] at ha
      exact unpackAuxSort_check hkE₀ hrlI ha)
  let cd (s : Fin kI.indices.size) (c : Fin (kI.ctors[s.val]'(hszIC_eq ▸ s.isLt)).size) :=
    Classical.choice (hctorData s c)
  obtain ⟨I, hI⟩ := assembleGeneralInductive hE₀ hkE₀ hka hrlI hszIC_eq
    hΓpDen hΓpWF hΓpOk_s hΓpOk_v hctx_p hcv_p hρ_p hΔidxDen hΔidxWF auxD cd
  exact ⟨genIndSig kI hszIC_eq auxD cd, I, hI⟩

/-- Exact structural correspondence between a submitted `KDecl` and the `KEntry` appended
to the kernel environment by `checkDecl`. -/
def KDecl.MatchesEntry : KDecl → KEntry → Prop
  | .«axiom» nlevels ty, .«axiom» nl t => nl = nlevels ∧ t = ty
  | .«def» nlevels ty val _, .«def» nl t v _ => nl = nlevels ∧ t = ty ∧ v = val
  | .«theorem» nlevels ty _, .«theorem» nl t => nl = nlevels ∧ t = ty
  | .«opaque» nlevels ty _, .«opaque» nl t => nl = nlevels ∧ t = ty
  | .«inductive» kI, .«inductive» kI' => kI' = kI
  | .quot eqPos, .quot ep qr => ep = eqPos ∧ qr = .legacy
  | _, _ => False

/-- Predicate recognizing an `.axiom` declaration in the positional checker's input stream. -/
def KDecl.isAxiom : KDecl → Bool
  | .«axiom» _ _ => true
  | _ => false

/-! ### Stage 2/3/6 Headline Soundness and Consistency Theorems -/

end Metalean.Checker.Value
