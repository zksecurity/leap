/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.NoRec
import Metalean.Checker.Value.HeadType
import Metalean.Typing.Map
import Metalean.Typing.TypeEq
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Env
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Lifting `Defeq` / `TeleWF` from `E₀` into `DefeqNoRec E₀ I` -/

theorem Defeq.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} {e₁ e₂ t : Expr ζ₀ ℓ n}
    (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I (Γ.map (.step .refl)) (e₁.map (.step .refl)) (e₂.map (.step .refl)) (t.map (.step .refl)) :=
  DefeqR.map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    (K₁ := .all) (K₂ := .noRec) (fun _ _ _ => trivial) h

theorem TeleWF.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ₀ ℓ 0 a} {Δ : Ctx ζ₀ ℓ a b}
    (h : TeleWF E₀ P Γ Δ) :
    TeleWFNoRec E₀ I P (Γ.map (.step .refl)) (Δ.map (.step .refl)) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    refine .snoc ih ⟨u, hPu, ?_⟩
    simpa [Ctx.map_append] using Defeq.toNoRec (I := I) hty

theorem CtxWF.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} (h : E₀[Γ] ⊢ ok) :
    CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ.map (.step .refl)) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih ⟨u, Defeq.toNoRec (I := I) hty⟩

theorem CtxWFR.get_typed {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : CtxWFR E K Γ) (v : Var n) :
    ∃ u : Level ℓ, E[Γ] ⊢[K] Γ.get v : .sort u := by
  induction hΓ with
  | nil => exact v.elim0
  | @snoc m Γ t hΓ ht ih =>
    cases v using Fin.lastCases with
    | last =>
      obtain ⟨u, hty⟩ := ht
      exact ⟨u, by simpa [Ctx.get_last, Expr.wk] using hty.wk t⟩
    | cast w =>
      obtain ⟨u, hty⟩ := ih w
      have hne : w.val ≠ m := Nat.ne_of_lt w.isLt
      exact ⟨u, by simpa [Ctx.get, Fin.val_castSucc, hne, Expr.wk] using hty.wk t⟩

theorem KTele.Denotes.snoc {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} {e : KExpr} {t : Expr ζ ℓ b}
    (hΔ : KTele.Denotes E ℓ a b kt Δ) (ht : KExpr.Denotes E ℓ b e t) :
    KTele.Denotes E ℓ a (b + 1) (kt.push e) (Δ.snoc t) where
  size := by have := Δ.le; have := hΔ.size; simp; omega
  entries j hj := by
    have hle := Δ.le
    by_cases hlt : j < b - a
    · have hget : (kt.push e)[j]'(by have := hΔ.size; simp; omega) = kt[j]'(by have := hΔ.size; omega) :=
        Array.getElem_push_lt (by have := hΔ.size; omega)
      rw [hget, Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact hΔ.entries j hlt
    · have hjeq : j = b - a := by omega
      subst hjeq
      have hget : (kt.push e)[b - a]'(by have := hΔ.size; simp; omega) = e := by
        simpa [hΔ.size] using Array.getElem_push_eq (xs := kt) (x := e)
      rw [hget]
      have hcast : ∀ {m : Nat} (hm : m = b) (h1 : a ≤ m) (h2 : m < b + 1),
          KExpr.Denotes E ℓ b e t → KExpr.Denotes E ℓ m e ((Δ.snoc t).entry h1 h2) := by
        intro m hm h1 h2 h; subst hm; rw [Ctx.entry_snoc_self]; exact h
      exact hcast (by omega) _ _ ht

/-! ### Non-inductive `noProj` lemmas for `NoRec` -/

private theorem guard_bind_some {α : Type _} {p : Prop} [Decidable p] {f : Unit → Option α} {x : α}
    (h : ((guard p : Option Unit).bind f) = some x) : p ∧ f () = some x := by
  by_cases hp : p
  · simp [hp, guard] at h; exact ⟨hp, h⟩
  · simp [hp, guard] at h

theorem noRecInferWhnf_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat} {reduce : Bool}
    {ctx : Array KExpr} {e w ty : KExpr}
    (h : noRecInferWhnf kE₀ kI ℓ fuel reduce ctx e = some (w, ty)) :
    e.noProj = true ∧ w.noProj = true ∧ ty.noProj = true := by
  cases fuel with
  | zero => simp [noRecInferWhnf] at h
  | succ fuel =>
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨he, h⟩ := guard_bind_some h
    obtain ⟨⟨w', ty'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hwty, h⟩ := guard_bind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true] at hwty
    exact ⟨he, hwty.1, hwty.2⟩

theorem noRecWhnfAt_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {e ty w : KExpr}
    (h : noRecWhnfAt kE₀ kI ℓ fuel ctx e ty = some w) :
    e.noProj = true ∧ ty.noProj = true ∧ w.noProj = true := by
  cases fuel with
  | zero => simp [noRecWhnfAt] at h
  | succ fuel =>
    simp only [noRecWhnfAt, Bind.bind] at h
    obtain ⟨hety, h⟩ := guard_bind_some h
    obtain ⟨⟨w', ty'⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := guard_bind_some h
    simp only [pure, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hety
    exact ⟨hety.1, hety.2, (noRecInferWhnf_noProj hi).2.1⟩

theorem noRecWhnfType_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {t w : KExpr} {fl : FLevel}
    (h : noRecWhnfType kE₀ kI ℓ fuel ctx t = some (w, fl)) :
    t.noProj = true ∧ w.noProj = true := by
  cases fuel with
  | zero => simp [noRecWhnfType] at h
  | succ fuel =>
    simp only [noRecWhnfType, Bind.bind] at h
    obtain ⟨ht, h⟩ := guard_bind_some h
    obtain ⟨⟨w', ty'⟩, hi, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hw' := (noRecInferWhnf_noProj hi).2.1
    cases ty' with
    | sort u =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, _⟩ := hrest
      exact ⟨ht, hw'⟩
    | _ =>
      obtain ⟨⟨wty, _⟩, _, hrest2⟩ := Option.bind_eq_some_iff.mp hrest
      cases wty with
      | sort u =>
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrest2
        obtain ⟨rfl, _⟩ := hrest2
        exact ⟨ht, hw'⟩
      | _ => cases hrest2

theorem noRecCheck_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {e ty : KExpr}
    (h : noRecCheck kE₀ kI ℓ fuel ctx e ty = true) :
    e.noProj = true ∧ ty.noProj = true := by
  cases fuel with
  | zero => simp [noRecCheck] at h
  | succ fuel =>
    simp only [noRecCheck, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2⟩

theorem noRecConvAt_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {e₁ e₂ ty : KExpr}
    (h : noRecConvAt kE₀ kI ℓ fuel ctx e₁ e₂ ty = true) :
    e₁.noProj = true ∧ e₂.noProj = true ∧ ty.noProj = true := by
  cases fuel with
  | zero => simp [noRecConvAt] at h
  | succ fuel =>
    simp only [noRecConvAt, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem noRecConvType_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {t₁ t₂ : KExpr}
    (h : noRecConvType kE₀ kI ℓ fuel ctx t₁ t₂ = true) :
    t₁.noProj = true ∧ t₂.noProj = true := by
  cases fuel with
  | zero => simp [noRecConvType] at h
  | succ fuel =>
    simp only [noRecConvType, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2⟩

theorem noRecCheckTeleArgs_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {fls : Array FLevel} {prefixArgs tele args : Array KExpr}
    (h : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args = true)
    (i : Nat) (hi : i < args.size) :
    args[i].noProj = true := by
  cases fuel with
  | zero => simp [noRecCheckTeleArgs] at h
  | succ fuel =>
    simp only [noRecCheckTeleArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    have hiT : i < tele.size := h.1 ▸ hi
    have hstep := h.2 i hiT
    simp only [hiT, ↓reduceDIte, Array.getElem?_eq_getElem hi, Option.getD_some] at hstep
    exact (noRecCheck_noProj hstep).1

theorem noRecConvTeleArgs_noProj {kE₀ : KEnv} {kI : KInductive} {ℓ fuel : Nat}
    {ctx : Array KExpr} {fls : Array FLevel} {prefixArgs tele args₁ args₂ : Array KExpr}
    (h : noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args₁ args₂ = true)
    (i : Nat) (hi₁ : i < args₁.size) (hi₂ : i < args₂.size) :
    args₁[i].noProj = true ∧ args₂[i].noProj = true := by
  cases fuel with
  | zero => simp [noRecConvTeleArgs] at h
  | succ fuel =>
    simp only [noRecConvTeleArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    have hiT : i < tele.size := h.1.1 ▸ hi₁
    have hstep := h.2 i hiT
    simp only [hiT, ↓reduceDIte, Array.getElem?_eq_getElem hi₁, Array.getElem?_eq_getElem hi₂,
      Option.getD_some] at hstep
    have hnp := noRecConvAt_noProj hstep
    exact ⟨hnp.1, hnp.2.1⟩

private theorem noProj_ind_param {p s : Nat} {ls : Array FLevel} {ps is : Array KExpr}
    (h : (KExpr.ind p s ls ps is).noProj = true) (i : Nat) (hi : i < ps.size) :
    ps[i].noProj = true := by
  simp only [KExpr.noProj, Bool.and_eq_true] at h
  have ha := Array.all_eq_true.mp h.1 i (by simp [hi])
  simpa using ha

private theorem noProj_ind_index {p s : Nat} {ls : Array FLevel} {ps is : Array KExpr}
    (h : (KExpr.ind p s ls ps is).noProj = true) (i : Nat) (hi : i < is.size) :
    is[i].noProj = true := by
  simp only [KExpr.noProj, Bool.and_eq_true] at h
  have ha := Array.all_eq_true.mp h.2 i (by simp [hi])
  simpa using ha

private theorem noProj_ctor_param {p s c : Nat} {ls : Array FLevel} {ps fds rs : Array KExpr}
    (h : (KExpr.ctor p s c ls ps fds rs).noProj = true) (i : Nat) (hi : i < ps.size) :
    ps[i].noProj = true := by
  simp only [KExpr.noProj, Bool.and_eq_true] at h
  have ha := Array.all_eq_true.mp h.1.1 i (by simp [hi])
  simpa using ha

/-! ### Mutual soundness invariant for the `NoRec` family-only checker -/

private structure NoRecSound {ζ₀ : Sigs} {ι : IndSig} (kE₀ : KEnv) (kI : KInductive)
    (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (ℓ fuel : Nat) : Prop where
  inferWhnf :
    ∀ {n : Nat} {reduce : Bool} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e w ty : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecInferWhnf kE₀ kI ℓ fuel reduce ctx e = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u)
  whnfAt :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty w : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecWhnfAt kE₀ kI ℓ fuel ctx e ty = some w →
      ∃ (e' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        DefeqNoRec E₀ I Γ e' w' T'
  whnfType :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t w : KExpr} {fl : FLevel},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecWhnfType kE₀ kI ℓ fuel ctx t = some (w, fl) →
      ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        FLevel.Denotes fl rl ∧
        DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧)
  check :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecCheck kE₀ kI ℓ fuel ctx e ty = true →
      ∃ (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        DefeqNoRec E₀ I Γ e' e' T'
  convAt :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e₁ e₂ ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecConvAt kE₀ kI ℓ fuel ctx e₁ e₂ ty = true →
      ∃ (e₁' e₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₁ e₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₂ e₂' ∧
        DefeqNoRec E₀ I Γ e₁' e₂' T'
  convType :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t₁ t₂ : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecConvType kE₀ kI ℓ fuel ctx t₁ t₂ = true →
      ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
        TypeEqNoRec E₀ I Γ t₁' t₂'
  checkTeleArgs :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args = true →
      ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)})))
  convTeleArgs :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args₁ args₂ : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args₁ args₂ = true →
      ∃ (hsz₁ : args₁.size = m) (hsz₂ : args₂.size = m)
        (args₁' args₂' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₁[i.val]'(hsz₁.symm ▸ i.isLt)) (args₁' i)) ∧
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₂[i.val]'(hsz₂.symm ▸ i.isLt)) (args₂' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args₁' i) (args₂' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args₁' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)})))

private theorem noRecSound_zero {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat} :
    NoRecSound kE₀ kI E₀ I ℓ 0 where
  inferWhnf _ _ h := by simp [noRecInferWhnf] at h
  whnfAt _ _ _ h := by simp [noRecWhnfAt] at h
  whnfType _ _ h := by simp [noRecWhnfType] at h
  check _ _ _ h := by simp [noRecCheck] at h
  convAt _ _ _ h := by simp [noRecConvAt] at h
  convType _ _ h := by simp [noRecConvType] at h
  checkTeleArgs _ _ _ _ _ _ _ h := by simp [noRecCheckTeleArgs] at h
  convTeleArgs _ _ _ _ _ _ _ h := by simp [noRecConvTeleArgs] at h

theorem ctx_entry_eq_proj' {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (i : Fin k) :
    Δ.entry (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a) = Δ.proj i := by
  induction i using Fin.lastInduction with
  | last => cases Δ with | snoc _ _ => simp [Ctx.entry_snoc_self, Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc _ _ =>
      simp [Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left f.isLt a), Ctx.proj_castSucc, ih]

private theorem KTele.Denotes.castZero {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ 0 m}
    (h : KTele.Denotes E ℓ 0 m kt Δ) :
    KTele.Denotes E ℓ 0 (0 + m) kt (Δ.castEnd (Nat.zero_add m).symm) := by
  have hgen : ∀ {b : Nat} (hb : m = b), KTele.Denotes E ℓ 0 m kt Δ → KTele.Denotes E ℓ 0 b kt (Δ.castEnd hb) := by
    intro b hb h; subst hb; exact h
  exact hgen (Nat.zero_add m).symm h

private theorem proj_castZero_subst_append_elim0 {ζ : Sigs} {ℓ₀ ℓ m n : Nat}
    (Δ : Ctx ζ ℓ₀ 0 m) (ls : Fin ℓ₀ → Level ℓ) (ps : Fin m → Expr ζ ℓ n) (p : Fin m) :
    Expr.subst (Fin.append Fin.elim0 fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
      ((Ctx.proj p (Δ.castEnd (Nat.zero_add m).symm)){ls}) =
    Expr.subst (fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
      ((Δ.entry (Nat.zero_le p.val) p.isLt){ls}) := by
  rw [← ctx_entry_eq_proj' (Δ.castEnd (Nat.zero_add m).symm) p]
  have hcast : ∀ {b : Nat} (hb : m = b) (a : Nat) (ha : a = p.val) (h1 : 0 ≤ a) (h2 : a < b)
      (σ : Fin a → Expr ζ ℓ n),
      (∀ v : Fin a, σ v = ps ⟨v.val, by omega⟩) →
      Expr.subst σ ((Ctx.entry (Δ.castEnd hb) h1 h2){ls}) =
        Expr.subst (fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
          ((Δ.entry (Nat.zero_le p.val) p.isLt){ls}) := by
    intro b hb a ha h1 h2 σ hσ; subst hb; subst ha
    congr 1; funext v; exact hσ v
  exact hcast (Nat.zero_add m).symm (0 + p.val) (Nat.zero_add p.val) _ _ _ fun v => by
    cases v using Fin.addCases with
    | left u => exact u.elim0
    | right u => simp only [Fin.append_right, Fin.val_natAdd, Nat.zero_add]; rfl

private theorem KExpr.lift0_closed_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {e : KExpr} {e' : Expr ζ ℓ 0} (he : KExpr.Denotes E ℓ 0 e e') :
    KExpr.Denotes E ℓ n (e.lift 0 n) e'.wkClosed := by
  have h1 := KExpr.lift0_denotes (d := n) he
  rw [Expr.wkN_eq_rename] at h1
  have hwkEq : ∀ m : Nat, (e'.wkClosed : Expr ζ ℓ m) = e'.rename (fun v => v.elim0) := by
    intro m
    induction m with
    | zero =>
      change e' = e'.rename (fun v => v.elim0)
      rw [show (fun v : Var 0 => (v.elim0 : Var 0)) = Ren.id from funext fun v => v.elim0, Expr.rename_id]
    | succ m ih =>
      change (e'.wkClosed : Expr ζ ℓ m).wk = _
      rw [ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact v.elim0
  have hgen : ∀ {k : Nat} (hk : 0 + n = k),
      KExpr.Denotes E ℓ k (e.lift 0 n) e'.wkClosed := by
    intro k hk; subst hk
    rw [hwkEq]
    have hren : (fun v : Var 0 => (v.elim0 : Var (0 + n))) = Ren.wkN n := funext fun v => v.elim0
    rw [hren]; exact h1
  exact hgen (Nat.zero_add n)

private theorem snoc_get_there_step {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {sig : Sig} (η : Head ζ₀ sig) :
    (E₀.snoc (.inductive I)).get (.there η) = (E₀.get η).map (.step .refl) :=
  Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl) η

private theorem snoc_constType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kind : ConstKind} {nlevels : Nat} (η : Head ζ₀ (.const kind nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η)).constType = (E₀.get η).constType.map (.step .refl) := by
  rw [snoc_get_there_step η]
  cases E₀.get η <;> rfl

private theorem snoc_defValue_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nlevels : Nat} (η : Head ζ₀ (.const .def nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η)).defValue = (E₀.get η).defValue.map (.step .refl) := by
  rw [snoc_get_there_step η]
  cases E₀.get η; rfl

private theorem noRecCheckTeleArgs_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecCheckTeleArgs kE₀ kI ℓ (fuel + 1) ctx fls prefixArgs tele args = true →
      ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
  intro n ℓ₀ a m ctx Γ fls rls prefixArgs tele args σ₀ Δ hΓ hctx hls hdls hpre hdpre htele hchk
  simp only [noRecCheckTeleArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨hsz, hall⟩ := hchk
  have htSz : tele.size = m := by have := htele.size; omega
  have hargsSz : args.size = m := hsz.trans htSz
  have haux : ∀ k (hk : k ≤ m),
      ∃ args' : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n,
        (∀ i : Fin k, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(by omega)) (args' i)) ∧
        (∀ i : Fin k,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' ⟨prev.val, by omega⟩)
              ((Δ.proj ⟨i.val, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ihk =>
      intro hk
      obtain ⟨prev', hdprev, htyprev⟩ := ihk (by omega)
      have hk_lt : k < tele.size := by omega
      have hstep := hall k hk_lt
      simp only [hk_lt, ↓reduceDIte] at hstep
      have harg_get : (args[k]?.getD default) = args[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < args.size by omega)]
      rw [harg_get] at hstep
      have hcatSz : (prefixArgs ++ args.extract 0 k).size = a + k := by
        simp [hpre, Array.size_extract]; omega
      have hcatDen : ∀ v : Fin (a + k),
          KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
            ((prefixArgs ++ args.extract 0 k)[v.val]'(hcatSz.symm ▸ v.isLt))
            (Fin.append σ₀ prev' v) := by
        intro v
        cases v using Fin.addCases with
        | left p =>
          have hlt : p.val < prefixArgs.size := by omega
          simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left hlt]
          exact hdpre p
        | right q =>
          have hge : prefixArgs.size ≤ a + q.val := by omega
          simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
          have hidx : 0 + (a + q.val - prefixArgs.size) = q.val := by omega
          simpa [hidx] using hdprev q
      have hentDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ₀ (a + k) (tele[k]'hk_lt)
          (Δ.proj ⟨k, by omega⟩) := by
        rw [← ctx_entry_eq_proj' Δ ⟨k, by omega⟩]
        exact htele.entries k (by omega)
      have hexpDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
          (instTeleEntry fls prefixArgs args tele k hk_lt)
          (Expr.subst (Fin.append σ₀ prev') ((Δ.proj ⟨k, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)})) := by
        unfold instTeleEntry
        exact KExpr.instSubst0_denotes hls hdls hcatSz hcatDen hentDen
      obtain ⟨ek, hdek, htyk⟩ := ih.check hΓ hctx hexpDen hstep
      let next' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        fun i => if h : i.val < k then prev' ⟨i.val, h⟩ else ek
      refine ⟨next', ?_, ?_⟩
      · intro i
        dsimp only [next']
        split
        · rename_i hlt; exact hdprev ⟨i.val, hlt⟩
        · rename_i hge
          have heq : i.val = k := by omega
          simpa [heq] using hdek
      · intro i
        dsimp only [next']
        split
        · rename_i hlt
          have hfn : (fun prev : Fin i.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
              (fun prev : Fin i.val => prev' ⟨prev.val, by omega⟩) := by
            funext prev; simp [show prev.val < k by omega]
          simpa [hfn] using htyprev ⟨i.val, hlt⟩
        · rename_i hge
          rcases i with ⟨iv, hiv⟩
          have heq : iv = k := by simp only at hge; omega
          subst heq
          have hfn' : (fun prev : Fin iv => if h : prev.val < iv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
            funext fun prev => by simp [prev.isLt]
          simpa [hfn'] using htyk
  obtain ⟨args', hd, hty⟩ := haux m le_rfl
  exact ⟨hargsSz, args', hd, hty⟩

private theorem noRecWhnfAt_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty w : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecWhnfAt kE₀ kI ℓ (fuel + 1) ctx e ty = some w →
      ∃ (e' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        DefeqNoRec E₀ I Γ e' w' T' := by
  intro n ctx Γ e ty w T' hΓ hctx hT h
  simp only [noRecWhnfAt, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel true ctx e with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨w', ty'⟩
    rw [hi, Option.bind_some] at h
    by_cases hc : noRecConvType kE₀ kI ℓ fuel ctx ty' ty = true
    · simp only [hc, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
      subst h
      obtain ⟨e', w'', Ty', _, hde, hdw, hdTy, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
      obtain ⟨Ty'₂, T'₂, hdTy₂, hT₂, hconv⟩ := ih.convType hΓ hctx hc
      obtain rfl := hdTy.unique_of_noProj (noRecConvType_noProj hc).1 hdTy₂
      obtain rfl := hT.unique_of_noProj (noRecConvType_noProj hc).2 hT₂
      exact ⟨e', w'', hde, hdw, hconv.conv hdef⟩
    · simp only [Bool.not_eq_true] at hc; simp [hc, guard] at h

private theorem noRecWhnfType_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t w : KExpr} {fl : FLevel},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecWhnfType kE₀ kI ℓ (fuel + 1) ctx t = some (w, fl) →
      ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        FLevel.Denotes fl rl ∧
        DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧) := by
  intro n ctx Γ t w fl hΓ hctx h
  simp only [noRecWhnfType, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel true ctx t with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨w₀, ty⟩
    rw [hi, Option.bind_some] at h
    obtain ⟨t', w', T', _, hdt, hdw, hdT, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
    cases ty with
    | sort u =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hdT with | sort hru => exact ⟨t', w', _, hdt, hdw, hru, hdef⟩
    | _ =>
      cases hwt : noRecWhnfType kE₀ kI ℓ fuel ctx _ with
      | none => rw [hwt] at h; cases h
      | some q =>
        rcases q with ⟨wty, _⟩
        rw [hwt, Option.bind_some] at h
        cases wty with
        | sort u =>
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨T'₂, wty', _, hdT₂, hdwty, _, hdefT⟩ := ih.whnfType hΓ hctx hwt
          obtain rfl := hdT.unique_of_noProj (noRecWhnfType_noProj hwt).1 hdT₂
          cases hdwty with | sort hru =>
          exact ⟨t', w', _, hdt, hdw, hru, (TypeEqR.ofDefEq hdefT).conv hdef⟩
        | _ => cases h

private theorem noRecCheck_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecCheck kE₀ kI ℓ (fuel + 1) ctx e ty = true →
      ∃ (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        DefeqNoRec E₀ I Γ e' e' T' := by
  intro n ctx Γ e ty T' hΓ hctx hT h
  simp only [noRecCheck, Bool.and_eq_true] at h
  obtain ⟨⟨_, _⟩, h⟩ := h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel false ctx e with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨_, ty'⟩
    rw [hi] at h
    obtain ⟨e', _, Ty', _, hde, _, hdTy, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
    obtain ⟨Ty'₂, T'₂, hdTy₂, hT₂, hconv⟩ := ih.convType hΓ hctx h
    obtain rfl := hdTy.unique_of_noProj (noRecConvType_noProj h).1 hdTy₂
    obtain rfl := hT.unique_of_noProj (noRecConvType_noProj h).2 hT₂
    exact ⟨e', hde, hconv.conv hdef.left⟩

private theorem noRecConvTeleArgs_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args₁ args₂ : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecConvTeleArgs kE₀ kI ℓ (fuel + 1) ctx fls prefixArgs tele args₁ args₂ = true →
      ∃ (hsz₁ : args₁.size = m) (hsz₂ : args₂.size = m)
        (args₁' args₂' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₁[i.val]'(hsz₁.symm ▸ i.isLt)) (args₁' i)) ∧
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₂[i.val]'(hsz₂.symm ▸ i.isLt)) (args₂' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args₁' i) (args₂' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args₁' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
  intro n ℓ₀ a m ctx Γ fls rls prefixArgs tele args₁ args₂ σ₀ Δ hΓ hctx hls hdls hpre hdpre htele hchk
  simp only [noRecConvTeleArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨hsz₁, hsz₂⟩, hall⟩ := hchk
  have htSz : tele.size = m := by have := htele.size; omega
  have ha₁Sz : args₁.size = m := hsz₁.trans htSz
  have ha₂Sz : args₂.size = m := hsz₂.trans htSz
  have haux : ∀ k (hk : k ≤ m),
      ∃ args₁' args₂' : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n,
        (∀ i : Fin k, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₁[i.val]'(by omega)) (args₁' i)) ∧
        (∀ i : Fin k, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₂[i.val]'(by omega)) (args₂' i)) ∧
        (∀ i : Fin k,
          DefeqNoRec E₀ I Γ (args₁' i) (args₂' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args₁' ⟨prev.val, by omega⟩)
              ((Δ.proj ⟨i.val, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ihk =>
      intro hk
      obtain ⟨prev₁', prev₂', hd₁, hd₂, htyprev⟩ := ihk (by omega)
      have hk_lt : k < tele.size := by omega
      have hstep := hall k hk_lt
      simp only [hk_lt, ↓reduceDIte] at hstep
      have harg₁_get : (args₁[k]?.getD default) = args₁[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < args₁.size by omega)]
      have harg₂_get : (args₂[k]?.getD default) = args₂[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < args₂.size by omega)]
      rw [harg₁_get, harg₂_get] at hstep
      have hcatSz : (prefixArgs ++ args₁.extract 0 k).size = a + k := by
        simp [hpre, Array.size_extract]; omega
      have hcatDen : ∀ v : Fin (a + k),
          KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
            ((prefixArgs ++ args₁.extract 0 k)[v.val]'(hcatSz.symm ▸ v.isLt))
            (Fin.append σ₀ prev₁' v) := by
        intro v
        cases v using Fin.addCases with
        | left p =>
          simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < prefixArgs.size by omega)]
          exact hdpre p
        | right q =>
          have hge : prefixArgs.size ≤ a + q.val := by omega
          simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
          simpa [show 0 + (a + q.val - prefixArgs.size) = q.val by omega] using hd₁ q
      have hentDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ₀ (a + k) (tele[k]'hk_lt)
          (Δ.proj ⟨k, by omega⟩) := by
        rw [← ctx_entry_eq_proj' Δ ⟨k, by omega⟩]
        exact htele.entries k (by omega)
      have hexpDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
          (instTeleEntry fls prefixArgs args₁ tele k hk_lt)
          (Expr.subst (Fin.append σ₀ prev₁') ((Δ.proj ⟨k, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)})) :=
        KExpr.instSubst0_denotes hls hdls hcatSz hcatDen hentDen
      obtain ⟨e₁k, e₂k, hde₁k, hde₂k, htyk⟩ := ih.convAt hΓ hctx hexpDen hstep
      let next₁' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        fun i => if h : i.val < k then prev₁' ⟨i.val, h⟩ else e₁k
      let next₂' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        fun i => if h : i.val < k then prev₂' ⟨i.val, h⟩ else e₂k
      refine ⟨next₁', next₂', ?_, ?_, ?_⟩
      · intro i; dsimp only [next₁']; split
        · rename_i hlt; exact hd₁ ⟨i.val, hlt⟩
        · rename_i hge; simpa [show i.val = k by omega] using hde₁k
      · intro i; dsimp only [next₂']; split
        · rename_i hlt; exact hd₂ ⟨i.val, hlt⟩
        · rename_i hge; simpa [show i.val = k by omega] using hde₂k
      · intro i; dsimp only [next₁', next₂']; split
        · rename_i hlt
          have hfn : (fun prev : Fin i.val => if h : prev.val < k then prev₁' ⟨prev.val, h⟩ else e₁k) =
              (fun prev : Fin i.val => prev₁' ⟨prev.val, by omega⟩) :=
            funext fun prev => by simp [show prev.val < k by omega]
          simpa [hfn] using htyprev ⟨i.val, hlt⟩
        · rename_i hge
          rcases i with ⟨iv, hiv⟩
          have heq : iv = k := by simp only at hge; omega
          subst heq
          have hfn' : (fun prev : Fin iv => if h : prev.val < iv then prev₁' ⟨prev.val, h⟩ else e₁k) = prev₁' :=
            funext fun prev => by simp [prev.isLt]
          simpa [hfn'] using htyk
  obtain ⟨args₁', args₂', hd₁, hd₂, hty⟩ := haux m le_rfl
  exact ⟨ha₁Sz, ha₂Sz, args₁', args₂', hd₁, hd₂, hty⟩

private theorem kInductive_denotes_cast_head {ζ : Sigs} {E : Env ζ} {ι₁ ι₂ : IndSig}
    {η₁ : Head ζ (.inductive ι₁)} {η₂ : Head ζ (.inductive ι₂)} {kI : KInductive}
    (heq : (⟨Sig.inductive ι₁, η₁⟩ : Sigma (Head ζ)) = ⟨Sig.inductive ι₂, η₂⟩)
    (h : KInductive.Denotes E η₂ kI (E.get η₂).block) :
    KInductive.Denotes E η₁ kI (E.get η₁).block := by
  cases heq; exact h

private theorem nr_instL_eq {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat} (ls : Fin ℓ₁ → Level ℓ₂) (e : Expr ζ ℓ₁ n) :
    e.instL ls = e{ls} := rfl

private theorem nr_wk_var {ζ : Sigs} {ℓ n : Nat} (i : Fin n) :
    (Expr.var i : Expr ζ ℓ n).wk = .var i.castSucc := by
  dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
  congr 1; ext; simp

private theorem nr_subst_lift_lt {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n)
    (k : Nat) (hk : k < m) (h : k < m + 1) :
    Subst.lift σ ⟨k, h⟩ = (σ ⟨k, hk⟩).wk :=
  Subst.lift_castSucc σ ⟨k, hk⟩

private theorem kQuotRelTypeExpr_instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {fl : FLevel} {rl : RawLevel ℓ} {α : KExpr} {α' : Expr ζ ℓ n}
    (hrl : FLevel.Denotes fl rl) (hdα : KExpr.Denotes E ℓ n α α') :
    KExpr.Denotes E ℓ n (kQuotRelTypeExpr.instSubst #[fl] #[α] 0) (Quot.relType α') := by
  have h1 := KExpr.instSubst0_denotes (fls := #[fl]) (sub := #[α])
    (rls := fun _ : Fin 1 => rl) (σ := fun _ : Fin 1 => α')
    rfl (fun ⟨0, _⟩ => hrl) rfl (fun ⟨0, _⟩ => hdα) (kQuotRelTypeExpr_denotes (E := E))
  have hsub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun _ => (⟦rl⟧ : Level ℓ)).subst (fun _ => α') =
      Quot.relType α' := by
    rw [nr_instL_eq]
    dsimp only [Quot.relType, Expr.prop]
    simp only [nr_wk_var, Fin.castSucc_mk, Expr.inst_forallE, Expr.inst_sort, Expr.inst_var,
      Level.inst_zero, Expr.subst_forallE, Expr.subst_sort, Expr.subst_var]
    rw [nr_subst_lift_lt _ 0 (by omega)]
  exact hsub ▸ h1

private theorem kArrowExpr_instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {α β : KExpr} {α' β' : Expr ζ ℓ n}
    (hdα : KExpr.Denotes E ℓ n α α') (hdβ : KExpr.Denotes E ℓ n β β') :
    KExpr.Denotes E ℓ n (kArrowExpr.instSubst #[] #[α, β] 0) (.forallE α' β'.wk) := by
  have h1 := KExpr.instSubst0_denotes (fls := #[]) (sub := #[α, β])
    (rls := Fin.elim0) (σ := ![α', β'])
    rfl (fun j => j.elim0) rfl (fun | ⟨0, _⟩ => hdα | ⟨1, _⟩ => hdβ) (kArrowExpr_denotes (E := E))
  have hsub : ((Expr.forallE (ζ := ζ) (ℓ := 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)).instL fun j => ⟦Fin.elim0 j⟧).subst ![α', β'] =
      .forallE α' β'.wk := by
    rw [nr_instL_eq]
    simp only [Expr.inst_forallE, Expr.inst_var, Expr.subst_forallE, Expr.subst_var]
    rw [nr_subst_lift_lt _ 1 (by omega)]
    rfl
  exact hsub ▸ h1

private theorem kQuotCompatTypeExpr_instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ n eqPos : Nat}
    {ηEq : Head ζ (.inductive Eq.sig)}
    (heqLu : ζ.lookup eqPos = some ⟨.inductive Eq.sig, ηEq⟩)
    {fl₁ fl₂ : FLevel} {rl₁ rl₂ : RawLevel ℓ} {α r β f : KExpr} {α' r' β' f' : Expr ζ ℓ n}
    (hrl₁ : FLevel.Denotes fl₁ rl₁) (hrl₂ : FLevel.Denotes fl₂ rl₂)
    (hdα : KExpr.Denotes E ℓ n α α') (hdr : KExpr.Denotes E ℓ n r r')
    (hdβ : KExpr.Denotes E ℓ n β β') (hdf : KExpr.Denotes E ℓ n f f') :
    KExpr.Denotes E ℓ n ((kQuotCompatTypeExpr eqPos).instSubst #[fl₁, fl₂] #[α, r, β, f] 0)
      (Quot.compatType ηEq ⟦rl₂⟧ α' r' β' f') := by
  have h1 := KExpr.instSubst0_denotes (fls := #[fl₁, fl₂]) (sub := #[α, r, β, f])
    (rls := ![rl₁, rl₂]) (σ := ![α', r', β', f'])
    rfl (fun | ⟨0, _⟩ => hrl₁ | ⟨1, _⟩ => hrl₂) rfl
    (fun | ⟨0, _⟩ => hdα | ⟨1, _⟩ => hdr | ⟨2, _⟩ => hdβ | ⟨3, _⟩ => hdf)
    (kQuotCompatTypeExpr_denotes (E := E) heqLu)
  have hsub : ((Quot.compatType (ℓ := 2) ηEq (.param ⟨1, by omega⟩)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)).instL
      fun j => ⟦(![rl₁, rl₂] : Fin 2 → RawLevel ℓ) j⟧).subst ![α', r', β', f'] =
      Quot.compatType ηEq ⟦rl₂⟧ α' r' β' f' := by
    rw [nr_instL_eq]
    dsimp only [Quot.compatType, Quot.eqApp, Expr.appList, List.foldl]
    simp only [nr_wk_var,
      Expr.inst_forallE, Expr.instL_app, Expr.inst_ind, Expr.inst_var,
      InstLevel.inst_tuple,
      Expr.subst_forallE, Expr.subst_app, Expr.subst_ind, Expr.subst_var,
      Subst.lift_castSucc, Subst.lift_last]
    congr 1; congr 1; congr 1; congr 1
    · funext a
      refine Fin.cases ?_ (fun i => i.elim0) a
      simp only [Matrix.cons_val_zero, Level.inst_param]; rfl
    · funext p
      refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) p
      · simp only [Matrix.cons_val_zero, Expr.inst_var, Expr.subst_var, Subst.lift_castSucc]; rfl
      · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, Expr.instL_app, Expr.inst_var,
          Expr.subst_app, Expr.subst_var, Subst.lift_castSucc, Subst.lift_last, nr_wk_var]; rfl
    · funext i
      refine Fin.cases ?_ (fun j => j.elim0) i
      simp only [Matrix.cons_val_zero, Expr.instL_app, Expr.inst_var,
        Expr.subst_app, Expr.subst_var, Subst.lift_castSucc, Subst.lift_last, nr_wk_var]; rfl
  exact hsub ▸ h1

private theorem kQuotMotiveTypeExpr_instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ n qPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} (hlu : ζ.lookup qPos = some ⟨.quot qr, η⟩)
    {fl : FLevel} {rl : RawLevel ℓ} {α r : KExpr} {α' r' : Expr ζ ℓ n}
    (hrl : FLevel.Denotes fl rl) (hdα : KExpr.Denotes E ℓ n α α') (hdr : KExpr.Denotes E ℓ n r r') :
    KExpr.Denotes E ℓ n ((kQuotMotiveTypeExpr qPos).instSubst #[fl] #[α, r] 0)
      (Quot.motiveType η ⟦rl⟧ α' r') := by
  have h1 := KExpr.instSubst0_denotes (fls := #[fl]) (sub := #[α, r])
    (rls := fun _ : Fin 1 => rl) (σ := ![α', r'])
    rfl (fun ⟨0, _⟩ => hrl) rfl (fun | ⟨0, _⟩ => hdα | ⟨1, _⟩ => hdr)
    (kQuotMotiveTypeExpr_denotes (E := E) hlu)
  have hsub : ((Quot.motiveType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)).instL
      fun _ => (⟦rl⟧ : Level ℓ)).subst ![α', r'] = Quot.motiveType η ⟦rl⟧ α' r' := by
    rw [nr_instL_eq]
    dsimp only [Quot.motiveType, Expr.prop]
    simp only [Expr.inst_forallE, Expr.inst_quot, Expr.inst_sort, Expr.inst_var,
      Level.inst_param, Level.inst_zero,
      Expr.subst_forallE, Expr.subst_quot, Expr.subst_sort, Expr.subst_var]
    rfl
  exact hsub ▸ h1

private theorem kQuotMinorTypeExpr_instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ n qPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} (hlu : ζ.lookup qPos = some ⟨.quot qr, η⟩)
    {fl : FLevel} {rl : RawLevel ℓ} {α r β : KExpr} {α' r' β' : Expr ζ ℓ n}
    (hrl : FLevel.Denotes fl rl) (hdα : KExpr.Denotes E ℓ n α α')
    (hdr : KExpr.Denotes E ℓ n r r') (hdβ : KExpr.Denotes E ℓ n β β') :
    KExpr.Denotes E ℓ n ((kQuotMinorTypeExpr qPos).instSubst #[fl] #[α, r, β] 0)
      (Quot.minorType η ⟦rl⟧ α' r' β') := by
  have h1 := KExpr.instSubst0_denotes (fls := #[fl]) (sub := #[α, r, β])
    (rls := fun _ : Fin 1 => rl) (σ := ![α', r', β'])
    rfl (fun ⟨0, _⟩ => hrl) rfl (fun | ⟨0, _⟩ => hdα | ⟨1, _⟩ => hdr | ⟨2, _⟩ => hdβ)
    (kQuotMinorTypeExpr_denotes (E := E) hlu)
  have hsub : ((Quot.minorType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)).instL
      fun _ => (⟦rl⟧ : Level ℓ)).subst ![α', r', β'] = Quot.minorType η ⟦rl⟧ α' r' β' := by
    rw [nr_instL_eq]
    dsimp only [Quot.minorType, Quot.minorQuotMk]
    simp only [nr_wk_var,
      Expr.inst_forallE, Expr.instL_app, Expr.inst_quotMk, Expr.inst_var,
      Level.inst_param,
      Expr.subst_forallE, Expr.subst_app, Expr.subst_quotMk, Expr.subst_var,
      Subst.lift_castSucc, Subst.lift_last]
    rfl
  exact hsub ▸ h1

private theorem aux_ctor_cast_eq {ι : IndSig} {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val) :
    (ι.ctors s₁ c₁).nfields = (ι.ctors s₂ c₂).nfields ∧
    (ι.ctors s₁ c₁).nrecFields = (ι.ctors s₂ c₂).nrecFields := by
  subst hs; obtain rfl := Fin.ext hc; exact ⟨rfl, rfl⟩

private theorem aux_ctor_expr_eq {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {nf nr : Nat}
    {fds₁ : Fin (ι.ctors s₁ c₁).nfields → Expr ζ ℓ n}
    {rec₁ : Fin (ι.ctors s₁ c₁).nrecFields → Expr ζ ℓ n}
    {fds₂ : Fin nf → Expr ζ ℓ n} {rec₂ : Fin nr → Expr ζ ℓ n}
    (hnf : (ι.ctors s₁ c₁).nfields = nf) (hnr : (ι.ctors s₁ c₁).nrecFields = nr)
    (hnf₂ : (ι.ctors s₂ c₂).nfields = nf) (hnr₂ : (ι.ctors s₂ c₂).nrecFields = nr)
    (hf : ∀ f : Fin nf, fds₂ f = fds₁ (f.cast hnf.symm))
    (hr : ∀ r : Fin nr, rec₂ r = rec₁ (r.cast hnr.symm)) :
    Expr.ctor η s₁ c₁ ls ps fds₁ rec₁ =
      Expr.ctor η s₂ c₂ ls ps (fun f => fds₂ (f.cast hnf₂)) (fun r => rec₂ (r.cast hnr₂)) := by
  subst hs; obtain rfl := Fin.ext hc
  congr 1
  · funext f; rw [hf]; rfl
  · funext r; rw [hr]; rfl

private theorem kExpr_denotes_recIH_sub {ζ : Sigs} {E : Env ζ} {ℓ n nfieldVars : Nat}
    {ι : IndSig}
    {ms mins ps fields : Array KExpr} {rVal : KExpr}
    {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {ps' : Fin ι.nparams → Expr ζ ℓ n}
    {fields' : Fin nfieldVars → Expr ζ ℓ n}
    {rExpr : Expr ζ ℓ n}
    (hms : ms.size = ι.motiveCount)
    (hdms : ∀ t, KExpr.Denotes E ℓ n (ms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : mins.size = ι.minorCount)
    (hdmins : ∀ t c, KExpr.Denotes E ℓ n (mins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (hr : KExpr.Denotes E ℓ n rVal rExpr)
    (hps : ps.size = ι.nparams)
    (hdps : ∀ p, KExpr.Denotes E ℓ n (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hfds : fields.size = nfieldVars)
    (hdfds : ∀ f, KExpr.Denotes E ℓ n (fields[f.val]'(hfds.symm ▸ f.isLt)) (fields' f)) :
    ∀ (hsz : (ms ++ mins ++ #[rVal] ++ ps ++ fields).size =
        (ι.motiveCount + ι.minorCount + 1) + (ι.nparams + nfieldVars))
      (v : Fin ((ι.motiveCount + ι.minorCount + 1) + (ι.nparams + nfieldVars))),
      KExpr.Denotes E ℓ n ((ms ++ mins ++ #[rVal] ++ ps ++ fields)[v.val]'(hsz.symm ▸ v.isLt))
        (Fin.append (Fin.append (Fin.append (flattenMotives ms') (flattenMinors mins')) (fun _ : Fin 1 => rExpr))
          (Fin.append ps' fields') v) := by
  intro hsz v
  cases v using Fin.addCases with
  | left l1 =>
    cases l1 using Fin.addCases with
    | left l2 =>
      cases l2 using Fin.addCases with
      | left m =>
        have hlt1 : m.val < (ms ++ mins ++ #[rVal] ++ ps).size := by simp [hms, hmins, hps]; omega
        have hlt2 : m.val < (ms ++ mins ++ #[rVal]).size := by simp [hms, hmins]; omega
        have hlt3 : m.val < (ms ++ mins).size := by simp [hms, hmins]; omega
        have hlt4 : m.val < ms.size := by omega
        simp only [Fin.val_castAdd, Fin.append_left,
          Array.getElem_append_left hlt1, Array.getElem_append_left hlt2,
          Array.getElem_append_left hlt3, Array.getElem_append_left hlt4]
        unfold flattenMotives
        split
        · rename_i hm; simpa [IndSig.motiveIdx] using hdms (.inl ⟨m.val, hm⟩)
        · rename_i hm
          have hlt : m.val - ι.nsorts < ι.nnested := by have := m.isLt; unfold IndSig.motiveCount at this; omega
          simpa [IndSig.motiveIdx, show ι.nsorts + (m.val - ι.nsorts) = m.val by omega] using hdms (.inr ⟨m.val - ι.nsorts, hlt⟩)
      | right k =>
        have hlt1 : ι.motiveCount + k.val < (ms ++ mins ++ #[rVal] ++ ps).size := by
          have := k.isLt; simp only [Array.size_append, Array.size_singleton, hms, hmins, hps]; omega
        have hlt2 : ι.motiveCount + k.val < (ms ++ mins ++ #[rVal]).size := by
          have := k.isLt; simp only [Array.size_append, Array.size_singleton, hms, hmins]; omega
        have hlt3 : ι.motiveCount + k.val < (ms ++ mins).size := by
          have := k.isLt; simp only [Array.size_append, hms, hmins]; omega
        have hge4 : ms.size ≤ ι.motiveCount + k.val := by omega
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
          Array.getElem_append_left hlt1, Array.getElem_append_left hlt2,
          Array.getElem_append_left hlt3, Array.getElem_append_right hge4]
        unfold flattenMinors
        have hidx : ι.minorIdx (decodeMinorIdx ι k).1 (decodeMinorIdx ι k).2 = k.val := minorIdx_decodeMinorIdx ι k
        have hsub : ι.motiveCount + k.val - ms.size = k.val := by omega
        simpa only [hsub, hidx] using hdmins (decodeMinorIdx ι k).1 (decodeMinorIdx ι k).2
    | right u =>
      have hu0 : u.val = 0 := by omega
      have hlt1 : ι.motiveCount + ι.minorCount < (ms ++ mins ++ #[rVal] ++ ps).size := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins, hps]; omega
      have hlt2 : ι.motiveCount + ι.minorCount < (ms ++ mins ++ #[rVal]).size := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins]; omega
      have hge3 : (ms ++ mins).size ≤ ι.motiveCount + ι.minorCount := by
        simp only [Array.size_append, hms, hmins]; omega
      have hsub : ι.motiveCount + ι.minorCount - (ms ++ mins).size = 0 := by
        simp only [Array.size_append, hms, hmins]; omega
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right, hu0, Nat.add_zero,
        Array.getElem_append_left hlt1, Array.getElem_append_left hlt2, Array.getElem_append_right hge3]
      simpa only [hsub, Array.getElem_singleton] using hr
  | right r1 =>
    cases r1 using Fin.addCases with
    | left p =>
      have hlt1 : ι.motiveCount + ι.minorCount + 1 + p.val < (ms ++ mins ++ #[rVal] ++ ps).size := by
        have := p.isLt; simp only [Array.size_append, Array.size_singleton, hms, hmins, hps]; omega
      have hge2 : (ms ++ mins ++ #[rVal]).size ≤ ι.motiveCount + ι.minorCount + 1 + p.val := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins]; omega
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
        Array.getElem_append_left hlt1, Array.getElem_append_right hge2]
      have hsub : ι.motiveCount + ι.minorCount + 1 + p.val - (ms ++ mins ++ #[rVal]).size = p.val := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins]; omega
      simpa only [hsub] using hdps p
    | right f =>
      have hge1 : (ms ++ mins ++ #[rVal] ++ ps).size ≤ ι.motiveCount + ι.minorCount + 1 + (ι.nparams + f.val) := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins, hps]; omega
      simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge1]
      have hsub : ι.motiveCount + ι.minorCount + 1 + (ι.nparams + f.val) - (ms ++ mins ++ #[rVal] ++ ps).size = f.val := by
        simp only [Array.size_append, Array.size_singleton, hms, hmins, hps]; omega
      simpa only [hsub] using hdfds f

private theorem array_getElem_eq_of_idx {α} {a : Array α} {i j : Nat} {hi : i < a.size} {hj : j < a.size}
    (h : i = j) : a[i]'hi = a[j]'hj := by subst h; rfl

private theorem array_getElem_eq_of_arr {α} {a b : Array α} {i : Nat} {ha : i < a.size} {hb : i < b.size}
    (h : a = b) : a[i]'ha = b[i]'hb := by subst h; rfl

private theorem fin_val_eq_of_heq {a b : Nat} {x : Fin a} {y : Fin b} (hab : a = b) (h : x ≍ y) :
    x.val = y.val := by subst hab; cases h; rfl

private def nrExprCast {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) : Expr ζ ℓ k₂ :=
  h ▸ e

private def nrCtxCast {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : Ctx ζ ℓ a₂ b₂ :=
  ha ▸ hb ▸ Δ

private theorem nrExprCast_heq {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) :
    nrExprCast h e ≍ e := by subst h; rfl

private theorem nrCtxCast_heq {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : nrCtxCast ha hb Δ ≍ Δ := by subst ha; subst hb; rfl

private theorem nrExprCast_instL_heq {ζ : Sigs} {ℓ ℓ' k₁ k₂ : Nat} (h : k₁ = k₂)
    (ls : Fin ℓ → Level ℓ') (e : Expr ζ ℓ k₁) :
    (nrExprCast h e).instL ls ≍ e.instL ls := by subst h; rfl

private theorem nrCtxCast_instL_heq {ζ : Sigs} {ℓ ℓ' a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ls : Fin ℓ → Level ℓ') (Δ : Ctx ζ ℓ a₁ b₁) :
    (nrCtxCast ha hb Δ){ls} ≍ Δ{ls} := by subst ha; subst hb; rfl

private theorem noRecConvAt_ctor {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ ty : KExpr} {T' e₁' w₁' e₂' w₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {p₁ s₁ c₁ : Nat} {ls₁ : Array FLevel} {ps₁ fds₁ rec₁ : Array KExpr}
    {p₂ s₂ c₂ : Nat} {ls₂ : Array FLevel} {ps₂ fds₂ rec₂ : Array KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hT : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T')
    (hde₁ : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₁ e₁')
    (hdw₁ : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁) w₁')
    (hdef₁ : DefeqNoRec E₀ I Γ e₁' w₁' T')
    (hde₂ : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₂ e₂')
    (hdw₂ : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂) w₂')
    (hdef₂ : DefeqNoRec E₀ I Γ e₂' w₂' T')
    (hw₁ : noRecWhnfAt kE₀ kI ℓ fuel ctx e₁ ty = some (.ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁))
    (hw₂ : noRecWhnfAt kE₀ kI ℓ fuel ctx e₂ ty = some (.ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂))
    (hbeq : ¬ ((KExpr.ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁ == KExpr.ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂) = true))
    (hprop : ¬ (noRecCheck kE₀ kI ℓ fuel ctx ty (.sort .zero) = true))
    (h : noRecConvAt kE₀ kI ℓ (fuel + 1) ctx e₁ e₂ ty = true) :
    ∃ (e₁' e₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₁ e₁' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₂ e₂' ∧
      DefeqNoRec E₀ I Γ e₁' e₂' T' := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecConvAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, h⟩ := h
  rw [hw₁, hw₂] at h
  simp only [hbeq, hprop, Bool.false_eq_true, ↓reduceIte] at h
  split at h; swap; cases h
  rename_i hhd
  simp only [beq_iff_eq] at hhd
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlsEq⟩ := hhd
  cases hdw₁ with | @ctor _ _ _ _ ι₁ _ _ _ _ _ rls₁ ps₁' hs₁ hc₁ fds₁' rec₁' hlu₁ hfls₁ hdfls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ =>
  cases hdw₂ with | @ctor _ _ _ _ _ _ _ _ _ _ rls₂ ps₂' hs₂ hc₂ fds₂' rec₂' hlu₂ hfls₂ hdfls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
  have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
  cases hpair
  have hls' := kLevelsEq_sound hlsEq hfls₁ hfls₂ hdfls₁ hdfls₂
  cases hke : kE₀[p₁]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kIa =>
      dsimp only at h
      split at h; swap; cases h
      obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
      have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
      have hpair2 := Option.some.inj (hlu₁.symm.trans hlu')
      cases hpair2
      have hsI : s₁ < kIa.indices.size := by rw [hdena.indicesSize]; exact hs₁
      have hsC : s₁ < kIa.ctors.size := by rw [hdena.ctorsSize]; exact hs₁
      have hcC : c₁ < kIa.ctors[s₁].size := by rw [hdena.ctorsRow ⟨s₁, hs₁⟩]; exact hc₁
      simp only [Array.getElem?_eq_getElem hsC, Option.bind_some,
        Array.getElem?_eq_getElem hcC, Array.getElem?_eq_getElem hsI] at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcp⟩, hcord⟩, hcrec⟩, ⟨htgtConv, hct⟩⟩ := h
      set kc := kIa.ctors[s₁][c₁]
      have hcden := hdena.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩
      have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
        dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
      obtain ⟨hpsSz₁, hpsSz₂, ps₁'', ps₂'', hdps₁'', hdps₂'', hpsConv⟩ :=
        ih.convTeleArgs (a := 0) (prefixArgs := #[]) hΓ hctx hfls₁ hdfls₁ rfl (fun v => v.elim0)
          (hdena.params.map (E₂ := E') (.step .refl)).castZero hcp
      have hps1eq : ps₁'' = ps₁' := funext fun p => (hdps₁'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).1 (hdps₁ p)
      have hps2eq : ps₂'' = ps₂' := funext fun p => (hdps₂'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).2 (hdps₂ p)
      subst ps₁''; subst ps₂''
      have hpsConv' : ∀ p, DefeqNoRec E₀ I Γ (ps₁' p) (ps₂' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls₁ j⟧) ps₁' p) := by
        intro p; have hp := hpsConv p; rw [proj_castZero_subst_append_elim0] at hp; rw [hblk]; exact hp
      have hordConv : ∀ f : Fin (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields,
          ∃ l : Level ℓ,
            DefeqNoRec E₀ I Γ (fds₁' f) (fds₂' f)
              (Expr.subst (Fin.append ps₁' fun prev : Fin f.val => fds₁' (prev.castLE f.isLt.le))
                ((((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).ordinary f).type{fun j => (⟦rls₁ j⟧ : Level ℓ)})) ∧
            DefeqNoRec E₀ I Γ
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).ordinaryFieldExpr (fun j => ⟦rls₁ j⟧) ps₁' fds₁' f)
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).ordinaryFieldExpr (fun j => ⟦rls₁ j⟧) ps₂' fds₂' f)
              (.sort l) := by
        intro f
        have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
        have hfcAll := hcord f.val hf_lt
        simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
          Array.getElem?_eq_getElem (show f.val < fds₁.size by omega),
          Array.getElem?_eq_getElem (show f.val < fds₂.size by omega)] at hfcAll
        obtain ⟨hfc, hwf_f⟩ := hfcAll
        cases hwf1 : noRecWhnfType kE₀ kI ℓ fuel ctx ((kc.ordinary[f.val]'hf_lt).type.instSubst ls₁ (ps₁ ++ fds₁.extract 0 f.val) 0) with
        | none => rw [hwf1] at hwf_f; cases hwf_f
        | some pf1 =>
          rcases pf1 with ⟨_, flf⟩
          rw [hwf1] at hwf_f; dsimp only at hwf_f
          have hcatSz₁ : (ps₁ ++ fds₁.extract 0 f.val).size = ι₁.nparams + f.val := by
            simp [hps₁, Array.size_extract]; omega
          have hcatDen₁ : ∀ v : Fin (ι₁.nparams + f.val),
              KExpr.Denotes E' ℓ n ((ps₁ ++ fds₁.extract 0 f.val)[v.val]'(hcatSz₁.symm ▸ v.isLt))
                (Fin.append ps₁' (fun prev : Fin f.val => fds₁' (prev.castLE f.isLt.le)) v) := by
            intro v; cases v using Fin.addCases with
            | left p =>
              simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps₁.size by omega)]
              exact hdps₁ p
            | right q =>
              have hge : ps₁.size ≤ ι₁.nparams + q.val := by omega
              simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
              simpa [show 0 + (ι₁.nparams + q.val - ps₁.size) = q.val by omega] using hdfds₁ (q.castLE f.isLt.le)
          have hcatSz₂ : (ps₂ ++ fds₂.extract 0 f.val).size = ι₁.nparams + f.val := by
            simp [hps₂, Array.size_extract]; omega
          have hcatDen₂ : ∀ v : Fin (ι₁.nparams + f.val),
              KExpr.Denotes E' ℓ n ((ps₂ ++ fds₂.extract 0 f.val)[v.val]'(hcatSz₂.symm ▸ v.isLt))
                (Fin.append ps₂' (fun prev : Fin f.val => fds₂' (prev.castLE f.isLt.le)) v) := by
            intro v; cases v using Fin.addCases with
            | left p =>
              simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps₂.size by omega)]
              exact hdps₂ p
            | right q =>
              have hge : ps₂.size ≤ ι₁.nparams + q.val := by omega
              simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
              simpa [show 0 + (ι₁.nparams + q.val - ps₂.size) = q.val by omega] using hdfds₂ (q.castLE f.isLt.le)
          have hfDen₁ : KExpr.Denotes E' ℓ n ((kc.ordinary[f.val]'hf_lt).type.instSubst ls₁ (ps₁ ++ fds₁.extract 0 f.val) 0)
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).ordinaryFieldExpr (fun j => ⟦rls₁ j⟧) ps₁' fds₁' f) := by
            have h1 := ((hcden.ordinary f).type).map (E₂ := E') (.step .refl)
            have h2 := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatSz₁ hcatDen₁ h1
            rw [Ctor.ordinaryFieldExpr, hblk]; exact h2
          have hfDen₂ : KExpr.Denotes E' ℓ n ((kc.ordinary[f.val]'hf_lt).type.instSubst ls₁ (ps₂ ++ fds₂.extract 0 f.val) 0)
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).ordinaryFieldExpr (fun j => ⟦rls₁ j⟧) ps₂' fds₂' f) := by
            have h1 := ((hcden.ordinary f).type).map (E₂ := E') (.step .refl)
            have h2 := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatSz₂ hcatDen₂ h1
            rw [Ctor.ordinaryFieldExpr, hblk]; exact h2
          obtain ⟨a₁, a₂, hda₁, hda₂, hconvf⟩ := ih.convAt hΓ hctx hfDen₁ hfc
          obtain rfl := hda₁.unique_of_noProj (noRecConvAt_noProj hfc).1 (hdfds₁ f)
          obtain rfl := hda₂.unique_of_noProj (noRecConvAt_noProj hfc).2.1 (hdfds₂ f)
          obtain ⟨_, _, rlf, _, _, hrlf, _⟩ := ih.whnfType hΓ hctx hwf1
          obtain ⟨ft₁, ft₂, hdft₁, hdft₂, hconvft⟩ := ih.convAt hΓ hctx (.sort hrlf) hwf_f
          obtain rfl := hfDen₁.unique_of_noProj (noRecConvAt_noProj hwf_f).1 hdft₁
          obtain rfl := hfDen₂.unique_of_noProj (noRecConvAt_noProj hwf_f).2.1 hdft₂
          exact ⟨⟦rlf⟧, hconvf, hconvft⟩
      choose fLs hfConv hfSort using hordConv
      have hcatFullSz₁ : (ps₁ ++ fds₁).size = ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields := by
        simp [hps₁, hfds₁]
      have hcatFullDen₁ : ∀ v : Fin (ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields),
          KExpr.Denotes E' ℓ n ((ps₁ ++ fds₁)[v.val]'(hcatFullSz₁.symm ▸ v.isLt)) (Fin.append ps₁' fds₁' v) := by
        intro v; cases v using Fin.addCases with
        | left p =>
          simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps₁.size by omega)]
          exact hdps₁ p
        | right f =>
          have hge : ps₁.size ≤ ι₁.nparams + f.val := by omega
          simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
          simpa [show ι₁.nparams + f.val - ps₁.size = f.val by omega] using hdfds₁ f
      have hcatFullSz₂ : (ps₂ ++ fds₂).size = ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields := by
        simp [hps₂, hfds₂]
      have hcatFullDen₂ : ∀ v : Fin (ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields),
          KExpr.Denotes E' ℓ n ((ps₂ ++ fds₂)[v.val]'(hcatFullSz₂.symm ▸ v.isLt)) (Fin.append ps₂' fds₂' v) := by
        intro v; cases v using Fin.addCases with
        | left p =>
          simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps₂.size by omega)]
          exact hdps₂ p
        | right f =>
          have hge : ps₂.size ≤ ι₁.nparams + f.val := by omega
          simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
          simpa [show ι₁.nparams + f.val - ps₂.size = f.val by omega] using hdfds₂ f
      have hrecConv : ∀ f : Fin (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nrecFields,
          ∃ l : Level ℓ,
            DefeqNoRec E₀ I Γ (rec₁' f) (rec₂' f)
              ((((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).recursive f).instantiatedType
                (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls₁ j⟧) ps₁' (Fin.append ps₁' fds₁')) ∧
            DefeqNoRec E₀ I Γ
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).recursiveFieldExpr
                (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls₁ j⟧) ps₁' fds₁' f)
              (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).recursiveFieldExpr
                (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls₁ j⟧) ps₂' fds₂' f)
              (.sort l) := by
        intro f
        have hf_lt : f.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
        have hfcAll := hcrec f.val hf_lt
        simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
          Array.getElem?_eq_getElem (show f.val < rec₁.size by omega),
          Array.getElem?_eq_getElem (show f.val < rec₂.size by omega)] at hfcAll
        obtain ⟨hfc, hwf_f⟩ := hfcAll
        cases hwf1 : noRecWhnfType kE₀ kI ℓ fuel ctx ((kRecFieldTypeExpr p₁ kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)).instSubst ls₁ (ps₁ ++ fds₁) 0) with
        | none => rw [hwf1] at hwf_f; cases hwf_f
        | some pf1 =>
          rcases pf1 with ⟨_, flf⟩
          rw [hwf1] at hwf_f; dsimp only at hwf_f
          have hdena' : KInductive.Denotes E' (.there ηa) kIa (E'.get (.there ηa)).block := by
            rw [hblk]; exact hdena.map (E₂ := E') (.step .refl)
          obtain ⟨rfE', hrfEDen, hrfEEq₁⟩ := kRecFieldTypeExpr_spec hlu' hdena'
            (s := ⟨s₁, hs₁⟩) (c := ⟨c₁, hc₁⟩) f (fun j => ⟦rls₁ j⟧) ps₁' fds₁'
          obtain ⟨rfE'₂, hrfEDen₂, hrfEEq₂⟩ := kRecFieldTypeExpr_spec hlu' hdena'
            (s := ⟨s₁, hs₁⟩) (c := ⟨c₁, hc₁⟩) f (fun j => ⟦rls₁ j⟧) ps₂' fds₂'
          have hrfEDen0 : KExpr.Denotes E' ι₁.nlevels (ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields)
              (kRecFieldTypeExpr p₁ kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)) rfE' := by
            simpa [kc, hcden.ordinarySize] using hrfEDen
          have hrfEDen0₂ : KExpr.Denotes E' ι₁.nlevels (ι₁.nparams + (ι₁.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).nfields)
              (kRecFieldTypeExpr p₁ kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)) rfE'₂ := by
            simpa [kc, hcden.ordinarySize] using hrfEDen₂
          have hrfEDen'₁ := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatFullSz₁ hcatFullDen₁ hrfEDen0
          rw [hrfEEq₁] at hrfEDen'₁
          have hrfEDen'₂ := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatFullSz₂ hcatFullDen₂ hrfEDen0₂
          rw [hrfEEq₂] at hrfEDen'₂
          obtain ⟨a₁, a₂, hda₁, hda₂, hconvf⟩ := ih.convAt hΓ hctx hrfEDen'₁ hfc
          obtain rfl := hda₁.unique_of_noProj (noRecConvAt_noProj hfc).1 (hdrec₁ f)
          obtain rfl := hda₂.unique_of_noProj (noRecConvAt_noProj hfc).2.1 (hdrec₂ f)
          obtain ⟨_, _, rlf, _, _, hrlf, _⟩ := ih.whnfType hΓ hctx hwf1
          obtain ⟨rt₁, rt₂, hdrt₁, hdrt₂, hconvrt⟩ := ih.convAt hΓ hctx (.sort hrlf) hwf_f
          obtain rfl := hrfEDen'₁.unique_of_noProj (noRecConvAt_noProj hwf_f).1 hdrt₁
          obtain rfl := hrfEDen'₂.unique_of_noProj (noRecConvAt_noProj hwf_f).2.1 hdrt₂
          exact ⟨⟦rlf⟧, hconvf, hconvrt⟩
      choose rLs hrConv hrSort using hrecConv
      obtain ⟨htgtSz₁, htgtSz₂, tgtIs₁', tgtIs₂', hdtgt₁, hdtgt₂, htgtTy⟩ := ih.convTeleArgs hΓ hctx hfls₁ hdfls₁ hps₁ hdps₁
        ((hdena.indices ⟨s₁, hs₁⟩).map (E₂ := E') (.step .refl)) htgtConv
      have htgtEq₁ : tgtIs₁' = (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁') := by
        funext i
        have h1 := (hcden.targetIndices i).map (E₂ := E') (.step .refl)
        have h2 := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatFullSz₁ hcatFullDen₁ h1
        have h3 := hdtgt₁ i; simp only [Array.getElem_map] at h3
        have h4 := h3.unique_of_noProj (by simpa [Array.getElem_map] using (noRecConvTeleArgs_noProj htgtConv i.val (htgtSz₁.symm ▸ i.isLt) (htgtSz₂.symm ▸ i.isLt)).1) h2; rw [hblk]; exact h4
      have htgtEq₂ : tgtIs₂' = (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₂' fds₂') := by
        funext i
        have h1 := (hcden.targetIndices i).map (E₂ := E') (.step .refl)
        have h2 := KExpr.instSubst0_denotes hfls₁ hdfls₁ hcatFullSz₂ hcatFullDen₂ h1
        have h3 := hdtgt₂ i; simp only [Array.getElem_map] at h3
        have h4 := h3.unique_of_noProj (by simpa [Array.getElem_map] using (noRecConvTeleArgs_noProj htgtConv i.val (htgtSz₁.symm ▸ i.isLt) (htgtSz₂.symm ▸ i.isLt)).2) h2; rw [hblk]; exact h4
      subst htgtEq₁; subst htgtEq₂
      have htgtTy' : ∀ i, DefeqNoRec E₀ I Γ
          ((((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁') i)
          ((((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₂' fds₂') i)
          ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls₁ j⟧) ⟨s₁, hs₁⟩ ps₁'
            (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁') i) := by
        intro i; have h0 := htgtTy i; convert h0 using 1
        rw [Inductive.indexType]
        have hidxEq : ((E'.get (.there ηa)).block.indices ⟨s₁, hs₁⟩) = ((E₀.get ηa).block.indices ⟨s₁, hs₁⟩).map (.step .refl) := by
          rw [hblk]; rfl
        rw [hidxEq]; rfl
      have hretSort : DefeqNoRec E₀ I Γ
          (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁'))
          (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₂' fds₂'))
          (.sort ((E'.get (.there ηa)).block.level{fun j => (⟦rls₁ j⟧ : Level ℓ)})) :=
        .indDF hpsConv' htgtTy' trivial
      have hretDen : KExpr.Denotes E' ℓ n
          (KExpr.ind p₁ s₁ ls₁ ps₁ (kc.targetIndices.map fun ti => ti.instSubst ls₁ (ps₁ ++ fds₁) 0))
          (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁')) :=
        .ind hs₁ hlu' hfls₁ hdfls₁ hps₁ hdps₁ htgtSz₁ hdtgt₁
      obtain ⟨rt₁, rt₂, hdrt₁, hdrt₂, hconvT⟩ := ih.convType hΓ hctx hct
      obtain rfl := hretDen.unique_of_noProj (noRecConvType_noProj hct).1 hdrt₁
      obtain rfl := hT.unique_of_noProj (noRecConvType_noProj hct).2 hdrt₂
      have hctor : DefeqNoRec E₀ I Γ
          (.ctor (.there ηa) ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' fds₁' rec₁')
          (.ctor (.there ηa) ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' fds₂' rec₂')
          (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' (((E'.get (.there ηa)).block.ctors ⟨s₁, hs₁⟩ ⟨c₁, hc₁⟩).targetIndex (fun j => ⟦rls₁ j⟧) ps₁' fds₁')) :=
        .ctorDF hpsConv' hfConv hrConv hfSort hrSort hretSort trivial
      rw [← hls'] at hdef₂
      exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans ((hconvT.conv hctor).trans hdef₂.symm)⟩
    | _ => cases h


private theorem noRecConvAt_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e₁ e₂ ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecConvAt kE₀ kI ℓ (fuel + 1) ctx e₁ e₂ ty = true →
      ∃ (e₁' e₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₁ e₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e₂ e₂' ∧
        DefeqNoRec E₀ I Γ e₁' e₂' T' := by
  intro n ctx Γ e₁ e₂ ty T' hΓ hctx hT h
  have horig := h
  let E' := E₀.snoc (.inductive I)
  simp only [noRecConvAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, h⟩ := h
  cases hw₁ : noRecWhnfAt kE₀ kI ℓ fuel ctx e₁ ty with
  | none => rw [hw₁] at h; cases h
  | some w₁ =>
    rw [hw₁] at h
    cases hw₂ : noRecWhnfAt kE₀ kI ℓ fuel ctx e₂ ty with
    | none => rw [hw₂] at h; cases h
    | some w₂ =>
      rw [hw₂] at h
      obtain ⟨e₁', w₁', hde₁, hdw₁, hdef₁⟩ := ih.whnfAt hΓ hctx hT hw₁
      obtain ⟨e₂', w₂', hde₂, hdw₂, hdef₂⟩ := ih.whnfAt hΓ hctx hT hw₂
      by_cases hbeq : (w₁ == w₂) = true
      · have heq := KExpr.eq_of_beq hbeq
        subst heq
        obtain rfl := hdw₁.unique_of_noProj (noRecWhnfAt_noProj hw₁).2.2 hdw₂
        exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans hdef₂.symm⟩
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hprop : noRecCheck kE₀ kI ℓ fuel ctx ty (.sort .zero) = true
        · obtain ⟨T'₂, hT₂, hTprop⟩ := ih.check hΓ hctx (.sort .zero) hprop
          obtain rfl := hT.unique_of_noProj (noRecCheck_noProj hprop).1 hT₂
          exact ⟨e₁', e₂', hde₁, hde₂, .proofIrrel hTprop hdef₁.left hdef₂.left⟩
        · simp only [hprop, Bool.false_eq_true, ↓reduceIte] at h
          cases w₁ with
          | sort l₁ =>
            cases w₂ with
            | sort l₂ =>
              dsimp only at h
              cases hdw₁ with | sort hl₁ =>
              cases hdw₂ with | sort hl₂ =>
              have hleq := kLevelEq_sound h hl₁ hl₂
              rw [hleq] at hdef₁
              exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans hdef₂.symm⟩
            | _ => cases h
          | ind p₁ s₁ ls₁ ps₁ is₁ =>
            cases w₂ with
            | ind p₂ s₂ ls₂ ps₂ is₂ =>
              dsimp only at h
              split at h; swap; cases h
              rename_i hhd
              simp only [beq_iff_eq] at hhd
              obtain ⟨⟨rfl, rfl⟩, hlsEq⟩ := hhd
              cases hdw₁ with | @ind _ _ _ ι₁ _ _ _ _ rls₁ ps₁' hs₁ is₁' hlu₁ hfls₁ hdfls₁ hps₁ hdps₁ his₁ hdis₁ =>
              cases hdw₂ with | @ind _ _ _ _ _ _ _ _ rls₂ ps₂' hs₂ is₂' hlu₂ hfls₂ hdfls₂ hps₂ hdps₂ his₂ hdis₂ =>
              have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
              cases hpair
              have hls' := kLevelsEq_sound hlsEq hfls₁ hfls₂ hdfls₁ hdfls₂
              unfold getNoRecIndHeader at h
              by_cases hself : p₁ = kE₀.size
              · subst hself
                simp only [beq_self_eq_true, ↓reduceIte] at h
                split at h; swap; cases h
                rename_i hv
                cases hidx : kI.indices[s₁]? with
                | none => rw [hidx] at h; cases h
                | some idxTele =>
                  rw [hidx] at h
                  simp only [Bool.and_eq_true] at h
                  obtain ⟨⟨hcp, hci⟩, hct⟩ := h
                  have hluSelf : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
                    rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ (.inductive ι)
                  have hpair2 := Option.some.inj (hlu₁.symm.trans hluSelf)
                  cases hpair2
                  have hidxEq : idxTele = kI.indices[s₁]'(by rw [hHdr.indicesSize]; exact hs₁) := by
                    rw [Array.getElem?_eq_getElem (by rw [hHdr.indicesSize]; exact hs₁), Option.some.injEq] at hidx
                    exact hidx.symm
                  subst hidxEq
                  obtain ⟨hpsSz₁, hpsSz₂, ps₁'', ps₂'', hdps₁'', hdps₂'', hpsConv⟩ :=
                    ih.convTeleArgs (a := 0) (prefixArgs := #[]) hΓ hctx hfls₁ hdfls₁ rfl (fun v => v.elim0)
                      (hHdr.params.map (E₂ := E') (.step .refl)).castZero hcp
                  have hps1eq : ps₁'' = ps₁' := funext fun p => (hdps₁'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).1 (hdps₁ p)
                  have hps2eq : ps₂'' = ps₂' := funext fun p => (hdps₂'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).2 (hdps₂ p)
                  subst ps₁''; subst ps₂''
                  obtain ⟨hisSz₁, hisSz₂, is₁'', is₂'', hdis₁'', hdis₂'', hisConv⟩ :=
                    ih.convTeleArgs hΓ hctx hfls₁ hdfls₁ hps₁ hdps₁
                      ((hHdr.indices ⟨s₁, hs₁⟩).map (E₂ := E') (.step .refl)) hci
                  have his1eq : is₁'' = is₁' := funext fun i => (hdis₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).1 (hdis₁ i)
                  have his2eq : is₂'' = is₂' := funext fun i => (hdis₂'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).2 (hdis₂ i)
                  subst is₁''; subst is₂''
                  obtain ⟨rlI, hrlI, heqI⟩ := hHdr.level
                  obtain ⟨st₁, st₂, hdst₁, hdst₂, hconvT⟩ := ih.convType hΓ hctx hct
                  have hlvDen : KExpr.Denotes E' ℓ n (.sort (kI.level.inst ls₁)) (.sort ⟦rlI.inst rls₁⟧) :=
                    .sort (hrlI.inst hfls₁ hdfls₁)
                  obtain rfl := hlvDen.unique_of_noProj (by simp [KExpr.noProj]) hdst₁
                  obtain rfl := hT.unique_of_noProj (noRecConvType_noProj hct).2 hdst₂
                  have hlvEq : ((E'.get .here).block.level : Level ι.nlevels){fun j => (⟦rls₁ j⟧ : Level ℓ)} = ⟦rlI.inst rls₁⟧ := by
                    change I.level{fun j => (⟦rls₁ j⟧ : Level ℓ)} = _; rw [← heqI]; exact (Level.mk_inst rls₁ rlI).symm
                  have hpsConv' : ∀ p, DefeqNoRec E₀ I Γ (ps₁' p) (ps₂' p) ((E'.get .here).block.paramType (fun j => ⟦rls₁ j⟧) ps₁' p) := by
                    intro p; have hp := hpsConv p; rw [proj_castZero_subst_append_elim0] at hp; exact hp
                  have hind : DefeqNoRec E₀ I Γ (.ind .here ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' is₁') (.ind .here ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' is₂')
                      (.sort ⟦rlI.inst rls₁⟧) := by
                    rw [← hlvEq]; exact .indDF hpsConv' hisConv rfl
                  rw [← hls'] at hdef₂
                  exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans ((hconvT.conv hind).trans hdef₂.symm)⟩
              · simp only [beq_iff_eq.not.mpr hself, Bool.false_eq_true, ↓reduceIte] at h
                cases hke : kE₀[p₁]? with
                | none => rw [hke] at h; cases h
                | some ent =>
                  rw [hke] at h
                  cases ent with
                  | «inductive» kIa =>
                    dsimp only at h
                    split at h; swap; cases h
                    cases hidx : kIa.indices[s₁]? with
                    | none => rw [hidx] at h; cases h
                    | some idxTele =>
                      rw [hidx] at h
                      simp only [Bool.and_eq_true] at h
                      obtain ⟨⟨hcp, hci⟩, hct⟩ := h
                      obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
                      have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
                      have hpair2 := Option.some.inj (hlu₁.symm.trans hlu')
                      cases hpair2
                      have hidxEq : idxTele = kIa.indices[s₁]'(by rw [hdena.indicesSize]; exact hs₁) := by
                        rw [Array.getElem?_eq_getElem (by rw [hdena.indicesSize]; exact hs₁), Option.some.injEq] at hidx
                        exact hidx.symm
                      subst hidxEq
                      have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
                        dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
                      obtain ⟨hpsSz₁, hpsSz₂, ps₁'', ps₂'', hdps₁'', hdps₂'', hpsConv⟩ :=
                        ih.convTeleArgs (a := 0) (prefixArgs := #[]) hΓ hctx hfls₁ hdfls₁ rfl (fun v => v.elim0)
                          (hdena.params.map (E₂ := E') (.step .refl)).castZero hcp
                      have hps1eq : ps₁'' = ps₁' := funext fun p => (hdps₁'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).1 (hdps₁ p)
                      have hps2eq : ps₂'' = ps₂' := funext fun p => (hdps₂'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).2 (hdps₂ p)
                      subst ps₁''; subst ps₂''
                      obtain ⟨hisSz₁, hisSz₂, is₁'', is₂'', hdis₁'', hdis₂'', hisConv⟩ :=
                        ih.convTeleArgs hΓ hctx hfls₁ hdfls₁ hps₁ hdps₁
                          ((hdena.indices ⟨s₁, hs₁⟩).map (E₂ := E') (.step .refl)) hci
                      have his1eq : is₁'' = is₁' := funext fun i => (hdis₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).1 (hdis₁ i)
                      have his2eq : is₂'' = is₂' := funext fun i => (hdis₂'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).2 (hdis₂ i)
                      subst is₁''; subst is₂''
                      obtain ⟨rlIa, hrlIa, heqIa⟩ := hdena.level
                      obtain ⟨st₁, st₂, hdst₁, hdst₂, hconvT⟩ := ih.convType hΓ hctx hct
                      have hlvDen : KExpr.Denotes E' ℓ n (.sort (kIa.level.inst ls₁)) (.sort ⟦rlIa.inst rls₁⟧) :=
                        .sort (hrlIa.inst hfls₁ hdfls₁)
                      obtain rfl := hlvDen.unique_of_noProj (by simp [KExpr.noProj]) hdst₁
                      obtain rfl := hT.unique_of_noProj (noRecConvType_noProj hct).2 hdst₂
                      have hlvEq : ((E'.get (.there ηa)).block.level : Level ι₁.nlevels){fun j => (⟦rls₁ j⟧ : Level ℓ)} = ⟦rlIa.inst rls₁⟧ := by
                        rw [hblk]; simp only [Inductive.map, ← heqIa]; exact (Level.mk_inst rls₁ rlIa).symm
                      have hpsConv' : ∀ p, DefeqNoRec E₀ I Γ (ps₁' p) (ps₂' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls₁ j⟧) ps₁' p) := by
                        intro p; have hp := hpsConv p; rw [proj_castZero_subst_append_elim0] at hp; rw [hblk]; exact hp
                      have hisConv' : ∀ i, DefeqNoRec E₀ I Γ (is₁' i) (is₂' i) ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls₁ j⟧) ⟨s₁, hs₁⟩ ps₁' is₁' i) := by
                        intro i; rw [hblk]; exact hisConv i
                      have hind : DefeqNoRec E₀ I Γ (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' is₁') (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' is₂')
                          (.sort ⟦rlIa.inst rls₁⟧) := by
                        rw [← hlvEq]; exact .indDF hpsConv' hisConv' trivial
                      rw [← hls'] at hdef₂
                      exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans ((hconvT.conv hind).trans hdef₂.symm)⟩
                  | _ => cases h
            | _ => cases h
          | ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁ =>
            cases w₂ with
            | ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂ =>
              exact noRecConvAt_ctor hkE₀ ih hΓ hctx hT hde₁ hdw₁ hdef₁ hde₂ hdw₂ hdef₂ hw₁ hw₂ hbeq hprop horig
            | _ => cases h
          | app f₁ a₁ =>
            cases w₂ with
            | app f₂ a₂ =>
              dsimp only at h
              cases hf₁ : noRecInferWhnf kE₀ kI ℓ fuel false ctx f₁ with
              | none => rw [hf₁] at h; cases h
              | some pf =>
                rcases pf with ⟨_, tf₁⟩
                rw [hf₁] at h; dsimp only at h
                cases hwtf : noRecWhnfType kE₀ kI ℓ fuel ctx tf₁ with
                | none => rw [hwtf] at h; cases h
                | some ptf =>
                  rcases ptf with ⟨wtf, _⟩
                  rw [hwtf] at h
                  cases wtf with
                  | forallE d cod =>
                    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
                    obtain ⟨⟨⟨⟨⟨⟨_, rld_f⟩, hwd⟩, ⟨⟨_, rlcod_f⟩, hwcod⟩⟩, hcf⟩, hca⟩, hct⟩ := h
                    cases hdw₁ with | app hdf₁ hda₁ =>
                    cases hdw₂ with | app hdf₂ hda₂ =>
                    obtain ⟨d', _, rld, hdd, _, _, hdefd⟩ := ih.whnfType hΓ hctx hwd
                    have hΓd : CtxWFR E' .noRec (Γ.snoc d') := .snoc hΓ ⟨⟦rld⟧, hdefd.left⟩
                    obtain ⟨cod', _, rlcod, hdcod, _, _, hdefcod⟩ := ih.whnfType hΓd (hctx.snoc hdd) hwcod
                    obtain ⟨f₁'₂, f₂'₂, hdf₁₂, hdf₂₂, hconvF⟩ := ih.convAt hΓ hctx (.forallE hdd hdcod) hcf
                    obtain rfl := hdf₁₂.unique_of_noProj (noRecConvAt_noProj hcf).1 hdf₁
                    obtain rfl := hdf₂₂.unique_of_noProj (noRecConvAt_noProj hcf).2.1 hdf₂
                    obtain ⟨a₁'₂, a₂'₂, hda₁₂, hda₂₂, hconvA⟩ := ih.convAt hΓ hctx hdd hca
                    obtain rfl := hda₁₂.unique_of_noProj (noRecConvAt_noProj hca).1 hda₁
                    obtain rfl := hda₂₂.unique_of_noProj (noRecConvAt_noProj hca).2.1 hda₂
                    have hcodInst : DefeqNoRec E₀ I Γ (cod'.inst a₁'₂) (cod'.inst a₂'₂) (.sort ⟦rlcod⟧) :=
                      DefeqR.inst_congr hdefcod.left hconvA HeadRuleSet.noRec_quotRegular
                    have happ : DefeqNoRec E₀ I Γ (.app f₁'₂ a₁'₂) (.app f₂'₂ a₂'₂) (cod'.inst a₁'₂) :=
                      .appDF hdefd.left hdefcod.left hconvF hconvA hcodInst
                    have hresDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size a₁ cod) (cod'.inst a₁'₂) := by
                      rw [show ctx.size = n by simpa using hctx.size]
                      exact KExpr.subst1At_denotes hda₁ hdcod
                    obtain ⟨rt₁, rt₂, hdrt₁, hdrt₂, hconvT⟩ := ih.convType hΓ hctx hct
                    obtain rfl := hresDen.unique_of_noProj (noRecConvType_noProj hct).1 hdrt₁
                    obtain rfl := hT.unique_of_noProj (noRecConvType_noProj hct).2 hdrt₂
                    exact ⟨e₁', e₂', hde₁, hde₂, hdef₁.trans ((hconvT.conv happ).trans hdef₂.symm)⟩
                  | _ => cases h
            | _ => cases h
          | _ => cases h

private theorem noRecConvType_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t₁ t₂ : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecConvType kE₀ kI ℓ (fuel + 1) ctx t₁ t₂ = true →
      ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
        TypeEqNoRec E₀ I Γ t₁' t₂' := by
  intro n ctx Γ t₁ t₂ hΓ hctx h
  let E' := E₀.snoc (.inductive I)
  simp only [noRecConvType, Bool.and_eq_true] at h
  obtain ⟨⟨_, _⟩, h⟩ := h
  cases hw₁ : noRecWhnfType kE₀ kI ℓ fuel ctx t₁ with
  | none => rw [hw₁] at h; cases h
  | some p₁ =>
    rcases p₁ with ⟨w₁, fl₁⟩
    rw [hw₁] at h
    cases hw₂ : noRecWhnfType kE₀ kI ℓ fuel ctx t₂ with
    | none => rw [hw₂] at h; cases h
    | some p₂ =>
      rcases p₂ with ⟨w₂, fl₂⟩
      rw [hw₂] at h
      obtain ⟨t₁', w₁', rl₁, hdt₁, hdw₁, _, hdef₁⟩ := ih.whnfType hΓ hctx hw₁
      obtain ⟨t₂', w₂', rl₂, hdt₂, hdw₂, _, hdef₂⟩ := ih.whnfType hΓ hctx hw₂
      by_cases hbeq : (w₁ == w₂) = true
      · have heq := KExpr.eq_of_beq hbeq
        subst heq
        obtain rfl := hdw₁.unique_of_noProj (noRecWhnfType_noProj hw₁).2 hdw₂
        exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        cases w₁ with
        | sort l₁ =>
          cases w₂ with
          | sort l₂ =>
            dsimp only at h
            cases hdw₁ with | sort hl₁ =>
            cases hdw₂ with | sort hl₂ =>
            have hleq := kLevelEq_sound h hl₁ hl₂
            rw [hleq] at hdef₁
            exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
          | _ => cases h
        | ind p₁ s₁ ls₁ ps₁ is₁ =>
          cases w₂ with
          | ind p₂ s₂ ls₂ ps₂ is₂ =>
            dsimp only at h
            split at h; swap; cases h
            rename_i hhd
            simp only [beq_iff_eq] at hhd
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hlsEq⟩, hpsSz⟩, hisSz⟩ := hhd
            cases hdw₁ with | @ind _ _ _ _ _ _ _ _ rls₁ ps₁' hs₁ is₁' hlu₁ hfls₁ hdfls₁ hps₁ hdps₁ his₁ hdis₁ =>
            cases hdw₂ with | @ind _ _ _ _ _ _ _ _ rls₂ ps₂' hs₂ is₂' hlu₂ hfls₂ hdfls₂ hps₂ hdps₂ his₂ hdis₂ =>
            have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
            cases hpair
            have hls' := kLevelsEq_sound hlsEq hfls₁ hfls₂ hdfls₁ hdfls₂
            split at h
            · rename_i hsyn
              simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hsyn
              have hps' : ps₁' = ps₂' := by
                funext p
                have hp := hsyn.1 p.val (by omega)
                simp only [Array.getElem?_eq_getElem (show p.val < ps₁.size by omega),
                  Array.getElem?_eq_getElem (show p.val < ps₂.size by omega), Option.getD_some] at hp
                exact (hdps₁ p).unique_of_noProj (noProj_ind_param (noRecWhnfType_noProj hw₁).2 p.val _) (hp ▸ hdps₂ p)
              have his' : is₁' = is₂' := by
                funext i
                have hi := hsyn.2 i.val (by omega)
                simp only [Array.getElem?_eq_getElem (show i.val < is₁.size by omega),
                  Array.getElem?_eq_getElem (show i.val < is₂.size by omega), Option.getD_some] at hi
                exact (hdis₁ i).unique_of_noProj (noProj_ind_index (noRecWhnfType_noProj hw₁).2 i.val _) (hi ▸ hdis₂ i)
              rw [hls', hps', his'] at hdef₁
              exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
            · -- convertible params/indices via `noRecConvTeleArgs`
              unfold getNoRecIndHeader at h
              by_cases hself : p₁ = kE₀.size
              · subst hself
                simp only [beq_self_eq_true, ↓reduceIte] at h
                split at h; swap; cases h
                cases hidx : kI.indices[s₁]? with
                | none => rw [hidx] at h; cases h
                | some idxTele =>
                  rw [hidx] at h
                  simp only [Bool.and_eq_true] at h
                  obtain ⟨hcp, hci⟩ := h
                  have hluSelf : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
                    rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ (.inductive ι)
                  have hpair2 := Option.some.inj (hlu₁.symm.trans hluSelf)
                  cases hpair2
                  have hidxEq : idxTele = kI.indices[s₁]'(by rw [hHdr.indicesSize]; exact hs₁) := by
                    rw [Array.getElem?_eq_getElem (by rw [hHdr.indicesSize]; exact hs₁), Option.some.injEq] at hidx
                    exact hidx.symm
                  subst hidxEq
                  obtain ⟨hpsSz₁, hpsSz₂, ps₁'', ps₂'', hdps₁'', hdps₂'', hpsConv⟩ :=
                    ih.convTeleArgs (a := 0) (prefixArgs := #[]) hΓ hctx hfls₁ hdfls₁ rfl (fun v => v.elim0)
                      (hHdr.params.map (E₂ := E') (.step .refl)).castZero hcp
                  have hps1eq : ps₁'' = ps₁' := funext fun p => (hdps₁'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).1 (hdps₁ p)
                  have hps2eq : ps₂'' = ps₂' := funext fun p => (hdps₂'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).2 (hdps₂ p)
                  subst ps₁''; subst ps₂''
                  obtain ⟨hisSz₁, hisSz₂, is₁'', is₂'', hdis₁'', hdis₂'', hisConv⟩ :=
                    ih.convTeleArgs hΓ hctx hfls₁ hdfls₁ hps₁ hdps₁
                      ((hHdr.indices ⟨s₁, hs₁⟩).map (E₂ := E') (.step .refl)) hci
                  have his1eq : is₁'' = is₁' := funext fun i => (hdis₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).1 (hdis₁ i)
                  have his2eq : is₂'' = is₂' := funext fun i => (hdis₂'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).2 (hdis₂ i)
                  subst is₁''; subst is₂''
                  have hpsConv' : ∀ p, DefeqNoRec E₀ I Γ (ps₁' p) (ps₂' p) ((E'.get .here).block.paramType (fun j => ⟦rls₁ j⟧) ps₁' p) := by
                    intro p; have hp := hpsConv p; rw [proj_castZero_subst_append_elim0] at hp; exact hp
                  have hind : DefeqNoRec E₀ I Γ (.ind .here ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' is₁') (.ind .here ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' is₂')
                      (.sort ((E'.get .here).block.level{fun j => (⟦rls₁ j⟧ : Level ℓ)})) :=
                    .indDF hpsConv' hisConv rfl
                  rw [← hls'] at hdef₂
                  exact ⟨t₁', t₂', hdt₁, hdt₂,
                    (TypeEqR.ofDefEq hdef₁).trans ((TypeEqR.ofDefEq hind).trans (TypeEqR.ofDefEq hdef₂).symm)⟩
              · simp only [beq_iff_eq.not.mpr hself, Bool.false_eq_true, ↓reduceIte] at h
                cases hke : kE₀[p₁]? with
                | none => rw [hke] at h; cases h
                | some ent =>
                  rw [hke] at h
                  cases ent with
                  | «inductive» kIa =>
                    dsimp only at h
                    split at h; swap; cases h
                    cases hidx : kIa.indices[s₁]? with
                    | none => rw [hidx] at h; cases h
                    | some idxTele =>
                      rw [hidx] at h
                      simp only [Bool.and_eq_true] at h
                      obtain ⟨hcp, hci⟩ := h
                      obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
                      have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
                      have hpair2 := Option.some.inj (hlu₁.symm.trans hlu')
                      cases hpair2
                      have hidxEq : idxTele = kIa.indices[s₁]'(by rw [hdena.indicesSize]; exact hs₁) := by
                        rw [Array.getElem?_eq_getElem (by rw [hdena.indicesSize]; exact hs₁), Option.some.injEq] at hidx
                        exact hidx.symm
                      subst hidxEq
                      have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
                        dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
                      obtain ⟨hpsSz₁, hpsSz₂, ps₁'', ps₂'', hdps₁'', hdps₂'', hpsConv⟩ :=
                        ih.convTeleArgs (a := 0) (prefixArgs := #[]) hΓ hctx hfls₁ hdfls₁ rfl (fun v => v.elim0)
                          (hdena.params.map (E₂ := E') (.step .refl)).castZero hcp
                      have hps1eq : ps₁'' = ps₁' := funext fun p => (hdps₁'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).1 (hdps₁ p)
                      have hps2eq : ps₂'' = ps₂' := funext fun p => (hdps₂'' p).unique_of_noProj (noRecConvTeleArgs_noProj hcp p.val (hpsSz₁.symm ▸ p.isLt) (hpsSz₂.symm ▸ p.isLt)).2 (hdps₂ p)
                      subst ps₁''; subst ps₂''
                      obtain ⟨hisSz₁, hisSz₂, is₁'', is₂'', hdis₁'', hdis₂'', hisConv⟩ :=
                        ih.convTeleArgs hΓ hctx hfls₁ hdfls₁ hps₁ hdps₁
                          ((hdena.indices ⟨s₁, hs₁⟩).map (E₂ := E') (.step .refl)) hci
                      have his1eq : is₁'' = is₁' := funext fun i => (hdis₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).1 (hdis₁ i)
                      have his2eq : is₂'' = is₂' := funext fun i => (hdis₂'' i).unique_of_noProj (noRecConvTeleArgs_noProj hci i.val (hisSz₁.symm ▸ i.isLt) (hisSz₂.symm ▸ i.isLt)).2 (hdis₂ i)
                      subst is₁''; subst is₂''
                      have hpsConv' : ∀ p, DefeqNoRec E₀ I Γ (ps₁' p) (ps₂' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls₁ j⟧) ps₁' p) := by
                        intro p; have hp := hpsConv p; rw [proj_castZero_subst_append_elim0] at hp; rw [hblk]; exact hp
                      have hisConv' : ∀ i, DefeqNoRec E₀ I Γ (is₁' i) (is₂' i) ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls₁ j⟧) ⟨s₁, hs₁⟩ ps₁' is₁' i) := by
                        intro i; rw [hblk]; exact hisConv i
                      have hind : DefeqNoRec E₀ I Γ (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₁' is₁') (.ind (.there ηa) ⟨s₁, hs₁⟩ (fun j => ⟦rls₁ j⟧) ps₂' is₂')
                          (.sort ((E'.get (.there ηa)).block.level{fun j => (⟦rls₁ j⟧ : Level ℓ)})) :=
                        .indDF hpsConv' hisConv' trivial
                      rw [← hls'] at hdef₂
                      exact ⟨t₁', t₂', hdt₁, hdt₂,
                        (TypeEqR.ofDefEq hdef₁).trans ((TypeEqR.ofDefEq hind).trans (TypeEqR.ofDefEq hdef₂).symm)⟩
                  | _ => cases h
          | _ => cases h
        | quot p₁ l₁ α₁ r₁ =>
          cases w₂ with
          | quot p₂ l₂ α₂ r₂ =>
            dsimp only at h
            split at h; swap; cases h
            rename_i hhd
            simp only [beq_iff_eq] at hhd
            obtain ⟨rfl, hlEq⟩ := hhd
            cases hke : kE₀[p₁]? with
            | none => rw [hke] at h; cases h
            | some ent =>
              rw [hke] at h
              cases ent with
              | quot eqPos qr =>
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨_, hcα⟩, hcr⟩ := h
                cases hdw₁ with | @quot _ _ _ _ _ rl₁' _ _ α₁' r₁' hlu₁ hl₁ hα₁ hr₁ =>
                cases hdw₂ with | @quot _ _ _ _ _ rl₂' _ _ α₂' r₂' hlu₂ hl₂ hα₂ hr₂ =>
                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                cases hpair
                have hl' := kLevelEq_sound hlEq hl₁ hl₂
                obtain ⟨ηq, hluq, _⟩ := hkE₀.getQuot hke
                have hluq' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hluq
                have hpair2 := Option.some.inj (hlu₁.symm.trans hluq')
                cases hpair2
                obtain ⟨α₁'₂, α₂'₂, hdα₁₂, hdα₂₂, hconvα⟩ := ih.convAt hΓ hctx (.sort hl₁) hcα
                have hα1eq := hdα₁₂.unique_of_noProj (noRecConvAt_noProj hcα).1 hα₁; subst α₁'₂
                have hα2eq := hdα₂₂.unique_of_noProj (noRecConvAt_noProj hcα).2.1 hα₂; subst α₂'₂
                have hrelDen : KExpr.Denotes E' ℓ n (kQuotRelTypeExpr.instSubst #[l₁] #[α₁] 0) (Quot.relType α₁') :=
                  kQuotRelTypeExpr_instSubst_denotes hl₁ hα₁
                obtain ⟨r₁'₂, r₂'₂, hdr₁₂, hdr₂₂, hconvr⟩ := ih.convAt hΓ hctx hrelDen hcr
                have hr1eq := hdr₁₂.unique_of_noProj (noRecConvAt_noProj hcr).1 hr₁; subst r₁'₂
                have hr2eq := hdr₂₂.unique_of_noProj (noRecConvAt_noProj hcr).2.1 hr₂; subst r₂'₂
                have hq : DefeqNoRec E₀ I Γ (.quot (.there ηq) ⟦rl₁'⟧ α₁' r₁') (.quot (.there ηq) ⟦rl₁'⟧ α₂' r₂') (.sort (qr.level ⟦rl₁'⟧)) :=
                  .quotDF hconvα hconvr trivial
                rw [← hl'] at hdef₂
                exact ⟨t₁', t₂', hdt₁, hdt₂,
                  (TypeEqR.ofDefEq hdef₁).trans ((TypeEqR.ofDefEq hq).trans (TypeEqR.ofDefEq hdef₂).symm)⟩
              | _ => cases h
          | _ => cases h
        | forallE d₁ b₁ =>
          cases w₂ with
          | forallE d₂ b₂ =>
            dsimp only at h
            simp only [Bool.and_eq_true] at h
            obtain ⟨hd_c, hb_c⟩ := h
            cases hdw₁ with | forallE hd₁ hb₁ =>
            cases hdw₂ with | forallE hd₂ hb₂ =>
            obtain ⟨d₁', d₂', hdd₁, hdd₂, hconvD⟩ := ih.convType hΓ hctx hd_c
            obtain rfl := hdd₁.unique_of_noProj (noRecConvType_noProj hd_c).1 hd₁
            obtain rfl := hdd₂.unique_of_noProj (noRecConvType_noProj hd_c).2 hd₂
            have ⟨ud₁, hd₁_ty⟩ := hconvD.left
            have hΓd₁ : CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ.snoc d₁') := .snoc hΓ ⟨ud₁, hd₁_ty⟩
            have hctx_d₁ := hctx.snoc hd₁
            obtain ⟨b₁', b₂', hdb₁, hdb₂, hconvB⟩ := ih.convType hΓd₁ hctx_d₁ hb_c
            obtain rfl := hdb₁.unique_of_noProj (noRecConvType_noProj hb_c).1 hb₁
            obtain rfl := hdb₂.unique_of_noProj (noRecConvType_noProj hb_c).2 hb₂
            have hpi1 := TypeEqR.forallE_cod hd₁_ty hconvB
            have ⟨ub₂, hb₂_ty⟩ := hconvB.right
            have hpi2 := TypeEqR.forallE_dom hconvD hb₂_ty
            exact ⟨t₁', t₂', hdt₁, hdt₂,
              (TypeEqR.ofDefEq hdef₁).trans ((hpi1.trans hpi2).trans (TypeEqR.ofDefEq hdef₂).symm)⟩
          | _ => cases h
        | _ => cases h

-- `noRecInferWhnf_step` discharges all 14 `KExpr` constructors (including primary/auxiliary `.recr` and quotient heads) in one mutual step.
private theorem noRecInferWhnf_const {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos : Nat} {fls : Array FLevel} {w ty : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.const pos fls) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.const pos fls) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hke : kE₀[pos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «axiom» nlevels cty =>
      simp only at h
      by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
        obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
        have hwf := hE₀.constEntryWF η
        obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
        have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
          have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
          simpa [E', snoc_constType_there, Expr.wkClosed] using h1
        have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          rw [hctx.size]
          have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
          simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
        exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          htyDen', .constDF hct1 trivial, hct1⟩
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    | «theorem» nlevels cty =>
      simp only at h
      by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
        obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
        have hwf := hE₀.constEntryWF η
        obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
        have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
          have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
          simpa [E', snoc_constType_there, Expr.wkClosed] using h1
        have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          rw [hctx.size]
          have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
          simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
        exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          htyDen', .constDF hct1 trivial, hct1⟩
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    | «opaque» nlevels cty =>
      simp only at h
      by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
        obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
        have hwf := hE₀.constEntryWF η
        obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
        have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
          have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
          simpa [E', snoc_constType_there, Expr.wkClosed] using h1
        have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          rw [hctx.size]
          have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
          simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
        exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
          htyDen', .constDF hct1 trivial, hct1⟩
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    | «def» nlevels cty cval height =>
      simp only at h
      by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
        obtain ⟨η, hlu, htyDen, hvalDen⟩ := hkE₀.getDef hke
        have hwf := hE₀.constEntryWF η
        obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
        have hdv0 := hwf.defValue (Γ := .nil) (fun j => ⟦rls j⟧)
        have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
          have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
          simpa [E', snoc_constType_there, Expr.wkClosed] using h1
        have hdv1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          have h1 := (Defeq.toNoRec (I := I) hdv0).wkClosed (Γ := Γ)
          simpa [E', snoc_constType_there, snoc_defValue_there, Expr.wkClosed] using h1
        have hdelta : DefeqNoRec E₀ I Γ (.const (.there η) (fun j => ⟦rls j⟧))
            (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) :=
          .delta hct1 hdv1 trivial
        have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
            (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          rw [hctx.size]
          have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
          simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
        have hvalDen' : KExpr.Denotes E' ℓ n ((cval.instSubst fls #[] 0).lift 0 ctx.size)
            (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)})) := by
          rw [hctx.size]
          have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (hvalDen.map (E₂ := E') (.step .refl)))
          simpa [E', snoc_defValue_there, Env.Prefix.sigs] using h1
        cases reduce with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            htyDen', .constDF hct1 trivial, hct1⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx ((cval.instSubst fls #[] 0).lift 0 ctx.size) ((cty.instSubst fls #[] 0).lift 0 ctx.size) with
          | none =>
            rw [hwa] at h
            simp only [pure] at h
            by_cases hnpV : ((cval.instSubst fls #[] 0).lift 0 ctx.size).noProj = true
            · simp only [hnpV, ↓reduceIte] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨.const (.there η) (fun j => ⟦rls j⟧), _, _, u,
                .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls, hvalDen', htyDen', hdelta, hct1⟩
            · simp only [hnpV] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
                .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
                .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
                htyDen', .constDF hct1 trivial, hct1⟩
          | some w₀ =>
            rw [hwa] at h
            simp only [pure] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨v'₂, w', hdv₂, hdw, hdefW⟩ := ih.whnfAt hΓ hctx htyDen' hwa
            obtain rfl := hvalDen'.unique_of_noProj (noRecWhnfAt_noProj hwa).1 hdv₂
            exact ⟨.const (.there η) (fun j => ⟦rls j⟧), w', _, u,
              .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls, hdw, htyDen', hdelta.trans hdefW, hct1⟩
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    | _ => cases h


private theorem noRecInferWhnf_ind {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos s : Nat} {fls : Array FLevel} {ps is : Array KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.ind pos s fls ps is) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.ind pos s fls ps is) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  simp only [getNoRecIndHeader] at h
  by_cases hself : pos = kE₀.size
  · subst hself
    simp only [beq_self_eq_true, ↓reduceIte] at h
    by_cases hv : (fls.size == kI.nlevels && checkLevelsValid ℓ fls) = true
    · simp only [hv, guard, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨hflsSz, hflsVal⟩ := hv
      have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hHdr.nlevelsEq
      obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
      cases hidx : kI.indices[s]? with
      | none => rw [hidx] at h; cases h
      | some idxTele =>
        rw [hidx, Option.bind_some] at h
        have hs : s < ι.nsorts := by
          have : s < kI.indices.size := by
            by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
          rw [hHdr.indicesSize] at this; exact this
        rw [Array.getElem?_eq_getElem (by rw [hHdr.indicesSize]; exact hs), Option.some.injEq] at hidx
        subst hidx
        by_cases hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kI.params ps = true
        · simp only [hchkP, ↓reduceIte] at h
          by_cases hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps (kI.indices[s]'(by rw [hHdr.indicesSize]; exact hs)) is = true
          · simp only [hchkI, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hlu : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
              rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ (.inductive ι)
            obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
              hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hHdr.params.map (E₂ := E') (.step .refl)).castZero hchkP
            obtain ⟨hisSz, is', hdis, hisTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
              ((hHdr.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) hchkI
            obtain ⟨rlI, hrlI, heqI⟩ := hHdr.level
            have hlvEq : ((E'.get .here).block.level : Level ι.nlevels){fun j => (⟦rls j⟧ : Level ℓ)} =
                (⟦rlI.inst rls⟧ : Level ℓ) := by
              change I.level{fun j => (⟦rls j⟧ : Level ℓ)} = _
              rw [← heqI]; exact (Level.mk_inst rls rlI).symm
            have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get .here).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
              intro p
              have hp := hpsTy p
              rw [proj_castZero_subst_append_elim0] at hp
              exact hp
            have hisTy' : ∀ i, DefeqNoRec E₀ I Γ (is' i) (is' i) ((E'.get .here).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps' is' i) := by
              intro i
              exact hisTy i
            refine ⟨.ind .here ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
              .ind .here ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
              .sort ⟦rlI.inst rls⟧, .succ ⟦rlI.inst rls⟧,
              .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
              .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
              .sort (hrlI.inst hflsSz' hdrls), ?_, .sortDF⟩
            rw [← hlvEq]
            exact .indDF hpsTy' hisTy' rfl
          · simp only [Bool.not_eq_true] at hchkI; simp [hchkI] at h
        · simp only [Bool.not_eq_true] at hchkP; simp [hchkP] at h
    · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
  · simp only [beq_iff_eq.not.mpr hself, Bool.false_eq_true, ↓reduceIte] at h
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | «inductive» kIa =>
        simp only at h
        by_cases hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
          have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          cases hidx : kIa.indices[s]? with
          | none => rw [hidx] at h; cases h
          | some idxTele =>
            rw [hidx, Option.bind_some] at h
            have hs : s < ιa.nsorts := by
              have : s < kIa.indices.size := by
                by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
              rw [hdena.indicesSize] at this; exact this
            rw [Array.getElem?_eq_getElem (by rw [hdena.indicesSize]; exact hs), Option.some.injEq] at hidx
            subst hidx
            by_cases hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps = true
            · simp only [hchkP, ↓reduceIte] at h
              by_cases hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps (kIa.indices[s]'(by rw [hdena.indicesSize]; exact hs)) is = true
              · simp only [hchkI, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
                obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
                  hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
                obtain ⟨hisSz, is', hdis, hisTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
                  ((hdena.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) hchkI
                obtain ⟨rlIa, hrlIa, heqIa⟩ := hdena.level
                have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
                  dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
                have hlvEq : ((E'.get (.there ηa)).block.level : Level ιa.nlevels){fun j => (⟦rls j⟧ : Level ℓ)} =
                    (⟦rlIa.inst rls⟧ : Level ℓ) := by
                  rw [hblk]
                  simp only [Inductive.map, ← heqIa]; exact (Level.mk_inst rls rlIa).symm
                have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
                  intro p
                  have hp := hpsTy p
                  rw [proj_castZero_subst_append_elim0] at hp
                  rw [hblk]; exact hp
                have hisTy' : ∀ i, DefeqNoRec E₀ I Γ (is' i) (is' i) ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps' is' i) := by
                  intro i
                  rw [hblk]; exact hisTy i
                refine ⟨.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                  .ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                  .sort ⟦rlIa.inst rls⟧, .succ ⟦rlIa.inst rls⟧,
                  .ind hs hlu' hflsSz' hdrls hpsSz hdps hisSz hdis,
                  .ind hs hlu' hflsSz' hdrls hpsSz hdps hisSz hdis,
                  .sort (hrlIa.inst hflsSz' hdrls), ?_, .sortDF⟩
                rw [← hlvEq]
                exact .indDF hpsTy' hisTy' trivial
              · simp only [Bool.not_eq_true] at hchkI; simp [hchkI] at h
            · simp only [Bool.not_eq_true] at hchkP; simp [hchkP] at h
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | _ => cases h


private theorem noRecInferWhnf_ctor {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos s c : Nat} {fls : Array FLevel} {ps fds recFds : Array KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.ctor pos s c fls ps fds recFds) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.ctor pos s c fls ps fds recFds) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hke : kE₀[pos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kIa =>
      simp only at h
      by_cases hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
        have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
        cases hcs : kIa.ctors[s]? with
        | none => rw [hcs] at h; cases h
        | some cs =>
          rw [hcs, Option.bind_some] at h
          have hs : s < ιa.nsorts := by
            have : s < kIa.ctors.size := by
              by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hcs; cases hcs
            rw [hdena.ctorsSize] at this; exact this
          rw [Array.getElem?_eq_getElem (by rw [hdena.ctorsSize]; exact hs), Option.some.injEq] at hcs
          subst hcs
          cases hkc : (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs))[c]? with
          | none => rw [hkc] at h; cases h
          | some kc =>
            rw [hkc, Option.bind_some] at h
            have hc : c < ιa.nctors ⟨s, hs⟩ := by
              have : c < (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs)).size := by
                by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hkc; cases hkc
              rw [hdena.ctorsRow ⟨s, hs⟩] at this; exact this
            rw [Array.getElem?_eq_getElem (by rw [hdena.ctorsRow ⟨s, hs⟩]; exact hc), Option.some.injEq] at hkc
            subst hkc
            set kc := (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs))[c]'(by rw [hdena.ctorsRow ⟨s, hs⟩]; exact hc)
            have hcden := hdena.ctors ⟨s, hs⟩ ⟨c, hc⟩
            have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
              dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
            obtain ⟨hchkP, h⟩ := guard_bind_some h
            obtain ⟨hfdsSz, h⟩ := guard_bind_some h
            obtain ⟨hrecSz, h⟩ := guard_bind_some h
            obtain ⟨hordAll, h⟩ := guard_bind_some h
            obtain ⟨hrecAll, h⟩ := guard_bind_some h
            simp only [beq_iff_eq] at hfdsSz hrecSz
            have hfdsSz' : fds.size = (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := hfdsSz.trans hcden.ordinarySize
            have hrecSz' : recFds.size = (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hrecSz.trans hcden.recursiveSize
            have hsI : s < kIa.indices.size := by rw [hdena.indicesSize]; exact hs
            simp only [Array.getElem?_eq_getElem hsI, Option.bind_some] at h
            obtain ⟨htgtChk, h⟩ := guard_bind_some h
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
            obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
              hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
            have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
              intro p
              have hp := hpsTy p
              rw [proj_castZero_subst_append_elim0] at hp
              rw [hblk]; exact hp
            -- Check ordinary fields inductively
            simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Option.isSome_iff_exists] at hordAll hrecAll
            have hordAux : ∀ k (hk : k ≤ (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields),
                ∃ (fds' : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
                  (fLs : Fin k → Level ℓ),
                  (∀ f : Fin k, KExpr.Denotes E' ℓ n (fds[f.val]'(by omega)) (fds' f)) ∧
                  (∀ f : Fin k,
                    DefeqNoRec E₀ I Γ (fds' f) (fds' f)
                      (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                        ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))) ∧
                  (∀ f : Fin k,
                    DefeqNoRec E₀ I Γ
                      (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                        ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))
                      (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                        ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))
                      (.sort (fLs f))) := by
              intro k
              induction k with
              | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun f => f.elim0, fun f => f.elim0, fun f => f.elim0⟩
              | succ k ihk =>
                intro hk
                obtain ⟨prev', prevLs, hdprev, htyprev, hsortprev⟩ := ihk (by omega)
                have hk_lt : k < kc.ordinary.size := by rw [hcden.ordinarySize]; omega
                obtain ⟨hck, ⟨⟨wfk, flfk⟩, hwf_k⟩⟩ := hordAll k hk_lt
                have hkf_get : (kc.ordinary[k]?.getD default) = kc.ordinary[k]'hk_lt := by
                  simp [Array.getElem?_eq_getElem hk_lt]
                have hfd_get : (fds[k]?.getD default) = fds[k]'(by omega) := by
                  simp [Array.getElem?_eq_getElem (show k < fds.size by omega)]
                rw [hkf_get] at hck hwf_k
                rw [hfd_get] at hck
                have hcatSz : (ps ++ fds.extract 0 k).size = ιa.nparams + k := by
                  simp [hpsSz, Array.size_extract]; omega
                have hcatDen : ∀ v : Fin (ιa.nparams + k),
                    KExpr.Denotes E' ℓ n ((ps ++ fds.extract 0 k)[v.val]'(hcatSz.symm ▸ v.isLt))
                      (Fin.append ps' prev' v) := by
                  intro v
                  cases v using Fin.addCases with
                  | left p =>
                    simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]
                    exact hdps p
                  | right q =>
                    have hge : ps.size ≤ ιa.nparams + q.val := by omega
                    simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
                    simpa [show 0 + (ιa.nparams + q.val - ps.size) = q.val by omega] using hdprev q
                have hfDen : KExpr.Denotes E' ℓ n
                    ((kc.ordinary[k]'hk_lt).type.instSubst fls (ps ++ fds.extract 0 k) 0)
                    (Expr.subst (Fin.append ps' prev')
                      ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨k, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)})) := by
                  have h1 := ((hcden.ordinary ⟨k, by omega⟩).type).map (E₂ := E') (.step .refl)
                  have h2 := KExpr.instSubst0_denotes hflsSz' hdrls hcatSz hcatDen h1
                  rw [hblk]; exact h2
                obtain ⟨ek, hdek, htyk⟩ := ih.check hΓ hctx hfDen hck
                obtain ⟨ft', _, rlk, hdft', _, _, hdefk⟩ := ih.whnfType hΓ hctx hwf_k
                obtain rfl := hfDen.unique_of_noProj (noRecWhnfType_noProj hwf_k).1 hdft'
                let next' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
                  fun f => if h : f.val < k then prev' ⟨f.val, h⟩ else ek
                let nextLs : Fin (k + 1) → Level ℓ :=
                  fun f => if h : f.val < k then prevLs ⟨f.val, h⟩ else ⟦rlk⟧
                refine ⟨next', nextLs, ?_, ?_, ?_⟩
                · intro f; dsimp only [next']; split
                  · rename_i hlt; exact hdprev ⟨f.val, hlt⟩
                  · rename_i hge; simpa [show f.val = k by omega] using hdek
                · intro f; dsimp only [next']; split
                  · rename_i hlt
                    have hfn : (fun prev : Fin f.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
                        (fun prev : Fin f.val => prev' ⟨prev.val, by omega⟩) := funext fun prev => by simp [show prev.val < k by omega]
                    simpa [hfn] using htyprev ⟨f.val, hlt⟩
                  · rename_i hge
                    rcases f with ⟨fv, hfv⟩
                    have heq : fv = k := by simp only at hge; omega
                    subst heq
                    have hfn' : (fun prev : Fin fv => if h : prev.val < fv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
                      funext fun prev => by simp [prev.isLt]
                    simpa [hfn'] using htyk
                · intro f; dsimp only [next', nextLs]; split
                  · rename_i hlt
                    have hfn : (fun prev : Fin f.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
                        (fun prev : Fin f.val => prev' ⟨prev.val, by omega⟩) := funext fun prev => by simp [show prev.val < k by omega]
                    simpa [hfn] using hsortprev ⟨f.val, hlt⟩
                  · rename_i hge
                    rcases f with ⟨fv, hfv⟩
                    have heq : fv = k := by simp only at hge; omega
                    subst heq
                    have hfn' : (fun prev : Fin fv => if h : prev.val < fv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
                      funext fun prev => by simp [prev.isLt]
                    simpa [hfn'] using hdefk.left
            obtain ⟨fds', fieldLs, hdfds, hfdsTy, hfdsSort⟩ := hordAux _ le_rfl
            -- Recursive fields
            have hcatFullSz : (ps ++ fds).size = ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by
              simp [hpsSz, hfdsSz']
            have hcatFullDen : ∀ v : Fin (ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields),
                KExpr.Denotes E' ℓ n ((ps ++ fds)[v.val]'(hcatFullSz.symm ▸ v.isLt))
                  (Fin.append ps' fds' v) := by
              intro v
              cases v using Fin.addCases with
              | left p =>
                simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]
                exact hdps p
              | right f =>
                have hge : ps.size ≤ ιa.nparams + f.val := by omega
                simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
                simpa [show ιa.nparams + f.val - ps.size = f.val by omega] using hdfds f
            have hrecAll' : ∀ f : Fin (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
                ∃ (rf' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : Level ℓ),
                  KExpr.Denotes E' ℓ n (recFds[f.val]'(hrecSz'.symm ▸ f.isLt)) rf' ∧
                  DefeqNoRec E₀ I Γ rf' rf'
                    ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                      (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds')) ∧
                  DefeqNoRec E₀ I Γ
                    ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                      (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds'))
                    ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                      (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds'))
                    (.sort rl) := by
              intro f
              have hf_lt : f.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
              obtain ⟨hck, ⟨⟨_, flf⟩, hwf_f⟩⟩ := hrecAll f.val hf_lt
              have hkrf_get : (kc.recursive[f.val]?.getD default) = kc.recursive[f.val]'hf_lt := by
                simp [Array.getElem?_eq_getElem hf_lt]
              have hrf_get : (recFds[f.val]?.getD default) = recFds[f.val]'(hrecSz'.symm ▸ f.isLt) := by
                simp [Array.getElem?_eq_getElem (show f.val < recFds.size by omega)]
              rw [hkrf_get] at hck hwf_f
              rw [hrf_get] at hck
              have hdena' : KInductive.Denotes E' (.there ηa) kIa (E'.get (.there ηa)).block := by
                rw [hblk]; exact hdena.map (E₂ := E') (.step .refl)
              obtain ⟨rfE', hrfEDen, hrfEEq⟩ := kRecFieldTypeExpr_spec hlu' hdena'
                (s := ⟨s, hs⟩) (c := ⟨c, hc⟩) f (fun j => ⟦rls j⟧) ps' fds'
              have hrfEDen0 : KExpr.Denotes E' ιa.nlevels (ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
                  (kRecFieldTypeExpr pos kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)) rfE' := by
                simpa [kc, hcden.ordinarySize] using hrfEDen
              have hrfEDen' := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen hrfEDen0
              rw [hrfEEq] at hrfEDen'
              obtain ⟨rf', hdrf', htyrf'⟩ := ih.check hΓ hctx hrfEDen' hck
              obtain ⟨rt', _, rlf, hdrt', _, _, hdefrt⟩ := ih.whnfType hΓ hctx hwf_f
              obtain rfl := hrfEDen'.unique_of_noProj (noRecWhnfType_noProj hwf_f).1 hdrt'
              exact ⟨rf', ⟦rlf⟧, hdrf', htyrf', hdefrt.left⟩
            choose recFds' recFieldLs hdrec hrecTy hrecSort using hrecAll'
            -- Target indices checked against `kIa.indices[s]` → `indDF` gives exact return type sort!
            obtain ⟨htgtSz, tgtIs', hdtgt, htgtTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
              ((hdena.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) htgtChk
            have htgtEq : tgtIs' = (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') := by
              funext i
              have h1 := (hcden.targetIndices i).map (E₂ := E') (.step .refl)
              have h2 := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen h1
              have h3 := hdtgt i
              simp only [Array.getElem_map] at h3
              have h4 := h3.unique_of_noProj (by simpa [Array.getElem_map] using noRecCheckTeleArgs_noProj htgtChk i.val (htgtSz.symm ▸ i.isLt)) h2
              rw [hblk]; exact h4
            subst htgtEq
            have htgtTy' : ∀ i, DefeqNoRec E₀ I Γ
                ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i)
                ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i)
                ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps'
                  (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i) := by
              intro i
              have h := htgtTy i
              convert h using 1
              rw [Inductive.indexType]
              have hidxEq : ((E'.get (.there ηa)).block.indices ⟨s, hs⟩) = ((E₀.get ηa).block.indices ⟨s, hs⟩).map (.step .refl) := by
                rw [hblk]; rfl
              rw [hidxEq]; rfl
            have hretSort : DefeqNoRec E₀ I Γ
                (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                  (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds'))
                (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                  (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds'))
                (.sort ((E'.get (.there ηa)).block.level{fun j => ⟦rls j⟧})) :=
              .indDF hpsTy' htgtTy' trivial
            have hretDen : KExpr.Denotes E' ℓ n
                (KExpr.ind pos s fls ps (kc.targetIndices.map fun ti => ti.instSubst fls (ps ++ fds) 0))
                (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                  (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds')) :=
              .ind hs hlu' hflsSz' hdrls hpsSz hdps htgtSz hdtgt
            refine ⟨.ctor (.there ηa) ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
              .ctor (.there ηa) ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
              _, _,
              .ctor hs hc hlu' hflsSz' hdrls hpsSz hdps hfdsSz' hdfds hrecSz' hdrec,
              .ctor hs hc hlu' hflsSz' hdrls hpsSz hdps hfdsSz' hdfds hrecSz' hdrec,
              hretDen,
              .ctorDF hpsTy' hfdsTy hrecTy hfdsSort hrecSort hretSort trivial,
              hretSort⟩
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    | _ => cases h


private theorem noRecInferWhnf_app {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {f a : KExpr} {w ty : KExpr}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.app f a) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.app f a) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hf : noRecInferWhnf kE₀ kI ℓ fuel reduce ctx f with
  | none => rw [hf] at h; cases h
  | some pf =>
    rcases pf with ⟨wf, tf⟩
    rw [hf, Option.bind_some] at h
    cases hwtf : noRecWhnfType kE₀ kI ℓ fuel ctx tf with
    | none => rw [hwtf] at h; cases h
    | some ptf =>
      rcases ptf with ⟨wtf, _⟩
      rw [hwtf, Option.bind_some] at h
      cases wtf with
      | forallE d cod =>
        dsimp only at h
        cases hd : noRecWhnfType kE₀ kI ℓ fuel ctx d with
        | none => rw [hd] at h; cases h
        | some pd =>
          rw [hd, Option.bind_some] at h
          cases hcod : noRecWhnfType kE₀ kI ℓ fuel (ctx.push d) cod with
          | none => rw [hcod] at h; cases h
          | some pcod =>
            rw [hcod, Option.bind_some] at h
            by_cases hca : noRecCheck kE₀ kI ℓ fuel ctx a d = true
            · simp only [hca, guard, ↓reduceIte] at h
              cases hres : noRecWhnfType kE₀ kI ℓ fuel ctx (KExpr.subst1At ℓ ctx.size a cod) with
              | none => rw [hres] at h; cases h
              | some _ =>
                rw [hres, Option.bind_some] at h
                obtain ⟨f', wf', tf', _, hdf, hdwf, hdtf, hdeff, _⟩ := ih.inferWhnf hΓ hctx hf
                obtain ⟨tf'₂, wtf', _, hdtf₂, hdwtf, _, hdefwtf⟩ := ih.whnfType hΓ hctx hwtf
                obtain rfl := hdtf.unique_of_noProj (noRecWhnfType_noProj hwtf).1 hdtf₂
                cases hdwtf with | forallE hdd hdcod =>
                obtain ⟨d'₂, _, rld, hdd₂, _, _, hdefd⟩ := ih.whnfType hΓ hctx hd
                obtain rfl := hdd₂.unique_of_noProj (noRecWhnfType_noProj hd).1 hdd
                have hΓd : CtxWFR E' .noRec (Γ.snoc d'₂) := .snoc hΓ ⟨⟦rld⟧, hdefd.left⟩
                obtain ⟨cod'₂, _, rlcod, hdcod₂, _, _, hdefcod⟩ := ih.whnfType hΓd (hctx.snoc hdd) hcod
                obtain rfl := hdcod₂.unique_of_noProj (noRecWhnfType_noProj hcod).1 hdcod
                obtain ⟨a', hda, hdefa⟩ := ih.check hΓ hctx hdd hca
                have hcodInst : DefeqNoRec E₀ I Γ (cod'₂.inst a') (cod'₂.inst a') (.sort ⟦rlcod⟧) :=
                  DefeqR.inst_congr hdefcod.left hdefa HeadRuleSet.noRec_quotRegular
                have happ : DefeqNoRec E₀ I Γ (.app f' a') (.app wf' a') (cod'₂.inst a') :=
                  .appDF hdefd.left hdefcod.left ((TypeEqR.ofDefEq hdefwtf).conv hdeff) hdefa hcodInst
                have hresDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size a cod) (cod'₂.inst a') := by
                  rw [show ctx.size = n by simpa using hctx.size]
                  exact KExpr.subst1At_denotes hda hdcod
                cases wf with
                | lam td body =>
                  by_cases hctd : noRecConvType kE₀ kI ℓ fuel ctx td d = true
                  · simp only [hctd, ↓reduceIte] at h
                    cases hbody : noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push td) body with
                    | none =>
                      rw [hbody] at h; simp only [pure] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                    | some pb =>
                      rcases pb with ⟨_, tb⟩
                      rw [hbody] at h
                      by_cases hctb : noRecConvType kE₀ kI ℓ fuel (ctx.push d) tb cod = true
                      · simp only [hctb, ↓reduceIte] at h
                        cases hdwf with | lam hdtd hdbody =>
                        obtain ⟨td'₂, d'₃, hdtd₂, hdd₃, hconvTd⟩ := ih.convType hΓ hctx hctd
                        obtain rfl := hdtd₂.unique_of_noProj (noRecConvType_noProj hctd).1 hdtd
                        obtain rfl := hdd₃.unique_of_noProj (noRecConvType_noProj hctd).2 hdd
                        have ⟨utd, htdSort⟩ := hconvTd.left
                        have hΓtd : CtxWFR E' .noRec (Γ.snoc td'₂) := .snoc hΓ ⟨utd, htdSort⟩
                        obtain ⟨body'₂, _, tb', utb, hdbody₂, _, hdtb, hdefbody, htbSort⟩ :=
                          ih.inferWhnf hΓtd (hctx.snoc hdtd) hbody
                        obtain rfl := hdbody₂.unique_of_noProj (noRecInferWhnf_noProj hbody).1 hdbody
                        obtain ⟨tb'₂, cod'₃, hdtb₂, hdcod₃, hconvTb⟩ := ih.convType hΓd (hctx.snoc hdd) hctb
                        obtain rfl := hdtb.unique_of_noProj (noRecConvType_noProj hctb).1 hdtb₂
                        obtain rfl := hdcod.unique_of_noProj (noRecConvType_noProj hctb).2 hdcod₃
                        have ha_td : DefeqNoRec E₀ I Γ a' a' td'₂ := hconvTd.symm.conv hdefa
                        have hbeta : DefeqNoRec E₀ I Γ (.app (.lam td'₂ body'₂) a') (body'₂.inst a') (tb'.inst a') :=
                          .beta htdSort htbSort hdefbody.left ha_td
                            (DefeqR.inst_congr htbSort ha_td HeadRuleSet.noRec_quotRegular)
                            (DefeqR.inst_congr hdefbody.left ha_td HeadRuleSet.noRec_quotRegular)
                        have htbInst : TypeEqNoRec E₀ I Γ (tb'.inst a') (cod'₂.inst a') :=
                          TypeEqR.inst_congr₂ hconvTb hdefa HeadRuleSet.noRec_quotRegular
                        have hstep : DefeqNoRec E₀ I Γ (.app f' a') (body'₂.inst a') (cod'₂.inst a') :=
                          happ.trans (htbInst.conv hbeta)
                        have hredDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size a body) (body'₂.inst a') := by
                          rw [show ctx.size = n by simpa using hctx.size]
                          exact KExpr.subst1At_denotes hda hdbody
                        cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx (KExpr.subst1At ℓ ctx.size a body) (KExpr.subst1At ℓ ctx.size a cod) with
                        | none =>
                          rw [hwa] at h; simp only [pure] at h
                          obtain ⟨rfl, rfl⟩ := h
                          exact ⟨.app f' a', body'₂.inst a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, hredDen, hresDen, hstep, hcodInst⟩
                        | some w₀ =>
                          rw [hwa] at h; simp only [pure] at h
                          obtain ⟨rfl, rfl⟩ := h
                          obtain ⟨red'₂, w', hdred₂, hdw', hdefW⟩ := ih.whnfAt hΓ hctx hresDen hwa
                          obtain rfl := hredDen.unique_of_noProj (noRecWhnfAt_noProj hwa).1 hdred₂
                          exact ⟨.app f' a', w', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, hdw', hresDen, hstep.trans hdefW, hcodInst⟩
                      · simp only [hctb, Bool.false_eq_true, ↓reduceIte, pure] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                  · simp only [hctd, Bool.false_eq_true, ↓reduceIte, pure] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                | _ =>
                  simp only [pure] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
            · simp only [Bool.not_eq_true] at hca; simp [hca, guard] at h
      | _ => cases h


private theorem kInductive_primaryMinorOffset_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kIa : KInductive}
    (hden : KInductive.Denotes E η kIa (E.get η).block) (k : Nat) :
    kIa.primaryMinorOffset k = ι.primaryMinorOffset k := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    simp only [KInductive.primaryMinorOffset, IndSig.primaryMinorOffset, ihk]
    by_cases hk : k < ι.nsorts
    · have hk' : k < kIa.ctors.size := by rw [hden.ctorsSize]; exact hk
      simp only [hk, ↓reduceDIte, Array.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, hden.ctorsRow ⟨k, hk⟩]
    · have hk' : ¬ k < kIa.ctors.size := by rw [hden.ctorsSize]; exact hk
      simp [hk, Array.getElem?_eq_none (Nat.le_of_not_lt hk')]

private theorem kInductive_auxMinorOffset_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kIa : KInductive}
    (hden : KInductive.Denotes E η kIa (E.get η).block) (k : Nat) :
    kIa.auxMinorOffset k = ι.auxMinorOffset k := by
  induction k with
  | zero =>
    simp [KInductive.auxMinorOffset, IndSig.auxMinorOffset, KInductive.nsorts, hden.ctorsSize,
      kInductive_primaryMinorOffset_eq hden]
  | succ k ihk =>
    simp only [KInductive.auxMinorOffset, IndSig.auxMinorOffset, ihk]
    by_cases hk : k < ι.nnested
    · have hk' : k < kIa.auxSorts.size := by rw [hden.auxSize]; exact hk
      simp only [hk, ↓reduceDIte, Array.getElem?_eq_getElem hk', Option.map_some, Option.getD_some,
        (hden.auxSorts ⟨k, hk⟩).ctorsSize]
    · have hk' : ¬ k < kIa.auxSorts.size := by rw [hden.auxSize]; exact hk
      simp [hk, Array.getElem?_eq_none (Nat.le_of_not_lt hk')]

private theorem kInductive_minorCount_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kIa : KInductive}
    (hden : KInductive.Denotes E η kIa (E.get η).block) :
    kIa.minorCount = ι.minorCount := by
  unfold KInductive.minorCount IndSig.minorCount KInductive.nnested
  rw [hden.auxSize, kInductive_auxMinorOffset_eq hden]

private theorem kInductive_minorIdx_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kIa : KInductive}
    (hden : KInductive.Denotes E η kIa (E.get η).block)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ι.minorIdx t c := by
  cases t with
  | inl s₀ => simp [KInductive.minorIdx, IndSig.minorIdx, IndSig.sortIdxToSum, kInductive_primaryMinorOffset_eq hden]
  | inr a => simp [KInductive.minorIdx, IndSig.minorIdx, IndSig.sortIdxToSum, kInductive_auxMinorOffset_eq hden]

private theorem noRecInferWhnf_recr_motives {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms : Array KExpr}
    {rls : Fin ιa.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hdena : KInductive.Denotes E₀ ηa kIa (E₀.get ηa).block)
    (hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩)
    (hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block)
    (hflsSz' : fls.size = ιa.nlevels)
    (hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j))
    (hdrl : FLevel.Denotes fl rl)
    (hpsSz : ps.size = ιa.nparams)
    (hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p))
    (hmsSz' : ms.size = ιa.motiveCount)
    (hokMP : ((List.range kIa.nsorts).all fun t =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inl t) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[t]?.getD default) mTy
      | none => false) = true)
    (hokMA : ((List.range kIa.nnested).all fun a =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inr a) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[kIa.nsorts + a]?.getD default) mTy
      | none => false) = true) :
    ∀ t : ιa.SortIdx,
      ∃ m' : Expr (ζ₀.snoc (.inductive ι)) ℓ n,
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[ιa.motiveIdx t]'(hmsSz'.symm ▸ ιa.motiveIdx_lt t)) m' ∧
        DefeqNoRec E₀ I Γ m' m' ((E₀.snoc (.inductive I)).allMotiveType (.there ηa) (fun j => ⟦rls j⟧) ps' ⟦rl⟧ t) := by
  let E' := E₀.snoc (.inductive I)
  simp only [List.all_eq_true, List.mem_range] at hokMP hokMA
  intro t
  cases t with
  | inl s₀ =>
    have hs₀ : s₀.val < kIa.nsorts := by unfold KInductive.nsorts; rw [hdena'.ctorsSize]; exact s₀.isLt
    have hmt := hokMP s₀.val hs₀
    have hsI : s₀.val < kIa.indices.size := by rw [hdena'.indicesSize]; exact s₀.isLt
    simp only [noRecMotiveType, Array.getElem?_eq_getElem hsI, pure] at hmt
    have hgetM : (ms[s₀.val]?.getD default) = ms[ιa.motiveIdx (.inl s₀)]'(hmsSz'.symm ▸ ιa.motiveIdx_lt (.inl s₀)) := by
      simp [IndSig.motiveIdx, Array.getElem?_eq_getElem (show s₀.val < ms.size by have := ιa.motiveIdx_lt (.inl s₀); simp [IndSig.motiveIdx] at this; omega)]
    rw [hgetM] at hmt
    obtain ⟨me', hmeDen, hmeEq⟩ := kMotiveTypeExpr_spec hlu' hdena' s₀ (fun j => ⟦rls j⟧) ⟦rl⟧ ps'
    have hflsPushSz : (fls.push fl).size = ιa.nlevels + 1 := by simp [hflsSz']
    have hflsPushDen : ∀ j : Fin (ιa.nlevels + 1),
        FLevel.Denotes ((fls.push fl)[j.val]'(hflsPushSz.symm ▸ j.isLt)) (snocFn rls rl j) := by
      intro j; cases j using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, snocFn_last]
        have heq : (fls.push fl)[ιa.nlevels]'(by simp [hflsSz']) = fl := by
          simpa [hflsSz'] using Array.getElem_push_eq (xs := fls) (x := fl)
        rw [heq]; exact hdrl
      | cast j₀ =>
        simp only [Fin.val_castSucc, snocFn_castSucc]
        rw [Array.getElem_push_lt (by rw [hflsSz']; exact j₀.isLt)]
        exact hdrls j₀
    have hmTyDen : KExpr.Denotes E' ℓ n
        ((kMotiveTypeExpr pos s₀.val kIa.nlevels kIa.params.size (kIa.indices[s₀.val]'hsI)).instSubst (fls.push fl) ps 0)
        (E'.allMotiveType (.there ηa) (fun j => ⟦rls j⟧) ps' ⟦rl⟧ (.inl s₀)) := by
      have h1 := KExpr.instSubst0_denotes hflsPushSz hflsPushDen hpsSz hdps hmeDen
      have hfn : (fun j : Fin (ιa.nlevels + 1) => (⟦snocFn rls rl j⟧ : Level ℓ)) =
          snocFn (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rl⟧ := by
        funext j; cases j using Fin.lastCases <;> simp [snocFn_last, snocFn_castSucc]
      rw [hfn] at h1
      change KExpr.Denotes E' ℓ n _ (Expr.subst ps' (Expr.instL (snocFn (fun j => ⟦rls j⟧) ⟦rl⟧) me')) at h1
      rw [hmeEq] at h1
      exact h1
    exact ih.check hΓ hctx hmTyDen hmt
  | inr a =>
    have ha : a.val < kIa.nnested := by unfold KInductive.nnested; rw [hdena'.auxSize]; exact a.isLt
    have hmt := hokMA a.val ha
    have haA : a.val < kIa.auxSorts.size := ha
    let haux := (E'.get (.there ηa)).block.auxSorts a
    have hauxDen' := hdena'.auxSorts a
    have hauxDen0 := hdena.auxSorts a
    obtain ⟨kIc, hkIc_eq, hkIc_den⟩ := hkE₀.getInd_of_lookup hauxDen0.containerLookup
    have hluC0' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hauxDen0.containerLookup
    have hpairC := Option.some.inj (hauxDen'.containerLookup.symm.trans hluC0')
    have hblkC : (E'.get (.there ((E₀.get ηa).block.auxSorts a).head)).block =
        (E₀.get ((E₀.get ηa).block.auxSorts a).head).block.map (.step .refl) := by
      dsimp only [E']; rw [snoc_get_there_step, Entry.block_map]
    have hkIc_den0' : KInductive.Denotes E' (.there ((E₀.get ηa).block.auxSorts a).head) kIc
        (E'.get (.there ((E₀.get ηa).block.auxSorts a).head)).block := by
      rw [hblkC]; exact hkIc_den.map (E₂ := E') (.step .refl)
    have hkIc_den' : KInductive.Denotes E' haux.head kIc (E'.get haux.head).block :=
      kInductive_denotes_cast_head hpairC hkIc_den0'
    have hsIc : (kIa.auxSorts[a.val]'haA).sort < kIc.indices.size := by
      rw [hkIc_den'.indicesSize, hauxDen'.sortEq]; exact haux.sort.isLt
    simp only [noRecMotiveType, Array.getElem?_eq_getElem haA, Bind.bind, Option.bind_some, pure] at hmt
    rw [hkIc_eq] at hmt
    simp only [Array.getElem?_eq_getElem hsIc, Option.bind_some] at hmt
    have hgetM : (ms[kIa.nsorts + a.val]?.getD default) =
        ms[ιa.motiveIdx (.inr a)]'(hmsSz'.symm ▸ ιa.motiveIdx_lt (.inr a)) := by
      have hidx : kIa.nsorts + a.val = ιa.motiveIdx (.inr a) := by
        simp [KInductive.nsorts, IndSig.motiveIdx, hdena'.ctorsSize]
      rw [hidx, Array.getElem?_eq_getElem (by have := ιa.motiveIdx_lt (.inr a); omega)]
      rfl
    rw [hgetM] at hmt
    choose rlsAux hrlsAux hrlAuxEq using hauxDen'.levels
    have hauxLsSz : ((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)).size = haux.containerSig.nlevels := by
      exact (Array.size_map ..).trans hauxDen'.levelsSize
    have hauxLsDen : ∀ j : Fin haux.containerSig.nlevels,
        FLevel.Denotes (((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls))[j.val]'(hauxLsSz.symm ▸ j.isLt))
          ((rlsAux j){rls}) := fun j => by
      simp only [Array.getElem_map]; exact (hrlsAux j).inst hflsSz' hdrls
    have hauxPsSz : ((kIa.auxSorts[a.val]'haA).params.map (·.instSubst fls ps 0)).size = haux.containerSig.nparams := by
      exact (Array.size_map ..).trans hauxDen'.paramsSize
    have hauxPsDen : ∀ q : Fin haux.containerSig.nparams,
        KExpr.Denotes E' ℓ n (((kIa.auxSorts[a.val]'haA).params.map (·.instSubst fls ps 0))[q.val]'(hauxPsSz.symm ▸ q.isLt))
          ((E'.get (.there ηa)).block.auxParams (.there ηa) a (fun j => ⟦rls j⟧) ps' q) := fun q => by
      simp only [Array.getElem_map]
      exact KExpr.instSubst0_denotes hflsSz' hdrls hpsSz hdps (hauxDen'.params q)
    have hauxLsEq : (fun j : Fin haux.containerSig.nlevels => (⟦(rlsAux j){rls}⟧ : Level ℓ)) =
        (E'.get (.there ηa)).block.auxLevels a (fun j => ⟦rls j⟧) := by
      funext j
      rw [Inductive.auxLevels]
      change (⟦(rlsAux j){rls}⟧ : Level ℓ) = (haux.levels j){fun i => ⟦rls i⟧}
      rw [← hrlAuxEq j, Level.mk_inst rls (rlsAux j)]
    have hsortEq : (kIa.auxSorts[a.val]'haA).sort = haux.sort.val := hauxDen'.sortEq
    obtain ⟨me', hmeDen, hmeEq⟩ := kMotiveTypeExpr_spec hauxDen'.containerLookup hkIc_den' haux.sort
      ((E'.get (.there ηa)).block.auxLevels a (fun j => ⟦rls j⟧)) ⟦rl⟧
      ((E'.get (.there ηa)).block.auxParams (.there ηa) a (fun j => ⟦rls j⟧) ps')
    have hpushSz : (((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)).push fl).size = haux.containerSig.nlevels + 1 := by
      simp [hauxLsSz]
    have hpushDen : ∀ j : Fin (haux.containerSig.nlevels + 1),
        FLevel.Denotes ((((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)).push fl)[j.val]'(hpushSz.symm ▸ j.isLt))
          (snocFn (fun k => (rlsAux k){rls}) rl j) := fun j => by
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.val_last]
        have heq : (((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)).push fl)[haux.containerSig.nlevels]'(by simp [hauxLsSz]) = fl := by
          simpa [hauxLsSz] using Array.getElem_push_eq (xs := (kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)) (x := fl)
        rw [heq, snocFn_last]; exact hdrl
      | cast j₀ =>
        simp only [Fin.val_castSucc, snocFn_castSucc]
        rw [Array.getElem_push_lt (by rw [hauxLsSz]; exact j₀.isLt)]
        exact hauxLsDen j₀
    have hmTyDen : KExpr.Denotes E' ℓ n
        ((kMotiveTypeExpr (kIa.auxSorts[a.val]'haA).containerPos (kIa.auxSorts[a.val]'haA).sort
          kIc.nlevels kIc.params.size (kIc.indices[(kIa.auxSorts[a.val]'haA).sort]'hsIc)).instSubst
          (((kIa.auxSorts[a.val]'haA).levels.map (·.inst fls)).push fl)
          ((kIa.auxSorts[a.val]'haA).params.map (·.instSubst fls ps 0)) 0)
        (E'.allMotiveType (.there ηa) (fun j => ⟦rls j⟧) ps' ⟦rl⟧ (.inr a)) := by
      have hmeDen' : KExpr.Denotes E' (haux.containerSig.nlevels + 1) haux.containerSig.nparams
          (kMotiveTypeExpr (kIa.auxSorts[a.val]'haA).containerPos (kIa.auxSorts[a.val]'haA).sort
            kIc.nlevels kIc.params.size (kIc.indices[(kIa.auxSorts[a.val]'haA).sort]'hsIc)) me' := by
        have hidxEq : kIc.indices[(kIa.auxSorts[a.val]'haA).sort]'hsIc =
            kIc.indices[haux.sort.val]'(hkIc_den'.indicesSize.symm ▸ haux.sort.isLt) := by
          simp [hsortEq]
        rw [hidxEq, hsortEq]; exact hmeDen
      have h1 := KExpr.instSubst0_denotes hpushSz hpushDen hauxPsSz hauxPsDen hmeDen'
      have hfn : (fun j : Fin (haux.containerSig.nlevels + 1) => (⟦snocFn (fun k => (rlsAux k){rls}) rl j⟧ : Level ℓ)) =
          snocFn ((E'.get (.there ηa)).block.auxLevels a (fun j => ⟦rls j⟧)) ⟦rl⟧ := by
        funext j; cases j using Fin.lastCases with
        | last => rw [snocFn_last, snocFn_last]
        | cast j₀ => simp only [snocFn_castSucc]; exact congrFun hauxLsEq j₀
      rw [hfn] at h1
      change KExpr.Denotes E' ℓ n _ (Expr.subst _ (Expr.instL _ me')) at h1
      rw [hmeEq] at h1
      rw [allMotiveType_inr_eq_motiveType E' (.there ηa)]
      convert h1 using 1
    exact ih.check hΓ hctx hmTyDen hmt


private theorem noRecInferWhnf_recr_minors {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {ps ms mins : Array KExpr}
    {rls : Fin ιa.nlevels → RawLevel ℓ}
    {ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {ms' : ιa.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hkE₀ : KEnv.Denotes kE₀ E₀)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hdena : KInductive.Denotes E₀ ηa kIa (E₀.get ηa).block)
    (hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩)
    (hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block)
    (hflsSz' : fls.size = ιa.nlevels)
    (hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j))
    (hpsSz : ps.size = ιa.nparams)
    (hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p))
    (hmsSz' : ms.size = ιa.motiveCount)
    (hdms : ∀ t : ιa.SortIdx, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[ιa.motiveIdx t]'(hmsSz'.symm ▸ ιa.motiveIdx_lt t)) (ms' t))
    (hminsSz' : mins.size = ιa.minorCount)
    (hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)),
      kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c)
    (hokMinP : ((List.range kIa.nsorts).all fun t =>
      match kIa.ctors[t]? with
      | some cs => (List.range cs.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inl t) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inl t) c]?.getD default) cTy
      | none => false) = true)
    (hokMinA : ((List.range kIa.nnested).all fun a =>
      match kIa.auxSorts[a]? with
      | some kaux => (List.range kaux.ctors.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inr a) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inr a) c]?.getD default) cTy
      | none => false) = true) :
    ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)),
      ∃ min' : Expr (ζ₀.snoc (.inductive ι)) ℓ n,
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (mins[ιa.minorIdx t c]'(hminsSz'.symm ▸ ιa.minorIdx_lt t c)) min' ∧
        DefeqNoRec E₀ I Γ min' min' ((E₀.snoc (.inductive I)).allCaseFnType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' t c) := by
  let E' := E₀.snoc (.inductive I)
  simp only [List.all_eq_true, List.mem_range] at hokMinP hokMinA
  have hmsPsSz : (ms ++ ps).size = ιa.motiveCount + ιa.nparams := by simp [hmsSz', hpsSz]
  have hmsPsDen : ∀ v : Fin (ιa.motiveCount + ιa.nparams),
      KExpr.Denotes E' ℓ n ((ms ++ ps)[v.val]'(hmsPsSz.symm ▸ v.isLt)) (Fin.append (flattenMotives ms') ps' v) := by
    intro v; cases v using Fin.addCases with
    | left m =>
      simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show m.val < ms.size by omega)]
      unfold flattenMotives
      split
      · rename_i hm
        have := hdms (.inl ⟨m.val, hm⟩); simpa [IndSig.motiveIdx] using this
      · rename_i hm
        have hlt : m.val - ιa.nsorts < ιa.nnested := by have := m.isLt; unfold IndSig.motiveCount at this; omega
        have := hdms (.inr ⟨m.val - ιa.nsorts, hlt⟩)
        simpa [IndSig.motiveIdx, show ιa.nsorts + (m.val - ιa.nsorts) = m.val by omega] using this
    | right p =>
      have hge : ms.size ≤ ιa.motiveCount + p.val := by omega
      simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
      simpa [show ιa.motiveCount + p.val - ms.size = p.val by omega] using hdps p
  intro t c
  cases t with
  | inl s₀ =>
    have hs₀ : s₀.val < kIa.nsorts := by unfold KInductive.nsorts; rw [hdena'.ctorsSize]; exact s₀.isLt
    have hcs := hokMinP s₀.val hs₀
    have hsC : s₀.val < kIa.ctors.size := hs₀
    simp only [Array.getElem?_eq_getElem hsC, List.all_eq_true, List.mem_range] at hcs
    have hc' : c.val < kIa.ctors[s₀.val].size := by rw [hdena'.ctorsRow s₀]; exact c.isLt
    have hmc := hcs c.val hc'
    have hgetMin : (mins[kIa.minorIdx (.inl s₀.val) c.val]?.getD default) =
        mins[ιa.minorIdx (.inl s₀) c]'(hminsSz'.symm ▸ ιa.minorIdx_lt (.inl s₀) c) := by
      rw [show kIa.minorIdx (.inl s₀.val) c.val = ιa.minorIdx (.inl s₀) c from hminIdxEq (.inl s₀) c,
        Array.getElem?_eq_getElem (by have := ιa.minorIdx_lt (.inl s₀) c; omega)]
      rfl
    rw [hgetMin] at hmc
    obtain ⟨ce', hceDen, hceEq⟩ := kPrimaryCaseFnTypeExpr_spec hlu' hdena' s₀ c (fun j => ⟦rls j⟧) ps' ms'
    have hceInst := KExpr.instSubst0_denotes hflsSz' hdrls hmsPsSz hmsPsDen hceDen
    rw [hceEq] at hceInst
    exact ih.check hΓ hctx hceInst hmc
  | inr a =>
    have ha : a.val < kIa.nnested := by unfold KInductive.nnested; rw [hdena'.auxSize]; exact a.isLt
    have hcs := hokMinA a.val ha
    simp only [Array.getElem?_eq_getElem ha, List.all_eq_true, List.mem_range] at hcs
    have hc' : c.val < (kIa.auxSorts[a.val]'ha).ctors.size := by
      have hcsz := (hdena.auxSorts a).ctorsSize
      exact hcsz.symm ▸ c.isLt
    have hmc := hcs c.val hc'
    have hgetMin : (mins[kIa.minorIdx (.inr a.val) c.val]?.getD default) =
        mins[ιa.minorIdx (.inr a) c]'(hminsSz'.symm ▸ ιa.minorIdx_lt (.inr a) c) := by
      rw [show kIa.minorIdx (.inr a.val) c.val = ιa.minorIdx (.inr a) c from hminIdxEq (.inr a) c,
        Array.getElem?_eq_getElem (by have := ιa.minorIdx_lt (.inr a) c; omega)]
      rfl
    rw [hgetMin] at hmc
    obtain ⟨ce₀', hce₀Den, hce₀Eq⟩ := kAuxCaseFnTypeExpr_spec (ℓ := ιa.nlevels) (n := ιa.motiveCount + ιa.nparams) hkE₀ hdena a c
      (fun j => Level.param j) (fun p => .var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩)
      (fun t => .var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩)
    let hpre : E₀.Prefix E' := .step .refl
    have hceMap := hce₀Den.map (E₂ := E') hpre
    have hceInst := KExpr.instSubst0_denotes hflsSz' hdrls hmsPsSz hmsPsDen hceMap
    have hceEq' : (ce₀'.map hpre.sigs){fun j => (⟦rls j⟧ : Level ℓ)}.subst (Fin.append (flattenMotives ms') ps') =
        E'.allCaseFnType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' (.inr a) c := by
      have hstep : ce₀' = E₀.allCaseFnType ηa Level.param (fun p => .var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩)
          (fun t => .var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩) (.inr a) c := by
        have h0 := hce₀Eq
        rw [Expr.instL_param] at h0
        have hsubId : (Fin.append (flattenMotives (fun t : ιa.SortIdx =>
            (Expr.var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩ : Expr ζ₀ ιa.nlevels (ιa.motiveCount + ιa.nparams))))
            (fun p : Fin ιa.nparams => .var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩)) = Subst.id := by
          funext v; cases v using Fin.addCases with
          | left m =>
            simp only [Fin.append_left, flattenMotives, Subst.id]
            split
            · exact congrArg Expr.var (Fin.ext (by simp [IndSig.motiveIdx]))
            · rename_i hm
              have hmlt := m.isLt; unfold IndSig.motiveCount at hmlt
              exact congrArg Expr.var (Fin.ext (by simp [IndSig.motiveIdx]; omega))
          | right p =>
            simp only [Fin.append_right, Subst.id]
            exact congrArg Expr.var (Fin.ext (by simp))
        rw [hsubId, Expr.subst_id] at h0
        exact h0
      rw [hstep, Env.allCaseFnType_map (E₁ := E₀) (E₂ := E') hpre,
        Env.allCaseFnType_instL, Env.allCaseFnType_subst]
      congr 1
      · funext p
        have hfin : (⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩ : Fin (ιa.motiveCount + ιa.nparams)) =
            Fin.natAdd ιa.motiveCount p := rfl
        have hmv : Expr.map hpre.sigs (Expr.var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩ : Expr ζ₀ ιa.nlevels (ιa.motiveCount + ιa.nparams)) =
            Expr.var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩ := rfl
        change Expr.subst (Fin.append (flattenMotives ms') ps')
          ((Expr.map hpre.sigs (Expr.var ⟨ιa.motiveCount + p.val, by have := p.isLt; omega⟩ : Expr ζ₀ ιa.nlevels (ιa.motiveCount + ιa.nparams))){fun j => (⟦rls j⟧ : Level ℓ)}) = ps' p
        rw [hmv, Expr.inst_var, Expr.subst_var, hfin, Fin.append_right]
      · funext t
        have hfin : (⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩ : Fin (ιa.motiveCount + ιa.nparams)) =
            Fin.castAdd ιa.nparams ⟨ιa.motiveIdx t, ιa.motiveIdx_lt t⟩ := rfl
        have hmv : Expr.map hpre.sigs (Expr.var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩ : Expr ζ₀ ιa.nlevels (ιa.motiveCount + ιa.nparams)) =
            Expr.var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩ := rfl
        change Expr.subst (Fin.append (flattenMotives ms') ps')
          ((Expr.map hpre.sigs (Expr.var ⟨ιa.motiveIdx t, by have := ιa.motiveIdx_lt t; omega⟩ : Expr ζ₀ ιa.nlevels (ιa.motiveCount + ιa.nparams))){fun j => (⟦rls j⟧ : Level ℓ)}) = ms' t
        rw [hmv, Expr.inst_var, Expr.subst_var, hfin, Fin.append_left, flattenMotives_motiveIdx]
    rw [hceEq'] at hceInst
    exact ih.check hΓ hctx hceInst hmc


private theorem noRecPrimaryIotaRhs_denotes {ζ₀ : Sigs} {ι ιa : IndSig}
    {kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ n pos s₀ c : Nat}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins fds recFds : Array KExpr}
    {rls : Fin ιa.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {ms' : ιa.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {mins' : ∀ t : ιa.SortIdx, Fin (ιa.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hs₀ : s₀ < ιa.nsorts) (hc_c : c < ιa.nctors ⟨s₀, hs₀⟩)
    {fds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hmin_lt : kIa.minorIdx (.inl s₀) c < mins.size)
    (hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩)
    (hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block)
    (hflsSz' : fls.size = ιa.nlevels)
    (hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j))
    (hdrl : FLevel.Denotes fl rl)
    (hpsSz : ps.size = ιa.nparams)
    (hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p))
    (hmsSz' : ms.size = ιa.motiveCount)
    (hdms : ∀ t : ιa.SortIdx, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[ιa.motiveIdx t]'(hmsSz'.symm ▸ ιa.motiveIdx_lt t)) (ms' t))
    (hminsSz' : mins.size = ιa.minorCount)
    (hdmins : ∀ t c, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (mins[ιa.minorIdx t c]'(hminsSz'.symm ▸ ιa.minorIdx_lt t c)) (mins' t c))
    (hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)), kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c)
    (hfds_sz : fds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields)
    (hdfds : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fds' f))
    (hrec_sz : recFds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields)
    (hdrec : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[f.val]'(hrec_sz.symm ▸ f.isLt)) (recFds' f))
    (kc : KCtor)
    (hcden : KCtor.Denotes (E₀.snoc (.inductive I)) (.there ηa) kc (((E₀.snoc (.inductive I)).get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩)) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
      (noRecPrimaryIotaRhs pos kIa kc fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inl s₀) c]'hmin_lt))
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.iotaRhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds') := by
  let E' := E₀.snoc (.inductive I)
  unfold noRecPrimaryIotaRhs Inductive.iotaRhs
  have hminDen : KExpr.Denotes E' ℓ n (mins[kIa.minorIdx (.inl s₀) c]'hmin_lt) (mins' (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩) := by
    have h1 : kIa.minorIdx (.inl s₀) c = ιa.minorIdx (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩ :=
      by simpa [IndSig.sortIdxToSum] using hminIdxEq (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩
    simpa [h1] using hdmins (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩
  refine kApps_denotes (kApps_denotes (kApps_denotes hminDen hfds_sz hdfds) hrec_sz hdrec)
    (by rw [Array.size_ofFn]; exact hcden.recursiveSize) ?_
  intro r
  simp only [Array.getElem_ofFn]
  have hrfDen := hcden.recursive r
  obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu' hrfDen.tele hrfDen.indicesSize hrfDen.indices
    (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fds' (recFds' r)
  have hflsPushSz : (fls.push fl).size = ιa.nlevels + 1 := by simp [hflsSz']
  have hflsPushDen : ∀ j : Fin (ιa.nlevels + 1),
      FLevel.Denotes ((fls.push fl)[j.val]'(hflsPushSz.symm ▸ j.isLt)) (snocFn rls rl j) := fun j => by
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      have heq : (fls.push fl)[ιa.nlevels]'(by simp [hflsSz']) = fl := by
        simpa [hflsSz'] using Array.getElem_push_eq (xs := fls) (x := fl)
      rw [heq, snocFn_last]; exact hdrl
    | cast j₀ =>
      simp only [Fin.val_castSucc, snocFn_castSucc]
      rw [Array.getElem_push_lt (by rw [hflsSz']; exact j₀.isLt)]
      exact hdrls j₀
  have hsubSz : (ms ++ mins ++ #[recFds[r.val]?.getD default] ++ ps ++ fds).size =
      (ιa.motiveCount + ιa.minorCount + 1) + (ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields) := by
    simp [hmsSz', hminsSz', hpsSz, hfds_sz]; omega
  have hrRecDen : KExpr.Denotes E' ℓ n (recFds[r.val]?.getD default) (recFds' r) := by
    rw [Array.getElem?_eq_getElem (show r.val < recFds.size by omega), Option.getD_some]
    exact hdrec r
  have hsubDen := kExpr_denotes_recIH_sub hmsSz' hdms hminsSz' hdmins hrRecDen hpsSz hdps hfds_sz hdfds hsubSz
  have hihDen' : KExpr.Denotes E' (ιa.nlevels + 1) ((ιa.motiveCount + ιa.minorCount + 1) + (ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields))
      (mkRecIHExpr pos kIa.nlevels kIa.params.size ms.size mins.size fds.size
        (kc.recursive[r.val]'(by rw [hcden.recursiveSize]; exact r.isLt)).target
        (kc.recursive[r.val]'(by rw [hcden.recursiveSize]; exact r.isLt)).tele
        (kc.recursive[r.val]'(by rw [hcden.recursiveSize]; exact r.isLt)).indices) ihE' := by
    rw [hdena'.nlevelsEq, hdena'.params.size, hmsSz', hminsSz', hfds_sz, hrfDen.targetEq]
    exact hihDen
  have hinst := KExpr.instSubst0_denotes hflsPushSz hflsPushDen hsubSz hsubDen hihDen'
  have hfn : (fun j : Fin (ιa.nlevels + 1) => (⟦snocFn rls rl j⟧ : Level ℓ)) =
      snocFn (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rl⟧ := by
    funext j; cases j using Fin.lastCases <;> simp [snocFn_last, snocFn_castSucc]
  rw [hfn] at hinst
  change KExpr.Denotes E' ℓ n _ (Expr.subst _ (Expr.instL _ ihE')) at hinst
  rw [hihEq] at hinst
  exact hinst


private theorem noRecInferWhnf_recr_inl_fields {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos s₀ c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {ps fds recFds : Array KExpr}
    {rls : Fin ιa.nlevels → RawLevel ℓ}
    {ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hs₀ : s₀ < ιa.nsorts) (hc_c : c < ιa.nctors ⟨s₀, hs₀⟩)
    {fds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩)
    (hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block)
    (hflsSz' : fls.size = ιa.nlevels)
    (hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j))
    (hpsSz : ps.size = ιa.nparams)
    (hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p))
    (hfds_sz : fds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields)
    (hdfds : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fds' f))
    (hrec_sz : recFds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields)
    (hdrec : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[f.val]'(hrec_sz.symm ▸ f.isLt)) (recFds' f))
    (kc : KCtor)
    (hcden : KCtor.Denotes (E₀.snoc (.inductive I)) (.there ηa) kc (((E₀.snoc (.inductive I)).get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩))
    (hkc : kc = (kIa.ctors[s₀]'(hdena'.ctorsSize.symm ▸ hs₀))[c]'(hdena'.ctorsRow ⟨s₀, hs₀⟩ ▸ hc_c))
    (hokO : ∀ x < kc.ordinary.size,
      noRecCheck kE₀ kI ℓ fuel ctx (fds[x]?.getD default)
        ((kc.ordinary[x]?.getD default).type.instSubst fls (ps ++ fds.extract 0 x) 0) = true)
    (hokR : ∀ x < kc.recursive.size,
      noRecCheck kE₀ kI ℓ fuel ctx (recFds[x]?.getD default)
        ((kRecFieldTypeExpr pos kIa kc.ordinary.size (kc.recursive[x]?.getD default)).instSubst fls (ps ++ fds) 0) = true) :
    (∀ f : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields,
      DefeqNoRec E₀ I Γ (fds' f) (fds' f)
        ((((E₀.snoc (.inductive I)).get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).ordinaryFieldExpr (fun j => ⟦rls j⟧) ps' fds' f)) ∧
    (∀ f : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields,
      DefeqNoRec E₀ I Γ (recFds' f) (recFds' f)
        ((((E₀.snoc (.inductive I)).get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).recursiveFieldExpr
          ((E₀.snoc (.inductive I)).get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' fds' f)) ∧
    ((ps ++ fds).size = ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields) ∧
    (∀ v : Fin (ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ((ps ++ fds)[v.val]'(by simp [hpsSz, hfds_sz])) (Fin.append ps' fds' v)) := by
  let E' := E₀.snoc (.inductive I)
  have hfdsTy : ∀ f : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields,
      DefeqNoRec E₀ I Γ (fds' f) (fds' f)
        (((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).ordinaryFieldExpr (fun j => ⟦rls j⟧) ps' fds' f) := by
    intro f
    have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
    have hfc := hokO f.val hf_lt
    simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
      Array.getElem?_eq_getElem (show f.val < fds.size by omega)] at hfc
    have hcatSz : (ps ++ fds.extract 0 f.val).size = ιa.nparams + f.val := by
      simp [hpsSz, Array.size_extract]; omega
    have hcatDen : ∀ v : Fin (ιa.nparams + f.val),
        KExpr.Denotes E' ℓ n ((ps ++ fds.extract 0 f.val)[v.val]'(hcatSz.symm ▸ v.isLt))
          (Fin.append ps' (fun prev : Fin f.val => fds' (prev.castLE f.isLt.le)) v) := by
      intro v; cases v using Fin.addCases with
      | left p => simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]; exact hdps p
      | right q =>
        have hge : ps.size ≤ ιa.nparams + q.val := by omega
        simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
        simpa [show 0 + (ιa.nparams + q.val - ps.size) = q.val by omega] using hdfds (q.castLE f.isLt.le)
    have hfDen := KExpr.instSubst0_denotes hflsSz' hdrls hcatSz hcatDen (hcden.ordinary f).type
    obtain ⟨a', hda', htya'⟩ := ih.check hΓ hctx hfDen hfc
    obtain rfl := hda'.unique_of_noProj (noRecCheck_noProj hfc).1 (hdfds f)
    exact htya'
  have hcatFullSz : (ps ++ fds).size = ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields := by
    simp [hpsSz, hfds_sz]
  have hcatFullDen : ∀ v : Fin (ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields),
      KExpr.Denotes E' ℓ n ((ps ++ fds)[v.val]'(hcatFullSz.symm ▸ v.isLt)) (Fin.append ps' fds' v) := by
    intro v; cases v using Fin.addCases with
    | left p => simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]; exact hdps p
    | right f =>
      have hge : ps.size ≤ ιa.nparams + f.val := by omega
      simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
      simpa [show ιa.nparams + f.val - ps.size = f.val by omega] using hdfds f
  have hrecFdsTy : ∀ f : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields,
      DefeqNoRec E₀ I Γ (recFds' f) (recFds' f)
        (((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).recursiveFieldExpr
          (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' fds' f) := by
    intro f
    have hf_lt : f.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
    have hfc := hokR f.val hf_lt
    simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
      Array.getElem?_eq_getElem (show f.val < recFds.size by omega)] at hfc
    obtain ⟨rfE', hrfEDen, hrfEEq⟩ := kRecFieldTypeExpr_spec hlu' hdena'
      (s := ⟨s₀, hs₀⟩) (c := ⟨c, hc_c⟩) f (fun j => ⟦rls j⟧) ps' fds'
    have hrfEDen0 : KExpr.Denotes E' ιa.nlevels (ιa.nparams + (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields)
        (kRecFieldTypeExpr pos kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)) rfE' := by
      have hrfEq : kc.recursive[f.val]'hf_lt =
          ((kIa.ctors[s₀]'(hdena'.ctorsSize.symm ▸ hs₀))[c]'(hdena'.ctorsRow ⟨s₀, hs₀⟩ ▸ hc_c)).recursive[f.val]'(by
            rw [(hdena'.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).recursiveSize]; exact f.isLt) :=
        array_getElem_eq_of_arr (congrArg KCtor.recursive hkc)
      rw [hrfEq, hcden.ordinarySize]
      exact hrfEDen
    have hrfEDen' := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen hrfEDen0
    rw [hrfEEq] at hrfEDen'
    obtain ⟨a', hda', htya'⟩ := ih.check hΓ hctx hrfEDen' hfc
    obtain rfl := hda'.unique_of_noProj (noRecCheck_noProj hfc).1 (hdrec f)
    exact htya'
  exact ⟨hfdsTy, hrecFdsTy, hcatFullSz, fun v => hcatFullDen v⟩

private structure RecrData {ζ₀ : Sigs} {ι ιa : IndSig}
    (kE₀ : KEnv) (kI kIa : KInductive) (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (ηa : Head ζ₀ (.inductive ιa)) (ℓ fuel n pos : Nat)
    (ctx : Array KExpr) (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (fls : Array FLevel) (fl : FLevel) (ps ms mins : Array KExpr) where
  rls : Fin ιa.nlevels → RawLevel ℓ
  rl : RawLevel ℓ
  ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  ms' : ιa.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  mins' : ∀ t : ιa.SortIdx, Fin (ιa.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  ih : NoRecSound kE₀ kI E₀ I ℓ fuel
  hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ
  hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ
  hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩
  hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block
  hrecAllowed : ((E₀.snoc (.inductive I)).get (.there ηa)).block.RecAllowed (fun j => ⟦rls j⟧) ⟦rl⟧
  hflsSz' : fls.size = ιa.nlevels
  hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j)
  hdrl : FLevel.Denotes fl rl
  hpsSz : ps.size = ιa.nparams
  hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p)
  hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) (((E₀.snoc (.inductive I)).get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p)
  hmsSz' : ms.size = ιa.motiveCount
  hdms : ∀ t : ιa.SortIdx, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[ιa.motiveIdx t]'(hmsSz'.symm ▸ ιa.motiveIdx_lt t)) (ms' t)
  hmsTy : ∀ t, DefeqNoRec E₀ I Γ (ms' t) (ms' t) ((E₀.snoc (.inductive I)).allMotiveType (.there ηa) (fun j => ⟦rls j⟧) ps' ⟦rl⟧ t)
  hminsSz' : mins.size = ιa.minorCount
  hdmins : ∀ t c, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (mins[ιa.minorIdx t c]'(hminsSz'.symm ▸ ιa.minorIdx_lt t c)) (mins' t c)
  hminsTy : ∀ t c, DefeqNoRec E₀ I Γ (mins' t c) (mins' t c) ((E₀.snoc (.inductive I)).allCaseFnType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' t c)
  hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)), kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c

private theorem noRecInferWhnf_recr_inl_iota {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos s₀ c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is fds recFds : Array KExpr}
    {maj w ty : KExpr}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (hs₀ : s₀ < ιa.nsorts) (hc_c : c < ιa.nctors ⟨s₀, hs₀⟩)
    {is' : Fin (ιa.allNindices (.inl ⟨s₀, hs₀⟩)) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {maj' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {cfls_rls : Fin ιa.nlevels → RawLevel ℓ}
    {fds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds' : Fin (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hsC : s₀ < kIa.ctors.size) (hcC : c < (kIa.ctors[s₀]'hsC).size)
    (hsI : s₀ < kIa.indices.size)
    (hmin_lt : kIa.minorIdx (.inl s₀) c < mins.size)
    (hmHead_lt : s₀ < ms.size)
    (hisSz : is.size = ιa.allNindices (.inl ⟨s₀, hs₀⟩))
    (hdis : ∀ i, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (is[i.val]'(hisSz.symm ▸ i.isLt)) (is' i))
    (hmajTyped : DefeqNoRec E₀ I Γ maj' (.ctor (.there ηa) ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ (fun j => ⟦cfls_rls j⟧) D.ps' fds' recFds')
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.sortType (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦D.rls j⟧) D.ps' is'))
    (hlsC : (fun j : Fin ιa.nlevels => (⟦cfls_rls j⟧ : Level ℓ)) = fun j => ⟦D.rls j⟧)
    (hfds_sz : fds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nfields)
    (hdfds : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fds' f))
    (hrec_sz : recFds.size = (ιa.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).nrecFields)
    (hdrec : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[f.val]'(hrec_sz.symm ▸ f.isLt)) (recFds' f))
    (hresDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (KExpr.app (kApps (ms[s₀]'hmHead_lt) is) maj)
      (Inductive.motiveResult (D.ms' (.inl ⟨s₀, hs₀⟩)) is' maj'))
    (hresTy : DefeqNoRec E₀ I Γ (Inductive.motiveResult (D.ms' (.inl ⟨s₀, hs₀⟩)) is' maj')
      (Inductive.motiveResult (D.ms' (.inl ⟨s₀, hs₀⟩)) is' maj') (.sort ⟦D.rl⟧))
    (hrecrDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj)
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' is' maj'))
    (kc : KCtor) (hkc : kc = (kIa.ctors[s₀]'hsC)[c]'hcC)
    (hokO : ∀ x < kc.ordinary.size,
      noRecCheck kE₀ kI ℓ fuel ctx (fds[x]?.getD default)
        ((kc.ordinary[x]?.getD default).type.instSubst fls (ps ++ fds.extract 0 x) 0) = true)
    (hokR : ∀ x < kc.recursive.size,
      noRecCheck kE₀ kI ℓ fuel ctx (recFds[x]?.getD default)
        ((kRecFieldTypeExpr pos kIa kc.ordinary.size (kc.recursive[x]?.getD default)).instSubst fls (ps ++ fds) 0) = true)
    (tgtIs : Array KExpr) (htgtIs : tgtIs = kc.targetIndices.map fun x => x.instSubst fls (ps ++ fds) 0)
    (resTy iotaTy rhs : KExpr)
    (hresTyEq : resTy = KExpr.app (kApps (ms[s₀]'hmHead_lt) is) maj)
    (hiotaTyEq : iotaTy = KExpr.app (kApps (ms[s₀]'hmHead_lt) tgtIs) (.ctor pos s₀ c fls ps fds recFds))
    (hrhsEq0 : rhs = noRecPrimaryIotaRhs pos kIa kc fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inl s₀) c]'hmin_lt))
    (hconvIs : noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls ps (kIa.indices[s₀]'hsI) is tgtIs = true)
    (hchkIotaTy : noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) = true)
    (hchkRhs : noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy = true)
    (hconvIotaRes : noRecConvAt kE₀ kI ℓ fuel ctx resTy iotaTy (.sort fl) = true)
    (hBody : (match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs resTy with
      | some w => pure (w, resTy)
      | none => pure (rhs, resTy)) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  rcases D with ⟨rls, rl, ps', ms', mins', ih, hΓ, hctx, hlu', hdena', hrecAllowed, hflsSz', hdrls, hdrl, hpsSz, hdps, hpsTy', hmsSz', hdms, hmsTy, hminsSz', hdmins, hminsTy, hminIdxEq⟩
  rw [hresTyEq] at hconvIotaRes hBody
  rw [hiotaTyEq] at hchkIotaTy hchkRhs hconvIotaRes
  rw [hrhsEq0] at hchkRhs hBody
  rw [htgtIs] at hconvIs hchkIotaTy hchkRhs hconvIotaRes
  let E' := E₀.snoc (.inductive I)
  have hcden : KCtor.Denotes E' (.there ηa) kc ((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩) := by
    rw [hkc]; exact hdena'.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩
  -- Extract ordinary & recursive field typings
  obtain ⟨hfdsTy, hrecFdsTy, hcatFullSz, hcatFullDen⟩ := noRecInferWhnf_recr_inl_fields hs₀ hc_c ih hΓ hctx hlu' hdena' hflsSz' hdrls hpsSz hdps hfds_sz hdfds hrec_sz hdrec kc hcden hkc hokO hokR
  -- Target indices conversion `is' ≡ tgtIs'`
  obtain ⟨_, htgtSz, is₁'', tgtIs', hdis₁'', hdtgt, hisConvTgt⟩ :=
    ih.convTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps (hdena'.indices ⟨s₀, hs₀⟩) hconvIs
  have his1eq : is₁'' = is' := funext fun i => (hdis₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hconvIs i.val (hisSz.symm ▸ i.isLt) (htgtSz.symm ▸ i.isLt)).1 (hdis i)
  have htgtEq : tgtIs' = (((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') := by
    funext i
    have h2 := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen (hcden.targetIndices i)
    have h3 := hdtgt i; simp only [Array.getElem_map] at h3
    exact h3.unique_of_noProj (by simpa [Array.getElem_map] using (noRecConvTeleArgs_noProj hconvIs i.val (hisSz.symm ▸ i.isLt) (htgtSz.symm ▸ i.isLt)).2) h2
  have hisConvTgt' : ∀ i, DefeqNoRec E₀ I Γ (is' i)
      ((((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i)
      (E'.allIndexType (.there ηa) (fun j => ⟦rls j⟧) (.inl ⟨s₀, hs₀⟩) ps' is' i) := by
    intro i; rw [Env.allIndexType_inl, ← his1eq, ← htgtEq]; exact hisConvTgt i
  -- Build iota type & RHS denotations
  have hiotaTyDen : KExpr.Denotes E' ℓ n
      (KExpr.app (kApps (ms[s₀]'hmHead_lt) (kc.targetIndices.map (·.instSubst fls (ps ++ fds) 0)))
        (.ctor pos s₀ c fls ps fds recFds))
      ((E'.get (.there ηa)).block.iotaType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds') := by
    unfold Inductive.iotaType
    rw [← htgtEq]
    exact .app (kApps_denotes (hdms (.inl ⟨s₀, hs₀⟩)) htgtSz hdtgt)
      (.ctor hs₀ hc_c hlu' hflsSz' hdrls hpsSz hdps hfds_sz hdfds hrec_sz hdrec)
  obtain ⟨iotaTy', hdiotaTy, hiotaTySort⟩ := ih.check hΓ hctx (.sort hdrl) hchkIotaTy
  have hiotaTyEq := hiotaTyDen.unique_of_noProj (noRecCheck_noProj hchkIotaTy).1 hdiotaTy
  rw [← hiotaTyEq] at hiotaTySort
  -- Denote primary iota RHS
  have hrhsDen := noRecPrimaryIotaRhs_denotes hs₀ hc_c hmin_lt hlu' hdena' hflsSz' hdrls hdrl hpsSz hdps hmsSz' hdms hminsSz' hdmins hminIdxEq hfds_sz hdfds hrec_sz hdrec kc hcden
  obtain ⟨rhs', hdrhs', hrhsTy⟩ := ih.check hΓ hctx hiotaTyDen hchkRhs
  have hrhsEq := hrhsDen.unique_of_noProj (noRecCheck_noProj hchkRhs).1 hdrhs'
  rw [← hrhsEq] at hrhsTy
  obtain ⟨rt₁, it₂, hdrt₁, hdit₂, hresIota⟩ := ih.convAt hΓ hctx (.sort hdrl) hconvIotaRes
  have hrt₁Eq := hresDen.unique_of_noProj (noRecConvAt_noProj hconvIotaRes).1 hdrt₁
  have hit₂Eq := hiotaTyDen.unique_of_noProj (noRecConvAt_noProj hconvIotaRes).2.1 hdit₂
  rw [← hrt₁Eq, ← hit₂Eq] at hresIota
  have hconvIR : TypeEqNoRec E₀ I Γ
      ((E'.get (.there ηa)).block.iotaType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      (Inductive.motiveResult (ms' (.inl ⟨s₀, hs₀⟩)) is' maj') :=
    TypeEqR.ofDefEq hresIota.symm
  have hrecrMove : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
        (((E'.get (.there ηa)).block.ctors ⟨s₀, hs₀⟩ ⟨c, hc_c⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds')
        (.ctor (.there ηa) ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ (fun j => ⟦rls j⟧) ps' fds' recFds'))
      (Inductive.motiveResult (ms' (.inl ⟨s₀, hs₀⟩)) is' maj') := by
    rw [hlsC] at hmajTyped
    exact .recrDF hrecAllowed hpsTy' hmsTy hminsTy hisConvTgt' hmajTyped hresIota trivial
  have hlhsIota : DefeqNoRec E₀ I Γ
      ((E'.get (.there ηa)).block.iotaLhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      ((E'.get (.there ηa)).block.iotaLhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      ((E'.get (.there ηa)).block.iotaType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds') :=
    hconvIR.symm.conv hrecrMove.right
  have hiota : DefeqNoRec E₀ I Γ
      ((E'.get (.there ηa)).block.iotaLhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      ((E'.get (.there ηa)).block.iotaRhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      ((E'.get (.there ηa)).block.iotaType (.there ηa) (fun j => ⟦rls j⟧) ps' ms' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds') :=
    .iota hrecAllowed hpsTy' hmsTy hminsTy hfdsTy hrecFdsTy hiotaTySort hlhsIota hrhsTy trivial
  have hstep : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      ((E'.get (.there ηa)).block.iotaRhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨s₀, hs₀⟩ ⟨c, hc_c⟩ fds' recFds')
      (Inductive.motiveResult (ms' (.inl ⟨s₀, hs₀⟩)) is' maj') :=
    hrecrMove.trans (hconvIR.conv hiota)
  cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx
      (noRecPrimaryIotaRhs pos kIa kc fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inl s₀) c]'hmin_lt))
      (KExpr.app (kApps (ms[s₀]'hmHead_lt) is) maj) with
  | none =>
    rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
    obtain ⟨rfl, rfl⟩ := hBody
    exact ⟨_, _, _, ⟦rl⟧, hrecrDen, hrhsDen, hresDen, hstep, hresTy⟩
  | some w₀ =>
    rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
    obtain ⟨rfl, rfl⟩ := hBody
    obtain ⟨r'₂, w', hdr'₂, hdw', hdefW⟩ := ih.whnfAt hΓ hctx hresDen hwa
    have hr2Eq := hrhsDen.unique_of_noProj (noRecWhnfAt_noProj hwa).1 hdr'₂
    rw [← hr2Eq] at hdefW
    exact ⟨_, w', _, ⟦rl⟧, hrecrDen, hdw', hresDen, hstep.trans hdefW, hresTy⟩


private theorem noRecInferWhnf_recr_inl_body {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI kIa : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n pos s₀ : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is idxTele : Array KExpr}
    {maj wmaj tmaj mHead w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hke : kE₀[pos]? = some (.inductive kIa))
    (hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls && checkLevelValid ℓ fl && kIa.recAllowed ℓ fls fl) = true)
    (hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps = true)
    (hmsSz : (ms.size == kIa.motiveCount) = true)
    (hminsSz : (mins.size == kIa.minorCount) = true)
    (hokMP : ((List.range kIa.nsorts).all fun t =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inl t) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[t]?.getD default) mTy
      | none => false) = true)
    (hokMA : ((List.range kIa.nnested).all fun a =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inr a) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[kIa.nsorts + a]?.getD default) mTy
      | none => false) = true)
    (hokMinP : ((List.range kIa.nsorts).all fun t =>
      match kIa.ctors[t]? with
      | some cs => (List.range cs.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inl t) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inl t) c]?.getD default) cTy
      | none => false) = true)
    (hokMinA : ((List.range kIa.nnested).all fun a =>
      match kIa.auxSorts[a]? with
      | some kaux => (List.range kaux.ctors.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inr a) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inr a) c]?.getD default) cTy
      | none => false) = true)
    (hidx : kIa.indices[s₀]? = some idxTele)
    (hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is = true)
    (hmaj : noRecInferWhnf kE₀ kI ℓ fuel true ctx maj = some (wmaj, tmaj))
    (hconvMaj : noRecConvType kE₀ kI ℓ fuel ctx tmaj (KExpr.ind pos s₀ fls ps is) = true)
    (hmHead : ms[kIa.motiveIdx (.inl s₀)]? = some mHead)
    (hchkRes : noRecCheck kE₀ kI ℓ fuel ctx (KExpr.app (kApps mHead is) maj) (.sort fl) = true)
    (hBody : pure (.recr pos (.inl s₀) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj) = some (w, ty) ∨
      ∃ cpos cs c cfls cps fds recFds, wmaj = .ctor cpos cs c cfls cps fds recFds ∧
        (if cpos == pos && cs == s₀ && kLevelsEq ℓ cfls fls && cps == ps then
          match kIa.ctors[s₀]?.bind (·[c]?), mins[kIa.minorIdx (.inl s₀) c]?, kIa.indices[s₀]? with
          | some kc, some vmin, some idxTele =>
            if fds.size == kc.ordinary.size && recFds.size == kc.recursive.size then
              let okOrd := (List.range kc.ordinary.size).all fun f =>
                let kf := kc.ordinary[f]?.getD default
                noRecCheck kE₀ kI ℓ fuel ctx (fds[f]?.getD default)
                  (kf.type.instSubst fls (ps ++ fds.extract 0 f) 0)
              let okRec := (List.range kc.recursive.size).all fun f =>
                let krf := kc.recursive[f]?.getD default
                noRecCheck kE₀ kI ℓ fuel ctx (recFds[f]?.getD default)
                  ((kRecFieldTypeExpr pos kIa kc.ordinary.size krf).instSubst fls (ps ++ fds) 0)
              let tgtIs := kc.targetIndices.map (·.instSubst fls (ps ++ fds) 0)
              let iotaTy := KExpr.app (kApps mHead tgtIs) (.ctor pos s₀ c fls ps fds recFds)
              let rhs := noRecPrimaryIotaRhs pos kIa kc fls fl ps ms mins fds recFds vmin
              if okOrd && okRec &&
                  noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is tgtIs &&
                  noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) &&
                  noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy &&
                  noRecConvAt kE₀ kI ℓ fuel ctx (KExpr.app (kApps mHead is) maj) iotaTy (.sort fl) then
                match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs (KExpr.app (kApps mHead is) maj) with
                | some w => pure (w, KExpr.app (kApps mHead is) maj)
                | none => pure (rhs, KExpr.app (kApps mHead is) maj)
              else pure (.recr pos (.inl s₀) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
            else pure (.recr pos (.inl s₀) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
          | _, _, _ => pure (.recr pos (.inl s₀) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
        else pure (.recr pos (.inl s₀) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨hflsSz, hflsVal⟩, hflVal⟩, hrecAl⟩ := hv
  obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
  have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
  obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
  obtain ⟨rl, hdrl⟩ := checkLevelValid_sound hflVal
  have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
  have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
    dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
  have hdena' : KInductive.Denotes E' (.there ηa) kIa (E'.get (.there ηa)).block := by
    rw [hblk]; exact hdena.map (E₂ := E') (.step .refl)
  have hrecAllowed : (E'.get (.there ηa)).block.RecAllowed (fun j => ⟦rls j⟧) ⟦rl⟧ :=
    KInductive.recAllowed_sound hdena' hflsSz' hdrls hdrl hrecAl
  simp only [beq_iff_eq] at hmsSz hminsSz
  obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
    hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
  have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
    intro p; have hp := hpsTy p; rw [proj_castZero_subst_append_elim0] at hp; rw [hblk]; exact hp
  have hmsSz' : ms.size = ιa.motiveCount := by
    rw [hmsSz]; unfold KInductive.motiveCount KInductive.nsorts KInductive.nnested IndSig.motiveCount
    rw [hdena'.ctorsSize, hdena'.auxSize]
  have hminsSz' : mins.size = ιa.minorCount := hminsSz.trans (kInductive_minorCount_eq hdena')
  have hmIdxEq : ∀ t : ιa.SortIdx, kIa.motiveIdx (IndSig.sortIdxToSum t) = ιa.motiveIdx t := fun t => by
    cases t with
    | inl _ => rfl
    | inr _ => simp [KInductive.motiveIdx, KInductive.nsorts, IndSig.motiveIdx, IndSig.sortIdxToSum, hdena'.ctorsSize]
  have hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)),
      kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c :=
    kInductive_minorIdx_eq hdena'
  choose ms' hdms hmsTy using noRecInferWhnf_recr_motives hkE₀ ih hΓ hctx hdena hlu' hdena' hflsSz' hdrls hdrl hpsSz hdps hmsSz' hokMP hokMA
  choose mins' hdmins hminsTy using noRecInferWhnf_recr_minors hkE₀ ih hΓ hctx hdena hlu' hdena' hflsSz' hdrls hpsSz hdps hmsSz' hdms hminsSz' hminIdxEq hokMinP hokMinA
  have hs₀ : s₀ < ιa.nsorts := by
    have : s₀ < kIa.indices.size := by
      by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
    rw [hdena'.indicesSize] at this; exact this
  have hidxEq : idxTele = kIa.indices[s₀]'(by rw [hdena'.indicesSize]; exact hs₀) := by
    rw [Array.getElem?_eq_getElem (by rw [hdena'.indicesSize]; exact hs₀), Option.some.injEq] at hidx
    exact hidx.symm
  subst hidxEq
  have hmHead_lt : s₀ < ms.size := by have := ιa.motiveIdx_lt (.inl ⟨s₀, hs₀⟩); simp [IndSig.motiveIdx] at this; omega
  have hmHeadEq : mHead = ms[s₀]'hmHead_lt := by
    simp only [KInductive.motiveIdx, Array.getElem?_eq_getElem hmHead_lt, Option.some.injEq] at hmHead
    exact hmHead.symm
  subst hmHeadEq
  obtain ⟨hisSz, is', hdis, hisTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
    ((hdena.indices ⟨s₀, hs₀⟩).map (E₂ := E') (.step .refl)) hchkI
  have hisTy' : ∀ i, DefeqNoRec E₀ I Γ (is' i) (is' i)
      (E'.allIndexType (.there ηa) (fun j => ⟦rls j⟧) (.inl ⟨s₀, hs₀⟩) ps' is' i) := by
    intro i; rw [Env.allIndexType_inl, hblk]; exact hisTy i
  obtain ⟨maj', wmaj', tmaj', _, hdmaj, hdwmaj, hdtmaj, hdefMaj, _⟩ := ih.inferWhnf hΓ hctx hmaj
  have hmajTyDen : KExpr.Denotes E' ℓ n (KExpr.ind pos s₀ fls ps is)
      ((E'.get (.there ηa)).block.sortType (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ps' is') :=
    .ind hs₀ hlu' hflsSz' hdrls hpsSz hdps hisSz hdis
  obtain ⟨tm₁, tm₂, hdtm₁, hdtm₂, hconvTm⟩ := ih.convType hΓ hctx hconvMaj
  obtain rfl := hdtmaj.unique_of_noProj (noRecConvType_noProj hconvMaj).1 hdtm₁
  obtain rfl := hmajTyDen.unique_of_noProj (noRecConvType_noProj hconvMaj).2 hdtm₂
  have hmajTyped : DefeqNoRec E₀ I Γ maj' wmaj'
      ((E'.get (.there ηa)).block.sortType (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ps' is') :=
    hconvTm.conv hdefMaj
  have hresDen : KExpr.Denotes E' ℓ n (KExpr.app (kApps (ms[s₀]'hmHead_lt) is) maj)
      (Inductive.motiveResult (ms' (.inl ⟨s₀, hs₀⟩)) is' maj') :=
    .app (kApps_denotes (hdms (.inl ⟨s₀, hs₀⟩)) hisSz hdis) hdmaj
  obtain ⟨res', hdres', hresTy⟩ := ih.check hΓ hctx (.sort hdrl) hchkRes
  obtain rfl := hresDen.unique_of_noProj (noRecCheck_noProj hchkRes).1 hdres'
  have hrecrDF : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms' (.inl ⟨s₀, hs₀⟩)) is' maj') :=
    .recrDF hrecAllowed hpsTy' hmsTy hminsTy hisTy' hmajTyped.left hresTy trivial
  have hrecrDen : KExpr.Denotes E' ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj)
      (.recr (.there ηa) (.inl ⟨s₀, hs₀⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') :=
    .recr hlu' rfl hflsSz' hdrls hdrl hpsSz hdps hmsSz' hdms hminsSz' hdmins hisSz hdis hdmaj
  -- Check whether iota fired or fallback returned
  have hfallback : pure (.recr pos (.inl s₀) fls fl ps ms mins is maj,
        KExpr.app (kApps (ms[s₀]'hmHead_lt) is) maj) = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes E' ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj) e' ∧
        KExpr.Denotes E' ℓ n w w' ∧
        KExpr.Denotes E' ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u) := by
    intro hf; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨_, _, _, ⟦rl⟧, hrecrDen, hrecrDen, hresDen, hrecrDF, hresTy⟩
  rcases hBody with hf | ⟨cpos, cs, c, cfls, cps, fds, recFds, rfl, hBody⟩
  · exact hfallback hf
  ·
    split at hBody; swap; exact hfallback hBody
    rename_i hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨⟨hcposEq, hcsEq⟩, hcflsEq⟩, hcpsEq⟩ := hmatch
    subst cpos; subst cs; subst cps
    cases hdwmaj with | @ctor _ _ _ _ _ _ _ _ _ _ _ cps' hs_c hc_c fds' recFds' hlu_c hcfls_sz hdcfls hcps_sz hdcps hfds_sz hdfds hrec_sz hdrec =>
    have hpairC := Option.some.inj (hlu'.symm.trans hlu_c)
    cases hpairC
    have hlsC := kLevelsEq_sound hcflsEq hcfls_sz hflsSz' hdcfls hdrls
    have hpsC : cps' = ps' := funext fun p =>
      (hdcps p).unique_of_noProj (noProj_ctor_param (noRecInferWhnf_noProj hmaj).2.1 p.val _) (hdps p)
    subst cps'
    have hsC : s₀ < kIa.ctors.size := by rw [hdena'.ctorsSize]; exact hs₀
    have hcC : c < kIa.ctors[s₀].size := by rw [hdena'.ctorsRow ⟨s₀, hs₀⟩]; exact hc_c
    have hmin_lt : kIa.minorIdx (.inl s₀) c < mins.size := by
      have h1 : kIa.minorIdx (.inl s₀) c = ιa.minorIdx (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩ :=
        by simpa [IndSig.sortIdxToSum] using hminIdxEq (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩
      rw [h1]; have := ιa.minorIdx_lt (.inl ⟨s₀, hs₀⟩) ⟨c, hc_c⟩; omega
    simp only [Array.getElem?_eq_getElem hsC, Option.bind_some, Array.getElem?_eq_getElem hcC,
      Array.getElem?_eq_getElem hmin_lt,
      Array.getElem?_eq_getElem (show s₀ < kIa.indices.size by rw [hdena'.indicesSize]; exact hs₀)] at hBody
    split at hBody; swap; exact hfallback hBody
    split at hBody; swap; exact hfallback hBody
    rename_i _ hcond
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcond
    obtain ⟨⟨⟨⟨⟨hokO, hokR⟩, hconvIs⟩, hchkIotaTy⟩, hchkRhs⟩, hconvIotaRes⟩ := hcond
    exact noRecInferWhnf_recr_inl_iota
      ⟨rls, rl, ps', ms', mins', ih, hΓ, hctx, hlu', hdena', hrecAllowed, hflsSz', hdrls, hdrl, hpsSz, hdps, hpsTy', hmsSz', hdms, hmsTy, hminsSz', hdmins, hminsTy, hminIdxEq⟩
      hs₀ hc_c hsC hcC (by rw [hdena'.indicesSize]; exact hs₀) hmin_lt hmHead_lt hisSz hdis hmajTyped hlsC hfds_sz hdfds hrec_sz hdrec hresDen hresTy hrecrDen
      ((kIa.ctors[s₀]'hsC)[c]'hcC) rfl hokO hokR _ rfl _ _ _ rfl rfl rfl hconvIs hchkIotaTy hchkRhs hconvIotaRes hBody


private theorem noRecInferWhnf_recr_inl {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos s₀ : Nat} {fls : Array FLevel} {fl : FLevel} {ps ms mins is : Array KExpr} {maj : KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.recr pos (.inl s₀) fls fl ps ms mins is maj) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inl s₀) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hke : kE₀[pos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kIa =>
      simp only at h
      obtain ⟨hv, h⟩ := guard_bind_some h
      obtain ⟨hchkP, h⟩ := guard_bind_some h
      obtain ⟨hmsSz, h⟩ := guard_bind_some h
      obtain ⟨hminsSz, h⟩ := guard_bind_some h
      obtain ⟨hokMP, h⟩ := guard_bind_some h
      obtain ⟨hokMA, h⟩ := guard_bind_some h
      obtain ⟨hokMinP, h⟩ := guard_bind_some h
      obtain ⟨hokMinA, h⟩ := guard_bind_some h
      cases hidx : kIa.indices[s₀]? with
      | none =>
        rw [hidx] at h; simp only [Bool.false_and] at h
        obtain ⟨hf, _⟩ := guard_bind_some h; cases hf
      | some idxTele =>
        rw [hidx] at h; simp only [Bool.true_and] at h
        obtain ⟨hchkI, h⟩ := guard_bind_some h
        cases hmaj : noRecInferWhnf kE₀ kI ℓ fuel true ctx maj with
        | none => rw [hmaj] at h; cases h
        | some pmaj =>
          rcases pmaj with ⟨wmaj, tmaj⟩
          rw [hmaj, Option.bind_some] at h
          dsimp only at h
          obtain ⟨hconvMaj, h⟩ := guard_bind_some h
          cases hmHead : ms[kIa.motiveIdx (.inl s₀)]? with
          | none => rw [hmHead] at h; cases h
          | some mHead =>
            rw [hmHead, Option.bind_some] at h
            obtain ⟨hchkRes, hBody⟩ := guard_bind_some h
            exact noRecInferWhnf_recr_inl_body hkE₀ ih hΓ hctx hke hv hchkP hmsSz hminsSz hokMP hokMA hokMinP hokMinA hidx hchkI hmaj hconvMaj hmHead hchkRes (by
              cases wmaj with
              | ctor cpos cs c cfls cps fds recFds =>
                dsimp only at hBody
                exact .inr ⟨cpos, cs, c, cfls, cps, fds, recFds, rfl, hBody⟩
              | _ =>
                dsimp only at hBody
                exact .inl hBody)
    | _ => cases h

private theorem noRecAuxIotaRhs_denotes {ζ₀ : Sigs} {ι ιa : IndSig}
    {kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ n pos a c : Nat}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins fds recFds : Array KExpr}
    {rls : Fin ιa.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {ms' : ιa.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {mins' : ∀ t : ιa.SortIdx, Fin (ιa.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (ha : a < ιa.nnested) (hcA_lt : c < ιa.auxNctors ⟨a, ha⟩)
    {fdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hmin_lt : kIa.minorIdx (.inr a) c < mins.size)
    (hlu' : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨.inductive ιa, .there ηa⟩)
    (hdena' : KInductive.Denotes (E₀.snoc (.inductive I)) (.there ηa) kIa ((E₀.snoc (.inductive I)).get (.there ηa)).block)
    (hflsSz' : fls.size = ιa.nlevels)
    (hdrls : ∀ j : Fin ιa.nlevels, FLevel.Denotes (fls[j.val]'(hflsSz'.symm ▸ j.isLt)) (rls j))
    (hdrl : FLevel.Denotes fl rl)
    (hpsSz : ps.size = ιa.nparams)
    (hdps : ∀ p : Fin ιa.nparams, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ps[p.val]'(hpsSz.symm ▸ p.isLt)) (ps' p))
    (hmsSz' : ms.size = ιa.motiveCount)
    (hdms : ∀ t : ιa.SortIdx, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[ιa.motiveIdx t]'(hmsSz'.symm ▸ ιa.motiveIdx_lt t)) (ms' t))
    (hminsSz' : mins.size = ιa.minorCount)
    (hdmins : ∀ t c, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (mins[ιa.minorIdx t c]'(hminsSz'.symm ▸ ιa.minorIdx_lt t c)) (mins' t c))
    (hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)), kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c)
    (hfds_sz' : fds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields)
    (hdfdsA : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz'.symm ▸ f.isLt)) (fdsA' f))
    (hrec_sz' : recFds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields)
    (hdrecA : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[f.val]'(hrec_sz'.symm ▸ f.isLt)) (recFdsA' f))
    (kac : KAuxCtor)
    (hkacDen : KAuxCtor.Denotes (E₀.snoc (.inductive I)) (.there ηa) kac ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩)) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
      (noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inr a) c]'hmin_lt))
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxIotaRhs (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA') := by
  let E' := E₀.snoc (.inductive I)
  unfold noRecAuxIotaRhs Inductive.auxIotaRhs
  have hminDen : KExpr.Denotes E' ℓ n (mins[kIa.minorIdx (.inr a) c]'hmin_lt) (mins' (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩) := by
    have h1 : kIa.minorIdx (.inr a) c = ιa.minorIdx (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩ :=
      by simpa [IndSig.sortIdxToSum] using hminIdxEq (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩
    simpa [h1] using hdmins (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩
  refine kApps_denotes (kApps_denotes (kApps_denotes hminDen hfds_sz' hdfdsA) hrec_sz' hdrecA)
    (by rw [Array.size_ofFn]; exact hkacDen.ihFieldPosSize) ?_
  intro r
  simp only [Array.getElem_ofFn]
  have hr_lt : r.val < kac.ihFieldPos.size := by rw [hkacDen.ihFieldPosSize]; exact r.isLt
  have hfpEq : kac.ihFieldPos[r.val]'hr_lt = ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihFieldPos r).val := hkacDen.ihFieldPos r
  have htarEq : kac.ihTarget[r.val]?.getD (.inl 0) = IndSig.sortIdxToSum ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihTarget r) := by
    have hlt : r.val < kac.ihTarget.size := by rw [hkacDen.ihTargetSize]; exact r.isLt
    rw [Array.getElem?_eq_getElem hlt, Option.getD_some]; exact hkacDen.ihTarget r
  have hteleGet : kac.ihTele[r.val]?.getD #[] = kac.ihTele[r.val]'(by rw [hkacDen.ihTeleSize]; exact r.isLt) := by
    rw [Array.getElem?_eq_getElem (by rw [hkacDen.ihTeleSize]; exact r.isLt), Option.getD_some]
  have hidxsGet : kac.ihIndices[r.val]?.getD #[] = kac.ihIndices[r.val]'(by rw [hkacDen.ihIndicesSize]; exact r.isLt) := by
    rw [Array.getElem?_eq_getElem (by rw [hkacDen.ihIndicesSize]; exact r.isLt), Option.getD_some]
  let rExpr := Fin.append fdsA' recFdsA' ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihFieldPos r)
  have hrDen : KExpr.Denotes E' ℓ n
      (if (kac.ihFieldPos[r.val]'hr_lt) < fds.size then fds[kac.ihFieldPos[r.val]'hr_lt]?.getD default
       else recFds[(kac.ihFieldPos[r.val]'hr_lt) - fds.size]?.getD default) rExpr := by
    dsimp only [rExpr]
    rw [hfpEq, hfds_sz']
    cases hfp : (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihFieldPos r using Fin.addCases with
    | left f =>
      simp only [Fin.val_castAdd, f.isLt, ↓reduceIte, Fin.append_left,
        Array.getElem?_eq_getElem (show f.val < fds.size by omega), Option.getD_some]
      exact hdfdsA f
    | right g =>
      simp only [Fin.val_natAdd, show ¬ ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + g.val < (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, Fin.append_right,
        Array.getElem?_eq_getElem (show g.val < recFds.size by omega), Option.getD_some]
      exact hdrecA g
  have haEq : ιa.nparams + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields =
      ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields) := by omega
  have hbEq : ιa.nparams + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r =
      ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields) + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r := by omega
  have hteleDen : KTele.Denotes E' ιa.nlevels
      (ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields))
      (ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields) + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)
      (kac.ihTele[r.val]'(by rw [hkacDen.ihTeleSize]; exact r.isLt))
      (nrCtxCast haEq hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihTele r).instSelf (.there ηa))) :=
    (hkacDen.ihTele r).heqCast haEq hbEq (nrCtxCast_heq haEq hbEq _).symm
  have hidxsDen : ∀ i : Fin (ιa.allNindices ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihTarget r)),
      KExpr.Denotes E' ιa.nlevels
        (ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields) + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)
        ((kac.ihIndices[r.val]'(by rw [hkacDen.ihIndicesSize]; exact r.isLt))[i.val]'(by rw [hkacDen.ihIndicesRow r]; exact i.isLt))
        (nrExprCast hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihIndices r i).instSelf (.there ηa))) := fun i =>
    (hkacDen.ihIndices r i).heqCast hbEq (nrExprCast_heq hbEq _).symm
  obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu' hteleDen (hkacDen.ihIndicesRow r) hidxsDen
    (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append fdsA' recFdsA') rExpr
  have hflsPushSz : (fls.push fl).size = ιa.nlevels + 1 := by simp [hflsSz']
  have hflsPushDen : ∀ j : Fin (ιa.nlevels + 1),
      FLevel.Denotes ((fls.push fl)[j.val]'(hflsPushSz.symm ▸ j.isLt)) (snocFn rls rl j) := fun j => by
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      have heq : (fls.push fl)[ιa.nlevels]'(by simp [hflsSz']) = fl := by
        simpa [hflsSz'] using Array.getElem_push_eq (xs := fls) (x := fl)
      rw [heq, snocFn_last]; exact hdrl
    | cast j₀ =>
      simp only [Fin.val_castSucc, snocFn_castSucc]
      rw [Array.getElem_push_lt (by rw [hflsSz']; exact j₀.isLt)]
      exact hdrls j₀
  have hfgSz : (fds ++ recFds).size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields := by
    simp [hfds_sz', hrec_sz']
  have hfgDen : ∀ v : Fin ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields),
      KExpr.Denotes E' ℓ n ((fds ++ recFds)[v.val]'(hfgSz.symm ▸ v.isLt)) (Fin.append fdsA' recFdsA' v) := fun v => by
    cases v using Fin.addCases with
    | left f =>
      simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show f.val < fds.size by omega)]
      exact hdfdsA f
    | right g =>
      have hge : fds.size ≤ (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + g.val := by omega
      have hsub : (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + g.val - fds.size = g.val := by omega
      simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
      simpa only [hsub] using hdrecA g
  have hsubArrEq : ms ++ mins ++ #[if kac.ihFieldPos[r.val]'hr_lt < fds.size then fds[kac.ihFieldPos[r.val]'hr_lt]?.getD default else recFds[(kac.ihFieldPos[r.val]'hr_lt) - fds.size]?.getD default] ++ ps ++ fds ++ recFds =
      ms ++ mins ++ #[if kac.ihFieldPos[r.val]'hr_lt < fds.size then fds[kac.ihFieldPos[r.val]'hr_lt]?.getD default else recFds[(kac.ihFieldPos[r.val]'hr_lt) - fds.size]?.getD default] ++ ps ++ (fds ++ recFds) := by
    simp [Array.append_assoc]
  change KExpr.Denotes E' ℓ n (KExpr.instSubst (fls.push fl)
    (ms ++ mins ++ #[if kac.ihFieldPos[r.val]'hr_lt < fds.size then fds[kac.ihFieldPos[r.val]'hr_lt]?.getD default else recFds[(kac.ihFieldPos[r.val]'hr_lt) - fds.size]?.getD default] ++ ps ++ fds ++ recFds) 0 _) _
  rw [hsubArrEq]
  have hsubSz : (ms ++ mins ++ #[if kac.ihFieldPos[r.val]'hr_lt < fds.size then fds[kac.ihFieldPos[r.val]'hr_lt]?.getD default else recFds[(kac.ihFieldPos[r.val]'hr_lt) - fds.size]?.getD default] ++ ps ++ (fds ++ recFds)).size =
      (ιa.motiveCount + ιa.minorCount + 1) + (ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields)) := by
    simp [hmsSz', hminsSz', hpsSz, hfgSz]; omega
  have hsubDen := kExpr_denotes_recIH_sub hmsSz' hdms hminsSz' hdmins hrDen hpsSz hdps hfgSz hfgDen hsubSz
  have hihDen' : KExpr.Denotes E' (ιa.nlevels + 1)
      ((ιa.motiveCount + ιa.minorCount + 1) + (ιa.nparams + ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields + (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields)))
      (mkRecIHExpr pos kIa.nlevels kIa.params.size ms.size mins.size (fds.size + recFds.size)
        (kac.ihTarget[r.val]?.getD (.inl 0)) (kac.ihTele[r.val]?.getD #[]) (kac.ihIndices[r.val]?.getD #[])) ihE' := by
    rw [htarEq, hteleGet, hidxsGet, hdena'.nlevelsEq, hdena'.params.size, hmsSz', hminsSz', hfds_sz', hrec_sz']
    exact hihDen
  have hinst := KExpr.instSubst0_denotes hflsPushSz hflsPushDen hsubSz hsubDen hihDen'
  have hfn : (fun j : Fin (ιa.nlevels + 1) => (⟦snocFn rls rl j⟧ : Level ℓ)) =
      snocFn (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rl⟧ := by
    funext j; cases j using Fin.lastCases <;> simp [snocFn_last, snocFn_castSucc]
  rw [hfn] at hinst
  change KExpr.Denotes E' ℓ n _ (Expr.subst _ (Expr.instL _ ihE')) at hinst
  rw [hihEq] at hinst
  have hsub_eq : Ctx.lam
        (Expr.recr (.there ηa) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          (fun i => (ps' i).wkN ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
          (fun t => (ms' t).wkN ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
          (fun t c' => (mins' t c').wkN ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
          (fun i => Expr.subst (Subst.liftN (Fin.append ps' (Fin.append fdsA' recFdsA')) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
            (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (nrExprCast hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihIndices r i).instSelf (.there ηa)))))
          (rExpr.applyBound ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)))
        (Ctx.substN (Fin.append ps' (Fin.append fdsA' recFdsA')) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)
          (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (nrCtxCast haEq hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihTele r).instSelf (.there ηa))))) =
      ((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).iotaIH (.there ηa) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA' recFdsA' r) := by
    unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
    have hsub : Fin.append ps' (Fin.append fdsA' recFdsA') ≍ Fin.append (Fin.append ps' fdsA') recFdsA' :=
      Function.hfunext (congrArg Fin (by omega)) fun v₁ v₂ hv => by
        cases v₂ using Fin.addCases with
        | left u =>
          cases u using Fin.addCases with
          | left p =>
            have h1 : v₁ = Fin.castAdd _ p := Fin.ext (by
              have := fin_val_eq_of_heq (by omega) hv; simp [this])
            subst h1; simp
          | right f =>
            have h1 : v₁ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by
              have := fin_val_eq_of_heq (by omega) hv; simp [this])
            subst h1; simp
        | right rf =>
          have h1 : v₁ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by
            have := fin_val_eq_of_heq (by omega) hv; simp [this]; omega)
          subst h1; simp
    have hsubLift : Subst.liftN (Fin.append ps' (Fin.append fdsA' recFdsA')) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r) ≍
        Subst.liftN (Fin.append (Fin.append ps' fdsA') recFdsA') ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r) :=
      congr(Subst.liftN (m := $(by omega)) $hsub _)
    have h1 : Ctx.substN (Fin.append ps' (Fin.append fdsA' recFdsA')) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)
          ((nrCtxCast haEq hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihTele r).instSelf (.there ηa))){fun j => (⟦rls j⟧ : Level ℓ)}) =
        Ctx.substN (Fin.append (Fin.append ps' fdsA') recFdsA') ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r)
          ((((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihTele r).instSelf (.there ηa)){fun j => (⟦rls j⟧ : Level ℓ)}) :=
      eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
        $(nrCtxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihTele r).instSelf (.there ηa)))))
    have h2 : (fun i => Expr.subst
          (Subst.liftN (Fin.append ps' (Fin.append fdsA' recFdsA')) ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
          (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (nrExprCast hbEq (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihIndices r i).instSelf (.there ηa))))) =
        (fun i => Expr.subst
          (Subst.liftN (Fin.append (Fin.append ps' fdsA') recFdsA') ((ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ihArity r))
          (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihIndices r i).instSelf (.there ηa)))) := by
      funext i
      exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
        $(nrExprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩).ihIndices r i).instSelf (.there ηa)))))
    rw [h1, h2]
  rw [hsub_eq] at hinst
  exact hinst


private structure AuxRecrData {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins : Array KExpr}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (kIc : KInductive) (a : Nat) (ha : a < ιa.nnested) (kaux : KAuxSort)
    (is : Array KExpr) (maj : KExpr) where
  hsIc : kaux.sort < kIc.indices.size
  hmHead_lt : kIa.motiveIdx (.inr a) < ms.size
  isC' : Fin ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nindices
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort) → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  maj' : Expr (ζ₀.snoc (.inductive ι)) ℓ n
  rlsAux : Fin (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nlevels → RawLevel ιa.nlevels
  hkIc_den' : KInductive.Denotes (E₀.snoc (.inductive I)) (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head kIc
    ((E₀.snoc (.inductive I)).get (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head).block
  hauxDen' : KAuxSort.Denotes (E₀.snoc (.inductive I)) (.there ηa) kaux (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩)
  hluC' : (ζ₀.snoc (.inductive ι)).lookup kaux.containerPos = some ⟨.inductive (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig, (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head⟩
  hauxLsSz : (kaux.levels.map (·.inst fls)).size = (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nlevels
  hauxLsDen : ∀ j, FLevel.Denotes ((kaux.levels.map (·.inst fls))[j.val]'(hauxLsSz.symm ▸ j.isLt)) ((rlsAux j){D.rls})
  hauxLsEq : (fun j => (⟦(rlsAux j){D.rls}⟧ : Level ℓ)) = ((E₀.snoc (.inductive I)).get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧)
  hauxPsSz : (kaux.params.map (·.instSubst fls ps 0)).size = (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nparams
  hauxPsDen : ∀ q, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ((kaux.params.map (·.instSubst fls ps 0))[q.val]'(hauxPsSz.symm ▸ q.isLt))
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps' q)
  hidxTeleDen : KTele.Denotes (E₀.snoc (.inductive I)) (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nlevels
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nparams
    ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nparams +
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nindices (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort)
    (kIc.indices[kaux.sort]'hsIc)
    (((E₀.snoc (.inductive I)).get (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head).block.indices
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort)
  hisSzC : is.size = (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nindices
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort
  hdisC : ∀ i, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (is[i.val]'(hisSzC.symm ▸ i.isLt)) (isC' i)
  hmHeadDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (ms[kIa.motiveIdx (.inr a)]'hmHead_lt) (D.ms' (.inr ⟨a, ha⟩))
  hresDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'hmHead_lt) is) maj)
    (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) (fun i => isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) maj')
  hresTy : DefeqNoRec E₀ I Γ (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) (fun i => isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) maj')
    (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) (fun i => isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) maj') (.sort ⟦D.rl⟧)
  hrecrDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj)
    (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' (fun i => isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) maj')

private theorem noRecInferWhnf_recr_inr_fields {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa kIc : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos a c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is fds recFds : Array KExpr}
    {maj : KExpr}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (ha : a < ιa.nnested) (hcA_lt : c < ιa.auxNctors ⟨a, ha⟩)
    (kaux : KAuxSort)
    (A : AuxRecrData D kIc a ha kaux is maj)
    (hs_c : kaux.sort < (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nsorts)
    (hc_c : c < (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nctors ⟨kaux.sort, hs_c⟩)
    (hsCC : kaux.sort < kIc.ctors.size)
    (hcCC : c < (kIc.ctors[kaux.sort]'hsCC).size)
    (kcA : KCtor) (hkcA : kcA = (kIc.ctors[kaux.sort]'hsCC)[c]'hcCC)
    (hsort_c : (⟨kaux.sort, hs_c⟩ : Fin (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nsorts) =
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort)
    {fdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hfds_sz' : fds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields)
    (hdfdsA : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz'.symm ▸ f.isLt)) (fdsA' f))
    (hrec_sz' : recFds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields)
    (hdrecA : ∀ r, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[r.val]'(hrec_sz'.symm ▸ r.isLt)) (recFdsA' r))
    (hkcAden : KCtor.Denotes (E₀.snoc (.inductive I)) (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head kcA
      (((E₀.snoc (.inductive I)).get (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head).block.ctors
        (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort
        ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nctors_eq.symm)))
    (hokO : ∀ x < kcA.ordinary.size,
      noRecCheck kE₀ kI ℓ fuel ctx (fds[x]?.getD default)
        ((kcA.ordinary[x]?.getD default).type.instSubst (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds.extract 0 x) 0) = true)
    (hokR : ∀ x < kcA.recursive.size,
      noRecCheck kE₀ kI ℓ fuel ctx (recFds[x]?.getD default)
        ((kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size (kcA.recursive[x]?.getD default)).instSubst
          (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds) 0) = true) :
    (∀ f : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields,
      DefeqNoRec E₀ I Γ (fdsA' f) (fdsA' f)
        (let B := ((E₀.snoc (.inductive I)).get (.there ηa)).block
         let aux := B.auxSorts ⟨a, ha⟩
         let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
         let c' := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).1.symm)).type{B.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧)}.subst
           (Fin.append (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
             fun prev : Fin f.val => fdsA' (prev.castLE f.isLt.le)))) ∧
    (∀ f : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields,
      DefeqNoRec E₀ I Γ (recFdsA' f) (recFdsA' f)
        (let B := ((E₀.snoc (.inductive I)).get (.there ηa)).block
         let aux := B.auxSorts ⟨a, ha⟩
         let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
         let c' := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).2.symm)).instantiatedType
           I_a aux.head (B.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧))
           (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
           (Fin.append (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
             fun g => fdsA' (g.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).1)))) ∧
    (∃ hcatFullSz : (kaux.params.map (·.instSubst fls ps 0) ++ fds).size =
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nparams +
        ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.ctors
          (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort
          ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nctors_eq.symm)).nfields,
      ∀ v, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ((kaux.params.map (·.instSubst fls ps 0) ++ fds)[v.val]'(hcatFullSz.symm ▸ v.isLt))
        (Fin.append (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
          (fun g => fdsA' (g.cast ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctorArity_eq ⟨c, hcA_lt⟩).1)) v)) := by
  rcases D with ⟨rls, rl, ps', ms', mins', ih, hΓ, hctx, hlu', hdena', hrecAllowed, hflsSz', hdrls, hdrl, hpsSz, hdps, hpsTy', hmsSz', hdms, hmsTy, hminsSz', hdmins, hminsTy, hminIdxEq⟩
  rcases A with ⟨hsIc, hmHead_lt, isC', maj', rlsAux, hkIc_den', hauxDen', hluC', hauxLsSz, hauxLsDen, hauxLsEq, hauxPsSz, hauxPsDen, hidxTeleDen, hisSzC, hdisC, hmHeadDen, hresDen, hresTy, hrecrDen⟩
  let E' := E₀.snoc (.inductive I)
  let haux := (E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩
  have harity := haux.ctorArity_eq ⟨c, hcA_lt⟩
  have hauxPsSz' : (kaux.params.map (·.instSubst fls ps 0)).size = haux.containerSig.nparams := hauxPsSz
  have hauxParamsSz : kaux.params.size = haux.containerSig.nparams := hauxDen'.paramsSize
  have hfdsTyA : ∀ f : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields,
      DefeqNoRec E₀ I Γ (fdsA' f) (fdsA' f)
        (let B := (E'.get (.there ηa)).block
         let aux := B.auxSorts ⟨a, ha⟩
         let I_a := (E'.get aux.head).block
         let c' := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).1.symm)).type{B.auxLevels ⟨a, ha⟩ (fun j => ⟦rls j⟧)}.subst
           (Fin.append (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
             fun prev : Fin f.val => fdsA' (prev.castLE f.isLt.le))) := by
    intro f
    have hf_lt : f.val < kcA.ordinary.size := by rw [hkcAden.ordinarySize, harity.1]; exact f.isLt
    have hfc := hokO f.val hf_lt
    simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
      Array.getElem?_eq_getElem (show f.val < fds.size by omega)] at hfc
    have hcatSz : (kaux.params.map (·.instSubst fls ps 0) ++ fds.extract 0 f.val).size = haux.containerSig.nparams + f.val := by
      simp [hauxPsSz', Array.size_extract]; omega
    have hcatDen : ∀ v : Fin (haux.containerSig.nparams + f.val),
        KExpr.Denotes E' ℓ n ((kaux.params.map (·.instSubst fls ps 0) ++ fds.extract 0 f.val)[v.val]'(hcatSz.symm ▸ v.isLt))
          (Fin.append ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
            (fun prev : Fin f.val => fdsA' (prev.castLE f.isLt.le)) v) := by
      intro v; cases v using Fin.addCases with
      | left q => simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show q.val < (kaux.params.map (·.instSubst fls ps 0)).size by rw [hauxPsSz']; exact q.isLt)]; exact hauxPsDen q
      | right g =>
        have hge : (kaux.params.map (·.instSubst fls ps 0)).size ≤ haux.containerSig.nparams + g.val := by rw [hauxPsSz']; omega
        have hsub : haux.containerSig.nparams + g.val - kaux.params.size = g.val := by rw [hauxParamsSz]; omega
        rw [Fin.append_right]
        simp only [Fin.val_natAdd, Array.getElem_append_right hge, Array.getElem_extract, Array.size_map, Nat.zero_add]
        simpa [hsub] using hdfdsA (g.castLE f.isLt.le)
    have hfDen := KExpr.instSubst0_denotes hauxLsSz hauxLsDen hcatSz hcatDen (hkcAden.ordinary (f.cast harity.1.symm)).type
    rw [hauxLsEq] at hfDen
    obtain ⟨a', hda', htya'⟩ := ih.check hΓ hctx hfDen hfc
    obtain rfl := hda'.unique_of_noProj (noRecCheck_noProj hfc).1 (hdfdsA f)
    convert htya' using 1
  have hcatFullSz : (kaux.params.map (·.instSubst fls ps 0) ++ fds).size =
      haux.containerSig.nparams + (haux.containerSig.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).nfields := by
    rw [Array.size_append, hauxPsSz, hfds_sz', harity.1]
  have hcatFullDen : ∀ v : Fin (haux.containerSig.nparams + (haux.containerSig.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).nfields),
      KExpr.Denotes E' ℓ n ((kaux.params.map (·.instSubst fls ps 0) ++ fds)[v.val]'(hcatFullSz.symm ▸ v.isLt))
        (Fin.append ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
          (fun g => fdsA' (g.cast harity.1)) v) := by
    intro v; cases v using Fin.addCases with
    | left q => simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show q.val < (kaux.params.map (·.instSubst fls ps 0)).size by rw [hauxPsSz']; exact q.isLt)]; exact hauxPsDen q
    | right g =>
      have hge : (kaux.params.map (·.instSubst fls ps 0)).size ≤ haux.containerSig.nparams + g.val := by rw [hauxPsSz']; omega
      have hsub : haux.containerSig.nparams + g.val - kaux.params.size = g.val := by rw [hauxParamsSz]; omega
      rw [Fin.append_right]
      simp only [Fin.val_natAdd, Array.getElem_append_right hge, Array.size_map]
      simpa [hsub] using hdfdsA (g.cast harity.1)
  have hrecFdsTyA : ∀ f : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields,
      DefeqNoRec E₀ I Γ (recFdsA' f) (recFdsA' f)
        (let B := (E'.get (.there ηa)).block
         let aux := B.auxSorts ⟨a, ha⟩
         let I_a := (E'.get aux.head).block
         let c' := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast aux.nctors_eq.symm
         ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).2.symm)).instantiatedType
           I_a aux.head (B.auxLevels ⟨a, ha⟩ (fun j => ⟦rls j⟧))
           (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
           (Fin.append (B.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
             fun g => fdsA' (g.cast (aux.ctorArity_eq ⟨c, hcA_lt⟩).1))) := by
    intro f
    have hf_lt : f.val < kcA.recursive.size := by rw [hkcAden.recursiveSize, harity.2]; exact f.isLt
    have hfc := hokR f.val hf_lt
    simp only [Array.getElem?_eq_getElem hf_lt, Option.getD_some,
      Array.getElem?_eq_getElem (show f.val < recFds.size by omega)] at hfc
    obtain ⟨rfE', hrfEDen, hrfEEq⟩ := kRecFieldTypeExpr_spec hluC' hkIc_den'
      (s := haux.sort) (c := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)
      (f.cast harity.2.symm)
      ((E'.get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦rls j⟧))
      ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps')
      (fun g => fdsA' (g.cast harity.1))
    have hrfEDen0 : KExpr.Denotes E' haux.containerSig.nlevels
        (haux.containerSig.nparams + (haux.containerSig.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).nfields)
        (kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size (kcA.recursive[f.val]'hf_lt)) rfE' := by
      have heq : kcA = (kIc.ctors[haux.sort.val]'(by rw [hkIc_den'.ctorsSize]; exact haux.sort.isLt))[c]'(by rw [hkIc_den'.ctorsRow haux.sort]; exact hsort_c ▸ hc_c) := by
        rw [hkcA]; exact array_getElem_eq_of_arr (array_getElem_eq_of_idx hauxDen'.sortEq)
      have hordEq : kcA.ordinary.size = (haux.containerSig.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).nfields :=
        hkcAden.ordinarySize
      have hrfEq : kcA.recursive[f.val]'hf_lt =
          (((kIc.ctors[haux.sort.val]'(by rw [hkIc_den'.ctorsSize]; exact haux.sort.isLt))[c]'(by rw [hkIc_den'.ctorsRow haux.sort]; exact hsort_c ▸ hc_c)).recursive[f.val]'(by rw [← heq]; exact hf_lt)) :=
        array_getElem_eq_of_arr (congrArg KCtor.recursive heq)
      rw [hordEq, hrfEq]
      exact hrfEDen
    have hrfEDen' := KExpr.instSubst0_denotes hauxLsSz hauxLsDen hcatFullSz hcatFullDen hrfEDen0
    rw [hauxLsEq, hrfEEq] at hrfEDen'
    obtain ⟨a', hda', htya'⟩ := ih.check hΓ hctx hrfEDen' hfc
    obtain rfl := hda'.unique_of_noProj (noRecCheck_noProj hfc).1 (hdrecA f)
    unfold Ctor.recursiveFieldExpr at htya'
    exact htya'
  exact ⟨hfdsTyA, hrecFdsTyA, hcatFullSz, hcatFullDen⟩

private structure AuxIotaCtorData {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa kIc : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos a c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is : Array KExpr}
    {maj : KExpr}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (ha : a < ιa.nnested) (hcA_lt : c < ιa.auxNctors ⟨a, ha⟩)
    (kaux : KAuxSort)
    (A : AuxRecrData D kIc a ha kaux is maj)
    (fds recFds : Array KExpr) (kcA : KCtor) (kac : KAuxCtor) : Type where
  hs_c : kaux.sort < (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nsorts
  hc_c : c < (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nctors ⟨kaux.sort, hs_c⟩
  hsCC : kaux.sort < kIc.ctors.size
  hcCC : c < (kIc.ctors[kaux.sort]'hsCC).size
  hcAux : c < kaux.ctors.size
  hmin_lt : kIa.minorIdx (.inr a) c < mins.size
  hkcA : kcA = (kIc.ctors[kaux.sort]'hsCC)[c]'hcCC
  hkac : kac = kaux.ctors[c]'hcAux
  cfls_rls : Fin (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nlevels → RawLevel ℓ
  fds' : Fin ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.ctors ⟨kaux.sort, hs_c⟩ ⟨c, hc_c⟩).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  recFds' : Fin ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.ctors ⟨kaux.sort, hs_c⟩ ⟨c, hc_c⟩).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  hmajTyped : DefeqNoRec E₀ I Γ A.maj'
    (.ctor (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).head ⟨kaux.sort, hs_c⟩ ⟨c, hc_c⟩
      (fun j => ⟦cfls_rls j⟧)
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
      fds' recFds')
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.sortType (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) D.ps' (fun i => A.isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)))
  hlsC : (fun j => (⟦cfls_rls j⟧ : Level ℓ)) = ((E₀.snoc (.inductive I)).get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧)
  hsort_c : (⟨kaux.sort, hs_c⟩ : Fin (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.nsorts) =
    (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).sort
  hfds_sz : fds.size = ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.ctors ⟨kaux.sort, hs_c⟩ ⟨c, hc_c⟩).nfields
  hdfds : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (fds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fds' f)
  hrec_sz : recFds.size = ((((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).containerSig.ctors ⟨kaux.sort, hs_c⟩ ⟨c, hc_c⟩).nrecFields
  hdrec : ∀ f, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (recFds[f.val]'(hrec_sz.symm ▸ f.isLt)) (recFds' f)

private theorem noRecInferWhnf_recr_inr_iota {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa kIc : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos a c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is fds recFds : Array KExpr}
    {maj w ty : KExpr}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (ha : a < ιa.nnested) (hcA_lt : c < ιa.auxNctors ⟨a, ha⟩)
    (kaux : KAuxSort)
    (A : AuxRecrData D kIc a ha kaux is maj)
    (kcA : KCtor) (kac : KAuxCtor)
    (C : AuxIotaCtorData D ha hcA_lt kaux A fds recFds kcA kac)
    (auxLs : Array FLevel) (hauxLs : auxLs = kaux.levels.map (·.inst fls))
    (auxPs : Array KExpr) (hauxPs : auxPs = kaux.params.map (·.instSubst fls ps 0))
    (tgtIs : Array KExpr) (htgtIs : tgtIs = kcA.targetIndices.map fun x => x.instSubst auxLs (auxPs ++ fds) 0)
    (resTy iotaTy rhs : KExpr)
    (hresTyEq : resTy = KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
    (hiotaTyEq : iotaTy = KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) tgtIs) (.ctor kaux.containerPos kaux.sort c auxLs auxPs fds recFds))
    (hrhsEq0 : rhs = noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inr a) c]'C.hmin_lt))
    (hokO : ∀ x < kcA.ordinary.size,
      noRecCheck kE₀ kI ℓ fuel ctx (fds[x]?.getD default)
        ((kcA.ordinary[x]?.getD default).type.instSubst auxLs (auxPs ++ fds.extract 0 x) 0) = true)
    (hokR : ∀ x < kcA.recursive.size,
      noRecCheck kE₀ kI ℓ fuel ctx (recFds[x]?.getD default)
        ((kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size (kcA.recursive[x]?.getD default)).instSubst auxLs (auxPs ++ fds) 0) = true)
    (hconvIs : noRecConvTeleArgs kE₀ kI ℓ fuel ctx auxLs auxPs (kIc.indices[kaux.sort]'A.hsIc) is tgtIs = true)
    (hchkIotaTy : noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) = true)
    (hchkRhs : noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy = true)
    (hconvIotaRes : noRecConvAt kE₀ kI ℓ fuel ctx resTy iotaTy (.sort fl) = true)
    (hBody : (match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs resTy with
      | some w => pure (w, resTy)
      | none => pure (rhs, resTy)) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  have hchkIotaTy' : noRecCheck kE₀ kI ℓ fuel ctx (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) (kcA.targetIndices.map fun x => x.instSubst (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds) 0)) (.ctor kaux.containerPos kaux.sort c (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) fds recFds)) (.sort fl) = true := by
    rw [hiotaTyEq, htgtIs, hauxLs, hauxPs] at hchkIotaTy; exact hchkIotaTy
  have hchkRhs' : noRecCheck kE₀ kI ℓ fuel ctx (noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds (mins[kIa.minorIdx (.inr a) c]'C.hmin_lt)) (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) (kcA.targetIndices.map fun x => x.instSubst (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds) 0)) (.ctor kaux.containerPos kaux.sort c (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) fds recFds)) = true := by
    rw [hrhsEq0, hiotaTyEq, htgtIs, hauxLs, hauxPs] at hchkRhs; exact hchkRhs
  have hconvIotaRes' : noRecConvAt kE₀ kI ℓ fuel ctx (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj) (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) (kcA.targetIndices.map fun x => x.instSubst (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds) 0)) (.ctor kaux.containerPos kaux.sort c (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) fds recFds)) (.sort fl) = true := by
    rw [hresTyEq, hiotaTyEq, htgtIs, hauxLs, hauxPs] at hconvIotaRes; exact hconvIotaRes
  rw [htgtIs, hauxLs, hauxPs] at hconvIs
  rw [hauxLs, hauxPs] at hokO hokR
  let E' := E₀.snoc (.inductive I)
  let haux := (E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩
  let is' : Fin (ιa.allNindices (.inr ⟨a, ha⟩)) → Expr (ζ₀.snoc (.inductive ι)) ℓ n := fun i => A.isC' (i.cast haux.nindices_eq.symm)
  have harity := haux.ctorArity_eq ⟨c, hcA_lt⟩
  have hkcAden : KCtor.Denotes E' haux.head kcA
      ((E'.get haux.head).block.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)) := by
    have h0 := A.hkIc_den'.ctors haux.sort ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)
    have heq : kcA = (kIc.ctors[haux.sort.val]'(by rw [A.hkIc_den'.ctorsSize]; exact haux.sort.isLt))[c]'(by rw [A.hkIc_den'.ctorsRow haux.sort]; exact C.hsort_c ▸ C.hc_c) :=
      C.hkcA.trans (array_getElem_eq_of_arr (array_getElem_eq_of_idx A.hauxDen'.sortEq))
    rw [heq]; simpa only [Fin.val_cast] using h0
  have hkacDen : KAuxCtor.Denotes E' (.there ηa) kac (((E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩).ctors ⟨c, hcA_lt⟩) := by rw [C.hkac]; exact A.hauxDen'.ctors ⟨c, hcA_lt⟩
  have hcastArity := aux_ctor_cast_eq C.hsort_c (c₁ := ⟨c, C.hc_c⟩)
    (c₂ := (⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm) rfl
  have hnfC_eq : (haux.containerSig.ctors ⟨kaux.sort, C.hs_c⟩ ⟨c, C.hc_c⟩).nfields =
      (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields := hcastArity.1.trans harity.1
  have hnrC_eq : (haux.containerSig.ctors ⟨kaux.sort, C.hs_c⟩ ⟨c, C.hc_c⟩).nrecFields =
      (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields := hcastArity.2.trans harity.2
  have hfds_sz' : fds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields :=
    C.hfds_sz.trans hnfC_eq
  have hrec_sz' : recFds.size = (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields :=
    C.hrec_sz.trans hnrC_eq
  let fdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
    fun f => C.fds' (f.cast hnfC_eq.symm)
  let recFdsA' : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
    fun r => C.recFds' (r.cast hnrC_eq.symm)
  have hdfdsA : ∀ f : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNfields,
      KExpr.Denotes E' ℓ n (fds[f.val]'(hfds_sz'.symm ▸ f.isLt)) (fdsA' f) := fun f =>
    C.hdfds (f.cast hnfC_eq.symm)
  have hdrecA : ∀ r : Fin (ιa.auxCtors ⟨a, ha⟩ ⟨c, hcA_lt⟩).ctorNrecFields,
      KExpr.Denotes E' ℓ n (recFds[r.val]'(hrec_sz'.symm ▸ r.isLt)) (recFdsA' r) := fun r =>
    C.hdrec (r.cast hnrC_eq.symm)
  -- Ordinary & recursive field typings of container constructor
  obtain ⟨hfdsTyA, hrecFdsTyA, hcatFullSz, hcatFullDen⟩ := noRecInferWhnf_recr_inr_fields D ha hcA_lt kaux A C.hs_c C.hc_c C.hsCC C.hcCC kcA C.hkcA C.hsort_c hfds_sz' hdfdsA hrec_sz' hdrecA hkcAden hokO hokR
  -- Target indices conversion `isC' ≡ tgtIsC'`
  obtain ⟨_, htgtSzC, isC₁'', tgtIsC', hdisC₁'', hdtgtC, hisConvTgtC⟩ :=
    D.ih.convTeleArgs D.hΓ D.hctx A.hauxLsSz A.hauxLsDen A.hauxPsSz A.hauxPsDen A.hidxTeleDen hconvIs
  have hisC1eq : isC₁'' = A.isC' := funext fun i => (hdisC₁'' i).unique_of_noProj (noRecConvTeleArgs_noProj hconvIs i.val (A.hisSzC.symm ▸ i.isLt) (htgtSzC.symm ▸ i.isLt)).1 (A.hdisC i)
  have htgtCEq : tgtIsC' = (((E'.get haux.head).block.ctors haux.sort
      ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).targetIndex
      ((E'.get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧))
      ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
      (fun g => fdsA' (g.cast harity.1))) := by
    funext i
    have h2 := KExpr.instSubst0_denotes A.hauxLsSz A.hauxLsDen hcatFullSz hcatFullDen (hkcAden.targetIndices i)
    rw [A.hauxLsEq] at h2
    have h3 := hdtgtC i; simp only [Array.getElem_map] at h3
    exact h3.unique_of_noProj (by simpa [Array.getElem_map] using (noRecConvTeleArgs_noProj hconvIs i.val (A.hisSzC.symm ▸ i.isLt) (htgtSzC.symm ▸ i.isLt)).2) h2
  have hisConvTgtA : ∀ i : Fin (ιa.allNindices (.inr ⟨a, ha⟩)),
      DefeqNoRec E₀ I Γ (is' i)
        ((((E'.get haux.head).block.ctors haux.sort
          ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm)).targetIndex
          ((E'.get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧))
          ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps')
          (fun g => fdsA' (g.cast harity.1))) (i.cast haux.nindices_eq.symm))
        (E'.allIndexType (.there ηa) (fun j => ⟦D.rls j⟧) (.inr ⟨a, ha⟩) D.ps' is' i) := by
    intro i
    have h0 := hisConvTgtC (i.cast haux.nindices_eq.symm)
    rw [hisC1eq, htgtCEq, A.hauxLsEq] at h0
    unfold Env.allIndexType Inductive.indexType; dsimp only
    exact h0
  have hiotaTyDen : KExpr.Denotes E' ℓ n
      (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt)
        (kcA.targetIndices.map (·.instSubst (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0) ++ fds) 0)))
        (.ctor kaux.containerPos kaux.sort c (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) fds recFds))
      (E'.auxIotaType (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' D.ms' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA') := by
    unfold Env.auxIotaType Env.allTargetIndex Inductive.auxCtorTerm
    dsimp only
    refine .app (kApps_denotes A.hmHeadDen (by rw [htgtSzC]; exact haux.nindices_eq) fun i => ?_) ?_
    · rw [← htgtCEq]; exact hdtgtC (i.cast haux.nindices_eq.symm)
    · have h1 := KExpr.Denotes.ctor haux.sort.isLt ((⟨c, hcA_lt⟩ : Fin (ιa.auxNctors ⟨a, ha⟩)).cast haux.nctors_eq.symm).isLt
        A.hluC' A.hauxLsSz A.hauxLsDen A.hauxPsSz A.hauxPsDen (by rw [hfds_sz', harity.1])
        (fun f => hdfdsA (f.cast harity.1)) (by rw [hrec_sz', harity.2]) (fun r => hdrecA (r.cast harity.2))
      rw [A.hauxLsEq] at h1
      rw [A.hauxDen'.sortEq]
      exact h1
  obtain ⟨iotaTy', hdiotaTy, hiotaTySort⟩ := D.ih.check D.hΓ D.hctx (.sort D.hdrl) hchkIotaTy'
  have hiotaTyEq := hiotaTyDen.unique_of_noProj (noRecCheck_noProj hchkIotaTy').1 hdiotaTy
  rw [← hiotaTyEq] at hiotaTySort
  -- Denote aux iota RHS
  have hrhsDen := noRecAuxIotaRhs_denotes ha hcA_lt C.hmin_lt D.hlu' D.hdena' D.hflsSz' D.hdrls D.hdrl D.hpsSz D.hdps D.hmsSz' D.hdms D.hminsSz' D.hdmins D.hminIdxEq hfds_sz' hdfdsA hrec_sz' hdrecA kac hkacDen
  obtain ⟨rhs', hdrhs', hrhsTy⟩ := D.ih.check D.hΓ D.hctx hiotaTyDen hchkRhs'
  have hrhsEq := hrhsDen.unique_of_noProj (noRecCheck_noProj hchkRhs').1 hdrhs'
  rw [← hrhsEq] at hrhsTy
  obtain ⟨rt₁, it₂, hdrt₁, hdit₂, hresIota⟩ := D.ih.convAt D.hΓ D.hctx (.sort D.hdrl) hconvIotaRes'
  have hrt₁Eq := A.hresDen.unique_of_noProj (noRecConvAt_noProj hconvIotaRes').1 hdrt₁
  have hit₂Eq := hiotaTyDen.unique_of_noProj (noRecConvAt_noProj hconvIotaRes').2.1 hdit₂
  rw [← hrt₁Eq, ← hit₂Eq] at hresIota
  have hconvIR : TypeEqNoRec E₀ I Γ
      (E'.auxIotaType (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' D.ms' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) is' A.maj') :=
    TypeEqR.ofDefEq hresIota.symm
  have hmajCtor : DefeqNoRec E₀ I Γ A.maj'
      ((E'.get (.there ηa)).block.auxCtorTerm (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      ((E'.get (.there ηa)).block.sortType (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) D.ps' is') := by
    have hm := C.hmajTyped
    rw [C.hlsC] at hm
    have heqCtor : Expr.ctor haux.head ⟨kaux.sort, C.hs_c⟩ ⟨c, C.hc_c⟩
          ((E'.get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦D.rls j⟧))
          ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps') C.fds' C.recFds' =
        (E'.get (.there ηa)).block.auxCtorTerm (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA' :=
      aux_ctor_expr_eq C.hsort_c rfl hnfC_eq hnrC_eq harity.1 harity.2 (fun _ => rfl) (fun _ => rfl)
    rwa [← heqCtor]
  have hrecrMove : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' is' A.maj')
      (E'.auxIotaLhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) is' A.maj') :=
    .recrDF D.hrecAllowed D.hpsTy' D.hmsTy D.hminsTy hisConvTgtA hmajCtor hresIota trivial
  have hlhsIota : DefeqNoRec E₀ I Γ
      (E'.auxIotaLhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (E'.auxIotaLhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (E'.auxIotaType (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' D.ms' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA') :=
    hconvIR.symm.conv hrecrMove.right
  have hiota : DefeqNoRec E₀ I Γ
      (E'.auxIotaLhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      ((E'.get (.there ηa)).block.auxIotaRhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (E'.auxIotaType (.there ηa) (fun j => ⟦D.rls j⟧) D.ps' D.ms' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA') :=
    .auxIota D.hrecAllowed D.hpsTy' D.hmsTy D.hminsTy hfdsTyA hrecFdsTyA hiotaTySort hlhsIota hrhsTy trivial
  have hstep : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' is' A.maj')
      ((E'.get (.there ηa)).block.auxIotaRhs (.there ηa) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins' ⟨a, ha⟩ ⟨c, hcA_lt⟩ fdsA' recFdsA')
      (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩)) is' A.maj') :=
    hrecrMove.trans (hconvIR.conv hiota)
  cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx rhs resTy with
  | none =>
    rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
    obtain ⟨rfl, rfl⟩ := hBody
    rw [hrhsEq0, hresTyEq]
    exact ⟨_, _, _, ⟦D.rl⟧, A.hrecrDen, hrhsDen, A.hresDen, hstep, A.hresTy⟩
  | some w₀ =>
    rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
    obtain ⟨rfl, rfl⟩ := hBody
    rw [hresTyEq, hrhsEq0] at hwa
    obtain ⟨r'₂, w', hdr'₂, hdw', hdefW⟩ := D.ih.whnfAt D.hΓ D.hctx A.hresDen hwa
    have hr2Eq := hrhsDen.unique_of_noProj (noRecWhnfAt_noProj hwa).1 hdr'₂
    rw [← hr2Eq] at hdefW
    rw [hresTyEq]
    exact ⟨_, w', _, ⟦D.rl⟧, A.hrecrDen, hdw', A.hresDen, hstep.trans hdefW, A.hresTy⟩


private theorem denotes_ctor_inv {ζ : Sigs} {E : Env ζ} {ℓ n pos s c : Nat}
    {fls : Array FLevel} {ps fds recFds : Array KExpr} {e : Expr ζ ℓ n}
    (h : KExpr.Denotes E ℓ n (.ctor pos s c fls ps fds recFds) e) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
      (rls : Fin ι.nlevels → RawLevel ℓ) (ps' : Fin ι.nparams → Expr ζ ℓ n)
      (fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ n)
      (recFds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ n),
      e = .ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds' ∧
      ζ.lookup pos = some ⟨.inductive ι, η⟩ ∧
      ∃ (hls : fls.size = ι.nlevels), (∀ j, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) ∧
      ∃ (hps : ps.size = ι.nparams), (∀ p, KExpr.Denotes E ℓ n (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) ∧
      ∃ (hfds : fds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields), (∀ f, KExpr.Denotes E ℓ n (fds[f.val]'(hfds.symm ▸ f.isLt)) (fds' f)) ∧
      ∃ (hrec : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields), (∀ r, KExpr.Denotes E ℓ n (recFds[r.val]'(hrec.symm ▸ r.isLt)) (recFds' r)) := by
  cases h with
  | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    exact ⟨_, _, hs, hc, _, _, _, _, rfl, hlu, hls, hdls, hps, hdps, hfds, hdfds, hrec, hdrec⟩

private theorem noRecInferWhnf_recr_inr_ctor {ζ₀ : Sigs} {ι ιa : IndSig}
    {kE₀ : KEnv} {kI kIa kIc : KInductive} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ηa : Head ζ₀ (.inductive ιa)} {ℓ fuel n pos a cpos cs c : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls cfls : Array FLevel} {fl : FLevel} {ps ms mins is cps fds recFds : Array KExpr}
    {maj w ty : KExpr} {wmaj' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins)
    (ha : a < ιa.nnested)
    (A : AuxRecrData D kIc a ha (kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)) is maj)
    (hkIc_eq : kE₀[(kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).containerPos]? = some (.inductive kIc))
    (hnoProjCtor : (KExpr.ctor cpos cs c cfls cps fds recFds).noProj = true)
    (hdwmaj : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.ctor cpos cs c cfls cps fds recFds) wmaj')
    (hmajTyped : DefeqNoRec E₀ I Γ A.maj' wmaj'
      (((E₀.snoc (.inductive I)).get (.there ηa)).block.sortType (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) D.ps'
        (fun i => A.isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm))))
    (hrecrDF : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins'
        (fun i => A.isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) A.maj')
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦D.rls j⟧) ⟦D.rl⟧ D.ps' D.ms' D.mins'
        (fun i => A.isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) A.maj')
      (Inductive.motiveResult (D.ms' (.inr ⟨a, ha⟩))
        (fun i => A.isC' (i.cast (((E₀.snoc (.inductive I)).get (.there ηa)).block.auxSorts ⟨a, ha⟩).nindices_eq.symm)) A.maj'))
    (hBody : (match kIa.auxSorts[a]? with
      | some kaux =>
        let auxLs := kaux.levels.map (·.inst fls)
        let auxPs := kaux.params.map (·.instSubst fls ps 0)
        if cpos == kaux.containerPos && cs == kaux.sort && kLevelsEq ℓ cfls auxLs && cps == auxPs then
          match kE₀[kaux.containerPos]? with
          | some (.inductive kIc) =>
            match kIc.ctors[kaux.sort]?.bind (·[c]?), kaux.ctors[c]?,
                  mins[kIa.minorIdx (.inr a) c]?, kIc.indices[kaux.sort]? with
            | some kcA, some kac, some vmin, some idxTele =>
              if fds.size == kcA.ordinary.size && recFds.size == kcA.recursive.size then
                let okOrd := (List.range kcA.ordinary.size).all fun f =>
                  let kf := kcA.ordinary[f]?.getD default
                  noRecCheck kE₀ kI ℓ fuel ctx (fds[f]?.getD default)
                    (kf.type.instSubst auxLs (auxPs ++ fds.extract 0 f) 0)
                let okRec := (List.range kcA.recursive.size).all fun f =>
                  let krf := kcA.recursive[f]?.getD default
                  noRecCheck kE₀ kI ℓ fuel ctx (recFds[f]?.getD default)
                    ((kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size krf).instSubst
                      auxLs (auxPs ++ fds) 0)
                let tgtIs := kcA.targetIndices.map (·.instSubst auxLs (auxPs ++ fds) 0)
                let iotaTy := KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) tgtIs)
                  (.ctor kaux.containerPos kaux.sort c auxLs auxPs fds recFds)
                let rhs := noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds vmin
                if okOrd && okRec &&
                    noRecConvTeleArgs kE₀ kI ℓ fuel ctx auxLs auxPs idxTele is tgtIs &&
                    noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) &&
                    noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy &&
                    noRecConvAt kE₀ kI ℓ fuel ctx (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj) iotaTy (.sort fl) then
                  match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj) with
                  | some w => pure (w, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
                  | none => pure (rhs, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
                else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
              else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
            | _, _, _, _ => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
          | _ => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
        else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)
      | none => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj)) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  let haux := (E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩
  have hfallback : pure (.recr pos (.inr a) fls fl ps ms mins is maj,
        KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'A.hmHead_lt) is) maj) = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes E' ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
        KExpr.Denotes E' ℓ n w w' ∧
        KExpr.Denotes E' ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u) := by
    intro hf; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨_, _, _, ⟦D.rl⟧, A.hrecrDen, A.hrecrDen, A.hresDen, hrecrDF, A.hresTy⟩
  simp only [Array.getElem?_eq_getElem (show a < kIa.auxSorts.size by rw [D.hdena'.auxSize]; exact ha)] at hBody
  split at hBody; swap; exact hfallback hBody
  rename_i hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨rfl, rfl⟩, hcflsEq⟩, rfl⟩ := hmatch
  rw [hkIc_eq] at hBody
  obtain ⟨ιC, ηC, hs_c, hc_c, cfls_rls, cps', fds', recFds', hwmajEq, hlu_c, hcfls_sz, hdcfls, hcps_sz, hdcps, hfds_sz, hdfds, hrec_sz, hdrec⟩ :=
    denotes_ctor_inv hdwmaj
  have hpairC := Option.some.inj (A.hluC'.symm.trans hlu_c)
  cases hpairC
  have hlsC := kLevelsEq_sound hcflsEq hcfls_sz A.hauxLsSz hdcfls A.hauxLsDen
  rw [A.hauxLsEq] at hlsC
  have hpsC : cps' = (E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦D.rls j⟧) D.ps' :=
    funext fun q => (hdcps q).unique_of_noProj (noProj_ctor_param hnoProjCtor q.val _) (A.hauxPsDen q)
  rw [hwmajEq, hpsC] at hmajTyped
  have hsort_c : (⟨(kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).sort, hs_c⟩ : Fin haux.containerSig.nsorts) = haux.sort :=
    Fin.ext A.hauxDen'.sortEq
  have hcA_lt : c < ιa.auxNctors ⟨a, ha⟩ := by
    rw [← haux.nctors_eq]; exact hsort_c ▸ hc_c
  have hsCC : (kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).sort < kIc.ctors.size := by
    rw [A.hkIc_den'.ctorsSize, A.hauxDen'.sortEq]; exact haux.sort.isLt
  have hcCC : c < kIc.ctors[(kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).sort].size := by
    have h1 : kIc.ctors[(kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).sort] =
        kIc.ctors[haux.sort.val]'(A.hkIc_den'.ctorsSize.symm ▸ haux.sort.isLt) := by
      congr 1; exact A.hauxDen'.sortEq
    rw [h1, A.hkIc_den'.ctorsRow haux.sort]; exact hsort_c ▸ hc_c
  have hcAux : c < (kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).ctors.size := by
    rw [(D.hdena'.auxSorts ⟨a, ha⟩).ctorsSize]; exact hcA_lt
  have hmin_lt : kIa.minorIdx (.inr a) c < mins.size := by
    have h1 : kIa.minorIdx (.inr a) c = ιa.minorIdx (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩ :=
      by simpa [IndSig.sortIdxToSum] using D.hminIdxEq (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩
    rw [h1, D.hminsSz']; exact ιa.minorIdx_lt (.inr ⟨a, ha⟩) ⟨c, hcA_lt⟩
  simp only [Array.getElem?_eq_getElem hsCC, Option.bind_some, Array.getElem?_eq_getElem hcCC,
    Array.getElem?_eq_getElem hcAux, Array.getElem?_eq_getElem hmin_lt,
    Array.getElem?_eq_getElem A.hsIc] at hBody
  split at hBody; swap; exact hfallback hBody
  split at hBody; swap; exact hfallback hBody
  rename_i _ hcond
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcond
  obtain ⟨⟨⟨⟨⟨hokO, hokR⟩, hconvIs⟩, hchkIotaTy⟩, hchkRhs⟩, hconvIotaRes⟩ := hcond
  let C : AuxIotaCtorData D ha hcA_lt (kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)) A fds recFds
      ((kIc.ctors[(kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).sort]'hsCC)[c]'hcCC)
      ((kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)).ctors[c]'hcAux) :=
    ⟨hs_c, hc_c, hsCC, hcCC, hcAux, hmin_lt, rfl, rfl, cfls_rls, fds', recFds', hmajTyped, hlsC, hsort_c, hfds_sz, hdfds, hrec_sz, hdrec⟩
  exact noRecInferWhnf_recr_inr_iota D ha hcA_lt (kIa.auxSorts[a]'(by rw [D.hdena'.auxSize]; exact ha)) A _ _ C
    _ rfl _ rfl _ rfl _ _ _ rfl rfl rfl hokO hokR hconvIs hchkIotaTy hchkRhs hconvIotaRes hBody

private theorem noRecInferWhnf_recr_inr_body {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI kIa kIc : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n pos a : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {fl : FLevel} {ps ms mins is idxTele : Array KExpr}
    {kaux : KAuxSort} {maj wmaj tmaj mHead w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hke : kE₀[pos]? = some (.inductive kIa))
    (hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls && checkLevelValid ℓ fl && kIa.recAllowed ℓ fls fl) = true)
    (hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps = true)
    (hmsSz : (ms.size == kIa.motiveCount) = true)
    (hminsSz : (mins.size == kIa.minorCount) = true)
    (hokMP : ((List.range kIa.nsorts).all fun t =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inl t) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[t]?.getD default) mTy
      | none => false) = true)
    (hokMA : ((List.range kIa.nnested).all fun a =>
      match noRecMotiveType kE₀ pos kIa fls fl ps (.inr a) with
      | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[kIa.nsorts + a]?.getD default) mTy
      | none => false) = true)
    (hokMinP : ((List.range kIa.nsorts).all fun t =>
      match kIa.ctors[t]? with
      | some cs => (List.range cs.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inl t) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inl t) c]?.getD default) cTy
      | none => false) = true)
    (hokMinA : ((List.range kIa.nnested).all fun a =>
      match kIa.auxSorts[a]? with
      | some kaux => (List.range kaux.ctors.size).all fun c =>
          let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inr a) c
          noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inr a) c]?.getD default) cTy
      | none => false) = true)
    (hauxOpt : kIa.auxSorts[a]? = some kaux)
    (hkIcOpt : kE₀[kaux.containerPos]? = some (.inductive kIc))
    (hidxOpt : kIc.indices[kaux.sort]? = some idxTele)
    (hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) idxTele is = true)
    (hmaj : noRecInferWhnf kE₀ kI ℓ fuel true ctx maj = some (wmaj, tmaj))
    (hconvMaj : noRecConvType kE₀ kI ℓ fuel ctx tmaj (KExpr.ind kaux.containerPos kaux.sort (kaux.levels.map (·.inst fls)) (kaux.params.map (·.instSubst fls ps 0)) is) = true)
    (hmHead : ms[kIa.motiveIdx (.inr a)]? = some mHead)
    (hchkRes : noRecCheck kE₀ kI ℓ fuel ctx (KExpr.app (kApps mHead is) maj) (.sort fl) = true)
    (hBody : pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj) = some (w, ty) ∨
      ∃ cpos cs c cfls cps fds recFds, wmaj = .ctor cpos cs c cfls cps fds recFds ∧
        (match kIa.auxSorts[a]? with
        | some kaux =>
          let auxLs := kaux.levels.map (·.inst fls)
          let auxPs := kaux.params.map (·.instSubst fls ps 0)
          if cpos == kaux.containerPos && cs == kaux.sort && kLevelsEq ℓ cfls auxLs && cps == auxPs then
            match kE₀[kaux.containerPos]? with
            | some (.inductive kIc) =>
              match kIc.ctors[kaux.sort]?.bind (·[c]?), kaux.ctors[c]?,
                    mins[kIa.minorIdx (.inr a) c]?, kIc.indices[kaux.sort]? with
              | some kcA, some kac, some vmin, some idxTele =>
                if fds.size == kcA.ordinary.size && recFds.size == kcA.recursive.size then
                  let okOrd := (List.range kcA.ordinary.size).all fun f =>
                    let kf := kcA.ordinary[f]?.getD default
                    noRecCheck kE₀ kI ℓ fuel ctx (fds[f]?.getD default)
                      (kf.type.instSubst auxLs (auxPs ++ fds.extract 0 f) 0)
                  let okRec := (List.range kcA.recursive.size).all fun f =>
                    let krf := kcA.recursive[f]?.getD default
                    noRecCheck kE₀ kI ℓ fuel ctx (recFds[f]?.getD default)
                      ((kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size krf).instSubst
                        auxLs (auxPs ++ fds) 0)
                  let tgtIs := kcA.targetIndices.map (·.instSubst auxLs (auxPs ++ fds) 0)
                  let iotaTy := KExpr.app (kApps mHead tgtIs)
                    (.ctor kaux.containerPos kaux.sort c auxLs auxPs fds recFds)
                  let rhs := noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds vmin
                  if okOrd && okRec &&
                      noRecConvTeleArgs kE₀ kI ℓ fuel ctx auxLs auxPs idxTele is tgtIs &&
                      noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) &&
                      noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy &&
                      noRecConvAt kE₀ kI ℓ fuel ctx (KExpr.app (kApps mHead is) maj) iotaTy (.sort fl) then
                    match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs (KExpr.app (kApps mHead is) maj) with
                    | some w => pure (w, KExpr.app (kApps mHead is) maj)
                    | none => pure (rhs, KExpr.app (kApps mHead is) maj)
                  else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
                else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
              | _, _, _, _ => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
            | _ => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
          else pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)
        | none => pure (.recr pos (.inr a) fls fl ps ms mins is maj, KExpr.app (kApps mHead is) maj)) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨hflsSz, hflsVal⟩, hflVal⟩, hrecAl⟩ := hv
  obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
  have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
  obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
  obtain ⟨rl, hdrl⟩ := checkLevelValid_sound hflVal
  have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
  have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
    dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
  have hdena' : KInductive.Denotes E' (.there ηa) kIa (E'.get (.there ηa)).block := by
    rw [hblk]; exact hdena.map (E₂ := E') (.step .refl)
  have hrecAllowed : (E'.get (.there ηa)).block.RecAllowed (fun j => ⟦rls j⟧) ⟦rl⟧ :=
    KInductive.recAllowed_sound hdena' hflsSz' hdrls hdrl hrecAl
  simp only [beq_iff_eq] at hmsSz hminsSz
  obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
    hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
  have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
    intro p; have hp := hpsTy p; rw [proj_castZero_subst_append_elim0] at hp; rw [hblk]; exact hp
  have hmsSz' : ms.size = ιa.motiveCount := by
    rw [hmsSz]; unfold KInductive.motiveCount KInductive.nsorts KInductive.nnested IndSig.motiveCount
    rw [hdena'.ctorsSize, hdena'.auxSize]
  have hminsSz' : mins.size = ιa.minorCount := hminsSz.trans (kInductive_minorCount_eq hdena')
  have hmIdxEq : ∀ t : ιa.SortIdx, kIa.motiveIdx (IndSig.sortIdxToSum t) = ιa.motiveIdx t := fun t => by
    cases t with
    | inl _ => rfl
    | inr _ => simp [KInductive.motiveIdx, KInductive.nsorts, IndSig.motiveIdx, IndSig.sortIdxToSum, hdena'.ctorsSize]
  have hminIdxEq : ∀ (t : ιa.SortIdx) (c : Fin (ιa.allNctors t)),
      kIa.minorIdx (IndSig.sortIdxToSum t) c.val = ιa.minorIdx t c :=
    kInductive_minorIdx_eq hdena'
  choose ms' hdms hmsTy using noRecInferWhnf_recr_motives hkE₀ ih hΓ hctx hdena hlu' hdena' hflsSz' hdrls hdrl hpsSz hdps hmsSz' hokMP hokMA
  choose mins' hdmins hminsTy using noRecInferWhnf_recr_minors hkE₀ ih hΓ hctx hdena hlu' hdena' hflsSz' hdrls hpsSz hdps hmsSz' hdms hminsSz' hminIdxEq hokMinP hokMinA
  have ha : a < ιa.nnested := by
    have : a < kIa.auxSorts.size := by
      by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hauxOpt; cases hauxOpt
    rw [hdena'.auxSize] at this; exact this
  have hkauxEq : kaux = kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha) := by
    rw [Array.getElem?_eq_getElem (by rw [hdena'.auxSize]; exact ha), Option.some.injEq] at hauxOpt
    exact hauxOpt.symm
  subst hkauxEq
  have hmHead_lt : kIa.motiveIdx (.inr a) < ms.size := by
    have h1 : kIa.motiveIdx (.inr a) = ιa.motiveIdx (.inr ⟨a, ha⟩) :=
      by simpa [IndSig.sortIdxToSum] using hmIdxEq (.inr ⟨a, ha⟩)
    rw [h1]; have := ιa.motiveIdx_lt (.inr ⟨a, ha⟩); omega
  have hmHeadEq : mHead = ms[kIa.motiveIdx (.inr a)]'hmHead_lt := by
    rw [Array.getElem?_eq_getElem hmHead_lt, Option.some.injEq] at hmHead
    exact hmHead.symm
  subst hmHeadEq
  let haux := (E'.get (.there ηa)).block.auxSorts ⟨a, ha⟩
  have hauxDen' := hdena'.auxSorts ⟨a, ha⟩
  have hauxDen0 := hdena.auxSorts ⟨a, ha⟩
  obtain ⟨kIc₀, hkIc_eq, hkIc_den⟩ := hkE₀.getInd_of_lookup hauxDen0.containerLookup
  have hluC0' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hauxDen0.containerLookup
  have hpairC := Option.some.inj (hauxDen'.containerLookup.symm.trans hluC0')
  have hblkC : (E'.get (.there ((E₀.get ηa).block.auxSorts ⟨a, ha⟩).head)).block =
      (E₀.get ((E₀.get ηa).block.auxSorts ⟨a, ha⟩).head).block.map (.step .refl) := by
    dsimp only [E']; rw [snoc_get_there_step, Entry.block_map]
  have hkIc_den0' : KInductive.Denotes E' (.there ((E₀.get ηa).block.auxSorts ⟨a, ha⟩).head) kIc₀
      (E'.get (.there ((E₀.get ηa).block.auxSorts ⟨a, ha⟩).head)).block := by
    rw [hblkC]; exact hkIc_den.map (E₂ := E') (.step .refl)
  have hkIc_den' : KInductive.Denotes E' haux.head kIc₀ (E'.get haux.head).block :=
    kInductive_denotes_cast_head hpairC hkIc_den0'
  have hsIc : (kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).sort < kIc₀.indices.size := by
    rw [hkIc_den'.indicesSize, hauxDen'.sortEq]; exact haux.sort.isLt
  have hkIcEq : kIc₀ = kIc := by
    have h0 := hkIc_eq.symm.trans hkIcOpt; cases h0; rfl
  subst kIc₀
  have hidxEq : idxTele = kIc.indices[(kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).sort]'hsIc := by
    rw [Array.getElem?_eq_getElem hsIc, Option.some.injEq] at hidxOpt
    exact hidxOpt.symm
  subst hidxEq
  have hluC' := hauxDen'.containerLookup
  choose rlsAux hrlsAux hrlAuxEq using hauxDen'.levels
  have hauxLsSz : ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).levels.map (·.inst fls)).size = haux.containerSig.nlevels := by
    exact (Array.size_map ..).trans hauxDen'.levelsSize
  have hauxLsDen : ∀ j : Fin haux.containerSig.nlevels,
      FLevel.Denotes (((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).levels.map (·.inst fls))[j.val]'(by rw [hauxLsSz]; exact j.isLt))
        ((rlsAux j){rls}) := fun j => by
    simp only [Array.getElem_map]; exact (hrlsAux j).inst hflsSz' hdrls
  have hauxPsSz : ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).params.map (·.instSubst fls ps 0)).size = haux.containerSig.nparams := by
    exact (Array.size_map ..).trans hauxDen'.paramsSize
  have hauxPsDen : ∀ q : Fin haux.containerSig.nparams,
      KExpr.Denotes E' ℓ n (((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).params.map (·.instSubst fls ps 0))[q.val]'(by rw [hauxPsSz]; exact q.isLt))
        ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps' q) := fun q => by
    simp only [Array.getElem_map]
    exact KExpr.instSubst0_denotes hflsSz' hdrls hpsSz hdps (hauxDen'.params q)
  have hauxLsEq : (fun j : Fin haux.containerSig.nlevels => (⟦(rlsAux j){rls}⟧ : Level ℓ)) =
      (E'.get (.there ηa)).block.auxLevels ⟨a, ha⟩ (fun j => ⟦rls j⟧) := by
    funext j
    rw [Inductive.auxLevels]
    change (⟦(rlsAux j){rls}⟧ : Level ℓ) = (haux.levels j){fun i => ⟦rls i⟧}
    rw [← hrlAuxEq j, Level.mk_inst rls (rlsAux j)]
  have hidxTeleDen : KTele.Denotes E' haux.containerSig.nlevels haux.containerSig.nparams
      (haux.containerSig.nparams + haux.containerSig.nindices haux.sort)
      (kIc.indices[(kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).sort]'hsIc)
      ((E'.get haux.head).block.indices haux.sort) := by
    have h1 : kIc.indices[(kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).sort]'hsIc =
        kIc.indices[haux.sort.val]'(by rw [hkIc_den'.indicesSize]; exact haux.sort.isLt) :=
      array_getElem_eq_of_idx hauxDen'.sortEq
    rw [h1]; exact hkIc_den'.indices haux.sort
  obtain ⟨hisSzC, isC', hdisC, hisTyC⟩ := ih.checkTeleArgs hΓ hctx hauxLsSz hauxLsDen hauxPsSz hauxPsDen hidxTeleDen hchkI
  have hisSz : is.size = ιa.allNindices (.inr ⟨a, ha⟩) := by
    rw [hisSzC]; exact haux.nindices_eq
  let is' : Fin (ιa.allNindices (.inr ⟨a, ha⟩)) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
    fun i => isC' (i.cast haux.nindices_eq.symm)
  have hdis : ∀ i : Fin (ιa.allNindices (.inr ⟨a, ha⟩)),
      KExpr.Denotes E' ℓ n (is[i.val]'(hisSz.symm ▸ i.isLt)) (is' i) := fun i => hdisC (i.cast haux.nindices_eq.symm)
  have hisTy' : ∀ i : Fin (ιa.allNindices (.inr ⟨a, ha⟩)),
      DefeqNoRec E₀ I Γ (is' i) (is' i)
        (E'.allIndexType (.there ηa) (fun j => ⟦rls j⟧) (.inr ⟨a, ha⟩) ps' is' i) := by
    intro i
    have h0 := hisTyC (i.cast haux.nindices_eq.symm)
    rw [hauxLsEq] at h0
    unfold Env.allIndexType Inductive.indexType; dsimp only
    exact h0
  obtain ⟨maj', wmaj', tmaj', _, hdmaj, hdwmaj, hdtmaj, hdefMaj, _⟩ := ih.inferWhnf hΓ hctx hmaj
  have hmajTyDen : KExpr.Denotes E' ℓ n
      (KExpr.ind (kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).containerPos
        (kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).sort
        ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).levels.map (·.inst fls))
        ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).params.map (·.instSubst fls ps 0)) is)
      ((E'.get (.there ηa)).block.sortType (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦rls j⟧) ps' is') := by
    rw [Inductive.sortType_inr]
    have h1 : KExpr.Denotes E' ℓ n
        (KExpr.ind (kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).containerPos haux.sort.val
          ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).levels.map (·.inst fls))
          ((kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)).params.map (·.instSubst fls ps 0)) is)
        (.ind haux.head haux.sort (fun j => ⟦(rlsAux j){rls}⟧)
          ((E'.get (.there ηa)).block.auxParams (.there ηa) ⟨a, ha⟩ (fun j => ⟦rls j⟧) ps') isC') :=
      .ind haux.sort.isLt hluC' hauxLsSz hauxLsDen hauxPsSz hauxPsDen hisSzC hdisC
    rw [hauxLsEq] at h1
    rw [hauxDen'.sortEq]
    exact h1
  obtain ⟨tm₁, tm₂, hdtm₁, hdtm₂, hconvTm⟩ := ih.convType hΓ hctx hconvMaj
  obtain rfl := hdtmaj.unique_of_noProj (noRecConvType_noProj hconvMaj).1 hdtm₁
  obtain rfl := hmajTyDen.unique_of_noProj (noRecConvType_noProj hconvMaj).2 hdtm₂
  have hmajTyped : DefeqNoRec E₀ I Γ maj' wmaj'
      ((E'.get (.there ηa)).block.sortType (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦rls j⟧) ps' is') :=
    hconvTm.conv hdefMaj
  have hmHeadDen : KExpr.Denotes E' ℓ n (ms[kIa.motiveIdx (.inr a)]'hmHead_lt) (ms' (.inr ⟨a, ha⟩)) := by
    have h1 : kIa.motiveIdx (.inr a) = ιa.motiveIdx (.inr ⟨a, ha⟩) :=
      by simpa [IndSig.sortIdxToSum] using hmIdxEq (.inr ⟨a, ha⟩)
    simpa [h1] using hdms (.inr ⟨a, ha⟩)
  have hresDen : KExpr.Denotes E' ℓ n (KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'hmHead_lt) is) maj)
      (Inductive.motiveResult (ms' (.inr ⟨a, ha⟩)) is' maj') :=
    .app (kApps_denotes hmHeadDen hisSz hdis) hdmaj
  obtain ⟨res', hdres', hresTy⟩ := ih.check hΓ hctx (.sort hdrl) hchkRes
  obtain rfl := hresDen.unique_of_noProj (noRecCheck_noProj hchkRes).1 hdres'
  have hrecrDF : DefeqNoRec E₀ I Γ
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms' (.inr ⟨a, ha⟩)) is' maj') :=
    .recrDF hrecAllowed hpsTy' hmsTy hminsTy hisTy' hmajTyped.left hresTy trivial
  have hrecrDen : KExpr.Denotes E' ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj)
      (.recr (.there ηa) (.inr ⟨a, ha⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') :=
    .recr hlu' rfl hflsSz' hdrls hdrl hpsSz hdps hmsSz' hdms hminsSz' hdmins hisSz hdis hdmaj
  have hfallback : pure (.recr pos (.inr a) fls fl ps ms mins is maj,
        KExpr.app (kApps (ms[kIa.motiveIdx (.inr a)]'hmHead_lt) is) maj) = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes E' ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
        KExpr.Denotes E' ℓ n w w' ∧
        KExpr.Denotes E' ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u) := by
    intro hf; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨_, _, _, ⟦rl⟧, hrecrDen, hrecrDen, hresDen, hrecrDF, hresTy⟩
  rcases hBody with hf | ⟨cpos, cs, c, cfls, cps, fds, recFds, hwmajEq, hBody⟩
  · exact hfallback hf
  · rw [hwmajEq] at hdwmaj
    have hnoProjCtor : (KExpr.ctor cpos cs c cfls cps fds recFds).noProj = true := by
      rw [← hwmajEq]; exact (noRecInferWhnf_noProj hmaj).2.1
    let D : RecrData kE₀ kI kIa E₀ I ηa ℓ fuel n pos ctx Γ fls fl ps ms mins :=
      ⟨rls, rl, ps', ms', mins', ih, hΓ, hctx, hlu', hdena', hrecAllowed, hflsSz', hdrls, hdrl, hpsSz, hdps, hpsTy', hmsSz', hdms, hmsTy, hminsSz', hdmins, hminsTy, hminIdxEq⟩
    let A : AuxRecrData D kIc a ha (kIa.auxSorts[a]'(by rw [hdena'.auxSize]; exact ha)) is maj :=
      ⟨hsIc, hmHead_lt, isC', maj', rlsAux, hkIc_den', hauxDen', hluC', hauxLsSz, hauxLsDen, hauxLsEq, hauxPsSz, hauxPsDen, hidxTeleDen, hisSzC, hdisC, hmHeadDen, hresDen, hresTy, hrecrDen⟩
    exact noRecInferWhnf_recr_inr_ctor D ha A hkIc_eq hnoProjCtor hdwmaj hmajTyped hrecrDF hBody


private theorem noRecInferWhnf_recr_inr {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos a : Nat} {fls : Array FLevel} {fl : FLevel} {ps ms mins is : Array KExpr} {maj : KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.recr pos (.inr a) fls fl ps ms mins is maj) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos (.inr a) fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hke : kE₀[pos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kIa =>
      simp only at h
      obtain ⟨hv, h⟩ := guard_bind_some h
      obtain ⟨hchkP, h⟩ := guard_bind_some h
      obtain ⟨hmsSz, h⟩ := guard_bind_some h
      obtain ⟨hminsSz, h⟩ := guard_bind_some h
      obtain ⟨hokMP, h⟩ := guard_bind_some h
      obtain ⟨hokMA, h⟩ := guard_bind_some h
      obtain ⟨hokMinP, h⟩ := guard_bind_some h
      obtain ⟨hokMinA, h⟩ := guard_bind_some h
      obtain ⟨hauxGuard, h⟩ := guard_bind_some h
      cases hauxOpt : kIa.auxSorts[a]? with
      | none =>
        rw [hauxOpt] at hauxGuard; simp only [Bool.false_and] at hauxGuard; cases hauxGuard
      | some kaux =>
        rw [hauxOpt] at hauxGuard; dsimp only at hauxGuard
        cases hkIcOpt : kE₀[kaux.containerPos]? with
        | none =>
          rw [hkIcOpt] at hauxGuard; simp only [Bool.false_and] at hauxGuard; cases hauxGuard
        | some entC =>
          rw [hkIcOpt] at hauxGuard
          cases entC with
          | «inductive» kIc =>
            dsimp only at hauxGuard
            cases hidxOpt : kIc.indices[kaux.sort]? with
            | none =>
              rw [hidxOpt] at hauxGuard; simp only [Bool.false_and] at hauxGuard; cases hauxGuard
            | some idxTele =>
              rw [hidxOpt] at hauxGuard; simp only [Bool.true_and] at hauxGuard
              cases hmaj : noRecInferWhnf kE₀ kI ℓ fuel true ctx maj with
              | none => rw [hmaj] at h; cases h
              | some pmaj =>
                rcases pmaj with ⟨wmaj, tmaj⟩
                rw [hmaj, Option.bind_some] at h
                dsimp only at h
                obtain ⟨hconvMaj, h⟩ := guard_bind_some h
                rw [hauxOpt] at hconvMaj; dsimp only at hconvMaj
                rw [hkIcOpt] at hconvMaj; dsimp only at hconvMaj
                rw [hidxOpt] at hconvMaj; dsimp only at hconvMaj
                cases hmHead : ms[kIa.motiveIdx (.inr a)]? with
                | none => rw [hmHead] at h; cases h
                | some mHead =>
                  rw [hmHead, Option.bind_some] at h
                  obtain ⟨hchkRes, hBody⟩ := guard_bind_some h
                  exact noRecInferWhnf_recr_inr_body hkE₀ ih hΓ hctx hke hv hchkP hmsSz hminsSz hokMP hokMA hokMinP hokMinA hauxOpt hkIcOpt hidxOpt hauxGuard hmaj hconvMaj hmHead hchkRes (by
                    cases wmaj with
                    | ctor cpos cs c cfls cps fds recFds =>
                      dsimp only at hBody
                      exact .inr ⟨cpos, cs, c, cfls, cps, fds, recFds, rfl, hBody⟩
                    | _ =>
                      dsimp only at hBody
                      exact .inl hBody)
          | _ =>
            simp only [Bool.false_and] at hauxGuard; cases hauxGuard
    | _ => cases h

private theorem noRecInferWhnf_recr {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos : Nat} {sNat : Nat ⊕ Nat} {fls : Array FLevel} {fl : FLevel} {ps ms mins is : Array KExpr} {maj : KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.recr pos sNat fls fl ps ms mins is maj) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.recr pos sNat fls fl ps ms mins is maj) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  cases sNat with
  | inl s₀ => exact noRecInferWhnf_recr_inl hkE₀ ih hΓ hctx h
  | inr a => exact noRecInferWhnf_recr_inr hkE₀ ih hΓ hctx h

private theorem noRecInferWhnf_quotLift {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {pos : Nat} {fl₁ fl₂ : FLevel} {α r β f h_compat a : KExpr} {w ty : KExpr}
    (hkE₀ : KEnv.Denotes kE₀ E₀) (ih : NoRecSound kE₀ kI E₀ I ℓ fuel)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.quotLift pos fl₁ fl₂ α r β f h_compat a) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.quotLift pos fl₁ fl₂ α r β f h_compat a) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  cases hke : kE₀[pos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | quot eqPos _ =>
      simp only at h
      obtain ⟨hv, h⟩ := guard_bind_some h
      simp only [Bool.and_eq_true] at hv
      obtain ⟨hfl₁Val, hfl₂Val⟩ := hv
      obtain ⟨hcα, h⟩ := guard_bind_some h
      obtain ⟨hcr, h⟩ := guard_bind_some h
      obtain ⟨hcβ, h⟩ := guard_bind_some h
      obtain ⟨hcf, h⟩ := guard_bind_some h
      obtain ⟨hch, h⟩ := guard_bind_some h
      cases ha : noRecInferWhnf kE₀ kI ℓ fuel true ctx a with
      | none => rw [ha] at h; cases h
      | some pa =>
        rcases pa with ⟨wa, ta⟩
        rw [ha, Option.bind_some] at h
        obtain ⟨hconvA, hBody⟩ := guard_bind_some h
        obtain ⟨rl₁, hrl₁⟩ := checkLevelValid_sound hfl₁Val
        obtain ⟨rl₂, hrl₂⟩ := checkLevelValid_sound hfl₂Val
        obtain ⟨ηq, hluq, heqLu⟩ := hkE₀.getQuot hke
        have hluq' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hluq
        have heqLu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) heqLu
        have heqHead : (E'.get (.there ηq)).eqHead = .there (E₀.get ηq).eqHead := by
          dsimp only [E']; rw [snoc_get_there_step ηq]; cases E₀.get ηq; rfl
        obtain ⟨α', hdα, htyα⟩ := ih.check hΓ hctx (.sort hrl₁) hcα
        have hrelDen : KExpr.Denotes E' ℓ n (kQuotRelTypeExpr.instSubst #[fl₁] #[α] 0) (Quot.relType α') :=
          kQuotRelTypeExpr_instSubst_denotes hrl₁ hdα
        obtain ⟨r', hdr, htyr⟩ := ih.check hΓ hctx hrelDen hcr
        obtain ⟨β', hdβ, htyβ⟩ := ih.check hΓ hctx (.sort hrl₂) hcβ
        have harrDen : KExpr.Denotes E' ℓ n (kArrowExpr.instSubst #[] #[α, β] 0) (.forallE α' β'.wk) :=
          kArrowExpr_instSubst_denotes hdα hdβ
        obtain ⟨f', hdf, htyf⟩ := ih.check hΓ hctx harrDen hcf
        have hcompatDen : KExpr.Denotes E' ℓ n ((kQuotCompatTypeExpr eqPos).instSubst #[fl₁, fl₂] #[α, r, β, f] 0)
            (Quot.compatType (E'.get (.there ηq)).eqHead ⟦rl₂⟧ α' r' β' f') := by
          have heqLu'' : E'.as.fst.lookup eqPos = some ⟨.inductive Eq.sig, (E'.get (.there ηq)).eqHead⟩ := by
            rw [heqHead]; exact heqLu'
          exact kQuotCompatTypeExpr_instSubst_denotes heqLu'' hrl₁ hrl₂ hdα hdr hdβ hdf
        obtain ⟨h', hdh, htyh⟩ := ih.check hΓ hctx hcompatDen hch
        obtain ⟨a', wa', ta', _, hda, hdwa, hdta, hdefA, _⟩ := ih.inferWhnf hΓ hctx ha
        obtain ⟨ta₁, ta₂, hdta₁, hdta₂, hconvTa⟩ := ih.convType hΓ hctx hconvA
        obtain rfl := hdta.unique_of_noProj (noRecConvType_noProj hconvA).1 hdta₁
        obtain rfl := (KExpr.Denotes.quot hluq' hrl₁ hdα hdr).unique_of_noProj (noRecConvType_noProj hconvA).2 hdta₂
        have haTyped : DefeqNoRec E₀ I Γ a' wa' (.quot (.there ηq) ⟦rl₁⟧ α' r') := hconvTa.conv hdefA
        have hqlDen : KExpr.Denotes E' ℓ n (.quotLift pos fl₁ fl₂ α r β f h_compat a)
            (.quotLift (.there ηq) ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') :=
          .quotLift hluq' hrl₁ hrl₂ hdα hdr hdβ hdf hdh hda
        have hqlDF : DefeqNoRec E₀ I Γ
            (.quotLift (.there ηq) ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a')
            (.quotLift (.there ηq) ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' wa') β' :=
          .quotLiftDF htyα htyr htyβ htyf htyh haTyped trivial
        have hfallback : pure (.quotLift pos fl₁ fl₂ α r β f h_compat a, β) = some (w, ty) →
            ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
              KExpr.Denotes E' ℓ n (.quotLift pos fl₁ fl₂ α r β f h_compat a) e' ∧
              KExpr.Denotes E' ℓ n w w' ∧
              KExpr.Denotes E' ℓ n ty T' ∧
              DefeqNoRec E₀ I Γ e' w' T' ∧
              DefeqNoRec E₀ I Γ T' T' (.sort u) := by
          intro hf; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨_, _, _, ⟦rl₂⟧, hqlDen, hqlDen, hdβ, hqlDF.left, htyβ⟩
        cases wa with
        | quotMk pos' fl' α'₂ r'₂ a₀ =>
          dsimp only at hBody
          split at hBody; swap; exact hfallback hBody
          rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨⟨⟨⟨hposEq, hflEq⟩, hαEq⟩, hrEq⟩, hca₀⟩, hcapp⟩ := hcond
          subst pos'; subst α'₂; subst r'₂
          cases hdwa with | @quotMk _ _ _ _ _ _ _ _ _ α_m r_m a₀' hlu_m hfl_m hdα_m hdr_m hda₀ =>
          have hpairM := Option.some.inj (hluq'.symm.trans hlu_m)
          cases hpairM
          have hflEq' := kLevelEq_sound hflEq hfl_m hrl₁
          have hαm := hdα_m.unique_of_noProj (noRecCheck_noProj hcα).1 hdα; subst α_m
          have hrm := hdr_m.unique_of_noProj (noRecCheck_noProj hcr).1 hdr; subst r_m
          obtain ⟨a₀'₂, hda₀₂, htya₀⟩ := ih.check hΓ hctx hdα hca₀
          have ha0eq := hda₀₂.unique_of_noProj (noRecCheck_noProj hca₀).1 hda₀; subst a₀'₂
          obtain ⟨app', hdapp', htyapp⟩ := ih.check hΓ hctx hdβ hcapp
          obtain rfl := (KExpr.Denotes.app hdf hda₀).unique_of_noProj (noRecCheck_noProj hcapp).1 hdapp'
          rw [hflEq'] at hqlDF
          have hqi : DefeqNoRec E₀ I Γ
              (.quotLift (.there ηq) ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' (.quotMk (.there ηq) ⟦rl₁⟧ α' r' a₀'))
              (.app f' a₀') β' :=
            .quotIota htyα htyr htyβ htyf htyh htya₀ hqlDF.right htyapp trivial
          have hstep : DefeqNoRec E₀ I Γ
              (.quotLift (.there ηq) ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') (.app f' a₀') β' :=
            hqlDF.trans hqi
          cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx (.app f a₀) β with
          | none =>
            rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
            obtain ⟨rfl, rfl⟩ := hBody
            exact ⟨_, _, _, ⟦rl₂⟧, hqlDen, .app hdf hda₀, hdβ, hstep, htyβ⟩
          | some w₀ =>
            rw [hwa] at hBody; simp only [pure, Option.some.injEq, Prod.mk.injEq] at hBody
            obtain ⟨rfl, rfl⟩ := hBody
            obtain ⟨ap'₂, w', hdap'₂, hdw', hdefW⟩ := ih.whnfAt hΓ hctx hdβ hwa
            obtain rfl := (KExpr.Denotes.app hdf hda₀).unique_of_noProj (noRecWhnfAt_noProj hwa).1 hdap'₂
            exact ⟨_, w', _, ⟦rl₂⟧, hqlDen, hdw', hdβ, hstep.trans hdefW, htyβ⟩
        | _ => exact hfallback hBody
    | _ => cases h


private theorem noRecInferWhnf_head {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat} {reduce : Bool}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {kh : KHead} {w ty : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx (.head kh) = some (w, ty)) :
    ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (.head kh) e' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
      DefeqNoRec E₀ I Γ e' w' T' ∧
      DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  let E' := E₀.snoc (.inductive I)
  simp only [noRecInferWhnf, Bind.bind] at h
  obtain ⟨_, h⟩ := guard_bind_some h
  obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h_eq⟩ := guard_bind_some hrest
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
  obtain ⟨hwEq, htyEq⟩ := h_eq
  subst w₀; subst ty₀
  obtain ⟨_, h⟩ := guard_bind_some h
  cases htyK : headTypeKExpr kE₀ kh with
  | none => rw [htyK] at h; cases h
  | some p =>
    rcases p with ⟨lsEnv, tyKExpr⟩
    rw [htyK, Option.bind_some] at h
    obtain ⟨hval, h⟩ := guard_bind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨H₀, hhd₀, htele, hbody⟩ :=
      checkHeadValid_sound hE₀ hkE₀ (by simp) (fun j => FLevel.denotes_params j) hval
    have htermTy0 := (H₀.instL fun j => ⟦RawLevel.param j⟧).term_hasType (Γ := .nil) htele hbody
    have htermEq : (H₀.instL fun j => ⟦RawLevel.param j⟧).term = H₀.term := by
      rw [HeadSpec.term_instL]
      exact Expr.instL_param H₀.term
    have htypeEq : (H₀.instL fun j => ⟦RawLevel.param j⟧).type = H₀.type := by
      unfold HeadSpec.type HeadSpec.instL
      rw [← Ctx.pi_instL]
      exact Expr.instL_param (H₀.tele.pi H₀.ret)
    rw [htermEq, htypeEq] at htermTy0
    change E₀[.nil] ⊢ H₀.term : H₀.type at htermTy0
    obtain ⟨u, htypeSort⟩ := htermTy0.regular
    obtain ⟨ℓ₀, rls, ty', hlsEnv, hdrls, hdty', htyInst⟩ := headTypeKExpr_denotes hkE₀ hhd₀ htyK
    have htermDen : KExpr.Denotes E' ℓ n (.head kh) ((H₀.term.map (.step .refl)).wkClosed) := by
      simpa only [HeadSpec.term_map, Env.Prefix.sigs] using KExpr.Denotes.head (k := n) (hhd₀.map (E₂ := E') (.step .refl))
    have hwDen : KExpr.Denotes E' ℓ n
        (match headTermKExpr kE₀ kh with
         | some (lsTerm, tmKExpr) => (tmKExpr.instSubst lsTerm #[] 0).lift 0 ctx.size
         | none => .head kh)
        ((H₀.term.map (.step .refl)).wkClosed) := by
      cases htm : headTermKExpr kE₀ kh with
      | none => exact htermDen
      | some ptm =>
        rcases ptm with ⟨lsTerm, tmKExpr⟩
        obtain ⟨ℓ₁, rls₁, tm', hlsTerm, hdrls₁, hdtm', htmInst⟩ := headTermKExpr_denotes hkE₀ hhd₀ htm
        rw [hctx.size]
        have h1 := KExpr.lift0_closed_denotes (n := n)
          (KExpr.instLevels0_denotes hlsTerm hdrls₁ (hdtm'.map (E₂ := E') (.step .refl)))
        simpa [Env.Prefix.sigs, ← Expr.map_instL, htmInst] using h1
    have htyDen' : KExpr.Denotes E' ℓ n ((tyKExpr.instSubst lsEnv #[] 0).lift 0 ctx.size)
        ((H₀.type.map (.step .refl)).wkClosed) := by
      rw [hctx.size]
      have h1 := KExpr.lift0_closed_denotes (n := n)
        (KExpr.instLevels0_denotes hlsEnv hdrls (hdty'.map (E₂ := E') (.step .refl)))
      simpa [Env.Prefix.sigs, ← Expr.map_instL, htyInst] using h1
    have hdef1 : DefeqNoRec E₀ I Γ ((H₀.term.map (.step .refl)).wkClosed)
        ((H₀.term.map (.step .refl)).wkClosed) ((H₀.type.map (.step .refl)).wkClosed) :=
      (Defeq.toNoRec (I := I) htermTy0).wkClosed (Γ := Γ)
    have hsortWk : (Expr.sort u : Expr (ζ₀.snoc (.inductive ι)) ℓ 0).wkClosed (n := n) = .sort u := by
      rw [← Expr.subst_closed (n := n) (.sort u) Fin.elim0]; rfl
    have hdef2 : DefeqNoRec E₀ I Γ ((H₀.type.map (.step .refl)).wkClosed)
        ((H₀.type.map (.step .refl)).wkClosed) (.sort u) := by
      have h := (Defeq.toNoRec (I := I) htypeSort).wkClosed (Γ := Γ)
      change DefeqNoRec E₀ I Γ _ _ ((Expr.sort u).wkClosed) at h
      rw [hsortWk] at h; exact h
    exact ⟨_, _, _, u, htermDen, hwDen, htyDen', hdef1, hdef2⟩


private theorem noRecInferWhnf_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {reduce : Bool} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e w ty : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecInferWhnf kE₀ kI ℓ (fuel + 1) reduce ctx e = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  intro n reduce ctx Γ e w ty hΓ hctx h
  cases e with
  | bvar idx =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases hlu : ctxLookupType ctx idx with
    | none => rw [hlu] at h; cases h
    | some ty₀ =>
      rw [hlu, Option.bind_some] at h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, htyDen⟩ := ctxLookupType_denotes hctx hlu
      obtain ⟨u, hgetTy⟩ := CtxWFR.get_typed hΓ ⟨n - 1 - idx, by omega⟩
      exact ⟨.var ⟨n - 1 - idx, by omega⟩, .var ⟨n - 1 - idx, by omega⟩, Γ.get ⟨n - 1 - idx, by omega⟩, u,
        .bvar hlt, .bvar hlt, htyDen, .var hgetTy, hgetTy⟩
  | sort fl =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    by_cases hv : checkLevelValid ℓ fl = true
    · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
      exact ⟨.sort ⟦rl⟧, .sort ⟦rl⟧, .sort (.succ ⟦rl⟧), .succ (.succ ⟦rl⟧),
        .sort hrl, .sort hrl, .sort (.succ hrl), .sortDF, .sortDF⟩
    · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
  | head kh =>
    exact noRecInferWhnf_head hE₀ hkE₀ hctx h
  | const pos fls =>
    exact noRecInferWhnf_const hE₀ hkE₀ ih hΓ hctx h
  | ind pos s fls ps is =>
    exact noRecInferWhnf_ind hkE₀ hHdr ih hΓ hctx h
  | ctor pos s c fls ps fds recFds =>
    exact noRecInferWhnf_ctor hkE₀ ih hΓ hctx h
  | forallE t b =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      cases hb : noRecWhnfType kE₀ kI ℓ fuel (ctx.push t) b with
      | none => rw [hb] at h; cases h
      | some pb =>
        rcases pb with ⟨_, v⟩
        rw [hb, Option.bind_some] at h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t', _, rlu, hdt, _, hrlu, hdeft⟩ := ih.whnfType hΓ hctx ht
        have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
        obtain ⟨b', _, rlv, hdb, _, hrlv, hdefb⟩ := ih.whnfType hΓt (hctx.snoc hdt) hb
        exact ⟨.forallE t' b', .forallE t' b', .sort (.imax ⟦rlu⟧ ⟦rlv⟧), .succ (.imax ⟦rlu⟧ ⟦rlv⟧),
          .forallE hdt hdb, .forallE hdt hdb, .sort (.imax hrlu hrlv),
          .forallEDF hdeft.left hdefb.left hdefb.left, .sortDF⟩
  | lam t b =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      cases hb : noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push t) b with
      | none => rw [hb] at h; cases h
      | some pb =>
        rcases pb with ⟨_, tb⟩
        rw [hb, Option.bind_some] at h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t', _, rlu, hdt, _, _, hdeft⟩ := ih.whnfType hΓ hctx ht
        have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
        obtain ⟨b', _, tb', v, hdb, _, hdtb, hdefb, htbSort⟩ := ih.inferWhnf hΓt (hctx.snoc hdt) hb
        exact ⟨.lam t' b', .lam t' b', .forallE t' tb', .imax ⟦rlu⟧ v,
          .lam hdt hdb, .lam hdt hdb, .forallE hdt hdtb,
          .lamDF hdeft.left htbSort htbSort hdefb.left hdefb.left,
          .forallEDF hdeft.left htbSort htbSort⟩
  | letE t v b =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      by_cases hcv : noRecCheck kE₀ kI ℓ fuel ctx v t = true
      · simp only [hcv, guard, ↓reduceIte] at h
        cases hb0 : noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push t) b with
        | none => rw [hb0] at h; cases h
        | some _ =>
          rw [hb0, Option.bind_some] at h
          obtain ⟨t', _, rlu, hdt, _, _, hdeft⟩ := ih.whnfType hΓ hctx ht
          obtain ⟨v', hdv, hdefv⟩ := ih.check hΓ hctx hdt hcv
          have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
          obtain ⟨b', _, _, _, hdb, _, _, _, _⟩ := ih.inferWhnf hΓt (hctx.snoc hdt) hb0
          obtain ⟨bv', w', r', ur, hdbv, hdw, hdr, hdefbv, hrSort⟩ := ih.inferWhnf hΓ hctx h
          have hbvDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size v b) (b'.inst v') := by
            rw [show ctx.size = n by simpa using hctx.size]
            exact KExpr.subst1At_denotes hdv hdb
          obtain rfl := hdbv.unique_of_noProj (noRecInferWhnf_noProj h).1 hbvDen
          exact ⟨.letE t' v' b', w', r', ur, .letE hdt hdv hdb, hdw, hdr,
            (DefeqR.zeta hdeft.left hdefv hrSort hdefbv.left).trans hdefbv, hrSort⟩
      · simp only [Bool.not_eq_true] at hcv; simp [hcv, guard] at h
  | app f a =>
    exact noRecInferWhnf_app ih hΓ hctx h
  | recr pos sNat fls fl ps ms mins is maj =>
    exact noRecInferWhnf_recr hkE₀ ih hΓ hctx h
  | quot pos fl α r =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | quot _ qr =>
        simp only at h
        obtain ⟨hflVal, h⟩ := guard_bind_some h
        obtain ⟨hcα, h⟩ := guard_bind_some h
        obtain ⟨hcr, h⟩ := guard_bind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rl, hrl⟩ := checkLevelValid_sound hflVal
        obtain ⟨ηq, hluq, _⟩ := hkE₀.getQuot hke
        have hluq' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hluq
        obtain ⟨α', hdα, htyα⟩ := ih.check hΓ hctx (.sort hrl) hcα
        have hrelDen : KExpr.Denotes E' ℓ n (kQuotRelTypeExpr.instSubst #[fl] #[α] 0) (Quot.relType α') :=
          kQuotRelTypeExpr_instSubst_denotes hrl hdα
        obtain ⟨r', hdr, htyr⟩ := ih.check hΓ hctx hrelDen hcr
        refine ⟨.quot (.there ηq) ⟦rl⟧ α' r', .quot (.there ηq) ⟦rl⟧ α' r',
          .sort (qr.level ⟦rl⟧), .succ (qr.level ⟦rl⟧),
          .quot hluq' hrl hdα hdr, .quot hluq' hrl hdα hdr, ?_, .quotDF htyα htyr trivial, .sortDF⟩
        cases qr with
        | legacy => exact .sort hrl
        | raised => exact .sort (.max (.succ .zero) hrl)
      | _ => cases h
  | quotMk pos fl α r a =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | quot _ qr =>
        simp only at h
        obtain ⟨hflVal, h⟩ := guard_bind_some h
        obtain ⟨hcα, h⟩ := guard_bind_some h
        obtain ⟨hcr, h⟩ := guard_bind_some h
        obtain ⟨hca, h⟩ := guard_bind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rl, hrl⟩ := checkLevelValid_sound hflVal
        obtain ⟨ηq, hluq, _⟩ := hkE₀.getQuot hke
        have hluq' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hluq
        obtain ⟨α', hdα, htyα⟩ := ih.check hΓ hctx (.sort hrl) hcα
        have hrelDen : KExpr.Denotes E' ℓ n (kQuotRelTypeExpr.instSubst #[fl] #[α] 0) (Quot.relType α') :=
          kQuotRelTypeExpr_instSubst_denotes hrl hdα
        obtain ⟨r', hdr, htyr⟩ := ih.check hΓ hctx hrelDen hcr
        obtain ⟨a', hda, htya⟩ := ih.check hΓ hctx hdα hca
        exact ⟨.quotMk (.there ηq) ⟦rl⟧ α' r' a', .quotMk (.there ηq) ⟦rl⟧ α' r' a',
          .quot (.there ηq) ⟦rl⟧ α' r', qr.level ⟦rl⟧,
          .quotMk hluq' hrl hdα hdr hda, .quotMk hluq' hrl hdα hdr hda, .quot hluq' hrl hdα hdr,
          .quotMkDF htyα htyr htya trivial, .quotDF htyα htyr trivial⟩
      | _ => cases h
  | quotLift pos fl₁ fl₂ α r β f h_compat a =>
    exact noRecInferWhnf_quotLift hkE₀ ih hΓ hctx h
  | quotInd pos fl α r β f a =>
    let E' := E₀.snoc (.inductive I)
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    obtain ⟨⟨w₀, ty₀⟩, h, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h_eq⟩ := guard_bind_some hrest
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h_eq
    obtain ⟨hwEq, htyEq⟩ := h_eq
    subst w₀; subst ty₀
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | quot _ _ =>
        simp only at h
        obtain ⟨hflVal, h⟩ := guard_bind_some h
        obtain ⟨hcα, h⟩ := guard_bind_some h
        obtain ⟨hcr, h⟩ := guard_bind_some h
        obtain ⟨hcβ, h⟩ := guard_bind_some h
        obtain ⟨hcf, h⟩ := guard_bind_some h
        obtain ⟨hca, h⟩ := guard_bind_some h
        obtain ⟨hcRes, h⟩ := guard_bind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rl, hrl⟩ := checkLevelValid_sound hflVal
        obtain ⟨ηq, hluq, _⟩ := hkE₀.getQuot hke
        have hluq' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hluq
        obtain ⟨α', hdα, htyα⟩ := ih.check hΓ hctx (.sort hrl) hcα
        have hrelDen : KExpr.Denotes E' ℓ n (kQuotRelTypeExpr.instSubst #[fl] #[α] 0) (Quot.relType α') :=
          kQuotRelTypeExpr_instSubst_denotes hrl hdα
        obtain ⟨r', hdr, htyr⟩ := ih.check hΓ hctx hrelDen hcr
        have hmotDen : KExpr.Denotes E' ℓ n ((kQuotMotiveTypeExpr pos).instSubst #[fl] #[α, r] 0)
            (Quot.motiveType (.there ηq) ⟦rl⟧ α' r') :=
          kQuotMotiveTypeExpr_instSubst_denotes hluq' hrl hdα hdr
        obtain ⟨β', hdβ, htyβ⟩ := ih.check hΓ hctx hmotDen hcβ
        have hminDen : KExpr.Denotes E' ℓ n ((kQuotMinorTypeExpr pos).instSubst #[fl] #[α, r, β] 0)
            (Quot.minorType (.there ηq) ⟦rl⟧ α' r' β') :=
          kQuotMinorTypeExpr_instSubst_denotes hluq' hrl hdα hdr hdβ
        obtain ⟨f', hdf, htyf⟩ := ih.check hΓ hctx hminDen hcf
        obtain ⟨a', hda, htya⟩ := ih.check hΓ hctx (.quot hluq' hrl hdα hdr) hca
        obtain ⟨res', hdres, htyRes⟩ := ih.check hΓ hctx (.sort .zero) hcRes
        obtain rfl := (KExpr.Denotes.app hdβ hda).unique_of_noProj (noRecCheck_noProj hcRes).1 hdres
        exact ⟨.quotInd (.there ηq) ⟦rl⟧ α' r' β' f' a', .quotInd (.there ηq) ⟦rl⟧ α' r' β' f' a',
          .app β' a', .zero,
          .quotInd hluq' hrl hdα hdr hdβ hdf hda, .quotInd hluq' hrl hdα hdr hdβ hdf hda,
          .app hdβ hda, .quotIndDF htyα htyr htyβ htyf htya htyRes trivial, htyRes⟩
      | _ => cases h
  | natLit _ _ | strLit _ _ | proj _ _ _ _ _ =>
    simp only [noRecInferWhnf, Bind.bind] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    cases h
private theorem noRecSound_ind {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I) :
    ∀ fuel : Nat, NoRecSound kE₀ kI E₀ I ℓ fuel
  | 0 => noRecSound_zero
  | fuel + 1 =>
    let ih := noRecSound_ind hE₀ hkE₀ hHdr fuel
    { inferWhnf := noRecInferWhnf_step hE₀ hkE₀ hHdr ih
      whnfAt := noRecWhnfAt_step ih
      whnfType := noRecWhnfType_step ih
      check := noRecCheck_step ih
      convAt := noRecConvAt_step hkE₀ hHdr ih
      convType := noRecConvType_step hkE₀ hHdr ih
      checkTeleArgs := noRecCheckTeleArgs_step ih
      convTeleArgs := noRecConvTeleArgs_step ih }

theorem noRecWhnfType_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t w : KExpr} {fl : FLevel}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecWhnfType kE₀ kI ℓ fuel ctx t = some (w, fl)) :
    ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      FLevel.Denotes fl rl ∧
      DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧) :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).whnfType hΓ hctx h

theorem noRecCheck_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hT : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T')
    (h : noRecCheck kE₀ kI ℓ fuel ctx e ty = true) :
    ∃ e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n,
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
      DefeqNoRec E₀ I Γ e' e' T' :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).check hΓ hctx hT h

theorem noRecConvType_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t₁ t₂ : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecConvType kE₀ kI ℓ fuel ctx t₁ t₂ = true) :
    ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
      TypeEqNoRec E₀ I Γ t₁' t₂' :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).convType hΓ hctx h

theorem noRecCheckTeleArgs_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n ℓ₀ a m : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {prefixArgs tele args : Array KExpr}
    {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hpre : prefixArgs.size = a)
    (hdpre : ∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v))
    (htele : KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ)
    (h : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args = true) :
    ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
      (∀ i : Fin m,
        DefeqNoRec E₀ I Γ (args' i) (args' i)
          (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
            ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).checkTeleArgs hΓ hctx hls hdls hpre hdpre htele h

theorem noRecCheckTele_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx tele : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecCheckTele kE₀ kI ℓ fuel ctx tele = true) :
    ∃ Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + tele.size),
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ n (n + tele.size) tele Δ ∧
      TeleWFNoRec E₀ I (fun _ => True) Γ Δ := by
  simp only [noRecCheckTele, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  have haux : ∀ k (hk : k ≤ tele.size),
      ∃ Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k),
        KTele.Denotes (E₀.snoc (.inductive I)) ℓ n (n + k) (tele.extract 0 k) Δ ∧
        TeleWFNoRec E₀ I (fun _ => True) Γ Δ ∧
        CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ ++ Δ) ∧
        KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 (n + k) (ctx ++ tele.extract 0 k) (Γ ++ Δ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨.nil, ⟨by simp, fun _ hj => by omega⟩, .nil, hΓ, ?_⟩
      simpa using hctx
    | succ k ihk =>
      intro hk
      obtain ⟨Δ, hΔ, hΔwf, hΓΔ, hctxΔ⟩ := ihk (by omega)
      obtain ⟨⟨w, fl⟩, hwk⟩ := h k (by omega)
      have hget : (tele[k]?.getD default) = tele[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < tele.size by omega)]
      rw [hget] at hwk
      obtain ⟨tk', _, rlk, hdtk, _, _, hdeftk⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓΔ hctxΔ hwk
      have hextr : tele.extract 0 (k + 1) = (tele.extract 0 k).push (tele[k]'(by omega)) := by
        apply Array.ext
        · simp [Array.size_extract]
        · intro i hi₁ hi₂
          simp only [Array.size_extract] at hi₁
          by_cases hlt : i < k
          · rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
            simp [Array.getElem_extract]
          · have heq : i = k := by omega
            subst i
            have hsz : (tele.extract 0 k).size = k := by simp [Array.size_extract]; omega
            have hpush : ((tele.extract 0 k).push (tele[k]'(by omega)))[k]'hi₂ = tele[k]'(by omega) := by
              simp
            rw [hpush]
            simp [Array.getElem_extract]
      refine ⟨Δ.snoc tk', ?_, .snoc hΔwf ⟨⟦rlk⟧, trivial, hdeftk.left⟩,
        .snoc hΓΔ ⟨⟦rlk⟧, hdeftk.left⟩, ?_⟩
      · rw [hextr]; exact hΔ.snoc hdtk
      · rw [hextr, ← Array.push_append]; exact hctxΔ.snoc hdtk
  obtain ⟨Δ, hΔ, hΔwf, _, _⟩ := haux tele.size le_rfl
  have hex : tele.extract 0 tele.size = tele := by
    apply Array.ext
    · simp
    · intro i _ _; simp
  rw [hex] at hΔ
  exact ⟨Δ, hΔ, hΔwf⟩

theorem noRecConvTeleArgs_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n ℓ₀ a m : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {prefixArgs tele args₁ args₂ : Array KExpr}
    {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hpre : prefixArgs.size = a)
    (hdpre : ∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v))
    (htele : KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ)
    (h : noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args₁ args₂ = true) :
    ∃ (hsz₁ : args₁.size = m) (hsz₂ : args₂.size = m)
      (args₁' args₂' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₁[i.val]'(hsz₁.symm ▸ i.isLt)) (args₁' i)) ∧
      (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args₂[i.val]'(hsz₂.symm ▸ i.isLt)) (args₂' i)) ∧
      (∀ i : Fin m,
        DefeqNoRec E₀ I Γ (args₁' i) (args₂' i)
          (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args₁' (prev.castLE i.isLt.le))
            ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).convTeleArgs hΓ hctx hls hdls hpre hdpre htele h

end Metalean.Checker.Value
