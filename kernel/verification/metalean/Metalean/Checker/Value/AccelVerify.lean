/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CheckSound
public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Acceleration.LiteralTyping
import Metalean.Typing.TypeEq
import Metalean.Metatheory.Unique

/-!
# Verified Literal, String, and Accelerated `Nat` Operation Recognisers

Provides executable Value-kernel checks and machine-checked soundness proofs for:
1. Closed type/term/schema checks (`checkKClosedType`, `checkKTermType`, `checkKTypeEq`, `checkKSchema`).
2. Structural inductive shape checks (`isNatShape`, `isBoolShape`, `isListBlock`, `isCharShape`).
3. Verified `KStrAccel` registration (`verifyStrAccel` → `KStrAccel.Valid`).
4. Verified binary `Nat` operation registration (`verifyNatAdd`, `verifyNatSub`, `verifyNatMul`,
   `verifyNatPow`, `verifyNatBeq`, `verifyNatBle`, `verifyNatShiftLeft` → `NatOpEq` / `BoolOpEq`).
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq Rule)

/-! ### Part 1: Closed Type / Term / Schema Checks in the Value Kernel -/

/-- Exhaustion-aware closed type check returning `.error true` on fuel exhaustion
and `.error false` on definite failure. -/
def checkKClosedTypeStoreRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (t : KExpr) (st0 : Store) : Except Bool Unit :=
  let ρ := VEnv.mk (FLevel.params ℓ) List.nil
  match inferM kE ka ℓ fuel VCtx.empty t ρ st0 with
  | .error hf => .error hf
  | .ok (tyV, st1) =>
    match whnfM kE ka ℓ fuel true VCtx.empty tyV st1 with
    | .ok (.sort _, _) => .ok ()
    | .ok (_, _) => .error false
    | .error hf => .error hf

/-- Check that `t` is a well-formed closed type at universe arity `ℓ`, starting from `st0`. -/
def checkKClosedTypeStore (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (t : KExpr) (st0 : Store) : Bool :=
  (checkKClosedTypeStoreRes fuel kE ka ℓ t st0).isOk

/-- Exhaustion-aware closed type check starting from `Store.empty`. -/
def checkKClosedTypeRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat) (t : KExpr) :
    Except Bool Unit :=
  checkKClosedTypeStoreRes fuel kE ka ℓ t Store.empty

/-- Check that `t` is a well-formed closed type at universe arity `ℓ`. -/
def checkKClosedType (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat) (t : KExpr) : Bool :=
  checkKClosedTypeStore fuel kE ka ℓ t Store.empty

/-- Exhaustion-aware closed term type check returning `.error true` on fuel exhaustion
and `.error false` on definite failure. -/
def checkKTermTypeStoreRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e expectedTy : KExpr) (st0 : Store) : Except Bool Unit :=
  let ρ := VEnv.mk (FLevel.params ℓ) List.nil
  match inferM kE ka ℓ fuel VCtx.empty expectedTy ρ st0 with
  | .error hf => .error hf
  | .ok (expSortV, st1) =>
    match whnfM kE ka ℓ fuel true VCtx.empty expSortV st1 with
    | .error hf => .error hf
    | .ok (.sort _, st2) =>
      match evalM kE ka ℓ fuel expectedTy ρ st2 with
      | .error hf => .error hf
      | .ok (expV, st3) =>
        match inferM kE ka ℓ fuel VCtx.empty e ρ st3 with
        | .error hf => .error hf
        | .ok (tyV, st4) =>
          let (eqOk, st5) := convM kE ka ℓ fuel VCtx.empty tyV expV st4
          if eqOk then .ok () else .error st5.hitFuel
    | .ok (_, _) => .error false

/-- Check that closed term `e` has type convertible to closed type `expectedTy` at arity `ℓ`,
starting from `st0`. -/
def checkKTermTypeStore (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e expectedTy : KExpr) (st0 : Store) : Bool :=
  (checkKTermTypeStoreRes fuel kE ka ℓ e expectedTy st0).isOk

/-- Exhaustion-aware closed term type check starting from `Store.empty`. -/
def checkKTermTypeRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e expectedTy : KExpr) : Except Bool Unit :=
  checkKTermTypeStoreRes fuel kE ka ℓ e expectedTy Store.empty

/-- Check that closed term `e` has type convertible to closed type `expectedTy` at arity `ℓ`. -/
def checkKTermType (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e expectedTy : KExpr) : Bool :=
  checkKTermTypeStore fuel kE ka ℓ e expectedTy Store.empty

/-- Exhaustion-aware closed type equality check returning `.error true` on fuel exhaustion
and `.error false` on definite failure. -/
def checkKTypeEqStoreRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (t₁ t₂ : KExpr) (st0 : Store) : Except Bool Unit :=
  let ρ := VEnv.mk (FLevel.params ℓ) List.nil
  match inferM kE ka ℓ fuel VCtx.empty t₁ ρ st0 with
  | .error hf => .error hf
  | .ok (s1V, st1) =>
    match whnfM kE ka ℓ fuel true VCtx.empty s1V st1 with
    | .error hf => .error hf
    | .ok (.sort _, st2) =>
      match inferM kE ka ℓ fuel VCtx.empty t₂ ρ st2 with
      | .error hf => .error hf
      | .ok (s2V, st3) =>
        match whnfM kE ka ℓ fuel true VCtx.empty s2V st3 with
        | .error hf => .error hf
        | .ok (.sort _, st4) =>
          match evalM kE ka ℓ fuel t₁ ρ st4 with
          | .error hf => .error hf
          | .ok (v1, st5) =>
            match evalM kE ka ℓ fuel t₂ ρ st5 with
            | .error hf => .error hf
            | .ok (v2, st6) =>
              let (eqOk, st7) := convM kE ka ℓ fuel VCtx.empty v1 v2 st6
              if eqOk then .ok () else .error st7.hitFuel
        | .ok (_, _) => .error false
    | .ok (_, _) => .error false

/-- Check that two closed types `t₁` and `t₂` are well-formed and definitionally equal at arity `ℓ`,
starting from `st0`. -/
def checkKTypeEqStore (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (t₁ t₂ : KExpr) (st0 : Store) : Bool :=
  (checkKTypeEqStoreRes fuel kE ka ℓ t₁ t₂ st0).isOk

/-- Exhaustion-aware closed type equality check starting from `Store.empty`. -/
def checkKTypeEqRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat) (t₁ t₂ : KExpr) :
    Except Bool Unit :=
  checkKTypeEqStoreRes fuel kE ka ℓ t₁ t₂ Store.empty

/-- Check that two closed types `t₁` and `t₂` are well-formed and definitionally equal at arity `ℓ`. -/
def checkKTypeEq (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat) (t₁ t₂ : KExpr) : Bool :=
  checkKTypeEqStore fuel kE ka ℓ t₁ t₂ Store.empty

/-- Exhaustion-aware closed term equality check threading a shared `Store`, returning `.ok st'`
on success, `.error true` on fuel exhaustion, and `.error false` on definite failure. -/
def checkKTermEqStoreRes (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e₁ e₂ : KExpr) (st : Store) : Except Bool Store :=
  let ρ := VEnv.mk (FLevel.params ℓ) List.nil
  match inferM kE ka ℓ fuel VCtx.empty e₁ ρ st with
  | .error hf => .error hf
  | .ok (t₁, st1) =>
    match inferM kE ka ℓ fuel VCtx.empty e₂ ρ st1 with
    | .error hf => .error hf
    | .ok (t₂, st2) =>
      let (tyOk, st3) := convM kE ka ℓ fuel VCtx.empty t₁ t₂ st2
      if !tyOk then .error st3.hitFuel
      else
        match evalM kE ka ℓ fuel e₁ ρ st3 with
        | .error hf => .error hf
        | .ok (v₁, st4) =>
          match evalM kE ka ℓ fuel e₂ ρ st4 with
          | .error hf => .error hf
          | .ok (v₂, st5) =>
            let (vOk, st6) := convM kE ka ℓ fuel VCtx.empty v₁ v₂ st5
            if vOk then .ok st6 else .error st6.hitFuel

/-- Check that two closed terms `e₁` and `e₂` are well-typed at universe arity `ℓ` with
convertible types and convertible values, threading a shared `Store`. -/
def checkKTermEqStore (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat)
    (e₁ e₂ : KExpr) (st : Store) : Bool × Store :=
  let ρ := VEnv.mk (FLevel.params ℓ) List.nil
  match inferM kE ka ℓ fuel VCtx.empty e₁ ρ st with
  | .error _ => (false, st)
  | .ok (t₁, st1) =>
    match inferM kE ka ℓ fuel VCtx.empty e₂ ρ st1 with
    | .error _ => (false, st1)
    | .ok (t₂, st2) =>
      let (tyOk, st3) := convM kE ka ℓ fuel VCtx.empty t₁ t₂ st2
      if !tyOk then (false, st3)
      else
        match evalM kE ka ℓ fuel e₁ ρ st3 with
        | .error _ => (false, st3)
        | .ok (v₁, st4) =>
          match evalM kE ka ℓ fuel e₂ ρ st4 with
          | .error _ => (false, st4)
          | .ok (v₂, st5) => convM kE ka ℓ fuel VCtx.empty v₁ v₂ st5

/-- Check that two closed terms `e₁` and `e₂` are well-typed at universe arity `ℓ` with
convertible types and convertible values. -/
def checkKTermEq (fuel : Nat) (kE : KEnv) (ka : KAccel) (ℓ : Nat) (e₁ e₂ : KExpr) : Bool :=
  (checkKTermEqStore fuel kE ka ℓ e₁ e₂ Store.empty).1

/-- A closed equation schema `ctx ⊢ lhs ≡ rhs : ty` at universe arity `0`. -/
structure KSchema where
  ctx : Array KExpr
  ty : KExpr
  lhs : KExpr
  rhs : KExpr

/-- Check that `s.ctx ⊢ s.lhs ≡ s.rhs : s.ty` holds in `(kE, ka)` at universe arity `0`. -/
def checkKSchema (fuel : Nat) (kE : KEnv) (ka : KAccel) (s : KSchema) : Bool :=
  match checkKTeleTypesM kE ka 0 fuel none List.nil VCtx.empty s.ctx Store.empty with
  | .error _ => false
  | .ok ((vs, vctx), st1) =>
    let ρ := VEnv.mk #[] vs
    match inferM kE ka 0 fuel vctx s.ty ρ st1 with
    | .error _ => false
    | .ok (tTy, st2) =>
      match whnfM kE ka 0 fuel true vctx tTy st2 with
      | .ok (.sort _, st3) =>
        match evalM kE ka 0 fuel s.ty ρ st3 with
        | .error _ => false
        | .ok (vTy, st4) =>
          match inferM kE ka 0 fuel vctx s.lhs ρ st4 with
          | .error _ => false
          | .ok (tL, st5) =>
            let (okL, st6) := convM kE ka 0 fuel vctx tL vTy st5
            if !okL then false
            else
              match inferM kE ka 0 fuel vctx s.rhs ρ st6 with
              | .error _ => false
              | .ok (tR, st7) =>
                let (okR, st8) := convM kE ka 0 fuel vctx tR vTy st7
                if !okR then false
                else
                  match evalM kE ka 0 fuel s.lhs ρ st8 with
                  | .error _ => false
                  | .ok (vL, st9) =>
                    match evalM kE ka 0 fuel s.rhs ρ st9 with
                    | .error _ => false
                    | .ok (vR, st10) => (convM kE ka 0 fuel vctx vL vR st10).1
      | _ => false

private theorem envRep_empty_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    EnvRep E (.nil : Ctx ζ ℓ 0 0) (VEnv.mk (FLevel.params ℓ) List.nil) RawLevel.param Subst.id :=
  ⟨by simp [VEnv.levels_mk], fun j => by simp only [VEnv.levels_mk]; exact FLevel.denotes_params j,
    by simp [VEnv.values_mk], fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem vctxRep_empty_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    VCtxRep E (.nil : Ctx ζ ℓ 0 0) VCtx.empty :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem expr_instL_param_subst_id' {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (Expr.instL (fun j => (⟦RawLevel.param j⟧ : Level ℓ)) e).subst Subst.id = e := by
  have hls : (fun j => (⟦RawLevel.param j⟧ : Level ℓ)) = Level.param := rfl
  rw [hls]
  have h1 : Expr.instL Level.param e = e := Expr.instL_param e
  rw [h1, Expr.subst_id]

private theorem envTyped_empty_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    EnvTyped E (.nil : Ctx ζ ℓ 0 0) Subst.id :=
  fun i => i.elim0

private theorem inferM_closed_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e : KExpr} {tyV : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hs : StoreInv E ℓ st)
    (hinf : inferM kE ka ℓ fuel VCtx.empty e (VEnv.mk (FLevel.params ℓ) List.nil) st = .ok (tyV, st')) :
    StoreInv E ℓ st' ∧ ∃ e' T,
      KExpr.Denotes E ℓ 0 e e' ∧ Val.Rep E (.nil : Ctx ζ ℓ 0 0) tyV T ∧ E[.nil] ⊢ e' : T := by
  obtain ⟨hs', e', T, hde', hTrep, hty⟩ :=
    inferM_sound hE hkE hka hs .nil vctxRep_empty_nil envRep_empty_nil envTyped_empty_nil hinf
      rfl (fun _ => rfl) ⟨id, fun j => j.elim0⟩
  rw [expr_instL_param_subst_id'] at hty
  exact ⟨hs', e', T, hde', hTrep, hty⟩

theorem checkKClosedTypeStoreRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat}
    {t : KExpr} {st0 : Store} :
    checkKClosedTypeStoreRes fuel kE ka ℓ t st0 = .ok () ↔
      checkKClosedTypeStore fuel kE ka ℓ t st0 = true := by
  unfold checkKClosedTypeStore
  cases checkKClosedTypeStoreRes fuel kE ka ℓ t st0 with
  | error _ => simp [Except.isOk, Except.toBool]
  | «ok» u => cases u; simp [Except.isOk, Except.toBool]

theorem checkKClosedTypeRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat} {t : KExpr} :
    checkKClosedTypeRes fuel kE ka ℓ t = .ok () ↔ checkKClosedType fuel kE ka ℓ t = true :=
  checkKClosedTypeStoreRes_ok_iff

theorem checkKTermTypeStoreRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat}
    {e expectedTy : KExpr} {st0 : Store} :
    checkKTermTypeStoreRes fuel kE ka ℓ e expectedTy st0 = .ok () ↔
      checkKTermTypeStore fuel kE ka ℓ e expectedTy st0 = true := by
  unfold checkKTermTypeStore
  cases checkKTermTypeStoreRes fuel kE ka ℓ e expectedTy st0 with
  | error _ => simp [Except.isOk, Except.toBool]
  | «ok» u => cases u; simp [Except.isOk, Except.toBool]

theorem checkKTermTypeRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat}
    {e expectedTy : KExpr} :
    checkKTermTypeRes fuel kE ka ℓ e expectedTy = .ok () ↔
      checkKTermType fuel kE ka ℓ e expectedTy = true :=
  checkKTermTypeStoreRes_ok_iff

theorem checkKTypeEqStoreRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat}
    {t₁ t₂ : KExpr} {st0 : Store} :
    checkKTypeEqStoreRes fuel kE ka ℓ t₁ t₂ st0 = .ok () ↔
      checkKTypeEqStore fuel kE ka ℓ t₁ t₂ st0 = true := by
  unfold checkKTypeEqStore
  cases checkKTypeEqStoreRes fuel kE ka ℓ t₁ t₂ st0 with
  | error _ => simp [Except.isOk, Except.toBool]
  | «ok» u => cases u; simp [Except.isOk, Except.toBool]

theorem checkKTypeEqRes_ok_iff {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat} {t₁ t₂ : KExpr} :
    checkKTypeEqRes fuel kE ka ℓ t₁ t₂ = .ok () ↔ checkKTypeEq fuel kE ka ℓ t₁ t₂ = true :=
  checkKTypeEqStoreRes_ok_iff

theorem checkKTermEqStoreRes_ok_imp {fuel : Nat} {kE : KEnv} {ka : KAccel} {ℓ : Nat}
    {e₁ e₂ : KExpr} {st st' : Store}
    (h : checkKTermEqStoreRes fuel kE ka ℓ e₁ e₂ st = .ok st') :
    checkKTermEqStore fuel kE ka ℓ e₁ e₂ st = (true, st') := by
  unfold checkKTermEqStoreRes at h; unfold checkKTermEqStore
  dsimp +zetaHave only at h ⊢
  cases h1 : inferM kE ka ℓ fuel VCtx.empty e₁ (VEnv.mk (FLevel.params ℓ) List.nil) st with
  | error _ => rw [h1] at h; cases h
  | «ok» p1 =>
    rw [h1] at h; dsimp only at h ⊢
    cases h2 : inferM kE ka ℓ fuel VCtx.empty e₂ (VEnv.mk (FLevel.params ℓ) List.nil) p1.2 with
    | error _ => rw [h2] at h; cases h
    | «ok» p2 =>
      rw [h2] at h; dsimp only at h ⊢
      cases h3 : convM kE ka ℓ fuel VCtx.empty p1.1 p2.1 p2.2 with
      | mk b3 s3 =>
        rw [h3] at h; dsimp only at h ⊢
        cases b3 with
        | false => simp at h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h4 : evalM kE ka ℓ fuel e₁ (VEnv.mk (FLevel.params ℓ) List.nil) s3 with
          | error _ => rw [h4] at h; cases h
          | «ok» p4 =>
            rw [h4] at h; dsimp only at h ⊢
            cases h5 : evalM kE ka ℓ fuel e₂ (VEnv.mk (FLevel.params ℓ) List.nil) p4.2 with
            | error _ => rw [h5] at h; cases h
            | «ok» p5 =>
              rw [h5] at h; dsimp only at h ⊢
              cases h6 : convM kE ka ℓ fuel VCtx.empty p4.1 p5.1 p5.2 with
              | mk b6 s6 =>
                rw [h6] at h; dsimp only at h ⊢
                cases b6 with
                | false => simp at h
                | true =>
                  simp only [↓reduceIte, Except.ok.injEq] at h
                  exact Prod.ext rfl h

theorem checkKClosedTypeStore_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {t : KExpr} {st0 : Store} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hs0 : StoreInv E ℓ st0) (h : checkKClosedTypeStore fuel kE ka ℓ t st0 = true) :
    ∃ (t' : Expr ζ ℓ 0) (u : Level ℓ),
      KExpr.Denotes E ℓ 0 t t' ∧ E[.nil] ⊢ t' : .sort u := by
  rw [← checkKClosedTypeStoreRes_ok_iff] at h
  unfold checkKClosedTypeStoreRes at h; dsimp +zetaHave only at h
  cases hinf : inferM kE ka ℓ fuel VCtx.empty t (VEnv.mk (FLevel.params ℓ) List.nil) st0 with
  | error _ => rw [hinf] at h; cases h
  | «ok» p1 =>
    rcases p1 with ⟨tyV, st1⟩
    rw [hinf] at h; dsimp only at h
    cases hw : whnfM kE ka ℓ fuel true VCtx.empty tyV st1 with
    | error _ => rw [hw] at h; cases h
    | «ok» p2 =>
      rcases p2 with ⟨w, st2⟩
      rw [hw] at h
      cases w with
      | sort fl =>
        obtain ⟨hs1, t', T', hdt', htyRep, ht'Ty⟩ :=
          inferM_closed_sound hE hkE hka hs0 hinf
        obtain ⟨u, hTu⟩ := ht'Ty.regular
        obtain ⟨_, rW, hrWRep, hdefW⟩ :=
          whnfM_sound hE hkE hka hs1 .nil vctxRep_empty_nil htyRep ⟨.sort u, hTu⟩ hw
        cases hrWRep with | sort hfl =>
        have hEq := hdefW (.sort u) hTu
        exact ⟨t', _, hdt', Defeq.defeqDF hEq ht'Ty⟩
      | _ => cases h

theorem checkKClosedType_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {t : KExpr} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : checkKClosedType fuel kE ka ℓ t = true) :
    ∃ (t' : Expr ζ ℓ 0) (u : Level ℓ),
      KExpr.Denotes E ℓ 0 t t' ∧ E[.nil] ⊢ t' : .sort u :=
  checkKClosedTypeStore_sound hE hkE hka (StoreInv.empty E ℓ) h

theorem checkKTermTypeStore_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e expectedTy : KExpr} {st0 : Store} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hs0 : StoreInv E ℓ st0) (h : checkKTermTypeStore fuel kE ka ℓ e expectedTy st0 = true) :
    ∃ (e' ty' : Expr ζ ℓ 0) (u : Level ℓ),
      KExpr.Denotes E ℓ 0 e e' ∧ KExpr.Denotes E ℓ 0 expectedTy ty' ∧
      E[.nil] ⊢ ty' : .sort u ∧ E[.nil] ⊢ e' : ty' := by
  rw [← checkKTermTypeStoreRes_ok_iff] at h
  unfold checkKTermTypeStoreRes at h; dsimp +zetaHave only at h
  cases hinf1 : inferM kE ka ℓ fuel VCtx.empty expectedTy (VEnv.mk (FLevel.params ℓ) List.nil) st0 with
  | error _ => rw [hinf1] at h; cases h
  | «ok» p1 =>
    rcases p1 with ⟨expSortV, st1⟩; rw [hinf1] at h; dsimp only at h
    cases hw1 : whnfM kE ka ℓ fuel true VCtx.empty expSortV st1 with
    | error _ => rw [hw1] at h; cases h
    | «ok» p2 =>
      rcases p2 with ⟨w1, st2⟩; rw [hw1] at h
      cases w1 with
      | sort fl =>
        dsimp only at h
        cases hev : evalM kE ka ℓ fuel expectedTy (VEnv.mk (FLevel.params ℓ) List.nil) st2 with
        | error _ => rw [hev] at h; cases h
        | «ok» p3 =>
          rcases p3 with ⟨expV, st3⟩; rw [hev] at h; dsimp only at h
          cases hinf2 : inferM kE ka ℓ fuel VCtx.empty e (VEnv.mk (FLevel.params ℓ) List.nil) st3 with
          | error _ => rw [hinf2] at h; cases h
          | «ok» p4 =>
            rcases p4 with ⟨tyV, st4⟩; rw [hinf2] at h; dsimp only at h
            cases hcv : convM kE ka ℓ fuel VCtx.empty tyV expV st4 with
            | mk eqOk st5 =>
              rw [hcv] at h; dsimp only at h
              cases eqOk with
              | false => simp at h
              | true =>
                obtain ⟨hs1, ty', Tty, hdty', hexpSortRep, hty'Ty⟩ :=
                  inferM_closed_sound hE hkE hka hs0 hinf1
                obtain ⟨u₀, hTtyU⟩ := hty'Ty.regular
                obtain ⟨hs2, rW, hrWRep, hdefW⟩ :=
                  whnfM_sound hE hkE hka hs1 .nil vctxRep_empty_nil hexpSortRep ⟨.sort u₀, hTtyU⟩ hw1
                cases hrWRep with | sort hfl =>
                have htySort : E[.nil] ⊢ ty' : .sort _ := Defeq.defeqDF (hdefW _ hTtyU) hty'Ty
                obtain ⟨hs3, rExp, hrExpRep, hdefExp⟩ :=
                  evalM_sound hE hkE hka hs2 .nil hdty' envRep_empty_nil hev
                rw [expr_instL_param_subst_id'] at hdefExp
                have htyExpEq := hdefExp _ htySort
                obtain ⟨hs4, e', Te, hde', htyVRep, he'Ty⟩ :=
                  inferM_closed_sound hE hkE hka hs3 hinf2
                obtain ⟨uTe, hTeSort⟩ := he'Ty.regular
                have hconv := (convM_sound hE hkE hka hs4 hcv).2 rfl .nil vctxRep_empty_nil
                  htyVRep hrExpRep hTeSort htyExpEq.right
                have hTeEq : E[.nil] ⊢ Te ≡ ty' typ :=
                  (TypeEq.ofDefEq hconv).trans (.ofDefEq htyExpEq.symm)
                exact ⟨e', ty', _, hde', hdty', htySort, hTeEq.conv he'Ty⟩
      | _ => cases h

theorem checkKTermType_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e expectedTy : KExpr} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : checkKTermType fuel kE ka ℓ e expectedTy = true) :
    ∃ (e' ty' : Expr ζ ℓ 0) (u : Level ℓ),
      KExpr.Denotes E ℓ 0 e e' ∧ KExpr.Denotes E ℓ 0 expectedTy ty' ∧
      E[.nil] ⊢ ty' : .sort u ∧ E[.nil] ⊢ e' : ty' :=
  checkKTermTypeStore_sound hE hkE hka (StoreInv.empty E ℓ) h

theorem checkKTypeEqStore_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {t₁ t₂ : KExpr} {st0 : Store} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hs0 : StoreInv E ℓ st0) (h : checkKTypeEqStore fuel kE ka ℓ t₁ t₂ st0 = true) :
    ∃ (t₁' t₂' : Expr ζ ℓ 0),
      KExpr.Denotes E ℓ 0 t₁ t₁' ∧ KExpr.Denotes E ℓ 0 t₂ t₂' ∧
      E[.nil] ⊢ t₁' ≡ t₂' typ := by
  rw [← checkKTypeEqStoreRes_ok_iff] at h
  unfold checkKTypeEqStoreRes at h; dsimp +zetaHave only at h
  cases hinf1 : inferM kE ka ℓ fuel VCtx.empty t₁ (VEnv.mk (FLevel.params ℓ) List.nil) st0 with
  | error _ => rw [hinf1] at h; cases h
  | «ok» p1 =>
    rcases p1 with ⟨s1V, st1⟩; rw [hinf1] at h; dsimp only at h
    cases hw1 : whnfM kE ka ℓ fuel true VCtx.empty s1V st1 with
    | error _ => rw [hw1] at h; cases h
    | «ok» p2 =>
      rcases p2 with ⟨w1, st2⟩; rw [hw1] at h
      cases w1 with
      | sort _ =>
        dsimp only at h
        cases hinf2 : inferM kE ka ℓ fuel VCtx.empty t₂ (VEnv.mk (FLevel.params ℓ) List.nil) st2 with
        | error _ => rw [hinf2] at h; cases h
        | «ok» p3 =>
          rcases p3 with ⟨s2V, st3⟩; rw [hinf2] at h; dsimp only at h
          cases hw2 : whnfM kE ka ℓ fuel true VCtx.empty s2V st3 with
          | error _ => rw [hw2] at h; cases h
          | «ok» p4 =>
            rcases p4 with ⟨w2, st4⟩; rw [hw2] at h
            cases w2 with
            | sort _ =>
              dsimp only at h
              cases hev1 : evalM kE ka ℓ fuel t₁ (VEnv.mk (FLevel.params ℓ) List.nil) st4 with
              | error _ => rw [hev1] at h; cases h
              | «ok» p5 =>
                rcases p5 with ⟨v1, st5⟩; rw [hev1] at h; dsimp only at h
                cases hev2 : evalM kE ka ℓ fuel t₂ (VEnv.mk (FLevel.params ℓ) List.nil) st5 with
                | error _ => rw [hev2] at h; cases h
                | «ok» p6 =>
                  rcases p6 with ⟨v2, st6⟩; rw [hev2] at h; dsimp only at h
                  cases hcv : convM kE ka ℓ fuel VCtx.empty v1 v2 st6 with
                  | mk eqOk st7 =>
                    rw [hcv] at h; dsimp only at h
                    cases eqOk with
                    | false => simp at h
                    | true =>
                      obtain ⟨hs1, t₁', Ts1, hdt₁, hs1Rep, ht₁Ty⟩ :=
                        inferM_closed_sound hE hkE hka hs0 hinf1
                      obtain ⟨u1, hTs1U⟩ := ht₁Ty.regular
                      obtain ⟨hs2, rW1, hrW1Rep, hdefW1⟩ :=
                        whnfM_sound hE hkE hka hs1 .nil vctxRep_empty_nil hs1Rep ⟨.sort u1, hTs1U⟩ hw1
                      cases hrW1Rep with | sort _ =>
                      have ht₁Sort : E[.nil] ⊢ t₁' : .sort _ := Defeq.defeqDF (hdefW1 _ hTs1U) ht₁Ty
                      obtain ⟨hs3, t₂', Ts2, hdt₂, hs2Rep, ht₂Ty⟩ :=
                        inferM_closed_sound hE hkE hka hs2 hinf2
                      obtain ⟨u2, hTs2U⟩ := ht₂Ty.regular
                      obtain ⟨hs4, rW2, hrW2Rep, hdefW2⟩ :=
                        whnfM_sound hE hkE hka hs3 .nil vctxRep_empty_nil hs2Rep ⟨.sort u2, hTs2U⟩ hw2
                      cases hrW2Rep with | sort _ =>
                      have ht₂Sort : E[.nil] ⊢ t₂' : .sort _ := Defeq.defeqDF (hdefW2 _ hTs2U) ht₂Ty
                      obtain ⟨hs5, r1, hr1Rep, hdef1⟩ :=
                        evalM_sound hE hkE hka hs4 .nil hdt₁ envRep_empty_nil hev1
                      rw [expr_instL_param_subst_id'] at hdef1
                      have h1Eq := hdef1 _ ht₁Sort
                      obtain ⟨hs6, r2, hr2Rep, hdef2⟩ :=
                        evalM_sound hE hkE hka hs5 .nil hdt₂ envRep_empty_nil hev2
                      rw [expr_instL_param_subst_id'] at hdef2
                      have h2Eq := hdef2 _ ht₂Sort
                      have hconv := (convM_sound hE hkE hka hs6 hcv).2 rfl .nil vctxRep_empty_nil
                        hr1Rep hr2Rep h1Eq.right h2Eq.right
                      exact ⟨t₁', t₂', hdt₁, hdt₂,
                        (TypeEq.ofDefEq h1Eq).trans ((TypeEq.ofDefEq hconv).trans (.ofDefEq h2Eq.symm))⟩
            | _ => cases h
      | _ => cases h

theorem checkKTypeEq_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {t₁ t₂ : KExpr} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : checkKTypeEq fuel kE ka ℓ t₁ t₂ = true) :
    ∃ (t₁' t₂' : Expr ζ ℓ 0),
      KExpr.Denotes E ℓ 0 t₁ t₁' ∧ KExpr.Denotes E ℓ 0 t₂ t₂' ∧
      E[.nil] ⊢ t₁' ≡ t₂' typ :=
  checkKTypeEqStore_sound hE hkE hka (StoreInv.empty E ℓ) h

theorem checkKTermEqStore_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e₁ e₂ : KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hs : StoreInv E ℓ st)
    (h : checkKTermEqStore fuel kE ka ℓ e₁ e₂ st = (true, st')) :
    StoreInv E ℓ st' ∧
    ∃ (e₁' e₂' ty' : Expr ζ ℓ 0),
      KExpr.Denotes E ℓ 0 e₁ e₁' ∧ KExpr.Denotes E ℓ 0 e₂ e₂' ∧
      E[.nil] ⊢ e₁' : ty' ∧ E[.nil] ⊢ e₂' : ty' ∧ E[.nil] ⊢ e₁' ≡ e₂' : ty' := by
  unfold checkKTermEqStore at h; dsimp +zetaHave only at h
  cases hinf1 : inferM kE ka ℓ fuel VCtx.empty e₁ (VEnv.mk (FLevel.params ℓ) List.nil) st with
  | error _ => rw [hinf1] at h; cases h
  | «ok» p1 =>
    rcases p1 with ⟨t1V, st1⟩; rw [hinf1] at h; dsimp only at h
    cases hinf2 : inferM kE ka ℓ fuel VCtx.empty e₂ (VEnv.mk (FLevel.params ℓ) List.nil) st1 with
    | error _ => rw [hinf2] at h; cases h
    | «ok» p2 =>
      rcases p2 with ⟨t2V, st2⟩; rw [hinf2] at h; dsimp only at h
      cases htc : convM kE ka ℓ fuel VCtx.empty t1V t2V st2 with
      | mk tyOk st3 =>
        rw [htc] at h; dsimp only at h
        cases tyOk with
        | false => simp at h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hev1 : evalM kE ka ℓ fuel e₁ (VEnv.mk (FLevel.params ℓ) List.nil) st3 with
          | error _ => rw [hev1] at h; cases h
          | «ok» p3 =>
            rcases p3 with ⟨v1, st4⟩; rw [hev1] at h; dsimp only at h
            cases hev2 : evalM kE ka ℓ fuel e₂ (VEnv.mk (FLevel.params ℓ) List.nil) st4 with
            | error _ => rw [hev2] at h; cases h
            | «ok» p4 =>
              rcases p4 with ⟨v2, st5⟩; rw [hev2] at h; dsimp only at h
              obtain ⟨hs1, e₁', T₁, hde₁, ht1Rep, he₁Ty⟩ :=
                inferM_closed_sound hE hkE hka hs hinf1
              obtain ⟨hs2, e₂', T₂, hde₂, ht2Rep, he₂Ty⟩ :=
                inferM_closed_sound hE hkE hka hs1 hinf2
              obtain ⟨u₁, hT1Sort⟩ := he₁Ty.regular
              obtain ⟨u₂, hT2Sort⟩ := he₂Ty.regular
              have ⟨hs3, htyConv⟩ := convM_sound hE hkE hka hs2 htc
              have hT12 : E[.nil] ⊢ T₁ ≡ T₂ typ :=
                TypeEq.ofDefEq (htyConv rfl .nil vctxRep_empty_nil ht1Rep ht2Rep hT1Sort hT2Sort)
              have he₂Ty' : E[.nil] ⊢ e₂' : T₁ := hT12.symm.conv he₂Ty
              obtain ⟨hs4, r1, hr1Rep, hdef1⟩ :=
                evalM_sound hE hkE hka hs3 .nil hde₁ envRep_empty_nil hev1
              rw [expr_instL_param_subst_id'] at hdef1
              have h1Eq := hdef1 _ he₁Ty
              obtain ⟨hs5, r2, hr2Rep, hdef2⟩ :=
                evalM_sound hE hkE hka hs4 .nil hde₂ envRep_empty_nil hev2
              rw [expr_instL_param_subst_id'] at hdef2
              have h2Eq := hdef2 _ he₂Ty'
              have ⟨hs6, hvConvFn⟩ := convM_sound hE hkE hka hs5 h
              have hvConv := hvConvFn rfl .nil vctxRep_empty_nil hr1Rep hr2Rep h1Eq.right h2Eq.right
              exact ⟨hs6, e₁', e₂', T₁, hde₁, hde₂, he₁Ty, he₂Ty',
                h1Eq.trans (hvConv.trans h2Eq.symm)⟩

theorem checkKTermEq_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e₁ e₂ : KExpr} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : checkKTermEq fuel kE ka ℓ e₁ e₂ = true) :
    ∃ (e₁' e₂' ty' : Expr ζ ℓ 0),
      KExpr.Denotes E ℓ 0 e₁ e₁' ∧ KExpr.Denotes E ℓ 0 e₂ e₂' ∧
      E[.nil] ⊢ e₁' : ty' ∧ E[.nil] ⊢ e₂' : ty' ∧ E[.nil] ⊢ e₁' ≡ e₂' : ty' :=
  (checkKTermEqStore_sound hE hkE hka (StoreInv.empty E ℓ) (Prod.ext h rfl)).2

theorem checkKSchema_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel : Nat}
    {s : KSchema} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : checkKSchema fuel kE ka s = true) :
    ∃ (Γ₀ : Ctx ζ 0 0 s.ctx.size) (lhs' rhs' ty' : Expr ζ 0 s.ctx.size),
      KTele.Denotes E 0 0 s.ctx.size s.ctx Γ₀ ∧
      KExpr.Denotes E 0 s.ctx.size s.lhs lhs' ∧
      KExpr.Denotes E 0 s.ctx.size s.rhs rhs' ∧
      KExpr.Denotes E 0 s.ctx.size s.ty ty' ∧
      Rule E Γ₀ lhs' rhs' ty' := by
  unfold checkKSchema at h
  cases htele : checkKTeleTypesM kE ka 0 fuel none List.nil VCtx.empty s.ctx Store.empty with
  | error _ => rw [htele] at h; cases h
  | «ok» p0 =>
    rcases p0 with ⟨⟨vs, vctx⟩, st1⟩
    rw [htele] at h; dsimp +zetaHave only at h
    have ⟨hs1, Δs, Δv, hdΔs, _, hΔsOk, hΔvOk, hvctxRep, hcv, hρ⟩ :=
      checkKTeleTypesM_sound hE hkE hka (StoreInv.empty E 0) .nil .nil
        vctxRep_empty_nil CtxConv.nil envRep_empty_nil htele
    have hρ' : EnvRep E ((.nil : Ctx ζ 0 0 0) ++ Δv) (VEnv.mk #[] vs) RawLevel.param Subst.id := by
      simpa [FLevel.params] using hρ
    cases hinfTy : inferM kE ka 0 fuel vctx s.ty (VEnv.mk #[] vs) st1 with
    | error _ => rw [hinfTy] at h; cases h
    | «ok» p1 =>
      rcases p1 with ⟨tTy, st2⟩; rw [hinfTy] at h; dsimp only at h
      cases hwTy : whnfM kE ka 0 fuel true vctx tTy st2 with
      | error _ => rw [hwTy] at h; cases h
      | «ok» p2 =>
        rcases p2 with ⟨wTy, st3⟩; rw [hwTy] at h
        cases wTy with
        | sort _ =>
          dsimp only at h
          cases hevTy : evalM kE ka 0 fuel s.ty (VEnv.mk #[] vs) st3 with
          | error _ => rw [hevTy] at h; cases h
          | «ok» p3 =>
            rcases p3 with ⟨vTy, st4⟩; rw [hevTy] at h; dsimp only at h
            cases hinfL : inferM kE ka 0 fuel vctx s.lhs (VEnv.mk #[] vs) st4 with
            | error _ => rw [hinfL] at h; cases h
            | «ok» p4 =>
              rcases p4 with ⟨tL, st5⟩; rw [hinfL] at h; dsimp only at h
              cases hcL : convM kE ka 0 fuel vctx tL vTy st5 with
              | mk okL st6 =>
                rw [hcL] at h; dsimp only at h
                cases okL with
                | false => cases h
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hinfR : inferM kE ka 0 fuel vctx s.rhs (VEnv.mk #[] vs) st6 with
                  | error _ => rw [hinfR] at h; cases h
                  | «ok» p5 =>
                    rcases p5 with ⟨tR, st7⟩; rw [hinfR] at h; dsimp only at h
                    cases hcR : convM kE ka 0 fuel vctx tR vTy st7 with
                    | mk okR st8 =>
                      rw [hcR] at h; dsimp only at h
                      cases okR with
                      | false => cases h
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        cases hevL : evalM kE ka 0 fuel s.lhs (VEnv.mk #[] vs) st8 with
                        | error _ => rw [hevL] at h; cases h
                        | «ok» p6 =>
                          rcases p6 with ⟨vL, st9⟩; rw [hevL] at h; dsimp only at h
                          cases hevR : evalM kE ka 0 fuel s.rhs (VEnv.mk #[] vs) st9 with
                          | error _ => rw [hevR] at h; cases h
                          | «ok» p7 =>
                            rcases p7 with ⟨vR, st10⟩; rw [hevR] at h; dsimp only at h
                            have hET : EnvTyped E ((.nil : Ctx ζ 0 0 0) ++ Δv) Subst.id :=
                              fun i => let ⟨_, hi⟩ := hΔvOk.get i; ⟨_, Defeq.var hi⟩
                            have hSurj : ∃ τ : Var (0 + s.ctx.size) → Var (0 + s.ctx.size),
                                ∀ (j : Var (0 + s.ctx.size)), (Subst.id (ζ := ζ) (ℓ := 0)) (τ j) = .var j :=
                              ⟨id, fun _ => rfl⟩
                            obtain ⟨hs2, ty', Tty, hdty', htTyRep, hty'Ty⟩ :=
                              inferM_sound hE hkE hka hs1 hΔvOk hvctxRep hρ' hET hinfTy rfl (fun _ => rfl) hSurj
                            rw [expr_instL_param_subst_id'] at hty'Ty
                            obtain ⟨u0, hTtyU⟩ := hty'Ty.regular
                            obtain ⟨hs3, rW, hrWRep, hdefW⟩ :=
                              whnfM_sound hE hkE hka hs2 hΔvOk hvctxRep htTyRep ⟨.sort u0, hTtyU⟩ hwTy
                            cases hrWRep with | sort _ =>
                            have htySort : E[(.nil : Ctx ζ 0 0 0) ++ Δv] ⊢ ty' : .sort _ :=
                              Defeq.defeqDF (hdefW _ hTtyU) hty'Ty
                            obtain ⟨hs4, rTy, hrTyRep, hdefTy⟩ :=
                              evalM_sound hE hkE hka hs3 hΔvOk hdty' hρ' hevTy
                            rw [expr_instL_param_subst_id'] at hdefTy
                            have htyEq := hdefTy _ htySort
                            obtain ⟨hs5, lhs', Tl, hdlhs', htLRep, hlhsTy⟩ :=
                              inferM_sound hE hkE hka hs4 hΔvOk hvctxRep hρ' hET hinfL rfl (fun _ => rfl) hSurj
                            rw [expr_instL_param_subst_id'] at hlhsTy
                            obtain ⟨hs6, hconvL⟩ := convM_sound hE hkE hka hs5 hcL
                            obtain ⟨uL, hTlSort⟩ := hlhsTy.regular
                            have hTlEq := hconvL rfl hΔvOk hvctxRep htLRep hrTyRep hTlSort htyEq.right
                            have hlhsAtTy : E[(.nil : Ctx ζ 0 0 0) ++ Δv] ⊢ lhs' : ty' :=
                              ((TypeEq.ofDefEq hTlEq).trans (.ofDefEq htyEq.symm)).conv hlhsTy
                            obtain ⟨hs7, rhs', Tr, hdrhs', htRRep, hrhsTy⟩ :=
                              inferM_sound hE hkE hka hs6 hΔvOk hvctxRep hρ' hET hinfR rfl (fun _ => rfl) hSurj
                            rw [expr_instL_param_subst_id'] at hrhsTy
                            obtain ⟨hs8, hconvR⟩ := convM_sound hE hkE hka hs7 hcR
                            obtain ⟨uR, hTrSort⟩ := hrhsTy.regular
                            have hTrEq := hconvR rfl hΔvOk hvctxRep htRRep hrTyRep hTrSort htyEq.right
                            have hrhsAtTy : E[(.nil : Ctx ζ 0 0 0) ++ Δv] ⊢ rhs' : ty' :=
                              ((TypeEq.ofDefEq hTrEq).trans (.ofDefEq htyEq.symm)).conv hrhsTy
                            obtain ⟨hs9, rL, hrLRep, hdefL⟩ :=
                              evalM_sound hE hkE hka hs8 hΔvOk hdlhs' hρ' hevL
                            rw [expr_instL_param_subst_id'] at hdefL
                            have hlEq := hdefL _ hlhsAtTy
                            obtain ⟨hs10, rR, hrRRep, hdefR⟩ :=
                              evalM_sound hE hkE hka hs9 hΔvOk hdrhs' hρ' hevR
                            rw [expr_instL_param_subst_id'] at hdefR
                            have hrEq := hdefR _ hrhsAtTy
                            have hconvLR := (convM_sound hE hkE hka hs10
                              (res := true) (st' := (convM kE ka 0 fuel vctx vL vR st10).2)
                              (Prod.ext h rfl)).2 rfl hΔvOk hvctxRep hrLRep hrRRep hlEq.right hrEq.right
                            have hmain : E[(.nil : Ctx ζ 0 0 0) ++ Δv] ⊢ lhs' ≡ rhs' : ty' :=
                              hlEq.trans (hconvLR.trans hrEq.symm)
                            have hmainS : E[(.nil : Ctx ζ 0 0 0) ++ Δs] ⊢ lhs' ≡ rhs' : ty' := hcv.toLeft hmain
                            have hpack : ∀ {m : Nat} (hm : m = s.ctx.size)
                                (Γ' : Ctx ζ 0 0 m) (l' r' t' : Expr ζ 0 m),
                                KTele.Denotes E 0 0 m s.ctx Γ' →
                                KExpr.Denotes E 0 m s.lhs l' →
                                KExpr.Denotes E 0 m s.rhs r' →
                                KExpr.Denotes E 0 m s.ty t' →
                                E[Γ'] ⊢ ok → E[Γ'] ⊢ l' ≡ r' : t' →
                                ∃ (Γ₀ : Ctx ζ 0 0 s.ctx.size) (lhs' rhs' ty' : Expr ζ 0 s.ctx.size),
                                  KTele.Denotes E 0 0 s.ctx.size s.ctx Γ₀ ∧
                                  KExpr.Denotes E 0 s.ctx.size s.lhs lhs' ∧
                                  KExpr.Denotes E 0 s.ctx.size s.rhs rhs' ∧
                                  KExpr.Denotes E 0 s.ctx.size s.ty ty' ∧
                                  Rule E Γ₀ lhs' rhs' ty' := by
                              intro m hm Γ' l' r' t' h1 h2 h3 h4 h5 h6
                              subst hm; exact ⟨Γ', l', r', t', h1, h2, h3, h4, ⟨h5, h6⟩⟩
                            exact hpack (Nat.zero_add _) ((.nil : Ctx ζ 0 0 0) ++ Δs) lhs' rhs' ty'
                              (by simpa [Tele.nil_append] using hdΔs) hdlhs' hdrhs' hdty' hΔsOk hmainS
        | _ => cases h

/-! ### Part 2: Structural Shape Checks (`Nat`, `Bool`, `List`, `Char`) & `verifyStrAccel` -/

def isNatShape (kI : KInductive) : Bool :=
  kI.nlevels == 0 && kI.params.isEmpty &&
  kI.indices.size == 1 && (kI.indices[0]?.getD #[]).isEmpty &&
  kI.auxSorts.isEmpty && kLevelEq 0 kI.level (.succ .zero) &&
  kI.ctors.size == 1 &&
  (let cs0 := kI.ctors[0]?.getD #[]
   cs0.size == 2 &&
   (let c0 := cs0[0]?.getD default
    let c1 := cs0[1]?.getD default
    c0.ordinary.isEmpty && c0.recursive.isEmpty &&
    c1.ordinary.isEmpty && c1.recursive.size == 1 &&
    (let rf := c1.recursive[0]?.getD default
     rf.tele.isEmpty && rf.target == .inl 0 && rf.indices.isEmpty)))

def isBoolShape (kI : KInductive) : Bool :=
  kI.nlevels == 0 && kI.params.isEmpty &&
  kI.indices.size == 1 && (kI.indices[0]?.getD #[]).isEmpty &&
  kI.auxSorts.isEmpty && kLevelEq 0 kI.level (.succ .zero) &&
  kI.ctors.size == 1 &&
  (let cs0 := kI.ctors[0]?.getD #[]
   cs0.size == 2 &&
   (let c0 := cs0[0]?.getD default
    let c1 := cs0[1]?.getD default
    c0.ordinary.isEmpty && c0.recursive.isEmpty &&
    c1.ordinary.isEmpty && c1.recursive.isEmpty))

def isListBlock (kI : KInductive) : Bool :=
  kI.nlevels == 1 &&
  KExpr.beqArr kI.params #[.sort (.succ (.param 0))] &&
  kI.indices.size == 1 && (kI.indices[0]?.getD #[]).isEmpty &&
  kLevelEq 1 kI.level (.succ (.param 0)) &&
  kI.auxSorts.isEmpty &&
  kI.ctors.size == 1 &&
  (let cs0 := kI.ctors[0]?.getD #[]
   cs0.size == 2 &&
   (let c0 := cs0[0]?.getD default
    let c1 := cs0[1]?.getD default
    c0.ordinary.isEmpty && c0.recursive.isEmpty && c0.targetIndices.isEmpty &&
    c1.ordinary.size == 1 &&
    (let fd := c1.ordinary[0]?.getD default
     KExpr.beq fd.type (.bvar 0) && kLevelEq 1 fd.level (.succ (.param 0))) &&
    c1.recursive.size == 1 &&
    (let rf := c1.recursive[0]?.getD default
     rf.tele.isEmpty && rf.target == .inl 0 && rf.indices.isEmpty) &&
    c1.targetIndices.isEmpty))

def isCharShape (kI : KInductive) : Bool :=
  kI.nlevels == 0 && kI.params.isEmpty &&
  kI.indices.size == 1 && (kI.indices[0]?.getD #[]).isEmpty &&
  kLevelEq 0 kI.level (.succ .zero) &&
  kI.auxSorts.isEmpty &&
  kI.ctors.size == 1 &&
  (let cs0 := kI.ctors[0]?.getD #[]
   cs0.size == 1 &&
   (let c0 := cs0[0]?.getD default
    c0.ordinary.size == 2 && c0.recursive.isEmpty))

private theorem indSig_eq_of_fields {ι₁ ι₂ : IndSig}
    (hnl : ι₁.nlevels = ι₂.nlevels) (hnp : ι₁.nparams = ι₂.nparams)
    (hns : ι₁.nsorts = ι₂.nsorts) (hnn : ι₁.nnested = ι₂.nnested)
    (hni : ∀ (s : Nat) (h1 : s < ι₁.nsorts) (h2 : s < ι₂.nsorts),
      ι₁.nindices ⟨s, h1⟩ = ι₂.nindices ⟨s, h2⟩)
    (hnc : ∀ (s : Nat) (h1 : s < ι₁.nsorts) (h2 : s < ι₂.nsorts),
      ι₁.nctors ⟨s, h1⟩ = ι₂.nctors ⟨s, h2⟩)
    (hc : ∀ (s c : Nat) (hs1 : s < ι₁.nsorts) (hs2 : s < ι₂.nsorts)
      (hc1 : c < ι₁.nctors ⟨s, hs1⟩) (hc2 : c < ι₂.nctors ⟨s, hs2⟩),
      HEq (ι₁.ctors ⟨s, hs1⟩ ⟨c, hc1⟩) (ι₂.ctors ⟨s, hs2⟩ ⟨c, hc2⟩))
    (hani : ∀ (a : Nat) (h1 : a < ι₁.nnested) (h2 : a < ι₂.nnested),
      ι₁.auxNindices ⟨a, h1⟩ = ι₂.auxNindices ⟨a, h2⟩)
    (hanc : ∀ (a : Nat) (h1 : a < ι₁.nnested) (h2 : a < ι₂.nnested),
      ι₁.auxNctors ⟨a, h1⟩ = ι₂.auxNctors ⟨a, h2⟩)
    (hac : ∀ (a c : Nat) (ha1 : a < ι₁.nnested) (ha2 : a < ι₂.nnested)
      (hc1 : c < ι₁.auxNctors ⟨a, ha1⟩) (hc2 : c < ι₂.auxNctors ⟨a, ha2⟩),
      HEq (ι₁.auxCtors ⟨a, ha1⟩ ⟨c, hc1⟩) (ι₂.auxCtors ⟨a, ha2⟩ ⟨c, hc2⟩)) :
    ι₁ = ι₂ := by
  cases ι₁ with | mk nl1 np1 ns1 nn1 ni1 nc1 ct1 ani1 anc1 act1 =>
  cases ι₂ with | mk nl2 np2 ns2 nn2 ni2 nc2 ct2 ani2 anc2 act2 =>
  dsimp only at *
  subst hnl hnp hns hnn
  have hni' : ni1 = ni2 := funext fun ⟨s, hs⟩ => hni s hs hs
  have hnc' : nc1 = nc2 := funext fun ⟨s, hs⟩ => hnc s hs hs
  have hani' : ani1 = ani2 := funext fun ⟨a, ha⟩ => hani a ha ha
  have hanc' : anc1 = anc2 := funext fun ⟨a, ha⟩ => hanc a ha ha
  subst hni' hnc' hani' hanc'
  congr 1
  · funext ⟨s, hs⟩ ⟨c, hcc⟩; exact eq_of_heq (hc s c hs hs hcc hcc)
  · funext ⟨a, ha⟩ ⟨c, hcc⟩; exact eq_of_heq (hac a c ha ha hcc hcc)

private theorem ctorSig_eq_of_fields {ns nn : Nat} {c₁ c₂ : CtorSig ns nn}
    (hf : c₁.nfields = c₂.nfields) (hr : c₁.nrecFields = c₂.nrecFields)
    (ha : ∀ (r : Nat) (h1 : r < c₁.nrecFields) (h2 : r < c₂.nrecFields),
      c₁.recursiveArity ⟨r, h1⟩ = c₂.recursiveArity ⟨r, h2⟩)
    (ht : ∀ (r : Nat) (h1 : r < c₁.nrecFields) (h2 : r < c₂.nrecFields),
      c₁.recursiveTarget ⟨r, h1⟩ = c₂.recursiveTarget ⟨r, h2⟩) :
    c₁ = c₂ := by
  cases c₁ with | mk f1 r1 a1 t1 =>
  cases c₂ with | mk f2 r2 a2 t2 =>
  dsimp only at *; subst hf hr
  congr 1
  · funext ⟨r, h⟩; exact ha r h h
  · funext ⟨r, h⟩; exact ht r h h

private theorem ctorSig_heq_of_fields {ns1 nn1 ns2 nn2 : Nat}
    {c₁ : CtorSig ns1 nn1} {c₂ : CtorSig ns2 nn2}
    (hns : ns1 = ns2) (hnn : nn1 = nn2)
    (hf : c₁.nfields = c₂.nfields) (hr : c₁.nrecFields = c₂.nrecFields)
    (ha : ∀ (r : Nat) (h1 : r < c₁.nrecFields) (h2 : r < c₂.nrecFields),
      c₁.recursiveArity ⟨r, h1⟩ = c₂.recursiveArity ⟨r, h2⟩)
    (ht : ∀ (r : Nat) (h1 : r < c₁.nrecFields) (h2 : r < c₂.nrecFields),
      HEq (c₁.recursiveTarget ⟨r, h1⟩) (c₂.recursiveTarget ⟨r, h2⟩)) :
    HEq c₁ c₂ := by
  subst hns hnn
  exact heq_of_eq (ctorSig_eq_of_fields hf hr ha fun r h1 h2 => eq_of_heq (ht r h1 h2))

private theorem sum_fin_inl_heq {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {x : Fin a₁} {y : Fin a₂} (hv : x.val = y.val) :
    HEq (Sum.inl x : Fin a₁ ⊕ Fin b₁) (Sum.inl y : Fin a₂ ⊕ Fin b₂) := by
  subst ha; subst hb; exact heq_of_eq (congrArg Sum.inl (Fin.ext hv))

theorem isNatShape_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : isNatShape kI = true) :
    ι = Nat.sig := by
  unfold isNatShape at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨hnl, hnp⟩, hinds⟩, hind0⟩, haux⟩, _⟩, hcsz⟩, ⟨hcs0sz, ⟨⟨⟨⟨hc0o, hc0r⟩, hc1o⟩, hc1r⟩, ⟨⟨hrft, hrftg⟩, _⟩⟩⟩⟩ := his
  have hnl' : ι.nlevels = 0 := hden.nlevelsEq.symm.trans hnl
  have hnp' : ι.nparams = 0 := by have := hden.params.size; omega
  have hns' : ι.nsorts = 1 := by have := hden.ctorsSize; omega
  have hnn' : ι.nnested = 0 := hden.auxSize.symm.trans haux
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some] at hcs0sz hc0o hc0r hc1o hc1r hrft hrftg
  have h0c0 : 0 < (kI.ctors[0]'h0c).size := by omega
  have h1c0 : 1 < (kI.ctors[0]'h0c).size := by omega
  simp only [Array.getElem?_eq_getElem h0c0, Option.getD_some] at hc0o hc0r
  simp only [Array.getElem?_eq_getElem h1c0, Option.getD_some] at hc1o hc1r hrft hrftg
  have h0rf : 0 < ((kI.ctors[0]'h0c)[1]'h1c0).recursive.size := by omega
  simp only [Array.getElem?_eq_getElem h0rf, Option.getD_some] at hrft hrftg
  apply indSig_eq_of_fields hnl' hnp' hns' hnn'
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hi := (hden.indices ⟨0, h1⟩).size; dsimp only at hi
    change ι.nindices ⟨0, h1⟩ = 0; omega
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hrow := hden.ctorsRow ⟨0, h1⟩; dsimp only at hrow
    change ι.nctors ⟨0, h1⟩ = 2; omega
  · intro s c hs1 hs2 hc1 hc2
    have hs0 : s = 0 := by omega
    subst hs0
    have hcd := hden.ctors ⟨0, hs1⟩ ⟨c, hc1⟩
    have hnf := hcd.ordinarySize; have hnr := hcd.recursiveSize
    dsimp only at hnf hnr
    match c, hc2 with
    | 0, _ =>
      apply ctorSig_heq_of_fields hns' hnn'
        (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields = 0; omega)
        (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nrecFields = 0; omega)
      · intro r hr1 _; omega
      · intro r hr1 _; omega
    | 1, _ =>
      have hrfD := hcd.recursive ⟨0, by omega⟩
      apply ctorSig_heq_of_fields hns' hnn'
        (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nfields = 0; omega)
        (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nrecFields = 1; omega)
      · intro r hr1 hr2
        have hr0 : r = 0 := by change r < 1 at hr2; omega
        subst hr0
        have ht := hrfD.tele.size; dsimp only at ht
        change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).recursiveArity ⟨0, hr1⟩ = 0; omega
      · intro r hr1 hr2
        have hr0 : r = 0 := by change r < 1 at hr2; omega
        subst hr0
        have htg := hrfD.targetEq; dsimp only at htg
        rw [hrftg] at htg
        cases htv : (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).recursiveTarget ⟨0, hr1⟩ with
        | inl sv =>
          have hsv : sv.val = 0 := by rw [htv] at htg; simp [IndSig.sortIdxToSum] at htg; omega
          exact sum_fin_inl_heq hns' hnn' hsv
        | inr av => rw [htv] at htg; simp [IndSig.sortIdxToSum] at htg
  · intro a h1 _; omega
  · intro a h1 _; omega
  · intro a _ h1 _; omega

theorem isBoolShape_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : isBoolShape kI = true) :
    ι = Bool.sig := by
  unfold isBoolShape at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨hnl, hnp⟩, hinds⟩, hind0⟩, haux⟩, _⟩, hcsz⟩, ⟨hcs0sz, ⟨⟨⟨hc0o, hc0r⟩, hc1o⟩, hc1r⟩⟩⟩ := his
  have hnl' : ι.nlevels = 0 := hden.nlevelsEq.symm.trans hnl
  have hnp' : ι.nparams = 0 := by have := hden.params.size; omega
  have hns' : ι.nsorts = 1 := by have := hden.ctorsSize; omega
  have hnn' : ι.nnested = 0 := hden.auxSize.symm.trans haux
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some] at hcs0sz hc0o hc0r hc1o hc1r
  have h0c0 : 0 < (kI.ctors[0]'h0c).size := by omega
  have h1c0 : 1 < (kI.ctors[0]'h0c).size := by omega
  simp only [Array.getElem?_eq_getElem h0c0, Option.getD_some] at hc0o hc0r
  simp only [Array.getElem?_eq_getElem h1c0, Option.getD_some] at hc1o hc1r
  apply indSig_eq_of_fields hnl' hnp' hns' hnn'
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hi := (hden.indices ⟨0, h1⟩).size; dsimp only at hi
    change ι.nindices ⟨0, h1⟩ = 0; omega
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hrow := hden.ctorsRow ⟨0, h1⟩; dsimp only at hrow
    change ι.nctors ⟨0, h1⟩ = 2; omega
  · intro s c hs1 hs2 hc1 hc2
    have hs0 : s = 0 := by omega
    subst hs0
    have hcd := hden.ctors ⟨0, hs1⟩ ⟨c, hc1⟩
    have hnf := hcd.ordinarySize; have hnr := hcd.recursiveSize
    dsimp only at hnf hnr
    match c, hc2 with
    | 0, _ =>
      apply ctorSig_heq_of_fields hns' hnn'
        (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields = 0; omega)
        (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nrecFields = 0; omega)
      · intro r hr1 _; omega
      · intro r hr1 _; omega
    | 1, _ =>
      apply ctorSig_heq_of_fields hns' hnn'
        (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nfields = 0; omega)
        (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nrecFields = 0; omega)
      · intro r hr1 _; omega
      · intro r hr1 _; omega
  · intro a h1 _; omega
  · intro a h1 _; omega
  · intro a _ h1 _; omega

theorem isCharShape_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : isCharShape kI = true) :
    ι = Char.sig ∧ I.level = .succ .zero := by
  unfold isCharShape at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨hnl, hnp⟩, hinds⟩, hind0⟩, hlv⟩, haux⟩, hcsz⟩, ⟨hcs0sz, ⟨hc0o, hc0r⟩⟩⟩ := his
  have hnl' : ι.nlevels = 0 := hden.nlevelsEq.symm.trans hnl
  have hnp' : ι.nparams = 0 := by have := hden.params.size; omega
  have hns' : ι.nsorts = 1 := by have := hden.ctorsSize; omega
  have hnn' : ι.nnested = 0 := hden.auxSize.symm.trans haux
  have hIlev : I.level = .succ .zero := by
    obtain ⟨rl, hrl, hrlEq⟩ := hden.level
    have hlv' : kLevelEq ι.nlevels kI.level (.succ .zero) = true := hnl' ▸ hlv
    have heq := kLevelEq_sound hlv' hrl (.succ .zero)
    exact hrlEq.symm.trans heq
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some] at hcs0sz hc0o hc0r
  have h0c0 : 0 < (kI.ctors[0]'h0c).size := by omega
  simp only [Array.getElem?_eq_getElem h0c0, Option.getD_some] at hc0o hc0r
  refine ⟨?_, hIlev⟩
  apply indSig_eq_of_fields hnl' hnp' hns' hnn'
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hi := (hden.indices ⟨0, h1⟩).size; dsimp only at hi
    change ι.nindices ⟨0, h1⟩ = 0; omega
  · intro s h1 _; have hs0 : s = 0 := by omega
    subst hs0
    have hrow := hden.ctorsRow ⟨0, h1⟩; dsimp only at hrow
    change ι.nctors ⟨0, h1⟩ = 1; omega
  · intro s c hs1 hs2 hc1 hc2
    have hs0 : s = 0 := by omega
    subst hs0
    have hc0 : c = 0 := by change c < 1 at hc2; omega
    subst hc0
    have hcd := hden.ctors ⟨0, hs1⟩ ⟨0, hc1⟩
    have hnf := hcd.ordinarySize; have hnr := hcd.recursiveSize
    dsimp only at hnf hnr
    apply ctorSig_heq_of_fields hns' hnn'
      (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields = 2; omega)
      (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nrecFields = 0; omega)
    · intro r hr1 _; omega
    · intro r hr1 _; omega
  · intro a h1 _; omega
  · intro a h1 _; omega
  · intro a _ h1 _; omega

private theorem tele_le {A : Nat → Type _} {m n : Nat} (t : Tele A m n) : m ≤ n := by
  induction t with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

private theorem tele_eq_nil {A : Nat → Type _} {n : Nat} (t : Tele A n n) : t = .nil := by
  cases t with
  | nil => rfl
  | snoc pre _ => have := tele_le pre; omega

theorem isListBlock_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : isListBlock kI = true) :
    ∃ hι : ι = List.sig, hι ▸ I = List.block := by
  unfold isListBlock at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨hnl, hps⟩, hinds⟩, hind0⟩, hlv⟩, haux⟩, hcsz⟩,
    ⟨hcs0sz, ⟨⟨⟨⟨⟨⟨⟨hc0o, hc0r⟩, hc0t⟩, hc1o⟩, ⟨hfdTy, hfdLv⟩⟩, hc1r⟩, ⟨⟨hrft, hrftg⟩, hrfi⟩⟩, hc1t⟩⟩⟩ := his
  have hpsEq := KExpr.eq_of_beqArr hps
  have hnl' : ι.nlevels = 1 := hden.nlevelsEq.symm.trans hnl
  have hnp' : ι.nparams = 1 := by have := hden.params.size; rw [hpsEq] at this; simp at this; omega
  have hns' : ι.nsorts = 1 := by have := hden.ctorsSize; omega
  have hnn' : ι.nnested = 0 := hden.auxSize.symm.trans haux
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some] at hcs0sz hc0o hc0r hc0t hc1o hfdTy hfdLv hc1r hrft hrftg hrfi hc1t
  have h0c0 : 0 < (kI.ctors[0]'h0c).size := by omega
  have h1c0 : 1 < (kI.ctors[0]'h0c).size := by omega
  simp only [Array.getElem?_eq_getElem h0c0, Option.getD_some] at hc0o hc0r hc0t
  simp only [Array.getElem?_eq_getElem h1c0, Option.getD_some] at hc1o hfdTy hfdLv hc1r hrft hrftg hrfi hc1t
  have h0fd : 0 < ((kI.ctors[0]'h0c)[1]'h1c0).ordinary.size := by omega
  have h0rf : 0 < ((kI.ctors[0]'h0c)[1]'h1c0).recursive.size := by omega
  simp only [Array.getElem?_eq_getElem h0fd, Option.getD_some] at hfdTy hfdLv
  simp only [Array.getElem?_eq_getElem h0rf, Option.getD_some] at hrft hrftg hrfi
  have hfdTyEq := KExpr.eq_of_beq hfdTy
  have hι : ι = List.sig := by
    apply indSig_eq_of_fields hnl' hnp' hns' hnn'
    · intro s h1 _; have hs0 : s = 0 := by omega
      subst hs0
      have hi := (hden.indices ⟨0, h1⟩).size; dsimp only at hi
      change ι.nindices ⟨0, h1⟩ = 0; omega
    · intro s h1 _; have hs0 : s = 0 := by omega
      subst hs0
      have hrow := hden.ctorsRow ⟨0, h1⟩; dsimp only at hrow
      change ι.nctors ⟨0, h1⟩ = 2; omega
    · intro s c hs1 hs2 hc1 hc2
      have hs0 : s = 0 := by omega
      subst hs0
      have hcd := hden.ctors ⟨0, hs1⟩ ⟨c, hc1⟩
      have hnf := hcd.ordinarySize; have hnr := hcd.recursiveSize
      dsimp only at hnf hnr
      match c, hc2 with
      | 0, _ =>
        apply ctorSig_heq_of_fields hns' hnn'
          (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nfields = 0; omega)
          (by change (ι.ctors ⟨0, hs1⟩ ⟨0, hc1⟩).nrecFields = 0; omega)
        · intro r hr1 _; omega
        · intro r hr1 _; omega
      | 1, _ =>
        have hrfD := hcd.recursive ⟨0, by omega⟩
        apply ctorSig_heq_of_fields hns' hnn'
          (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nfields = 1; omega)
          (by change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).nrecFields = 1; omega)
        · intro r hr1 hr2
          have hr0 : r = 0 := by change r < 1 at hr2; omega
          subst hr0
          have ht := hrfD.tele.size; dsimp only at ht
          change (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).recursiveArity ⟨0, hr1⟩ = 0; omega
        · intro r hr1 hr2
          have hr0 : r = 0 := by change r < 1 at hr2; omega
          subst hr0
          have htg := hrfD.targetEq; dsimp only at htg
          rw [hrftg] at htg
          cases htv : (ι.ctors ⟨0, hs1⟩ ⟨1, hc1⟩).recursiveTarget ⟨0, hr1⟩ with
          | inl sv =>
            have hsv : sv.val = 0 := by rw [htv] at htg; simp [IndSig.sortIdxToSum] at htg; omega
            exact sum_fin_inl_heq hns' hnn' hsv
          | inr av => rw [htv] at htg; simp [IndSig.sortIdxToSum] at htg
    · intro a h1 _; omega
    · intro a h1 _; omega
    · intro a _ h1 _; omega
  subst hι
  refine ⟨rfl, ?_⟩
  have hIparams : I.params = List.block.params := by
    cases hp : I.params with
    | snoc pre t =>
      cases pre with
      | nil =>
        have hp0 := hden.params.entries 0 (by simp)
        simp only [hpsEq, hp] at hp0
        cases hp0 with | sort hr =>
        cases hr with | succ hr0 =>
        cases hr0 with | param _ =>
        rfl
  have hIindices : I.indices = List.block.indices := by
    funext ⟨s, hs⟩
    match s, hs with
    | 0, _ =>
      cases hidx : I.indices ⟨0, by decide⟩ with
      | nil => rfl
      | snoc pre _ => cases pre
  have hIlevel : I.level = (List.block (ζ := ζ)).level := by
    obtain ⟨rl, hrl, hrlEq⟩ := hden.level
    exact hrlEq.symm.trans (kLevelEq_sound hlv hrl (.succ (.param (by decide))))
  cases I with | mk params indices level ctors auxSorts =>
  dsimp only at hIparams hIindices hIlevel ⊢
  subst hIparams hIindices hIlevel
  congr 1
  · funext s c
    match s, c with
    | ⟨0, hs0⟩, ⟨0, hc0⟩ =>
      cases ctors ⟨0, hs0⟩ ⟨0, hc0⟩ with | mk o r t =>
      simp only [List.nilDecl]
      congr 1 <;> (funext x; exact x.elim0)
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hcd := hden.ctors ⟨0, by decide⟩ ⟨1, by decide⟩
      have hfdD := hcd.ordinary ⟨0, by decide⟩
      have hfdType := hfdD.type; rw [hfdTyEq] at hfdType
      obtain ⟨rlf, hrlf, hrlfEq⟩ := hfdD.level
      have hflEq : ((ctors ⟨0, by decide⟩ ⟨1, by decide⟩).ordinary ⟨0, by decide⟩).level = .succ (.param 0) :=
        hrlfEq.symm.trans (kLevelEq_sound hfdLv hrlf (.succ (.param (by decide))))
      have hftEq : ((ctors ⟨0, by decide⟩ ⟨1, by decide⟩).ordinary ⟨0, by decide⟩).type =
          .var ⟨0, by decide⟩ :=
        hfdType.unique_of_noProj (by simp [KExpr.noProj]) (.bvar (idx := 0) (by decide))
      cases hct1 : ctors ⟨0, by decide⟩ ⟨1, by decide⟩ with | mk o r t =>
      simp only [hct1] at hftEq hflEq
      simp only [List.consDecl]
      congr 1
      · funext ⟨f, hf⟩
        match f, hf with
        | 0, _ =>
          cases ho : o ⟨0, by decide⟩ with | mk ty lv =>
          simp only [ho] at hftEq hflEq
          subst hftEq hflEq; rfl
      · funext ⟨rfIdx, hrfIdx⟩
        match rfIdx, hrfIdx with
        | 0, _ =>
          cases hr : r ⟨0, by decide⟩ with | mk tele idxs =>
          obtain rfl := tele_eq_nil tele
          congr 1; funext x; exact x.elim0
      · funext x; exact x.elim0
  · funext a; exact a.elim0

/-- Verified check that `(natPos, listPos, charPos, charOfNatPos, stringOfListPos, stringPos, stringSort)`
satisfy every obligation of `KStrAccel.Valid`. -/
def verifyStrAccel (fuel : Nat) (kE : KEnv) (ka : KAccel)
    (natPos listPos charPos charOfNatPos stringOfListPos stringPos stringSort : Nat) : Bool :=
  match kE[natPos]?, kE[listPos]?, kE[charPos]?, kE[charOfNatPos]?, kE[stringOfListPos]? with
  | some (.inductive kNat), some (.inductive kList), some (.inductive kChar),
    some (.def 0 _ _ _), some (.def 0 _ _ _) =>
    isNatShape kNat && isListBlock kList && isCharShape kChar &&
    checkKClosedType fuel kE ka 0 (.ind stringPos stringSort #[] #[] #[]) &&
    checkKTermType fuel kE ka 0 (.const charOfNatPos #[])
      (.forallE (.ind natPos 0 #[] #[] #[]) (.ind charPos 0 #[] #[] #[])) &&
    checkKTermType fuel kE ka 0 (.const stringOfListPos #[])
      (.forallE (.ind listPos 0 #[.zero] #[.ind charPos 0 #[] #[] #[]] #[])
        (.ind stringPos stringSort #[] #[] #[]))
  | _, _, _, _, _ => false

private theorem getDef0_of_getElem? {ζ : Sigs} {kE : KEnv} {E : Env ζ} {pos : Nat}
    {ty val : KExpr} {ht : Nat}
    (hkE : KEnv.Denotes kE E) (hget : kE[pos]? = some (.def 0 ty val ht)) :
    ∃ η : Head ζ (.const .def 0), ζ.lookup pos = some ⟨.const .def 0, η⟩ := by
  have hlt : pos < kE.size := by
    by_contra hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  have hent := hkE.entries pos hlt
  have heq : kE[pos]'hlt = .def 0 ty val ht := by
    have := Array.getElem?_eq_getElem hlt; rw [hget] at this; exact (Option.some.inj this).symm
  rw [heq] at hent
  cases hent with | @«def» _ _ _ _ η hlu _ _ => exact ⟨η, hlu⟩

theorem verifyStrAccel_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel : Nat}
    {natPos listPos charPos charOfNatPos stringOfListPos stringPos stringSort : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (h : verifyStrAccel fuel kE ka natPos listPos charPos charOfNatPos stringOfListPos stringPos stringSort = true) :
    KStrAccel.Valid E ⟨⟨natPos, listPos, charPos, charOfNatPos, stringOfListPos⟩,
      .ind stringPos stringSort #[] #[] #[]⟩ := by
  unfold verifyStrAccel at h
  cases hN : kE[natPos]? with
  | none => rw [hN] at h; cases h
  | some eN =>
    cases eN with
    | «inductive» kNat =>
      cases hL : kE[listPos]? with
      | none => rw [hN, hL] at h; cases h
      | some eL =>
        cases eL with
        | «inductive» kList =>
          cases hC : kE[charPos]? with
          | none => rw [hN, hL, hC] at h; cases h
          | some eC =>
            cases eC with
            | «inductive» kChar =>
              cases hON : kE[charOfNatPos]? with
              | none => rw [hN, hL, hC, hON] at h; cases h
              | some eON =>
                cases eON with
                | «def» nlON tyON valON htON =>
                  cases nlON with
                  | succ _ => rw [hN, hL, hC, hON] at h; cases h
                  | zero =>
                    cases hOL : kE[stringOfListPos]? with
                    | none => rw [hN, hL, hC, hON, hOL] at h; cases h
                    | some eOL =>
                      cases eOL with
                      | «def» nlOL tyOL valOL htOL =>
                        cases nlOL with
                        | succ _ => rw [hN, hL, hC, hON, hOL] at h; cases h
                        | zero =>
                          rw [hN, hL, hC, hON, hOL] at h
                          simp only [Bool.and_eq_true] at h
                          obtain ⟨⟨⟨⟨⟨hNatSh, hListSh⟩, hCharSh⟩, hStrTy⟩, hONTy⟩, hOLTy⟩ := h
                          obtain ⟨ιN, ηNat, hluN, hdenN⟩ := hkE.getInd hN
                          obtain rfl := isNatShape_sound hdenN hNatSh
                          obtain ⟨ιL, ηList, hluL, hdenL⟩ := hkE.getInd hL
                          obtain ⟨rfl, hListBlk⟩ := isListBlock_sound hdenL hListSh
                          obtain ⟨ιC, ηChar, hluC, hdenC⟩ := hkE.getInd hC
                          obtain ⟨rfl, hCharLv⟩ := isCharShape_sound hdenC hCharSh
                          obtain ⟨strTy, strLv, hStrDen, hStrSort⟩ := checkKClosedType_sound hE hkE hka hStrTy
                          obtain ⟨ηOfNat, hluON⟩ := getDef0_of_getElem? hkE hON
                          obtain ⟨ηOfList, hluOL⟩ := getDef0_of_getElem? hkE hOL
                          obtain ⟨onE, onT, _, hdonE, hdonT, _, hONHasTy⟩ := checkKTermType_sound hE hkE hka hONTy
                          have hlv0 : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] :=
                            funext fun j => j.elim0
                          have hdonE0 : KExpr.Denotes E 0 0 (.const charOfNatPos #[]) (.const ηOfNat ![]) := by
                            rw [← hlv0]; exact .const hluON rfl fun j => j.elim0
                          obtain rfl := hdonE.unique_of_noProj (by simp [KExpr.noProj]) hdonE0
                          have hdonT0 : KExpr.Denotes E 0 0
                              (.forallE (.ind natPos 0 #[] #[] #[]) (.ind charPos 0 #[] #[] #[]))
                              (.forallE (.nat ηNat) (.char ηChar)) := by
                            refine .forallE ?_ ?_
                            · rw [Expr.nat, ← hlv0]
                              exact .ind (s := 0) (by decide) hluN rfl (fun j => j.elim0) rfl (fun p => p.elim0) rfl (fun i => i.elim0)
                            · rw [Expr.char, ← hlv0]
                              exact .ind (s := 0) (by decide) hluC rfl (fun j => j.elim0) rfl (fun p => p.elim0) rfl (fun i => i.elim0)
                          obtain rfl := hdonT.unique_of_noProj (by simp [KExpr.noProj]) hdonT0
                          obtain ⟨olE, olT, _, hdolE, hdolT, _, hOLHasTy⟩ := checkKTermType_sound hE hkE hka hOLTy
                          have hdolE0 : KExpr.Denotes E 0 0 (.const stringOfListPos #[]) (.const ηOfList ![]) := by
                            rw [← hlv0]; exact .const hluOL rfl fun j => j.elim0
                          obtain rfl := hdolE.unique_of_noProj (by simp [KExpr.noProj]) hdolE0
                          have hStrWkDen : KExpr.Denotes E 0 1 (.ind stringPos stringSort #[] #[] #[]) strTy.wk := by
                            simpa [KExpr.lift, Expr.wkN] using KExpr.lift0_denotes (d := 1) hStrDen
                          have hdolT0 : KExpr.Denotes E 0 0
                              (.forallE (.ind listPos 0 #[.zero] #[.ind charPos 0 #[] #[] #[]] #[])
                                (.ind stringPos stringSort #[] #[] #[]))
                              (.forallE (.list ηList .zero (.char ηChar)) strTy.wk) := by
                            refine .forallE ?_ hStrWkDen
                            have hlv1 : (fun j : Fin 1 => (⟦(![RawLevel.zero] : Fin 1 → RawLevel 0) j⟧ : Level 0)) = ![Level.zero] := by
                              funext ⟨j, hj⟩; match j, hj with | 0, _ => rfl
                            rw [Expr.list, ← hlv1]
                            refine .ind (s := 0) (by decide) hluL rfl
                              (fun ⟨j, hj⟩ => match j, hj with | 0, _ => .zero)
                              rfl (fun ⟨p, hp⟩ => match p, hp with
                                | 0, _ => by
                                  rw [Expr.char, ← hlv0]
                                  exact .ind (s := 0) (by decide) hluC rfl (fun j => j.elim0) rfl (fun q => q.elim0) rfl (fun i => i.elim0))
                              rfl (fun i => i.elim0)
                          obtain rfl := hdolT.unique_of_noProj (by simp [KExpr.noProj]) hdolT0
                          exact .mk ηNat hluN ηList hluL hListBlk ηChar hluC hCharLv
                            ηOfNat hluON hONHasTy ηOfList hluOL strTy hStrDen strLv hStrSort hOLHasTy
                      | _ => rw [hN, hL, hC, hON, hOL] at h; cases h
                | _ => rw [hN, hL, hC, hON] at h; cases h
            | _ => rw [hN, hL, hC] at h; cases h
        | _ => rw [hN, hL] at h; cases h
    | _ => rw [hN] at h; cases h

/-! ### Part 3: Verified Binary `Nat` Operation Recognisers -/

abbrev kNatExpr (p : Nat) : KExpr := .ind p 0 #[] #[] #[]
abbrev kBoolExpr (b : Nat) : KExpr := .ind b 0 #[] #[] #[]
abbrev kZeroExpr (p : Nat) : KExpr := .ctor p 0 0 #[] #[] #[] #[]
abbrev kSuccExpr (p : Nat) (x : KExpr) : KExpr := .ctor p 0 1 #[] #[] #[] #[x]
abbrev kBoolLitExpr (b : Nat) (v : Bool) : KExpr := .ctor b 0 (if v then 1 else 0) #[] #[] #[] #[]
abbrev kOp1Expr (pos : Nat) (x : KExpr) : KExpr := .app (.const pos #[]) x
abbrev kOp2Expr (pos : Nat) (x y : KExpr) : KExpr := .app (.app (.const pos #[]) x) y

private theorem denotes_kNat {ζ : Sigs} {E : Env ζ} {k p : Nat} {ηNat : Head ζ (.inductive Nat.sig)}
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    KExpr.Denotes E 0 k (kNatExpr p) (Expr.nat ηNat) := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [Expr.nat, ← hlv]
  exact .ind (s := 0) (by decide) hlu rfl (fun j => j.elim0) rfl (fun q => q.elim0) rfl (fun i => i.elim0)

private theorem denotes_kBool {ζ : Sigs} {E : Env ζ} {k b : Nat} {ηBool : Head ζ (.inductive Bool.sig)}
    (hlu : ζ.lookup b = some ⟨.inductive Bool.sig, ηBool⟩) :
    KExpr.Denotes E 0 k (kBoolExpr b) (Expr.bool ηBool) := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [Expr.bool, ← hlv]
  exact .ind (s := 0) (by decide) hlu rfl (fun j => j.elim0) rfl (fun q => q.elim0) rfl (fun i => i.elim0)

private theorem denotes_kZero {ζ : Sigs} {E : Env ζ} {k p : Nat} {ηNat : Head ζ (.inductive Nat.sig)}
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    KExpr.Denotes E 0 k (kZeroExpr p) (Expr.zero ηNat) := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [Expr.zero, ← hlv]
  exact .ctor (s := 0) (c := 0) (by decide) (by decide) hlu rfl (fun j => j.elim0) rfl (fun q => q.elim0)
    rfl (fun f => f.elim0) rfl (fun r => r.elim0)

private theorem denotes_kSucc {ζ : Sigs} {E : Env ζ} {k p : Nat} {ηNat : Head ζ (.inductive Nat.sig)}
    {x : KExpr} {x' : Expr ζ 0 k}
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) (hx : KExpr.Denotes E 0 k x x') :
    KExpr.Denotes E 0 k (kSuccExpr p x) (Expr.succ ηNat x') := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [Expr.succ, ← hlv]
  exact .ctor (s := 0) (c := 1) (by decide) (by decide) hlu rfl (fun j => j.elim0) rfl (fun q => q.elim0)
    rfl (fun f => f.elim0) rfl (fun ⟨r, hr⟩ => match r, hr with | 0, _ => hx)

private theorem denotes_kBoolLit {ζ : Sigs} {E : Env ζ} {k b : Nat} {ηBool : Head ζ (.inductive Bool.sig)}
    (hlu : ζ.lookup b = some ⟨.inductive Bool.sig, ηBool⟩) (v : Bool) :
    KExpr.Denotes E 0 k (kBoolLitExpr b v) (Expr.boolLit ηBool v) := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  cases v
  · rw [Expr.boolLit, Expr.boolFalse, ← hlv]
    exact .ctor (s := 0) (c := 0) (by decide) (by decide) hlu rfl (fun j => j.elim0)
      rfl (fun q => q.elim0) rfl (fun f => f.elim0) rfl (fun r => r.elim0)
  · rw [Expr.boolLit, Expr.boolTrue, ← hlv]
    exact .ctor (s := 0) (c := 1) (by decide) (by decide) hlu rfl (fun j => j.elim0)
      rfl (fun q => q.elim0) rfl (fun f => f.elim0) rfl (fun r => r.elim0)

private theorem denotes_kOp1 {ζ : Sigs} {E : Env ζ} {k pos : Nat} {kd : ConstKind}
    {ηOp : Head ζ (.const kd 0)} {x : KExpr} {x' : Expr ζ 0 k}
    (hlu : ζ.lookup pos = some ⟨.const kd 0, ηOp⟩) (hx : KExpr.Denotes E 0 k x x') :
    KExpr.Denotes E 0 k (kOp1Expr pos x) (.app (.const ηOp ![]) x') := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [← hlv]
  exact .app (.const hlu rfl fun j => j.elim0) hx

private theorem denotes_kOp2 {ζ : Sigs} {E : Env ζ} {k pos : Nat} {kd : ConstKind}
    {ηOp : Head ζ (.const kd 0)} {x y : KExpr} {x' y' : Expr ζ 0 k}
    (hlu : ζ.lookup pos = some ⟨.const kd 0, ηOp⟩)
    (hx : KExpr.Denotes E 0 k x x') (hy : KExpr.Denotes E 0 k y y') :
    KExpr.Denotes E 0 k (kOp2Expr pos x y) (Expr.op₂ ηOp x' y') := by
  have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel 0) j⟧ : Level 0)) = ![] := funext fun j => j.elim0
  rw [Expr.op₂, ← hlv]
  exact .app (.app (.const hlu rfl fun j => j.elim0) hx) hy

private theorem kTele_denotes_nil_inv {ζ : Sigs} {Γ₀ : Ctx ζ 0 0 0} :
    Γ₀ = #t[] := by
  cases Γ₀; rfl

private theorem kTele_denotes_nat1_inv {ζ : Sigs} {E : Env ζ} {p : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {Γ₀ : Ctx ζ 0 0 1}
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (h : KTele.Denotes E 0 0 1 #[kNatExpr p] Γ₀) :
    Γ₀ = #t[Expr.nat ηNat] := by
  cases Γ₀ with | snoc pre t =>
  cases pre
  have h0 := h.entries 0 (by decide)
  have ht : t = Expr.nat ηNat := h0.unique_of_noProj (by simp [KExpr.noProj]) (denotes_kNat hlu)
  subst ht; rfl

private theorem kTele_denotes_nat2_inv {ζ : Sigs} {E : Env ζ} {p : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {Γ₀ : Ctx ζ 0 0 2}
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (h : KTele.Denotes E 0 0 2 #[kNatExpr p, kNatExpr p] Γ₀) :
    Γ₀ = #t[Expr.nat ηNat, Expr.nat ηNat] := by
  cases Γ₀ with | snoc pre t₁ =>
  cases pre with | snoc pre0 t₀ =>
  cases pre0
  have h0 := h.entries 0 (by decide)
  have h1 := h.entries 1 (by decide)
  have ht₀ : t₀ = Expr.nat ηNat := h0.unique_of_noProj (by simp [KExpr.noProj]) (denotes_kNat hlu)
  have ht₁ : t₁ = Expr.nat ηNat := h1.unique_of_noProj (by simp [KExpr.noProj]) (denotes_kNat hlu)
  subst ht₀ ht₁; rfl

private theorem checkSchema0_rule {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel : Nat}
    {lhs rhs ty : KExpr} {lhs' rhs' ty' : Expr ζ 0 0}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hnpL : lhs.noProj = true) (hnpR : rhs.noProj = true) (hnpT : ty.noProj = true)
    (hdl : KExpr.Denotes E 0 0 lhs lhs') (hdr : KExpr.Denotes E 0 0 rhs rhs') (hdt : KExpr.Denotes E 0 0 ty ty')
    (h : checkKSchema fuel kE ka ⟨#[], ty, lhs, rhs⟩ = true) :
    E[(#t[] : Ctx ζ 0 0 0)] ⊢ lhs' ≡ rhs' : ty' := by
  obtain ⟨Γ₀, l, r, t, _, hdl', hdr', hdt', hr⟩ := checkKSchema_sound hE hkE hka h
  obtain rfl := kTele_denotes_nil_inv (Γ₀ := Γ₀)
  obtain rfl := hdl'.unique_of_noProj hnpL hdl
  obtain rfl := hdr'.unique_of_noProj hnpR hdr
  obtain rfl := hdt'.unique_of_noProj hnpT hdt
  exact hr.defeq

private theorem checkSchema1_rule {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {lhs rhs ty : KExpr} {lhs' rhs' ty' : Expr ζ 0 1}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hnpL : lhs.noProj = true) (hnpR : rhs.noProj = true) (hnpT : ty.noProj = true)
    (hdl : KExpr.Denotes E 0 1 lhs lhs') (hdr : KExpr.Denotes E 0 1 rhs rhs') (hdt : KExpr.Denotes E 0 1 ty ty')
    (h : checkKSchema fuel kE ka ⟨#[kNatExpr p], ty, lhs, rhs⟩ = true) :
    Rule E #t[Expr.nat ηNat] lhs' rhs' ty' := by
  obtain ⟨Γ₀, l, r, t, hdΓ, hdl', hdr', hdt', hr⟩ := checkKSchema_sound hE hkE hka h
  obtain rfl := kTele_denotes_nat1_inv hlu hdΓ
  obtain rfl := hdl'.unique_of_noProj hnpL hdl
  obtain rfl := hdr'.unique_of_noProj hnpR hdr
  obtain rfl := hdt'.unique_of_noProj hnpT hdt
  exact hr

private theorem checkSchema2_rule {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {lhs rhs ty : KExpr} {lhs' rhs' ty' : Expr ζ 0 2}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hnpL : lhs.noProj = true) (hnpR : rhs.noProj = true) (hnpT : ty.noProj = true)
    (hdl : KExpr.Denotes E 0 2 lhs lhs') (hdr : KExpr.Denotes E 0 2 rhs rhs') (hdt : KExpr.Denotes E 0 2 ty ty')
    (h : checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], ty, lhs, rhs⟩ = true) :
    Rule E #t[Expr.nat ηNat, Expr.nat ηNat] lhs' rhs' ty' := by
  obtain ⟨Γ₀, l, r, t, hdΓ, hdl', hdr', hdt', hr⟩ := checkKSchema_sound hE hkE hka h
  obtain rfl := kTele_denotes_nat2_inv hlu hdΓ
  obtain rfl := hdl'.unique_of_noProj hnpL hdl
  obtain rfl := hdr'.unique_of_noProj hnpR hdr
  obtain rfl := hdt'.unique_of_noProj hnpT hdt
  exact hr

private theorem subst_empty {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n} :
    (fun i : Fin 0 => Expr.subst σ (![] i)) = ![] := funext fun i => i.elim0

private theorem wkFrom_empty {ζ : Sigs} {ℓ m : Nat} {k : Nat} :
    (fun i : Fin 0 => Expr.wkFrom k (![] i : Expr ζ ℓ m)) = ![] := funext fun i => i.elim0

private theorem funext_fin1 {α : Type _} (x : α) :
    (fun _ : Fin 1 => x) = ![x] :=
  funext fun ⟨i, hi⟩ => match i, hi with | 0, _ => rfl

private theorem wk_nat {ζ : Sigs} {ℓ m : Nat} {ηNat : Head ζ (.inductive Nat.sig)} :
    (Expr.nat ηNat : Expr ζ ℓ m).wk = Expr.nat ηNat := by
  simp [Expr.nat, Expr.wk, wkFrom_empty]

private theorem subst_nat {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηNat : Head ζ (.inductive Nat.sig)} :
    (Expr.nat ηNat : Expr ζ ℓ m).subst σ = Expr.nat ηNat := by
  dsimp only [Expr.nat, Expr.subst]
  simp only [subst_empty]

private theorem subst_bool {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηBool : Head ζ (.inductive Bool.sig)} :
    (Expr.bool ηBool : Expr ζ ℓ m).subst σ = Expr.bool ηBool := by
  dsimp only [Expr.bool, Expr.subst]
  simp only [subst_empty]

private theorem subst_zero {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηNat : Head ζ (.inductive Nat.sig)} :
    (Expr.zero ηNat : Expr ζ ℓ m).subst σ = Expr.zero ηNat := by
  dsimp only [Expr.zero, Expr.subst]
  simp only [subst_empty]

private theorem subst_succ {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηNat : Head ζ (.inductive Nat.sig)} (e : Expr ζ ℓ m) :
    (Expr.succ ηNat e).subst σ = Expr.succ ηNat (e.subst σ) := by
  dsimp only [Expr.succ, Expr.subst]
  simp only [subst_empty]
  congr 1
  funext ⟨i, hi⟩
  match i, hi with | 0, _ => rfl

private theorem subst_boolLit {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηBool : Head ζ (.inductive Bool.sig)} (b : Bool) :
    (Expr.boolLit ηBool b : Expr ζ ℓ m).subst σ = Expr.boolLit ηBool b := by
  cases b <;> (dsimp only [Expr.boolLit, Expr.boolFalse, Expr.boolTrue, Expr.subst]; simp only [subst_empty])

private theorem subst_op1 {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {kd : ConstKind} {ηOp : Head ζ (.const kd 0)} (e : Expr ζ ℓ m) :
    (Expr.app (.const ηOp ![]) e).subst σ = Expr.app (.const ηOp ![]) (e.subst σ) := rfl

private theorem subst_op2 {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {kd : ConstKind} {ηOp : Head ζ (.const kd 0)} (a b : Expr ζ ℓ m) :
    (Expr.op₂ ηOp a b).subst σ = Expr.op₂ ηOp (a.subst σ) (b.subst σ) := rfl

private theorem subst_natLit {ζ : Sigs} {ℓ m n : Nat} {σ : Fin m → Expr ζ ℓ n}
    {ηNat : Head ζ (.inductive Nat.sig)} (k : Nat) :
    (Expr.natLit ηNat k : Expr ζ ℓ m).subst σ = Expr.natLit ηNat k := by
  induction k with
  | zero => exact subst_zero
  | succ k ih => rw [Expr.natLit, subst_succ, ih]; rfl

private theorem rule1_inst {ζ : Sigs} {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {lhs rhs ty : Expr ζ 0 1} (hr : Rule E #t[Expr.nat ηNat] lhs rhs ty)
    {a₁ a₂ : Expr ζ 0 0} (ha : E[(#t[] : Ctx ζ 0 0 0)] ⊢ a₁ ≡ a₂ : Expr.nat ηNat) :
    E[(#t[] : Ctx ζ 0 0 0)] ⊢ lhs.subst ![a₁] ≡ rhs.subst ![a₂] : ty.subst ![a₁] := by
  refine hr.inst (σ₁ := ![a₁]) (σ₂ := ![a₂]) fun v => ?_
  match v with | ⟨0, _⟩ => simpa [Ctx.get, wk_nat, subst_nat, subst_empty] using ha

private theorem rule2_inst {ζ : Sigs} {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {lhs rhs ty : Expr ζ 0 2} (hr : Rule E #t[Expr.nat ηNat, Expr.nat ηNat] lhs rhs ty)
    {a₁ a₂ b₁ b₂ : Expr ζ 0 0}
    (ha : E[(#t[] : Ctx ζ 0 0 0)] ⊢ a₁ ≡ a₂ : Expr.nat ηNat)
    (hb : E[(#t[] : Ctx ζ 0 0 0)] ⊢ b₁ ≡ b₂ : Expr.nat ηNat) :
    E[(#t[] : Ctx ζ 0 0 0)] ⊢ lhs.subst ![a₁, b₁] ≡ rhs.subst ![a₂, b₂] : ty.subst ![a₁, b₁] := by
  refine hr.inst (σ₁ := ![a₁, b₁]) (σ₂ := ![a₂, b₂]) fun v => ?_
  match v with
  | ⟨0, _⟩ => simpa [Ctx.get, wk_nat, subst_nat, subst_empty] using ha
  | ⟨1, _⟩ => simpa [Ctx.get, wk_nat, subst_nat, subst_empty] using hb

/-! #### 1. `Nat.add` -/

def verifyNatAdd (fuel : Nat) (kE : KEnv) (ka : KAccel) (p pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp2Expr pos (.bvar 0) (kZeroExpr p), .bvar 0⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (kSuccExpr p (.bvar 0)), kSuccExpr p (kOp2Expr pos (.bvar 1) (.bvar 0))⟩
  | _ => false

theorem verifyNatAdd_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (h : verifyNatAdd fuel kE ka p pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ NatOpEq E ηNat ηOp Nat.add := by
  unfold verifyNatAdd at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨hBase, hStep⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rBase := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 0) (by decide)) (denotes_kZero hluN))
          (.bvar (idx := 0) (by decide)) (denotes_kNat hluN) hBase
        have rStep := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kSucc hluN (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide))))
          (denotes_kNat hluN) hStep
        refine ⟨ηOp, hluOp, NatOpEq.ofClosed fun a b => ?_⟩
        induction b with
        | zero =>
          simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
            rule1_inst rBase (Expr.natLit_typed ηNat a)
        | succ b ih =>
          have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat (b + 1)) ≡
              Expr.succ ηNat (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) : Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rStep (Expr.natLit_typed ηNat a) (Expr.natLit_typed ηNat b)
          exact h1.trans (Expr.succ_congr ih)
    | _ => rw [hpos] at h; cases h

/-! #### 2. `Nat.sub` (with `Nat.pred`) -/

def verifyNatSub (fuel : Nat) (kE : KEnv) (ka : KAccel) (p predPos pos : Nat) : Bool :=
  match kE[predPos]?, kE[pos]? with
  | some (.def 0 _ _ _), some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[], kNatExpr p, kOp1Expr predPos (kZeroExpr p), kZeroExpr p⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp1Expr predPos (kSuccExpr p (.bvar 0)), .bvar 0⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp1Expr predPos (.bvar 0), kOp1Expr predPos (.bvar 0)⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp2Expr pos (.bvar 0) (kZeroExpr p), .bvar 0⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (kSuccExpr p (.bvar 0)), kOp1Expr predPos (kOp2Expr pos (.bvar 1) (.bvar 0))⟩
  | _, _ => false

theorem verifyNatSub_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p predPos pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (h : verifyNatSub fuel kE ka p predPos pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ NatOpEq E ηNat ηOp Nat.sub := by
  unfold verifyNatSub at h
  cases hpr : kE[predPos]? with
  | none => rw [hpr] at h; cases h
  | some ePr =>
    cases ePr with
    | «def» nlPr tyPr valPr htPr =>
      cases nlPr with
      | succ _ => rw [hpr] at h; cases h
      | zero =>
        cases hpos : kE[pos]? with
        | none => rw [hpr, hpos] at h; cases h
        | some ent =>
          cases ent with
          | «def» nl ty val ht =>
            cases nl with
            | succ _ => rw [hpr, hpos] at h; cases h
            | zero =>
              rw [hpr, hpos] at h; simp only [Bool.and_eq_true] at h
              obtain ⟨⟨⟨⟨hPBase, hPStep⟩, hPCongr⟩, hBase⟩, hStep⟩ := h
              obtain ⟨ηPr, hluPr⟩ := getDef0_of_getElem? hkE hpr
              obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
              have rPBase := checkSchema0_rule hE hkE hka (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
                (denotes_kOp1 hluPr (denotes_kZero hluN)) (denotes_kZero hluN) (denotes_kNat hluN) hPBase
              have rPStep := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
                (denotes_kOp1 hluPr (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
                (.bvar (idx := 0) (by decide)) (denotes_kNat hluN) hPStep
              have rPCongr := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
                (denotes_kOp1 hluPr (.bvar (idx := 0) (by decide))) (denotes_kOp1 hluPr (.bvar (idx := 0) (by decide)))
                (denotes_kNat hluN) hPCongr
              have rBase := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
                (denotes_kOp2 hluOp (.bvar (idx := 0) (by decide)) (denotes_kZero hluN))
                (.bvar (idx := 0) (by decide)) (denotes_kNat hluN) hBase
              have rStep := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
                (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
                (denotes_kOp1 hluPr (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide))))
                (denotes_kNat hluN) hStep
              have hPredEval : ∀ (e : Expr ζ 0 0) (k : Nat),
                  E[(#t[] : Ctx ζ 0 0 0)] ⊢ e ≡ Expr.natLit ηNat k : Expr.nat ηNat →
                  E[(#t[] : Ctx ζ 0 0 0)] ⊢ .app (.const ηPr ![]) e ≡ Expr.natLit ηNat (Nat.pred k) : Expr.nat ηNat := by
                intro e k he
                have hc : E[(#t[] : Ctx ζ 0 0 0)] ⊢ .app (.const ηPr ![]) e ≡
                    .app (.const ηPr ![]) (Expr.natLit ηNat k) : Expr.nat ηNat := by
                  simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using rule1_inst rPCongr he
                cases k with
                | zero => exact hc.trans rPBase
                | succ k =>
                  have hs : E[(#t[] : Ctx ζ 0 0 0)] ⊢ .app (.const ηPr ![]) (Expr.natLit ηNat (k + 1)) ≡
                      Expr.natLit ηNat k : Expr.nat ηNat := by
                    simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
                      rule1_inst rPStep (Expr.natLit_typed ηNat k)
                  exact hc.trans hs
              refine ⟨ηOp, hluOp, NatOpEq.ofClosed fun a b => ?_⟩
              induction b with
              | zero =>
                simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
                  rule1_inst rBase (Expr.natLit_typed ηNat a)
              | succ b ih =>
                have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
                    Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat (b + 1)) ≡
                    .app (.const ηPr ![]) (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) : Expr.nat ηNat := by
                  simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
                    rule2_inst rStep (Expr.natLit_typed ηNat a) (Expr.natLit_typed ηNat b)
                exact h1.trans (hPredEval _ (a - b) ih)
          | _ => rw [hpr, hpos] at h; cases h
    | _ => rw [hpr] at h; cases h

/-! #### 3. `Nat.mul` -/

def verifyNatMul (fuel : Nat) (kE : KEnv) (ka : KAccel) (p addPos pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp2Expr pos (.bvar 0) (kZeroExpr p), kZeroExpr p⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (kSuccExpr p (.bvar 0)), kOp2Expr addPos (kOp2Expr pos (.bvar 1) (.bvar 0)) (.bvar 1)⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr addPos (.bvar 1) (.bvar 0), kOp2Expr addPos (.bvar 1) (.bvar 0)⟩
  | _ => false

theorem verifyNatMul_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p addPos pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kdAdd : ConstKind} {ηAdd : Head ζ (.const kdAdd 0)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluAdd : ζ.lookup addPos = some ⟨.const kdAdd 0, ηAdd⟩)
    (hAdd : NatOpEq E ηNat ηAdd Nat.add)
    (h : verifyNatMul fuel kE ka p addPos pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ NatOpEq E ηNat ηOp Nat.mul := by
  unfold verifyNatMul at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hBase, hStep⟩, hAddC⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rBase := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 0) (by decide)) (denotes_kZero hluN))
          (denotes_kZero hluN) (denotes_kNat hluN) hBase
        have rStep := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kOp2 hluAdd (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide))) (.bvar (idx := 1) (by decide)))
          (denotes_kNat hluN) hStep
        have rAddC := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluAdd (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kOp2 hluAdd (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kNat hluN) hAddC
        refine ⟨ηOp, hluOp, NatOpEq.ofClosed fun a b => ?_⟩
        induction b with
        | zero =>
          simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
            rule1_inst rBase (Expr.natLit_typed ηNat a)
        | succ b ih =>
          have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat (b + 1)) ≡
              Expr.op₂ ηAdd (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) (Expr.natLit ηNat a) :
              Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rStep (Expr.natLit_typed ηNat a) (Expr.natLit_typed ηNat b)
          have h2 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηAdd (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) (Expr.natLit ηNat a) ≡
              Expr.op₂ ηAdd (Expr.natLit ηNat (a * b)) (Expr.natLit ηNat a) : Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rAddC ih (Expr.natLit_typed ηNat a)
          exact h1.trans (h2.trans (hAdd #t[] (a * b) a))
    | _ => rw [hpos] at h; cases h

/-! #### 4. `Nat.pow` -/

def verifyNatPow (fuel : Nat) (kE : KEnv) (ka : KAccel) (p mulPos pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp2Expr pos (.bvar 0) (kZeroExpr p), kSuccExpr p (kZeroExpr p)⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (kSuccExpr p (.bvar 0)), kOp2Expr mulPos (kOp2Expr pos (.bvar 1) (.bvar 0)) (.bvar 1)⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr mulPos (.bvar 1) (.bvar 0), kOp2Expr mulPos (.bvar 1) (.bvar 0)⟩
  | _ => false

theorem verifyNatPow_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p mulPos pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kdMul : ConstKind} {ηMul : Head ζ (.const kdMul 0)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluMul : ζ.lookup mulPos = some ⟨.const kdMul 0, ηMul⟩)
    (hMul : NatOpEq E ηNat ηMul Nat.mul)
    (h : verifyNatPow fuel kE ka p mulPos pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ NatOpEq E ηNat ηOp Nat.pow := by
  unfold verifyNatPow at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hBase, hStep⟩, hMulC⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rBase := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 0) (by decide)) (denotes_kZero hluN))
          (denotes_kSucc hluN (denotes_kZero hluN)) (denotes_kNat hluN) hBase
        have rStep := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kOp2 hluMul (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide))) (.bvar (idx := 1) (by decide)))
          (denotes_kNat hluN) hStep
        have rMulC := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluMul (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kOp2 hluMul (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kNat hluN) hMulC
        refine ⟨ηOp, hluOp, NatOpEq.ofClosed fun a b => ?_⟩
        induction b with
        | zero =>
          simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
            rule1_inst rBase (Expr.natLit_typed ηNat a)
        | succ b ih =>
          have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat (b + 1)) ≡
              Expr.op₂ ηMul (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) (Expr.natLit ηNat a) :
              Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rStep (Expr.natLit_typed ηNat a) (Expr.natLit_typed ηNat b)
          have h2 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηMul (Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)) (Expr.natLit ηNat a) ≡
              Expr.op₂ ηMul (Expr.natLit ηNat (a ^ b)) (Expr.natLit ηNat a) : Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rMulC ih (Expr.natLit_typed ηNat a)
          exact h1.trans (h2.trans (hMul #t[] (a ^ b) a))
    | _ => rw [hpos] at h; cases h

/-! #### 5. `Nat.beq` -/

def verifyNatBeq (fuel : Nat) (kE : KEnv) (ka : KAccel) (p b pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[], kBoolExpr b, kOp2Expr pos (kZeroExpr p) (kZeroExpr p), kBoolLitExpr b true⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kBoolExpr b, kOp2Expr pos (kZeroExpr p) (kSuccExpr p (.bvar 0)), kBoolLitExpr b false⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kBoolExpr b, kOp2Expr pos (kSuccExpr p (.bvar 0)) (kZeroExpr p), kBoolLitExpr b false⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kBoolExpr b,
      kOp2Expr pos (kSuccExpr p (.bvar 1)) (kSuccExpr p (.bvar 0)), kOp2Expr pos (.bvar 1) (.bvar 0)⟩
  | _ => false

theorem verifyNatBeq_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p b pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {ηBool : Head ζ (.inductive Bool.sig)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluB : ζ.lookup b = some ⟨.inductive Bool.sig, ηBool⟩)
    (h : verifyNatBeq fuel kE ka p b pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ BoolOpEq E ηNat ηBool ηOp Nat.beq := by
  unfold verifyNatBeq at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hZZ, hZS⟩, hSZ⟩, hSS⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rZZ := checkSchema0_rule hE hkE hka (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kZero hluN) (denotes_kZero hluN))
          (denotes_kBoolLit hluB true) (denotes_kBool hluB) hZZ
        have rZS := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kZero hluN) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kBoolLit hluB false) (denotes_kBool hluB) hZS
        have rSZ := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kSucc hluN (.bvar (idx := 0) (by decide))) (denotes_kZero hluN))
          (denotes_kBoolLit hluB false) (denotes_kBool hluB) hSZ
        have rSS := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kSucc hluN (.bvar (idx := 1) (by decide))) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kBool hluB) hSS
        refine ⟨ηOp, hluOp, BoolOpEq.ofClosed fun x y => ?_⟩
        induction x generalizing y with
        | zero =>
          cases y with
          | zero => exact rZZ
          | succ y =>
            have : Nat.beq 0 (y + 1) = false := rfl
            rw [this]
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule1_inst rZS (Expr.natLit_typed ηNat y)
        | succ x ih =>
          cases y with
          | zero =>
            have : Nat.beq (x + 1) 0 = false := rfl
            rw [this]
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule1_inst rSZ (Expr.natLit_typed ηNat x)
          | succ y =>
            have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
                Expr.op₂ ηOp (Expr.natLit ηNat (x + 1)) (Expr.natLit ηNat (y + 1)) ≡
                Expr.op₂ ηOp (Expr.natLit ηNat x) (Expr.natLit ηNat y) : Expr.bool ηBool := by
              simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
                rule2_inst rSS (Expr.natLit_typed ηNat x) (Expr.natLit_typed ηNat y)
            exact h1.trans (ih y)
    | _ => rw [hpos] at h; cases h

/-! #### 6. `Nat.ble` -/

def verifyNatBle (fuel : Nat) (kE : KEnv) (ka : KAccel) (p b pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kBoolExpr b, kOp2Expr pos (kZeroExpr p) (.bvar 0), kBoolLitExpr b true⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kBoolExpr b, kOp2Expr pos (kSuccExpr p (.bvar 0)) (kZeroExpr p), kBoolLitExpr b false⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kBoolExpr b,
      kOp2Expr pos (kSuccExpr p (.bvar 1)) (kSuccExpr p (.bvar 0)), kOp2Expr pos (.bvar 1) (.bvar 0)⟩
  | _ => false

theorem verifyNatBle_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {fuel p b pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {ηBool : Head ζ (.inductive Bool.sig)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluB : ζ.lookup b = some ⟨.inductive Bool.sig, ηBool⟩)
    (h : verifyNatBle fuel kE ka p b pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ BoolOpEq E ηNat ηBool ηOp Nat.ble := by
  unfold verifyNatBle at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hZ, hSZ⟩, hSS⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rZ := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kZero hluN) (.bvar (idx := 0) (by decide)))
          (denotes_kBoolLit hluB true) (denotes_kBool hluB) hZ
        have rSZ := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kSucc hluN (.bvar (idx := 0) (by decide))) (denotes_kZero hluN))
          (denotes_kBoolLit hluB false) (denotes_kBool hluB) hSZ
        have rSS := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (denotes_kSucc hluN (.bvar (idx := 1) (by decide))) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kBool hluB) hSS
        refine ⟨ηOp, hluOp, BoolOpEq.ofClosed fun x y => ?_⟩
        induction x generalizing y with
        | zero =>
          have : Nat.ble 0 y = true := rfl
          rw [this]
          simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
            rule1_inst rZ (Expr.natLit_typed ηNat y)
        | succ x ih =>
          cases y with
          | zero =>
            have : Nat.ble (x + 1) 0 = false := rfl
            rw [this]
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule1_inst rSZ (Expr.natLit_typed ηNat x)
          | succ y =>
            have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
                Expr.op₂ ηOp (Expr.natLit ηNat (x + 1)) (Expr.natLit ηNat (y + 1)) ≡
                Expr.op₂ ηOp (Expr.natLit ηNat x) (Expr.natLit ηNat y) : Expr.bool ηBool := by
              simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
                rule2_inst rSS (Expr.natLit_typed ηNat x) (Expr.natLit_typed ηNat y)
            exact h1.trans (ih y)
    | _ => rw [hpos] at h; cases h

/-! #### 7. `Nat.shiftLeft` -/

def verifyNatShiftLeft (fuel : Nat) (kE : KEnv) (ka : KAccel) (p mulPos pos : Nat) : Bool :=
  match kE[pos]? with
  | some (.def 0 _ _ _) =>
    checkKSchema fuel kE ka ⟨#[kNatExpr p], kNatExpr p, kOp2Expr pos (.bvar 0) (kZeroExpr p), .bvar 0⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (kSuccExpr p (.bvar 0)),
      kOp2Expr pos (kOp2Expr mulPos (.natLit p 2) (.bvar 1)) (.bvar 0)⟩ &&
    checkKSchema fuel kE ka ⟨#[kNatExpr p, kNatExpr p], kNatExpr p,
      kOp2Expr pos (.bvar 1) (.bvar 0), kOp2Expr pos (.bvar 1) (.bvar 0)⟩
  | _ => false

theorem verifyNatShiftLeft_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {fuel p mulPos pos : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kdMul : ConstKind} {ηMul : Head ζ (.const kdMul 0)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (hluN : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluMul : ζ.lookup mulPos = some ⟨.const kdMul 0, ηMul⟩)
    (hMul : NatOpEq E ηNat ηMul Nat.mul)
    (h : verifyNatShiftLeft fuel kE ka p mulPos pos = true) :
    ∃ (ηOp : Head ζ (.const .def 0)),
      ζ.lookup pos = some ⟨.const .def 0, ηOp⟩ ∧ NatOpEq E ηNat ηOp Nat.shiftLeft := by
  unfold verifyNatShiftLeft at h
  cases hpos : kE[pos]? with
  | none => rw [hpos] at h; cases h
  | some ent =>
    cases ent with
    | «def» nl ty val ht =>
      cases nl with
      | succ _ => rw [hpos] at h; cases h
      | zero =>
        rw [hpos] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hBase, hStep⟩, hOpC⟩ := h
        obtain ⟨ηOp, hluOp⟩ := getDef0_of_getElem? hkE hpos
        have rBase := checkSchema1_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 0) (by decide)) (denotes_kZero hluN))
          (.bvar (idx := 0) (by decide)) (denotes_kNat hluN) hBase
        have rStep := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (denotes_kSucc hluN (.bvar (idx := 0) (by decide))))
          (denotes_kOp2 hluOp (denotes_kOp2 hluMul (.natLit hluN) (.bvar (idx := 1) (by decide))) (.bvar (idx := 0) (by decide)))
          (denotes_kNat hluN) hStep
        have rOpC := checkSchema2_rule hE hkE hka hluN (by simp [KExpr.noProj]) (by simp [KExpr.noProj]) (by simp [KExpr.noProj])
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kOp2 hluOp (.bvar (idx := 1) (by decide)) (.bvar (idx := 0) (by decide)))
          (denotes_kNat hluN) hOpC
        refine ⟨ηOp, hluOp, NatOpEq.ofClosed fun a b => ?_⟩
        induction b generalizing a with
        | zero =>
          simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
            rule1_inst rBase (Expr.natLit_typed ηNat a)
        | succ b ih =>
          have h1 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat (b + 1)) ≡
              Expr.op₂ ηOp (Expr.op₂ ηMul (Expr.natLit ηNat 2) (Expr.natLit ηNat a)) (Expr.natLit ηNat b) :
              Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rStep (Expr.natLit_typed ηNat a) (Expr.natLit_typed ηNat b)
          have h2 : E[(#t[] : Ctx ζ 0 0 0)] ⊢
              Expr.op₂ ηOp (Expr.op₂ ηMul (Expr.natLit ηNat 2) (Expr.natLit ηNat a)) (Expr.natLit ηNat b) ≡
              Expr.op₂ ηOp (Expr.natLit ηNat (2 * a)) (Expr.natLit ηNat b) : Expr.nat ηNat := by
            simpa [subst_op2, subst_op1, subst_nat, subst_bool, subst_zero, subst_succ, subst_boolLit, subst_natLit, Expr.subst_var, subst_empty, funext_fin1, Expr.natLit] using
              rule2_inst rOpC (hMul #t[] 2 a) (Expr.natLit_typed ηNat b)
          exact h1.trans (h2.trans (ih (2 * a)))
    | _ => rw [hpos] at h; cases h

end Metalean.Checker.Value
