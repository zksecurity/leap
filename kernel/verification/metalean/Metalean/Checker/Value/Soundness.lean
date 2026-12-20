/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.HeadType
import Metalean.Checker.Acceleration.LiteralTyping
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env
import Metalean.Typing.Quot
import Metalean.Typing.Structure
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Conversion
import Metalean.Metatheory.Unique

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Mutual fuel-indexed soundness invariant (internal, plain conjunction) -/

private def WhnfToNatPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (natPos : Nat)
    (v : Val) (res : Option Nat) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n} {ηNat : Head ζ (.inductive Nat.sig)} {num : Nat},
    res = some num →
    ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩ →
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
    ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ Expr.natLit ηNat num : T

private def FuelSound {ζ : Sigs} (kE : KEnv) (ka : KAccel) (E : Env ζ) (ℓ fuel : Nat) : Prop :=
  (∀ {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store},
    StoreInv E ℓ st → evalM kE ka ℓ fuel e ρ st = .ok (v, st') →
    EvalPost E ℓ e ρ v ∧ StoreInv E ℓ st') ∧
  (∀ {vf va vr : Val} {st st' : Store},
    StoreInv E ℓ st → applyM kE ka ℓ fuel vf va st = .ok (vr, st') →
    (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n},
      E[Γ] ⊢ ok → Val.Rep E Γ vf f → Val.Rep E Γ va a →
      ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T) ∧ StoreInv E ℓ st') ∧
  (∀ {ud : Bool} {vctx : VCtx} {v w : Val} {st st' : Store},
    StoreInv E ℓ st → whnfM kE ka ℓ fuel ud vctx v st = .ok (w, st') →
    WhnfPost E ℓ vctx v w ∧ StoreInv E ℓ st') ∧
  (∀ {vctx : VCtx} {natPos : Nat} {v : Val} {res : Option Nat} {st st' : Store},
    StoreInv E ℓ st → whnfToNatM kE ka ℓ fuel vctx natPos v st = .ok (res, st') →
    WhnfToNatPost E ℓ vctx natPos v res ∧ StoreInv E ℓ st') ∧
  (∀ {vctx : VCtx} {v vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferValM kE ka ℓ fuel vctx v st = .ok (vt, st') →
    InferValPost E ℓ vctx v vt ∧ StoreInv E ℓ st') ∧
  (∀ {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferOnlyM kE ka ℓ fuel vctx e ρ st = .ok (vt, st') →
    InferOnlyPost E ℓ vctx e ρ vt ∧ StoreInv E ℓ st') ∧
  (∀ {vctx : VCtx} {v₁ v₂ : Val} {res : Bool} {st st' : Store},
    StoreInv E ℓ st → convM kE ka ℓ fuel vctx v₁ v₂ st = (res, st') →
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ vctx v₁ v₂)) ∧
  (∀ {vctx : VCtx} {v : Val} {ke : KExpr} {st st' : Store},
    StoreInv E ℓ st → quoteM kE ka ℓ fuel vctx v st = .ok (ke, st') →
    (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n},
      E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
      ∃ r : Expr ζ ℓ n, KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T) ∧ StoreInv E ℓ st') ∧
  (∀ {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferM kE ka ℓ fuel vctx e ρ st = .ok (vt, st') →
    InferPost E ℓ vctx e ρ vt ∧ StoreInv E ℓ st')

private theorem FuelSound.eval_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : evalM kE ka ℓ fuel e ρ st = .ok (v, st')) : StoreInv E ℓ st' :=
  (ih.1 hst h).2

private theorem FuelSound.eval {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (he : KExpr.Denotes E ℓ₀ k e e')
    (hρ : EnvRep E Γ ρ ls σ) (h : evalM kE ka ℓ fuel e ρ st = .ok (v, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T :=
  (ih.1 hst h).1 hΓ he hρ

private theorem FuelSound.apply_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vf va vr : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : applyM kE ka ℓ fuel vf va st = .ok (vr, st')) : StoreInv E ℓ st' :=
  (ih.2.1 hst h).2

private theorem FuelSound.apply {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (h : applyM kE ka ℓ fuel vf va st = .ok (vr, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T :=
  (ih.2.1 hst h).1 hΓ hf ha

private theorem FuelSound.whnf_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {ud : Bool} {vctx : VCtx} {v w : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : whnfM kE ka ℓ fuel ud vctx v st = .ok (w, st')) : StoreInv E ℓ st' :=
  (ih.2.2.1 hst h).2

private theorem FuelSound.whnf {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {ud : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v w : Val}
    {e : Expr ζ ℓ n} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : whnfM kE ka ℓ fuel ud vctx v st = .ok (w, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (ih.2.2.1 hst h).1 hΓ hctx hv ht

private theorem FuelSound.whnfToNat_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {natPos : Nat} {v : Val} {res : Option Nat}
    {st st' : Store} (hst : StoreInv E ℓ st)
    (h : whnfToNatM kE ka ℓ fuel vctx natPos v st = .ok (res, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.1 hst h).2

private theorem FuelSound.whnfToNat {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {natPos num : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n}
    {ηNat : Head ζ (.inductive Nat.sig)} {st st' : Store}
    (hst : StoreInv E ℓ st) (hlu : ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : whnfToNatM kE ka ℓ fuel vctx natPos v st = .ok (some num, st')) :
    ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ Expr.natLit ηNat num : T :=
  (ih.2.2.2.1 hst h).1 rfl hlu hΓ hctx hv ht

private theorem FuelSound.inferVal_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {v vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferValM kE ka ℓ fuel vctx v st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.1 hst h).2

private theorem FuelSound.inferVal {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v vt : Val}
    {e : Expr ζ ℓ n} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : inferValM kE ka ℓ fuel vctx v st = .ok (vt, st')) :
    ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T :=
  let ⟨_, hT⟩ := ht; (ih.2.2.2.2.1 hst h).1 hΓ hctx hv hT

private theorem FuelSound.inferOnly_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferOnlyM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.1 hst h).2

private theorem FuelSound.inferOnly {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {e' : Expr ζ ℓ₀ k} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (h : inferOnlyM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) :
    ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  let ⟨_, hT⟩ := ht; (ih.2.2.2.2.2.1 hst h).1 hΓ hctx he hρ hT

private theorem FuelSound.conv_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : convM kE ka ℓ fuel vctx v₁ v₂ st = (res, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.2.1 hst h).1

private theorem FuelSound.conv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n}
    {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (h : convM kE ka ℓ fuel vctx v₁ v₂ st = (true, st')) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ :=
  (ih.2.2.2.2.2.2.1 hst h).2 rfl hΓ hctx hv₁ hv₂ ht₁ ht₂

private theorem FuelSound.quote_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {v : Val} {ke : KExpr} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : quoteM kE ka ℓ fuel vctx v st = .ok (ke, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.2.2.1 hst h).2

private theorem FuelSound.quote {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n}
    {v : Val} {e : Expr ζ ℓ n} {ke : KExpr} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : quoteM kE ka ℓ fuel vctx v st = .ok (ke, st')) :
    ∃ r : Expr ζ ℓ n, KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (ih.2.2.2.2.2.2.2.1 hst h).1 hΓ hctx hv ht

private theorem FuelSound.infer_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.2.2.2 hst h).2

private theorem FuelSound.infer {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hℓ : ℓ₀ = ℓ) (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j)
    (h : inferM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) :
    ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  (ih.2.2.2.2.2.2.2.2 hst h).1 hΓ hctx hρ hσ hℓ hls hsurj

private theorem FuelSound.eval_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (evalM kE ka ℓ fuel e ρ) := ⟨fun _ _ _ hi h => ih.eval_inv hi h⟩

private theorem FuelSound.apply_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vf va : Val) :
    StorePres (StoreInv E ℓ) (applyM kE ka ℓ fuel vf va) := ⟨fun _ _ _ hi h => ih.apply_inv hi h⟩

private theorem FuelSound.whnf_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (ud : Bool) (vctx : VCtx) (v : Val) :
    StorePres (StoreInv E ℓ) (whnfM kE ka ℓ fuel ud vctx v) := ⟨fun _ _ _ hi h => ih.whnf_inv hi h⟩

private theorem FuelSound.whnfToNat_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (natPos : Nat) (v : Val) :
    StorePres (StoreInv E ℓ) (whnfToNatM kE ka ℓ fuel vctx natPos v) := ⟨fun _ _ _ hi h => ih.whnfToNat_inv hi h⟩

private theorem FuelSound.inferVal_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (v : Val) :
    StorePres (StoreInv E ℓ) (inferValM kE ka ℓ fuel vctx v) := ⟨fun _ _ _ hi h => ih.inferVal_inv hi h⟩

private theorem FuelSound.inferOnly_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (inferOnlyM kE ka ℓ fuel vctx e ρ) := ⟨fun _ _ _ hi h => ih.inferOnly_inv hi h⟩

private theorem FuelSound.conv_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (v₁ v₂ : Val) :
    ConvPres (StoreInv E ℓ) (convM kE ka ℓ fuel vctx v₁ v₂) := ⟨fun _ _ _ hi h => ih.conv_inv hi h⟩

private theorem FuelSound.quote_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (v : Val) :
    StorePres (StoreInv E ℓ) (quoteM kE ka ℓ fuel vctx v) := ⟨fun _ _ _ hi h => ih.quote_inv hi h⟩

private theorem FuelSound.infer_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (inferM kE ka ℓ fuel vctx e ρ) := ⟨fun _ _ _ hi h => ih.infer_inv hi h⟩

/-- Compositional tactic solving `StorePres` / `ConvPres` goals built from `StoreM` combinators,
pure `if`/`match`, and supplied leaf preservation rules. -/
local macro "store_pres_core" extra:tactic : tactic => `(tactic| (
  repeat' (
    first
    | assumption
    | exact StorePres.pure _
    | exact StorePres.pure_val _
    | exact StorePres.fail
    | exact StorePres.error _
    | exact StorePres.guard _
    | exact StorePres.guardOpt _
    | exact StorePres.ofOption _
    | exact ConvPres.pure _
    | exact ConvPres.pure_hitFuel _ _
    | exact ConvPres.pure_hitFuel_true _
    | $extra:tactic
    | apply StorePres.bind
    | apply StorePres.guardConv
    | apply StorePres.mapMStore
    | apply StorePres.foldlMStore
    | apply StorePres.foldrSpineMStore
    | apply StorePres.checkTeleStore
    | apply StorePres.matchStore
    | apply StorePres.matchStorePure
    | apply StorePres.matchStoreNone
    | apply StorePres.matchConv
    | apply StorePres.matchConvProjPure
    | apply StorePres.matchConvProj
    | apply StorePres.ite
    | apply ConvPres.all2ArrStore
    | apply ConvPres.all2ListStore
    | apply ConvPres.matchStore
    | apply ConvPres.matchStoreNone
    | apply ConvPres.matchConv
    | apply ConvPres.matchConvProjFalse
    | apply ConvPres.matchConvProj
    | apply ConvPres.ite
    | intro _
    | split
    | dsimp only)))

local macro "store_pres" ih:ident : tactic => `(tactic|
  store_pres_core (first
    | exact ($ih).eval_pres _ _
    | exact ($ih).apply_pres _ _
    | exact ($ih).whnf_pres _ _ _
    | exact ($ih).whnfToNat_pres _ _ _
    | exact ($ih).inferVal_pres _ _
    | exact ($ih).inferOnly_pres _ _ _
    | exact ($ih).conv_pres _ _ _
    | exact ($ih).quote_pres _ _
    | exact ($ih).infer_pres _ _ _))

/-! ### Reusable Soundness Helpers -/

private theorem VCtxRep.push_conv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {vctx : VCtx} {vd : Val} {D D' : Expr ζ ℓ n}
    (hctx : VCtxRep E Γ vctx) (hd : Val.Rep E Γ vd D') (hDD' : E[Γ] ⊢ D ≡ D' typ) :
    VCtxRep E (Γ.snoc D) (vctx.push vd) := by
  obtain ⟨hsz, hget⟩ := hctx
  have hsnoc : Γ.snoc D = Γ ++ Ctx.snoc .nil D := rfl
  refine ⟨by simp [VCtx.push, hsz], fun lvl hlt => ?_⟩
  by_cases hlt' : lvl < n
  · obtain ⟨T, hrep, hteq⟩ := hget lvl hlt'
    refine ⟨Expr.wkLE (Nat.le_succ n) T, ?_, ?_⟩
    · have hidx : (vctx.push vd).tys[lvl]'(by simp [VCtx.push, hsz]; omega) =
          vctx.tys[lvl]'(hsz.symm ▸ hlt') := Array.getElem_push_lt (by omega)
      rw [hidx, hsnoc]
      exact Val.Rep.wkLE (Nat.le_succ n) (.snoc .nil D) hrep
    · rw [hsnoc]
      have hcg : (Γ ++ Ctx.snoc .nil D).get ⟨lvl, hlt⟩ = Expr.wkLE (Nat.le_succ n) (Γ.get ⟨lvl, hlt'⟩) :=
        Ctx.get_append_wkLE (Γ := Γ) (Nat.le_succ n) (.snoc .nil D) ⟨lvl, hlt'⟩
      rw [hcg]
      exact TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D) hteq
  · have hlvleq : lvl = n := by omega
    subst hlvleq
    refine ⟨Expr.wkLE (Nat.le_succ lvl) D', ?_, ?_⟩
    · have hidx : (vctx.push vd).tys[lvl]'(by simp [VCtx.push, hsz]) = vd := by
        simpa [VCtx.push, hsz] using Array.getElem_push_eq (xs := vctx.tys) (x := vd)
      rw [hidx, hsnoc]
      exact Val.Rep.wkLE (Nat.le_succ lvl) (.snoc .nil D) hd
    · have hcg : (Γ.snoc D).get ⟨lvl, hlt⟩ = Expr.wkLE (Nat.le_succ lvl) D := by
        change (Γ.snoc D).get (Fin.last lvl) = _
        rw [Ctx.get_last]
        simp only [Expr.wk, Expr.wkFrom, Expr.wkLE]
        congr 1; funext v; exact Fin.ext (by simp [Ren.wkFrom, v.isLt])
      rw [hcg, hsnoc]
      exact TypeEq.wkLE (Nat.le_succ lvl) (.snoc .nil D) hDD'

private theorem typeEq_sort_right {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hB : E[Γ] ⊢ B : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.right hB).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_sort_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hA : E[Γ] ⊢ A : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.left hA).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_inst_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} {C B : Expr ζ ℓ (n + 1)} {a : Expr ζ ℓ n}
    (hCB : E[Γ.snoc A] ⊢ C ≡ B typ) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ C.inst a ≡ B.inst a typ := by
  induction hCB using Relation.TransGen.trans_induction_on with
  | single h => obtain ⟨u, hu⟩ := h; exact .ofDefEq (hu.inst_congr₂ ha)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem applySpine_head_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {h : Expr ζ ℓ n} {sp : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ applySpine h sp : T) : ∃ Th, E[Γ] ⊢ h : Th := by
  induction sp generalizing T with
  | nil => exact ⟨T, ht⟩
  | cons a sp ih =>
    have ⟨_, _, hf, _, _⟩ := Defeq.app_inv ht
    exact ih hf

private theorem apps_congr_defeq {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ t : Expr ζ ℓ n} {as₁ as₂ : Fin m → Expr ζ ℓ n}
    (hf : ∀ {T}, E[Γ] ⊢ f₁ : T → E[Γ] ⊢ f₁ ≡ f₂ : T)
    (ha : ∀ (i : Fin m) {T}, E[Γ] ⊢ as₁ i : T → E[Γ] ⊢ as₁ i ≡ as₂ i : T)
    (ht : E[Γ] ⊢ f₁.apps as₁ : t) :
    E[Γ] ⊢ f₁.apps as₁ ≡ f₂.apps as₂ : t := by
  induction m generalizing t with
  | zero => exact hf ht
  | succ m ih =>
    rw [Expr.apps_last] at ht
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ih (fun i {_} h => ha i.castSucc h) hft
    have ha' := ha (Fin.last m) hat
    exact hres.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))

private theorem eval_array_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {ks : Array KExpr} {es : Fin m → Expr ζ ℓ₀ k} {vs : Array Val} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hsz : ks.size = m)
    (hden : ∀ i : Fin m, KExpr.Denotes E ℓ₀ k (ks[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hρ : EnvRep E Γ ρ ls σ)
    (hmap : mapMStore (evalM kE ka ℓ fuel · ρ) ks st = .ok (vs, st')) :
    vs.size = m ∧ StoreInv E ℓ st' ∧
      ∃ rs : Fin m → Expr ζ ℓ n,
        (∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(by have := (mapMStore_eq_some hst (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmap).2.1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T,
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ rs i : T := by
  obtain ⟨hst', hvsz, hget⟩ := mapMStore_eq_some hst (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmap
  have hsz' : vs.size = m := hvsz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (vs[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun i => by
    obtain ⟨s₁, _, hs₁, _, hev⟩ := hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt)
    exact ih.eval hs₁ hΓ (hden i) hρ hev
  choose rs hrs hdef using hall
  exact ⟨hsz', hst', rs, hrs, hdef⟩

private theorem foldrSpineM_apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {vsp : List Val} {sp' : List (Expr ζ ℓ n)} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hfold : foldrSpineMStore (applyM kE ka ℓ fuel) v₀ vsp st = .ok (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ applySpine e₀ sp' : T → E[Γ] ⊢ applySpine e₀ sp' ≡ r : T := by
  induction vsp generalizing sp' vr st' with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore] at hfold
      obtain ⟨rfl, rfl⟩ := hfold
      exact ⟨hst, e₀, hv₀, fun _ ht => ht⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold foldrSpineMStore at hfold
      cases hf : foldrSpineMStore (applyM kE ka ℓ fuel) v₀ vsp st with
      | error _ => rw [hf] at hfold; cases hfold
      | «ok» p =>
        rw [hf] at hfold
        obtain ⟨hst₁, rmid, hrmid, hdefmid⟩ := ihsp hlen
          (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hf
        have hva : Val.Rep E Γ va a := hsp 0 (Nat.zero_lt_succ _)
        have hst' := ih.apply_inv hst₁ hfold
        obtain ⟨r, hr, hdefr⟩ := ih.apply hst₁ hΓ hrmid hva hfold
        refine ⟨hst', r, hr, fun T ht => ?_⟩
        simp only [applySpine_cons] at ht ⊢
        have h1 : E[Γ] ⊢ .app (applySpine e₀ sp') a ≡ .app rmid a : T :=
          (Frame.app a).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
        exact h1.trans (hdefr T h1.right)

private theorem array_foldlM_apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {xs : Array Val} {es : Fin m → Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hsz : xs.size = m)
    (hxs : ∀ i : Fin m, Val.Rep E Γ (xs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hfold : foldlMStore (applyM kE ka ℓ fuel) v₀ xs st = .ok (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ e₀.apps es : T → E[Γ] ⊢ e₀.apps es ≡ r : T := by
  obtain ⟨hst', steps, sts, h0, _, hlast, _, hsts, hstep⟩ :=
    foldlMStore_eq_some hst (fun _ _ _ _ _ h1 h => ih.apply_inv h1 h) hfold
  suffices hgo : ∀ (k : Nat) (hk : k ≤ m),
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (steps ⟨k, by omega⟩) r ∧
        ∀ T, E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) : T →
          E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) ≡ r : T by
    obtain ⟨r, hr, hdef⟩ := hgo m (Nat.le_refl m)
    have hfin : (⟨m, by omega⟩ : Fin (xs.size + 1)) = Fin.last xs.size := Fin.ext (by simp [hsz])
    rw [hfin, hlast] at hr
    refine ⟨hst', r, hr, fun T ht => ?_⟩
    simpa [Fin.eta] using hdef T (by simpa [Fin.eta] using ht)
  intro k
  induction k with
  | zero =>
    intro _
    have hfin : (⟨0, by omega⟩ : Fin (xs.size + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext rfl
    rw [hfin, h0]
    exact ⟨e₀, hv₀, fun _ ht => by simpa [Expr.apps] using ht⟩
  | succ k ihk =>
    intro hk
    obtain ⟨rmid, hrmid, hdefmid⟩ := ihk (by omega)
    have hst_k := hstep ⟨k, by omega⟩
    have hcast : (⟨k, by omega⟩ : Fin xs.size).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
    have hsucc : (⟨k, by omega⟩ : Fin xs.size).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
    rw [hcast, hsucc] at hst_k
    obtain ⟨r, hr, hdefr⟩ := ih.apply (hsts ⟨k, by omega⟩) hΓ hrmid (hxs ⟨k, by omega⟩) hst_k
    refine ⟨r, hr, fun T ht => ?_⟩
    rw [Expr.apps_last] at ht ⊢
    have h1 : E[Γ] ⊢ .app (e₀.apps fun i : Fin k => es ⟨i.val, by omega⟩) (es ⟨k, by omega⟩) ≡
        .app rmid (es ⟨k, by omega⟩) : T :=
      (Frame.app (es ⟨k, by omega⟩)).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
    exact h1.trans (hdefr T h1.right)

private theorem convProofIrrelM_pres {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ℓ : Nat}
    {inferValFn whnfFn : Val → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    (hinf : ∀ v, StorePres (StoreInv E ℓ) (inferValFn v))
    (hwhnf : ∀ v, StorePres (StoreInv E ℓ) (whnfFn v))
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (w₁ w₂ : Val) :
    ∀ (r : Option Bool) (st st' : Store), StoreInv E ℓ st →
      convProofIrrelM kE ℓ inferValFn whnfFn convFn w₁ w₂ st = (r, st') → StoreInv E ℓ st' := by
  intro r st st' hst h
  unfold convProofIrrelM at h
  split at h
  · cases h; exact hst
  cases h1 : inferValFn w₁ st with
  | error _ => rw [h1] at h; cases h; exact hst
  | «ok» p1 =>
    rw [h1] at h; dsimp only at h
    have hs1 := (hinf w₁).pres p1.1 st p1.2 hst h1
    cases h2 : inferValFn p1.1 p1.2 with
    | error _ => rw [h2] at h; cases h; exact hs1
    | «ok» p2 =>
      rw [h2] at h; dsimp only at h
      have hs2 := (hinf p1.1).pres p2.1 p1.2 p2.2 hs1 h2
      cases h3 : whnfFn p2.1 p2.2 with
      | error _ => rw [h3] at h; cases h; exact hs2
      | «ok» p3 =>
        rcases p3 with ⟨v3, s3⟩
        rw [h3] at h
        have hs3 := (hwhnf p2.1).pres v3 p2.2 s3 hs2 h3
        cases v3 with
        | sort u₁ =>
          dsimp only at h
          by_cases hu : kLevelEq ℓ u₁ .zero = true
          · simp only [hu, ↓reduceIte] at h
            cases h4 : inferValFn w₂ s3 with
            | error _ => rw [h4] at h; cases h; exact hs3
            | «ok» p4 =>
              rw [h4] at h; dsimp only at h
              cases hc : convFn p1.1 p4.1 p4.2 with
              | mk eqOk st5 =>
                rw [hc] at h; cases h
                exact (hconv p1.1 p4.1).pres eqOk p4.2 st5 ((hinf w₂).pres p4.1 s3 p4.2 hs3 h4) hc
          · simp only [hu] at h; cases h; exact hs3
        | _ => cases h; exact hs3

private theorem convHeadEqM_pres {Inv : Store → Prop} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres Inv (convFn v₁ v₂))
    (w₁ w₂ : Val) : ConvPres Inv (convHeadEqM ℓ convFn w₁ w₂) := by
  have hall : ∀ xs ys, ConvPres Inv (all2ArrStore convFn xs ys) := fun _ _ => ConvPres.all2ArrStore hconv
  unfold convHeadEqM convHeadOnlyM
  cases w₁ <;> cases w₂ <;> try exact ConvPres.pure false
  rename_i h₁ sp₁ h₂ sp₂
  refine ConvPres.matchConv ?_ (ConvPres.all2ListStore hconv) (ConvPres.pure false)
  refine ⟨fun b st st' hst h => ?_⟩
  cases h₁ <;> cases h₂ <;> dsimp only at h
  all_goals repeat' (split at h)
  all_goals
    first
    | (cases h; repeat' first
        | assumption
        | apply (hall _ _).pres _ _ _ _ rfl)
    | (apply (hconv _ _).pres b _ st' _ h
       repeat' first | assumption | apply (hall _ _).pres _ _ _ _ rfl)

private theorem chargeWhnfProbe_inv {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {st st' : Store} (hst : StoreInv E ℓ st)
    (h : chargeWhnfProbe st = some st') : StoreInv E ℓ st' := by
  unfold chargeWhnfProbe at h
  cases hpl : st.probeLeft with
  | none => rw [hpl] at h; cases h; exact hst
  | some n =>
    cases n with
    | zero => rw [hpl] at h; cases h
    | succ m => rw [hpl] at h; cases h; exact hst

private theorem runSameHeadProbeOuter_pres {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂)) :
    ∀ (as bs : List Val) (decided : Bool),
      ConvPres (StoreInv E ℓ) (runSameHeadProbeOuter convFn as bs decided)
  | [], [], decided => ⟨fun _ _ _ hst h => by unfold runSameHeadProbeOuter at h; cases h; exact hst⟩
  | [], _ :: _, decided => ⟨fun _ _ _ hst h => by unfold runSameHeadProbeOuter at h; cases h; exact hst⟩
  | _ :: _, [], decided => ⟨fun _ _ _ hst h => by unfold runSameHeadProbeOuter at h; cases h; exact hst⟩
  | a :: as, b :: bs, decided => ⟨fun res st st' hst h => by
      unfold runSameHeadProbeOuter at h
      split at h
      · exact (runSameHeadProbeOuter_pres hconv as bs decided).pres res st st' hst h
      · cases hc : convFn a b { st with hitFuel := false, probeLeft := some sameHeadProbeBudget } with
        | mk argOk st1 =>
          rw [hc] at h; dsimp only at h
          have hs1 := (hconv a b).pres argOk { st with hitFuel := false, probeLeft := some sameHeadProbeBudget } st1 hst hc
          cases argOk with
          | true =>
            simp only [↓reduceIte] at h
            exact (runSameHeadProbeOuter_pres hconv as bs decided).pres res st1 st' hs1 h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · exact (runSameHeadProbeOuter_pres hconv as bs false).pres res st1 st' hs1 h
            · cases h; exact hs1⟩

private theorem runSameHeadProbeOuter_false
    {convFn : Val → Val → Store → Bool × Store} :
    ∀ (as bs : List Val) {b : Bool} {st st' : Store},
      runSameHeadProbeOuter convFn as bs false st = (b, st') → b = false
  | [], [], _, _, _, h => by unfold runSameHeadProbeOuter at h; cases h; rfl
  | [], _ :: _, _, _, _, h => by unfold runSameHeadProbeOuter at h; cases h; rfl
  | _ :: _, [], _, _, _, h => by unfold runSameHeadProbeOuter at h; cases h; rfl
  | a :: as, b :: bs, _, st, _, h => by
      unfold runSameHeadProbeOuter at h
      split at h
      · exact runSameHeadProbeOuter_false as bs h
      · cases hc : convFn a b { st with hitFuel := false, probeLeft := some sameHeadProbeBudget } with
        | mk argOk st1 =>
          rw [hc] at h; dsimp only at h
          cases argOk with
          | true =>
            simp only [↓reduceIte] at h
            exact runSameHeadProbeOuter_false as bs h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · exact runSameHeadProbeOuter_false as bs h
            · cases h; rfl

private theorem runSameHeadProbeOuter_eq_true {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂)) :
    ∀ {as bs : List Val} {st st' : Store},
      StoreInv E ℓ st →
      runSameHeadProbeOuter convFn as bs true st = (true, st') →
      as.length = bs.length ∧
      ∀ i (ha : i < as.length) (hb : i < bs.length),
        as[i] = bs[i] ∨ ∃ s0 s1, StoreInv E ℓ s0 ∧ convFn as[i] bs[i] s0 = (true, s1)
  | [], [], _, _, _, _ => ⟨rfl, fun _ ha _ => absurd ha (by simp)⟩
  | [], _ :: _, _, _, _, h => by unfold runSameHeadProbeOuter at h; cases h
  | _ :: _, [], _, _, _, h => by unfold runSameHeadProbeOuter at h; cases h
  | a :: as, b :: bs, st, st', hst, h => by
      unfold runSameHeadProbeOuter at h
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte] at h
        have habEq : a = b := Val.eq_of_beq hab
        obtain ⟨hlen, hrest⟩ := runSameHeadProbeOuter_eq_true hconv hst h
        refine ⟨by simp [hlen], fun i ha hb => ?_⟩
        cases i with
        | zero => exact Or.inl habEq
        | succ k => exact hrest k (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
      · simp only [hab] at h
        cases hc : convFn a b { st with hitFuel := false, probeLeft := some sameHeadProbeBudget } with
        | mk argOk st1 =>
          rw [hc] at h; dsimp only at h
          have hs1 := (hconv a b).pres argOk { st with hitFuel := false, probeLeft := some sameHeadProbeBudget } st1 hst hc
          cases argOk with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨hlen, hrest⟩ := runSameHeadProbeOuter_eq_true hconv hs1 h
            refine ⟨by simp [hlen], fun i ha hb => ?_⟩
            cases i with
            | zero => exact Or.inr ⟨{ st with hitFuel := false, probeLeft := some sameHeadProbeBudget }, st1, hst, hc⟩
            | succ k => exact hrest k (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · exact absurd (runSameHeadProbeOuter_false as bs h) (by decide)
            · cases h

private theorem runSameHeadProbe_pres {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (sp₁ sp₂ : List Val) :
    ConvPres (StoreInv E ℓ) (runSameHeadProbe convFn sp₁ sp₂) := by
  refine ⟨fun b st st' hst h => ?_⟩
  unfold runSameHeadProbe at h
  cases hpl : st.probeLeft with
  | none =>
    rw [hpl] at h; dsimp only at h
    cases hp : runSameHeadProbeOuter convFn sp₁.reverse sp₂.reverse true st with
    | mk probeOk stP =>
      rw [hp] at h; dsimp only at h
      cases h
      exact (runSameHeadProbeOuter_pres hconv sp₁.reverse sp₂.reverse true).pres b st stP hst hp
  | some n =>
    rw [hpl] at h; dsimp only at h
    cases hp : all2ListStore convFn sp₁ sp₂ { st with hitFuel := false, probeLeft := some n } with
    | mk probeOk stP =>
      rw [hp] at h; dsimp only at h
      cases h
      exact (ConvPres.all2ListStore hconv).pres b { st with hitFuel := false, probeLeft := some n } stP hst hp

private theorem runSameHeadProbe_eq_true {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    {sp₁ sp₂ : List Val} {st st' : Store}
    (hst : StoreInv E ℓ st)
    (h : runSameHeadProbe convFn sp₁ sp₂ st = (true, st')) :
    sp₁.length = sp₂.length ∧
    ∀ i (h1 : i < sp₁.length) (h2 : i < sp₂.length),
      sp₁[i] = sp₂[i] ∨ ∃ s0 s1, StoreInv E ℓ s0 ∧ convFn sp₁[i] sp₂[i] s0 = (true, s1) := by
  unfold runSameHeadProbe at h
  cases hpl : st.probeLeft with
  | none =>
    rw [hpl] at h; dsimp only at h
    cases hp : runSameHeadProbeOuter convFn sp₁.reverse sp₂.reverse true st with
    | mk probeOk stP =>
      rw [hp] at h; dsimp only at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj h
      obtain ⟨hlen, hrev⟩ := runSameHeadProbeOuter_eq_true hconv hst hp
      have hlen' : sp₁.length = sp₂.length := by simpa using hlen
      refine ⟨hlen', fun i h1 h2 => ?_⟩
      have h1r : sp₁.length - 1 - i < sp₁.reverse.length := by simp; omega
      have h2r : sp₁.length - 1 - i < sp₂.reverse.length := by simp; omega
      have heq1 : sp₁.reverse[sp₁.length - 1 - i]'h1r = sp₁[i]'h1 := by
        rw [List.getElem_reverse]; congr 1; omega
      have heq2 : sp₂.reverse[sp₁.length - 1 - i]'h2r = sp₂[i]'h2 := by
        rw [List.getElem_reverse]; congr 1; omega
      simpa only [heq1, heq2] using hrev (sp₁.length - 1 - i) h1r h2r
  | some n =>
    rw [hpl] at h; dsimp only at h
    cases hp : all2ListStore convFn sp₁ sp₂ { st with hitFuel := false, probeLeft := some n } with
    | mk probeOk stP =>
      rw [hp] at h; dsimp only at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj h
      obtain ⟨_, hlen, hsp⟩ :=
        all2ListStore_eq_true (st := { st with hitFuel := false, probeLeft := some n }) hst
          (fun _ _ _ _ _ hi hf => (hconv _ _).pres _ _ _ hi hf) hp
      exact ⟨hlen, fun i h1 h2 => by
        obtain ⟨sa, sb, hsa, _, hci⟩ := hsp i h1 h2
        exact Or.inr ⟨sa, sb, hsa, hci⟩⟩

private theorem spEqualCached_sound {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {vctx : VCtx} {st : Store}
    (hE : EnvWF E) (hst : StoreInv E ℓ st) :
    ∀ {sp₁ sp₂ : List Val},
      spEqualCached vctx sp₁ sp₂ st = true →
      sp₁.length = sp₂.length ∧
      ∀ i (h1 : i < sp₁.length) (h2 : i < sp₂.length),
        ConvPost E ℓ vctx sp₁[i] sp₂[i]
  | [], [], _ => ⟨rfl, fun _ h1 _ => absurd h1 (by simp)⟩
  | [], _ :: _, h => by simp [spEqualCached] at h
  | _ :: _, [], h => by simp [spEqualCached] at h
  | a :: as, b :: bs, h => by
    simp only [spEqualCached, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hab, hrest⟩ := h
    obtain ⟨hlen, hi⟩ := spEqualCached_sound hE hst hrest
    refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    cases i with
    | succ k => exact hi k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    | zero =>
      rcases hab with (hbeq | heq1) | heq2
      · obtain rfl := Val.eq_of_beq hbeq
        intro n Γ e₁ e₂ T₁ T₂ hΓ _ hr₁ hr₂ ht₁ ht₂
        exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁ ht₂
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp heq1
        exact hst.2.2.2.2.2 vctx a b hu
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp heq2
        intro n Γ e₁ e₂ T₁ T₂ hΓ hctx hr₁ hr₂ ht₁ ht₂
        have hba := hst.2.2.2.2.2 vctx b a hu hΓ hctx hr₂ hr₁ ht₂ ht₁
        exact Defeq.retype hE hΓ hba.symm ht₁

private theorem convSameHeadDefM_pres {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ℓ : Nat} {vctx : VCtx}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (w₁ w₂ : Val) :
    ConvPres (StoreInv E ℓ) (convSameHeadDefM kE ℓ vctx convFn w₁ w₂) := by
  refine ⟨fun b st st' hst h => ?_⟩
  unfold convSameHeadDefM at h
  cases h1 : getDefInfo kE w₁ with
  | none => rw [h1] at h; cases h; exact hst
  | some info₁ =>
    cases h2 : getDefInfo kE w₂ with
    | none => rw [h1, h2] at h; cases h; exact hst
    | some info₂ =>
      rcases info₁ with ⟨pos₁, fls₁, _, h₁, sp₁⟩
      rcases info₂ with ⟨pos₂, fls₂, _, _, sp₂⟩
      rw [h1, h2] at h; dsimp only at h
      split at h
      · split at h
        · cases h; exact hst
        · exact (runSameHeadProbe_pres hconv sp₁ sp₂).pres b st st' hst h
      · cases h; exact hst

private theorem convWildcardM_struct_pres {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ℓ : Nat}
    {whnfFn inferValFn : Val → StoreM Val}
    {convFn : Val → Val → Store → Bool × Store}
    (hwhnf : ∀ v, StorePres (StoreInv E ℓ) (whnfFn v))
    (hinf : ∀ v, StorePres (StoreInv E ℓ) (inferValFn v))
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (w₁ w₂ : Val) (b : Bool) (s1 st' : Store) (hs1 : StoreInv E ℓ s1)
    (hs_eq : (match inferValFn w₁ s1 with
      | .ok (t₁, st2) =>
        match inferValFn w₂ st2 with
        | .ok (t₂, st3) =>
          match whnfFn t₁ st3 with
          | .ok (.neutral (.head (.ind pos s fls)) spT, st4) =>
            if s == 0 then
              match kE[pos]? with
              | some (.inductive kI) =>
                if kI.isStructure && spT.length == kI.params.size then
                  let vps := Array.mk spT.reverse
                  let (tyEq, st5) := convFn (.neutral (.head (.ind pos 0 fls)) spT) t₂ st4
                  if tyEq then
                    match kI.ctors[0]?.bind (·[0]?) with
                    | some kc =>
                      if kc.ordinary.isEmpty then (true, st5)
                      else if isMatchingStructCtor pos kI.params.size kc.ordinary.size w₁ ||
                          isMatchingStructCtor pos kI.params.size kc.ordinary.size w₂ then
                        let ps₁ := Array.ofFn fun f : Fin kc.ordinary.size =>
                          Val.neutral (.structProj pos 0 f.val fls vps w₁) []
                        let ps₂ := Array.ofFn fun f : Fin kc.ordinary.size =>
                          Val.neutral (.structProj pos 0 f.val fls vps w₂) []
                        all2ArrStore convFn ps₁ ps₂ st5
                      else (false, st5)
                    | none => (false, st5)
                  else (false, st5)
                else (false, st4)
              | _ => (false, st4)
            else (false, st4)
          | .ok (_, st4) => (false, st4)
          | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
        | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
      | .error hf => (false, { s1 with hitFuel := s1.hitFuel || hf })) = (b, st')) :
    StoreInv E ℓ st' := by
  cases h1 : inferValFn w₁ s1 with
  | error _ => rw [h1] at hs_eq; cases hs_eq; exact hs1
  | «ok» p1 =>
    rw [h1] at hs_eq; dsimp only at hs_eq
    have hs2 := (hinf w₁).pres p1.1 s1 p1.2 hs1 h1
    cases h2 : inferValFn w₂ p1.2 with
    | error _ => rw [h2] at hs_eq; cases hs_eq; exact hs2
    | «ok» p2 =>
      rw [h2] at hs_eq; dsimp only at hs_eq
      have hs3 := (hinf w₂).pres p2.1 p1.2 p2.2 hs2 h2
      cases hw : whnfFn p1.1 p2.2 with
      | error _ => rw [hw] at hs_eq; cases hs_eq; exact hs3
      | «ok» p3 =>
        rcases p3 with ⟨v3, s3⟩
        rw [hw] at hs_eq
        have hs4 := (hwhnf p1.1).pres v3 p2.2 s3 hs3 hw
        cases v3 with
        | neutral hh sp =>
          cases hh with
          | head kh =>
            cases kh with
            | ind pos s fls =>
              dsimp only at hs_eq
              by_cases hs0 : (s == 0) = true
              · simp only [hs0, ↓reduceIte] at hs_eq
                cases hke : kE[pos]? with
                | none => rw [hke] at hs_eq; cases hs_eq; exact hs4
                | some ent =>
                  rw [hke] at hs_eq
                  cases ent with
                  | «inductive» kI =>
                    dsimp only at hs_eq
                    by_cases hstr : (kI.isStructure && sp.length == kI.params.size) = true
                    · simp only [hstr, ↓reduceIte] at hs_eq
                      cases hty : convFn (.neutral (.head (.ind pos 0 fls)) sp) p2.1 s3 with
                      | mk tyEq st5 =>
                        rw [hty] at hs_eq; dsimp only at hs_eq
                        have hs5 := (hconv _ _).pres tyEq s3 st5 hs4 hty
                        cases tyEq with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq; cases hs_eq; exact hs5
                        | true =>
                          simp only [↓reduceIte] at hs_eq
                          cases hkc : kI.ctors[0]?.bind (·[0]?) with
                          | none => rw [hkc] at hs_eq; cases hs_eq; exact hs5
                          | some kc =>
                            rw [hkc] at hs_eq; dsimp only at hs_eq
                            by_cases hemp : kc.ordinary.isEmpty = true
                            · simp only [hemp, ↓reduceIte] at hs_eq; cases hs_eq; exact hs5
                            · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hs_eq
                              by_cases hm : (isMatchingStructCtor pos kI.params.size kc.ordinary.size w₁ ||
                                  isMatchingStructCtor pos kI.params.size kc.ordinary.size w₂) = true
                              · simp only [hm, ↓reduceIte] at hs_eq
                                exact (ConvPres.all2ArrStore hconv).pres b st5 st' hs5 hs_eq
                              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs_eq; cases hs_eq; exact hs5
                    · simp only [hstr, Bool.false_eq_true, ↓reduceIte] at hs_eq; cases hs_eq; exact hs4
                  | _ => cases hs_eq; exact hs4
              · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hs_eq; cases hs_eq; exact hs4
            | _ => cases hs_eq; exact hs4
          | _ => cases hs_eq; exact hs4
        | _ => cases hs_eq; exact hs4

private theorem convWildcardM_none_none_pres {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ℓ : Nat}
    {evalFn : KExpr → VEnv → StoreM Val} {applyFn : Val → Val → StoreM Val}
    {whnfFn inferValFn : Val → StoreM Val}
    {convFn : Val → Val → Store → Bool × Store}
    (heval : ∀ e ρ, StorePres (StoreInv E ℓ) (evalFn e ρ))
    (happly : ∀ f a, StorePres (StoreInv E ℓ) (applyFn f a))
    (hwhnf : ∀ v, StorePres (StoreInv E ℓ) (whnfFn v))
    (hinf : ∀ v, StorePres (StoreInv E ℓ) (inferValFn v))
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (w₁ w₂ : Val) (b : Bool) (st st' : Store) (hst : StoreInv E ℓ st)
    (hdef₁ : getDefInfo kE w₁ = none) (hdef₂ : getDefInfo kE w₂ = none)
    (h : convWildcardM kE ℓ evalFn applyFn whnfFn inferValFn convFn w₁ w₂ st = (b, st')) :
    StoreInv E ℓ st' := by
  have hunfold : ∀ (val : KExpr) (fls : Array FLevel) (sp : List Val) (f : Val → Store → Bool × Store),
      (∀ w, ConvPres (StoreInv E ℓ) (f w)) →
      ∀ b st st', StoreInv E ℓ st →
      (match evalFn val (VEnv.mk fls []) st with
        | .ok (vb, s₁) => match foldrSpineMStore applyFn vb sp s₁ with
          | .ok (w', s₂) => f w' s₂
          | .error hf => (false, { s₁ with hitFuel := s₁.hitFuel || hf })
        | .error hf => (false, { st with hitFuel := st.hitFuel || hf })) = (b, st') → StoreInv E ℓ st' := by
    intro val fls sp f hf b st st' hst h
    cases h1 : evalFn val (VEnv.mk fls []) st with
    | error _ => rw [h1] at h; cases h; exact hst
    | «ok» p1 =>
      rw [h1] at h; dsimp only at h
      have hs1 := (heval _ _).pres p1.1 st p1.2 hst h1
      cases h2 : foldrSpineMStore applyFn p1.1 sp p1.2 with
      | error _ => rw [h2] at h; cases h; exact hs1
      | «ok» p2 =>
        rw [h2] at h; dsimp only at h
        have hs2 := (StorePres.foldrSpineMStore happly).pres p2.1 p1.2 p2.2 hs1 h2
        exact (hf p2.1).pres b p2.2 st' hs2 h
  unfold convWildcardM at h
  rw [hdef₁, hdef₂] at h; dsimp only at h
  cases hhd : convHeadEqM ℓ convFn w₁ w₂ st with | mk hEq s1 =>
    rw [hhd] at h; dsimp only at h
    have hs1 := (convHeadEqM_pres hconv w₁ w₂).pres hEq st s1 hst hhd
    cases hEq; swap; · cases h; exact hs1
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h; exact hs1
    split at h
    · split at h
      · exact (hconv _ _).pres b s1 st' hs1 h
      · cases h; exact hs1
    · split at h
      · exact (hconv _ _).pres b s1 st' hs1 h
      · cases h; exact hs1
    · cases h; exact hs1
    · exact hunfold _ #[] _ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b s1 st' hs1 h
    · exact hunfold _ #[] _ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b s1 st' hs1 h
    · split at h
      · cases h; exact hs1
      · exact convWildcardM_struct_pres hwhnf hinf hconv w₁ w₂ b s1 st' hs1 h

private theorem convWildcardM_pres {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ℓ : Nat}
    {evalFn : KExpr → VEnv → StoreM Val} {applyFn : Val → Val → StoreM Val}
    {whnfFn inferValFn : Val → StoreM Val}
    {convFn : Val → Val → Store → Bool × Store}
    (heval : ∀ e ρ, StorePres (StoreInv E ℓ) (evalFn e ρ))
    (happly : ∀ f a, StorePres (StoreInv E ℓ) (applyFn f a))
    (hwhnf : ∀ v, StorePres (StoreInv E ℓ) (whnfFn v))
    (hinf : ∀ v, StorePres (StoreInv E ℓ) (inferValFn v))
    (hconv : ∀ v₁ v₂, ConvPres (StoreInv E ℓ) (convFn v₁ v₂))
    (w₁ w₂ : Val) :
    ConvPres (StoreInv E ℓ) (convWildcardM kE ℓ evalFn applyFn whnfFn inferValFn convFn w₁ w₂) := by
  have hunfold : ∀ (val : KExpr) (fls : Array FLevel) (sp : List Val) (f : Val → Store → Bool × Store),
      (∀ w, ConvPres (StoreInv E ℓ) (f w)) →
      ∀ b st st', StoreInv E ℓ st →
      (match evalFn val (VEnv.mk fls []) st with
        | .ok (vb, s₁) => match foldrSpineMStore applyFn vb sp s₁ with
          | .ok (w', s₂) => f w' s₂
          | .error hf => (false, { s₁ with hitFuel := s₁.hitFuel || hf })
        | .error hf => (false, { st with hitFuel := st.hitFuel || hf })) = (b, st') → StoreInv E ℓ st' := by
    intro val fls sp f hf b st st' hst h
    cases h1 : evalFn val (VEnv.mk fls []) st with
    | error _ => rw [h1] at h; cases h; exact hst
    | «ok» p1 =>
      rw [h1] at h; dsimp only at h
      have hs1 := (heval _ _).pres p1.1 st p1.2 hst h1
      cases h2 : foldrSpineMStore applyFn p1.1 sp p1.2 with
      | error _ => rw [h2] at h; cases h; exact hs1
      | «ok» p2 =>
        rw [h2] at h; dsimp only at h
        have hs2 := (StorePres.foldrSpineMStore happly).pres p2.1 p1.2 p2.2 hs1 h2
        exact (hf p2.1).pres b p2.2 st' hs2 h
  refine ⟨fun b st st' hst h => ?_⟩
  cases hdef₁ : getDefInfo kE w₁ with
  | none =>
    cases hdef₂ : getDefInfo kE w₂ with
    | none => exact convWildcardM_none_none_pres heval happly hwhnf hinf hconv w₁ w₂ b st st' hst hdef₁ hdef₂ h
    | some info₂ =>
      rcases info₂ with ⟨_, fls₂, val₂, _, sp₂⟩
      unfold convWildcardM at h
      rw [hdef₁, hdef₂] at h; dsimp only at h
      exact hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b st st' hst h
  | some info₁ =>
    rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
    cases hdef₂ : getDefInfo kE w₂ with
    | none =>
      unfold convWildcardM at h
      rw [hdef₁, hdef₂] at h; dsimp only at h
      exact hunfold val₁ fls₁ sp₁ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b st st' hst h
    | some info₂ =>
      rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
      unfold convWildcardM at h
      rw [hdef₁, hdef₂] at h; dsimp only at h
      split at h
      · exact hunfold val₁ fls₁ sp₁ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b st st' hst h
      · split at h
        · exact hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b st st' hst h
        · exact hunfold val₁ fls₁ sp₁ _ (fun w₁' => ⟨fun b' sA sB hsA hB =>
            hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁' w₂') (fun w₂' => hconv w₁' w₂') b' sA sB hsA hB⟩) b st st' hst h

private theorem envRep_inst_levels {ℓ ℓ₀ m : Nat}
    {fls : Array FLevel} {rls : Fin m → RawLevel ℓ₀}
    {ls : Fin ℓ₀ → RawLevel ℓ} {ρls : Array FLevel}
    (hls : fls.size = m)
    (hdls : ∀ j : Fin m, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hρls : ρls.size = ℓ₀)
    (hdρls : ∀ j : Fin ℓ₀, FLevel.Denotes (ρls[j.val]'(hρls.symm ▸ j.isLt)) (ls j)) :
    ∀ j : Fin m,
      FLevel.Denotes ((fls.map (·.inst ρls))[j.val]'(by simp [hls])) ((rls j).inst ls) := by
  intro j
  simp only [Array.getElem_map]
  exact (hdls j).inst hρls hdρls

private theorem level_inst_mk {ℓ ℓ₀ : Nat} (ls : Fin ℓ₀ → RawLevel ℓ) (rl : RawLevel ℓ₀) :
    Level.inst (fun j => (⟦ls j⟧ : Level ℓ)) (⟦rl⟧ : Level ℓ₀) = ⟦rl.inst ls⟧ :=
  (Level.mk_inst ls rl).symm

private theorem level_mk_inst_fn {ℓ ℓ₀ m : Nat} (rls : Fin m → RawLevel ℓ₀)
    (ls : Fin ℓ₀ → RawLevel ℓ) :
    (fun j : Fin m => Level.inst (fun i => (⟦ls i⟧ : Level ℓ)) (⟦rls j⟧ : Level ℓ₀)) =
      (fun j : Fin m => (⟦(rls j).inst ls⟧ : Level ℓ)) := by
  funext j
  exact (Level.mk_inst ls (rls j)).symm

private theorem expr_apps_zero_eq {ζ : Sigs} {ℓ n k : Nat} (hk : k = 0)
    (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) : e.apps args = e := by
  subst hk; rfl

private theorem ctors_congr_sort {ι : IndSig} {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val) :
    ι.ctors s₁ c₁ = ι.ctors s₂ c₂ := by
  subst hs; congr 1; exact Fin.ext hc

private theorem isStructure_congr_sort {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : I.IsStructure s₁ c₁) : I.IsStructure s₂ c₂ := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; exact hst

private theorem projTerm_congr_sort {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {E : Env ζ} {η : Head ζ (.inductive ι)}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : (E.get η).block.IsStructure s₁ c₁)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {f₁ : Fin (ι.ctors s₁ c₁).nfields} {f₂ : Fin (ι.ctors s₂ c₂).nfields}
    (hf : f₁.val = f₂.val) (maj : Expr ζ ℓ n) :
    hst.projTerm η ls ps f₁ maj =
      (isStructure_congr_sort hs hc hst).projTerm η ls ps f₂ maj := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; obtain rfl : f₁ = f₂ := Fin.ext hf; rfl

private theorem fin_val_eq_of_heq {a b : Nat} {x : Fin a} {y : Fin b} (hab : a = b) (h : x ≍ y) :
    x.val = y.val := by
  subst hab; cases eq_of_heq h; rfl

private def exprCast {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) : Expr ζ ℓ k₂ :=
  h ▸ e

private def ctxCast {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : Ctx ζ ℓ a₂ b₂ :=
  ha ▸ hb ▸ Δ

private theorem exprCast_heq {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) :
    exprCast h e ≍ e := by subst h; rfl

private theorem ctxCast_heq {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : ctxCast ha hb Δ ≍ Δ := by subst ha; subst hb; rfl

private theorem exprCast_instL_heq {ζ : Sigs} {ℓ ℓ' k₁ k₂ : Nat} (h : k₁ = k₂)
    (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ k₁) :
    (exprCast h e).instL ls ≍ e.instL ls := by subst h; rfl

private theorem ctxCast_instL_heq {ζ : Sigs} {ℓ ℓ' a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a₁ b₁) :
    (ctxCast ha hb Δ){ls} ≍ Δ{ls} := by subst ha; subst hb; rfl

private theorem tele_le {α : Nat → Type _} {a b : Nat} (Δ : Tele α a b) : a ≤ b := by
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

private theorem tele_eq_nil {α : Nat → Type _} {a : Nat} (Δ : Tele α a a) : Δ = .nil := by
  generalize hb : a = b at Δ
  cases Δ with
  | nil => rfl
  | snoc Δ' _ => exact absurd (tele_le Δ') (by omega)

private theorem recField_iotaIH_zero {ζ : Sigs} {ℓ n nfields arity : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {target : ι.SortIdx}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {σ : Subst ζ ℓ (ι.nparams + nfields) n} {r : Expr ζ ℓ n}
    (rf : RecField ζ ι nfields arity target) (har0 : arity = 0)
    (hk : ι.nparams + nfields + arity = ι.nparams + nfields) :
    rf.iotaIH η ls l ps ms mins σ r =
      .recr η target ls l ps ms mins
        (fun i => ((exprCast hk ((rf.indices i).instSelf η)).instL ls).subst σ) r := by
  subst har0
  cases rf with | mk tele indices _ =>
  have hnil : tele = .nil := tele_eq_nil tele
  subst hnil
  unfold RecField.iotaIH RecField.instantiatedTelescope RecField.instantiatedIndices
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, exprCast, Ctx.substN]
  rfl

private theorem auxCtor_iotaIH_zero {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (ac : AuxCtor ζ ι a (ι.auxCtors a c)) (r : Fin (ι.auxCtors a c).nIhs)
    (har0 : (ι.auxCtors a c).ihArity r = 0)
    {k' : Nat} (hk : ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity r = k')
    {σ' : Subst ζ ℓ k' n} (hσ : Fin.append (Fin.append ps fds) recFds ≍ σ') :
    ac.iotaIH η ls l ps ms mins fds recFds r =
      .recr η ((ι.auxCtors a c).ihTarget r) ls l ps ms mins
        (fun i => ((exprCast hk ((ac.ihIndices r i).instSelf η)).instL ls).subst σ')
        (Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos r)) := by
  cases ac with | mk ihTele ihIndices h1 h2 =>
  unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
  dsimp only
  clear h1 h2
  generalize hΔ : ihTele r = Δ
  generalize hi : ihIndices r = inds
  clear hΔ hi ihTele ihIndices
  generalize (ι.auxCtors a c).ihArity r = ar at Δ inds har0 hk
  subst har0
  have hnil : Δ = .nil := tele_eq_nil Δ
  subst hnil
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, Ctx.substN]
  congr 1; funext i
  exact eq_of_heq (congr(Expr.subst (m := $hk) $hσ $((exprCast_instL_heq hk ls ((inds i).instSelf η)).symm)))

/-! ### Saturated `.head` spine helpers & accelerated literal/binary-op helpers -/

private theorem headSpec_term_of_arity_zero {ζ : Sigs} {ℓ : Nat} (H : HeadSpec ζ ℓ)
    (h0 : H.arity = 0) : H.term = h0 ▸ H.body := by
  rcases H with ⟨a, tele, body, ret⟩
  dsimp only at h0; subst h0; cases tele; rfl

private theorem nat_head_rep {ζ : Sigs} {E : Env ζ} {ℓ n natPos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ηNat : Head ζ (.inductive Nat.sig)}
    (hlu : ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩) :
    Val.Rep E Γ (.neutral (.head (.ind natPos 0 #[])) []) (Expr.nat ηNat) := by
  let H := indHeadSpec E ηNat ⟨0, by decide⟩ (fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
  have hhd : KHead.Denotes E ℓ (.ind natPos 0 #[]) H :=
    .ind (by decide) hlu rfl fun j => j.elim0
  have hterm : H.term.wkClosed = (Expr.nat ηNat : Expr ζ ℓ n) := by
    have h0 : H.term = H.body := headSpec_term_of_arity_zero H rfl
    rw [h0, ← Expr.subst_closed (n := n) H.body Fin.elim0]
    change (Expr.ind ηNat ⟨0, by decide⟩ _ _ _).subst Fin.elim0 = Expr.ind ηNat ⟨0, by decide⟩ _ _ _
    rw [Expr.subst_ind]
    congr 1; funext x; exact x.elim0
  have h := Val.Rep.neutral (E := E) (Γ := Γ) (vsp := []) (sp' := [])
    (.head hhd) rfl (fun _ hi => absurd hi (by simp))
  simpa [applySpine, hterm] using h

private theorem natLitExpand1_rep {ζ : Sigs} {E : Env ζ} {ℓ n natPos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ηNat : Head ζ (.inductive Nat.sig)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩) :
    ∀ num : Nat,
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (natLitExpand1 natPos num) r ∧
        ∀ T, E[Γ] ⊢ Expr.natLit ηNat num : T → E[Γ] ⊢ Expr.natLit ηNat num ≡ r : T
  | 0 => by
    let H := canonCtorHeadSpec E ηNat ⟨0, by decide⟩ ⟨0, by decide⟩
      (fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
    have hhd : KHead.Denotes E ℓ (.ctor natPos 0 0 #[]) H :=
      .ctor (by decide) (by decide) hlu rfl fun j => j.elim0
    have hterm : H.term.wkClosed = (Expr.natLit ηNat 0 : Expr ζ ℓ n) := by
      have h0 : H.term = H.body := headSpec_term_of_arity_zero H rfl
      rw [h0, ← Expr.subst_closed (n := n) H.body Fin.elim0]
      change (Expr.ctor ηNat ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ _ _).subst Fin.elim0 =
        Expr.ctor ηNat ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ _ _
      rw [Expr.subst_ctor]
      congr 1; funext x; exact x.elim0
    have h := Val.Rep.neutral (E := E) (Γ := Γ) (vsp := []) (sp' := [])
      (.head hhd) rfl (fun _ hi => absurd hi (by simp))
    refine ⟨Expr.natLit ηNat 0, by simpa [natLitExpand1, applySpine, hterm] using h, fun _ ht => ht⟩
  | num + 1 => by
    have hden : KExpr.Denotes E ℓ n
        (.ctor natPos 0 1 #[] #[] #[] #[.natLit natPos num])
        (Expr.natLit ηNat (num + 1)) := by
      have h1 : KExpr.Denotes E ℓ n (.ctor natPos 0 1 #[] #[] #[] #[.natLit natPos num])
          (.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩
            (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧) Fin.elim0 Fin.elim0
            (fun _ => Expr.natLit ηNat num)) :=
        .ctor (by decide) (by decide) hlu rfl (fun j => j.elim0) rfl (fun p => p.elim0)
          rfl (fun f => f.elim0) rfl (fun r => by match r with | ⟨0, _⟩ => exact .natLit hlu)
      have heq : (Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩
          (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧) Fin.elim0 Fin.elim0
          (fun _ => Expr.natLit ηNat num) : Expr ζ ℓ n) = Expr.natLit ηNat (num + 1) := by
        change Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ _ _ =
          Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ ![] ![] ![] ![Expr.natLit ηNat num]
        congr 1
        · funext j; exact j.elim0
        · funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl
      exact heq ▸ h1
    obtain ⟨H, args', hhd, hdargs, hdef⟩ :=
      KExpr.asHeadApp_denotes_forward hE (e := .ctor natPos 0 1 #[] #[] #[] #[.natLit natPos num]) rfl hden
    have harg0 : args' ⟨0, by simp⟩ = Expr.natLit ηNat num := by
      have h0 := hdargs ⟨0, by simp⟩
      generalize ha0 : args' ⟨0, by simp⟩ = a0 at h0 ⊢
      cases h0 with | natLit hlu' =>
      cases Option.some.inj (hlu.symm.trans hlu'); rfl
    have hrec : Val.Rep E Γ (.neutral (.natLit natPos num) []) (Expr.natLit ηNat num) :=
      .neutral (vsp := []) (sp' := []) (.natLit hlu) rfl (fun _ hi => absurd hi (by simp))
    refine ⟨applySpine H.term.wkClosed [Expr.natLit ηNat num],
      .neutral (.head hhd) rfl (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hrec),
      ?_⟩
    intro T ht
    have ht' : E[Γ] ⊢ Expr.subst Subst.id
        (InstLevel.inst (Level.param (ℓ := ℓ)) (Expr.natLit ηNat (num + 1) : Expr ζ ℓ n)) : T := by
      rw [Expr.instL_param, Expr.subst_id]; exact ht
    have h1 := hdef hΓ ht'
    have hHparam : (H.instL Level.param).term.wkClosed (n := n) = H.term.wkClosed := by
      rw [HeadSpec.term_instL, Expr.instL_param]
    have hlist : (List.ofFn fun i => Expr.subst Subst.id
        (InstLevel.inst (Level.param (ℓ := ℓ)) (args' i))).reverse =
        [Expr.natLit ηNat num] := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hi0 : i = 0 := by simp at hi₂; omega
      subst hi0
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, List.getElem_cons_zero,
        Expr.instL_param, Expr.subst_id]
      exact harg0
    rw [Expr.instL_param, Expr.subst_id, hHparam, hlist] at h1
    exact h1

private theorem strLit_typed_of_valid {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {sa : KStrAccel} (hsa : sa.Valid E) (str : String) :
    ∃ (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
      (ηChar : Head ζ (.inductive Char.sig))
      (ηOfNat : Head ζ (.const .def 0)) (ηOfList : Head ζ (.const .def 0))
      (strTy : Expr ζ 0 0) (strLv : Level 0),
      ζ.lookup sa.pos.natPos = some ⟨.inductive Nat.sig, ηNat⟩ ∧
      ζ.lookup sa.pos.listPos = some ⟨.inductive List.sig, ηList⟩ ∧
      ζ.lookup sa.pos.charPos = some ⟨.inductive Char.sig, ηChar⟩ ∧
      ζ.lookup sa.pos.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩ ∧
      ζ.lookup sa.pos.stringOfListPos = some ⟨.const .def 0, ηOfList⟩ ∧
      KExpr.Denotes E 0 0 sa.stringType strTy ∧
      E[Γ] ⊢ (strTy.instL fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)).subst
        (Fin.elim0 : Subst ζ ℓ 0 n) : .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) ∧
      E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str :
        (strTy.instL fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)).subst
          (Fin.elim0 : Subst ζ ℓ 0 n) := by
  cases hsa with
  | mk ηNat hN ηList hL hListBlk ηChar hC hCharLv ηOfNat hON hOfNatTy
      ηOfList hOL strTy hStrTyDen strLv hStrTySort hOfListTy =>
    have hfn : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) =
        (Fin.elim0 : Param 0 → Level ℓ) := funext fun j => j.elim0
    have hσ0 : E[Γ] ⊢ (Fin.elim0 : Subst ζ ℓ 0 n) ⊣ .nil := fun v => v.elim0
    have hstrTy' : E[Γ] ⊢ (strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n) :
        .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) :=
      (hStrTySort.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
    have hOfNatTy' : E[Γ] ⊢ (.const ηOfNat ![] : Expr ζ ℓ n) : .forallE (.nat ηNat) (.char ηChar) := by
      simpa [Expr.nat, Expr.char, Fin.fun_vecEmpty] using
        (hOfNatTy.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
    have hOfListTy' : E[Γ] ⊢ (.const ηOfList ![] : Expr ζ ℓ n) :
        .forallE (.list ηList .zero (.char ηChar))
          (((strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n)).wk) := by
      have h := (hOfListTy.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
      have hbody : Expr.subst (Subst.lift (Fin.elim0 : Subst ζ ℓ 0 n))
          (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy.wk) =
          (Expr.subst (Fin.elim0 : Subst ζ ℓ 0 n) (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy)).wk := by
        have hinst : Expr.instL (Fin.elim0 : Param 0 → Level ℓ) (strTy.rename (Ren.wkFrom 0)) =
            (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy).rename (Ren.wkFrom 0) :=
          Expr.instL_rename (Fin.elim0 : Param 0 → Level ℓ) (Ren.wkFrom 0) strTy
        rw [Expr.wk, Expr.wkFrom, hinst, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
        congr 1; funext v; exact v.elim0
      have h0 : Level.inst (Fin.elim0 : Param 0 → Level ℓ) Level.zero = Level.zero := Level.inst_zero _
      simpa [Expr.list, Expr.char, Fin.fun_vecEmpty, Fin.const_fin_one, InstLevel.inst, h0, hbody] using h
    have hcod : E[Γ.snoc (.list ηList .zero (.char ηChar))] ⊢
        ((strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n)).wk :
        .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) :=
      hstrTy'.wk _
    have htyStr := Expr.strLit_typed hListBlk hCharLv hOfNatTy' hOfListTy' hcod str
    rw [Expr.inst_wk] at htyStr
    exact ⟨ηNat, ηList, ηChar, ηOfNat, ηOfList, strTy, strLv,
      hN, hL, hC, hON, hOL, hStrTyDen, hfn.symm ▸ hstrTy', hfn.symm ▸ htyStr⟩

private theorem splitFirstTwoArgs_eq {sp : List Val} {va vb : Val} {rest : List Val}
    (h : splitFirstTwoArgs sp = some (va, vb, rest)) :
    sp = rest ++ [vb, va] := by
  unfold splitFirstTwoArgs at h
  cases hrev : sp.reverse with
  | nil => rw [hrev] at h; cases h
  | cons a t =>
    cases t with
    | nil => rw [hrev] at h; cases h
    | cons b r =>
      rw [hrev] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse] using this

private theorem evalAccelBinOpVal_rep {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ka : KAccel} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hka : ka.Valid E) {pos natP a b : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kind : ConstKind} {ηOp : Head ζ (.const kind 0)}
    (hnatP : ka.natPos? = some natP)
    (hluNat : ζ.lookup natP = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluOp : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {out : Sum (Nat × Nat) (Nat × Bool)}
    (h : ka.evalBinOp pos a b = some out) :
    ∃ res' : Expr ζ ℓ n,
      Val.Rep E Γ (evalAccelBinOpVal out) res' ∧
      ∀ T, E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) : T →
        E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡ res' : T := by
  have hsound := ka.evalBinOp_sound (Γ := Γ) hka hluNat hluOp h
  cases out with
  | inl p =>
    rcases p with ⟨natP', r⟩
    obtain ⟨ηNat', hluNat', heq⟩ := hsound
    have hnatEq : natP' = natP := by
      clear hE hΓ hka hluNat hluOp
      have hstep : ∀ (b : Bool) (t e : Option (Nat × Nat ⊕ Nat × Bool)),
          (if b = true then t else e) = some (.inl (natP', r)) →
          t = some (.inl (natP', r)) ∨ e = some (.inl (natP', r)) := by
        intro b t e h'; cases b <;> simp at h' ⊢ <;> [exact Or.inr h'; exact Or.inl h']
      unfold KAccel.evalBinOp at h
      rw [hnatP] at h
      repeat (rcases hstep _ _ _ h with h | h; · (cases hb : ka.boolPos? <;> simp [Option.map, hb] at h <;> exact h.1.symm))
      cases h
    refine ⟨Expr.natLit ηNat' r,
      .neutral (vsp := []) (sp' := []) (.natLit hluNat') rfl (fun _ hi => absurd hi (by simp)),
      fun T hT => Defeq.retype hE hΓ (heq hnatEq) hT⟩
  | inr p =>
    rcases p with ⟨boolP', r⟩
    obtain ⟨ηBool, hluBool, heq⟩ := hsound
    refine ⟨Expr.boolLit ηBool r, ?_, fun T hT => Defeq.retype hE hΓ (heq hnatP) hT⟩
    cases r with
    | false =>
      let H := canonCtorHeadSpec E ηBool ⟨0, by decide⟩ ⟨0, by decide⟩
        (fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
      have hhd : KHead.Denotes E ℓ (.ctor boolP' 0 0 #[]) H :=
        .ctor (by decide) (by decide) hluBool rfl fun j => j.elim0
      have hterm : H.term.wkClosed = (Expr.boolFalse ηBool : Expr ζ ℓ n) := by
        have h0 : H.term = H.body := headSpec_term_of_arity_zero H rfl
        rw [h0, ← Expr.subst_closed (n := n) H.body Fin.elim0]
        change (Expr.ctor ηBool ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ _ _).subst Fin.elim0 =
          Expr.ctor ηBool ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ _ _
        rw [Expr.subst_ctor]
        congr 1; funext x; exact x.elim0
      have hv := Val.Rep.neutral (E := E) (Γ := Γ) (vsp := []) (sp' := [])
        (.head hhd) rfl (fun _ hi => absurd hi (by simp))
      simpa [evalAccelBinOpVal, Expr.boolLit, applySpine, hterm] using hv
    | true =>
      let H := canonCtorHeadSpec E ηBool ⟨0, by decide⟩ ⟨1, by decide⟩
        (fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
      have hhd : KHead.Denotes E ℓ (.ctor boolP' 0 1 #[]) H :=
        .ctor (by decide) (by decide) hluBool rfl fun j => j.elim0
      have hterm : H.term.wkClosed = (Expr.boolTrue ηBool : Expr ζ ℓ n) := by
        have h0 : H.term = H.body := headSpec_term_of_arity_zero H rfl
        rw [h0, ← Expr.subst_closed (n := n) H.body Fin.elim0]
        change (Expr.ctor ηBool ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ _ _).subst Fin.elim0 =
          Expr.ctor ηBool ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ _ _
        rw [Expr.subst_ctor]
        congr 1; funext x; exact x.elim0
      have hv := Val.Rep.neutral (E := E) (Γ := Γ) (vsp := []) (sp' := [])
        (.head hhd) rfl (fun _ hi => absurd hi (by simp))
      simpa [evalAccelBinOpVal, Expr.boolLit, applySpine, hterm] using hv

/-- Invert a saturated unindexed `.head (.ind p s fls)` neutral value via `splitHeadArgs_rep`. -/
private theorem indHead_unindexed_inv {ζ : Sigs} {E : Env ζ} {ℓ n p s : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {fls : Array FLevel} {spI : List Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hs : s < ι.nsorts) (hi : IsEmpty (Fin (ι.nindices ⟨s, hs⟩)))
    (hv : Val.Rep E Γ (.neutral (.head (.ind p s fls)) spI) e)
    (hspLen : spI.length = ι.nparams) :
    ∃ (rls : Fin ι.nlevels → RawLevel ℓ) (ps' : Fin ι.nparams → Expr ζ ℓ n)
      (hls : fls.size = ι.nlevels),
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) ∧
      (∀ q : Fin ι.nparams, Val.Rep E Γ ((Array.mk spI.reverse)[q.val]'(by simp [hspLen])) (ps' q)) ∧
      (∀ (idx : Nat) (hidx : idx < ι.nparams),
        Val.Rep E Γ (spI[idx]'(hspLen.symm ▸ hidx)) (ps' ⟨ι.nparams - 1 - idx, by omega⟩)) ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' hi.elim : T := by
  have hni0 : ι.nindices ⟨s, hs⟩ = 0 := Fin.eq_zero_of_isEmpty hi
  cases hv with | @neutral _ _ _ sp' hhd hlen hsp =>
  cases hhd with | head hkh =>
  cases hkh with | @ind _ _ ι' η' _ rls hs' hlu' hls hdls =>
  cases Option.some.inj (hlu.symm.trans hlu')
  have hhv : Val.Rep E Γ (.neutral (.head (.ind p s fls)) spI)
      (applySpine (indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦rls j⟧)).term.wkClosed sp') :=
    .neutral (.head (.ind hs hlu hls hdls)) hlen hsp
  have harity : (indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦rls j⟧)).arity = ι.nparams := by
    simp [indHeadSpec, hni0]
  have hsplit : splitHeadArgs spI (indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦rls j⟧)).arity =
      some (Array.mk spI.reverse, []) := by
    simp [splitHeadArgs, harity, hspLen]
  obtain ⟨args', rest', hvsz, hrlen, hargsRep, _, _, hsat⟩ :=
    splitHeadArgs_rep hE hΓ (.ind hs hlu hls hdls) hhv hsplit
  cases rest' with | cons _ _ => simp at hrlen | nil =>
  let ps' : Fin ι.nparams → Expr ζ ℓ n := fun q => args' ⟨q.val, by rw [harity]; exact q.isLt⟩
  refine ⟨rls, ps', hls, hdls, fun q => hargsRep ⟨q.val, by rw [harity]; exact q.isLt⟩, fun idx hidx => ?_, fun T hT => ?_⟩
  · have h1 := hargsRep ⟨ι.nparams - 1 - idx, by rw [harity]; omega⟩
    have hget : (Array.mk spI.reverse)[ι.nparams - 1 - idx]'(by simp [hspLen]; omega) =
        spI[idx]'(hspLen.symm ▸ hidx) := by
      change spI.reverse[ι.nparams - 1 - idx]'(by simp [hspLen]; omega) = _
      rw [List.getElem_reverse]
      congr 1; omega
    simpa only [ps', hget] using h1
  · have h1 := hsat T hT
    have hbody : (indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦rls j⟧)).body.subst args' =
        .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' hi.elim := by
      unfold indHeadSpec; dsimp only [Expr.subst]
      congr 1
      · funext i; exact hi.elim i
    simpa only [applySpine, hbody] using h1

/-- Invert a saturated `.head (.ctor p s c fls)` neutral value via `splitHeadArgs_rep`. -/
private theorem ctorHead_sat_inv {ζ : Sigs} {E : Env ζ} {ℓ n p s c : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {fls : Array FLevel} {spC : List Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hv : Val.Rep E Γ (.neutral (.head (.ctor p s c fls)) spC) e) :
    ∃ (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩),
      ∀ (hspLen : spC.length = ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields),
      ∃ (rls : Fin ι.nlevels → RawLevel ℓ)
        (ps' : Fin ι.nparams → Expr ζ ℓ n)
        (fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ n)
        (rec' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ n)
        (hls : fls.size = ι.nlevels),
        (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) ∧
        (∀ q : Fin ι.nparams, Val.Rep E Γ ((Array.mk spC.reverse)[q.val]'(by simp [hspLen]; omega)) (ps' q)) ∧
        (∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields,
          Val.Rep E Γ ((Array.mk spC.reverse)[ι.nparams + f.val]'(by simp [hspLen]; omega)) (fds' f)) ∧
        (∀ r : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
          Val.Rep E Γ ((Array.mk spC.reverse)[ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val]'(by simp [hspLen])) (rec' r)) ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ .ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' rec' : T := by
  cases hv with | @neutral _ _ _ sp' hhd hlen hsp =>
  cases hhd with | head hkh =>
  cases hkh with | @ctor _ _ _ ι' η' _ rls hs hc hlu' hls hdls =>
  cases Option.some.inj (hlu.symm.trans hlu')
  refine ⟨hs, hc, fun hspLen => ?_⟩
  let H := canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧)
  have hhv : Val.Rep E Γ (.neutral (.head (.ctor p s c fls)) spC) (applySpine H.term.wkClosed sp') :=
    .neutral (.head (.ctor hs hc hlu hls hdls)) hlen hsp
  have harity : H.arity = ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := by
    simp [H, canonCtorHeadSpec, ctorHeadSpec, Nat.add_assoc]
  have hsplit : splitHeadArgs spC H.arity = some (Array.mk spC.reverse, []) := by
    simp [splitHeadArgs, harity, hspLen]
  obtain ⟨args', rest', _, hrlen, hargsRep, _, _, hsat⟩ :=
    splitHeadArgs_rep hE hΓ (.ctor hs hc hlu hls hdls) hhv hsplit
  cases rest' with | cons _ _ => simp at hrlen | nil =>
  let ps' : Fin ι.nparams → Expr ζ ℓ n := fun q => args' ⟨q.val, by rw [harity]; omega⟩
  let fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ n :=
    fun f => args' ⟨ι.nparams + f.val, by rw [harity]; omega⟩
  let rec' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ n :=
    fun r => args' ⟨ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val, by rw [harity]; omega⟩
  refine ⟨rls, ps', fds', rec', hls, hdls,
    fun q => hargsRep ⟨q.val, by rw [harity]; omega⟩,
    fun f => hargsRep ⟨ι.nparams + f.val, by rw [harity]; omega⟩,
    fun r => hargsRep ⟨ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val, by rw [harity]; omega⟩,
    fun T hT => ?_⟩
  have h1 := hsat T hT
  have hbody : H.body.subst args' = .ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' rec' := by
    dsimp only [H, canonCtorHeadSpec, ctorHeadSpec, Perm.id, Expr.subst]
    congr 1
    funext r; congr 1; apply Fin.ext; simp [Nat.add_assoc]
  simpa only [applySpine, H, hbody] using h1

/-- Invert a saturated `.head (.quot p .mk fls)` neutral value (arity 3) via `splitHeadArgs_rep`. -/
private theorem quotMkHead_sat_inv {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat}
    {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)}
    {fls : Array FLevel} {spMk : List Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup p = some ⟨.quot qr, η⟩)
    (hv : Val.Rep E Γ (.neutral (.head (.quot p .mk fls)) spMk) e)
    (hspLen : spMk.length = 3) :
    ∃ (rl : RawLevel ℓ) (α' r' a' : Expr ζ ℓ n),
      Val.Rep E Γ (spMk[0]'(by omega)) a' ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ .quotMk η ⟦rl⟧ α' r' a' : T := by
  cases hv with | @neutral _ _ _ sp' hhd hlen hsp =>
  cases hhd with | @head _ H hkh =>
  cases hkh with | @quot _ _ η' _ _ rls _ hlu' hls hdls hH =>
  cases Option.some.inj (hlu.symm.trans hlu')
  cases rls with
  | nil => simp [quotHeadSpec] at hH
  | cons rl rest =>
    cases rest with
    | cons _ _ => simp [quotHeadSpec] at hH
    | nil =>
      have hkh' : KHead.Denotes E ℓ (.quot p .mk fls) H := .quot hlu hls hdls hH
      have hhv : Val.Rep E Γ (.neutral (.head (.quot p .mk fls)) spMk) (applySpine H.term.wkClosed sp') :=
        .neutral (.head hkh') hlen hsp
      have har : H.arity = 3 := by
        simp only [List.map_cons, List.map_nil, quotHeadSpec, Option.some.injEq] at hH
        rw [← hH]
      have hsplit : splitHeadArgs spMk H.arity = some (Array.mk spMk.reverse, []) := by
        simp [splitHeadArgs, har, hspLen]
      obtain ⟨args', rest', _, hrlen, hargsRep, _, _, hsat⟩ :=
        splitHeadArgs_rep hE hΓ hkh' hhv hsplit
      cases rest' with | cons _ _ => simp at hrlen | nil =>
      have hget2 : (Array.mk spMk.reverse)[2]'(by simp [hspLen]) = spMk[0]'(by omega) := by
        change spMk.reverse[2]'(by simp [hspLen]) = _
        rw [List.getElem_reverse]; congr 1; omega
      have hbody : H.body.subst args' = .quotMk η ⟦rl⟧ (args' ⟨0, by omega⟩) (args' ⟨1, by omega⟩) (args' ⟨2, by omega⟩) := by
        simp only [List.map_cons, List.map_nil, quotHeadSpec, Option.some.injEq] at hH
        subst hH; rfl
      refine ⟨rl, args' ⟨0, by omega⟩, args' ⟨1, by omega⟩, args' ⟨2, by omega⟩,
        hget2 ▸ hargsRep ⟨2, by omega⟩, fun T hT => ?_⟩
      simpa only [applySpine, hbody] using hsat T hT

/-- Build `Val.Rep` and definitional equality for an arity-0 recursive IH value
`.neutral (.head (.recr pos target fls fl)) ((vps ++ vms ++ vmins ++ ihIs ++ #[vr]).toList.reverse)`. -/
private theorem recrHead_zero_ih_rep {ζ : Sigs} {E : Env ζ} {ℓ n pos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {target : ι.SortIdx} {targetNat : Sum Nat Nat}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins ihIs : Array Val} {vr : Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {ihIs' : Fin (ι.allNindices target) → Expr ζ ℓ n} {r' : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (htg : targetNat = IndSig.sortIdxToSum target)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : ihIs.size = ι.allNindices target)
    (hdis : ∀ i : Fin (ι.allNindices target), Val.Rep E Γ (ihIs[i.val]'(his.symm ▸ i.isLt)) (ihIs' i))
    (hr : Val.Rep E Γ vr r') :
    ∃ ri : Expr ζ ℓ n,
      Val.Rep E Γ (.neutral (.head (.recr pos targetNat fls fl))
        ((vps ++ vms ++ vmins ++ ihIs ++ #[vr]).toList.reverse)) ri ∧
      ∀ T, E[Γ] ⊢ .recr η target (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ihIs' r' : T →
        E[Γ] ⊢ .recr η target (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ihIs' r' ≡ ri : T := by
  let H := recrHeadSpec E η target (fun j => ⟦rls j⟧) ⟦rl⟧
  let arr := vps ++ vms ++ vmins ++ ihIs ++ #[vr]
  have harrSz : arr.size = H.arity := by
    have hmc := minorCount_eq_finSum ι
    simp only [arr, H, recrHeadSpec, IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd,
      IndSig.motiveCount, Array.size_append, hps, hms, hmins, his, Array.size_singleton]
    omega
  let args' : Fin H.arity → Expr ζ ℓ n := Inductive.recrSubst ps' ms' mins' ihIs' r'
  have hargsRep : ∀ j : Fin H.arity, Val.Rep E Γ (arr[j.val]'(harrSz.symm ▸ j.isLt)) (args' j) := by
    intro j
    obtain ⟨b, hb⟩ := IndSig.RecrBinder.resolve_surjective j
    subst hb
    cases b with
    | param p =>
      have hval : (IndSig.RecrBinder.param (s := target) p).resolve.val = p.val := rfl
      have hget : arr[(IndSig.RecrBinder.param (s := target) p).resolve.val]'(by rw [harrSz]; exact (IndSig.RecrBinder.param (s := target) p).resolve.isLt) =
          vps[p.val]'(hps.symm ▸ p.isLt) := by
        simp only [arr, hval]
        rw [Array.getElem_append_left (by simp [hps]; omega),
          Array.getElem_append_left (by simp [hps]; omega),
          Array.getElem_append_left (by simp [hps]; omega),
          Array.getElem_append_left (by simp [hps])]
      rw [hget]
      change Val.Rep E Γ _ (Inductive.recrSubst ps' ms' mins' ihIs' r' (IndSig.RecrBinder.param (s := target) p).resolve)
      rw [Inductive.recrSubst_param]
      exact hdps p
    | motive t =>
      have hval : (IndSig.RecrBinder.motive (s := target) t).resolve.val = ι.nparams + ι.motiveIdx t := by
        cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motiveIdx, Nat.add_assoc]
      have hget : arr[(IndSig.RecrBinder.motive (s := target) t).resolve.val]'(by rw [harrSz]; exact (IndSig.RecrBinder.motive (s := target) t).resolve.isLt) =
          vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t) := by
        have hlt := ι.motiveIdx_lt t
        simp only [arr, hval]
        rw [Array.getElem_append_left (by simp [hps, hms]; omega),
          Array.getElem_append_left (by simp [hps, hms]; omega),
          Array.getElem_append_left (by simp [hps, hms]; omega),
          Array.getElem_append_right (by simp [hps])]
        simp [hps]
      rw [hget]; simpa only [args', Inductive.recrSubst_motive] using hdms t
    | case t c =>
      have hval : (IndSig.RecrBinder.case (s := target) t c).resolve.val =
          ι.nparams + ι.motiveCount + ι.minorIdx t c :=
        recrBinder_case_resolve_val ι target t c
      have hget : arr[(IndSig.RecrBinder.case (s := target) t c).resolve.val]'(by rw [harrSz]; exact (IndSig.RecrBinder.case (s := target) t c).resolve.isLt) =
          vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c) := by
        have hlt := ι.minorIdx_lt t c
        simp only [arr, hval]
        rw [Array.getElem_append_left (by simp [hps, hms, hmins]; omega),
          Array.getElem_append_left (by simp [hps, hms, hmins]; omega),
          Array.getElem_append_right (by simp [hps, hms])]
        simp [hps, hms]
      rw [hget]; simpa only [args', Inductive.recrSubst_case] using hdmins t c
    | index i =>
      have hval : (IndSig.RecrBinder.index (s := target) i).resolve.val =
          ι.nparams + ι.motiveCount + ι.minorCount + i.val := by
        have hmc := minorCount_eq_finSum ι
        simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount,
          Fin.val_castSucc, Fin.val_natAdd]
        omega
      have hget : arr[(IndSig.RecrBinder.index (s := target) i).resolve.val]'(by rw [harrSz]; exact (IndSig.RecrBinder.index (s := target) i).resolve.isLt) =
          ihIs[i.val]'(his.symm ▸ i.isLt) := by
        simp only [arr, hval]
        rw [Array.getElem_append_left (by simp [hps, hms, hmins, his]; omega),
          Array.getElem_append_right (by simp [hps, hms, hmins]; omega)]
        simp only [Array.size_append, hps, hms, hmins]
        congr 1; omega
      rw [hget]
      change Val.Rep E Γ _ (Inductive.recrSubst ps' ms' mins' ihIs' r' (IndSig.RecrBinder.index (s := target) i).resolve)
      rw [Inductive.recrSubst_index]
      exact hdis i
    | major =>
      have hval : (IndSig.RecrBinder.major (s := target)).resolve.val =
          ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices target := by
        have hmc := minorCount_eq_finSum ι
        simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount,
          Fin.val_last]
        omega
      have hget : arr[(IndSig.RecrBinder.major (s := target)).resolve.val]'(by rw [harrSz]; exact (IndSig.RecrBinder.major (s := target)).resolve.isLt) = vr := by
        simp only [arr, hval]
        rw [Array.getElem_append_right (by simp [hps, hms, hmins, his]; omega)]
        simp [hps, hms, hmins, his]
      rw [hget]
      change Val.Rep E Γ _ (Inductive.recrSubst ps' ms' mins' ihIs' r' (IndSig.RecrBinder.major (s := target)).resolve)
      rw [Inductive.recrSubst_major]
      exact hr
  have hv : Val.Rep E Γ (.neutral (.head (.recr pos targetNat fls fl)) arr.toList.reverse)
      (H.term.wkClosed.apps args') := by
    rw [apps_eq_applySpine_reverse]
    have htg' : targetNat = Sum.map Fin.val Fin.val target := by rw [htg]; cases target <;> rfl
    refine .neutral (.head (.recr hlu htg' hls hdls hdl)) (by simp [harrSz]) fun i hi => ?_
    simp only [List.getElem_reverse, Array.length_toList, Array.getElem_toList,
      List.length_ofFn, List.getElem_ofFn]
    have hi' : i < H.arity := by simp [harrSz] at hi; exact hi
    have hidxEq : arr.size - 1 - i = H.arity - 1 - i := by omega
    simpa [hidxEq] using hargsRep ⟨H.arity - 1 - i, by omega⟩
  refine ⟨H.term.wkClosed.apps args', hv, fun T hT => ?_⟩
  have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hT
  obtain ⟨hTele, hBody⟩ := recrHeadSpec_wf (η := η) (s := target) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧) hE hallowed
  have hB := hE.inductiveWF η
  have hpsU p := hB.paramType_conv p hps₁
  have hmsU t := (hB.allMotiveType_congr t hΓ hps₁).conv (hms₁ t).right
  have hminsU t c := (hB.allCaseFnType_congr t c hΓ hps₁ hms₁).conv (hmins₁ t c).right
  have hisU i := hB.allIndexType_conv target i hps₁ his₁
  have hmajU : E[Γ] ⊢ r' : (E.get η).block.sortType η target (fun j => ⟦rls j⟧) ps' ihIs' :=
    (TypeEq.ofDefEq (hB.sortType_congr target hps₁ his₁)).conv hmaj₁.right
  have hargsWF : E[Γ] ⊢ args' ⊣ H.tele := by
    intro v
    obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
    change E[Γ] ⊢ Inductive.recrSubst ps' ms' mins' ihIs' r' b.resolve :
      ((E.allRecrTele η target (fun j => ⟦rls j⟧) ⟦rl⟧).get b.resolve).subst (Inductive.recrSubst ps' ms' mins' ihIs' r')
    rw [E.allRecrTele_get_subst η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ihIs' r' b]
    cases b with
    | param p => exact (Inductive.recrSubst_param ps' ms' mins' ihIs' r' p).symm ▸ hpsU p
    | motive t => exact (Inductive.recrSubst_motive ps' ms' mins' ihIs' r' t).symm ▸ hmsU t
    | case t c => exact (Inductive.recrSubst_case ps' ms' mins' ihIs' r' t c).symm ▸ hminsU t c
    | index i => exact (Inductive.recrSubst_index ps' ms' mins' ihIs' r' i).symm ▸ hisU i
    | major => exact (Inductive.recrSubst_major ps' ms' mins' ihIs' r').symm ▸ hmajU
  have hbodyEq : H.body.subst args' = .recr η target (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ihIs' r' := by
    dsimp only [H, recrHeadSpec]
    rw [Expr.subst_recr]
    congr 1
    · funext p; rw [Expr.subst_var]; exact Inductive.recrSubst_param ..
    · funext t; rw [Expr.subst_var]; exact Inductive.recrSubst_motive ..
    · funext t c; rw [Expr.subst_var]; exact Inductive.recrSubst_case ..
    · funext i; rw [Expr.subst_var]; exact Inductive.recrSubst_index ..
    · rw [Expr.subst_var]; exact Inductive.recrSubst_major ..
  exact hbodyEq ▸ H.body_defeq_apps hE hΓ hTele hBody hargsWF (hbodyEq.symm ▸ hT)

private theorem strLit_instL_subst_eq {ζ : Sigs} {ℓ₁ ℓ₂ k n : Nat}
    (ls : Fin ℓ₁ → Level ℓ₂) (σ : Subst ζ ℓ₂ k n)
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat ηOfList : Head ζ (.const .def 0))
    (str : String) :
    Expr.subst σ (Expr.instL ls (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₁ k)) =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
  unfold Expr.strLit Expr.stringOfList
  rw [show Expr.instL ls ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₁ k) =
      (Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) from by
    change ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₁ k){ls} = _
    rw [Expr.instL_app, Expr.inst_const, Expr.charList_instL]
    congr 1; congr 1; funext x; exact x.elim0]
  rw [Expr.subst_app, Expr.subst_const, Expr.charList_subst]

/-! ### Step 1: `eval_step` -/

private theorem eval_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store},
      StoreInv E ℓ st →
      evalM kE ka ℓ (fuel + 1) e ρ st = .ok (v, st') →
      EvalPost E ℓ e ρ v ∧ StoreInv E ℓ st' := by
  intro e ρ v st st' hst hev
  unfold evalM evalMStep at hev
  refine withCache_sound hst (fun s v₀ hs h => hs.1 e ρ v₀ h) (fun s v₀ hs hp => hs.insertEval hp) ?_ ?_ hev
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres; cases e <;> store_pres ih
  · intro v₀ s' hev n ℓ₀ k Γ ls σ e' hΓ hden hρ
    change ∃ r : Expr ζ ℓ n, Val.Rep E Γ v₀ r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T
    cases hρ with | mk hρls hdρls hρvs hdρvs =>
    have hρ' : EnvRep E Γ ρ ls σ := .mk hρls hdρls hρvs hdρvs
    have hheadApp :
        (match e.asHeadApp with
          | some (h, args) => do
            let vargs : Array Val ← mapMStore (evalM kE ka ℓ fuel · ρ) args
            pure (Val.neutral (.head (h.instLevels ρ.levels)) vargs.toList.reverse)
          | none => StoreM.fail) st = .ok (v₀, s') →
        ∃ r : Expr ζ ℓ n, Val.Rep E Γ v₀ r ∧
          ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
            E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T := by
      intro hevK
      cases has : e.asHeadApp with
      | none => rw [has] at hevK; exact absurd hevK storeM_fail_ne_some
      | some p =>
        rcases p with ⟨kh, args⟩
        rw [has] at hevK; dsimp only at hevK
        obtain ⟨vargs, s₁, hmap, hevK⟩ := storeM_bind_eq_some hevK
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hevK
        obtain ⟨H, args', hhd, hdargs, hdefE⟩ := KExpr.asHeadApp_denotes_forward hE has hden
        obtain ⟨hvargs, _, rargs, hrargs, hdefArgs⟩ := eval_array_sound ih hst hΓ rfl hdargs hρ' hmap
        refine ⟨((H.instL fun j => ⟦ls j⟧).term.wkClosed).apps rargs, ?_, fun T ht => ?_⟩
        · rw [apps_eq_applySpine_reverse]
          refine .neutral (.head (hhd.instL hρls hdρls)) (by simp [hvargs]) fun i hi => ?_
          have hi' : i < args.size := by simp [hvargs] at hi; exact hi
          have hidx : vargs.size - 1 - i = args.size - 1 - i := by omega
          simp only [List.getElem_reverse, Array.length_toList, Array.getElem_toList,
            List.length_ofFn, List.getElem_ofFn]
          simpa only [hidx] using hrargs ⟨args.size - 1 - i, by omega⟩
        · have h1 := hdefE hΓ ht
          rw [← apps_eq_applySpine_reverse] at h1
          exact h1.trans (apps_congr_defeq (fun h => h) (fun i {_} h => hdefArgs i _ h) h1.right)
    cases hden with
    | @bvar _ idx hlt =>
      simp only [StoreM.ofOption] at hev
      rw [VEnv.get?_eq, List.getElem?_eq_getElem (by omega), Except.ok.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, _⟩ := hev
      refine ⟨σ ⟨k - 1 - idx, by omega⟩, hdρvs idx hlt, fun T ht => ?_⟩
      change E[Γ] ⊢ ((Expr.var ⟨k - 1 - idx, by omega⟩ : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ _ : T
      rw [Expr.inst_var, Expr.subst_var]
      change E[Γ] ⊢ ((Expr.var ⟨k - 1 - idx, by omega⟩ : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T at ht
      rw [Expr.inst_var, Expr.subst_var] at ht
      exact ht
    | @sort _ fl rl hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨.sort ⟦rl.inst ls⟧, .sort (hl.inst hρls hdρls), fun T ht => ?_⟩
      change E[Γ] ⊢ ((Expr.sort ⟦rl⟧ : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ _ : T
      change E[Γ] ⊢ ((Expr.sort ⟦rl⟧ : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T at ht
      rw [Expr.inst_sort, Expr.subst_sort] at ht ⊢
      have hlv : (⟦rl⟧ : Level ℓ₀){fun j => (⟦ls j⟧ : Level ℓ)} = ⟦rl.inst ls⟧ := level_inst_mk ls rl
      rw [hlv] at ht ⊢
      exact ht
    | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨.const η (fun j => ⟦(rls j).inst ls⟧),
        .neutral (sp' := []) (.const hlu (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) rfl
          (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      change E[Γ] ⊢ ((Expr.const η (fun j => ⟦rls j⟧) : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ _ : T
      change E[Γ] ⊢ ((Expr.const η (fun j => ⟦rls j⟧) : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T at ht
      rw [Expr.inst_const, Expr.subst_const] at ht ⊢
      have hlv : (fun j => (⟦rls j⟧ : Level ℓ₀){fun i => (⟦ls i⟧ : Level ℓ)}) = fun j => ⟦(rls j).inst ls⟧ :=
        funext fun j => level_inst_mk ls (rls j)
      exact (congrArg (Expr.const η) hlv) ▸ ht
    | @head _ kh H hhd =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨(H.instL fun j => ⟦ls j⟧).term.wkClosed,
        .neutral (sp' := []) (.head (hhd.instL hρls hdρls)) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      have h1 : Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (H.term.wkClosed (n := k)) =
          (H.instL fun j => ⟦ls j⟧).term.wkClosed := by
        change (H.term.wkClosed (n := k)){fun j => (⟦ls j⟧ : Level ℓ)} = _
        rw [Expr.wkClosed_instL, HeadSpec.term_instL]
      rw [h1, Expr.wkClosed_subst] at ht ⊢
      simpa [applySpine] using ht
    | ind _ _ _ _ _ _ _ _ | ctor _ _ _ _ _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ _ | quotMk _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ =>
      exact hheadApp hev
    | @natLit _ np num ηNat hlu =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨Expr.natLit ηNat num,
        .neutral (sp' := []) (.natLit hlu) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst] at ht ⊢
      exact ht
    | @strLit _ spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str,
        .neutral (sp' := []) (.strLit hN hL hC hON hOL) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      rw [strLit_instL_subst_eq] at ht ⊢
      exact ht
    | @proj _ pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx fe e' hluU hlu hfi hOK hde =>
      obtain ⟨ve, s₁, hevE, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      obtain ⟨re, hre, hdefe⟩ := ih.eval hst hΓ hde hρ' hevE
      let ls' : Fin ι.nlevels → Level ℓ := fun j => (lsP j){fun m => (⟦ls m⟧ : Level ℓ)}
      let v' : Level ℓ := vP{fun m => (⟦ls m⟧ : Level ℓ)}
      let ps' : Fin ι.nparams → Expr ζ ℓ n := fun q => ((psP q).instL fun m => ⟦ls m⟧).subst σ
      have hOK' : GenericProjOK E η ηU ⟨s, hs⟩ c hi ls' v' fieldIdx := hOK.instL (fun m => (⟦ls m⟧ : Level ℓ))
      refine ⟨canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' ps' fieldIdx re,
        .neutral (sp' := []) (.proj hs hi hluU hlu hfi hOK' hre) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      rw [show Expr.instL (fun m => (⟦ls m⟧ : Level ℓ)) (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx e') =
          canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' (fun q => (psP q).instL fun m => ⟦ls m⟧) fieldIdx
            (e'.instL fun m => ⟦ls m⟧) from canonicalProjTerm_instL ..,
        canonicalProjTerm_subst] at ht ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, maj₁, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv ht
      have hpsu : ∀ q, E[Γ] ⊢ ps' q : (E.get η).block.paramType ls' ps' q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy : E[Γ] ⊢ (e'.instL fun m => ⟦ls m⟧).subst σ : .ind η ⟨s, hs⟩ ls' ps' hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      have hmeq := hdefe _ hmajTy
      exact Defeq.retype hE hΓ (hOK'.congr hE hpsu hmeq) ht
    | @app _ kf ka f' a' hdf hda =>
      obtain ⟨vf, s₁, hf, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨va, s₂, ha, hev⟩ := storeM_bind_eq_some hev
      have hs₁ := ih.eval_inv hst hf
      have hs₂ := ih.eval_inv hs₁ ha
      obtain ⟨rf, hrf, hdeff⟩ := ih.eval hst hΓ hdf hρ' hf
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₁ hΓ hda hρ' ha
      obtain ⟨r, hr, hdefr⟩ := ih.apply hs₂ hΓ hrf hra hev
      refine ⟨r, hr, fun T ht => ?_⟩
      change E[Γ] ⊢ ((Expr.app f' a'){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ r : T
      change E[Γ] ⊢ ((Expr.app f' a'){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T at ht
      rw [Expr.instL_app, Expr.subst_app] at ht ⊢
      have ⟨_, _, hft, hat, hT⟩ := Defeq.app_inv ht
      have ⟨_, hπ⟩ := hft.regular
      have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
      have hf' := hdeff _ hft
      have ha' := hdefa _ hat
      have happ : E[Γ] ⊢ .app _ _ ≡ .app rf ra : T :=
        hT.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))
      exact happ.trans (hdefr T happ.right)
    | lam hdd hdb =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      exact ⟨_, .lam hρ' hdd hdb, fun _ ht => ht⟩
    | forallE hdd hdb =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      exact ⟨_, .pi hρ' hdd hdb, fun _ ht => ht⟩
    | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
      obtain ⟨vv, s₁, hv, hev⟩ := storeM_bind_eq_some hev
      have hs₁ := ih.eval_inv hst hv
      obtain ⟨rv, hrv, hdefv⟩ := ih.eval hst hΓ hdv hρ' hv
      obtain ⟨r, hr, hdefr⟩ := ih.eval hs₁ hΓ hdb (hρ'.push hrv) hev
      refine ⟨r, hr, fun T ht => ?_⟩
      change E[Γ] ⊢ ((Expr.letE t' v' b'){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ r : T
      change E[Γ] ⊢ ((Expr.letE t' v' b'){fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T at ht
      rw [Expr.inst_letE, Expr.subst_letE] at ht ⊢
      have hzeta := WHRed.zeta_defeq hE hΓ ht
      have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv ht hΓ
      have heqv := hdefv _ hvalt
      have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T := by
        rw [← Expr.inst_subst_lift]; exact hzeta.right
      have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T :=
        Defeq.subst_congr_or_eq hE hΓ (fun w => by
          cases w using Fin.lastCases with
          | last => exact .inr ⟨_, by simpa using heqv⟩
          | cast u => exact .inl (by simp)) hinst_ty
      have hsub' : E[Γ] ⊢ ((b'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((v'.instL fun j => ⟦ls j⟧).subst σ) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T := by
        rw [Expr.inst_subst_lift]
        exact hsub
      exact hzeta.trans (hsub'.trans (hdefr T hsub.right))

/-! ### Step 2: `apply_step` -/

private theorem apply_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vf va vr : Val} {st st' : Store},
      StoreInv E ℓ st →
      applyM kE ka ℓ (fuel + 1) vf va st = .ok (vr, st') →
      (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n},
        E[Γ] ⊢ ok → Val.Rep E Γ vf f → Val.Rep E Γ va a →
        ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
          ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T) ∧ StoreInv E ℓ st' := by
  intro vf va vr st st' hst happ
  cases vf with
  | sort _ | pi _ _ _ | lamType _ _ _ => simp [applyM] at happ
  | lam dom ρ body =>
    unfold applyM at happ
    refine ⟨?_, ih.eval_inv hst happ⟩
    intro n Γ f a hΓ hf ha
    cases hf with | @lam _ _ _ _ _ ls σ dom' body' hρ _ hdb =>
    obtain ⟨r, hr, hdefr⟩ := ih.eval hst hΓ hdb (hρ.push ha) happ
    refine ⟨r, hr, fun T ht => ?_⟩
    have hbeta := WHRed.beta_defeq hE hΓ ht
    have hright : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend a) : T := by
      rw [← Expr.inst_subst_lift]; exact hbeta.right
    have h1 := hdefr T hright
    exact hbeta.trans (by rw [Expr.inst_subst_lift]; exact h1)
  | neutral h sp =>
    simp only [applyM] at happ
    obtain ⟨rfl, rfl⟩ := happ
    refine ⟨?_, hst⟩
    intro n Γ f a hΓ hf ha
    cases hf with | neutral hhd hlen hsp =>
    refine ⟨.app (applySpine _ _) a,
      .neutral (sp' := a :: _) hhd (by simp [hlen]) (fun i hi => by
        cases i with
        | zero => exact ha
        | succ j => exact hsp j (by simpa using hi)),
      fun _ ht => ht⟩

/-! ### Step 3: `whnf_step` (with primary & auxiliary recursor helpers) -/

private abbrev whnfRecrPrimaryRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (vctx : VCtx)
    (vOrig : Val) (pos s₀ : Nat) (fls : Array FLevel) (fl : FLevel)
    (vps vms vmins vis : Array Val) (vmaj : Val) (rest : List Val) (kI : KInductive) : StoreM Val := fun st0 =>
  let np := kI.params.size
  if kI.isK && s₀ == 0 then
    match kI.ctors[0]?.bind (·[0]?) with
    | some kc =>
      match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
          kc.targetIndices st0 with
      | .ok (ctorIs, stA) =>
        let (eqOk, stB) := all2ArrStore (convM kE ka ℓ fuel vctx) vis ctorIs stA
        if eqOk then
          match vmins[kI.minorIdx (.inl 0) 0]? with
          | some vmin =>
            (do
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vmin rest
              whnfM kE ka ℓ fuel unfoldDelta vctx v') stB
          | none => .ok (vOrig, stB)
        else if stB.hitFuel then .error true else .ok (vOrig, stB)
      | .error hf => .error hf
    | none => .ok (vOrig, st0)
  else if kI.isStructure && s₀ == 0 && !kLevelEq ℓ (kI.level.inst fls) .zero && !vmaj.isCtorHead then
    (match kI.ctors[0]?.bind (·[0]?), vmins[0]? with
    | some kc, some vmin => do
      let projs := Array.ofFn fun f : Fin kc.ordinary.size =>
        Val.neutral (.structProj pos 0 f.val fls vps vmaj) []
      let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin projs
      let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r1 rest
      whnfM kE ka ℓ fuel unfoldDelta vctx v'
    | _, _ => pure vOrig) st0
  else
    (do
      let majRaw ← whnfM kE ka ℓ fuel true vctx vmaj
      let maj' := match majRaw with
        | .neutral (.natLit npNat num) [] =>
          if npNat == pos && s₀ == 0 then natLitExpand1 npNat num else majRaw
        | _ => majRaw
      match maj' with
      | .neutral (.head (.ctor pos' s' c _)) spC =>
        if pos' == pos && s' == s₀ then
          match kI.ctors[s₀]?.bind (·[c]?), vmins[kI.minorIdx (.inl s₀) c]? with
          | some kc, some vmin =>
            let nf := kc.ordinary.size
            let nr := kc.recursive.size
            if spC.length == np + nf + nr then do
              let cargs := Array.mk spC.reverse
              let vfds := cargs.extract np (np + nf)
              let vrec := cargs.extract (np + nf) (np + nf + nr)
              let psRev := vps.toList.reverse
              let fdsRev := vfds.toList.reverse
              let msRev := vms.toList.reverse
              let minsRev := vmins.toList.reverse
              let ihs ← mapMStore (fun idx : Fin kc.recursive.size => do
                let krf := kc.recursive[idx]
                let r := vrec[idx.val]!
                if krf.tele.isEmpty then
                  let ihIs ← mapMStore
                    (evalM kE ka ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev))) krf.indices
                  pure (Val.neutral (.head (.recr pos krf.target fls fl))
                    ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
                else
                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                    vms.size vmins.size vfds.size krf.target krf.tele krf.indices
                  let ihEnv := VEnv.mk (fls.push fl)
                    (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                  evalM kE ka ℓ fuel ihExpr ihEnv)
                (Array.ofFn fun idx : Fin kc.recursive.size => idx)
              let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin vfds
              let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 vrec
              let r3 ← foldlMStore (applyM kE ka ℓ fuel) r2 ihs
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r3 rest
              whnfM kE ka ℓ fuel unfoldDelta vctx v'
            else pure vOrig
          | _, _ => pure vOrig
        else pure vOrig
      | _ => pure vOrig) st0

private theorem whnfRecrPrimary_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel pos s₀ : Nat} {unfoldDelta : Bool} {vctx : VCtx} {vOrig : Val}
    {fls : Array FLevel} {fl : FLevel} {vps vms vmins vis : Array Val}
    {vmaj : Val} {rest : List Val} {kI : KInductive}
    (ih : FuelSound kE ka E ℓ fuel) :
    StorePres (StoreInv E ℓ) (whnfRecrPrimaryRun kE ka ℓ fuel unfoldDelta vctx vOrig pos s₀ fls fl vps vms vmins vis vmaj rest kI) := by
  refine ⟨fun w st st' hst hw => ?_⟩
  unfold whnfRecrPrimaryRun at hw
  dsimp only at hw
  by_cases hk : (kI.isK && s₀ == 0) = true
  · simp only [hk, ↓reduceIte] at hw
    cases hkc : kI.ctors[0]?.bind (·[0]?) with
    | none => rw [hkc] at hw; cases hw; exact hst
    | some kc =>
      rw [hkc] at hw; dsimp only at hw
      cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) kc.targetIndices st with
      | error _ => rw [hci] at hw; cases hw
      | «ok» pA =>
        rw [hci] at hw; dsimp only at hw
        have hsA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pA.1 st pA.2 hst hci
        cases hc : all2ArrStore (convM kE ka ℓ fuel vctx) vis pA.1 pA.2 with | mk bOk sB =>
          rw [hc] at hw; dsimp only at hw
          have hsB := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres bOk pA.2 sB hsA hc
          cases bOk with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            split at hw <;> cases hw
            exact hsB
          | true =>
            simp only [↓reduceIte] at hw
            cases hmin : vmins[kI.minorIdx (.inl 0) 0]? with
            | none => rw [hmin] at hw; cases hw; exact hsB
            | some vmin =>
              rw [hmin] at hw; dsimp only at hw
              obtain ⟨v', s1, hf, hw'⟩ := storeM_bind_eq_some hw
              exact ih.whnf_inv ((StorePres.foldrSpineMStore ih.apply_pres).pres v' sB s1 hsB hf) hw'
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hstC : (kI.isStructure && s₀ == 0 && !kLevelEq ℓ (kI.level.inst fls) .zero && !vmaj.isCtorHead) = true
    · simp only [hstC, ↓reduceIte] at hw
      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w st st' hst hw
    · simp only [hstC, Bool.false_eq_true, ↓reduceIte] at hw
      obtain ⟨majRaw, s1, hmajW, hw⟩ := storeM_bind_eq_some hw
      have hs1 := ih.whnf_inv hst hmajW
      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w s1 st' hs1 hw

private theorem whnf_recr_primary_whnf {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {s₀ : Fin ι.nsorts}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vOrig : Val} {eOrig : Expr ζ ℓ vctx.size}
    {vps vms vmins : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {is' : Fin (ι.nindices s₀) → Expr ζ ℓ vctx.size} {maj' : Expr ζ ℓ vctx.size}
    {sp' : List (Expr ζ ℓ vctx.size)} {T0 Th : Expr ζ ℓ vctx.size} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx)
    (hvOrigRep : Val.Rep E Γ vOrig eOrig)
    (hOrigDef : ∀ T, E[Γ] ⊢ eOrig : T →
      E[Γ] ⊢ eOrig ≡ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hT0 : E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T0)
    (hrecTy : E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : Th)
    (hw : (do
      let majRaw ← whnfM kE ka ℓ fuel true vctx vmaj
      let maj' := match majRaw with
        | .neutral (.natLit npNat num) [] =>
          if npNat == pos && s₀.val == 0 then natLitExpand1 npNat num else majRaw
        | _ => majRaw
      match maj' with
      | .neutral (.head (.ctor pos' s' c _)) spC =>
        if pos' == pos && s' == s₀.val then
          match kI.ctors[s₀.val]?.bind (·[c]?), vmins[kI.minorIdx (.inl s₀.val) c]? with
          | some kc, some vmin =>
            let np := kI.params.size
            let nf := kc.ordinary.size
            let nr := kc.recursive.size
            if spC.length == np + nf + nr then do
              let cargs := Array.mk spC.reverse
              let vfds := cargs.extract np (np + nf)
              let vrec := cargs.extract (np + nf) (np + nf + nr)
              let psRev := vps.toList.reverse
              let fdsRev := vfds.toList.reverse
              let msRev := vms.toList.reverse
              let minsRev := vmins.toList.reverse
              let ihs ← mapMStore (fun idx : Fin kc.recursive.size => do
                let krf := kc.recursive[idx]
                let r := vrec[idx.val]!
                if krf.tele.isEmpty then
                  let ihIs ← mapMStore
                    (evalM kE ka ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev))) krf.indices
                  pure (Val.neutral (.head (.recr pos krf.target fls fl))
                    ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
                else
                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                    vms.size vmins.size vfds.size krf.target krf.tele krf.indices
                  let ihEnv := VEnv.mk (fls.push fl)
                    (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                  evalM kE ka ℓ fuel ihExpr ihEnv)
                (Array.ofFn fun idx : Fin kc.recursive.size => idx)
              let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin vfds
              let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 vrec
              let r3 ← foldlMStore (applyM kE ka ℓ fuel) r2 ihs
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r3 vsp
              whnfM kE ka ℓ fuel unfoldDelta vctx v'
            else pure vOrig
          | _, _ => pure vOrig
        else pure vOrig
      | _ => pure vOrig) st = .ok (w, st')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ eOrig : T → E[Γ] ⊢ eOrig ≡ r : T := by
  obtain ⟨majV, s₂, hmajW, hw1⟩ := storeM_bind_eq_some hw
  clear hw
  have hw := hw1; clear hw1
  have hst2 := ih.whnf_inv hst hmajW
  have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
    have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
    exact ⟨_, hm.right⟩
  obtain ⟨rmaj0, hrmaj0, hdefmaj0⟩ := ih.whnf hst hΓ hctx hdmaj hmajTy0 hmajW
  let majV' := match majV with
    | .neutral (.natLit npNat num) [] =>
      if npNat == pos && s₀.val == 0 then natLitExpand1 npNat num else majV
    | _ => majV
  obtain ⟨rmaj, hrmaj, hdefmaj⟩ : ∃ rmaj, Val.Rep E Γ majV' rmaj ∧
      ∀ T, E[Γ] ⊢ maj' : T → E[Γ] ⊢ maj' ≡ rmaj : T := by
    dsimp only [majV']
    split
    · rename_i npNat num
      by_cases hc : (npNat == pos && s₀.val == 0) = true
      · simp only [hc, ↓reduceIte]
        cases hrmaj0 with | @neutral _ _ _ sp0 hhd0 hlen0 _ =>
        cases sp0 with | cons _ _ => simp at hlen0 | nil =>
        cases hhd0 with | natLit hluN =>
        obtain ⟨rexp, hrexp, hdefexp⟩ := natLitExpand1_rep hE hΓ hluN num
        exact ⟨rexp, hrexp, fun T hT => (hdefmaj0 T hT).trans (hdefexp T (hdefmaj0 T hT).right)⟩
      · simp only [hc]; exact ⟨rmaj0, hrmaj0, hdefmaj0⟩
    · exact ⟨rmaj0, hrmaj0, hdefmaj0⟩
  dsimp only [majV'] at hrmaj
  generalize hmV : (match majV with
    | .neutral (.natLit npNat num) [] =>
      if npNat == pos && s₀.val == 0 then natLitExpand1 npNat num else majV
    | _ => majV) = mV at hw hrmaj
  dsimp +zetaHave only at hw
  split at hw
  · rename_i pos' s' c' fls₂ spC
    split at hw; swap
    · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩
    rename_i hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨hpeq, hseq⟩ := hmatch
    subst pos'; subst s'
    obtain ⟨hs', hc', hctorSat⟩ := ctorHead_sat_inv hE hΓ hlu hrmaj
    have hs_lt : s₀.val < kI.ctors.size := by rw [hden.ctorsSize]; exact s₀.isLt
    have hc_lt : c' < (kI.ctors[s₀.val]'hs_lt).size := by rw [hden.ctorsRow s₀]; exact hc'
    have hmi_eq : kI.minorIdx (.inl s₀.val) c' = ι.minorIdx (.inl s₀) ⟨c', hc'⟩ :=
      hden.minorIdx_eq (.inl s₀) ⟨c', hc'⟩
    have hmi_lt : kI.minorIdx (.inl s₀.val) c' < vmins.size := by
      rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl s₀) ⟨c', hc'⟩
    simp only [Array.getElem?_eq_getElem hs_lt, Option.bind_some,
      Array.getElem?_eq_getElem hc_lt, Array.getElem?_eq_getElem hmi_lt] at hw
    split at hw; swap
    · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩
    rename_i hspCLen
    simp only [beq_iff_eq] at hspCLen
    have hcden := hden.ctors s₀ ⟨c', hc'⟩
    have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
    have hspCLen' : spC.length = ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields + (ι.ctors s₀ ⟨c', hc'⟩).nrecFields := by
      rw [hspCLen, hnp, hcden.ordinarySize, hcden.recursiveSize]
    obtain ⟨rls₂, ps₂', fdsC, recC, hls₂, hdls₂, _, hdfdsC, hdrecC, hrmajCtor⟩ := hctorSat hspCLen'
    let cargs := Array.mk spC.reverse
    let vfds := cargs.extract kI.params.size (kI.params.size + ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).ordinary.size)
    let vrec := cargs.extract (kI.params.size + ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).ordinary.size)
      (kI.params.size + ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).ordinary.size + ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive.size)
    have hfds₂ : vfds.size = (ι.ctors s₀ ⟨c', hc'⟩).nfields := by
      simp [vfds, cargs, hspCLen', hnp, hcden.ordinarySize]; omega
    have hrec₂ : vrec.size = (ι.ctors s₀ ⟨c', hc'⟩).nrecFields := by
      simp [vrec, cargs, hspCLen', hnp, hcden.ordinarySize, hcden.recursiveSize]
    have hdfds₂ : ∀ f : Fin (ι.ctors s₀ ⟨c', hc'⟩).nfields,
        Val.Rep E Γ (vfds[f.val]'(hfds₂.symm ▸ f.isLt)) (fdsC f) := fun f => by
      simp only [vfds, Array.getElem_extract]
      simpa [cargs, hnp] using hdfdsC f
    have hdrec₂ : ∀ r : Fin (ι.ctors s₀ ⟨c', hc'⟩).nrecFields,
        Val.Rep E Γ (vrec[r.val]'(hrec₂.symm ▸ r.isLt)) (recC r) := fun r => by
      simp only [vrec, Array.getElem_extract]
      simpa [cargs, hnp, hcden.ordinarySize] using hdrecC r
    obtain ⟨ihs, s₃, hihs, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r1, s₄, hr1, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r2, s₅, hr2, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r3, s₆, hr3, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨hs₃, hihsSz, hihsGet⟩ := mapMStore_eq_some hst2 (fun idx _ sa sb hsa hstep => by
      split at hstep
      · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
        obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
        exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
      · exact ih.eval_inv hsa hstep) hihs
    have hihsSz' : ihs.size = (ι.ctors s₀ ⟨c', hc'⟩).nrecFields := by
      simpa [hcden.recursiveSize] using hihsSz
    have hallIhs : ∀ r : Fin (ι.ctors s₀ ⟨c', hc'⟩).nrecFields,
        ∃ ri : Expr ζ ℓ vctx.size,
          Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
          ∀ T, E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
            η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) : T →
            E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
              η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) ≡ ri : T := by
      intro r
      have hr_lt : r.val < ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive.size := by
        rw [hcden.recursiveSize]; exact r.isLt
      obtain ⟨sa, _, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
      simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
      have hrfden := hcden.recursive r
      have hr_get : vrec[r.val]! = vrec[r.val]'(hrec₂.symm ▸ r.isLt) :=
        getElem!_pos vrec r.val (hrec₂.symm ▸ r.isLt)
      rw [hr_get] at hstep_r
      split at hstep_r
      · rename_i hempty
        simp only [Array.isEmpty_iff_size_eq_zero] at hempty
        have har0 : (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r = 0 := by
          have hsz := hrfden.tele.size
          rw [hempty] at hsz; omega
        obtain ⟨ihIs, sb, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
        obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
        have hρfds := EnvRep.of_reverse_append hls hdls hps hdps hfds₂ hdfds₂
        have hrfEqK : ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields + (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r =
            ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields := by omega
        have hrfIdxDen : ∀ i : Fin (ι.allNindices ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r)),
            KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields)
              ((((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices[i.val]'(
                hrfden.indicesSize.symm ▸ i.isLt))
              (exprCast hrfEqK (((((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).indices i).instSelf η)) := fun i =>
          (hrfden.indices i).heqCast hrfEqK (exprCast_heq hrfEqK _).symm
        obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
          eval_array_sound ih hsa hΓ hrfden.indicesSize hrfIdxDen hρfds hmapIs
        obtain ⟨ri, hri, hdefri⟩ := recrHead_zero_ih_rep hE hΓ hlu hrfden.targetEq
          hls hdls hdl hps hdps hms hdms hmins hdmins hihIsSz hrihIs (hdrec₂ r)
        refine ⟨ri, hihEq ▸ hri, fun T hT => ?_⟩
        have hih_eq := recField_iotaIH_zero (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r) har0 hrfEqK
            (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧) (ps := ps') (ms := ms') (mins := mins')
            (σ := Fin.append ps' fdsC) (r := recC r)
        rw [hih_eq] at hT ⊢
        have hB := hE.inductiveWF η
        have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
          Defeq.recr_inv hT
        have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
        have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
        have hstepIdx : E[Γ] ⊢ .recr η ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
            ps' ms' mins' _ (recC r) ≡
            .recr η ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
            ps' ms' mins' rihIs (recC r) : T :=
          hT₁.symm.conv
            ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
              (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
        exact hstepIdx.trans (hdefri T hstepIdx.right)
      · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins (hdrec₂ r)
          hps hdps hfds₂ hdfds₂
        obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
          hrfden.tele hrfden.indicesSize hrfden.indices
          (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsC (recC r)
        have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
            (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size vfds.size
              (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).target
              (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).tele
              (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices) ihE' := by
          simpa [hden.nlevelsEq, hnp, hms, hmins, hfds₂, hrfden.targetEq] using hihDen
        obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
        refine ⟨ri, hri, fun T hT => ?_⟩
        have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
            snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
          funext j; cases j using Fin.lastCases <;> simp [snocFn]
        rw [hs1, hihEq] at hdefri
        exact hdefri T hT
    choose rihs hrihs hdefihs using hallIhs
    have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl s₀.val) c']'hmi_lt)
        (mins' (.inl s₀) ⟨c', hc'⟩) := by
      simpa [hmi_eq] using hdmins (.inl s₀) ⟨c', hc'⟩
    obtain ⟨hs₄, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₃ hΓ hminRep hfds₂ hdfds₂ hr1
    obtain ⟨hs₅, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ he1 hrec₂ hdrec₂ hr2
    obtain ⟨hs₆, e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he2 hihsSz' hrihs hr3
    obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he3 hlen hsp hfold
    have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
        E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
      intro T hT
      have h1 := (Frame.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
        (fun hm => (hdefmaj _ hm).trans (hrmajCtor _ (hdefmaj _ hm).right)) hT
      have h2 := WHRed.iota_defeq hE hΓ h1.right
      have h3 := apps_congr_defeq
        (fun h => apps_congr_defeq (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
        (fun i {_} h => hdefihs i _ h) h2.right
      have h4 := apps_congr_defeq (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
      exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
    have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
      have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
      h1.trans (hdefr' T h1.right)
    obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
    exact ⟨r, hr, fun T hT =>
      (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
        (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩

private theorem whnf_recr_primary_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {s₀ : Fin ι.nsorts}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vOrig : Val} {eOrig : Expr ζ ℓ vctx.size}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {is' : Fin (ι.nindices s₀) → Expr ζ ℓ vctx.size} {maj' : Expr ζ ℓ vctx.size}
    {sp' : List (Expr ζ ℓ vctx.size)} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx)
    (hvOrigRep : Val.Rep E Γ vOrig eOrig)
    (hOrigDef : ∀ T, E[Γ] ⊢ eOrig : T →
      E[Γ] ⊢ eOrig ≡ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.nindices s₀)
    (hdis : ∀ i : Fin (ι.nindices s₀), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ eOrig : T)
    (hw : whnfRecrPrimaryRun kE ka ℓ fuel unfoldDelta vctx vOrig pos s₀.val fls fl vps vms vmins vis vmaj vsp kI st = .ok (w, st')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ eOrig : T → E[Γ] ⊢ eOrig ≡ r : T := by
  obtain ⟨T0, hT0_orig⟩ := ht0
  have hT0 : E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T0 :=
    (hOrigDef T0 hT0_orig).right
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  unfold whnfRecrPrimaryRun at hw
  split at hw
  · -- Primary K-like reduction (Theorem 2.9)
    rename_i hkCond
    simp only [Bool.and_eq_true, beq_iff_eq] at hkCond
    obtain ⟨hkFlag, hs0eq⟩ := hkCond
    have hs_eq : s₀ = ⟨0, by omega⟩ := Fin.ext hs0eq
    unfold KInductive.isK at hkFlag
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hkFlag
    obtain ⟨⟨⟨hctSz1, _⟩, hlev0⟩, hct0⟩ := hkFlag
    have hs0_lt : 0 < kI.ctors.size := by omega
    simp only [Array.getElem?_eq_getElem hs0_lt, Bool.and_eq_true, beq_iff_eq] at hct0
    obtain ⟨hnc1, hc0Prop⟩ := hct0
    have hc0_lt_k : 0 < (kI.ctors[0]'hs0_lt).size := by omega
    simp only [Array.getElem?_eq_getElem hc0_lt_k, Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc0Prop
    obtain ⟨hord0, hrec0⟩ := hc0Prop
    have hs0_sig : 0 < ι.nsorts := by rw [← hden.ctorsSize]; exact hs0_lt
    have hs_eq' : s₀ = ⟨0, hs0_sig⟩ := Fin.ext hs0eq
    subst hs_eq'
    have hc0_lt : 0 < ι.nctors ⟨0, hs0_sig⟩ := by rw [← hden.ctorsRow ⟨0, hs0_sig⟩, hnc1]; omega
    let c₀ : Fin (ι.nctors ⟨0, hs0_sig⟩) := ⟨0, hc0_lt⟩
    have hcden := hden.ctors ⟨0, hs0_sig⟩ c₀
    have hnf0 : (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields = 0 := by rw [← hcden.ordinarySize]; exact hord0
    have hnr0 : (ι.ctors ⟨0, hs0_sig⟩ c₀).nrecFields = 0 := by rw [← hcden.recursiveSize]; exact hrec0
    simp only [Array.getElem?_eq_getElem hs0_lt, Option.bind_some, Array.getElem?_eq_getElem hc0_lt_k] at hw
    cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
        ((kI.ctors[0]'hs0_lt)[0]'hc0_lt_k).targetIndices st with
    | error _ => rw [hci] at hw; cases hw
    | «ok» pA =>
      rw [hci] at hw; dsimp only at hw
      have hstA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hst hci
      cases hconvA : all2ArrStore (convM kE ka ℓ fuel vctx) vis pA.1 pA.2 with
      | mk eqOk stB =>
        rw [hconvA] at hw; dsimp only at hw
        have hstB := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres _ _ _ hstA hconvA
        cases eqOk with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hw
          split at hw <;> cases hw
          exact ⟨_, hvOrigRep, fun _ h => h⟩
        | true =>
          simp only [↓reduceIte] at hw
          have hmi_eq : kI.minorIdx (.inl 0) 0 = ι.minorIdx (.inl ⟨0, hs0_sig⟩) c₀ :=
            hden.minorIdx_eq (.inl ⟨0, hs0_sig⟩) c₀
          have hmi_lt : kI.minorIdx (.inl 0) 0 < vmins.size := by
            rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl ⟨0, hs0_sig⟩) c₀
          rw [Array.getElem?_eq_getElem hmi_lt] at hw; dsimp only at hw
          obtain ⟨v', s₂, hfold, hw'⟩ := storeM_bind_eq_some hw
          have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl 0) 0]'hmi_lt) (mins' (.inl ⟨0, hs0_sig⟩) c₀) := by
            simpa [hmi_eq] using hdmins (.inl ⟨0, hs0_sig⟩) c₀
          obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hstB hΓ hminRep hlen hsp hfold
          have hB := hE.inductiveWF η
          have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
          have hpsu p := hB.paramType_conv p hps₁
          have hisu i := hB.indexType_conv i hps₁ his₁
          have hlevEq : (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} = .zero := by
            obtain ⟨rlI, hrlI, heqI⟩ := hden.level
            have h0 : (E.get η).block.level = .zero := by
              rw [← heqI]
              exact kLevelEq_sound (by rw [← hden.nlevelsEq]; exact hlev0) hrlI .zero
            rw [h0]; rfl
          have hindProp : E[Γ] ⊢ .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' : .prop := by
            have h2 : E[Γ] ⊢ .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps₁ is₁ ≡
                .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' : .sort ((E.get η).block.level{fun j => ⟦rls j⟧}) :=
              Defeq.indDF hps₁ his₁
            rw [hlevEq] at h2; exact h2.right
          have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' :=
            (TypeEq.ofDefEq (Defeq.indDF hps₁ his₁)).conv (by simpa [Inductive.sortType_inl] using hmaj₁.right)
          have hρps : EnvRep E Γ (VEnv.mk fls vps.toList.reverse) rls
              (Fin.append ps' (fun f : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields => absurd f.isLt (by omega))) := by
            refine .mk (by simp [hls]) (by simpa using hdls) (by simp [hps, hnf0]) fun idx hidx => ?_
            simp only [VEnv.values_mk, List.getElem_reverse, Array.length_toList, Array.getElem_toList]
            have hv : (⟨ι.nparams + (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields - 1 - idx, by omega⟩ :
                Var (ι.nparams + (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields)) =
                Fin.castAdd _ ⟨ι.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
            rw [hv, Fin.append_left]
            simpa [hps, hnf0] using hdps ⟨ι.nparams - 1 - idx, by omega⟩
          obtain ⟨hctorIsSz, _, rctorIs, hrctorIs, hdefCtorIs⟩ :=
            eval_array_sound ih hst hΓ hcden.targetSize hcden.targetIndices hρps hci
          let fds0 : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields → Expr ζ ℓ vctx.size := fun f => absurd f.isLt (by omega)
          let rec0 : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nrecFields → Expr ζ ℓ vctx.size := fun f => absurd f.isLt (by omega)
          have hctorTy0 : E[Γ] ⊢ .ctor η ⟨0, hs0_sig⟩ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
              .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' (fun i =>
                ((((E.get η).block.ctors ⟨0, hs0_sig⟩ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                  (Fin.append ps' fds0)) :=
            Defeq.ctorDF
              (fds₁ := fds0) (fds₂ := fds0) (recFds₁ := rec0) (recFds₂ := rec0)
              (fieldLevels := fun f => absurd f.isLt (by omega))
              (recFieldLevels := fun f => absurd f.isLt (by omega))
              hpsu (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
              (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
              (Defeq.indDF hpsu fun i =>
                (hB.targetIndex_congr ⟨0, hs0_sig⟩ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
                  (fun f => absurd f.isLt (by omega))).left)
          obtain ⟨_, _, hconvIdx⟩ := all2ArrStore_eq_true hstA
            (fun _ _ _ _ _ h1 h2 => ih.conv_inv h1 h2) hconvA
          have hisEq : ∀ i : Fin (ι.nindices ⟨0, hs0_sig⟩),
              E[Γ] ⊢ is' i ≡
                ((((E.get η).block.ctors ⟨0, hs0_sig⟩ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                  (Fin.append ps' fds0) :
                (E.get η).block.indexType (fun j => ⟦rls j⟧) ⟨0, hs0_sig⟩ ps' is' i := by
            intro i
            have hti := (hB.targetIndex_congr ⟨0, hs0_sig⟩ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
              (fun f => absurd f.isLt (by omega))).left
            have h1 := hdefCtorIs i _ hti
            obtain ⟨sc1, _, hsc1, _, hci'⟩ := hconvIdx i.val (by omega) (by omega)
            have hc := ih.conv hsc1 hΓ hctx (hdis i) (hrctorIs i) (hisu i) h1.right hci'
            exact hc.trans (Defeq.retype hE hΓ h1.symm hc.right)
          have hctorTy : E[Γ] ⊢ .ctor η ⟨0, hs0_sig⟩ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
              .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' :=
            (TypeEq.ofDefEq (Defeq.indDF hpsu hisEq)).symm.conv hctorTy0
          have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
              E[Γ] ⊢ .recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inl ⟨0, hs0_sig⟩) c₀ : T := by
            intro T hT
            have hkl' := WHRed.klike_defeq hE hΓ hindProp hmajTy hctorTy hT
            have hiota0 : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨0, hs0_sig⟩ c₀ fds0 rec0 = mins' (.inl ⟨0, hs0_sig⟩) c₀ := by
              unfold Inductive.iotaRhs
              rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
            rwa [hiota0] at hkl'
          have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
              E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
            have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
            h1.trans (hdefr' T h1.right)
          obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw'
          exact ⟨r, hr, fun T hT =>
            (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
              (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩
  · -- Non-K-like: structure η on unreduced non-constructor major, otherwise WHNF major premise
    split at hw
    · -- Primary structure η reduction before WHNF (removable check #10, matching `nbe.rs:3446`)
      rename_i hstCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
      obtain ⟨⟨⟨hist, hs0eq⟩, _⟩, _⟩ := hstCond
      obtain ⟨hs0, hc0, hns1, hstS⟩ := KInductive.isStructure_sound hden hist
      have hs_eq : s₀ = ⟨0, hs0⟩ := Fin.ext hs0eq
      subst hs_eq
      have hct0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0
      have hc0' : 0 < (kI.ctors[0]'hct0).size := by rw [hden.ctorsRow ⟨0, hs0⟩]; exact hc0
      have hmi0 : 0 < vmins.size := by
        have := ι.minorIdx_lt (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
        simp only [IndSig.minorIdx, IndSig.primaryMinorOffset] at this; omega
      simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
        Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hmi0] at hw
      obtain ⟨r1, s₃, hr1, hw⟩ := storeM_bind_eq_some hw
      obtain ⟨v', s₄, hfold, hw⟩ := storeM_bind_eq_some hw
      have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
      have hminRep : Val.Rep E Γ (vmins[0]'hmi0) (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩) := by
        have := hdmins (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
        simpa [IndSig.minorIdx, IndSig.primaryMinorOffset] using this
      let projs := Array.ofFn fun f : Fin (kI.ctors[0][0]).ordinary.size =>
        Val.neutral (.structProj pos 0 f.val fls vps vmaj) []
      have hprojsSz : projs.size = (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields := by
        simp [projs, hcden.ordinarySize]
      have hprojsRep : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
          Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt))
            (hstS.projTerm η (fun j => ⟦rls j⟧) ps' f maj') := by
        intro f
        simp only [projs, Array.getElem_ofFn]
        exact .neutral (sp' := []) (.structProj hs0 hns1 hstS f.isLt hlu hls hdls hps hdps hdmaj) rfl
          (fun _ hi => absurd hi (by simp))
      obtain ⟨hs₃, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hst hΓ hminRep hprojsSz hprojsRep hr1
      obtain ⟨hs₄, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₃ hΓ he1 hlen hsp hfold
      have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
          E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e1 : T := by
        intro T hT
        have h2 := WHRed.structIota_defeq hstS hE hΓ hT
        have hnr0 : (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nrecFields = 0 :=
          Fin.eq_zero_of_isEmpty (hstS.no_recursive _ _)
        have hiota_eq : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨0, hs0⟩ ⟨0, hc0⟩
            (fun f => hstS.projTerm η (fun j => ⟦rls j⟧) ps' f maj') hstS.recursive =
            (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩).apps
              (fun f => hstS.projTerm η (fun j => ⟦rls j⟧) ps' f maj') := by
          unfold Inductive.iotaRhs
          rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0]
        rw [hiota_eq] at h2
        exact h2.trans (hdef1 T h2.right)
      have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
          E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
        have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
        h1.trans (hdefr' T h1.right)
      obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₄ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
      exact ⟨r, hr, fun T hT =>
        (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
          (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩
    · -- WHNF the major premise
      exact whnf_recr_primary_whnf hE ih hst hΓ hctx hvOrigRep hOrigDef hlu hden hls hdls hdl
        hps hdps hms hdms hmins hdmins hdmaj hlen hsp hT0 hrecTy hw

private abbrev whnfRecrAuxStructRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (vctx : VCtx)
    (vOrig : Val) (pos a : Nat) (fls : Array FLevel) (fl : FLevel)
    (vps vms vmins : Array Val) (vmaj : Val) (rest : List Val)
    (kI : KInductive) (kaux : KAuxSort) (kIa : KInductive) : StoreM Val :=
  match (kIa.ctors[0]?.bind (·[0]?) : Option KCtor),
        (kaux.ctors[0]? : Option KAuxCtor),
        (vmins[kI.minorIdx (.inr a) 0]? : Option Val) with
  | some kcA, some kac, some vmin =>
    if kcA.ordinary.size == kac.ctorNfields && kac.ctorNrecFields == 0 then do
      let auxLs := kaux.levels.map (fun l : FLevel => l.inst fls)
      let vauxPs ← mapMStore
        (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) kaux.params
      let projs := Array.ofFn fun f : Fin kcA.ordinary.size =>
        Val.neutral (.structProj kaux.containerPos 0 f.val auxLs vauxPs vmaj) []
      let psRev := vps.toList.reverse
      let fdsRev := projs.toList.reverse
      let msRev := vms.toList.reverse
      let minsRev := vmins.toList.reverse
      let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
        let fp := kac.ihFieldPos[idx]
        let target ← StoreM.ofOption kac.ihTarget[idx.val]?
        let tele ← StoreM.ofOption kac.ihTele[idx.val]?
        let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
        let r ← StoreM.ofOption projs[fp]?
        if tele.isEmpty then
          let ihIs ← mapMStore
            (evalM kE ka ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev))) idxs
          pure (Val.neutral (.head (.recr pos target fls fl))
            ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
        else
          let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
            vms.size vmins.size projs.size target tele idxs
          let ihEnv := VEnv.mk (fls.push fl)
            (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
          evalM kE ka ℓ fuel ihExpr ihEnv)
        (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
      let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin projs
      let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 ihs
      let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r2 rest
      whnfM kE ka ℓ fuel unfoldDelta vctx v'
    else pure vOrig
  | _, _, _ => pure vOrig

private abbrev whnfRecrAuxWhnfRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (vctx : VCtx)
    (vOrig : Val) (pos a : Nat) (fls : Array FLevel) (fl : FLevel)
    (vps vms vmins : Array Val) (vmaj : Val) (rest : List Val)
    (kI : KInductive) (kaux : KAuxSort) (kIa : KInductive) : StoreM Val := do
  let maj' ← whnfM kE ka ℓ fuel true vctx vmaj
  match maj' with
  | .neutral (.head (.ctor cPos cSort c _)) spC =>
    if cPos == kaux.containerPos && cSort == kaux.sort then
      match kaux.ctors[c]?, vmins[kI.minorIdx (.inr a) c]? with
      | some kac, some vmin =>
        let npA := kIa.params.size
        let nfA := kac.ctorNfields
        let nrA := kac.ctorNrecFields
        if spC.length == npA + nfA + nrA then do
          let cargs := Array.mk spC.reverse
          let vfds := cargs.extract npA (npA + nfA)
          let vrec := cargs.extract (npA + nfA) (npA + nfA + nrA)
          let psRev := vps.toList.reverse
          let fdsRev := vfds.toList.reverse
          let recRev := vrec.toList.reverse
          let msRev := vms.toList.reverse
          let minsRev := vmins.toList.reverse
          let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
            let fp := kac.ihFieldPos[idx]
            let target ← StoreM.ofOption kac.ihTarget[idx.val]?
            let tele ← StoreM.ofOption kac.ihTele[idx.val]?
            let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
            let r ← StoreM.ofOption (if fp < vfds.size then vfds[fp]? else vrec[fp - vfds.size]?)
            if tele.isEmpty then
              let ihIs ← mapMStore
                (evalM kE ka ℓ fuel · (VEnv.mk fls (recRev ++ fdsRev ++ psRev))) idxs
              pure (Val.neutral (.head (.recr pos target fls fl))
                ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
            else
              let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                vms.size vmins.size (vfds.size + vrec.size) target tele idxs
              let ihEnv := VEnv.mk (fls.push fl)
                (recRev ++ fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
              evalM kE ka ℓ fuel ihExpr ihEnv)
            (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
          let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin vfds
          let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 vrec
          let r3 ← foldlMStore (applyM kE ka ℓ fuel) r2 ihs
          let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r3 rest
          whnfM kE ka ℓ fuel unfoldDelta vctx v'
        else pure vOrig
      | _, _ => pure vOrig
    else pure vOrig
  | _ => pure vOrig

private abbrev whnfRecrAuxRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (vctx : VCtx)
    (vOrig : Val) (pos a : Nat) (fls : Array FLevel) (fl : FLevel)
    (vps vms vmins vis : Array Val) (vmaj : Val) (rest : List Val)
    (kI : KInductive) (kaux : KAuxSort) (kIa : KInductive) : StoreM Val := fun st0 =>
  let (kHit?, st1) : Option Val × Store :=
    match kIa.ctors[kaux.sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match kaux.ctors[0]? with
        | some kac =>
          let auxLs := kaux.levels.map (FLevel.inst fls)
          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
              kac.ihFieldPos.isEmpty &&
              kLevelEq ℓ (kIa.level.inst auxLs) .zero then
            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                kaux.params st0 with
            | .ok (vauxPs, stA) =>
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                  kcA.targetIndices stA with
              | .ok (ctorIs, stB) =>
                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel vctx) vis ctorIs stB
                if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                else (none, stC)
              | .error hf => (none, { stA with hitFuel := stA.hitFuel || hf })
            | .error hf => (none, { st0 with hitFuel := st0.hitFuel || hf })
          else (none, st0)
        | none => (none, st0)
      else (none, st0)
    | none => (none, st0)
  match kHit? with
  | some vmin =>
    (do
      let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vmin rest
      whnfM kE ka ℓ fuel unfoldDelta vctx v') st1
  | none =>
    if kIa.isStructure && kaux.sort == 0 &&
        !kLevelEq ℓ (kIa.level.inst (kaux.levels.map (fun l : FLevel => l.inst fls))) .zero &&
        !vmaj.isCtorHead then
      whnfRecrAuxStructRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a fls fl vps vms vmins vmaj rest kI kaux kIa st1
    else
      whnfRecrAuxWhnfRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a fls fl vps vms vmins vmaj rest kI kaux kIa st1

private theorem whnfRecrAux_kHit_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel a : Nat} {vctx : VCtx} {fls : Array FLevel} {vps vmins vis : Array Val}
    {kI : KInductive} {kaux : KAuxSort} {kIa : KInductive}
    {st0 st1 : Store} {kHit? : Option Val}
    (ih : FuelSound kE ka E ℓ fuel) (hst0 : StoreInv E ℓ st0)
    (h : (match kIa.ctors[kaux.sort]? with
      | some ctors =>
        if ctors.size == 1 then
          let kcA := ctors[0]!
          match kaux.ctors[0]? with
          | some kac =>
            let auxLs := kaux.levels.map (FLevel.inst fls)
            if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
                kac.ihFieldPos.isEmpty &&
                kLevelEq ℓ (kIa.level.inst auxLs) .zero then
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                  kaux.params st0 with
              | .ok (vauxPs, stA) =>
                match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                    kcA.targetIndices stA with
                | .ok (ctorIs, stB) =>
                  let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel vctx) vis ctorIs stB
                  if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                  else (none, stC)
                | .error hf => (none, { stA with hitFuel := stA.hitFuel || hf })
              | .error hf => (none, { st0 with hitFuel := st0.hitFuel || hf })
            else (none, st0)
          | none => (none, st0)
        else (none, st0)
      | none => (none, st0)) = (kHit?, st1)) :
    StoreInv E ℓ st1 := by
  split at h; swap; · cases h; exact hst0
  rename_i ctors _
  split at h; swap; · cases h; exact hst0
  split at h; swap; · cases h; exact hst0
  rename_i kac _
  dsimp only at h
  by_cases hcond : (ctors[0]!.ordinary.isEmpty && ctors[0]!.recursive.isEmpty && kac.ihFieldPos.isEmpty &&
      kLevelEq ℓ (kIa.level.inst (kaux.levels.map (FLevel.inst fls))) .zero) = true
  · simp only [hcond, ↓reduceIte] at h
    cases hvp : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) kaux.params st0 with
    | error _ => rw [hvp] at h; cases h; exact hst0
    | «ok» pA =>
      rw [hvp] at h; dsimp only at h
      have hstA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pA.1 st0 pA.2 hst0 hvp
      cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk (kaux.levels.map (FLevel.inst fls)) pA.1.toList.reverse))
          _ pA.2 with
      | error _ => rw [hci] at h; cases h; exact hstA
      | «ok» pB =>
        rw [hci] at h; dsimp only at h
        have hstB := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pB.1 pA.2 pB.2 hstA hci
        cases hc : all2ArrStore (convM kE ka ℓ fuel vctx) vis pB.1 pB.2 with
        | mk b stC =>
          rw [hc] at h; dsimp only at h
          have hstC := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres b pB.2 stC hstB hc
          split at h <;> (cases h; exact hstC)
  · simp only [hcond] at h; cases h; exact hst0

private theorem whnfRecrAux_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel pos a : Nat} {unfoldDelta : Bool} {vctx : VCtx} {vOrig : Val}
    {fls : Array FLevel} {fl : FLevel} {vps vms vmins vis : Array Val}
    {vmaj : Val} {rest : List Val} {kI : KInductive} {kaux : KAuxSort} {kIa : KInductive}
    (ih : FuelSound kE ka E ℓ fuel) :
    StorePres (StoreInv E ℓ) (whnfRecrAuxRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a fls fl vps vms vmins vis vmaj rest kI kaux kIa) := by
  refine ⟨fun w st st' hst hw => ?_⟩
  unfold whnfRecrAuxRun at hw
  cases hk : (match kIa.ctors[kaux.sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match kaux.ctors[0]? with
        | some kac =>
          let auxLs := kaux.levels.map (FLevel.inst fls)
          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
              kac.ihFieldPos.isEmpty &&
              kLevelEq ℓ (kIa.level.inst auxLs) .zero then
            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                kaux.params st with
            | .ok (vauxPs, stA) =>
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                  kcA.targetIndices stA with
              | .ok (ctorIs, stB) =>
                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel vctx) vis ctorIs stB
                if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                else (none, stC)
              | .error hf => (none, { stA with hitFuel := stA.hitFuel || hf })
            | .error hf => (none, { st with hitFuel := st.hitFuel || hf })
          else (none, st)
        | none => (none, st)
      else (none, st)
    | none => (none, st)) with
  | mk kHit? st1 =>
    rw [hk] at hw; dsimp only at hw
    have hst1 := whnfRecrAux_kHit_inv ih hst hk
    cases kHit? with
    | some vmin =>
      dsimp only at hw
      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w st1 st' hst1 hw
    | none =>
      dsimp only at hw
      by_cases hstC : (kIa.isStructure && kaux.sort == 0 &&
          !kLevelEq ℓ (kIa.level.inst (kaux.levels.map (fun l : FLevel => l.inst fls))) .zero &&
          !vmaj.isCtorHead) = true
      · simp only [hstC, ↓reduceIte] at hw
        unfold whnfRecrAuxStructRun at hw
        cases hkc : kIa.ctors[0]?.bind (·[0]?) with
        | none => rw [hkc] at hw; cases hw; exact hst1
        | some kcA =>
          cases hkac : kaux.ctors[0]? with
          | none => rw [hkc, hkac] at hw; cases hw; exact hst1
          | some kac =>
            cases hmin : vmins[kI.minorIdx (.inr a) 0]? with
            | none => rw [hkc, hkac, hmin] at hw; cases hw; exact hst1
            | some vmin =>
              rw [hkc, hkac, hmin] at hw; dsimp only at hw
              by_cases hsz : (kcA.ordinary.size == kac.ctorNfields && kac.ctorNrecFields == 0) = true
              · simp only [hsz, ↓reduceIte] at hw
                obtain ⟨vauxPs, s2, hvp, hw⟩ := storeM_bind_eq_some hw
                have hs2 := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres vauxPs st1 s2 hst1 hvp
                obtain ⟨ihs, s3, hihs, hw⟩ := storeM_bind_eq_some hw
                have hs3 := (StorePres.mapMStore fun _ => by store_pres ih).pres ihs s2 s3 hs2 hihs
                obtain ⟨r1, s4, hr1, hw⟩ := storeM_bind_eq_some hw
                have hs4 := (StorePres.foldlMStore fun _ _ => ih.apply_pres _ _).pres r1 s3 s4 hs3 hr1
                obtain ⟨r2, s5, hr2, hw⟩ := storeM_bind_eq_some hw
                have hs5 := (StorePres.foldlMStore fun _ _ => ih.apply_pres _ _).pres r2 s4 s5 hs4 hr2
                obtain ⟨v', s6, hf, hw⟩ := storeM_bind_eq_some hw
                exact ih.whnf_inv ((StorePres.foldrSpineMStore ih.apply_pres).pres v' s5 s6 hs5 hf) hw
              · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact hst1
      · simp only [hstC, Bool.false_eq_true, ↓reduceIte] at hw
        unfold whnfRecrAuxWhnfRun at hw
        obtain ⟨majRaw, s2, hmajW, hw⟩ := storeM_bind_eq_some hw
        have hs2 := ih.whnf_inv hst1 hmajW
        cases majRaw with
        | neutral hh spC =>
          cases hh with
          | head kh =>
            cases kh with
            | ctor cPos cSort c cfls =>
              dsimp only at hw
              by_cases hc : (cPos == kaux.containerPos && cSort == kaux.sort) = true
              · simp only [hc, ↓reduceIte] at hw
                cases hkac : kaux.ctors[c]? with
                | none => rw [hkac] at hw; cases hw; exact hs2
                | some kac =>
                  cases hmin : vmins[kI.minorIdx (.inr a) c]? with
                  | none => rw [hkac, hmin] at hw; cases hw; exact hs2
                  | some vmin =>
                    rw [hkac, hmin] at hw; dsimp only at hw
                    by_cases hlen : (spC.length == kIa.params.size + kac.ctorNfields + kac.ctorNrecFields) = true
                    · simp only [hlen, ↓reduceIte] at hw
                      obtain ⟨ihs, s3, hihs, hw⟩ := storeM_bind_eq_some hw
                      have hs3 := (StorePres.mapMStore fun _ => by store_pres ih).pres ihs s2 s3 hs2 hihs
                      obtain ⟨r1, s4, hr1, hw⟩ := storeM_bind_eq_some hw
                      have hs4 := (StorePres.foldlMStore fun _ _ => ih.apply_pres _ _).pres r1 s3 s4 hs3 hr1
                      obtain ⟨r2, s5, hr2, hw⟩ := storeM_bind_eq_some hw
                      have hs5 := (StorePres.foldlMStore fun _ _ => ih.apply_pres _ _).pres r2 s4 s5 hs4 hr2
                      obtain ⟨r3, s6, hr3, hw⟩ := storeM_bind_eq_some hw
                      have hs6 := (StorePres.foldlMStore fun _ _ => ih.apply_pres _ _).pres r3 s5 s6 hs5 hr3
                      obtain ⟨v', s7, hf, hw⟩ := storeM_bind_eq_some hw
                      exact ih.whnf_inv ((StorePres.foldrSpineMStore ih.apply_pres).pres v' s6 s7 hs6 hf) hw
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact hs2
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact hs2
            | _ => cases hw; exact hs2
          | _ => cases hw; exact hs2
        | _ => cases hw; exact hs2

private theorem auxCtor_iotaIH_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c₀ : Fin (ι.auxNctors a)}
    {r : Fin (ι.auxCtors a c₀).nIhs} {m : Nat}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {fds : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ n}
    {sub0 : Fin (ι.nparams + m) → Expr ζ ℓ n}
    (haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields = ι.nparams + m)
    (hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
      ι.nparams + m + (ι.auxCtors a c₀).ihArity r)
    (hsub : sub0 ≍ Fin.append (Fin.append ps fds) recFds) :
    Ctx.lam
      (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) ls l
        (fun i => (ps i).wkN ((ι.auxCtors a c₀).ihArity r))
        (fun t => (ms t).wkN ((ι.auxCtors a c₀).ihArity r))
        (fun t c => (mins t c).wkN ((ι.auxCtors a c₀).ihArity r))
        (fun i => Expr.subst (Subst.liftN sub0 ((ι.auxCtors a c₀).ihArity r))
          (InstLevel.inst ls (exprCast hbEq (Expr.instSelf η ((((E.get η).block.auxSorts a).ctors c₀).ihIndices r i)))))
        ((Fin.append fds recFds ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
      (Ctx.substN sub0 ((ι.auxCtors a c₀).ihArity r)
        (InstLevel.inst ls (ctxCast haEq hbEq (Ctx.instSelf η ((((E.get η).block.auxSorts a).ctors c₀).ihTele r))))) =
    (((E.get η).block.auxSorts a).ctors c₀).iotaIH η ls l ps ms mins fds recFds r := by
  unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
  have hsubLift : Subst.liftN sub0 ((ι.auxCtors a c₀).ihArity r) ≍
      Subst.liftN (Fin.append (Fin.append ps fds) recFds) ((ι.auxCtors a c₀).ihArity r) :=
    congr(Subst.liftN (m := $(haEq.symm)) $hsub _)
  have h1 : Ctx.substN sub0 ((ι.auxCtors a c₀).ihArity r)
        ((ctxCast haEq hbEq (((((E.get η).block.auxSorts a).ctors c₀).ihTele r).instSelf η)){ls}) =
      Ctx.substN (Fin.append (Fin.append ps fds) recFds) ((ι.auxCtors a c₀).ihArity r)
        ((((((E.get η).block.auxSorts a).ctors c₀).ihTele r).instSelf η){ls}) :=
    eq_of_heq (congr(Ctx.substN (m := $(haEq.symm)) $hsub _
      $(ctxCast_instL_heq haEq hbEq ls (((((E.get η).block.auxSorts a).ctors c₀).ihTele r).instSelf η))))
  have h2 : (fun i => Expr.subst
        (Subst.liftN sub0 ((ι.auxCtors a c₀).ihArity r))
        (InstLevel.inst ls (exprCast hbEq (((((E.get η).block.auxSorts a).ctors c₀).ihIndices r i).instSelf η)))) =
      (fun i => Expr.subst
        (Subst.liftN (Fin.append (Fin.append ps fds) recFds) ((ι.auxCtors a c₀).ihArity r))
        (InstLevel.inst ls (((((E.get η).block.auxSorts a).ctors c₀).ihIndices r i).instSelf η))) := by
    funext i
    exact eq_of_heq (congr(Expr.subst (m := $(hbEq.symm)) $hsubLift
      $(exprCast_instL_heq hbEq ls (((((E.get η).block.auxSorts a).ctors c₀).ihIndices r i).instSelf η))))
  rw [h1, h2]

private theorem whnf_recr_aux_struct_ihCongr {ζ : Sigs} {E : Env ζ} {ℓ n pos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ n} {maj' : Expr ζ ℓ n} {Th : Expr ζ ℓ n}
    {hc0_aux : 0 < ι.auxNctors a}
    {ha_lt : a.val < kI.auxSorts.size} {hac0 : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size}
    {hst_a : (E.get ((E.get η).block.auxSorts a).head).block.IsStructure
      ((E.get η).block.auxSorts a).sort ((⟨0, hc0_aux⟩ : Fin (ι.auxNctors a)).cast ((E.get η).block.auxSorts a).nctors_eq.symm)}
    {projExprs : Fin (ι.auxCtors a ⟨0, hc0_aux⟩).ctorNfields → Expr ζ ℓ n}
    {rec0 : Fin (ι.auxCtors a ⟨0, hc0_aux⟩).ctorNrecFields → Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hrecTy : E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : Th)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hnr0 : (ι.auxCtors a ⟨0, hc0_aux⟩).ctorNrecFields = 0)
    (hprojCongr : ∀ (f : Fin (ι.auxCtors a ⟨0, hc0_aux⟩).ctorNfields) {T},
      E[Γ] ⊢ hst_a.projTerm ((E.get η).block.auxSorts a).head
        ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
        ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
        (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ⟨0, hc0_aux⟩).1.symm) maj' : T →
      E[Γ] ⊢ hst_a.projTerm ((E.get η).block.auxSorts a).head
        ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
        ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
        (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ⟨0, hc0_aux⟩).1.symm) maj' ≡ projExprs f : T) :
    ∀ (r : Fin (ι.auxCtors a ⟨0, hc0_aux⟩).nIhs) {T},
      E[Γ] ⊢ (((E.get η).block.auxSorts a).ctors ⟨0, hc0_aux⟩).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
        (fun f => hst_a.projTerm ((E.get η).block.auxSorts a).head
          ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
          ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
          (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ⟨0, hc0_aux⟩).1.symm) maj') rec0 r : T →
      E[Γ] ⊢ (((E.get η).block.auxSorts a).ctors ⟨0, hc0_aux⟩).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
        (fun f => hst_a.projTerm ((E.get η).block.auxSorts a).head
          ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
          ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
          (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ⟨0, hc0_aux⟩).1.symm) maj') rec0 r ≡
        (((E.get η).block.auxSorts a).ctors ⟨0, hc0_aux⟩).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
          projExprs rec0 r : T := by
  let aux := (E.get η).block.auxSorts a
  let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_aux⟩
  have hauxden := hden.auxSorts a
  have hacden := hauxden.ctors c₀
  have harity_eq := aux.ctorArity_eq c₀
  have hB := hE.inductiveWF η
  have hB_a := hB.auxInductiveWF a
  let trueProjs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n := fun f =>
    hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
      ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
      (f.cast harity_eq.1.symm) maj'
  intro r T hT
  have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
    rw [hacden.ihTeleSize]; exact r.isLt
  have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
    rw [hacden.ihIndicesSize]; exact r.isLt
  have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
  have hpsu p := hB.paramType_conv p hps₁
  have hauxPs q := hB.auxParams_typed a q hpsu
  have hmaj_ty : E[Γ] ⊢ maj' : .ind aux.head aux.sort
      ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
      ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices := by
    have ⟨ps₂, _, _, is₂, _, _, hps₂, _, _, _, hmaj₂, _, _⟩ := Defeq.recr_inv hrecTy
    have his₂ : (fun i => is₂ (i.cast aux.nindices_eq)) = hst_a.indices :=
      funext hst_a.no_indices.elim
    have h2 : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₂ is₂ ≡
        .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
          ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices typ := by
      rw [Inductive.sortType_inr, his₂]
      exact .ofDefEq (Defeq.indDF (hB.auxParams_congr a · hps₂) (fun i => hst_a.no_indices.elim i))
    exact h2.conv hmaj₂.right
  have htf : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
      ∃ Tf, E[Γ] ⊢ trueProjs f ≡ projExprs f : Tf := fun f =>
    let ht := hst_a.projTerm_hasType hB_a (f.cast harity_eq.1.symm) hΓ hauxPs hmaj_ty
    ⟨_, hprojCongr f ht⟩
  have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
      ι.nparams + (ι.auxCtors a c₀).ctorNfields := by dsimp only [c₀]; omega
  have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
      ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by dsimp only [c₀]; omega
  have hteleCast : KTele.Denotes E ι.nlevels
      (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
      (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
      (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
      (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
    (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
  have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
      KExpr.Denotes E ι.nlevels
        (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
        ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
          (hacden.ihIndicesRow r).symm ▸ i.isLt))
        (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
    (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
  obtain ⟨ihE₁, hihDen₁, hihEqAll⟩ := mkRecIHExpr_spec_forall hlu
    hteleCast (hacden.ihIndicesRow r) hidxCast
    (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
  have hihEq₁ := hihEqAll trueProjs (Fin.append trueProjs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
  have hihEq₂ := hihEqAll projExprs (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
  have hnr0' : (ι.auxCtors a c₀).ctorNrecFields = 0 := hnr0
  have hrewrite : ∀ (fds : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n),
      Ctx.lam
        (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
          (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
          (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
          (fun i => Expr.subst (Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r))
            (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
          ((Fin.append fds rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
        (Ctx.substN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r)
          (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
      (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fds rec0 r := fun fds =>
    auxCtor_iotaIH_eq haEq hbEq (Function.hfunext (by rw [hnr0', Nat.add_zero]) fun v₁ v₂ hv => by
      cases v₂ using Fin.addCases with
      | left u =>
        have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0', Nat.add_zero]) hv; simp [this])
        subst h1; simp
      | right rf => exact absurd rf.isLt (by have := hnr0'; omega))
  rw [← hrewrite trueProjs, ← hihEq₁] at hT ⊢
  rw [← hrewrite projExprs, ← hihEq₂]
  refine Defeq.subst_congr_or_eq hE hΓ (fun v => ?_) hT
  cases v using Fin.addCases with
  | left u =>
    cases u using Fin.addCases with
    | left w => exact .inl (by simp)
    | right _ =>
      simp only [Fin.append_left, Fin.append_right]
      generalize (ι.auxCtors a c₀).ihFieldPos r = fp
      cases fp using Fin.addCases with
      | left f =>
        rw [Fin.append_left, Fin.append_left]
        exact .inr (htf f)
      | right rf => exact absurd rf.isLt (by have := hnr0'; omega)
  | right f =>
    cases f using Fin.addCases with
    | left p => exact .inl (by simp)
    | right f' =>
      simp only [Fin.append_right]
      exact .inr (htf f')

private theorem whnf_recr_aux_struct {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested} {kIa : KInductive}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vOrig : Val} {eOrig : Expr ζ ℓ vctx.size}
    {vps vms vmins : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ vctx.size} {maj' : Expr ζ ℓ vctx.size}
    {sp' : List (Expr ζ ℓ vctx.size)} {T0 Th : Expr ζ ℓ vctx.size} {st1 st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst1 : StoreInv E ℓ st1) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx)
    (hvOrigRep : Val.Rep E Γ vOrig eOrig)
    (hOrigDef : ∀ T, E[Γ] ⊢ eOrig : T →
      E[Γ] ⊢ eOrig ≡ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hT0 : E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T0)
    (hrecTy : E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : Th)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (ha_lt : a.val < kI.auxSorts.size)
    (hkIa_den : KInductive.Denotes E ((E.get η).block.auxSorts a).head kIa (E.get ((E.get η).block.auxSorts a).head).block)
    (hist : kIa.isStructure = true)
    (hsort0 : (kI.auxSorts[a.val]'ha_lt).sort = 0)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hw : whnfRecrAuxStructRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a.val fls fl vps vms vmins vmaj vsp kI
      (kI.auxSorts[a.val]'ha_lt) kIa st1 = .ok (w, st')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ eOrig : T → E[Γ] ⊢ eOrig ≡ r : T := by
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  unfold whnfRecrAuxStructRun at hw
  obtain ⟨hs0, hc0, hns1, hstS⟩ := KInductive.isStructure_sound hkIa_den hist
  have hauxSortEq : aux.sort = ⟨0, hs0⟩ := Fin.ext (by rw [← hauxden.sortEq, hsort0])
  have hc0_aux : 0 < ι.auxNctors a := by rw [← aux.nctors_eq, hauxSortEq]; exact hc0
  let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_aux⟩
  have hct0 : 0 < kIa.ctors.size := by rw [hkIa_den.ctorsSize]; exact hs0
  have hc0' : 0 < (kIa.ctors[0]'hct0).size := by rw [hkIa_den.ctorsRow ⟨0, hs0⟩]; exact hc0
  have hac0 : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_aux
  have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
    hden.minorIdx_eq (.inr a) c₀
  have hmi0 : kI.minorIdx (.inr a.val) 0 < vmins.size := by
    rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
  simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
    Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hac0,
    Array.getElem?_eq_getElem hmi0] at hw
  by_cases hszCond : ((kIa.ctors[0][0]).ordinary.size == ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNfields &&
      ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNrecFields == 0) = true; swap
  · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩
  simp only [hszCond, ↓reduceIte] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hszCond
  have hkcAden := hkIa_den.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
  have hacden := hauxden.ctors c₀
  have harity_eq := aux.ctorArity_eq c₀
  have hcsigEq : aux.containerSig.ctors ⟨0, hs0⟩ ⟨0, hc0⟩ =
      aux.containerSig.ctors aux.sort (c₀.cast aux.nctors_eq.symm) :=
    ctors_congr_sort hauxSortEq.symm rfl
  have hnfEq : (kIa.ctors[0][0]).ordinary.size = (ι.auxCtors a c₀).ctorNfields := by
    rw [hkcAden.ordinarySize, hcsigEq]; exact harity_eq.1
  have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by
    rw [← harity_eq.2, ← hcsigEq]
    exact Fin.eq_zero_of_isEmpty (hstS.no_recursive _ _)
  obtain ⟨vauxPs, s₃, hvp, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨ihs, s₄, hihs, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨r1, s₅, hr1, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨r2, s₆, hr2, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
  choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
  have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
      fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
    funext q; unfold Inductive.auxLevels; rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
  obtain ⟨hvauxPsSz, hs₃, rauxPs, hrauxPs, hdefAuxPs⟩ :=
    eval_array_sound ih hst1 hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
  let projs := Array.ofFn fun f : Fin (kIa.ctors[0][0]).ordinary.size =>
    Val.neutral (.structProj (kI.auxSorts[a.val]'ha_lt).containerPos 0 f.val
      ((kI.auxSorts[a.val]'ha_lt).levels.map (fun l : FLevel => l.inst fls)) vauxPs vmaj) []
  let projExprs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ vctx.size := fun f =>
    hstS.projTerm aux.head (fun q => ⟦(rlsAux q).inst rls⟧) rauxPs
      (f.cast (by rw [← hnfEq, hkcAden.ordinarySize])) maj'
  have hprojsSz : projs.size = (ι.auxCtors a c₀).ctorNfields := by simp [projs, hnfEq]
  have hprojsRep : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
      Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt)) (projExprs f) := by
    intro f
    simp only [projs, projExprs, Array.getElem_ofFn]
    exact .neutral (sp' := []) (.structProj hs0 hns1 hstS (by rw [← hkcAden.ordinarySize, hnfEq]; exact f.isLt)
      hauxden.containerLookup (by simp [hauxden.levelsSize])
      (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
      hvauxPsSz hrauxPs hdmaj) rfl (fun _ hi => absurd hi (by simp))
  have hB := hE.inductiveWF η
  have hB_a := hB.auxInductiveWF a
  have hst_a : (E.get aux.head).block.IsStructure aux.sort (c₀.cast aux.nctors_eq.symm) :=
    isStructure_congr_sort hauxSortEq.symm rfl hstS
  let trueProjs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ vctx.size := fun f =>
    hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
      ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
      (f.cast harity_eq.1.symm) maj'
  have hprojCongr : ∀ (f : Fin (ι.auxCtors a c₀).ctorNfields) {T},
      E[Γ] ⊢ trueProjs f : T → E[Γ] ⊢ trueProjs f ≡ projExprs f : T := by
    intro f T hT
    have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
    have hpsu p := hB.paramType_conv p hps₁
    have hauxPs q := hB.auxParams_typed a q hpsu
    have hpsDef q := hdefAuxPs q _ (hauxPs q)
    have hpeq : projExprs f =
        hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
          rauxPs (f.cast harity_eq.1.symm) maj' := by
      dsimp only [projExprs, hst_a]
      rw [hauxLs_eq]
      exact projTerm_congr_sort hauxSortEq.symm rfl hstS rfl maj'
    rw [hpeq]
    have h1 := hst_a.projTerm_congr hB_a (f.cast harity_eq.1.symm) hpsDef
      (by
        dsimp only [trueProjs] at hT
        rw [hst_a.projTerm_eq_recr] at hT
        have ⟨ps₂, _, _, is₁, _, _, hps₂, _, _, _, hmaj', _, _⟩ := Defeq.recr_inv hT
        have his₁ : is₁ = hst_a.indices := funext hst_a.no_indices.elim
        rw [Inductive.sortType_inl, his₁] at hmaj'
        exact (TypeEq.ofDefEq (Defeq.indDF hps₂ (fun i => hst_a.no_indices.elim i))).conv hmaj'.right)
    exact Defeq.retype hE hΓ h1 hT
  let rec0 : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ vctx.size :=
    fun f => absurd f.isLt (by omega)
  obtain ⟨hs₄, hihsSz, hihsGet⟩ := mapMStore_eq_some hs₃ (fun idx _ sa sb hsa hstep => by
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    split at hstep
    · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
      obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
      exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
    · exact ih.eval_inv hsa hstep) hihs
  have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
    rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
  have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
      ∃ ri : Expr ζ ℓ vctx.size,
        Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
        ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r : T →
          E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r ≡ ri : T := by
    intro r
    have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos.size := by
      rw [hacden.ihFieldPosSize]; exact r.isLt
    have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget.size := by
      rw [hacden.ihTargetSize]; exact r.isLt
    have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
      rw [hacden.ihTeleSize]; exact r.isLt
    have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
      rw [hacden.ihIndicesSize]; exact r.isLt
    obtain ⟨sa, _, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
    simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
    obtain ⟨target, htg, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨tele, htl, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨idxs, hid, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨vr, hvr_opt, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    rw [Array.getElem?_eq_getElem htg_lt, Option.some.injEq] at htg; subst htg
    rw [Array.getElem?_eq_getElem ht_lt, Option.some.injEq] at htl; subst htl
    rw [Array.getElem?_eq_getElem hi_lt, Option.some.injEq] at hid; subst hid
    have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos[r.val]'hr_lt =
        ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
    have hfpLt : ((ι.auxCtors a c₀).ihFieldPos r).val < projs.size := by
      have := ((ι.auxCtors a c₀).ihFieldPos r).isLt; omega
    rw [hfpEq, Array.getElem?_eq_getElem hfpLt, Option.some.injEq] at hvr_opt
    subst hvr_opt
    have hfpRep : Val.Rep E Γ (projs[((ι.auxCtors a c₀).ihFieldPos r).val]'hfpLt)
        (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)) := by
      have hcast : (ι.auxCtors a c₀).ihFieldPos r =
          Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
      exact hprojsRep ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
    split at hstep_r
    · rename_i hempty
      simp only [Array.isEmpty_iff_size_eq_zero] at hempty
      have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
        have hsz := (hacden.ihTele r).size
        rw [hempty] at hsz; omega
      obtain ⟨ihIs, _, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
      obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
      have hρall : EnvRep E Γ
          (VEnv.mk fls (projs.toList.reverse ++ vps.toList.reverse)) rls
          (Fin.append ps' projExprs) :=
        EnvRep.of_reverse_append hls hdls hps hdps hprojsSz hprojsRep
      have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
          ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
      have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
          KExpr.Denotes E ι.nlevels (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
            ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
              (hacden.ihIndicesRow r).symm ▸ i.isLt))
            (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
        (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
      obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
        eval_array_sound ih hsa hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
      obtain ⟨ri, hri, hdefri⟩ := recrHead_zero_ih_rep hE hΓ hlu (hacden.ihTarget r)
        hls hdls hdl hps hdps hms hdms hmins hdmins hihIsSz hrihIs hfpRep
      refine ⟨ri, hihEq ▸ hri, fun T hT => ?_⟩
      have hsub : Fin.append (Fin.append ps' projExprs) rec0 ≍ Fin.append ps' projExprs :=
        Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
          cases v₁ using Fin.addCases with
          | left u =>
            have hveq := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv
            have h2 : v₂ = u := Fin.ext (by simp only [Fin.val_castAdd] at hveq; exact hveq.symm)
            subst h2; simp
          | right rf => exact absurd rf.isLt (by omega)
      have hih_eq := auxCtor_iotaIH_zero
        (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
        (ps := ps') (ms := ms') (mins := mins')
        (aux.ctors c₀) r har0 hidxEqK hsub
      rw [hih_eq] at hT ⊢
      have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
        Defeq.recr_inv hT
      have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
      have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
      have hstepIdx : E[Γ] ⊢ .recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          ps' ms' mins' _ (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)) ≡
          .recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          ps' ms' mins' rihIs (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)) : T :=
        hT₁.symm.conv
          ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
            (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
      exact hstepIdx.trans (hdefri T hstepIdx.right)
    · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hfpRep
        hps hdps hprojsSz hprojsRep
      have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
      have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
          ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
      have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
          ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by omega
      have hteleCast : KTele.Denotes E ι.nlevels
          (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
          (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
          (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
          (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
        (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
      have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
          KExpr.Denotes E ι.nlevels
            (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
            ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
              (hacden.ihIndicesRow r).symm ▸ i.isLt))
            (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
        (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
      obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
        hteleCast (hacden.ihIndicesRow r) hidxCast
        (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs
        (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
      have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
          (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size projs.size
            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget[r.val]'htg_lt)
            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)) ihE' := by
        rw [hden.nlevelsEq, hnp, hms, hmins, hprojsSz, hacden.ihTarget r]; exact hihDen
      obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
      refine ⟨ri, hri, fun T hT => ?_⟩
      have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
          snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
        funext j; cases j using Fin.lastCases <;> simp [snocFn]
      rw [hs1, hihEq] at hdefri
      have hsub_eq : Ctx.lam
            (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
              (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun i => Expr.subst (Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r))
                (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
              ((Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
            (Ctx.substN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r)
              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
          (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r := by
        exact auxCtor_iotaIH_eq haEq hbEq (Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
          cases v₂ using Fin.addCases with
          | left u =>
            have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv; simp [this])
            subst h1; simp
          | right rf => exact absurd rf.isLt (by omega))
      rw [← hsub_eq] at hT ⊢
      exact hdefri T hT
  choose rihs hrihs hdefihs using hallIhs
  have hihCongr := whnf_recr_aux_struct_ihCongr (ha_lt := ha_lt) (hac0 := hac0) (hst_a := hst_a) (rec0 := rec0) hE hΓ hrecTy hlu hden hnr0 (fun f {_} hf => hprojCongr f hf)
  have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi0)
      (mins' (.inr a) c₀) := by
    simpa [hmi_eq] using hdmins (.inr a) c₀
  obtain ⟨hs₅, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ hminRep hprojsSz hprojsRep hr1
  obtain ⟨hs₆, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he1 hihsSz' hrihs hr2
  obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he2 hlen hsp hfold
  have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
      E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e2 : T := by
    intro T hT
    have h2 := WHRed.structAuxIota_defeq (c := c₀) hst_a hE hΓ hT
    have hrecEq : (fun f => (hst_a.no_recursive _ _).elim (f.cast harity_eq.2.symm)) = rec0 :=
      funext fun f => absurd f.isLt (by omega)
    rw [hrecEq] at h2
    have hiota_eq : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀ trueProjs rec0 =
        ((mins' (.inr a) c₀).apps trueProjs).apps
          (fun r => (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r) := by
      unfold Inductive.auxIotaRhs Inductive.auxIotaIHs
      rw [expr_apps_zero_eq hnr0]
    rw [hiota_eq] at h2
    have h3 := apps_congr_defeq
      (fun h =>
        have h' := apps_congr_defeq (fun h₀ => h₀) (fun f {_} hf => hprojCongr f hf) h
        h'.trans (hdef1 _ h'.right))
      (fun r {_} hr =>
        have h' := hihCongr r hr
        h'.trans (hdefihs r _ h'.right)) h2.right
    exact h2.trans (h3.trans (hdef2 T h3.right))
  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
      E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
    have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
    h1.trans (hdefr' T h1.right)
  obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
  exact ⟨r, hr, fun T hT =>
    (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
      (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩

private theorem whnf_recr_aux_whnf_ihs {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested} {c' : Nat} {hc_aux : c' < ι.auxNctors a}
    {ha_lt : a.val < kI.auxSorts.size} {hac_lt : c' < (kI.auxSorts[a.val]'ha_lt).ctors.size}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins vfds vrec ihs : Array Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {fdsA : Fin (ι.auxCtors a ⟨c', hc_aux⟩).ctorNfields → Expr ζ ℓ vctx.size}
    {recA : Fin (ι.auxCtors a ⟨c', hc_aux⟩).ctorNrecFields → Expr ζ ℓ vctx.size}
    {s₂ s₃ : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst2 : StoreInv E ℓ s₂) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (hfds_sz : vfds.size = (ι.auxCtors a ⟨c', hc_aux⟩).ctorNfields)
    (hrec_sz : vrec.size = (ι.auxCtors a ⟨c', hc_aux⟩).ctorNrecFields)
    (hdfds_aux : ∀ f : Fin (ι.auxCtors a ⟨c', hc_aux⟩).ctorNfields,
      Val.Rep E Γ (vfds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fdsA f))
    (hdrec_aux : ∀ f : Fin (ι.auxCtors a ⟨c', hc_aux⟩).ctorNrecFields,
      Val.Rep E Γ (vrec[f.val]'(hrec_sz.symm ▸ f.isLt)) (recA f))
    (hihs : mapMStore (fun idx : Fin ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size => do
      let fp := ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[idx]
      let target ← StoreM.ofOption ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[idx.val]?
      let tele ← StoreM.ofOption ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[idx.val]?
      let idxs ← StoreM.ofOption ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[idx.val]?
      let r ← StoreM.ofOption (if fp < vfds.size then vfds[fp]? else vrec[fp - vfds.size]?)
      if tele.isEmpty then
        let ihIs ← mapMStore
          (evalM kE ka ℓ fuel · (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse))) idxs
        pure (Val.neutral (.head (.recr pos target fls fl))
          ((vps ++ vms ++ vmins ++ ihIs ++ #[r]).toList.reverse))
      else
        let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
          vms.size vmins.size (vfds.size + vrec.size) target tele idxs
        let ihEnv := VEnv.mk (fls.push fl)
          (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse ++ [r] ++ vmins.toList.reverse ++ vms.toList.reverse)
        evalM kE ka ℓ fuel ihExpr ihEnv)
      (Array.ofFn fun idx : Fin ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size => idx) s₂ = .ok (ihs, s₃)) :
    StoreInv E ℓ s₃ ∧ ∃ hihsSz' : ihs.size = (ι.auxCtors a ⟨c', hc_aux⟩).nIhs,
      ∀ r : Fin (ι.auxCtors a ⟨c', hc_aux⟩).nIhs,
        ∃ ri : Expr ζ ℓ vctx.size,
          Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
          ∀ T, E[Γ] ⊢ (((E.get η).block.auxSorts a).ctors ⟨c', hc_aux⟩).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r : T →
            E[Γ] ⊢ (((E.get η).block.auxSorts a).ctors ⟨c', hc_aux⟩).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r ≡ ri : T := by
  let c₀ : Fin (ι.auxNctors a) := ⟨c', hc_aux⟩
  let aux := (E.get η).block.auxSorts a
  have hauxden := hden.auxSorts a
  have hacden := hauxden.ctors c₀
  have hfds_sz' : vfds.size = (ι.auxCtors a c₀).ctorNfields := hfds_sz
  have hrec_sz' : vrec.size = (ι.auxCtors a c₀).ctorNrecFields := hrec_sz
  obtain ⟨hs₃, hihsSz, hihsGet⟩ := mapMStore_eq_some hst2 (fun idx _ sa sb hsa hstep => by
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
    split at hstep
    · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
      obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
      exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
    · exact ih.eval_inv hsa hstep) hihs
  have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
    rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
  have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
      ∃ ri : Expr ζ ℓ vctx.size,
        Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
        ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r : T →
          E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r ≡ ri : T := by
    intro r
    have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size := by
      rw [hacden.ihFieldPosSize]; exact r.isLt
    have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget.size := by
      rw [hacden.ihTargetSize]; exact r.isLt
    have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele.size := by
      rw [hacden.ihTeleSize]; exact r.isLt
    have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices.size := by
      rw [hacden.ihIndicesSize]; exact r.isLt
    obtain ⟨sa, sb, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
    simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
    obtain ⟨target, htg, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨tele, htl, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨idxs, hid, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    obtain ⟨vr, hvr_opt, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
    rw [Array.getElem?_eq_getElem htg_lt, Option.some.injEq] at htg; subst htg
    rw [Array.getElem?_eq_getElem ht_lt, Option.some.injEq] at htl; subst htl
    rw [Array.getElem?_eq_getElem hi_lt, Option.some.injEq] at hid; subst hid
    have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[r.val]'hr_lt =
        ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
    rw [hfpEq] at hvr_opt
    have hfpLt : ((ι.auxCtors a c₀).ihFieldPos r).val < (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields := ((ι.auxCtors a c₀).ihFieldPos r).isLt
    have hvr_rep : Val.Rep E Γ vr (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)) := by
      change (if ((ι.auxCtors a c₀).ihFieldPos r).val < vfds.size
        then vfds[((ι.auxCtors a c₀).ihFieldPos r).val]?
        else vrec[((ι.auxCtors a c₀).ihFieldPos r).val - vfds.size]?) = some vr at hvr_opt
      by_cases hlt : ((ι.auxCtors a c₀).ihFieldPos r).val < vfds.size
      · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hvr_opt
        cases hvr_opt
        have hcast : (ι.auxCtors a c₀).ihFieldPos r =
            Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
        conv_rhs => rw [hcast, Fin.append_left]
        exact hdfds_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
      · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem (by omega : ((ι.auxCtors a c₀).ihFieldPos r).val - vfds.size < vrec.size),
          Option.some.injEq] at hvr_opt
        cases hvr_opt
        have hcast : (ι.auxCtors a c₀).ihFieldPos r =
            Fin.natAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩ :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [hcast, Fin.append_right]
        simpa [hfds_sz'] using hdrec_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩
    have hfieldsSz : (vfds ++ vrec).size = (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields := by
      simp [hfds_sz', hrec_sz']
    have hfieldsRev : (vfds ++ vrec).toList.reverse = vrec.toList.reverse ++ vfds.toList.reverse := by
      simp
    have hfieldsRep : ∀ i : Fin ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields),
        Val.Rep E Γ ((vfds ++ vrec)[i.val]'(hfieldsSz.symm ▸ i.isLt)) (Fin.append fdsA recA i) := by
      intro i
      cases i using Fin.addCases with
      | left f =>
        rw [Array.getElem_append_left (by rw [hfds_sz']; exact f.isLt), Fin.append_left]
        exact hdfds_aux f
      | right rf =>
        rw [Array.getElem_append_right (by rw [hfds_sz']; exact Nat.le_add_right _ _), Fin.append_right]
        simpa [hfds_sz'] using hdrec_aux rf
    split at hstep_r
    · rename_i hempty
      simp only [Array.isEmpty_iff_size_eq_zero] at hempty
      have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
        have hsz := (hacden.ihTele r).size
        rw [hempty] at hsz; omega
      obtain ⟨ihIs, _, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
      obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
      have hρall : EnvRep E Γ
          (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)) rls
          (Fin.append ps' (Fin.append fdsA recA)) := by
        rw [← hfieldsRev]
        exact EnvRep.of_reverse_append hls hdls hps hdps hfieldsSz hfieldsRep
      have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
          ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
      have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
          KExpr.Denotes E ι.nlevels (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
            ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
              (hacden.ihIndicesRow r).symm ▸ i.isLt))
            (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
        (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
      obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
        eval_array_sound ih hsa hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
      obtain ⟨ri, hri, hdefri⟩ := recrHead_zero_ih_rep hE hΓ hlu (hacden.ihTarget r)
        hls hdls hdl hps hdps hms hdms hmins hdmins hihIsSz hrihIs hvr_rep
      refine ⟨ri, hihEq ▸ hri, fun T hT => ?_⟩
      have hsub : Fin.append (Fin.append ps' fdsA) recA ≍ Fin.append ps' (Fin.append fdsA recA) :=
        Function.hfunext (congrArg Fin (Nat.add_assoc _ _ _)) fun v₁ v₂ hv => by
          have hveq := fin_val_eq_of_heq (Nat.add_assoc _ _ _) hv
          cases v₁ using Fin.addCases with
          | left u =>
            cases u using Fin.addCases with
            | left p =>
              have h2 : v₂ = Fin.castAdd _ p := Fin.ext (by simp only [Fin.val_castAdd] at hveq ⊢; exact hveq.symm)
              subst h2; simp
            | right f =>
              have h2 : v₂ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd] at hveq ⊢; exact hveq.symm)
              subst h2; simp
          | right rf =>
            have h2 : v₂ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by simp only [Fin.val_natAdd] at hveq ⊢; omega)
            subst h2; simp
      have hih_eq := auxCtor_iotaIH_zero
        (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
        (ps := ps') (ms := ms') (mins := mins')
        (aux.ctors c₀) r har0 hidxEqK hsub
      rw [hih_eq] at hT ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
        Defeq.recr_inv hT
      have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
      have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
      have hstepIdx : E[Γ] ⊢ .recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          ps' ms' mins' _ (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)) ≡
          .recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
          ps' ms' mins' rihIs (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)) : T :=
        hT₁.symm.conv
          ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
            (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
      exact hstepIdx.trans (hdefri T hstepIdx.right)
    · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hvr_rep
        hps hdps hfieldsSz hfieldsRep
      rw [hfieldsRev] at hihEnv
      have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
      have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
          ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
      have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
          ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r := by omega
      have hteleCast : KTele.Denotes E ι.nlevels
          (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
          (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
          (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
          (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
        (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
      have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
          KExpr.Denotes E ι.nlevels
            (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
            ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
              (hacden.ihIndicesRow r).symm ▸ i.isLt))
            (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
        (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
      obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
        hteleCast (hacden.ihIndicesRow r) hidxCast
        (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append fdsA recA)
        (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r))
      have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
          (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size)
            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[r.val]'htg_lt)
            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)) ihE' := by
        simpa [c₀, hden.nlevelsEq, hnp, hms, hmins, hfds_sz', hrec_sz', hacden.ihTarget r] using hihDen
      obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
      refine ⟨ri, hri, fun T hT => ?_⟩
      have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
          snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
        funext j; cases j using Fin.lastCases <;> simp [snocFn]
      rw [hs1, hihEq] at hdefri
      have hsub_eq : Ctx.lam
            (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
              (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
              (fun i => Expr.subst (Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r))
                (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
              ((Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
            (Ctx.substN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r)
              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
          (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r := by
        exact auxCtor_iotaIH_eq haEq hbEq (Function.hfunext (congrArg Fin (by omega)) fun v₁ v₂ hv => by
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
            subst h1; simp)
      rw [← hsub_eq] at hT ⊢
      exact hdefri T hT
  exact ⟨hs₃, hihsSz', hallIhs⟩

private theorem whnf_recr_aux_whnf {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested} {kIa : KInductive}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vOrig : Val} {eOrig : Expr ζ ℓ vctx.size}
    {vps vms vmins : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ vctx.size} {maj' : Expr ζ ℓ vctx.size}
    {sp' : List (Expr ζ ℓ vctx.size)} {T0 Th : Expr ζ ℓ vctx.size} {st1 st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst1 : StoreInv E ℓ st1) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx)
    (hvOrigRep : Val.Rep E Γ vOrig eOrig)
    (hOrigDef : ∀ T, E[Γ] ⊢ eOrig : T →
      E[Γ] ⊢ eOrig ≡ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hT0 : E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T0)
    (hrecTy : E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : Th)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (ha_lt : a.val < kI.auxSorts.size)
    (hkIa_den : KInductive.Denotes E ((E.get η).block.auxSorts a).head kIa (E.get ((E.get η).block.auxSorts a).head).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hw : whnfRecrAuxWhnfRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a.val fls fl vps vms vmins vmaj vsp kI
      (kI.auxSorts[a.val]'ha_lt) kIa st1 = .ok (w, st')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ eOrig : T → E[Γ] ⊢ eOrig ≡ r : T := by
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  unfold whnfRecrAuxWhnfRun at hw
  obtain ⟨majV, s₂, hmajW, hw⟩ := storeM_bind_eq_some hw
  have hst2 := ih.whnf_inv hst1 hmajW
  have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
    have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
    exact ⟨_, hm.right⟩
  obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst1 hΓ hctx hdmaj hmajTy0 hmajW
  split at hw
  · rename_i cPos cSort c' fls₂ spC
    by_cases hmatch : (cPos == (kI.auxSorts[a.val]'ha_lt).containerPos && cSort == (kI.auxSorts[a.val]'ha_lt).sort) = true; swap
    · simp only [Bool.not_eq_true] at hmatch; simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩
    simp only [hmatch, ↓reduceIte] at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨hpeq, hseq⟩ := hmatch
    subst cPos; subst cSort
    obtain ⟨hs', hc', hctorSat⟩ := ctorHead_sat_inv hE hΓ hauxden.containerLookup hrmaj
    have hsortEq : (⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ : Fin aux.containerSig.nsorts) = aux.sort :=
      Fin.ext hauxden.sortEq
    have hc_aux : c' < ι.auxNctors a := by
      rw [← aux.nctors_eq, ← hsortEq]; exact hc'
    let c₀ : Fin (ι.auxNctors a) := ⟨c', hc_aux⟩
    have hac_lt : c' < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc_aux
    have hmi_eq : kI.minorIdx (.inr a.val) c' = ι.minorIdx (.inr a) c₀ :=
      hden.minorIdx_eq (.inr a) c₀
    have hmi_lt : kI.minorIdx (.inr a.val) c' < vmins.size := by
      rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
    simp only [Array.getElem?_eq_getElem hac_lt, Array.getElem?_eq_getElem hmi_lt] at hw
    by_cases hszCond : (spC.length == kIa.params.size +
        ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields +
        ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNrecFields) = true; swap
    · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩
    simp only [hszCond, ↓reduceIte] at hw
    simp only [beq_iff_eq] at hszCond
    have hacden := hauxden.ctors c₀
    have harity_eq := aux.ctorArity_eq c₀
    have hnpA : kIa.params.size = aux.containerSig.nparams := by have := hkIa_den.params.size; omega
    have hcsig_eq : aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩ =
        aux.containerSig.ctors aux.sort (c₀.cast aux.nctors_eq.symm) :=
      ctors_congr_sort hsortEq rfl
    have hnfA_eq : ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields =
        (aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩).nfields := by
      rw [hacden.ctorNfieldsEq, ← harity_eq.1, hcsig_eq]
    have hnrA_eq : ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNrecFields =
        (aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩).nrecFields := by
      rw [hacden.ctorNrecFieldsEq, ← harity_eq.2, hcsig_eq]
    have hspCLen' : spC.length = aux.containerSig.nparams +
        (aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩).nfields +
        (aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩).nrecFields := by
      rw [hszCond, hnpA, hnfA_eq, hnrA_eq]
    obtain ⟨rlsC, psC, fdsC0, recC0, hls₂, hdls₂, _, hdfdsC0, hdrecC0, hrmajCtor0⟩ := hctorSat hspCLen'
    let cargs := Array.mk spC.reverse
    let vfds := cargs.extract kIa.params.size (kIa.params.size + ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields)
    let vrec := cargs.extract (kIa.params.size + ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields)
      (kIa.params.size + ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields +
        ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNrecFields)
    have hcargsSz : cargs.size = spC.length := by simp [cargs]
    have hfds_sz : vfds.size = (ι.auxCtors a c₀).ctorNfields := by
      simp only [vfds, Array.size_extract]; rw [hcargsSz, hszCond, hacden.ctorNfieldsEq]; omega
    have hrec_sz : vrec.size = (ι.auxCtors a c₀).ctorNrecFields := by
      simp only [vrec, Array.size_extract]; rw [hcargsSz, hszCond, hacden.ctorNrecFieldsEq]; omega
    let fdsA : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ vctx.size :=
      fun f => fdsC0 (f.cast (by rw [hcsig_eq, harity_eq.1]))
    let recA : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ vctx.size :=
      fun f => recC0 (f.cast (by rw [hcsig_eq, harity_eq.2]))
    have hdfds_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
        Val.Rep E Γ (vfds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fdsA f) := fun f => by
      have h0 := hdfdsC0 (f.cast (by rw [hcsig_eq, harity_eq.1]))
      simp only [Fin.val_cast] at h0
      have hidx : kIa.params.size + f.val = aux.containerSig.nparams + f.val := by rw [hnpA]
      simpa only [vfds, Array.getElem_extract, fdsA, cargs, aux, hidx] using h0
    have hdrec_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNrecFields,
        Val.Rep E Γ (vrec[f.val]'(hrec_sz.symm ▸ f.isLt)) (recA f) := fun f => by
      have h0 := hdrecC0 (f.cast (by rw [hcsig_eq, harity_eq.2]))
      simp only [Fin.val_cast] at h0
      have hidx : kIa.params.size + ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields + f.val =
          aux.containerSig.nparams + (aux.containerSig.ctors ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ ⟨c', hc'⟩).nfields + f.val := by
        rw [hnpA, hnfA_eq]
      simpa only [vrec, Array.getElem_extract, recA, cargs, aux, hidx] using h0
    obtain ⟨ihs, s₃, hihs, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r1, s₄, hr1, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r2, s₅, hr2, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨r3, s₆, hr3, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
    obtain ⟨hs₃, hihsSz', hallIhs⟩ := whnf_recr_aux_whnf_ihs (hc_aux := hc_aux) (ha_lt := ha_lt) (hac_lt := hac_lt)
      hE ih hst2 hΓ hlu hden hls hdls hdl hps hdps hms hdms hmins hdmins hfds_sz hrec_sz hdfds_aux hdrec_aux hihs
    choose rihs hrihs hdefihs using hallIhs
    have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) c']'hmi_lt)
        (mins' (.inr a) c₀) := by
      simpa [hmi_eq] using hdmins (.inr a) c₀
    obtain ⟨hs₄, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₃ hΓ hminRep hfds_sz hdfds_aux hr1
    obtain ⟨hs₅, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ he1 hrec_sz hdrec_aux hr2
    obtain ⟨hs₆, e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he2 hihsSz' hrihs hr3
    obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he3 hlen hsp hfold
    have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
        E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
      intro T hT
      have h1 := (Frame.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
        (fun hm => (hdefmaj _ hm).trans (hrmajCtor0 _ (hdefmaj _ hm).right)) hT
      have hctor_eq : ∀ (sA : Fin aux.containerSig.nsorts) (hsEq : sA = aux.sort)
          (hcA : c' < aux.containerSig.nctors sA)
          (fds0 : Fin (aux.containerSig.ctors sA ⟨c', hcA⟩).nfields → Expr ζ ℓ vctx.size)
          (rec0 : Fin (aux.containerSig.ctors sA ⟨c', hcA⟩).nrecFields → Expr ζ ℓ vctx.size)
          (hcs : aux.containerSig.ctors sA ⟨c', hcA⟩ = aux.containerSig.ctors aux.sort (c₀.cast aux.nctors_eq.symm)),
          Expr.ctor aux.head sA ⟨c', hcA⟩ (fun j => ⟦rlsC j⟧) psC fds0 rec0 =
          Expr.ctor aux.head aux.sort (c₀.cast aux.nctors_eq.symm) (fun j => ⟦rlsC j⟧) psC
            (fun f => fds0 ((f.cast harity_eq.1).cast (by rw [hcs, harity_eq.1])))
            (fun f => rec0 ((f.cast harity_eq.2).cast (by rw [hcs, harity_eq.2]))) := by
        intro sA hsEq; subst hsEq; intro hcA fds0 rec0 hcs; rfl
      rw [hctor_eq ⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ hsortEq hc' fdsC0 recC0 hcsig_eq] at h1
      have h2 := WHRed.auxIota_defeq (c := c₀) hE hΓ h1.right
      have h3 := apps_congr_defeq
        (fun h => apps_congr_defeq (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
        (fun i {_} h => hdefihs i _ h) h2.right
      have h4 := apps_congr_defeq (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
      exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
    have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
      have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
      h1.trans (hdefr' T h1.right)
    obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
    exact ⟨r, hr, fun T hT =>
      (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
        (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvOrigRep, fun _ h => h⟩

private theorem whnf_recr_aux_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel pos : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested} {kIa : KInductive}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vOrig : Val} {eOrig : Expr ζ ℓ vctx.size}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size} {ms' : ι.SortIdx → Expr ζ ℓ vctx.size}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ vctx.size} {maj' : Expr ζ ℓ vctx.size}
    {sp' : List (Expr ζ ℓ vctx.size)} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx)
    (hvOrigRep : Val.Rep E Γ vOrig eOrig)
    (hOrigDef : ∀ T, E[Γ] ⊢ eOrig : T →
      E[Γ] ⊢ eOrig ≡ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (ha_lt : a.val < kI.auxSorts.size)
    (hkIa : kE[(kI.auxSorts[a.val]'ha_lt).containerPos]? = some (.inductive kIa))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.auxNindices a)
    (hdis : ∀ i : Fin (ι.auxNindices a), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ eOrig : T)
    (hw : whnfRecrAuxRun kE ka ℓ fuel unfoldDelta vctx vOrig pos a.val fls fl vps vms vmins vis vmaj vsp kI
      (kI.auxSorts[a.val]'ha_lt) kIa st = .ok (w, st')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ eOrig : T → E[Γ] ⊢ eOrig ≡ r : T := by
  obtain ⟨T0, hT0_orig⟩ := ht0
  have hT0 : E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T0 :=
    (hOrigDef T0 hT0_orig).right
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  obtain ⟨kIa', hkIa', hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
  have hkIa_eq : kIa' = kIa := by
    have h1 := Option.some.inj (hkIa'.symm.trans hkIa)
    cases h1; rfl
  subst hkIa_eq
  unfold whnfRecrAuxRun at hw
  cases hkl : (match kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match (kI.auxSorts[a.val]'ha_lt).ctors[0]? with
        | some kac =>
          let auxLs := (kI.auxSorts[a.val]'ha_lt).levels.map (FLevel.inst fls)
          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
              kac.ihFieldPos.isEmpty &&
              kLevelEq ℓ (kIa'.level.inst auxLs) .zero then
            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                (kI.auxSorts[a.val]'ha_lt).params st with
            | .ok (vauxPs, stA) =>
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                  kcA.targetIndices stA with
              | .ok (ctorIs, stB) =>
                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel vctx) vis ctorIs stB
                if eqOk then (vmins[kI.minorIdx (.inr a.val) 0]?, stC)
                else (none, stC)
              | .error hf => (none, { stA with hitFuel := stA.hitFuel || hf })
            | .error hf => (none, { st with hitFuel := st.hitFuel || hf })
          else (none, st)
        | none => (none, st)
      else (none, st)
    | none => (none, st)) with
  | mk kHit? st1 =>
    rw [hkl] at hw; dsimp only at hw
    have hst1 := whnfRecrAux_kHit_inv ih hst hkl
    cases kHit? with
    | some vmin =>
      -- Auxiliary K-like reduction (Theorem 2.9)
      have hcs : (kI.auxSorts[a.val]'ha_lt).sort < kIa'.ctors.size := by
        rw [hkIa_den.ctorsSize, hauxden.sortEq]; exact aux.sort.isLt
      simp only [Array.getElem?_eq_getElem hcs] at hkl
      split at hkl; swap; cases hkl
      rename_i hnc1
      simp only [beq_iff_eq] at hnc1
      have hsort_row : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs).size = ι.auxNctors a := by
        have h1 : kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs =
            kIa'.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt) := by
          congr 1; exact hauxden.sortEq
        rw [h1, hkIa_den.ctorsRow aux.sort, aux.nctors_eq]
      have hc0_lt : 0 < ι.auxNctors a := by rw [← hsort_row, hnc1]; omega
      let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_lt⟩
      let c₀' : Fin (aux.containerSig.nctors aux.sort) := c₀.cast aux.nctors_eq.symm
      have hkcA_pos : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]! =
          (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) :=
        getElem!_pos _ 0 (by omega)
      have hkcA_eq : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) =
          (kIa'.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c₀'.val]'(
            (hkIa_den.ctorsRow aux.sort).symm ▸ c₀'.isLt) := by
        simp only [c₀', c₀, Fin.val_cast]; congr 2; exact hauxden.sortEq
      have hkcAden : KCtor.Denotes E aux.head
          ((kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega))
          ((E.get aux.head).block.ctors aux.sort c₀') := by
        rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c₀'
      have hac0_lt : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_lt
      have hacden := hauxden.ctors c₀
      rw [hkcA_pos, Array.getElem?_eq_getElem hac0_lt] at hkl
      dsimp only at hkl
      split at hkl; swap; cases hkl
      rename_i hcond
      simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hcond
      obtain ⟨⟨⟨hord0, hrec0⟩, hih0⟩, hlev0⟩ := hcond
      have harity_eq := aux.ctorArity_eq c₀
      have hnf0 : (ι.auxCtors a c₀).ctorNfields = 0 := by rw [← harity_eq.1, ← hkcAden.ordinarySize]; exact hord0
      have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by rw [← harity_eq.2, ← hkcAden.recursiveSize]; exact hrec0
      have hnih0 : (ι.auxCtors a c₀).nIhs = 0 := by rw [← hacden.ihFieldPosSize]; exact hih0
      cases hvp : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
          (kI.auxSorts[a.val]'ha_lt).params st with
      | error _ => rw [hvp] at hkl; cases hkl
      | «ok» pA =>
        rw [hvp] at hkl; dsimp only at hkl
        cases hci : mapMStore
            (evalM kE ka ℓ fuel · (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (FLevel.inst fls)) pA.1.toList.reverse))
            ((kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega)).targetIndices pA.2 with
        | error _ => rw [hci] at hkl; cases hkl
        | «ok» pB =>
          rw [hci] at hkl; dsimp only at hkl
          cases hconvB : all2ArrStore (convM kE ka ℓ fuel vctx) vis pB.1 pB.2 with
          | mk eqOk stC =>
            rw [hconvB] at hkl; dsimp only at hkl
            cases eqOk with
            | false => simp at hkl
            | true =>
              simp only [↓reduceIte] at hkl
              have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
                hden.minorIdx_eq (.inr a) c₀
              have hmi_lt : kI.minorIdx (.inr a.val) 0 < vmins.size := by
                rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
              rw [Array.getElem?_eq_getElem hmi_lt] at hkl
              simp only [Prod.mk.injEq, Option.some.injEq] at hkl
              obtain ⟨rfl, rfl⟩ := hkl
              obtain ⟨v', s₂, hfold, hw'⟩ := storeM_bind_eq_some hw
              have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi_lt) (mins' (.inr a) c₀) := by
                simpa [hmi_eq] using hdmins (.inr a) c₀
              obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hst1 hΓ hminRep hlen hsp hfold
              have hB := hE.inductiveWF η
              have hB_a := hB.auxInductiveWF a
              have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
              have hpsu p := hB.paramType_conv p hps₁
              have hauxPs q := hB.auxParams_typed a q hpsu
              have hauxIs i := hB_a.indexType_conv i (hB.auxParams_congr a · hps₁) (fun k => his₁ (k.cast aux.nindices_eq))
              choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
              have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
                  fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
                funext q
                unfold Inductive.auxLevels
                rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
              have hlevEq : (E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)} = .zero := by
                obtain ⟨rlIa, hrlIa, heqIa⟩ := hkIa_den.level
                rw [← heqIa, hauxLs_eq, ← Level.mk_inst]
                exact kLevelEq_sound hlev0
                  (hrlIa.inst (by simp [hauxden.levelsSize]) (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls))
                  .zero
              have hsortEq : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₁ is₁ ≡
                  (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :
                  .sort ((E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)}) := by
                rw [Inductive.sortType_inr, Inductive.sortType_inr]
                exact Defeq.indDF (hB.auxParams_congr a · hps₁) (fun i => his₁ (i.cast aux.nindices_eq))
              have hindProp : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' : .prop := by
                rw [hlevEq] at hsortEq; exact hsortEq.right
              have hmajTy : E[Γ] ⊢ maj' : (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :=
                (TypeEq.ofDefEq hsortEq).conv hmaj₁.right
              obtain ⟨hvauxPsSz, hstA, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                eval_array_sound ih hst hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
              have hauxPsDef : ∀ q, E[Γ] ⊢ (E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps' q ≡ rauxPs q :
                  (E.get aux.head).block.paramType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                    ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') q := fun q =>
                hdefAuxPs q _ (hauxPs q)
              have hnf0' : (aux.containerSig.ctors aux.sort c₀').nfields = 0 := harity_eq.1.trans hnf0
              have hnr0' : (aux.containerSig.ctors aux.sort c₀').nrecFields = 0 := harity_eq.2.trans hnr0
              let afds0 : Fin (aux.containerSig.ctors aux.sort c₀').nfields → Expr ζ ℓ vctx.size :=
                fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _)
              let arec0 : Fin (aux.containerSig.ctors aux.sort c₀').nrecFields → Expr ζ ℓ vctx.size :=
                fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _)
              have hρaux : EnvRep E Γ
                  (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (FLevel.inst fls)) pA.1.toList.reverse)
                  (fun q => (rlsAux q).inst rls)
                  (Fin.append rauxPs afds0) := by
                refine .mk (by simp [hauxden.levelsSize])
                  (by simpa using envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
                  (by simp [hvauxPsSz, hnf0'])
                  fun idx hidx => ?_
                simp only [VEnv.values_mk, List.getElem_reverse, Array.length_toList, Array.getElem_toList]
                have hidx' : idx < aux.containerSig.nparams := by rw [hnf0', Nat.add_zero] at hidx; exact hidx
                have hv : (⟨aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields - 1 - idx, by omega⟩ :
                    Var (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields)) =
                    Fin.castAdd _ ⟨aux.containerSig.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp [hnf0'])
                rw [hv, Fin.append_left]
                simpa [hvauxPsSz, hnf0'] using
                  hrauxPs ⟨aux.containerSig.nparams - 1 - idx, by dsimp only [aux] at hidx' ⊢; omega⟩
              obtain ⟨hctorIsSz, hstB, rctorIs, hrctorIs, hdefCtorIs⟩ :=
                eval_array_sound ih hstA hΓ hkcAden.targetSize hkcAden.targetIndices hρaux hci
              have hctorTy0 : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
                  (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
                  .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                    ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                    (fun i => ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                      ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                      (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0)) := by
                unfold Inductive.auxCtorTerm
                exact Defeq.ctorDF
                  (fds₁ := afds0) (fds₂ := afds0) (recFds₁ := arec0) (recFds₂ := arec0)
                  (fieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (recFieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  hauxPs (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  (Defeq.indDF hauxPs fun i =>
                    (hB_a.targetIndex_congr aux.sort c₀' i hauxPs (fds₁ := afds0) (fds₂ := afds0)
                      (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))).left)
              obtain ⟨_, _, hconvIdx⟩ := all2ArrStore_eq_true hstB
                (fun _ _ _ _ _ h1 h2 => ih.conv_inv h1 h2) hconvB
              have hisEq : ∀ i : Fin (aux.containerSig.nindices aux.sort),
                  E[Γ] ⊢ is' (i.cast aux.nindices_eq) ≡
                    ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                      ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                      (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0) :
                    (E.get aux.head).block.indexType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                      aux.sort ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                      (fun k => is' (k.cast aux.nindices_eq)) i := by
                intro i
                have hti_congr := hB_a.targetIndex_congr aux.sort c₀' i hauxPsDef (fds₁ := afds0) (fds₂ := afds0)
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                have h1 := hdefCtorIs i _ (by rw [← hauxLs_eq]; exact hti_congr.right)
                rw [← hauxLs_eq] at h1
                obtain ⟨sc1, _, hsc1, _, hci'⟩ := hconvIdx i.val (by omega) (by omega)
                have hc := ih.conv hsc1 hΓ hctx (hdis (i.cast aux.nindices_eq)) (hrctorIs i)
                  (hauxIs i) h1.right hci'
                exact hc.trans (Defeq.retype hE hΓ (hti_congr.trans h1).symm hc.right)
              have hctorTy : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
                  (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
                  (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' := by
                rw [Inductive.sortType_inr]
                exact (TypeEq.ofDefEq (Defeq.indDF hauxPs hisEq)).symm.conv hctorTy0
              have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                  E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inr a) c₀ : T := by
                intro T hT
                have hkl' := WHRed.klike_aux_defeq hE hΓ hindProp hmajTy hctorTy hT
                have hiota0 : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀
                    (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) = mins' (.inr a) c₀ := by
                  unfold Inductive.auxIotaRhs
                  rw [expr_apps_zero_eq hnih0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
                rwa [hiota0] at hkl'
              have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                  E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
                have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
                h1.trans (hdefr' T h1.right)
              obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw'
              exact ⟨r, hr, fun T hT =>
                (hOrigDef T hT).trans ((hstep1 T (hOrigDef T hT).right).trans
                  (hdefr T (hstep1 T (hOrigDef T hT).right).right))⟩
    | none =>
      dsimp only at hw
      by_cases hstCond : (kIa'.isStructure && (kI.auxSorts[a.val]'ha_lt).sort == 0 &&
          !kLevelEq ℓ (kIa'.level.inst ((kI.auxSorts[a.val]'ha_lt).levels.map (fun l : FLevel => l.inst fls))) .zero &&
          !vmaj.isCtorHead) = true
      · simp only [hstCond, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
        obtain ⟨⟨⟨hist, hsort0⟩, _⟩, _⟩ := hstCond
        exact whnf_recr_aux_struct hE ih hst1 hΓ hctx hvOrigRep hOrigDef hT0 hrecTy hlu hden ha_lt
          hkIa_den hist hsort0 hls hdls hdl hps hdps hms hdms hmins hdmins hdmaj hlen hsp hw
      · simp only [Bool.not_eq_true] at hstCond
        simp only [hstCond, Bool.false_eq_true, ↓reduceIte] at hw
        exact whnf_recr_aux_whnf hE ih hst1 hΓ hctx hvOrigRep hOrigDef hT0 hrecTy hlu hden ha_lt
          hkIa_den hls hdls hdl hps hdps hms hdms hmins hdmins hdmaj hlen hsp hw

private theorem whnf_step_pres_const {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (unfoldDelta : Bool) (vctx : VCtx) (pos : Nat) (fls : Array FLevel) (vsp : List Val) :
    StorePres (StoreInv E ℓ) (fun st0 =>
      let fallback (stF : Store) : Except Bool (Val × Store) :=
        if unfoldDelta then
          match kE[pos]? with
          | some (.def _ _ val _) =>
            (do
              let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
              whnfM kE ka ℓ fuel unfoldDelta vctx v') stF
          | _ => .ok (.neutral (.const pos fls) vsp, stF)
        else .ok (.neutral (.const pos fls) vsp, stF)
      if ka.isBinOp pos && fls.isEmpty then
        match ka.natPos?, splitFirstTwoArgs vsp with
        | some natPos, some (va, vb, rest) =>
          if unfoldDelta || (va.isClosed && vb.isClosed) then
            match whnfToNatM kE ka ℓ fuel vctx natPos va st0 with
            | .ok (some a, st1) =>
              match whnfToNatM kE ka ℓ fuel vctx natPos vb st1 with
              | .ok (some b, st2) =>
                match ka.evalBinOp pos a b with
                | some out =>
                  (do
                    let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) (evalAccelBinOpVal out) rest
                    whnfM kE ka ℓ fuel unfoldDelta vctx v') st2
                | none => fallback st2
              | .ok (none, st2) => fallback st2
              | .error hf => fallback ({ st1 with hitFuel := st1.hitFuel || hf })
            | .ok (none, st1) => fallback st1
            | .error hf => fallback ({ st0 with hitFuel := st0.hitFuel || hf })
          else fallback st0
        | _, _ => fallback st0
      else fallback st0) := by
  refine ⟨fun w₀ s₀ s₁ hs₀ hw₀ => ?_⟩
  have hfb : ∀ sF, StoreInv E ℓ sF →
      (if unfoldDelta = true then
        match kE[pos]? with
        | some (.«def» _ _ val _) =>
          (do
            let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
            let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
            whnfM kE ka ℓ fuel unfoldDelta vctx v') sF
        | _ => .ok (.neutral (.const pos fls) vsp, sF)
      else .ok (.neutral (.const pos fls) vsp, sF)) = .ok (w₀, s₁) → StoreInv E ℓ s₁ := by
    intro sF hsF h
    cases unfoldDelta with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h; exact hsF
    | true =>
      simp only [↓reduceIte] at h
      cases hke : kE[pos]? with
      | none => rw [hke] at h; cases h; exact hsF
      | some ent =>
        rw [hke] at h
        cases ent with
        | «def» _ _ val _ =>
          dsimp only at h
          obtain ⟨vb, sA, hev, h⟩ := storeM_bind_eq_some h
          obtain ⟨v', sB, hf, h⟩ := storeM_bind_eq_some h
          exact ih.whnf_inv ((StorePres.foldrSpineMStore ih.apply_pres).pres v' sA sB (ih.eval_inv hsF hev) hf) h
        | _ => cases h; exact hsF
  dsimp only at hw₀
  by_cases hbin : (ka.isBinOp pos && fls.isEmpty) = true
  · simp only [hbin, ↓reduceIte] at hw₀
    cases hnp : ka.natPos? with
    | none => rw [hnp] at hw₀; exact hfb s₀ hs₀ hw₀
    | some natPos =>
      cases hsp2 : splitFirstTwoArgs vsp with
      | none => rw [hnp, hsp2] at hw₀; exact hfb s₀ hs₀ hw₀
      | some p2 =>
        rcases p2 with ⟨va, vb, rest⟩
        rw [hnp, hsp2] at hw₀; dsimp only at hw₀
        by_cases hcond : (unfoldDelta || (va.isClosed && vb.isClosed)) = true
        · simp only [hcond, ↓reduceIte] at hw₀
          cases hwa : whnfToNatM kE ka ℓ fuel vctx natPos va s₀ with
          | error hf => rw [hwa] at hw₀; exact hfb { s₀ with hitFuel := s₀.hitFuel || hf } hs₀ hw₀
          | «ok» qa =>
            rcases qa with ⟨ma, sta⟩
            rw [hwa] at hw₀
            have hsa := ih.whnfToNat_inv hs₀ hwa
            cases ma with
            | none => exact hfb sta hsa hw₀
            | some a =>
              dsimp only at hw₀
              cases hwb : whnfToNatM kE ka ℓ fuel vctx natPos vb sta with
              | error hf => rw [hwb] at hw₀; exact hfb { sta with hitFuel := sta.hitFuel || hf } hsa hw₀
              | «ok» qb =>
                rcases qb with ⟨mb, stb⟩
                rw [hwb] at hw₀
                have hsb := ih.whnfToNat_inv hsa hwb
                cases mb with
                | none => exact hfb stb hsb hw₀
                | some b =>
                  dsimp only at hw₀
                  cases hev : ka.evalBinOp pos a b with
                  | none => rw [hev] at hw₀; exact hfb stb hsb hw₀
                  | some out =>
                    rw [hev] at hw₀; dsimp only at hw₀
                    obtain ⟨v', sA, hf, hw'⟩ := storeM_bind_eq_some hw₀
                    exact ih.whnf_inv ((StorePres.foldrSpineMStore ih.apply_pres).pres v' stb sA hsb hf) hw'
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw₀; exact hfb s₀ hs₀ hw₀
  · simp only [hbin, Bool.false_eq_true, ↓reduceIte] at hw₀; exact hfb s₀ hs₀ hw₀

private theorem whnf_step_pres_quot {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (unfoldDelta : Bool) (vctx : VCtx) (v : Val)
    (pos : Nat) (nArgs vaIdx : Nat) (vsp : List Val) :
    StorePres (StoreInv E ℓ) (match splitHeadArgs vsp nArgs with
      | some (qargs, rest) => do
        let vf ← StoreM.ofOption qargs[3]?
        let va ← StoreM.ofOption qargs[vaIdx]?
        let qa' ← whnfM kE ka ℓ fuel true vctx va
        match qa' with
        | .neutral (.head (.quot pos' .mk _)) spMk =>
          if pos' == pos && spMk.length == 3 then
            match spMk[0]? with
            | some a => do
              let vr ← applyM kE ka ℓ fuel vf a
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vr rest
              whnfM kE ka ℓ fuel unfoldDelta vctx v'
            | none => pure v
          else pure v
        | _ => pure v
      | none => pure v) := by
  cases splitHeadArgs vsp nArgs with
  | none => exact StorePres.pure _
  | some p =>
    rcases p with ⟨qargs, rest⟩
    refine StorePres.bind (StorePres.ofOption _) fun vf =>
      StorePres.bind (StorePres.ofOption _) fun va =>
      StorePres.bind (ih.whnf_pres true vctx va) fun qa' => ?_
    cases qa' with
    | neutral hh spMk =>
      cases hh with
      | head kh =>
        cases kh with
        | quot pos' kind' _ =>
          cases kind' with
          | mk =>
            dsimp only
            split; swap; exact StorePres.pure _
            cases spMk[0]? with
            | none => exact StorePres.pure _
            | some a =>
              exact StorePres.bind (ih.apply_pres vf a) fun vr =>
                StorePres.bind (StorePres.foldrSpineMStore ih.apply_pres) fun v' =>
                  ih.whnf_pres unfoldDelta vctx v'
          | _ => exact StorePres.pure _
        | _ => exact StorePres.pure _
      | _ => exact StorePres.pure _
    | _ => exact StorePres.pure _

private theorem whnf_step_pres_structProj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (unfoldDelta : Bool) (vctx : VCtx) (v : Val)
    (pos s f : Nat) (vmaj : Val) (vsp : List Val) :
    StorePres (StoreInv E ℓ) (do
      let maj' ← whnfM kE ka ℓ fuel true vctx vmaj
      match maj' with
      | .neutral (.head (.ctor pos' s' c' _)) spC =>
        if pos' == pos && s' == s && c' == 0 then
          match kE[pos]? with
          | some (.inductive kI) =>
            match kI.ctors[s]?.bind (·[0]?) with
            | some kc =>
              let np := kI.params.size
              let nf := kc.ordinary.size
              if spC.length == np + nf && f < nf then
                let cargs := Array.mk spC.reverse
                match cargs[np + f]? with
                | some vf => do
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
                  whnfM kE ka ℓ fuel unfoldDelta vctx v'
                | none => pure v
              else pure v
            | none => pure v
          | _ => pure v
        else pure v
      | _ => pure v) := by
  refine StorePres.bind (ih.whnf_pres true vctx vmaj) fun maj' => ?_
  cases maj' with
  | neutral hh spC =>
    cases hh with
    | head kh =>
      cases kh with
      | ctor pos' s' c' _ =>
        dsimp only
        split; swap; exact StorePres.pure _
        cases kE[pos]? with
        | none => exact StorePres.pure _
        | some ent =>
          cases ent with
          | «inductive» kI =>
            dsimp only
            cases kI.ctors[s]?.bind (·[0]?) with
            | none => exact StorePres.pure _
            | some kc =>
              dsimp only
              split; swap; exact StorePres.pure _
              cases (Array.mk spC.reverse)[kI.params.size + f]? with
              | none => exact StorePres.pure _
              | some vf =>
                exact StorePres.bind (StorePres.foldrSpineMStore ih.apply_pres) fun _ =>
                  ih.whnf_pres unfoldDelta vctx _
          | _ => exact StorePres.pure _
      | _ => exact StorePres.pure _
    | _ => exact StorePres.pure _
  | _ => exact StorePres.pure _

private theorem whnf_step_pres_proj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (unfoldDelta : Bool) (vctx : VCtx) (v : Val)
    (pos s : Nat) (fi : Nat ⊕ Nat) (vmaj : Val) (vsp : List Val) :
    StorePres (StoreInv E ℓ) (do
      let maj' ← whnfM kE ka ℓ fuel true vctx vmaj
      match maj' with
      | .neutral (.head (.ctor pos' s' c' _)) spC =>
        if pos' == pos && s' == s && c' == 0 then
          match kE[pos]? with
          | some (.inductive kI) =>
            match kI.ctors[s]?.bind (·[0]?) with
            | some kc =>
              let np := kI.params.size
              let nf := kc.ordinary.size
              let nr := kc.recursive.size
              if spC.length == np + nf + nr then
                let cargs := Array.mk spC.reverse
                let vf? := match fi with
                  | .inl f => if f < nf then cargs[np + f]? else none
                  | .inr r => if r < nr then cargs[np + nf + r]? else none
                match vf? with
                | some vf => do
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
                  whnfM kE ka ℓ fuel unfoldDelta vctx v'
                | none => pure v
              else pure v
            | none => pure v
          | _ => pure v
        else pure v
      | _ => pure v) := by
  refine StorePres.bind (ih.whnf_pres true vctx vmaj) fun maj' => ?_
  cases maj' with
  | neutral hh spC =>
    cases hh with
    | head kh =>
      cases kh with
      | ctor pos' s' c' _ =>
        dsimp only
        split; swap; exact StorePres.pure _
        cases kE[pos]? with
        | none => exact StorePres.pure _
        | some ent =>
          cases ent with
          | «inductive» kI =>
            dsimp only
            cases kI.ctors[s]?.bind (·[0]?) with
            | none => exact StorePres.pure _
            | some kc =>
              dsimp only
              split; swap; exact StorePres.pure _
              cases (match fi with
                | .inl f => if f < kc.ordinary.size then (Array.mk spC.reverse)[kI.params.size + f]? else none
                | .inr r => if r < kc.recursive.size then (Array.mk spC.reverse)[kI.params.size + kc.ordinary.size + r]? else none) with
              | none => exact StorePres.pure _
              | some vf =>
                exact StorePres.bind (StorePres.foldrSpineMStore ih.apply_pres) fun _ =>
                  ih.whnf_pres unfoldDelta vctx _
          | _ => exact StorePres.pure _
      | _ => exact StorePres.pure _
    | _ => exact StorePres.pure _
  | _ => exact StorePres.pure _

private theorem whnf_step_proj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pu pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {hs : s < ι.nsorts} {c : Fin (ι.nctors ⟨s, hs⟩)} {hi : IsEmpty (Fin (ι.nindices ⟨s, hs⟩))}
    {lsP : Fin ι.nlevels → Level ℓ} {vP : Level ℓ} {psP : Fin ι.nparams → Expr ζ ℓ vctx.size}
    {fieldIdxNat : Nat ⊕ Nat} {fieldIdx : Fin (ι.ctors ⟨s, hs⟩ c).nfields ⊕ Fin (ι.ctors ⟨s, hs⟩ c).nrecFields}
    {vmaj w₀ : Val} {vsp : List Val} {maj' : Expr ζ ℓ vctx.size} {sp' : List (Expr ζ ℓ vctx.size)}
    {T0 Th : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hfi : fieldIdxNat = Sum.map Fin.val Fin.val fieldIdx)
    (hOK : GenericProjOK E η ηU ⟨s, hs⟩ c hi lsP vP fieldIdx)
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hvRep : Val.Rep E Γ (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
      (applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj') sp'))
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hT0 : E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj') sp' : T0)
    (hheadTy : E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj' : Th)
    (hw : (do
      let maj' ← whnfM kE ka ℓ fuel true vctx vmaj
      match maj' with
      | .neutral (.head (.ctor pos' s' c' _)) spC =>
        if pos' == pos && s' == s && c' == 0 then
          match kE[pos]? with
          | some (.inductive kI) =>
            match kI.ctors[s]?.bind (·[0]?) with
            | some kc =>
              let np := kI.params.size
              let nf := kc.ordinary.size
              let nr := kc.recursive.size
              if spC.length == np + nf + nr then
                let cargs := Array.mk spC.reverse
                let vf? := match fieldIdxNat with
                  | .inl f => if f < nf then cargs[np + f]? else none
                  | .inr r => if r < nr then cargs[np + nf + r]? else none
                match vf? with
                | some vf => do
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
                  whnfM kE ka ℓ fuel unfoldDelta vctx v'
                | none => pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
              else pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
            | none => pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
          | _ => pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
        else pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)
      | _ => pure (.neutral (.proj pu pos s fieldIdxNat vmaj) vsp)) st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj') sp' : T →
        E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj') sp' ≡ r : T := by
  dsimp only at hw
  obtain ⟨majV, s₁, hmajW, hw⟩ := storeM_bind_eq_some hw
  have hs₁ := ih.whnf_inv hst hmajW
  have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
    have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hheadTy
    exact ⟨_, hm.right⟩
  obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst hΓ hctx hdmaj hmajTy0 hmajW
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i pos' s' c' fls₂ spC
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨hpeq, hseq⟩, hceq⟩ := hmatch
  subst pos'; subst s'; subst hceq
  obtain ⟨hs', hc', hctorSat⟩ := ctorHead_sat_inv hE hΓ hlu hrmaj
  obtain rfl := hOK.ctorUnique ⟨0, hc'⟩
  obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have hc0_lt : 0 < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc'
  rw [hkI] at hw; dsimp only at hw
  simp only [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc0_lt] at hw
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i hspCLen
  simp only [beq_iff_eq] at hspCLen
  have hcden := hden.ctors ⟨s, hs⟩ ⟨0, hc'⟩
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hspCLen' : spC.length = ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨0, hc'⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨0, hc'⟩).nrecFields := by
    rw [hspCLen, hnp, hcden.ordinarySize, hcden.recursiveSize]
  obtain ⟨rls₂, ps₂', fds', rec', _, _, _, hdfds', hdrec', hrmajCtor⟩ := hctorSat hspCLen'
  subst hfi
  have hfieldStep : ∃ vf, Val.Rep E Γ vf (fieldIdx.elim fds' rec') ∧
      (do let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
          whnfM kE ka ℓ fuel unfoldDelta vctx v') s₁ = .ok (w₀, s') := by
    cases fieldIdx with
    | inl f =>
      have hf_lt : f.val < ((kI.ctors[s]'hs_lt)[0]'hc0_lt).ordinary.size := by
        rw [hcden.ordinarySize]; exact f.isLt
      have hget_lt : kI.params.size + f.val < (Array.mk spC.reverse).size := by
        simp [hspCLen', hnp]; omega
      dsimp only [Sum.map, Sum.elim, Function.comp] at hw
      simp only [hf_lt, ↓reduceIte, Array.getElem?_eq_getElem hget_lt] at hw
      exact ⟨(Array.mk spC.reverse)[kI.params.size + f.val]'hget_lt, by simpa [hnp] using hdfds' f, hw⟩
    | inr r =>
      have hr_lt : r.val < ((kI.ctors[s]'hs_lt)[0]'hc0_lt).recursive.size := by
        rw [hcden.recursiveSize]; exact r.isLt
      have hget_lt : kI.params.size + ((kI.ctors[s]'hs_lt)[0]'hc0_lt).ordinary.size + r.val < (Array.mk spC.reverse).size := by
        simp [hspCLen', hnp, hcden.ordinarySize]
      dsimp only [Sum.map, Sum.elim, Function.comp] at hw
      simp only [hr_lt, ↓reduceIte, Array.getElem?_eq_getElem hget_lt] at hw
      exact ⟨(Array.mk spC.reverse)[kI.params.size + ((kI.ctors[s]'hs_lt)[0]'hc0_lt).ordinary.size + r.val]'hget_lt,
        by simpa [hnp, hcden.ordinarySize] using hdrec' r, hw⟩
  obtain ⟨vf, hvfRep, hw⟩ := hfieldStep
  obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hvfRep hlen hsp hfold
  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj') sp' : T →
      E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj') sp' ≡ r' : T := fun T hT => by
    have hhead : ∀ {Th'}, E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj' : Th' →
        E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj' ≡ fieldIdx.elim fds' rec' : Th' := fun h => by
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv h
      have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      have hmeq0 := hdefmaj _ hmajTy
      have hmeq : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ (fun j => ⟦rls₂ j⟧) ps₂' fds' rec' :
          .ind η ⟨s, hs⟩ lsP psP hi.elim := hmeq0.trans (hrmajCtor _ hmeq0.right)
      have ⟨psC, fdsC, recC, hpsC, hfdsC, hrecC, _, htyC⟩ := Defeq.ctor_inv hmeq.right
      have htyDef := typeEq_sort_left hE hΓ htyC (.indDF hpsu hi.elim)
      have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
      have hpsC_to_P : ∀ q, E[Γ] ⊢ psC q ≡ psP q : (E.get η).block.paramType (fun j => ⟦rls₂ j⟧) psC q := fun q =>
        Defeq.retype hE hΓ (hpsEq q).choose_spec.symm (hpsC q).left
      have hctorEq : E[Γ] ⊢ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP ps₂' fds' rec' ≡
          .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP psP fds' rec' : .ind η ⟨s, hs⟩ lsP psP hi.elim := by
        subst hlevEq
        have hleft := Defeq.ctorDF hpsC hfdsC hrecC
          (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsC (fun g _ => hfdsC g))
          (fun f => (hB.recursiveFieldExpr_congr _ _ f hpsC hfdsC).choose_spec)
          (Defeq.indDF hpsC fun i => hB.targetIndex_congr _ _ i hpsC hfdsC)
        have hright := Defeq.ctorDF hpsC_to_P hfdsC hrecC
          (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsC_to_P (fun g _ => hfdsC g))
          (fun f => (hB.recursiveFieldExpr_congr _ _ f hpsC_to_P hfdsC).choose_spec)
          (Defeq.indDF hpsC_to_P fun i => hB.targetIndex_congr _ _ i hpsC_to_P hfdsC)
        exact Defeq.retype hE hΓ (hleft.symm.trans hright) hmeq.right
      have hmeq' : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP psP fds' rec' :
          .ind η ⟨s, hs⟩ lsP psP hi.elim := by
        have hmeq1 : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP ps₂' fds' rec' :
            .ind η ⟨s, hs⟩ lsP psP hi.elim := hlevEq ▸ hmeq
        exact hmeq1.trans hctorEq
      have hcongr := hOK.congr hE hpsu hmeq'
      have hiota := hOK.iota hE hΓ hpsu hmeq'.right
      exact Defeq.retype hE hΓ (hcongr.trans (Defeq.retype hE hΓ hiota hcongr.right)) h
    have h1 := applySpine_head_defeq hE hΓ hhead hT
    exact h1.trans (hdefr' T h1.right)
  obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step_const {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos nlevels : Nat} {kind : ConstKind} {η : Head ζ (.const kind nlevels)}
    {fls : Array FLevel} {rls : Fin nlevels → RawLevel ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.const kind nlevels, η⟩)
    (hls : fls.size = nlevels)
    (hdls : ∀ j : Fin nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hvRep : Val.Rep E Γ (.neutral (.const pos fls) vsp) (applySpine (.const η fun j => ⟦rls j⟧) sp'))
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hT0 : E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T0)
    (hw : (let fallback (stF : Store) : Except Bool (Val × Store) :=
        if unfoldDelta then
          match kE[pos]? with
          | some (.«def» _ _ val _) =>
            (do
              let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
              whnfM kE ka ℓ fuel unfoldDelta vctx v') stF
          | _ => .ok (.neutral (.const pos fls) vsp, stF)
        else .ok (.neutral (.const pos fls) vsp, stF)
      if ka.isBinOp pos && fls.isEmpty then
        match ka.natPos?, splitFirstTwoArgs vsp with
        | some natPos, some (va, vb, rest) =>
          if unfoldDelta || (va.isClosed && vb.isClosed) then
            match whnfToNatM kE ka ℓ fuel vctx natPos va st with
            | .ok (some a, st1) =>
              match whnfToNatM kE ka ℓ fuel vctx natPos vb st1 with
              | .ok (some b, st2) =>
                match ka.evalBinOp pos a b with
                | some out =>
                  (do
                    let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) (evalAccelBinOpVal out) rest
                    whnfM kE ka ℓ fuel unfoldDelta vctx v') st2
                | none => fallback st2
              | .ok (none, st2) => fallback st2
              | .error hf => fallback ({ st1 with hitFuel := st1.hitFuel || hf })
            | .ok (none, st1) => fallback st1
            | .error hf => fallback ({ st with hitFuel := st.hitFuel || hf })
          else fallback st
        | _, _ => fallback st
      else fallback st) = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
        E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r : T := by
  dsimp only at hw
  have hfallback : ∀ sF, StoreInv E ℓ sF →
      (if unfoldDelta = true then
        match kE[pos]? with
        | some (.«def» _ _ val _) =>
          (do
            let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
            let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
            whnfM kE ka ℓ fuel unfoldDelta vctx v') sF
        | _ => .ok (.neutral (.const pos fls) vsp, sF)
      else .ok (.neutral (.const pos fls) vsp, sF)) = .ok (w₀, s') →
      ∃ r : Expr ζ ℓ vctx.size, Val.Rep E Γ w₀ r ∧
        ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
          E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r : T := by
    intro sF hsF hwf
    split at hwf; swap
    · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
    cases hget : kE[pos]? with
    | none => rw [hget] at hwf; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
    | some ent =>
      rw [hget] at hwf
      cases ent with
      | «def» nl ty val height =>
        obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain ⟨vb, s₁, hev, hwf⟩ := storeM_bind_eq_some hwf
        obtain ⟨v', s₂, hfold, hwf⟩ := storeM_bind_eq_some hwf
        have hs₁ := ih.eval_inv hsF hev
        obtain ⟨rb, hrb, hdefb⟩ := ih.eval hsF hΓ hvalDen (EnvRep.of_nil hls hdls) hev
        obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hrb hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
            E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r' : T := fun T hT => by
          have hdelta : ∀ {Th'}, E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) : Th' →
              E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) ≡ rb : Th' := fun h => by
            have h1 := WHRed.delta_defeq hE h
            have hsub := Expr.subst_closed ((E.get η).defValue.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 vctx.size)
            have h2 := hdefb _ (by rw [hsub]; exact h1.right)
            rw [hsub] at h2
            exact h1.trans h2
          have h1 := applySpine_head_defeq hE hΓ hdelta hT
          exact h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hwf
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | _ => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
  split at hw; swap
  · exact hfallback st hst hw
  rename_i hbinCond
  simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hbinCond
  obtain ⟨_, hfls0⟩ := hbinCond
  have hnl0 : nlevels = 0 := by omega
  subst hnl0
  cases hnp : ka.natPos? with
  | none => rw [hnp] at hw; exact hfallback st hst hw
  | some natPos =>
    cases hsp2 : splitFirstTwoArgs vsp with
    | none => rw [hnp, hsp2] at hw; exact hfallback st hst hw
    | some p2 =>
      rcases p2 with ⟨va, vb, rest⟩
      rw [hnp, hsp2] at hw; dsimp only at hw
      have hvspEq : vsp = rest ++ [vb, va] := splitFirstTwoArgs_eq hsp2
      split at hw; swap; · exact hfallback st hst hw
      cases hwa : whnfToNatM kE ka ℓ fuel vctx natPos va st with
      | error hf => rw [hwa] at hw; exact hfallback { st with hitFuel := st.hitFuel || hf } hst hw
      | «ok» qa =>
        rcases qa with ⟨ma, sta⟩
        rw [hwa] at hw
        have hsa := ih.whnfToNat_inv hst hwa
        cases ma with
        | none => exact hfallback sta hsa hw
        | some a =>
          dsimp only at hw
          cases hwb : whnfToNatM kE ka ℓ fuel vctx natPos vb sta with
          | error hf => rw [hwb] at hw; exact hfallback { sta with hitFuel := sta.hitFuel || hf } hsa hw
          | «ok» qb =>
            rcases qb with ⟨mb, stb⟩
            rw [hwb] at hw
            have hsb := ih.whnfToNat_inv hsa hwb
            cases mb with
            | none => exact hfallback stb hsb hw
            | some b =>
              dsimp only at hw
              cases hev : ka.evalBinOp pos a b with
              | none => rw [hev] at hw; exact hfallback stb hsb hw
              | some out =>
                rw [hev] at hw; dsimp only at hw
                obtain ⟨ηNat, hluNat⟩ := hka.nat natPos hnp
                have hlen' : sp'.length = rest.length + 2 := by
                  rw [← hlen, hvspEq, List.length_append]; rfl
                let rest' : List (Expr ζ ℓ vctx.size) := sp'.take rest.length
                let b' : Expr ζ ℓ vctx.size := sp'[rest.length]'(by omega)
                let a' : Expr ζ ℓ vctx.size := sp'[rest.length + 1]'(by omega)
                have hsp'Eq : sp' = rest' ++ [b', a'] := by
                  apply List.ext_getElem (by simp [rest', hlen'])
                  intro i hi1 hi2
                  by_cases hlt : i < rest.length
                  · rw [List.getElem_append_left (by simp [rest']; omega)]
                    simp [rest']
                  · rw [List.getElem_append_right (by simp [rest']; omega)]
                    have hsz : rest'.length = rest.length := by simp [rest']; omega
                    by_cases heqi : i = rest.length
                    · subst heqi; simp [hsz, b']
                    · have heqi2 : i = rest.length + 1 := by omega
                      subst heqi2; simp [hsz, a']
                have hrestLen : rest.length = rest'.length := by simp [rest']; omega
                have hrestRep : ∀ (i : Nat) (hi : i < rest.length),
                    Val.Rep E Γ rest[i] (rest'[i]'(hrestLen ▸ hi)) := fun i hi => by
                  have h := hsp i (by rw [hvspEq, List.length_append]; omega)
                  have hv1 : vsp[i]'(by rw [hvspEq, List.length_append]; omega) = rest[i] := by
                    simp [hvspEq, List.getElem_append_left hi]
                  have hs1 : sp'[i]'(by omega) = rest'[i]'(hrestLen ▸ hi) := by
                    simp [rest']
                  rwa [hv1, hs1] at h
                have haRep : Val.Rep E Γ va a' := by
                  have h := hsp (rest.length + 1) (by simp [hvspEq])
                  have hv1 : vsp[rest.length + 1]'(by simp [hvspEq]) = va := by
                    simp [hvspEq, List.getElem_append_right (by omega : rest.length ≤ rest.length + 1)]
                  rwa [hv1] at h
                have hbRep : Val.Rep E Γ vb b' := by
                  have h := hsp rest.length (by simp [hvspEq])
                  have hv1 : vsp[rest.length]'(by simp [hvspEq]) = vb := by
                    simp [hvspEq, List.getElem_append_right (Nat.le_refl _)]
                  rwa [hv1] at h
                have hlv0 : (fun j : Fin 0 => (⟦rls j⟧ : Level ℓ)) = ![] := funext fun j => j.elim0
                have hspApp : applySpine (.const η fun j => ⟦rls j⟧) sp' =
                    applySpine (Expr.op₂ η a' b') rest' := by
                  rw [hsp'Eq, applySpine_append, hlv0]; rfl
                have ⟨Top0, hopTy0⟩ := applySpine_head_typed (hspApp ▸ hT0)
                have ⟨_, _, hop1Ty0, hbTy0, _⟩ := Defeq.app_inv hopTy0
                have ⟨_, _, _, haTy0, _⟩ := Defeq.app_inv hop1Ty0
                have hdefa := ih.whnfToNat hst hluNat hΓ hctx haRep ⟨_, haTy0⟩ hwa
                have hdefb := ih.whnfToNat hsa hluNat hΓ hctx hbRep ⟨_, hbTy0⟩ hwb
                obtain ⟨res', hresRep, hresEq⟩ := evalAccelBinOpVal_rep hE hΓ hka hnp hluNat hlu hev
                obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
                obtain ⟨hs₂, r', hr', hdefr'⟩ :=
                  foldrSpineM_apply_sound hE ih hsb hΓ hresRep hrestLen hrestRep hfold
                have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
                    E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r' : T := fun T hT => by
                  rw [hspApp] at hT ⊢
                  have hhead : ∀ {Th'}, E[Γ] ⊢ Expr.op₂ η a' b' : Th' →
                      E[Γ] ⊢ Expr.op₂ η a' b' ≡ res' : Th' := fun h => by
                    have ⟨_, _, hf1, hb1, hTb⟩ := Defeq.app_inv h
                    have ⟨_, _, hf0, ha1, hTa⟩ := Defeq.app_inv hf1
                    have ⟨_, hπ0⟩ := hf0.regular
                    have ⟨⟨_, hA0⟩, ⟨_, hB0⟩⟩ := hπ0.forallE_inv
                    have haEq := hdefa _ ha1
                    have hop1Eq : E[Γ] ⊢ .app (.const η ![]) a' ≡ .app (.const η ![]) (Expr.natLit ηNat a) : _ :=
                      hTa.symm.conv (.appDF hA0 hB0 hf0 haEq (hB0.inst_congr haEq))
                    have ⟨_, hπ1⟩ := hop1Eq.regular
                    have ⟨⟨_, hA1⟩, ⟨_, hB1⟩⟩ := hπ1.forallE_inv
                    have hbEq := hdefb _ hb1
                    have hop2Eq : E[Γ] ⊢ Expr.op₂ η a' b' ≡ Expr.op₂ η (Expr.natLit ηNat a) (Expr.natLit ηNat b) : _ :=
                      hTb.symm.conv (.appDF hA1 hB1 hop1Eq hbEq (hB1.inst_congr hbEq))
                    exact hop2Eq.trans (hresEq _ hop2Eq.right)
                  have h1 := applySpine_head_defeq hE hΓ hhead hT
                  exact h1.trans (hdefr' T h1.right)
                obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
                exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step_quot_lift {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos : Nat} {qr : QuotRule} {η : Head ζ (.quot qr)}
    {fls : Array FLevel} {rls : List (RawLevel ℓ)} {H : HeadSpec ζ ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hls : fls.size = rls.length)
    (hdls : ∀ (i : Nat) (h : i < rls.length), FLevel.Denotes (fls[i]'(hls.symm ▸ h)) (rls[i]'h))
    (hH : quotHeadSpec E η .lift (rls.map Quotient.mk') = some H)
    (hvRep : Val.Rep E Γ (.neutral (.head (.quot pos .lift fls)) vsp) (applySpine H.term.wkClosed sp'))
    (hT0 : E[Γ] ⊢ applySpine H.term.wkClosed sp' : T0)
    (hw : (match splitHeadArgs vsp 6 with
      | some (qargs, rest) => do
        let vf ← StoreM.ofOption qargs[3]?
        let va ← StoreM.ofOption qargs[5]?
        let qa' ← whnfM kE ka ℓ fuel true vctx va
        match qa' with
        | .neutral (.head (.quot pos' .mk _)) spMk =>
          if pos' == pos && spMk.length == 3 then
            match spMk[0]? with
            | some a => do
              let vr ← applyM kE ka ℓ fuel vf a
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vr rest
              whnfM kE ka ℓ fuel unfoldDelta vctx v'
            | none => pure (.neutral (.head (.quot pos .lift fls)) vsp)
          else pure (.neutral (.head (.quot pos .lift fls)) vsp)
        | _ => pure (.neutral (.head (.quot pos .lift fls)) vsp)
      | none => pure (.neutral (.head (.quot pos .lift fls)) vsp)) st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine H.term.wkClosed sp' : T →
        E[Γ] ⊢ applySpine H.term.wkClosed sp' ≡ r : T := by
  cases rls with
  | nil => simp [quotHeadSpec] at hH
  | cons rl₁ rest₁ =>
    cases rest₁ with
    | nil => simp [quotHeadSpec] at hH
    | cons rl₂ rest₂ =>
      cases rest₂ with
      | cons _ _ => simp [quotHeadSpec] at hH
      | nil =>
        have hkhQ : KHead.Denotes E ℓ (.quot pos .lift fls) H := .quot hlu hls hdls hH
        simp only [List.map_cons, List.map_nil, quotHeadSpec, Option.some.injEq] at hH
        subst hH
        cases hsplit : splitHeadArgs vsp 6 with
        | none =>
          rw [hsplit] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw
          exact ⟨_, hvRep, fun _ h => h⟩
        | some qp =>
          rcases qp with ⟨qargs, rest⟩
          rw [hsplit] at hw; dsimp only at hw
          obtain ⟨args', rest', hqsz, hrlen, hargsRep, hrestRep, _, hsat⟩ :=
            splitHeadArgs_rep hE hΓ hkhQ hvRep hsplit
          dsimp only at hqsz
          have h3lt : 3 < qargs.size := by omega
          have h5lt : 5 < qargs.size := by omega
          rw [Array.getElem?_eq_getElem h3lt, Array.getElem?_eq_getElem h5lt] at hw
          simp only [StoreM.ofOption, Bind.bind, StoreM.bind, pure] at hw
          obtain ⟨qaV, s₁, hqaW, hw⟩ := storeM_bind_eq_some hw
          have hs₁ := ih.whnf_inv hst hqaW
          let a0 := args' ⟨0, by dsimp; omega⟩
          let a1 := args' ⟨1, by dsimp; omega⟩
          let a2 := args' ⟨2, by dsimp; omega⟩
          let a3 := args' ⟨3, by dsimp; omega⟩
          let a4 := args' ⟨4, by dsimp; omega⟩
          let a5 := args' ⟨5, by dsimp; omega⟩
          have hsatBody : ∀ T, E[Γ] ⊢ applySpine ((quotHeadSpec E η .lift [⟦rl₁⟧, ⟦rl₂⟧] |>.get
              (by simp [quotHeadSpec])).term.wkClosed) sp' : T →
              E[Γ] ⊢ applySpine ((quotHeadSpec E η .lift [⟦rl₁⟧, ⟦rl₂⟧] |>.get
              (by simp [quotHeadSpec])).term.wkClosed) sp' ≡
                applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4 a5) rest' : T := fun T hT => by
            dsimp only [quotHeadSpec, Option.get_some, Expr.subst, Quotient.mk', a0, a1, a2, a3, a4, a5] at hsat; exact hsat T hT
          have ⟨_, hqHeadTy⟩ := applySpine_head_typed (hsatBody T0 hT0).right
          have haTy0 : ∃ Ta, E[Γ] ⊢ a5 : Ta := by
            have ⟨_, _, _, _, _, _, _, _, _, _, _, ha', _⟩ := Defeq.quotLift_prem hqHeadTy
            exact ⟨_, ha'.right⟩
          obtain ⟨ra, hra, hdefa⟩ := ih.whnf hst hΓ hctx (hargsRep ⟨5, by dsimp; omega⟩) haTy0 hqaW
          split at hw; swap
          · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
          rename_i pos' flq spMk
          split at hw; swap
          · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
          rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hpeq, hspMkLen⟩ := hcond
          subst pos'
          obtain ⟨rlq, αq, rq, aq, haqRep, hraMk⟩ := quotMkHead_sat_inv hE hΓ hlu hra hspMkLen
          have h0lt : 0 < spMk.length := by omega
          rw [List.getElem?_eq_getElem h0lt] at hw; dsimp only at hw
          obtain ⟨vr₀, s₂, happ, hw⟩ := storeM_bind_eq_some hw
          obtain ⟨v', s₃, hfold, hw⟩ := storeM_bind_eq_some hw
          have hs₂ := ih.apply_inv hs₁ happ
          obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hs₁ hΓ (hargsRep ⟨3, by dsimp; omega⟩) haqRep happ
          obtain ⟨hs₃, rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hs₂ hΓ hr₀ hrlen hrestRep hfold
          have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4 a5) rest' : T →
              E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4 a5) rest' ≡ rSp : T := fun T hT => by
            have hhead : ∀ {Th'}, E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4 a5 : Th' →
                E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4 a5 ≡ r₀ : Th' := fun h => by
              have h1 := (Frame.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ a0 a1 a2 a3 a4).plug_defeq hE hΓ
                (fun hm => (hdefa _ hm).trans (hraMk _ (hdefa _ hm).right)) h
              have h2 := WHRed.quotIota_defeq hE hΓ h1.right
              exact h1.trans (h2.trans (hdefr₀ _ h2.right))
            have h1 := applySpine_head_defeq hE hΓ hhead hT
            exact h1.trans (hdefrSp T h1.right)
          obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₃ hΓ hctx hrSp ⟨T0, (hstep1 T0 (hsatBody T0 hT0).right).right⟩ hw
          exact ⟨r, hr, fun T hT =>
            (hsatBody T hT).trans ((hstep1 T (hsatBody T hT).right).trans
              (hdefr T (hstep1 T (hsatBody T hT).right).right))⟩

private theorem whnf_step_quot_ind {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos : Nat} {qr : QuotRule} {η : Head ζ (.quot qr)}
    {fls : Array FLevel} {rls : List (RawLevel ℓ)} {H : HeadSpec ζ ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hls : fls.size = rls.length)
    (hdls : ∀ (i : Nat) (h : i < rls.length), FLevel.Denotes (fls[i]'(hls.symm ▸ h)) (rls[i]'h))
    (hH : quotHeadSpec E η .ind (rls.map Quotient.mk') = some H)
    (hvRep : Val.Rep E Γ (.neutral (.head (.quot pos .ind fls)) vsp) (applySpine H.term.wkClosed sp'))
    (hT0 : E[Γ] ⊢ applySpine H.term.wkClosed sp' : T0)
    (hw : (match splitHeadArgs vsp 5 with
      | some (qargs, rest) => do
        let vf ← StoreM.ofOption qargs[3]?
        let va ← StoreM.ofOption qargs[4]?
        let qa' ← whnfM kE ka ℓ fuel true vctx va
        match qa' with
        | .neutral (.head (.quot pos' .mk _)) spMk =>
          if pos' == pos && spMk.length == 3 then
            match spMk[0]? with
            | some a => do
              let vr ← applyM kE ka ℓ fuel vf a
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vr rest
              whnfM kE ka ℓ fuel unfoldDelta vctx v'
            | none => pure (.neutral (.head (.quot pos .ind fls)) vsp)
          else pure (.neutral (.head (.quot pos .ind fls)) vsp)
        | _ => pure (.neutral (.head (.quot pos .ind fls)) vsp)
      | none => pure (.neutral (.head (.quot pos .ind fls)) vsp)) st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine H.term.wkClosed sp' : T →
        E[Γ] ⊢ applySpine H.term.wkClosed sp' ≡ r : T := by
  cases rls with
  | nil => simp [quotHeadSpec] at hH
  | cons rl₁ rest₁ =>
    cases rest₁ with
    | cons _ _ => simp [quotHeadSpec] at hH
    | nil =>
      have hkhQ : KHead.Denotes E ℓ (.quot pos .ind fls) H := .quot hlu hls hdls hH
      simp only [List.map_cons, List.map_nil, quotHeadSpec, Option.some.injEq] at hH
      subst hH
      cases hsplit : splitHeadArgs vsp 5 with
      | none =>
        rw [hsplit] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw
        exact ⟨_, hvRep, fun _ h => h⟩
      | some qp =>
        rcases qp with ⟨qargs, rest⟩
        rw [hsplit] at hw; dsimp only at hw
        obtain ⟨args', rest', hqsz, hrlen, hargsRep, hrestRep, _, hsat⟩ :=
          splitHeadArgs_rep hE hΓ hkhQ hvRep hsplit
        dsimp only at hqsz
        have h3lt : 3 < qargs.size := by omega
        have h4lt : 4 < qargs.size := by omega
        rw [Array.getElem?_eq_getElem h3lt, Array.getElem?_eq_getElem h4lt] at hw
        simp only [StoreM.ofOption, Bind.bind, StoreM.bind, pure] at hw
        obtain ⟨qaV, s₁, hqaW, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.whnf_inv hst hqaW
        let a0 := args' ⟨0, by dsimp; omega⟩
        let a1 := args' ⟨1, by dsimp; omega⟩
        let a2 := args' ⟨2, by dsimp; omega⟩
        let a3 := args' ⟨3, by dsimp; omega⟩
        let a4 := args' ⟨4, by dsimp; omega⟩
        have hsatBody : ∀ T, E[Γ] ⊢ applySpine ((quotHeadSpec E η .ind [⟦rl₁⟧] |>.get
            (by simp [quotHeadSpec])).term.wkClosed) sp' : T →
            E[Γ] ⊢ applySpine ((quotHeadSpec E η .ind [⟦rl₁⟧] |>.get
            (by simp [quotHeadSpec])).term.wkClosed) sp' ≡
              applySpine (.quotInd η ⟦rl₁⟧ a0 a1 a2 a3 a4) rest' : T := fun T hT => by
          dsimp only [quotHeadSpec, Option.get_some, Expr.subst, Quotient.mk', a0, a1, a2, a3, a4] at hsat; exact hsat T hT
        have ⟨_, hqHeadTy⟩ := applySpine_head_typed (hsatBody T0 hT0).right
        have haTy0 : ∃ Ta, E[Γ] ⊢ a4 : Ta := by
          have ⟨_, _, _, _, _, _, _, _, _, ha', _, _⟩ := Defeq.quotInd_prem hqHeadTy
          exact ⟨_, ha'.right⟩
        obtain ⟨ra, hra, hdefa⟩ := ih.whnf hst hΓ hctx (hargsRep ⟨4, by dsimp; omega⟩) haTy0 hqaW
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' flq spMk
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hpeq, hspMkLen⟩ := hcond
        subst pos'
        obtain ⟨rlq, αq, rq, aq, haqRep, hraMk⟩ := quotMkHead_sat_inv hE hΓ hlu hra hspMkLen
        have h0lt : 0 < spMk.length := by omega
        rw [List.getElem?_eq_getElem h0lt] at hw; dsimp only at hw
        obtain ⟨vr₀, s₂, happ, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₃, hfold, hw⟩ := storeM_bind_eq_some hw
        have hs₂ := ih.apply_inv hs₁ happ
        obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hs₁ hΓ (hargsRep ⟨3, by dsimp; omega⟩) haqRep happ
        obtain ⟨hs₃, rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hs₂ hΓ hr₀ hrlen hrestRep hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotInd η ⟦rl₁⟧ a0 a1 a2 a3 a4) rest' : T →
            E[Γ] ⊢ applySpine (.quotInd η ⟦rl₁⟧ a0 a1 a2 a3 a4) rest' ≡ rSp : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ .quotInd η ⟦rl₁⟧ a0 a1 a2 a3 a4 : Th' →
              E[Γ] ⊢ .quotInd η ⟦rl₁⟧ a0 a1 a2 a3 a4 ≡ r₀ : Th' := fun h => by
            have h1 := (Frame.quotInd η ⟦rl₁⟧ a0 a1 a2 a3).plug_defeq hE hΓ
              (fun hm => (hdefa _ hm).trans (hraMk _ (hdefa _ hm).right)) h
            have h2 := WHRed.quotIndIota_defeq hE hΓ h1.right
            exact h1.trans (h2.trans (hdefr₀ _ h2.right))
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefrSp T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₃ hΓ hctx hrSp ⟨T0, (hstep1 T0 (hsatBody T0 hT0).right).right⟩ hw
        exact ⟨r, hr, fun T hT =>
          (hsatBody T hT).trans ((hstep1 T (hsatBody T hT).right).trans
            (hdefr T (hstep1 T (hsatBody T hT).right).right))⟩

private theorem whnf_step_structProj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos s f : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {hs : s < ι.nsorts} {c : Fin (ι.nctors ⟨s, hs⟩)}
    {hstS : (E.get η).block.IsStructure ⟨s, hs⟩ c} {hf : f < (ι.ctors ⟨s, hs⟩ c).nfields}
    {fls : Array FLevel} {vps : Array Val} {vmaj w₀ : Val} {vsp : List Val}
    {rls : Fin ι.nlevels → RawLevel ℓ} {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size}
    {maj' : Expr ζ ℓ vctx.size} {sp' : List (Expr ζ ℓ vctx.size)}
    {T0 Th : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hvRep : Val.Rep E Γ (.neutral (.structProj pos s f fls vps vmaj) vsp)
      (applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp'))
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hT0 : E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' : T0)
    (hheadTy : E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : Th)
    (hw : (do
      let maj' ← whnfM kE ka ℓ fuel true vctx vmaj
      match maj' with
      | .neutral (.head (.ctor pos' s' c' _)) spC =>
        if pos' == pos && s' == s && c' == 0 then
          match kE[pos]? with
          | some (.inductive kI) =>
            match kI.ctors[s]?.bind (·[0]?) with
            | some kc =>
              let np := kI.params.size
              let nf := kc.ordinary.size
              if spC.length == np + nf && f < nf then
                let cargs := Array.mk spC.reverse
                match cargs[np + f]? with
                | some vf => do
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
                  whnfM kE ka ℓ fuel unfoldDelta vctx v'
                | none => pure (.neutral (.structProj pos s f fls vps vmaj) vsp)
              else pure (.neutral (.structProj pos s f fls vps vmaj) vsp)
            | none => pure (.neutral (.structProj pos s f fls vps vmaj) vsp)
          | _ => pure (.neutral (.structProj pos s f fls vps vmaj) vsp)
        else pure (.neutral (.structProj pos s f fls vps vmaj) vsp)
      | _ => pure (.neutral (.structProj pos s f fls vps vmaj) vsp)) st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' : T →
        E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' ≡ r : T := by
  dsimp only at hw
  obtain ⟨majV, s₁, hmajW, hw⟩ := storeM_bind_eq_some hw
  have hs₁ := ih.whnf_inv hst hmajW
  have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
    rw [hstS.projTerm_eq_recr] at hheadTy
    have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hheadTy
    exact ⟨_, hm.right⟩
  obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst hΓ hctx hdmaj hmajTy0 hmajW
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i pos' s' c' fls₂ spC
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨hpeq, hseq⟩, hceq⟩ := hmatch
  subst pos'; subst s'; subst hceq
  obtain ⟨hs', hc', hctorSat⟩ := ctorHead_sat_inv hE hΓ hlu hrmaj
  obtain rfl := hstS.ctor_unique ⟨0, hc'⟩
  obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have hc0_lt : 0 < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc'
  rw [hkI] at hw; dsimp only at hw
  simp only [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc0_lt] at hw
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  rename_i hcond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨hspCLen, hf_lt_k⟩ := hcond
  have hcden := hden.ctors ⟨s, hs⟩ ⟨0, hc'⟩
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnr0 : (ι.ctors ⟨s, hs⟩ ⟨0, hc'⟩).nrecFields = 0 := Fin.eq_zero_of_isEmpty (hstS.no_recursive _ _)
  have hspCLen' : spC.length = ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨0, hc'⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨0, hc'⟩).nrecFields := by
    rw [hspCLen, hnp, hcden.ordinarySize, hnr0, Nat.add_zero]
  obtain ⟨rls₂, ps₂', fds', rec', _, _, _, hdfds', _, hrmajCtor⟩ := hctorSat hspCLen'
  have hget_lt : kI.params.size + f < (Array.mk spC.reverse).size := by
    simp [hspCLen', hnp, hnr0]; omega
  rw [Array.getElem?_eq_getElem hget_lt] at hw; dsimp only at hw
  obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ (by simpa [hnp] using hdfds' ⟨f, hf⟩) hlen hsp hfold
  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' : T →
      E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' ≡ r' : T := fun T hT => by
    have hhead : ∀ {Th'}, E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : Th' →
        E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' ≡ fds' ⟨f, hf⟩ : Th' := fun h => by
      have hr := h
      rw [hstS.projTerm_eq_recr] at hr
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj, _, _⟩ := hr.recr_inv
      have hind : is₁ = hstS.indices := funext hstS.no_indices.elim
      rw [Inductive.sortType_inl, hind] at hmaj
      have hB := hE.inductiveWF η
      have hps' : ∀ p, E[Γ] ⊢ ps' p : (E.get η).block.paramType (fun j => ⟦rls j⟧) ps' p :=
        fun p => hB.paramType_conv p hps₁
      have hmajEq := (hdefmaj _ hmaj.right).trans (hrmajCtor _ (hdefmaj _ hmaj.right).right)
      have hmajEq' := Defeq.defeqDF (Defeq.indDF (is₂ := hstS.indices) hps₁ hstS.no_indices.elim) hmajEq
      have h1 := (hstS.projTerm_congr hB ⟨f, hf⟩ hps' hmajEq').retype hE hΓ h
      exact h1.trans (hstS.projTerm_ctor_defeq ⟨f, hf⟩ hE hΓ h1.right)
    have h1 := applySpine_head_defeq hE hΓ hhead hT
    exact h1.trans (hdefr' T h1.right)
  obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step_recr_split {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {kI : KInductive} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)}
    {rargs : Array Val} {rest : List Val}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hvRep : Val.Rep E Γ (.neutral (.head (.recr pos (Sum.map Fin.val Fin.val s) fls fl)) vsp)
      (applySpine (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp'))
    (hsplit : splitHeadArgs vsp (kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s + 1) = some (rargs, rest)) :
    ∃ (ps' : Fin ι.nparams → Expr ζ ℓ vctx.size)
      (ms' : ι.SortIdx → Expr ζ ℓ vctx.size)
      (mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size)
      (is' : Fin (ι.allNindices s) → Expr ζ ℓ vctx.size)
      (maj' : Expr ζ ℓ vctx.size)
      (rest' : List (Expr ζ ℓ vctx.size))
      (hps : (rargs.extract 0 kI.params.size).size = ι.nparams)
      (hms : (rargs.extract kI.params.size (kI.params.size + kI.motiveCount)).size = ι.motiveCount)
      (hmins : (rargs.extract (kI.params.size + kI.motiveCount) (kI.params.size + kI.motiveCount + kI.minorCount)).size = ι.minorCount)
      (his : (rargs.extract (kI.params.size + kI.motiveCount + kI.minorCount)
        (kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s)).size = ι.allNindices s)
      (hrlen : rest.length = rest'.length),
      (∀ p : Fin ι.nparams, Val.Rep E Γ ((rargs.extract 0 kI.params.size)[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) ∧
      (∀ t : ι.SortIdx, Val.Rep E Γ ((rargs.extract kI.params.size (kI.params.size + kI.motiveCount))[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t)) ∧
      (∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
        Val.Rep E Γ ((rargs.extract (kI.params.size + kI.motiveCount) (kI.params.size + kI.motiveCount + kI.minorCount))[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c)) ∧
      (∀ i : Fin (ι.allNindices s),
        Val.Rep E Γ ((rargs.extract (kI.params.size + kI.motiveCount + kI.minorCount)
          (kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s))[i.val]'(his.symm ▸ i.isLt)) (is' i)) ∧
      Val.Rep E Γ rargs[kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s]! maj' ∧
      (∀ (i : Nat) (h : i < rest.length), Val.Rep E Γ rest[i] (rest'[i]'(hrlen ▸ h))) ∧
      (∀ T, E[Γ] ⊢ applySpine (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' : T →
        E[Γ] ⊢ applySpine (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' ≡
          applySpine (.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') rest' : T) := by
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := by
    simp [KInductive.motiveCount, KInductive.nsorts, KInductive.nnested, IndSig.motiveCount,
      hden.ctorsSize, hden.auxSize]
  have hnmin : kI.minorCount = ι.minorCount := hden.minorCount_eq
  have harity : kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s + 1 =
      (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).arity := by
    have hmc := minorCount_eq_finSum ι
    simp only [recrHeadSpec, IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd,
      IndSig.motiveCount, hnp, hnm, hnmin]
    omega
  obtain ⟨args', rest', hrsz, hrlen, hargsRep, hrestRep, _, hsat⟩ :=
    splitHeadArgs_rep hE hΓ (.recr hlu rfl hls hdls hdl) hvRep (harity ▸ hsplit)
  let ps' : Fin ι.nparams → Expr ζ ℓ vctx.size :=
    fun p => args' (IndSig.RecrBinder.param (s := s) p).resolve
  let ms' : ι.SortIdx → Expr ζ ℓ vctx.size :=
    fun t => args' (IndSig.RecrBinder.motive (s := s) t).resolve
  let mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ vctx.size :=
    fun t c => args' (IndSig.RecrBinder.case (s := s) t c).resolve
  let is' : Fin (ι.allNindices s) → Expr ζ ℓ vctx.size :=
    fun i => args' (IndSig.RecrBinder.index (s := s) i).resolve
  let maj' : Expr ζ ℓ vctx.size :=
    args' (IndSig.RecrBinder.major (s := s)).resolve
  have hrsz' : rargs.size = ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s + 1 := by
    rw [hrsz, ← harity, hnp, hnm, hnmin]
  have hps : (rargs.extract 0 kI.params.size).size = ι.nparams := by simp [hrsz', hnp]; omega
  have hms : (rargs.extract kI.params.size (kI.params.size + kI.motiveCount)).size = ι.motiveCount := by simp [hrsz', hnp, hnm]; omega
  have hmins : (rargs.extract (kI.params.size + kI.motiveCount) (kI.params.size + kI.motiveCount + kI.minorCount)).size = ι.minorCount := by
    simp [hrsz', hnp, hnm, hnmin]; omega
  have his : (rargs.extract (kI.params.size + kI.motiveCount + kI.minorCount)
      (kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s)).size = ι.allNindices s := by
    simp [hrsz', hnp, hnm, hnmin]
  refine ⟨ps', ms', mins', is', maj', rest', hps, hms, hmins, his, hrlen, ?_, ?_, ?_, ?_, ?_, hrestRep, ?_⟩
  · intro p
    simp only [Array.getElem_extract, Nat.zero_add, ps']
    exact hargsRep (IndSig.RecrBinder.param (s := s) p).resolve
  · intro t
    simp only [Array.getElem_extract, ms']
    have hval : (IndSig.RecrBinder.motive (s := s) t).resolve.val = kI.params.size + ι.motiveIdx t := by
      cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motiveIdx, hnp, Nat.add_assoc]
    simpa only [hval] using hargsRep (IndSig.RecrBinder.motive (s := s) t).resolve
  · intro t c
    simp only [Array.getElem_extract, mins']
    have hval : (IndSig.RecrBinder.case (s := s) t c).resolve.val =
        kI.params.size + kI.motiveCount + ι.minorIdx t c := by
      rw [hnp, hnm]; exact recrBinder_case_resolve_val ι s t c
    simpa only [hval] using hargsRep (IndSig.RecrBinder.case (s := s) t c).resolve
  · intro i
    simp only [Array.getElem_extract, is']
    have hval : (IndSig.RecrBinder.index (s := s) i).resolve.val =
        kI.params.size + kI.motiveCount + kI.minorCount + i.val := by
      have hmc := minorCount_eq_finSum ι
      simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd,
        IndSig.motiveCount, Fin.val_castSucc, Fin.val_natAdd, hnp, hnm, hnmin]; omega
    simpa only [hval] using hargsRep (IndSig.RecrBinder.index (s := s) i).resolve
  · have hlt : kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s < rargs.size := by
      rw [hrsz', hnp, hnm, hnmin]; omega
    have hval : (IndSig.RecrBinder.major (s := s)).resolve.val =
        kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s := by
      have hmc := minorCount_eq_finSum ι
      simp only [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd,
        IndSig.motiveCount, Fin.val_last, hnp, hnm, hnmin]; omega
    have hget : rargs[kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s]! =
        rargs[kI.params.size + kI.motiveCount + kI.minorCount + ι.allNindices s]'hlt := by
      simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]; rfl
    rw [hget]
    simpa only [hval, maj'] using hargsRep (IndSig.RecrBinder.major (s := s)).resolve
  · intro T hT
    dsimp only [recrHeadSpec, Expr.subst, ps', ms', mins', is', maj'] at hsat; exact hsat T hT

private theorem whnf_step_recr_inl {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s₀ : Fin ι.nsorts}
    {kI : KInductive} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {rargs : Array Val} {rest : List Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hvRep : Val.Rep E Γ (.neutral (.head (.recr pos (.inl s₀.val) fls fl)) vsp)
      (applySpine (recrHeadSpec E η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp'))
    (hT0 : E[Γ] ⊢ applySpine (recrHeadSpec E η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' : T0)
    (hsplit : splitHeadArgs vsp (kI.params.size + kI.motiveCount + kI.minorCount + ι.nindices s₀ + 1) = some (rargs, rest))
    (hw : whnfRecrPrimaryRun kE ka ℓ fuel unfoldDelta vctx
      (Val.neutral (.head (.recr pos (.inl s₀.val) fls fl)) vsp)
      pos s₀.val fls fl
      (rargs.extract 0 kI.params.size)
      (rargs.extract kI.params.size (kI.params.size + kI.motiveCount))
      (rargs.extract (kI.params.size + kI.motiveCount) (kI.params.size + kI.motiveCount + kI.minorCount))
      (rargs.extract (kI.params.size + kI.motiveCount + kI.minorCount)
        (kI.params.size + kI.motiveCount + kI.minorCount + ι.nindices s₀))
      rargs[kI.params.size + kI.motiveCount + kI.minorCount + ι.nindices s₀]! rest kI st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (recrHeadSpec E η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' : T →
        E[Γ] ⊢ applySpine (recrHeadSpec E η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' ≡ r : T := by
  obtain ⟨ps', ms', mins', is', maj', rest', hps, hms, hmins, his, hrlen,
      hdps, hdms, hdmins, hdis, hdmaj, hrestRep, hsatRec⟩ :=
    whnf_step_recr_split (s := .inl s₀) hE hΓ hlu hden hls hdls hdl hvRep hsplit
  exact whnf_recr_primary_step hE ih hst hΓ hctx hvRep hsatRec hlu hden hls hdls hdl
    hps hdps hms hdms hmins hdmins his hdis hdmaj hrlen hrestRep ⟨T0, hT0⟩ hw

private theorem whnf_step_recr_inr {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {pos : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {a : Fin ι.nnested}
    {kI kIa : KInductive} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {rargs : Array Val} {rest : List Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (ha_lt : a.val < kI.auxSorts.size)
    (hkIa : kE[(kI.auxSorts[a.val]'ha_lt).containerPos]? = some (.inductive kIa))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hvRep : Val.Rep E Γ (.neutral (.head (.recr pos (.inr a.val) fls fl)) vsp)
      (applySpine (recrHeadSpec E η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp'))
    (hT0 : E[Γ] ⊢ applySpine (recrHeadSpec E η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' : T0)
    (hsplit : splitHeadArgs vsp (kI.params.size + kI.motiveCount + kI.minorCount + ι.auxNindices a + 1) = some (rargs, rest))
    (hw : whnfRecrAuxRun kE ka ℓ fuel unfoldDelta vctx
      (Val.neutral (.head (.recr pos (.inr a.val) fls fl)) vsp)
      pos a.val fls fl
      (rargs.extract 0 kI.params.size)
      (rargs.extract kI.params.size (kI.params.size + kI.motiveCount))
      (rargs.extract (kI.params.size + kI.motiveCount) (kI.params.size + kI.motiveCount + kI.minorCount))
      (rargs.extract (kI.params.size + kI.motiveCount + kI.minorCount)
        (kI.params.size + kI.motiveCount + kI.minorCount + ι.auxNindices a))
      rargs[kI.params.size + kI.motiveCount + kI.minorCount + ι.auxNindices a]! rest kI
      (kI.auxSorts[a.val]'ha_lt) kIa st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (recrHeadSpec E η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' : T →
        E[Γ] ⊢ applySpine (recrHeadSpec E η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧).term.wkClosed sp' ≡ r : T := by
  obtain ⟨ps', ms', mins', is', maj', rest', hps, hms, hmins, his, hrlen,
      hdps, hdms, hdmins, hdis, hdmaj, hrestRep, hsatRec⟩ :=
    whnf_step_recr_split (s := .inr a) hE hΓ hlu hden hls hdls hdl hvRep hsplit
  exact whnf_recr_aux_step hE hkE ih hst hΓ hctx hvRep hsatRec hlu hden ha_lt hkIa hls hdls hdl
    hps hdps hms hdms hmins hdmins his hdis hdmaj hrlen hrestRep ⟨T0, hT0⟩ hw

private theorem whnf_step_strLit {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {unfoldDelta : Bool} {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size}
    {spStr : KStrPos} {str : String}
    {ηNat : Head ζ (.inductive Nat.sig)} {ηList : Head ζ (.inductive List.sig)}
    {ηChar : Head ζ (.inductive Char.sig)} {ηOfNat ηOfList : Head ζ (.const .def 0)}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {w₀ : Val}
    {T0 : Expr ζ ℓ vctx.size} {st s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hN : ζ.lookup spStr.natPos = some ⟨.inductive Nat.sig, ηNat⟩)
    (hL : ζ.lookup spStr.listPos = some ⟨.inductive List.sig, ηList⟩)
    (hC : ζ.lookup spStr.charPos = some ⟨.inductive Char.sig, ηChar⟩)
    (hON : ζ.lookup spStr.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩)
    (hOL : ζ.lookup spStr.stringOfListPos = some ⟨.const .def 0, ηOfList⟩)
    (hvRep : Val.Rep E Γ (.neutral (.strLit spStr str) vsp) (applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp'))
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hT0 : E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' : T0)
    (hw : (if unfoldDelta then do
      let ve ← evalM kE ka ℓ fuel (spStr.expand str) (VEnv.mk #[] [])
      let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) ve vsp
      whnfM kE ka ℓ fuel unfoldDelta vctx v'
      else pure (.neutral (.strLit spStr str) vsp)) st = .ok (w₀, s')) :
    ∃ r : Expr ζ ℓ vctx.size,
      Val.Rep E Γ w₀ r ∧
      ∀ T, E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' : T →
        E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' ≡ r : T := by
  split at hw; swap
  · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
  obtain ⟨ve, s₁, hev, hw⟩ := storeM_bind_eq_some hw
  obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
  have hs₁ := ih.eval_inv hst hev
  have hdenExp := spStr.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL str
  obtain ⟨re, hre, hdefe⟩ := ih.eval hst hΓ hdenExp (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
  obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hre hlen hsp hfold
  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' : T →
      E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' ≡ r' : T := fun T hT => by
    have hhead : ∀ {Th'}, E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Th' →
        E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str ≡ re : Th' := fun h => by
      have hcl := strLit_instL_subst_eq (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
        (Fin.elim0 : Subst ζ ℓ 0 vctx.size) ηNat ηList ηChar ηOfNat ηOfList str
      have h1 := hdefe _ (by rw [hcl]; exact h)
      rwa [hcl] at h1
    have h1 := applySpine_head_defeq hE hΓ hhead hT
    exact h1.trans (hdefr' T h1.right)
  obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hctx hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step_recr_full {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    {unfoldDelta : Bool} {vctx : VCtx} {pos : Nat} {sNat : Nat ⊕ Nat} {fls : Array FLevel} {fl : FLevel}
    {vsp : List Val} {w : Val} {st st' : Store}
    (hst : StoreInv E ℓ st)
    (hw : whnfM kE ka ℓ (fuel + 1) unfoldDelta vctx (.neutral (.head (.recr pos sNat fls fl)) vsp) st = .ok (w, st')) :
    WhnfPost E ℓ vctx (.neutral (.head (.recr pos sNat fls fl)) vsp) w ∧ StoreInv E ℓ st' := by
  unfold whnfM whnfMStep at hw
  refine withCache_sound hst (fun s w₀ hs h => hs.2.1 unfoldDelta vctx _ w₀ h)
    (fun s w₀ hs hp => hs.insertWhnf hp) ?_ ?_ hw
  · intro w₀ s_in s₁ hs_in hw_in
    dsimp only at hw_in
    have hch_ex : ∃ stCh, StoreInv E ℓ stCh ∧
        (if shouldCacheWhnf ka unfoldDelta (.neutral (.head (.recr pos sNat fls fl)) vsp) then chargeWhnfProbe s_in else some s_in) = some stCh := by
      cases hch : (if shouldCacheWhnf ka unfoldDelta (.neutral (.head (.recr pos sNat fls fl)) vsp) then chargeWhnfProbe s_in else some s_in) with
      | none => rw [hch] at hw_in; cases hw_in
      | some stCh =>
        refine ⟨stCh, ?_, rfl⟩
        split at hch
        · exact chargeWhnfProbe_inv hs_in hch
        · cases hch; exact hs_in
    obtain ⟨stCh, hstCh, hch⟩ := hch_ex
    rw [hch] at hw_in; dsimp only at hw_in
    refine (?_ : StorePres (StoreInv E ℓ) _).pres w₀ stCh s₁ hstCh hw_in
    cases kE[pos]? with
    | none => exact StorePres.pure _
    | some ent =>
      cases ent with
      | «inductive» kI =>
        dsimp only
        split
        · exact StorePres.pure _
        · split
          · exact StorePres.pure _
          · cases sNat with
            | inl s₀ => exact whnfRecrPrimary_pres ih
            | inr a =>
              dsimp only
              split
              · split
                · exact whnfRecrAux_pres ih
                · exact StorePres.pure _
              · exact StorePres.pure _
      | _ => exact StorePres.pure _
  · intro w₀ s' hw n Γ e hΓ hctx hv ht0
    dsimp only at hw
    have hch_ex : ∃ stCh, StoreInv E ℓ stCh ∧
        (if shouldCacheWhnf ka unfoldDelta (.neutral (.head (.recr pos sNat fls fl)) vsp) then chargeWhnfProbe st else some st) = some stCh := by
      cases hch : (if shouldCacheWhnf ka unfoldDelta (.neutral (.head (.recr pos sNat fls fl)) vsp) then chargeWhnfProbe st else some st) with
      | none => rw [hch] at hw; cases hw
      | some stCh =>
        refine ⟨stCh, ?_, rfl⟩
        split at hch
        · exact chargeWhnfProbe_inv hst hch
        · cases hch; exact hst
    clear hst
    obtain ⟨st, hst, hch⟩ := hch_ex
    rw [hch] at hw; dsimp only at hw
    clear hch
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    cases hv with | @neutral _ _ h' sp' hhd hlen hsp =>
    have hvRep : Val.Rep E Γ (.neutral (.head (.recr pos sNat fls fl)) vsp) (applySpine h' sp') := .neutral hhd hlen hsp
    obtain ⟨T0, hT0⟩ := ht0
    cases hhd with | @head _ H hkh =>
    cases hkh with | @recr _ _ ι η s _ _ rls rl hlu hs hls hdls hdl =>
    obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
    subst hs; rw [hkI] at hw
    cases s with
    | inl s₀ =>
      dsimp only [Sum.map, Sum.elim, Function.comp] at hw hvRep
      have hs_lt : s₀.val < kI.indices.size := by rw [hden.indicesSize]; exact s₀.isLt
      have hsz : (kI.indices[s₀.val]'hs_lt).size = ι.nindices s₀ := by
        have h := (hden.indices s₀).size; omega
      rw [Array.getElem?_eq_getElem hs_lt] at hw; dsimp only [Option.map] at hw; rw [hsz] at hw
      cases hsplit : splitHeadArgs vsp (kI.params.size + kI.motiveCount + kI.minorCount + ι.nindices s₀ + 1) with
      | none => rw [hsplit] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | some rp =>
        rcases rp with ⟨rargs, rest⟩
        rw [hsplit] at hw; dsimp only at hw
        exact whnf_step_recr_inl hE ih hst hΓ hctx hlu hden hls hdls hdl hvRep hT0 hsplit hw
    | inr a =>
      dsimp only [Sum.map, Sum.elim, Function.comp] at hw hvRep
      have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
      have hsz : Option.map KAuxSort.nindices kI.auxSorts[a.val]? = some (ι.auxNindices a) := by
        rw [Array.getElem?_eq_getElem ha_lt]; exact congrArg some (hden.auxSorts a).nindicesEq
      rw [hsz] at hw; dsimp only at hw
      cases hsplit : splitHeadArgs vsp (kI.params.size + kI.motiveCount + kI.minorCount + ι.auxNindices a + 1) with
      | none => rw [hsplit] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | some rp =>
        rcases rp with ⟨rargs, rest⟩
        rw [hsplit] at hw; dsimp only at hw
        obtain ⟨kIa, hkIa, _⟩ := hkE.getInd_of_lookup (hden.auxSorts a).containerLookup
        rw [Array.getElem?_eq_getElem ha_lt] at hw; dsimp only at hw; rw [hkIa] at hw
        exact whnf_step_recr_inr hE hkE ih hst hΓ hctx hlu hden ha_lt hkIa hls hdls hdl hvRep hT0 hsplit hw

private theorem whnf_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {unfoldDelta : Bool} {vctx : VCtx} {v w : Val} {st st' : Store},
      StoreInv E ℓ st →
      whnfM kE ka ℓ (fuel + 1) unfoldDelta vctx v st = .ok (w, st') →
      WhnfPost E ℓ vctx v w ∧ StoreInv E ℓ st' := by
  intro unfoldDelta vctx v w st st' hst hw
  by_cases hrecr : ∃ pos sNat fls fl vsp, v = .neutral (.head (.recr pos sNat fls fl)) vsp
  · obtain ⟨pos, sNat, fls, fl, vsp, rfl⟩ := hrecr
    exact whnf_step_recr_full hE hkE ih hst hw
  unfold whnfM whnfMStep at hw
  refine withCache_sound hst (fun s w₀ hs h => hs.2.1 unfoldDelta vctx v w₀ h)
    (fun s w₀ hs hp => hs.insertWhnf hp) ?_ ?_ hw
  · intro w₀ s_in s₁ hs_in hw_in
    dsimp only at hw_in
    have hch_ex : ∃ stCh, StoreInv E ℓ stCh ∧
        (if shouldCacheWhnf ka unfoldDelta v then chargeWhnfProbe s_in else some s_in) = some stCh := by
      cases hch : (if shouldCacheWhnf ka unfoldDelta v then chargeWhnfProbe s_in else some s_in) with
      | none => rw [hch] at hw_in; cases hw_in
      | some stCh =>
        refine ⟨stCh, ?_, rfl⟩
        split at hch
        · exact chargeWhnfProbe_inv hs_in hch
        · cases hch; exact hs_in
    obtain ⟨stCh, hstCh, hch⟩ := hch_ex
    rw [hch] at hw_in; dsimp only at hw_in
    refine (?_ : StorePres (StoreInv E ℓ) _).pres w₀ stCh s₁ hstCh hw_in
    cases v with
    | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => exact StorePres.pure _
    | neutral vh vsp =>
      cases vh with
      | var _ | natLit _ _ => exact StorePres.pure _
      | head kh =>
        cases kh with
        | ind _ _ _ | ctor _ _ _ _ => exact StorePres.pure _
        | quot pos kind fls =>
          cases kind with
          | type | mk => exact StorePres.pure _
          | lift => exact whnf_step_pres_quot ih unfoldDelta vctx _ pos 6 5 vsp
          | ind => exact whnf_step_pres_quot ih unfoldDelta vctx _ pos 5 4 vsp
        | recr pos sNat fls fl =>
          exact absurd ⟨pos, sNat, fls, fl, vsp, rfl⟩ hrecr
      | const pos fls => exact whnf_step_pres_const ih unfoldDelta vctx pos fls vsp
      | strLit spStr str =>
        cases unfoldDelta with
        | false => exact StorePres.pure _
        | true =>
          exact StorePres.bind (ih.eval_pres _ _) fun _ =>
            StorePres.bind (StorePres.foldrSpineMStore ih.apply_pres) fun _ =>
              ih.whnf_pres true vctx _
      | structProj pos s f _ _ vmaj =>
        exact whnf_step_pres_structProj ih unfoldDelta vctx _ pos s f vmaj vsp
      | proj _ pos s fi vmaj =>
        exact whnf_step_pres_proj ih unfoldDelta vctx _ pos s fi vmaj vsp
  · intro w₀ s' hw n Γ e hΓ hctx hv ht0
    dsimp only at hw
    have hch_ex : ∃ stCh, StoreInv E ℓ stCh ∧
        (if shouldCacheWhnf ka unfoldDelta v then chargeWhnfProbe st else some st) = some stCh := by
      cases hch : (if shouldCacheWhnf ka unfoldDelta v then chargeWhnfProbe st else some st) with
      | none => rw [hch] at hw; cases hw
      | some stCh =>
        refine ⟨stCh, ?_, rfl⟩
        split at hch
        · exact chargeWhnfProbe_inv hst hch
        · cases hch; exact hst
    clear hst
    obtain ⟨st, hst, hch⟩ := hch_ex
    rw [hch] at hw; dsimp only at hw
    clear hch
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    cases hv with
    | sort hl => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .sort hl, fun _ h => h⟩
    | lam hρ hd hb => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .lam hρ hd hb, fun _ h => h⟩
    | pi hρ hd hb => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .pi hρ hd hb, fun _ h => h⟩
    | lamType hvd hρ hb hbt =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .lamType hvd hρ hb hbt, fun _ h => h⟩
    | @neutral vh vsp h' sp' hhd hlen hsp =>
      have hvRep : Val.Rep E Γ (.neutral vh vsp) (applySpine h' sp') := .neutral hhd hlen hsp
      obtain ⟨T0, hT0⟩ := ht0
      obtain ⟨Th, hheadTy⟩ := applySpine_head_typed hT0
      cases hhd with
      | var hlt =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | natLit hlu =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | @strLit spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
        dsimp only at hw
        exact whnf_step_strLit hE ih hst hΓ hctx hN hL hC hON hOL hvRep hlen hsp hT0 hw
      | @proj pu pos s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
        exact whnf_step_proj hE hkE ih hst hΓ hctx hlu hfi hOK hdmaj hvRep hlen hsp hT0 hheadTy hw
      | @const pos nlevels kind η fls rls hlu hls hdls =>
        exact whnf_step_const hE hkE hka ih hst hΓ hctx hlu hls hdls hvRep hlen hsp hT0 hw
      | @structProj pos s f ι η hs hns1 c hstS hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
        exact whnf_step_structProj hE hkE ih hst hΓ hctx hlu hdmaj hvRep hlen hsp hT0 hheadTy hw
      | @head kh H hkh =>
        cases hkh with
        | ind _ _ _ _ | ctor _ _ _ _ _ =>
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        | @quot pos _ η kind fls rls H hlu hls hdls hH =>
          cases kind with
          | type | mk =>
            dsimp only at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
          | lift =>
            dsimp only at hw
            exact whnf_step_quot_lift hE ih hst hΓ hctx hlu hls hdls hH hvRep hT0 hw
          | ind =>
            dsimp only at hw
            exact whnf_step_quot_ind hE ih hst hΓ hctx hlu hls hdls hH hvRep hT0 hw
        | @recr pos sNat ι η s fls fl rls rl hlu hs hls hdls hdl =>
          exact absurd ⟨pos, sNat, fls, fl, vsp, rfl⟩ hrecr
/-! ### Step 3b: `whnfToNat_step` -/

private theorem whnfToNat_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vctx : VCtx} {natPos : Nat} {v : Val} {res : Option Nat} {st st' : Store},
      StoreInv E ℓ st →
      whnfToNatM kE ka ℓ (fuel + 1) vctx natPos v st = .ok (res, st') →
      WhnfToNatPost E ℓ vctx natPos v res ∧ StoreInv E ℓ st' := by
  intro vctx natPos v res st st' hst h
  unfold whnfToNatM whnfToNatMStep at h
  cases hw : whnfM kE ka ℓ fuel true vctx v st with
  | error _ => rw [hw] at h; cases h
  | «ok» p =>
    rcases p with ⟨w, st1⟩
    rw [hw] at h; dsimp only at h
    have hs1 := ih.whnf_inv hst hw
    cases w with
    | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ =>
      cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
    | neutral vh vsp =>
      cases vh with
      | natLit np num =>
        cases vsp with
        | cons _ _ => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
        | nil =>
          simp only at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun {n Γ e ηNat n'} hres hlu hΓ hctx hv ht0 T hT => ?_, hs1⟩
          split at hres
          · rename_i hnp
            simp only [beq_iff_eq] at hnp; subst np
            cases hres
            obtain ⟨r, hr, hdef⟩ := ih.whnf hst hΓ hctx hv ht0 hw
            cases hr with | @neutral _ _ _ sp' hhd hlen _ =>
            cases sp' with | cons _ _ => simp at hlen | nil =>
            cases hhd with | natLit hlu' =>
            cases Option.some.inj (hlu.symm.trans hlu')
            exact hdef T hT
          · cases hres
      | head kh =>
        cases kh with
        | ctor pos s c fls =>
          cases s with
          | succ _ => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
          | zero =>
            cases c with
            | zero =>
              cases vsp with
              | cons _ _ => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
              | nil =>
                simp only at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨fun {n Γ e ηNat n'} hres hlu hΓ hctx hv ht0 T hT => ?_, hs1⟩
                split at hres; swap; · cases hres
                rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, _⟩ := hcond
                cases hres
                obtain ⟨r, hr, hdef⟩ := ih.whnf hst hΓ hctx hv ht0 hw
                obtain ⟨_, _, hsat⟩ := ctorHead_sat_inv hE hΓ hlu hr
                obtain ⟨rls, ps', fds', rec', _, _, _, _, _, hrCtor⟩ := hsat rfl
                have hlv : (fun j : Fin 0 => (⟦rls j⟧ : Level ℓ)) = ![] := funext fun j => j.elim0
                have hps : ps' = ![] := funext fun j => j.elim0
                have hfds : fds' = ![] := funext fun j => j.elim0
                have hrec : rec' = ![] := funext fun j => j.elim0
                have h1 := hdef T hT
                have h2 := hrCtor T h1.right
                rw [hlv, hps, hfds, hrec] at h2
                exact h1.trans h2
            | succ c' =>
              cases c' with
              | succ _ => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
              | zero =>
                cases vsp with
                | nil => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
                | cons vr rest =>
                  cases rest with
                  | cons _ _ => cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
                  | nil =>
                    by_cases hcond : (pos == natPos && fls.isEmpty) = true; swap
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
                      cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
                    simp only [hcond, ↓reduceIte] at h
                    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hcond
                    obtain ⟨rfl, _⟩ := hcond
                    cases hrec : whnfToNatM kE ka ℓ fuel vctx pos vr st1 with
                    | error _ => rw [hrec] at h; cases h
                    | «ok» p2 =>
                      rcases p2 with ⟨m2, st2⟩
                      rw [hrec] at h
                      have hs2 := ih.whnfToNat_inv hs1 hrec
                      cases m2 with
                      | none => dsimp only at h; cases h; exact ⟨fun hres => absurd hres (by simp), hs2⟩
                      | some n =>
                        dsimp only at h; cases h
                        refine ⟨fun {nCtx Γ e ηNat n'} hres hlu hΓ hctx hv ht0 T hT => ?_, hs2⟩
                        have hvctxSz : vctx.size = nCtx := hctx.1
                        subst hvctxSz
                        cases hres
                        obtain ⟨r, hr, hdef⟩ := ih.whnf hst hΓ hctx hv ht0 hw
                        obtain ⟨_, _, hsat⟩ := ctorHead_sat_inv hE hΓ hlu hr
                        obtain ⟨rls, ps', fds', rec', _, _, _, _, hdrec', hrCtor⟩ := hsat rfl
                        have h1 := hdef T hT
                        have h2 := hrCtor T h1.right
                        have hlv : (fun j : Fin 0 => (⟦rls j⟧ : Level ℓ)) = ![] := funext fun j => j.elim0
                        have hps : ps' = ![] := funext fun j => j.elim0
                        have hfds : fds' = ![] := funext fun j => j.elim0
                        rw [hlv, hps, hfds] at h2
                        have ⟨psC, fdsC, recC, _, _, hrecC, _, _⟩ := Defeq.ctor_inv h2.right
                        have hpsC : psC = ![] := funext fun j => j.elim0
                        have hfdsC : fdsC = ![] := funext fun j => j.elim0
                        subst hpsC hfdsC
                        have hvrTy : ∃ Tr, E[Γ] ⊢ rec' 0 : Tr := ⟨_, (hrecC 0).right⟩
                        have hvrRep : Val.Rep E Γ vr (rec' 0) := by
                          simpa using hdrec' 0
                        have hvrDef := ih.whnfToNat hs1 hlu hΓ hctx hvrRep hvrTy hrec _ (hrecC 0).right
                        have hrecEq : ∀ i : Fin 1, E[Γ] ⊢ rec' i ≡ (![Expr.natLit ηNat n] : Fin 1 → Expr ζ ℓ vctx.size) i :
                            ((E.get ηNat).block.ctors ⟨0, by decide⟩ ⟨1, by decide⟩).recursiveFieldExpr
                              (E.get ηNat).block ηNat ![] ![] ![] i := fun i => by
                          match i with | ⟨0, _⟩ => exact hvrDef
                        have hrecSort : ∀ i : Fin 1, ∃ u,
                            E[Γ] ⊢ ((E.get ηNat).block.ctors ⟨0, by decide⟩ ⟨1, by decide⟩).recursiveFieldExpr
                              (E.get ηNat).block ηNat ![] ![] ![] i : .sort u := fun i => (hrecC i).right.regular
                        have hti : (((E.get ηNat).block.ctors ⟨0, by decide⟩ ⟨1, by decide⟩).targetIndex (ℓ := ℓ) (n := vctx.size) ![] ![] ![]) = ![] :=
                          funext fun i => i.elim0
                        have hsuccEq : E[Γ] ⊢ .ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ ![] ![] ![] rec' ≡
                            Expr.natLit ηNat (n + 1) :
                            .ind ηNat ⟨0, by decide⟩ ![] ![] (((E.get ηNat).block.ctors ⟨0, by decide⟩ ⟨1, by decide⟩).targetIndex ![] ![] ![]) :=
                          Defeq.ctorDF (fieldLevels := Fin.elim0) (recFieldLevels := fun i => (hrecSort i).choose)
                            (fun p => p.elim0) (fun f => f.elim0) hrecEq
                            (fun f => f.elim0) (fun i => (hrecSort i).choose_spec)
                            (.indDF (fun p => p.elim0) (fun i => i.elim0))
                        rw [hti] at hsuccEq
                        exact h1.trans (h2.trans (Defeq.retype hE hΓ hsuccEq h2.right))
        | ind _ _ _ | recr _ _ _ _ | quot _ _ _ =>
          cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩
      | var _ | const _ _ | structProj _ _ _ _ _ _ | strLit _ _ | proj _ _ _ _ _ =>
        cases h; exact ⟨fun hres => absurd hres (by simp), hs1⟩

/-! ### Step 4: `inferVal_step` -/

private theorem apps_prefix_typed {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f : Expr ζ ℓ n} {xs : Fin m → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ f.apps xs : T) :
    ∀ (k : Nat) (hk : k ≤ m), ∃ Tk, E[Γ] ⊢ f.apps (fun i : Fin k => xs ⟨i.val, by omega⟩) : Tk := by
  induction m generalizing T with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨T, by simpa [Expr.apps] using ht⟩
  | succ m ih =>
    intro k hk
    by_cases hkm : k = m + 1
    · subst hkm
      exact ⟨T, by simpa [Fin.eta] using ht⟩
    · rw [Expr.apps_last] at ht
      have ⟨_, _, hf, _, _⟩ := Defeq.app_inv ht
      exact ih hf k (by omega)

private theorem infer_app_type_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {tf va vr : Val} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hstep : (match (generalizing := false) tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true vctx tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
        | _ => StoreM.fail) st = .ok (vr, st')) :
    StoreInv E ℓ st' :=
  (show StorePres (StoreInv E ℓ) _ by cases tf <;> store_pres ih).pres vr st st' hst hstep

private theorem infer_app_type {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {tf va vr : Val} {f a Tf : Expr ζ ℓ vctx.size} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (htf : Val.Rep E Γ tf Tf) (hva : Val.Rep E Γ va a)
    (hfTy : E[Γ] ⊢ f : Tf) (happTy : ∃ T, E[Γ] ⊢ .app f a : T)
    (hstep : (match (generalizing := false) tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true vctx tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
        | _ => StoreM.fail) st = .ok (vr, st')) :
    StoreInv E ℓ st' ∧ ∃ T : Expr ζ ℓ vctx.size, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
  have hst' := infer_app_type_inv ih hst hstep
  refine ⟨hst', ?_⟩
  obtain ⟨Tapp, hTapp⟩ := happTy
  have ⟨A, B, hf₁, ha₁, hres⟩ := Defeq.app_inv hTapp
  have hTf_eq : E[Γ] ⊢ Tf ≡ .forallE A B typ := Defeq.uniqTy hE hΓ hfTy hf₁
  have hTf_ty : ∃ U, E[Γ] ⊢ Tf : U := let ⟨u, hu⟩ := hfTy.regular; ⟨.sort u, hu⟩
  have hlamTypeCase : ∀ {vd : Val} {ρ' : VEnv} {body' : KExpr} {D : Expr ζ ℓ vctx.size} {C : Expr ζ ℓ (vctx.size + 1)}
      {ℓ₀ k : Nat} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k vctx.size} {body'' : Expr ζ ℓ₀ (k + 1)}
      {s₀ s₁ : Store},
      StoreInv E ℓ s₀ →
      Val.Rep E Γ vd D → EnvRep E Γ ρ' ls σ → KExpr.Denotes E ℓ₀ (k + 1) body' body'' →
      E[Γ.snoc D] ⊢ Expr.subst σ.lift (body''.instL fun j => ⟦ls j⟧) : C →
      E[Γ] ⊢ .forallE D C ≡ .forallE A B typ →
      inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va) s₀ = .ok (vr, s₁) →
      ∃ T : Expr ζ ℓ vctx.size, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
    intro vd ρ' body' D C ℓ₀ k ls σ body'' s₀ s₁ hs₀ _ hρ' hbd' hbodyTy hDC hinf
    have ⟨hDA, hCB⟩ := hDC.forallE_inj hE hΓ
    have haD : E[Γ] ⊢ a : D := hDA.symm.conv ha₁
    have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : C.inst a := by
      rw [← Expr.inst_subst_lift]
      exact hbodyTy.inst_congr haD
    obtain ⟨R, hR, hRty⟩ := ih.inferOnly hs₀ hΓ hctx hbd' (hρ'.push hva) ⟨_, hinstTy⟩ hinf
    have hCR : E[Γ] ⊢ C.inst a ≡ R typ := Defeq.uniqTy hE hΓ hinstTy hRty
    have hBC : E[Γ] ⊢ B.inst a ≡ C.inst a typ :=
      (typeEq_inst_congr hCB haD).symm
    exact ⟨R, hR, (hres.trans (hBC.trans hCR)).conv hTapp⟩
  cases tf with
  | lamType vd ρ' body' =>
    cases htf with | lamType hvd hρ' hbd' hbodyTy =>
    exact hlamTypeCase hst hvd hρ' hbd' hbodyTy hTf_eq hstep
  | _ =>
    obtain ⟨w, s₁, hw, hstep⟩ := storeM_bind_eq_some hstep
    have hs₁ := ih.whnf_inv hst hw
    obtain ⟨rw, hrw, hdefw⟩ := ih.whnf hst hΓ hctx htf hTf_ty hw
    have ⟨uTf, huTf⟩ := hfTy.regular
    have hTfW : E[Γ] ⊢ rw ≡ .forallE A B typ :=
      (TypeEq.ofDefEq (hdefw _ huTf)).symm.trans hTf_eq
    cases w with
    | pi dom' ρ' body' =>
      cases hrw with | @pi _ _ _ ℓ₀ k ls σ dom'' body'' hρ' hd' hb' =>
      have ⟨hDA, hCB⟩ := hTfW.forallE_inj hE hΓ
      have haD : E[Γ] ⊢ a : (dom''.instL fun j => ⟦ls j⟧).subst σ := hDA.symm.conv ha₁
      have ⟨_, hπTy⟩ := hTfW.left
      have ⟨_, ⟨wCod, hcodTy⟩⟩ := hπTy.forallE_inv
      have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : .sort wCod := by
        rw [← Expr.inst_subst_lift]
        exact hcodTy.inst_congr haD
      obtain ⟨R, hR, hdefR⟩ := ih.eval hs₁ hΓ hb' (hρ'.push hva) hstep
      have hdefR' := hdefR _ hinstTy
      rw [← Expr.inst_subst_lift] at hdefR'
      have hBR : E[Γ] ⊢ B.inst a ≡ R typ := (typeEq_inst_congr hCB haD).symm.trans (.ofDefEq hdefR')
      exact ⟨R, hR, (hres.trans hBR).conv hTapp⟩
    | lamType vd ρ' body' =>
      cases hrw with | lamType hvd hρ' hbd' hbodyTy =>
      exact hlamTypeCase hs₁ hvd hρ' hbd' hbodyTy hTfW hstep
    | _ => exact (storeM_fail_ne_some hstep).elim

private theorem inferVal_foldrSpine {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {h' : Expr ζ ℓ vctx.size} {vsp : List Val}
    {sp' : List (Expr ζ ℓ vctx.size)} {s₀ s₂ : Store} {th vt₀ : Val} {Th T0 : Expr ζ ℓ vctx.size}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hs₀ : StoreInv E ℓ s₀)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hlen : vsp.length = sp'.length)
    (hsp : ∀ i (hi : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ hi)))
    (hTh : Val.Rep E Γ th Th) (hheadTy : E[Γ] ⊢ h' : Th) (hT0 : E[Γ] ⊢ applySpine h' sp' : T0)
    (hfold' : foldrSpineMStore (fun tf va =>
      match tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true vctx tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
        | _ => StoreM.fail) th vsp s₀ = .ok (vt₀, s₂)) :
    ∃ T : Expr ζ ℓ vctx.size, Val.Rep E Γ vt₀ T ∧ E[Γ] ⊢ applySpine h' sp' : T := by
  induction vsp generalizing sp' vt₀ s₂ T0 with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore] at hfold'
      obtain ⟨rfl, _⟩ := hfold'
      exact ⟨Th, hTh, hheadTy⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold foldrSpineMStore at hfold'
      cases hf : foldrSpineMStore _ th vsp s₀ with
      | error _ => rw [hf] at hfold'; cases hfold'
      | «ok» p =>
        rw [hf] at hfold'
        have ⟨_, _, hft, _, _⟩ := Defeq.app_inv hT0
        have hsp₁ := foldrSpineMStore_inv hs₀ (fun tf va vr sa sb hsa hs => infer_app_type_inv ih hsa hs) hf
        obtain ⟨Tf, hTf, hfTy⟩ := ihsp hlen (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft hf
        exact (infer_app_type hE ih hsp₁ hΓ hctx hTf (hsp 0 (Nat.zero_lt_succ _)) hfTy ⟨T0, hT0⟩ hfold').2

private theorem inferVal_step_structProj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {pos s f : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {hs : s < ι.nsorts} {hns1 : ι.nsorts = 1} {c : Fin (ι.nctors ⟨s, hs⟩)}
    {hstS : (E.get η).block.IsStructure ⟨s, hs⟩ c} {hf : f < (ι.ctors ⟨s, hs⟩ c).nfields}
    {fls : Array FLevel} {vps : Array Val} {vmaj th : Val}
    {rls : Fin ι.nlevels → RawLevel ℓ} {ps' : Fin ι.nparams → Expr ζ ℓ vctx.size}
    {maj' Th0 : Expr ζ ℓ vctx.size} {st s₁ : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hheadTy0 : E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : Th0)
    (hth : (match kE[pos]? with
      | some (.inductive kI) => do
        let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[0]?))
        let fd ← StoreM.ofOption kc.ordinary[f]?
        let prevProjs := Array.ofFn fun i : Fin f =>
          Val.neutral (.structProj pos s i.val fls vps vmaj) []
        evalM kE ka ℓ fuel fd.type (VEnv.mk fls (prevProjs.toList.reverse ++ vps.toList.reverse))
      | _ => StoreM.fail) st = .ok (th, s₁)) :
    StoreInv E ℓ s₁ ∧ ∃ T : Expr ζ ℓ vctx.size,
      Val.Rep E Γ th T ∧ E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : T := by
  obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have h0lt : 0 < ι.nctors ⟨s, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hc0 : c.val = 0 := congrArg Fin.val (hstS.ctor_unique ⟨0, h0lt⟩).symm
  have hc_lt : 0 < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩, ← hc0]; exact c.isLt
  have hcden := hden.ctors ⟨s, hs⟩ c
  have hkc_eq : (kI.ctors[s]'hs_lt)[0]'hc_lt = (kI.ctors[s]'hs_lt)[c.val]'(by rw [hden.ctorsRow ⟨s, hs⟩]; exact c.isLt) := by
    congr 1; exact hc0.symm
  have hf_lt : f < ((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary.size := by
    rw [hkc_eq, hcden.ordinarySize]; exact hf
  simp only [hkI] at hth
  obtain ⟨kc, hkc, hth⟩ := storeM_ofOption_bind_eq_some hth
  rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
  subst hkc
  obtain ⟨fd, hfd, hth⟩ := storeM_ofOption_bind_eq_some hth
  rw [Array.getElem?_eq_getElem hf_lt, Option.some.injEq] at hfd; subst hfd
  let prevProjs := Array.ofFn fun i : Fin f =>
    Val.neutral (.structProj pos s i.val fls vps vmaj) []
  have hs₁ := ih.eval_inv hst hth
  have hprevSz : prevProjs.size = f := by simp [prevProjs]
  have hprevRep : ∀ i : Fin f,
      Val.Rep E Γ (prevProjs[i.val]'(hprevSz.symm ▸ i.isLt))
        (hstS.projTerm η (fun j => ⟦rls j⟧) ps' (i.castLE hf.le) maj') := by
    intro i
    simp only [prevProjs, Array.getElem_ofFn]
    exact .neutral (sp' := []) (.structProj hs hns1 hstS (Nat.lt_trans i.isLt hf) hlu hls hdls hps hdps hdmaj) rfl
      (fun _ hi => absurd hi (by simp))
  have hρp := EnvRep.of_reverse_append hls hdls hps hdps hprevSz hprevRep
  have hfdDen : KExpr.Denotes E ι.nlevels (ι.nparams + f)
      (((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary[f]'hf_lt).type
      (((E.get η).block.ctors ⟨s, hs⟩ c).ordinary ⟨f, hf⟩).type := by
    simpa [hkc_eq] using (hcden.ordinary ⟨f, hf⟩).type
  obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ hfdDen hρp hth
  have hB := hE.inductiveWF η
  rw [hstS.projTerm_eq_recr] at hheadTy0
  have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
  have hpsu p := hB.paramType_conv p hps₁
  have his₁ : is₁ = hstS.indices := funext hstS.no_indices.elim
  have hmaj_ty : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' hstS.indices := by
    rw [Inductive.sortType_inl, his₁] at hmaj₁
    exact (TypeEq.ofDefEq (Defeq.indDF hps₁ (fun i => hstS.no_indices.elim i))).conv hmaj₁.right
  have hprojTy := hstS.projTerm_hasType hB ⟨f, hf⟩ hΓ hpsu hmaj_ty
  rw [hstS.projType_eq] at hprojTy
  have ⟨_, hprojReg⟩ := hprojTy.regular
  have hdefT' := hdefT _ hprojReg
  exact ⟨hs₁, T, hT, (TypeEq.ofDefEq hdefT').conv hprojTy⟩

private theorem inferVal_step_proj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {pu p s : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {hs : s < ι.nsorts} {c : Fin (ι.nctors ⟨s, hs⟩)} {hi : IsEmpty (Fin (ι.nindices ⟨s, hs⟩))}
    {lsP : Fin ι.nlevels → Level ℓ} {vP : Level ℓ} {psP : Fin ι.nparams → Expr ζ ℓ vctx.size}
    {fieldIdxNat : Nat ⊕ Nat} {fieldIdx : Fin (ι.ctors ⟨s, hs⟩ c).nfields ⊕ Fin (ι.ctors ⟨s, hs⟩ c).nrecFields}
    {vmaj th : Val} {maj' Th0 : Expr ζ ℓ vctx.size} {st s₁ : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hluU : ζ.lookup pu = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hfi : fieldIdxNat = Sum.map Fin.val Fin.val fieldIdx)
    (hOK : GenericProjOK E η ηU ⟨s, hs⟩ c hi lsP vP fieldIdx)
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hheadTy0 : E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj' : Th0)
    (hth : (do
      let tmaj ← inferValM kE ka ℓ fuel vctx vmaj
      let wtmaj ← whnfM kE ka ℓ fuel true vctx tmaj
      match wtmaj with
      | .neutral (.head (.ind p' s' fls)) spI =>
        StoreM.guard (p' == p && s' == s)
        let some (.inductive kI) := kE[p]? | StoreM.fail
        StoreM.guard (spI.length == kI.params.size)
        let some idxTele := kI.indices[s]? | StoreM.fail
        StoreM.guard idxTele.isEmpty
        let some cs := kI.ctors[s]? | StoreM.fail
        StoreM.guard (cs.size == 1)
        let some mb := kProjMotiveBody pu p s kI cs[0]! fls fieldIdxNat | StoreM.fail
        evalM kE ka ℓ fuel mb (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
      | _ => StoreM.fail) st = .ok (th, s₁)) :
    StoreInv E ℓ s₁ ∧ ∃ T : Expr ζ ℓ vctx.size,
      Val.Rep E Γ th T ∧ E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx maj' : T := by
  obtain ⟨tmaj, sA, htmaj, hth⟩ := storeM_bind_eq_some hth
  obtain ⟨wtmaj, s₂, hwtmaj, hth⟩ := storeM_bind_eq_some hth
  have hsA := ih.inferVal_inv hst htmaj
  have hs₂ := ih.whnf_inv hsA hwtmaj
  have hB := hE.inductiveWF η
  have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
  have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
  have his₁ : is₁ = hi.elim := funext hi.elim
  rw [Inductive.sortType_inl, his₁] at hmaj₁
  have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
    (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
  obtain ⟨Tm, hTmRep, hmajTm⟩ := ih.inferVal hst hΓ hctx hdmaj ⟨_, hmajTy⟩ htmaj
  obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hsA hΓ hctx hTmRep ⟨_, hmajTm.regular.choose_spec⟩ hwtmaj
  cases wtmaj with
  | neutral vhM spI =>
    cases vhM with
    | head khM =>
      cases khM with
      | ind p' s' flsM =>
        dsimp only at hth
        obtain ⟨hcond, hth'⟩ := storeM_guard_bind_eq_some hth
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hpEq, hsEq⟩ := hcond
        subst p'; subst s'
        cases hkI : kE[p]? with
        | none => rw [hkI] at hth'; exact absurd hth' storeM_fail_ne_some
        | some ent =>
          rw [hkI] at hth'
          cases ent with
          | «inductive» kI =>
            dsimp only at hth'
            obtain ⟨ι', η', hlu', hden⟩ := hkE.getInd hkI
            cases Option.some.inj (hlu.symm.trans hlu')
            obtain ⟨hspLenB, hth'⟩ := storeM_guard_bind_eq_some hth'
            simp only [beq_iff_eq] at hspLenB
            have hspLen : spI.length = ι.nparams := by have := hden.params.size; omega
            have hsIdx_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hs
            rw [Array.getElem?_eq_getElem hsIdx_lt] at hth'; dsimp only at hth'
            obtain ⟨_, hth'⟩ := storeM_guard_bind_eq_some hth'
            have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
            rw [Array.getElem?_eq_getElem hs_lt] at hth'; dsimp only at hth'
            obtain ⟨hcs1, hth'⟩ := storeM_guard_bind_eq_some hth'
            simp only [beq_iff_eq] at hcs1
            have hc0 : c.val = 0 := by
              have hsz : ι.nctors ⟨s, hs⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hs⟩]; exact hcs1
              have := c.isLt; omega
            cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fieldIdxNat with
            | none => rw [hmb] at hth'; exact absurd hth' storeM_fail_ne_some
            | some mb =>
              rw [hmb] at hth'; dsimp only at hth'
              obtain ⟨rlsI, psI, hlsI, hdlsI, _, hspIRep, hdefInd⟩ :=
                indHead_unindexed_inv hE hΓ hlu hs hi hrTm hspLen
              have hTmEq := hdefTm _ hmajTm.regular.choose_spec
              have hT_eq : E[Γ] ⊢ .ind η ⟨s, hs⟩ lsP psP hi.elim ≡
                  .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim typ :=
                (Defeq.uniqTy hE hΓ hmajTy hmajTm).trans
                  ((TypeEq.ofDefEq hTmEq).trans (TypeEq.ofDefEq (hdefInd _ hTmEq.right)))
              have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ (typeEq_sort_left hE hΓ hT_eq (.indDF hpsu hi.elim))
              subst hlevEq
              have hkcEq : (kI.ctors[s]'hs_lt)[0]! = (kI.ctors[s]'hs_lt)[c.val]'((hden.ctorsRow ⟨s, hs⟩).symm ▸ c.isLt) := by
                have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
                simp [h0lt, hc0]
              have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI
                (hfi ▸ hmb) (by cases fieldIdx <;> exact hOK.earlier)
              have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
                  (fun j => .param j) (Subst.extend psI maj') := by
                have h1 := (EnvRep.mk (ρ := VEnv.mk (FLevel.params ℓ) spI) (ls := RawLevel.param)
                  (by simp [FLevel.params]) (fun j => by simpa using FLevel.denotes_params j)
                  (by simpa using hspLen) (fun idx hidx => by simpa using hspIRep idx hidx)).push hdmaj
                simpa [VEnv.push, VEnv.mk] using h1
              have hs₃ := ih.eval_inv hs₂ hth'
              obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs₂ hΓ hmbDen hρmb hth'
              have hpsP_I : ∀ q, E[Γ] ⊢ psP q ≡ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psP q :=
                fun q => Defeq.retype hE hΓ (hpsEq q).choose_spec (hpsu q)
              have hpsI_ty : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                fun q => hB.paramType_conv q hpsP_I
              have hmajTyI : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim :=
                hT_eq.conv hmajTy
              have hprojTyI := hOK.hasType hE hpsI_ty hmajTyI
              have hprojCongr := hOK.congr hE hpsP_I hmajTy
              have hprojTyP := (Defeq.retype hE hΓ hprojCongr.symm hprojTyI).right
              have hmbInst : ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                  fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst (Subst.extend psI maj') =
                  (canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst maj' := by
                have hlp : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                rw [hlp]
                change Expr.subst (Subst.extend psI maj')
                  ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]; rfl
              have ⟨_, hRsort⟩ := hprojTyP.regular
              have hdefR' := hdefR _ (by rw [hmbInst]; exact hRsort)
              rw [hmbInst] at hdefR'
              exact ⟨hs₃, R, hRrep, (TypeEq.ofDefEq hdefR').conv hprojTyP⟩
          | _ => exact absurd hth' storeM_fail_ne_some
      | _ => exact absurd hth storeM_fail_ne_some
    | _ => exact absurd hth storeM_fail_ne_some
  | _ => exact absurd hth storeM_fail_ne_some

private theorem inferVal_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vctx : VCtx} {v vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferValM kE ka ℓ (fuel + 1) vctx v st = .ok (vt, st') →
      InferValPost E ℓ vctx v vt ∧ StoreInv E ℓ st' := by
  intro vctx v vt st st' hst hinf
  unfold inferValM inferValMStep at hinf
  refine withCache_sound hst (fun s vt₀ hs h => hs.2.2.1 vctx v vt₀ h)
    (fun s vt₀ hs hp => hs.insertInferVal hp) ?_ ?_ hinf
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres
    cases v with
    | sort _ => exact StorePres.pure _
    | lam dom ρ _ => exact StorePres.bind (ih.eval_pres dom ρ) fun _ => StorePres.pure _
    | pi dom ρ body =>
      refine StorePres.bind (ih.inferOnly_pres vctx dom ρ) fun td =>
        StorePres.bind (ih.whnf_pres true vctx td) fun wtd => ?_
      cases wtd with
      | sort _ =>
        refine StorePres.bind (ih.eval_pres dom ρ) fun vd =>
          StorePres.bind (ih.inferOnly_pres (vctx.push vd) body _) fun tb =>
          StorePres.bind (ih.whnf_pres true (vctx.push vd) tb) fun wtb => ?_
        cases wtb with
        | sort _ => exact StorePres.pure _
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | lamType vd ρ body =>
      refine StorePres.bind (ih.inferVal_pres vctx vd) fun td =>
        StorePres.bind (ih.whnf_pres true vctx td) fun wtd => ?_
      cases wtd with
      | sort _ =>
        refine StorePres.bind (ih.inferOnly_pres (vctx.push vd) body _) fun tbt =>
          StorePres.bind (ih.inferVal_pres (vctx.push vd) tbt) fun tB =>
          StorePres.bind (ih.whnf_pres true (vctx.push vd) tB) fun wtB => ?_
        cases wtB with
        | sort _ => exact StorePres.pure _
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | neutral h sp =>
      have hfold : ∀ th : Val, StorePres (StoreInv E ℓ) (foldrSpineMStore (fun (tf : Val) (va : Val) =>
          match tf with
          | Val.lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
          | _ => do
            let wtf ← whnfM kE ka ℓ fuel true vctx tf
            match wtf with
            | Val.pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
            | Val.lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
            | _ => StoreM.fail) th sp) := fun th =>
        StorePres.foldrSpineMStore fun tf va => by
          cases tf with
          | lamType _ ρ' body' => exact ih.inferOnly_pres vctx body' (ρ'.push va)
          | _ =>
            refine StorePres.bind (ih.whnf_pres true vctx _) fun wtf => ?_
            cases wtf with
            | pi _ ρ' body' => exact ih.eval_pres body' (ρ'.push va)
            | lamType _ ρ' body' => exact ih.inferOnly_pres vctx body' (ρ'.push va)
            | _ => exact StorePres.fail
      refine StorePres.bind ?_ hfold
      cases h with
      | var _ => exact StorePres.ofOption _
      | const pos fls => exact StorePres.bind (StorePres.ofOption _) fun p => ih.eval_pres p.2 _
      | head kh => exact StorePres.bind (StorePres.ofOption _) fun p => ih.eval_pres p.2 _
      | structProj pos s f fls vps vmaj =>
        dsimp only
        cases kE[pos]? with
        | none => exact StorePres.fail
        | some ent =>
          cases ent with
          | «inductive» kI =>
            exact StorePres.bind (StorePres.ofOption _) fun kc =>
              StorePres.bind (StorePres.ofOption _) fun fd => ih.eval_pres fd.type _
          | _ => exact StorePres.fail
      | natLit _ _ => exact StorePres.pure _
      | strLit _ _ =>
        cases ka.strPos? with
        | none => exact StorePres.fail
        | some sa => dsimp only; split; exact ih.eval_pres _ _; exact StorePres.fail
      | proj pu p s fi vmaj =>
        refine StorePres.bind (ih.inferVal_pres vctx vmaj) fun tmaj =>
          StorePres.bind (ih.whnf_pres true vctx tmaj) fun wtmaj => ?_
        cases wtmaj with
        | neutral hh spI =>
          cases hh with
          | head kh =>
            cases kh with
            | ind p' s' fls =>
              refine StorePres.bind (StorePres.guard _) fun _ => ?_
              cases kE[p]? with
              | none => exact StorePres.fail
              | some ent =>
                cases ent with
                | «inductive» kI =>
                  refine StorePres.bind (StorePres.guard _) fun _ => ?_
                  cases kI.indices[s]? with
                  | none => exact StorePres.fail
                  | some idxTele =>
                    refine StorePres.bind (StorePres.guard _) fun _ => ?_
                    cases kI.ctors[s]? with
                    | none => exact StorePres.fail
                    | some cs =>
                      refine StorePres.bind (StorePres.guard _) fun _ => ?_
                      cases kProjMotiveBody pu p s kI cs[0]! fls fi with
                      | none => exact StorePres.fail
                      | some mb => exact ih.eval_pres mb _
                | _ => exact StorePres.fail
            | _ => exact StorePres.fail
          | _ => exact StorePres.fail
        | _ => exact StorePres.fail
  · intro vt₀ s' hinf n Γ e T0 hΓ hctx hv hT0
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    cases hv with
    | sort hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      exact ⟨.sort ⟦.succ _⟧, .sort (.succ hl), Defeq.sortDF⟩
    | @lam dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
      obtain ⟨vd, s₁, hev, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
      have ⟨_, hπTy⟩ := hπ.right
      have ⟨⟨u, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
      obtain ⟨D, hD, hdefD⟩ := ih.eval hst hΓ hdd hρ hev
      have hD_eq := hdefD _ hdom
      have hbody' := Defeq.snocConv hD_eq hbody
      refine ⟨.forallE D B, .lamType hD hρ hdb hbody', ?_⟩
      exact (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)
    | @pi dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨vd, s₃, hvd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tb, s₄, htb, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.eval_inv hs₂ hvd
      have hs₄ := ih.inferOnly_inv hs₃ htb
      have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hst hΓ hctx hdd hρ ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hctx hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      obtain ⟨D, hD, hdefD⟩ := ih.eval hs₂ hΓ hdd hρ hvd
      have hD_eq := hdefD _ hdom_u
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
      have hctx' : VCtxRep E (Γ.snoc D) (vctx.push vd) := hctx.push hΓ' hD
      have hcod_D := Defeq.snocConv hD_eq hcod₀
      obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hs₃ hΓ' hctx' hdb (EnvRep.push_fresh D hρ) ⟨_, hcod_D⟩ htb
      have ⟨_, hTbReg⟩ := hcodTb.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hctx' hTb ⟨_, hTbReg⟩ hww
      cases hrw with | sort hlw =>
      have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
      have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
    | @lamType vd ρ body D B ℓ₀ k ls σ body' hvd hρ hdb hbodyTy =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨tbt, s₃, htbt, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tB, s₄, htB, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferVal_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.inferOnly_inv hs₂ htbt
      have hs₄ := ih.inferVal_inv hs₃ htB
      have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferVal hst hΓ hctx hvd ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hctx hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hdom_u⟩
      have hctx' : VCtxRep E (Γ.snoc D) (vctx.push vd) := hctx.push hΓ' hvd
      obtain ⟨B', hB', hbodyB'⟩ := ih.inferOnly hs₂ hΓ' hctx' hdb (EnvRep.push_fresh D hρ) ⟨_, hbodyTy⟩ htbt
      have ⟨_, hB'Reg⟩ := hbodyB'.regular
      obtain ⟨TB', hTB', hB'TB'⟩ := ih.inferVal hs₃ hΓ' hctx' hB' ⟨_, hB'Reg⟩ htB
      have ⟨_, hTB'Reg⟩ := hB'TB'.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hctx' hTB' ⟨_, hTB'Reg⟩ hww
      cases hrw with | sort hlw =>
      have hB'_w : E[Γ.snoc D] ⊢ B' : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTB'Reg)).conv hB'TB'
      have hBB' : E[Γ.snoc D] ⊢ B ≡ B' typ := Defeq.uniqTy hE hΓ' hbodyTy hbodyB'
      have hB_w : E[Γ.snoc D] ⊢ B : .sort ⟦_⟧ := (typeEq_sort_right hE hΓ' hBB' hB'_w).left
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hB_w hB_w⟩
    | @neutral vh vsp h' sp' hhd hlen hsp =>
      dsimp only at hinf
      obtain ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
      obtain ⟨th, s₁, hth, hfold⟩ := storeM_bind_eq_some hinf
      have hfoldSpine : ∀ {s₀ s₂ : Store} {th : Val} {Th : Expr ζ ℓ vctx.size},
          StoreInv E ℓ s₀ →
          Val.Rep E Γ th Th → E[Γ] ⊢ h' : Th →
          foldrSpineMStore (fun tf va =>
            match tf with
            | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
            | _ => do
              let wtf ← whnfM kE ka ℓ fuel true vctx tf
              match wtf with
              | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
              | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
              | _ => StoreM.fail) th vsp s₀ = .ok (vt₀, s₂) →
          ∃ T : Expr ζ ℓ vctx.size, Val.Rep E Γ vt₀ T ∧ E[Γ] ⊢ applySpine h' sp' : T :=
        fun hs₀ hTh hheadTy hfold' =>
          inferVal_foldrSpine hE ih hs₀ hΓ hctx hlen hsp hTh hheadTy hT0 hfold'
      cases hhd with
      | var hlt =>
        obtain ⟨hsz, hget⟩ := hctx
        obtain ⟨T, hTrep, hTeq⟩ := hget _ hlt
        simp only [StoreM.ofOption] at hth
        rw [Array.getElem?_eq_getElem (by omega), Except.ok.injEq, Prod.mk.injEq] at hth
        obtain ⟨rfl, rfl⟩ := hth
        exact hfoldSpine hst hTrep (hTeq.conv (hΓ.var ⟨_, hlt⟩)) hfold
      | @const pos nlevels kind η fls rls hlu hls hdls =>
        obtain ⟨p, hgc, hth⟩ := storeM_ofOption_bind_eq_some hth
        cases p with | mk nl' ty' =>
        obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        have hs₁ := ih.eval_inv hst hth
        obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ htyDen (EnvRep.of_nil hls hdls) hth
        have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦rls j⟧)
        have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 vctx.size)
        have hdefT' := hdefT _ (by rw [hsub]; exact hu)
        rw [hsub] at hdefT'
        exact hfoldSpine hs₁ hT ((TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)) hfold
      | @head kh H hkh =>
        obtain ⟨⟨lsEnv, tyKExpr⟩, hty, hth⟩ := storeM_ofOption_bind_eq_some hth
        obtain ⟨ℓ₀, rls, ty', hlsEnv, hdls, htyDen, htyEq⟩ := headTypeKExpr_denotes hkE hkh hty
        have hs₁ := ih.eval_inv hst hth
        obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ htyDen (EnvRep.of_nil hlsEnv hdls) hth
        have hheadTy' := hkh.term_hasType_of_typed hE hΓ hheadTy0
        have ⟨u, hu⟩ := hheadTy'.regular
        have hsub : (ty'.instL fun j => ⟦rls j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 vctx.size) = H.type.wkClosed := by
          change Expr.subst Fin.elim0 (ty'{fun j => (⟦rls j⟧ : Level ℓ)}) = _
          rw [htyEq]; exact Expr.subst_closed (n := vctx.size) H.type Fin.elim0
        have hdefT' := hdefT _ (by rw [hsub]; exact hu)
        rw [hsub] at hdefT'
        exact hfoldSpine hs₁ hT ((TypeEq.ofDefEq hdefT').conv hheadTy') hfold
      | @structProj pos s f ι η hs hns1 c hstS hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
        obtain ⟨hs₁, T, hT, hprojTy⟩ :=
          inferVal_step_structProj (hns1 := hns1) hE hkE ih hst hΓ hlu hls hdls hps hdps hdmaj hheadTy0 hth
        exact hfoldSpine hs₁ hT hprojTy hfold
      | @natLit np num ηNat hlu =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        exact hfoldSpine hst (nat_head_rep hlu) (Expr.natLit_typed (E := E) (Γ := Γ) ηNat num) hfold
      | @strLit spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
        cases hsp : ka.strPos? with
        | none => rw [hsp] at hth; exact absurd hth storeM_fail_ne_some
        | some sa =>
          rw [hsp] at hth; dsimp only at hth
          split at hth; swap; · exact absurd hth storeM_fail_ne_some
          rename_i hposEq
          simp only [beq_iff_eq] at hposEq
          obtain ⟨ηNat', ηList', ηChar', ηOfNat', ηOfList', strTy, strLv,
              hN', hL', hC', hON', hOL', hStrTyDen, hstrTy', htyStr⟩ :=
            strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
          rw [hposEq] at hN' hL' hC' hON' hOL'
          cases Option.some.inj (hN.symm.trans hN')
          cases Option.some.inj (hL.symm.trans hL')
          cases Option.some.inj (hC.symm.trans hC')
          cases Option.some.inj (hON.symm.trans hON')
          cases Option.some.inj (hOL.symm.trans hOL')
          have hs₁ := ih.eval_inv hst hth
          obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hth
          exact hfoldSpine hs₁ hrT ((TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr) hfold
      | @proj pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
        obtain ⟨hs₃, R, hRrep, hprojTyP⟩ :=
          inferVal_step_proj hE hkE ih hst hΓ hctx hluU hlu hfi hOK hdmaj hheadTy0 hth
        exact hfoldSpine hs₃ hRrep hprojTyP hfold

/-! ### Step 5: `inferOnly_step` -/

private theorem inferOnly_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferOnlyM kE ka ℓ (fuel + 1) vctx e ρ st = .ok (vt, st') →
      InferOnlyPost E ℓ vctx e ρ vt ∧ StoreInv E ℓ st' := by
  intro vctx e ρ vt st st' hst hinf
  unfold inferOnlyM inferOnlyMStep at hinf
  refine withCache_sound hst (fun s vt₀ hs h => hs.2.2.2.1 vctx e ρ vt₀ h)
    (fun s vt₀ hs hp => hs.insertInferOnly hp) ?_ ?_ hinf
  · have hheadPres : StorePres (StoreInv E ℓ) (match e.asHeadApp with
        | some (kh, args) => do
          let kh' := kh.instLevels ρ.levels
          let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
          let th ← evalM kE ka ℓ fuel tyKExpr (VEnv.mk lsEnv [])
          foldlMStore (fun tf arg => do
            let va ← evalM kE ka ℓ fuel arg ρ
            match tf with
            | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
            | _ => do
              let wtf ← whnfM kE ka ℓ fuel true vctx tf
              match wtf with
              | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
              | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
              | _ => StoreM.fail) th args
        | none => StoreM.fail) := by
      cases e.asHeadApp with
      | none => exact StorePres.fail
      | some p => rcases p with ⟨kh, args⟩; dsimp only; store_pres ih
    refine (?_ : StorePres (StoreInv E ℓ) _).pres
    cases e with
    | head _ | ind _ _ _ _ _ | ctor _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _
    | quot _ _ _ _ | quotMk _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ => exact hheadPres
    | proj pu p s fi e =>
      refine StorePres.bind (ih.inferOnly_pres vctx e ρ) fun tmaj =>
        StorePres.bind (ih.whnf_pres true vctx tmaj) fun wtmaj => ?_
      cases wtmaj with
      | neutral hh spI =>
        cases hh with
        | head kh =>
          cases kh with
          | ind p' s' fls =>
            refine StorePres.bind (StorePres.guard _) fun _ => ?_
            cases kE[p]? with
            | none => exact StorePres.fail
            | some ent =>
              cases ent with
              | «inductive» kI =>
                refine StorePres.bind (StorePres.guard _) fun _ => ?_
                cases kI.indices[s]? with
                | none => exact StorePres.fail
                | some idxTele =>
                  refine StorePres.bind (StorePres.guard _) fun _ => ?_
                  cases kI.ctors[s]? with
                  | none => exact StorePres.fail
                  | some cs =>
                    refine StorePres.bind (StorePres.guard _) fun _ => ?_
                    cases kProjMotiveBody pu p s kI cs[0]! fls fi with
                    | none => exact StorePres.fail
                    | some mb => exact StorePres.bind (ih.eval_pres e ρ) fun _ => ih.eval_pres mb _
              | _ => exact StorePres.fail
          | _ => exact StorePres.fail
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | bvar idx => exact StorePres.bind (StorePres.ofOption _) fun v => ih.inferVal_pres vctx v
    | sort _ => exact StorePres.pure _
    | const pos fls =>
      exact StorePres.bind (StorePres.ofOption _) fun p => ih.eval_pres p.2 _
    | natLit _ _ => exact StorePres.pure _
    | strLit spStr _ =>
      cases ka.strPos? with
      | none => exact StorePres.fail
      | some sa => dsimp only; split; exact ih.eval_pres _ _; exact StorePres.fail
    | app f a =>
      refine StorePres.bind (ih.inferOnly_pres vctx f ρ) fun tf =>
        StorePres.bind (ih.eval_pres a ρ) fun va => ?_
      cases tf with
      | lamType _ ρ' body' => exact ih.inferOnly_pres vctx body' (ρ'.push va)
      | _ =>
        refine StorePres.bind (ih.whnf_pres true vctx _) fun wtf => ?_
        cases wtf with
        | pi _ ρ' body' => exact ih.eval_pres body' (ρ'.push va)
        | lamType _ ρ' body' => exact ih.inferOnly_pres vctx body' (ρ'.push va)
        | _ => exact StorePres.fail
    | lam dom body => exact StorePres.bind (ih.eval_pres dom ρ) fun _ => StorePres.pure _
    | forallE dom body =>
      refine StorePres.bind (ih.inferOnly_pres vctx dom ρ) fun td =>
        StorePres.bind (ih.whnf_pres true vctx td) fun wu => ?_
      cases wu with
      | sort _ =>
        refine StorePres.bind (ih.eval_pres dom ρ) fun vd =>
          StorePres.bind (ih.inferOnly_pres (vctx.push vd) body _) fun tb =>
          StorePres.bind (ih.whnf_pres true (vctx.push vd) tb) fun ww => ?_
        cases ww with
        | sort _ => exact StorePres.pure _
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | letE _ val body =>
      exact StorePres.bind (ih.eval_pres val ρ) fun vv => ih.inferOnly_pres vctx body (ρ.push vv)
  · intro vt₀ s' hinf n ℓ₀ k Γ ls σ e' T0 hΓ hctx hden hρ hT0
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    change E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T0 at hT0
    change ∃ T' : Expr ζ ℓ vctx.size, Val.Rep E Γ vt₀ T' ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T'
    cases hρ with | mk hρls hdρls hρvs hdρvs =>
    have hρ' : EnvRep E Γ ρ ls σ := .mk hρls hdρls hρvs hdρvs
    have hheadApp :
        (match e.asHeadApp with
          | some (kh, args) => do
            let kh' := kh.instLevels ρ.levels
            let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
            let th ← evalM kE ka ℓ fuel tyKExpr (VEnv.mk lsEnv [])
            foldlMStore (fun tf arg => do
              let va ← evalM kE ka ℓ fuel arg ρ
              match tf with
              | Val.lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
              | _ => do
                let wtf ← whnfM kE ka ℓ fuel true vctx tf
                match wtf with
                | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
                | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
                | _ => StoreM.fail) th args
          | none => StoreM.fail) st = .ok (vt₀, s') →
        ∃ T' : Expr ζ ℓ vctx.size, Val.Rep E Γ vt₀ T' ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T' := by
      intro hrun
      cases has : e.asHeadApp with
      | none => rw [has] at hrun; exact absurd hrun storeM_fail_ne_some
      | some p =>
        rcases p with ⟨kh, args⟩
        rw [has] at hrun; dsimp only at hrun
        obtain ⟨⟨lsEnv, tyKExpr⟩, hty, hrun⟩ := storeM_ofOption_bind_eq_some hrun
        obtain ⟨th, s₁, hth, hfold⟩ := storeM_bind_eq_some hrun
        obtain ⟨H, args', hhd, hdargs, hdefE⟩ := KExpr.asHeadApp_denotes_forward hE has hden
        have hhd' := hhd.instL hρls hdρls
        obtain ⟨ℓ₁, rls₁, ty', hlsEnv, hdls₁, htyDen, htyEq⟩ := headTypeKExpr_denotes hkE hhd' hty
        have hs₁ := ih.eval_inv hst hth
        obtain ⟨Th, hTh, hdefTh⟩ := ih.eval hst hΓ htyDen (EnvRep.of_nil hlsEnv hdls₁) hth
        let f₀ : Expr ζ ℓ vctx.size := (H.instL fun j => ⟦ls j⟧).term.wkClosed
        let xs : Fin args.size → Expr ζ ℓ vctx.size := fun i => ((args' i).instL fun j => ⟦ls j⟧).subst σ
        have hE_eq : E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ f₀.apps xs : T0 := by
          rw [apps_eq_applySpine_reverse]; exact hdefE hΓ hT0
        obtain ⟨_, steps, sts, h0, _, hlast, _, hsts, hstep⟩ :=
          foldlMStore_eq_some hs₁ (fun tf arg vr sa sb hsa hs => by
            obtain ⟨va, sc, hva, hs⟩ := storeM_bind_eq_some hs
            exact infer_app_type_inv ih (ih.eval_inv hsa hva) hs) hfold
        suffices hgo : ∀ (m : Nat) (hm : m ≤ args.size),
            ∃ Tm : Expr ζ ℓ vctx.size,
              Val.Rep E Γ (steps ⟨m, by omega⟩) Tm ∧
              E[Γ] ⊢ f₀.apps (fun i : Fin m => xs ⟨i.val, by omega⟩) : Tm by
          obtain ⟨Tm, hTm, hfinal⟩ := hgo args.size (Nat.le_refl _)
          have hfin : (⟨args.size, Nat.lt_succ_self _⟩ : Fin (args.size + 1)) = Fin.last args.size := Fin.ext rfl
          rw [hfin, hlast] at hTm
          have hfinal' : E[Γ] ⊢ f₀.apps xs : Tm := by simpa [Fin.eta] using hfinal
          exact ⟨Tm, hTm, (Defeq.uniqTy hE hΓ hE_eq.right hfinal').conv hT0⟩
        intro m
        induction m with
        | zero =>
          intro _
          obtain ⟨T₀, hT₀⟩ := apps_prefix_typed hE_eq.right 0 (Nat.zero_le _)
          have hheadTy : E[Γ] ⊢ f₀ : (H.instL fun j => ⟦ls j⟧).type.wkClosed :=
            hhd'.term_hasType_of_typed hE hΓ hT₀
          have ⟨u, hu⟩ := hheadTy.regular
          have hsub : (ty'.instL fun j => ⟦rls₁ j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 vctx.size) =
              (H.instL fun j => ⟦ls j⟧).type.wkClosed := by
            change Expr.subst Fin.elim0 (ty'{fun j => (⟦rls₁ j⟧ : Level ℓ)}) = _
            rw [htyEq]; exact Expr.subst_closed (n := vctx.size) _ Fin.elim0
          have hdefTh' := hdefTh _ (by rw [hsub]; exact hu)
          rw [hsub] at hdefTh'
          exact ⟨Th, h0 ▸ hTh, (TypeEq.ofDefEq hdefTh').conv hheadTy⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Tm, hTm, hfTy⟩ := ihm (by omega)
          obtain ⟨Tapp, hTapp⟩ := apps_prefix_typed hE_eq.right (m + 1) hm
          rw [Expr.apps_last] at hTapp
          have hst_m := hstep ⟨m, by omega⟩
          have hcast : (⟨m, by omega⟩ : Fin args.size).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
          have hsucc : (⟨m, by omega⟩ : Fin args.size).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
          rw [hcast, hsucc] at hst_m
          obtain ⟨va, sc, hva, hstep'⟩ := storeM_bind_eq_some hst_m
          have hsc := ih.eval_inv (hsts ⟨m, by omega⟩) hva
          have ⟨_, _, hft, hat, hT_inv⟩ := Defeq.app_inv hTapp
          obtain ⟨ra, hra, hdefa⟩ := ih.eval (hsts ⟨m, by omega⟩) hΓ (hdargs ⟨m, by omega⟩) hρ' hva
          have ha_eq := hdefa _ hat
          have ⟨_, hπ⟩ := hft.regular
          have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
          have happ_eq : E[Γ] ⊢ .app (f₀.apps fun i : Fin m => xs ⟨i.val, by omega⟩) (xs ⟨m, by omega⟩) ≡
              .app (f₀.apps fun i : Fin m => xs ⟨i.val, by omega⟩) ra : Tapp :=
            hT_inv.symm.conv (.appDF ht₁ ht' hft ha_eq (ht'.inst_congr ha_eq))
          obtain ⟨_, Tnext, hTnext, happRa⟩ :=
            infer_app_type hE ih hsc hΓ hctx hTm hra hfTy ⟨Tapp, happ_eq.right⟩ hstep'
          refine ⟨Tnext, hTnext, ?_⟩
          rw [Expr.apps_last]
          exact (Defeq.uniqTy hE hΓ happ_eq.right happRa).conv hTapp
    cases hden with
    | @bvar _ idx hlt =>
      obtain ⟨v, hv, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv; subst hv
      dsimp only [Expr.instL, Expr.subst] at hT0 ⊢
      exact ih.inferVal hst hΓ hctx (hdρvs idx hlt) ⟨T0, hT0⟩ hinf
    | @sort _ fl rl hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      dsimp only [Expr.instL, Expr.subst]
      rw [level_inst_mk]
      exact ⟨.sort ⟦.succ (rl.inst ls)⟧, .sort (.succ (hl.inst hρls hdρls)), Defeq.sortDF⟩
    | @lam _ kd kb d' b' hdd hdb =>
      obtain ⟨vd, s₁, hev, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      dsimp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
      have ⟨_, hπTy⟩ := hπ.right
      have ⟨⟨_, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
      obtain ⟨D, hD, hdefD⟩ := ih.eval hst hΓ hdd hρ' hev
      have hD_eq := hdefD _ hdom
      have hbody' := Defeq.snocConv hD_eq hbody
      exact ⟨.forallE D B, .lamType hD hρ' hdb hbody',
        (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)⟩
    | @forallE _ kd kb d' b' hdd hdb =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨vd, s₃, hvd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tb, s₄, htb, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.eval_inv hs₂ hvd
      have hs₄ := ih.inferOnly_inv hs₃ htb
      dsimp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨_, _, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hst hΓ hctx hdd hρ' ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hctx hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      obtain ⟨D, hD, hdefD⟩ := ih.eval hs₂ hΓ hdd hρ' hvd
      have hD_eq := hdefD _ hdom_u
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
      have hctx' : VCtxRep E (Γ.snoc D) (vctx.push vd) := hctx.push hΓ' hD
      have hcod_D := Defeq.snocConv hD_eq hcod₀
      obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hs₃ hΓ' hctx' hdb (EnvRep.push_fresh D hρ') ⟨_, hcod_D⟩ htb
      have ⟨_, hTbReg⟩ := hcodTb.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hctx' hTb ⟨_, hTbReg⟩ hww
      cases hrw with | sort hlw =>
      have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
      have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
    | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
      obtain ⟨vv, s₁, hv, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.eval_inv hst hv
      dsimp only [Expr.instL, Expr.subst] at hT0 ⊢
      have hzeta := WHRed.zeta_defeq hE hΓ hT0
      have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv hT0 hΓ
      obtain ⟨rv, hrv, hdefv⟩ := ih.eval hst hΓ hdv hρ' hv
      have heqv := hdefv _ hvalt
      have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T0 := by
        rw [← Expr.inst_subst_lift]; exact hzeta.right
      have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T0 :=
        Defeq.subst_congr_or_eq hE hΓ (fun w => by
          cases w using Fin.lastCases with
          | last => exact .inr ⟨_, by simpa using heqv⟩
          | cast u => exact .inl (by simp)) hinst_ty
      obtain ⟨T, hT, hbodyTy⟩ := ih.inferOnly hs₁ hΓ hctx hdb (hρ'.push hrv) ⟨T0, hsub.right⟩ hinf
      have hTT0 : E[Γ] ⊢ T0 ≡ T typ := Defeq.uniqTy hE hΓ hsub.right hbodyTy
      exact ⟨T, hT, hTT0.conv hT0⟩
    | @app _ kf ka f' a' hdf hda =>
      obtain ⟨tf, s₁, htf, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨va, s₂, hva, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htf
      have hs₂ := ih.eval_inv hs₁ hva
      dsimp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨_, _, hft, hat, hT_inv⟩ := Defeq.app_inv hT0
      obtain ⟨Tf, hTf, hfTy⟩ := ih.inferOnly hst hΓ hctx hdf hρ' ⟨_, hft⟩ htf
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₁ hΓ hda hρ' hva
      have ha_eq := hdefa _ hat
      have ⟨_, hπ⟩ := hft.regular
      have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
      have happ_eq : E[Γ] ⊢ .app _ _ ≡ .app _ ra : T0 :=
        hT_inv.symm.conv (.appDF ht₁ ht' hft ha_eq (ht'.inst_congr ha_eq))
      obtain ⟨_, T, hT, happRa⟩ := infer_app_type hE ih hs₂ hΓ hctx hTf hra hfTy ⟨T0, happ_eq.right⟩ hinf
      exact ⟨T, hT, (Defeq.uniqTy hE hΓ happ_eq.right happRa).conv hT0⟩
    | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
      obtain ⟨p, hgc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      cases p with | mk nl' ty' =>
      obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
      have hpair := Option.some.inj (hlu'.symm.trans hlu)
      cases hpair
      obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ htyDen
        (EnvRep.of_nil (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) hinf
      dsimp only [Expr.instL, Expr.subst]
      rw [level_mk_inst_fn]
      have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
      have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧) (Fin.elim0 : Subst ζ ℓ 0 vctx.size)
      have hdefT' := hdefT _ (by rw [hsub]; exact hu)
      rw [hsub] at hdefT'
      exact ⟨T, hT, (TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)⟩
    | head _ | ind _ _ _ _ _ _ _ _ | ctor _ _ _ _ _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ _ | quotMk _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ =>
      exact hheadApp hinf
    | @natLit _ np num ηNat hlu =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst]
      exact ⟨Expr.nat ηNat, nat_head_rep hlu, Expr.natLit_typed (E := E) (Γ := Γ) ηNat num⟩
    | @strLit _ spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
      cases hsp : ka.strPos? with
      | none => rw [hsp] at hinf; exact absurd hinf storeM_fail_ne_some
      | some sa =>
        rw [hsp] at hinf; dsimp only at hinf
        split at hinf; swap; · exact absurd hinf storeM_fail_ne_some
        rename_i hposEq
        simp only [beq_iff_eq] at hposEq
        obtain ⟨ηNat', ηList', ηChar', ηOfNat', ηOfList', strTy, strLv,
            hN', hL', hC', hON', hOL', hStrTyDen, hstrTy', htyStr⟩ :=
          strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
        rw [hposEq] at hN' hL' hC' hON' hOL'
        cases Option.some.inj (hN.symm.trans hN')
        cases Option.some.inj (hL.symm.trans hL')
        cases Option.some.inj (hC.symm.trans hC')
        cases Option.some.inj (hON.symm.trans hON')
        cases Option.some.inj (hOL.symm.trans hOL')
        rw [strLit_instL_subst_eq]
        obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hinf
        exact ⟨rT, hrT, (TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr⟩
    | @proj _ pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx fe e' hluU hlu hfi hOK hde =>
      obtain ⟨tmaj, s₁, htmaj, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtmaj, s₂, hwtmaj, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htmaj
      have hs₂ := ih.whnf_inv hs₁ hwtmaj
      let ls' : Fin ι.nlevels → Level ℓ := fun j => (lsP j){fun m => (⟦ls m⟧ : Level ℓ)}
      let v' : Level ℓ := vP{fun m => (⟦ls m⟧ : Level ℓ)}
      let ps' : Fin ι.nparams → Expr ζ ℓ vctx.size := fun q => ((psP q).instL fun m => ⟦ls m⟧).subst σ
      have hOK' : GenericProjOK E η ηU ⟨s, hs⟩ c hi ls' v' fieldIdx := hOK.instL (fun m => (⟦ls m⟧ : Level ℓ))
      rw [show Expr.instL (fun m => (⟦ls m⟧ : Level ℓ)) (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx e') =
          canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' (fun q => (psP q).instL fun m => ⟦ls m⟧) fieldIdx
            (e'.instL fun m => ⟦ls m⟧) from canonicalProjTerm_instL ..,
        canonicalProjTerm_subst] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hT0
      have hpsu : ∀ q, E[Γ] ⊢ ps' q : (E.get η).block.paramType ls' ps' q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy : E[Γ] ⊢ (e'.instL fun m => ⟦ls m⟧).subst σ : .ind η ⟨s, hs⟩ ls' ps' hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      obtain ⟨Tm, hTmRep, hmajTm⟩ := ih.inferOnly hst hΓ hctx hde hρ' ⟨_, hmajTy⟩ htmaj
      obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hs₁ hΓ hctx hTmRep ⟨_, hmajTm.regular.choose_spec⟩ hwtmaj
      cases wtmaj with
      | neutral vhM spI =>
        cases vhM with
        | head khM =>
          cases khM with
          | ind p' s' flsM =>
            dsimp only at hinf
            obtain ⟨hcond, hinf'⟩ := storeM_guard_bind_eq_some hinf
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨hpEq, hsEq⟩ := hcond
            subst p'; subst s'
            cases hkI : kE[p]? with
            | none => rw [hkI] at hinf'; exact absurd hinf' storeM_fail_ne_some
            | some ent =>
              rw [hkI] at hinf'
              cases ent with
              | «inductive» kI =>
                dsimp only at hinf'
                obtain ⟨ι', η', hlu', hden⟩ := hkE.getInd hkI
                cases Option.some.inj (hlu.symm.trans hlu')
                obtain ⟨hspLenB, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                simp only [beq_iff_eq] at hspLenB
                have hspLen : spI.length = ι.nparams := by have := hden.params.size; omega
                have hsIdx_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hs
                rw [Array.getElem?_eq_getElem hsIdx_lt] at hinf'; dsimp only at hinf'
                obtain ⟨_, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
                rw [Array.getElem?_eq_getElem hs_lt] at hinf'; dsimp only at hinf'
                obtain ⟨hcs1, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                simp only [beq_iff_eq] at hcs1
                have hc0 : c.val = 0 := by
                  have hsz : ι.nctors ⟨s, hs⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hs⟩]; exact hcs1
                  have := c.isLt; omega
                cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fieldIdxNat with
                | none => rw [hmb] at hinf'; exact absurd hinf' storeM_fail_ne_some
                | some mb =>
                  rw [hmb] at hinf'; dsimp only at hinf'
                  obtain ⟨vmaj, s₃, hevMaj, hinf'⟩ := storeM_bind_eq_some hinf'
                  have hs₃ := ih.eval_inv hs₂ hevMaj
                  obtain ⟨rmaj, hrmaj, hdefMaj⟩ := ih.eval hs₂ hΓ hde hρ' hevMaj
                  obtain ⟨rlsI, psI, hlsI, hdlsI, _, hspIRep, hdefInd⟩ :=
                    indHead_unindexed_inv hE hΓ hlu hs hi hrTm hspLen
                  have hTmEq := hdefTm _ hmajTm.regular.choose_spec
                  have hT_eq : E[Γ] ⊢ .ind η ⟨s, hs⟩ ls' ps' hi.elim ≡
                      .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim typ :=
                    (Defeq.uniqTy hE hΓ hmajTy hmajTm).trans
                      ((TypeEq.ofDefEq hTmEq).trans (TypeEq.ofDefEq (hdefInd _ hTmEq.right)))
                  have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ (typeEq_sort_left hE hΓ hT_eq (.indDF hpsu hi.elim))
                  clear_value ls'
                  subst hlevEq
                  have hkcEq : (kI.ctors[s]'hs_lt)[0]! = (kI.ctors[s]'hs_lt)[c.val]'((hden.ctorsRow ⟨s, hs⟩).symm ▸ c.isLt) := by
                    have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
                    simp [h0lt, hc0]
                  have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI
                    (hfi ▸ hmb) (by cases fieldIdx <;> exact hOK'.earlier)
                  have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
                      (fun j => .param j) (Subst.extend psI rmaj) := by
                    have h1 := (EnvRep.mk (ρ := VEnv.mk (FLevel.params ℓ) spI) (ls := RawLevel.param)
                      (by simp [FLevel.params]) (fun j => by simpa using FLevel.denotes_params j)
                      (by simpa using hspLen) (fun idx hidx => by simpa using hspIRep idx hidx)).push hrmaj
                    simpa [VEnv.push, VEnv.mk] using h1
                  obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs₃ hΓ hmbDen hρmb hinf'
                  have hpsP_I : ∀ q, E[Γ] ⊢ ps' q ≡ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) ps' q :=
                    fun q => Defeq.retype hE hΓ (hpsEq q).choose_spec (hpsu q)
                  have hpsI_ty : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                    fun q => hB.paramType_conv q hpsP_I
                  have hmajEq := hdefMaj _ hmajTy
                  have hmajTyI : E[Γ] ⊢ rmaj : .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim :=
                    hT_eq.conv hmajEq.right
                  have hprojTyI := hOK'.hasType hE hpsI_ty hmajTyI
                  have hprojCongr := hOK'.congr hE hpsP_I hmajEq
                  have hprojTyP := (Defeq.retype hE hΓ hprojCongr.symm hprojTyI).right
                  have hmbInst : ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                      fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst (Subst.extend psI rmaj) =
                      (canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst rmaj := by
                    have hlp : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                    rw [hlp]
                    change Expr.subst (Subst.extend psI rmaj)
                      ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                    rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]; rfl
                  have ⟨_, hRsort⟩ := hprojTyP.regular
                  have hdefR' := hdefR _ (by rw [hmbInst]; exact hRsort)
                  rw [hmbInst] at hdefR'
                  exact ⟨R, hRrep, (TypeEq.ofDefEq hdefR').conv hprojTyP⟩
              | _ => exact absurd hinf' storeM_fail_ne_some
          | _ => exact absurd hinf storeM_fail_ne_some
        | _ => exact absurd hinf storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some

/-! ### Additional helpers for Steps 6–8 -/

private theorem expr_wkFrom_inst_last {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ (n + 1)) :
    (e.wkFrom n).inst (.var (Fin.last n)) = e := by
  rw [Expr.wkFrom, Expr.inst, Expr.rename_subst]
  have hσ : Subst.precomp ((Subst.id : Subst ζ ℓ (n + 1) (n + 1)).extend (.var (Fin.last n))) (Ren.wkFrom n) =
      (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.precomp, Ren.wkFrom, Subst.id]
    | cast v => simp [Subst.precomp, Ren.wkFrom, Subst.id, v.isLt]
  rw [hσ, Expr.subst_id]

private theorem envTyped_wk {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} (D : Expr ζ ℓ n) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) (fun v => (σ v).wk) := fun v =>
  let ⟨T, ht⟩ := hσ v; ⟨T.wk, ht.wk D⟩

private theorem envTyped_lift {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} {D : Expr ζ ℓ n} (hΓ' : E[Γ.snoc D] ⊢ ok) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) σ.lift := by
  have hvar : E[Γ.snoc D] ⊢ .var (Fin.last n) : (Γ.snoc D).get (Fin.last n) := hΓ'.var (Fin.last n)
  have h1 := (envTyped_wk D hσ).extend hvar
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift]
  rwa [heq] at h1

private theorem getDefInfo_unfold_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {w vb w' : Val} {r T : Expr ζ ℓ n}
    {pos height : Nat} {fls : Array FLevel} {val : KExpr} {sp : List Val}
    {st s₁ s₂ : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hr : Val.Rep E Γ w r) (ht : E[Γ] ⊢ r : T)
    (hinfo : getDefInfo kE w = some (pos, fls, val, height, sp))
    (hev : evalM kE ka ℓ fuel val (VEnv.mk fls []) st = .ok (vb, s₁))
    (hfold : foldrSpineMStore (applyM kE ka ℓ fuel) vb sp s₁ = .ok (w', s₂)) :
    StoreInv E ℓ s₂ ∧ ∃ r' : Expr ζ ℓ n, Val.Rep E Γ w' r' ∧ E[Γ] ⊢ r ≡ r' : T := by
  cases w with
  | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => simp [getDefInfo] at hinfo
  | neutral vh vsp =>
    cases vh with
    | const pos' fls' =>
      simp only [getDefInfo] at hinfo
      cases hget : kE[pos']? with
      | none => rw [hget] at hinfo; cases hinfo
      | some entry =>
        rw [hget] at hinfo
        cases entry with
        | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «inductive» _ | quot _ _ => cases hinfo
        | «def» nlevels ty' val' height' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
          cases hr with | neutral hhd hlen hsp =>
          cases hhd with | @const _ _ _ _ _ rls hlu hls hdls =>
          have hpair := Option.some.inj (hlu.symm.trans hlu')
          cases hpair
          have hs₁ := ih.eval_inv hst hev
          have hρ : EnvRep E Γ (VEnv.mk fls' []) rls Fin.elim0 :=
            .mk hls hdls rfl (fun _ hi => absurd hi (by omega))
          obtain ⟨rb, hrb, hdefb⟩ := ih.eval hst hΓ hvalDen hρ hev
          obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hrb hlen hsp hfold
          have hwf := hE.constEntryWF η'
          have ⟨_, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦rls j⟧)
          have hdv := hwf.defValue (Γ := Γ) (fun j => ⟦rls j⟧)
          have hdelta : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡
              ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :
              ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
            Defeq.delta hct hdv
          have hsub : ((E.get η').defValue.instL fun j => ⟦rls j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 n) =
              ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :=
            Expr.subst_closed (n := n) _ Fin.elim0
          have hhead : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡ rb :
              ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
            hdelta.trans (hsub ▸ hdefb _ (hsub.symm ▸ hdv))
          have h1 : E[Γ] ⊢ applySpine (.const η' fun j => ⟦rls j⟧) _ ≡ applySpine rb _ : T :=
            applySpine_head_defeq hE hΓ (fun h => Defeq.retype hE hΓ hhead h) ht
          exact ⟨hs₂, r', hr', h1.trans (hdefr' T h1.right)⟩
    | _ => simp [getDefInfo] at hinfo

/-! ### Step 6: `conv_step` -/

private theorem getDefInfo_eq_some {kE : KEnv} {w : Val} {pos h : Nat} {fls : Array FLevel}
    {val : KExpr} {sp : List Val}
    (hinfo : getDefInfo kE w = some (pos, fls, val, h, sp)) :
    w = .neutral (.const pos fls) sp ∧ ∃ nl ty, kE[pos]? = some (.«def» nl ty val h) := by
  cases w with
  | neutral vh vsp =>
    cases vh with
    | const p fs =>
      simp only [getDefInfo] at hinfo
      cases hg : kE[p]? with
      | none => simp [hg] at hinfo
      | some ent =>
        cases ent with
        | «def» nl ty v ht =>
          simp only [hg, Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          exact ⟨rfl, nl, ty, hg⟩
        | _ => simp [hg] at hinfo
    | _ => simp [getDefInfo] at hinfo
  | _ => simp [getDefInfo] at hinfo

private theorem convRecrPreM_pres {P : Store → Prop} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hc : ∀ v₁ v₂, ConvPres P (convFn v₁ v₂)) (v₁ v₂ : Val) :
    ConvPres P (convRecrPreM ℓ convFn v₁ v₂) := by
  refine ⟨fun b st st' hst h => ?_⟩
  unfold convRecrPreM at h
  split at h
  · split at h
    · exact (ConvPres.all2ListStore hc).pres b st st' hst h
    · cases h; exact hst
  · cases h; exact hst

private theorem conv_step_eta_left_body_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx)
    (d₁ b₁ : KExpr) (ρ₁ : VEnv) (w₂ : Val) (b : Bool) (st3 s' : Store) (hs3 : StoreInv E ℓ st3)
    (hm : (match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
      | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
      | .ok (vd₁, st4) => match inferValM kE ka ℓ fuel vctx w₂ st4 with
        | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
        | .ok (t₂, st5) => match whnfM kE ka ℓ fuel true vctx t₂ st5 with
          | .ok (.pi d₂ ρ₂ _, st6) =>
            match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
            | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
            | .ok (vd₂, st7) =>
              let (domOk, st8) := convM kE ka ℓ fuel vctx vd₁ vd₂ st7
              if domOk then
                let x := Val.neutral (.var vctx.size) []
                let vctx' := vctx.push vd₁
                match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                | .ok (vb₁, st9) => match applyM kE ka ℓ fuel w₂ x st9 with
                  | .error hf => (false, { st9 with hitFuel := st9.hitFuel || hf })
                  | .ok (vb₂, st10) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st10
              else (false, st8)
          | .ok (.lamType vd₂ _ _, st6) =>
            let (domOk, st7) := convM kE ka ℓ fuel vctx vd₁ vd₂ st6
            if domOk then
              let x := Val.neutral (.var vctx.size) []
              let vctx' := vctx.push vd₁
              match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
              | .error hf => (false, { st7 with hitFuel := st7.hitFuel || hf })
              | .ok (vb₁, st8) => match applyM kE ka ℓ fuel w₂ x st8 with
                | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                | .ok (vb₂, st9) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st9
            else (false, st7)
          | .ok (_, st6) => (false, st6)
          | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })) = (b, s')) :
    StoreInv E ℓ s' := by
  cases h1 : evalM kE ka ℓ fuel d₁ ρ₁ st3 with
  | error _ => rw [h1] at hm; cases hm; exact hs3
  | «ok» q1 =>
    rw [h1] at hm; dsimp only at hm
    have hs4 := ih.eval_inv hs3 h1
    cases h2 : inferValM kE ka ℓ fuel vctx w₂ q1.2 with
    | error _ => rw [h2] at hm; cases hm; exact hs4
    | «ok» q2 =>
      rw [h2] at hm; dsimp only at hm
      have hs5 := ih.inferVal_inv hs4 h2
      cases h3 : whnfM kE ka ℓ fuel true vctx q2.1 q2.2 with
      | error _ => rw [h3] at hm; cases hm; exact hs5
      | «ok» q3 =>
        rcases q3 with ⟨vq3, sq3⟩
        rw [h3] at hm
        have hs6 := ih.whnf_inv hs5 h3
        have hdom : ∀ vd₂ s0, StoreInv E ℓ s0 →
            (let (domOk, st7) := convM kE ka ℓ fuel vctx q1.1 vd₂ s0
             if domOk then
               let x := Val.neutral (.var vctx.size) []
               let vctx' := vctx.push q1.1
               match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
               | .error hf => (false, { st7 with hitFuel := st7.hitFuel || hf })
               | .ok (vb₁, st8) => match applyM kE ka ℓ fuel w₂ x st8 with
                 | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                 | .ok (vb₂, st9) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st9
             else (false, st7)) = (b, s') → StoreInv E ℓ s' := by
          intro vd₂ s0 hs0 hm0
          cases hc : convM kE ka ℓ fuel vctx q1.1 vd₂ s0 with | mk bOk s7 =>
            rw [hc] at hm0; dsimp only at hm0
            have hs7 := ih.conv_inv hs0 hc
            cases bOk with
            | false => cases hm0; exact hs7
            | true =>
              simp only [↓reduceIte] at hm0
              cases hb1 : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) s7 with
              | error _ => rw [hb1] at hm0; cases hm0; exact hs7
              | «ok» qb1 =>
                rw [hb1] at hm0; dsimp only at hm0
                have hs8 := ih.eval_inv hs7 hb1
                cases hb2 : applyM kE ka ℓ fuel w₂ (.neutral (.var vctx.size) []) qb1.2 with
                | error _ => rw [hb2] at hm0; cases hm0; exact hs8
                | «ok» qb2 =>
                  rw [hb2] at hm0; dsimp only at hm0
                  exact ih.conv_inv (ih.apply_inv hs8 hb2) hm0
        cases vq3 with
        | pi d₂ ρ₂ _ =>
          dsimp only at hm
          cases h4 : evalM kE ka ℓ fuel d₂ ρ₂ sq3 with
          | error _ => rw [h4] at hm; cases hm; exact hs6
          | «ok» q4 =>
            rw [h4] at hm; dsimp only at hm
            exact hdom q4.1 q4.2 (ih.eval_inv hs6 h4) hm
        | lamType vd₂ _ _ =>
          dsimp only at hm
          exact hdom vd₂ sq3 hs6 hm
        | _ => cases hm; exact hs6
private theorem conv_step_pair_body_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx' : VCtx) (f₁ f₂ : StoreM Val) (b : Bool) (s0 s' : Store)
    (hs0 : StoreInv E ℓ s0) (hf₁ : StorePres (StoreInv E ℓ) f₁) (hf₂ : StorePres (StoreInv E ℓ) f₂)
    (hm : (match f₁ s0 with
      | .error hf => (false, { s0 with hitFuel := s0.hitFuel || hf })
      | .ok (vb₁, s1) => match f₂ s1 with
        | .error hf => (false, { s1 with hitFuel := s1.hitFuel || hf })
        | .ok (vb₂, s2) => convM kE ka ℓ fuel vctx' vb₁ vb₂ s2) = (b, s')) :
    StoreInv E ℓ s' := by
  cases h1 : f₁ s0 with
  | error _ => rw [h1] at hm; cases hm; exact hs0
  | «ok» p1 =>
    rw [h1] at hm; dsimp only at hm
    have hs1 := hf₁.pres p1.1 s0 p1.2 hs0 h1
    cases h2 : f₂ p1.2 with
    | error _ => rw [h2] at hm; cases hm; exact hs1
    | «ok» p2 =>
      rw [h2] at hm; dsimp only at hm
      exact ih.conv_inv (hf₂.pres p2.1 p1.2 p2.2 hs1 h2) hm

private theorem conv_step_dom_body_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (vd₁ vd₂ : Val) (f₁ f₂ : StoreM Val) (b : Bool) (s0 s' : Store)
    (hs0 : StoreInv E ℓ s0) (hf₁ : StorePres (StoreInv E ℓ) f₁) (hf₂ : StorePres (StoreInv E ℓ) f₂)
    (hm : (let (domOk, s1) := convM kE ka ℓ fuel vctx vd₁ vd₂ s0
     if domOk then
       match f₁ s1 with
       | .error hf => (false, { s1 with hitFuel := s1.hitFuel || hf })
       | .ok (vb₁, s2) => match f₂ s2 with
         | .error hf => (false, { s2 with hitFuel := s2.hitFuel || hf })
         | .ok (vb₂, s3) => convM kE ka ℓ fuel (vctx.push vd₁) vb₁ vb₂ s3
     else (false, s1)) = (b, s')) : StoreInv E ℓ s' := by
  cases hc : convM kE ka ℓ fuel vctx vd₁ vd₂ s0 with | mk bOk s1 =>
    rw [hc] at hm; dsimp only at hm
    have hs1 := ih.conv_inv hs0 hc
    cases bOk with
    | false => cases hm; exact hs1
    | true => simp only [↓reduceIte] at hm; exact conv_step_pair_body_pres ih (vctx.push vd₁) f₁ f₂ b s1 s' hs1 hf₁ hf₂ hm

private theorem conv_step_unfold_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (val : KExpr) (fls : Array FLevel) (sp : List Val)
    (f : Val → Store → Bool × Store) (b : Bool) (s0 s' : Store) (hs0 : StoreInv E ℓ s0)
    (hf : ∀ w, ConvPres (StoreInv E ℓ) (f w))
    (hm : (match evalM kE ka ℓ fuel val (VEnv.mk fls []) s0 with
      | .error hf => (false, { s0 with hitFuel := s0.hitFuel || hf })
      | .ok (vb, s1) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp s1 with
        | .error hf => (false, { s1 with hitFuel := s1.hitFuel || hf })
        | .ok (w', s2) => f w' s2) = (b, s')) : StoreInv E ℓ s' := by
  cases h1 : evalM kE ka ℓ fuel val (VEnv.mk fls []) s0 with
  | error _ => rw [h1] at hm; cases hm; exact hs0
  | «ok» p1 =>
    rw [h1] at hm; dsimp only at hm
    have hs1 := ih.eval_inv hs0 h1
    cases h2 : foldrSpineMStore (applyM kE ka ℓ fuel) p1.1 sp p1.2 with
    | error _ => rw [h2] at hm; cases hm; exact hs1
    | «ok» p2 =>
      rw [h2] at hm; dsimp only at hm
      exact (hf p2.1).pres b p2.2 s' ((StorePres.foldrSpineMStore ih.apply_pres).pres p2.1 p1.2 p2.2 hs1 h2) hm

private theorem conv_step_wild_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (w₁ w₂ : Val) (b : Bool) (s2 s' : Store)
    (hs2 : StoreInv E ℓ s2)
    (hm : (let p := convSameHeadDefM kE ℓ vctx (convM kE ka ℓ fuel vctx) w₁ w₂ s2
     if p.1 then (true, p.2)
     else if probeAborted p.2 then (false, { p.2 with hitFuel := true })
     else
       match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
         (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ w₂ p.2 with
       | (some b, st3) => (b, st3)
       | (none, st3) =>
         if probeAborted st3 then (false, { st3 with hitFuel := true })
         else convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
           (whnfM kE ka ℓ fuel true vctx) (inferValM kE ka ℓ fuel vctx)
           (convM kE ka ℓ fuel vctx) w₁ w₂ st3) = (b, s')) :
    StoreInv E ℓ s' := by
  cases hsd : convSameHeadDefM kE ℓ vctx (convM kE ka ℓ fuel vctx) w₁ w₂ s2 with | mk sameDef st2b =>
    rw [hsd] at hm; dsimp only at hm
    have hs2b := (convSameHeadDefM_pres (ih.conv_pres vctx) w₁ w₂).pres sameDef s2 st2b hs2 hsd
    cases sameDef with
    | true => simp only [↓reduceIte] at hm; cases hm; exact hs2b
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · cases hm; exact hs2b
      cases hpi : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
          (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ w₂ st2b with | mk rOk s3 =>
        rw [hpi] at hm
        have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx)
          w₁ w₂ rOk st2b s3 hs2b hpi
        cases rOk with
        | some _ => cases hm; exact hs3
        | none =>
          dsimp only at hm
          split at hm
          · cases hm; exact hs3
          exact (convWildcardM_pres ih.eval_pres ih.apply_pres (ih.whnf_pres true vctx)
            (ih.inferVal_pres vctx) (ih.conv_pres vctx) w₁ w₂).pres b s3 s' hs3 hm

private theorem conv_step_eta_left_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (d₁ b₁ : KExpr) (ρ₁ : VEnv) (w₂ : Val)
    (b : Bool) (s2 s' : Store) (hs2 : StoreInv E ℓ s2)
    (hm : (match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
       (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) (.lam d₁ ρ₁ b₁) w₂ s2 with
     | (some b, st3) => (b, st3)
     | (none, st3) =>
       if probeAborted st3 then (false, { st3 with hitFuel := true })
       else match getDefInfo kE w₂ with
       | some (_, fls₂, val₂, _, sp₂) =>
         match evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vb, st4) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₂ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (w₂', st5) => convM kE ka ℓ fuel vctx (.lam d₁ ρ₁ b₁) w₂' st5
       | none =>
         match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vd₁, st4) => match inferValM kE ka ℓ fuel vctx w₂ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (t₂, st5) => match whnfM kE ka ℓ fuel true vctx t₂ st5 with
             | .ok (.pi d₂ ρ₂ _, st6) =>
               match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
               | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
               | .ok (vd₂, st7) =>
                 let (domOk, st8) := convM kE ka ℓ fuel vctx vd₁ vd₂ st7
                 if domOk then
                   let x := Val.neutral (.var vctx.size) []
                   let vctx' := vctx.push vd₁
                   match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                   | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                   | .ok (vb₁, st9) => match applyM kE ka ℓ fuel w₂ x st9 with
                     | .error hf => (false, { st9 with hitFuel := st9.hitFuel || hf })
                     | .ok (vb₂, st10) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st10
                 else (false, st8)
             | .ok (.lamType vd₂ _ _, st6) =>
               let (domOk, st7) := convM kE ka ℓ fuel vctx vd₁ vd₂ st6
               if domOk then
                 let x := Val.neutral (.var vctx.size) []
                 let vctx' := vctx.push vd₁
                 match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
                 | .error hf => (false, { st7 with hitFuel := st7.hitFuel || hf })
                 | .ok (vb₁, st8) => match applyM kE ka ℓ fuel w₂ x st8 with
                   | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                   | .ok (vb₂, st9) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st9
               else (false, st7)
             | .ok (_, st6) => (false, st6)
             | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })) = (b, s')) :
    StoreInv E ℓ s' := by
  cases hpi : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
      (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) (.lam d₁ ρ₁ b₁) w₂ s2 with | mk rOk s3 =>
    rw [hpi] at hm
    have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx)
      (.lam d₁ ρ₁ b₁) w₂ rOk s2 s3 hs2 hpi
    cases rOk with
    | some _ => cases hm; exact hs3
    | none =>
      dsimp only at hm
      split at hm
      · cases hm; exact hs3
      cases hdef : getDefInfo kE w₂ with
      | some info =>
        rcases info with ⟨_, fls₂, val₂, _, sp₂⟩
        rw [hdef] at hm; dsimp only at hm
        exact conv_step_unfold_pres ih val₂ fls₂ sp₂ (fun w₂' => convM kE ka ℓ fuel vctx (.lam d₁ ρ₁ b₁) w₂') b s3 s' hs3
          (fun w₂' => ih.conv_pres vctx (.lam d₁ ρ₁ b₁) w₂') hm
      | none =>
        rw [hdef] at hm; dsimp only at hm
        exact conv_step_eta_left_body_pres ih vctx d₁ b₁ ρ₁ w₂ b s3 s' hs3 hm

private theorem conv_step_eta_right_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (w₁ : Val) (d₂ b₂ : KExpr) (ρ₂ : VEnv)
    (b : Bool) (s2 s' : Store) (hs2 : StoreInv E ℓ s2)
    (hm : (match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
       (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ (.lam d₂ ρ₂ b₂) s2 with
     | (some b, st3) => (b, st3)
     | (none, st3) =>
       if probeAborted st3 then (false, { st3 with hitFuel := true })
       else match getDefInfo kE w₁ with
       | some (_, fls₁, val₁, _, sp₁) =>
         match evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vb, st4) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₁ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (w₁', st5) => convM kE ka ℓ fuel vctx w₁' (.lam d₂ ρ₂ b₂) st5
       | none => convM kE ka ℓ fuel vctx (.lam d₂ ρ₂ b₂) w₁ st3) = (b, s')) :
    StoreInv E ℓ s' := by
  cases hpi : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
      (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ (.lam d₂ ρ₂ b₂) s2 with | mk rOk s3 =>
    rw [hpi] at hm
    have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx)
      w₁ (.lam d₂ ρ₂ b₂) rOk s2 s3 hs2 hpi
    cases rOk with
    | some _ => cases hm; exact hs3
    | none =>
      dsimp only at hm
      split at hm
      · cases hm; exact hs3
      cases hdef : getDefInfo kE w₁ with
      | some info =>
        rcases info with ⟨_, fls₁, val₁, _, sp₁⟩
        rw [hdef] at hm; dsimp only at hm
        exact conv_step_unfold_pres ih val₁ fls₁ sp₁ (fun w₁' => convM kE ka ℓ fuel vctx w₁' (.lam d₂ ρ₂ b₂)) b s3 s' hs3
          (fun w₁' => ih.conv_pres vctx w₁' (.lam d₂ ρ₂ b₂)) hm
      | none => rw [hdef] at hm; dsimp only at hm; exact ih.conv_inv hs3 hm

private theorem conv_step_pair_eval_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (d₁ d₂ : KExpr) (ρ₁ ρ₂ : VEnv)
    (f₁ f₂ : StoreM Val) (b : Bool) (s2 s' : Store) (hs2 : StoreInv E ℓ s2)
    (hf₁ : StorePres (StoreInv E ℓ) f₁) (hf₂ : StorePres (StoreInv E ℓ) f₂)
    (hm : (match evalM kE ka ℓ fuel d₁ ρ₁ s2 with
      | .error hf => (false, { s2 with hitFuel := s2.hitFuel || hf })
      | .ok (vd₁, st3) => match evalM kE ka ℓ fuel d₂ ρ₂ st3 with
        | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
        | .ok (vd₂, st4) =>
          let (domOk, st5) := convM kE ka ℓ fuel vctx vd₁ vd₂ st4
          if domOk then
            match f₁ st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₁, st6) => match f₂ st6 with
              | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
              | .ok (vb₂, st7) => convM kE ka ℓ fuel (vctx.push vd₁) vb₁ vb₂ st7
          else (false, st5)) = (b, s')) : StoreInv E ℓ s' := by
  cases h1 : evalM kE ka ℓ fuel d₁ ρ₁ s2 with
  | error _ => rw [h1] at hm; cases hm; exact hs2
  | «ok» q1 =>
    rw [h1] at hm; dsimp only at hm
    have hs3 := ih.eval_inv hs2 h1
    cases h2 : evalM kE ka ℓ fuel d₂ ρ₂ q1.2 with
    | error _ => rw [h2] at hm; cases hm; exact hs3
    | «ok» q2 =>
      rw [h2] at hm; dsimp only at hm
      exact conv_step_dom_body_pres ih vctx q1.1 q2.1 f₁ f₂ b q2.2 s' (ih.eval_inv hs3 h2) hf₁ hf₂ hm

private theorem conv_step_proofIrrel_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {w₁ w₂ : Val} {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size}
    {s0 sA : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hr₁ : Val.Rep E Γ w₁ r₁) (hr₂ : Val.Rep E Γ w₂ r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hs0 : StoreInv E ℓ s0)
    (h : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx) (whnfM kE ka ℓ fuel true vctx)
      (convM kE ka ℓ fuel vctx) w₁ w₂ s0 = (some true, sA)) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  unfold convProofIrrelM at h
  split at h
  · cases h
  cases hi₁ : inferValM kE ka ℓ fuel vctx w₁ s0 with
  | error _ => rw [hi₁] at h; cases h
  | «ok» q1 =>
    rw [hi₁] at h; dsimp only at h
    obtain ⟨t₁, stA⟩ := q1
    have hsA := ih.inferVal_inv hs0 hi₁
    cases hi₁s : inferValM kE ka ℓ fuel vctx t₁ stA with
    | error _ => rw [hi₁s] at h; cases h
    | «ok» q2 =>
      rw [hi₁s] at h; dsimp only at h
      obtain ⟨s₁, stB⟩ := q2
      have hsB := ih.inferVal_inv hsA hi₁s
      cases hws : whnfM kE ka ℓ fuel true vctx s₁ stB with
      | error _ => rw [hws] at h; cases h
      | «ok» q3 =>
        rw [hws] at h; dsimp only at h
        obtain ⟨ws, stC⟩ := q3
        have hsC := ih.whnf_inv hsB hws
        cases ws with
        | sort u₁ =>
          by_cases huz : kLevelEq ℓ u₁ .zero = true
          · simp only [huz, ↓reduceIte] at h
            cases hi₂ : inferValM kE ka ℓ fuel vctx w₂ stC with
            | error _ => rw [hi₂] at h; cases h
            | «ok» q4 =>
              rw [hi₂] at h; dsimp only at h
              obtain ⟨t₂, stD⟩ := q4
              have hsD := ih.inferVal_inv hsC hi₂
              cases hc : convM kE ka ℓ fuel vctx t₁ t₂ stD with
              | mk eqOk st5 =>
                rw [hc] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hs0 hΓ hctx hr₁ ⟨T₁, ht₁'⟩ hi₁
                obtain ⟨S₁, hs₁_rep, hT₁'_S₁⟩ := ih.inferVal hsA hΓ hctx ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hi₁s
                obtain ⟨rS₁, hrS₁, hdefS₁⟩ := ih.whnf hsB hΓ hctx hs₁_rep ⟨_, hT₁'_S₁.regular.choose_spec⟩ hws
                cases hrS₁ with | @sort _ ru₁ hu₁ =>
                have hu0 : (⟦ru₁⟧ : Level ℓ) = Level.zero := kLevelEq_sound huz hu₁ .zero
                have ⟨_, hS₁_sort⟩ := hT₁'_S₁.regular
                have hS₁_eq := hdefS₁ _ hS₁_sort
                rw [hu0] at hS₁_eq
                have hT₁'_prop : E[Γ] ⊢ T₁' : .prop := (TypeEq.ofDefEq hS₁_eq).conv hT₁'_S₁
                obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hsC hΓ hctx hr₂ ⟨T₂, ht₂'⟩ hi₂
                have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                have hT₁₂ := ih.conv hsD hΓ hctx ht₁'_rep ht₂'_rep hT₁'_prop hT₂'_sort hc
                have hr₂_T₁' : E[Γ] ⊢ r₂ : T₁' := (TypeEq.ofDefEq hT₁₂.symm).conv hr₂_T₂'
                exact Defeq.retype hE hΓ (Defeq.proofIrrel hT₁'_prop hr₁_T₁' hr₂_T₁') ht₁'
          · simp only [Bool.not_eq_true] at huz; simp [huz] at h
        | _ => simp at h

private theorem conv_step_pi_comb_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {T₁ : Expr ζ ℓ vctx.size}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    {D₁ D₂ : Expr ζ ℓ vctx.size} {B₁ B₂ : Expr ζ ℓ (vctx.size + 1)}
    {vd₁ vd₂ : Val} {rD₁ rD₂ : Expr ζ ℓ vctx.size} {u₁ v₁ : Level ℓ}
    (hD₁ : E[Γ] ⊢ D₁ : .sort u₁)
    (hT₁ : E[Γ] ⊢ T₁ ≡ .sort (u₁.imax v₁) typ)
    (hrD₁ : Val.Rep E Γ vd₁ rD₁) (heD₁ : E[Γ] ⊢ D₁ ≡ rD₁ : .sort u₁)
    (hrD₂ : Val.Rep E Γ vd₂ rD₂) {u₂ v₂ : Level ℓ}
    (heD₂ : E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂)
    {sD sD' sB sB' : Store}
    (hsD : StoreInv E ℓ sD)
    (hconvD : convM kE ka ℓ fuel vctx vd₁ vd₂ sD = (true, sD'))
    {vb₁ vb₂ : Val}
    (hb₁_ev : E[Γ.snoc D₁] ⊢ ok → VCtxRep E (Γ.snoc D₁) (vctx.push vd₁) →
      ∃ rB₁, Val.Rep E (Γ.snoc D₁) vb₁ rB₁ ∧ E[Γ.snoc D₁] ⊢ B₁ ≡ rB₁ : .sort v₁)
    (hb₂_ev : E[Γ.snoc D₁] ⊢ ok → VCtxRep E (Γ.snoc D₁) (vctx.push vd₁) →
      E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁ →
      ∃ rB₂, Val.Rep E (Γ.snoc D₁) vb₂ rB₂ ∧ E[Γ.snoc D₁] ⊢ B₂ ≡ rB₂ : .sort v₂)
    (hsB : StoreInv E ℓ sB)
    (hconvB : convM kE ka ℓ fuel (vctx.push vd₁) vb₁ vb₂ sB = (true, sB')) :
    E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ : T₁ := by
  have hD12' := ih.conv hsD hΓ hctx hrD₁ hrD₂ heD₁.right heD₂.right hconvD
  have hD12 : E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁ :=
    heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
  have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
  have hctx' : VCtxRep E (Γ.snoc D₁) (vctx.push vd₁) := hctx.push_conv hrD₁ (.ofDefEq heD₁)
  obtain ⟨rB₁, hrB₁, heB₁⟩ := hb₁_ev hΓ' hctx'
  obtain ⟨rB₂, hrB₂, heB₂⟩ := hb₂_ev hΓ' hctx' hD12
  have hB12' := ih.conv hsB hΓ' hctx' hrB₁ hrB₂ heB₁.right heB₂.right hconvB
  have hB12 : E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort v₁ :=
    heB₁.trans (hB12'.trans (Defeq.retype hE hΓ' heB₂.symm hB12'.right))
  exact hT₁.symm.conv (.forallEDF hD12 hB12 (Defeq.snocConv hD12 hB12))

private theorem conv_step_eta_left_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {d₁ b₁ : KExpr} {ρ₁ : VEnv} {w₂ : Val}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.lam d₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ w₂ r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (h : (match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
       (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) (.lam d₁ ρ₁ b₁) w₂ st2 with
     | (some b, st3) => (b, st3)
     | (none, st3) =>
       if probeAborted st3 then (false, { st3 with hitFuel := true })
       else
       match getDefInfo kE w₂ with
       | some (_, fls₂, val₂, _, sp₂) =>
         match evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vb, st4) =>
           match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₂ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (w₂', st5) => convM kE ka ℓ fuel vctx (.lam d₁ ρ₁ b₁) w₂' st5
       | none =>
         match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vd₁, st4) =>
           match inferValM kE ka ℓ fuel vctx w₂ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (t₂, st5) =>
             match whnfM kE ka ℓ fuel true vctx t₂ st5 with
             | .ok (.pi d₂ ρ₂ _, st6) =>
               match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
               | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
               | .ok (vd₂, st7) =>
                 let (domOk, st8) := convM kE ka ℓ fuel vctx vd₁ vd₂ st7
                 if domOk then
                   let x := Val.neutral (.var vctx.size) []
                   let vctx' := vctx.push vd₁
                   match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                   | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                   | .ok (vb₁, st9) =>
                     match applyM kE ka ℓ fuel w₂ x st9 with
                     | .error hf => (false, { st9 with hitFuel := st9.hitFuel || hf })
                     | .ok (vb₂, st10) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st10
                 else (false, st8)
             | .ok (.lamType vd₂ _ _, st6) =>
               let (domOk, st7) := convM kE ka ℓ fuel vctx vd₁ vd₂ st6
               if domOk then
                 let x := Val.neutral (.var vctx.size) []
                 let vctx' := vctx.push vd₁
                 match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
                 | .error hf => (false, { st7 with hitFuel := st7.hitFuel || hf })
                 | .ok (vb₁, st8) =>
                   match applyM kE ka ℓ fuel w₂ x st8 with
                   | .error hf => (false, { st8 with hitFuel := st8.hitFuel || hf })
                   | .ok (vb₂, st9) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st9
               else (false, st7)
             | .ok (_, st6) => (false, st6)
             | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hpi_c : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
      (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) (.lam d₁ ρ₁ b₁) w₂ st2 with
  | mk rOk st3 =>
    rw [hpi_c] at h
    have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx) _ _ rOk st2 st3 hs2 hpi_c
    cases rOk with
    | some bOk =>
      cases bOk with
      | true => exact conv_step_proofIrrel_sound hE ih hΓ hctx hr₁ hr₂ ht₁' ht₂' hs2 hpi_c
      | false => cases h
    | none =>
      dsimp only at h
      split at h
      · cases h
      cases hdef₂_info : getDefInfo kE w₂ with
      | some info₂ =>
        rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
        rw [hdef₂_info] at h; dsimp only at h
        cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
        | error _ => rw [hev] at h; cases h
        | «ok» q1 =>
          rw [hev] at h; dsimp only at h
          cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
          | error _ => rw [hfold] at h; cases h
          | «ok» q2 =>
            rw [hfold] at h; dsimp only at h
            obtain ⟨hs5, r₂', hr₂', he₂'⟩ :=
              getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₂ ht₂' hdef₂_info hev hfold
            have hc := ih.conv hs5 hΓ hctx hr₁ hr₂' ht₁' he₂'.right h
            exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
      | none =>
        rw [hdef₂_info] at h; dsimp only at h
        cases hr₁ with | @lam _ _ _ _ _ ls₁ σ₁ d₁' _ hρ₁ hd₁ hb₁ =>
        let D₁ : Expr ζ ℓ vctx.size := (d₁'.instL fun j => ⟦ls₁ j⟧).subst σ₁
        cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st3 with
        | error _ => rw [hevd₁] at h; cases h
        | «ok» q1 =>
          rw [hevd₁] at h; dsimp only at h
          obtain ⟨vd₁, st4⟩ := q1
          have hs4 := ih.eval_inv hs3 hevd₁
          cases hit₂ : inferValM kE ka ℓ fuel vctx w₂ st4 with
          | error _ => rw [hit₂] at h; cases h
          | «ok» q2 =>
            rw [hit₂] at h; dsimp only at h
            obtain ⟨t₂, st5⟩ := q2
            have hs5 := ih.inferVal_inv hs4 hit₂
            have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
            have ⟨_, hπ₁⟩ := hT₁.right
            have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
            obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs3 hΓ hd₁ hρ₁ hevd₁
            have heD₁ := hdefD₁ _ hD₁
            obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hs4 hΓ hctx hr₂ ⟨T₂, ht₂'⟩ hit₂
            cases hwt₂ : whnfM kE ka ℓ fuel true vctx t₂ st5 with
            | error _ => rw [hwt₂] at h; cases h
            | «ok» q3 =>
              rw [hwt₂] at h; dsimp only at h
              obtain ⟨wt₂, st6⟩ := q3
              have hs6 := ih.whnf_inv hs5 hwt₂
              obtain ⟨rT₂, hrT₂, hdefT₂⟩ := ih.whnf hs5 hΓ hctx ht₂'_rep ⟨_, hr₂_T₂'.regular.choose_spec⟩ hwt₂
              have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
              have hr₂_rT₂ : E[Γ] ⊢ r₂ : rT₂ :=
                (TypeEq.ofDefEq (hdefT₂ _ hT₂'_sort)).conv hr₂_T₂'
              have hdom₂_ex : ∃ (D₂ : Expr ζ ℓ vctx.size) (B₂ : Expr ζ ℓ (vctx.size + 1)) (vd₂ : Val) (rD₂ : Expr ζ ℓ vctx.size)
                  (u₂ v₂ : Level ℓ) (sA sB sC sD : Store),
                  rT₂ = .forallE D₂ B₂ ∧ E[Γ] ⊢ D₂ : .sort u₂ ∧ E[Γ.snoc D₂] ⊢ B₂ : .sort v₂ ∧
                  Val.Rep E Γ vd₂ rD₂ ∧ E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂ ∧
                  StoreInv E ℓ sA ∧ StoreInv E ℓ sB ∧ StoreInv E ℓ sC ∧ StoreInv E ℓ sD ∧
                  convM kE ka ℓ fuel vctx vd₁ vd₂ sA = (true, sB) ∧
                  ∃ vb₁ vb₂,
                    evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) sB = .ok (vb₁, sC) ∧
                    applyM kE ka ℓ fuel w₂ (.neutral (.var vctx.size) []) sC = .ok (vb₂, sD) ∧
                    convM kE ka ℓ fuel (vctx.push vd₁) vb₁ vb₂ sD = (true, s') := by
                cases wt₂ with
                | pi d₂ ρ₂ b₂ =>
                  dsimp only at h
                  cases hrT₂ with | pi hρ₂ hd₂ hb₂ =>
                  cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st6 with
                  | error _ => rw [hevd₂] at h; cases h
                  | «ok» q4 =>
                    rw [hevd₂] at h; dsimp only at h
                    obtain ⟨vd₂, st7⟩ := q4
                    have hs7 := ih.eval_inv hs6 hevd₂
                    cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st7 with
                    | mk domOk st8 =>
                      rw [hcd] at h; dsimp only at h
                      have hs8 := ih.conv_inv hs7 hcd
                      cases domOk with
                      | false => simp at h
                      | true =>
                        simp only [↓reduceIte] at h
                        cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st8 with
                        | error _ => rw [hevb₁] at h; cases h
                        | «ok» q5 =>
                          rw [hevb₁] at h; dsimp only at h
                          obtain ⟨vb₁, st9⟩ := q5
                          have hs9 := ih.eval_inv hs8 hevb₁
                          cases happ₂ : applyM kE ka ℓ fuel w₂ (.neutral (.var vctx.size) []) st9 with
                          | error _ => rw [happ₂] at h; cases h
                          | «ok» q6 =>
                            rw [happ₂] at h; dsimp only at h
                            obtain ⟨vb₂, st10⟩ := q6
                            have hs10 := ih.apply_inv hs9 happ₂
                            have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                            have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                            obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs6 hΓ hd₂ hρ₂ hevd₂
                            exact ⟨_, _, vd₂, rD₂, u₂, v₂, st7, st8, st9, st10,
                              rfl, hD₂, hB₂, hrD₂, hdefD₂ _ hD₂, hs7, hs8, hs9, hs10,
                              hcd, vb₁, vb₂, hevb₁, happ₂, h⟩
                | lamType vd₂ ρ₂ b₂ =>
                  dsimp only at h
                  cases hrT₂ with | lamType hdom₂ _ _ _ =>
                  cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st6 with
                  | mk domOk st7 =>
                    rw [hcd] at h; dsimp only at h
                    have hs7 := ih.conv_inv hs6 hcd
                    cases domOk with
                    | false => simp at h
                    | true =>
                      simp only [↓reduceIte] at h
                      cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st7 with
                      | error _ => rw [hevb₁] at h; cases h
                      | «ok» q5 =>
                        rw [hevb₁] at h; dsimp only at h
                        obtain ⟨vb₁, st8⟩ := q5
                        have hs8 := ih.eval_inv hs7 hevb₁
                        cases happ₂ : applyM kE ka ℓ fuel w₂ (.neutral (.var vctx.size) []) st8 with
                        | error _ => rw [happ₂] at h; cases h
                        | «ok» q6 =>
                          rw [happ₂] at h; dsimp only at h
                          obtain ⟨vb₂, st9⟩ := q6
                          have hs9 := ih.apply_inv hs8 happ₂
                          have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                          have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                          exact ⟨_, _, vd₂, _, u₂, v₂, st6, st7, st8, st9,
                            rfl, hD₂, hB₂, hdom₂, hD₂, hs6, hs7, hs8, hs9,
                            hcd, vb₁, vb₂, hevb₁, happ₂, h⟩
                | _ => simp at h
              obtain ⟨D₂, B₂, vd₂, rD₂, u₂, v₂, sA, sB, sC, sD, hrT₂_eq, hD₂, hB₂, hrD₂, heD₂,
                hsA, hsB, hsC, hsD, hcd, vb₁, vb₂, hevb₁, happ₂, hcb⟩ := hdom₂_ex
              subst hrT₂_eq
              have hD12' := ih.conv hsA hΓ hctx hrD₁ hrD₂ heD₁.right heD₂.right hcd
              have hD12 : E[Γ] ⊢ _ ≡ D₂ : .sort u₁ :=
                heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
              have hB₂' : E[Γ.snoc _] ⊢ B₂ : .sort v₂ := Defeq.snocConv hD12.symm hB₂
              have hπ_conv : E[Γ] ⊢ .forallE D₂ B₂ ≡ .forallE _ B₂ : .sort (u₁.imax v₂) :=
                .forallEDF hD12.symm hB₂ hB₂'
              have hr₂_pi1 : E[Γ] ⊢ r₂ : .forallE D₁ B₂ := (TypeEq.ofDefEq hπ_conv).conv hr₂_rT₂
              have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
              have hctx' : VCtxRep E (Γ.snoc D₁) (vctx.push vd₁) := hctx.push_conv hrD₁ (.ofDefEq heD₁)
              have hr₂_wk : E[Γ.snoc D₁] ⊢ r₂.wk : .forallE D₁.wk (B₂.wkFrom vctx.size) := by
                simpa [Expr.wk] using hr₂_pi1.wk D₁
              have heta : E[Γ] ⊢ .lam D₁ (.app r₂.wk (.var (Fin.last vctx.size))) ≡ r₂ : .forallE D₁ B₂ :=
                Defeq.eta hD₁ hB₂' (hD₁.wk D₁) hr₂_wk hr₂_pi1
              have hvar : E[Γ.snoc D₁] ⊢ .var (Fin.last vctx.size) : D₁.wk := by
                simpa [Ctx.get_last] using hΓ'.var (Fin.last vctx.size)
              have happ_ty : E[Γ.snoc D₁] ⊢ .app r₂.wk (.var (Fin.last vctx.size)) : B₂ := by
                have hB₂_wk : E[(Γ.snoc D₁).snoc D₁.wk] ⊢ B₂.wkFrom vctx.size : .sort v₂ := by
                  have ⟨_, hπw⟩ := hr₂_wk.regular
                  have ⟨_, ⟨v₂', h⟩⟩ := hπw.forallE_inv
                  have hsub := h.inst_congr hvar
                  rw [expr_wkFrom_inst_last] at hsub
                  have hv : v₂' = v₂ := (Defeq.uniqTy hE hΓ' hsub hB₂').sort_inj hE hΓ'
                  subst hv; exact h
                have hinst_eq : (B₂.wkFrom vctx.size).inst (.var (Fin.last vctx.size)) = B₂ := expr_wkFrom_inst_last B₂
                have hres := Defeq.appDF (hD₁.wk _) hB₂_wk hr₂_wk hvar (hB₂_wk.inst_congr hvar)
                rwa [hinst_eq] at hres
              have hρ₁' := EnvRep.push_fresh D₁ hρ₁
              have hx : Val.Rep E (Γ.snoc D₁) (.neutral (.var vctx.size) []) (.var (Fin.last vctx.size)) :=
                .neutral (sp' := []) (.var (Nat.lt_succ_self vctx.size)) rfl (fun _ hi => absurd hi (by simp))
              obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hsB hΓ' hb₁ hρ₁' hevb₁
              obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.apply hsC hΓ' (hr₂.wk D₁) hx happ₂
              have heb₁ := hdefb₁ B₁ hbody₁
              have heb₂ := hdefb₂ B₂ happ_ty
              have hcb' := ih.conv hsD hΓ' hctx' hrb₁ hrb₂ heb₁.right heb₂.right hcb
              have hb12 : E[Γ.snoc D₁] ⊢ _ ≡ .app r₂.wk (.var (Fin.last vctx.size)) : B₁ :=
                heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
              have hlam := Defeq.lamDF hD₁ hB₁ hB₁ hb12 hb12
              exact hT₁.symm.conv (hlam.trans (Defeq.retype hE hΓ heta hlam.right))

private theorem conv_step_headEq_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {w₁ w₂ : Val} {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size}
    {st3 st4 : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs3 : StoreInv E ℓ st3)
    (hr₁ : Val.Rep E Γ w₁ r₁) (hr₂ : Val.Rep E Γ w₂ r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hhdEq : convHeadEqM ℓ (convM kE ka ℓ fuel vctx) w₁ w₂ st3 = (true, st4)) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  obtain ⟨vh₁, vsp₁, rfl⟩ : ∃ vh₁ vsp₁, w₁ = .neutral vh₁ vsp₁ := by
    cases w₁ <;> first | exact ⟨_, _, rfl⟩ | simp [convHeadEqM] at hhdEq
  obtain ⟨vh₂, vsp₂, rfl⟩ : ∃ vh₂ vsp₂, w₂ = .neutral vh₂ vsp₂ := by
    cases w₂ <;> first | exact ⟨_, _, rfl⟩ | simp [convHeadEqM] at hhdEq
  unfold convHeadEqM at hhdEq; dsimp only at hhdEq
  cases hmatchDef : convHeadOnlyM ℓ (convM kE ka ℓ fuel vctx) vh₁ vh₂ st3 with
  | mk hRes stMid =>
  rw [hmatchDef] at hhdEq; dsimp only at hhdEq
  cases hRes with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, false_and] at hhdEq
  | true =>
    simp only [↓reduceIte] at hhdEq
    have hsMid : StoreInv E ℓ stMid :=
      (convHeadEqM_pres (ih.conv_pres vctx) _ _).pres _ _ _ hs3
        (show convHeadEqM ℓ (convM kE ka ℓ fuel vctx) (.neutral vh₁ []) (.neutral vh₂ []) st3 = (true, stMid) by
          unfold convHeadEqM; dsimp only; rw [hmatchDef]; rfl)
    obtain ⟨_, hspLen, hspConv⟩ :=
      all2ListStore_eq_true hsMid (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hhdEq
    unfold convHeadOnlyM at hmatchDef
    cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
    cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
    refine applySpine_congr hE hΓ (by omega) (fun {Th₁ Th₂} hht₁ hht₂ => ?_)
      (fun i hi₁ hi₂ {_ _} h₁t h₂t => by
        obtain ⟨sa, _, hsa, _, hci⟩ := hspConv i (by omega) (by omega)
        exact ih.conv hsa hΓ hctx (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t hci)
      ht₁' ht₂'
    cases hhd₁ with
    | var hlt₁ =>
      cases hhd₂ with
      | var hlt₂ =>
        simp only [Prod.mk.injEq, beq_iff_eq] at hmatchDef
        obtain ⟨rfl, _⟩ := hmatchDef; exact hht₁
      | _ => simp at hmatchDef
    | const hlu₁ hls₁ hdls₁ =>
      cases hhd₂ with
      | const hlu₂ hls₂ hdls₂ =>
        simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
        obtain ⟨⟨rfl, hlvEq⟩, _⟩ := hmatchDef
        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
        cases hpair
        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
        rw [hlv] at hht₁ ⊢; exact hht₁
      | _ => simp at hmatchDef
    | head hkh₁ =>
      cases hhd₂ with
      | head hkh₂ =>
        simp only [Prod.mk.injEq] at hmatchDef
        have hHeq := KHead.levelEq_sound (fun h hr₁ hr₂ => kLevelEq_sound h hr₁ hr₂)
          hmatchDef.1 hkh₁ hkh₂
        rw [← hHeq]; exact hht₁
      | _ => simp at hmatchDef
    | @structProj _ _ _ _ η₁ hs₁ _ _ hst₁ hf₁ _ _ _ _ _ _ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hdmaj₁ =>
      cases hhd₂ with
      | structProj hs₂ _ hst₂ hf₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hdmaj₂ =>
        dsimp only at hmatchDef
        split at hmatchDef
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlvEq⟩ := hc
          have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
          cases hpair
          obtain rfl := hst₁.ctor_unique ‹Fin _›
          have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
          cases hb1 : all2ArrStore (convM kE ka ℓ fuel vctx) _ _ st3 with
          | mk b1 s1 =>
            rw [hb1] at hmatchDef; dsimp only at hmatchDef
            cases b1 with | false => simp at hmatchDef | true =>
            simp only [↓reduceIte] at hmatchDef
            obtain ⟨hs1', _, hpsConv⟩ :=
              all2ArrStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb1
            rw [hlv] at hht₁ ⊢
            rw [hst₁.projTerm_eq_recr] at hht₁
            rw [hst₂.projTerm_eq_recr] at hht₂
            have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
            have ⟨_, _, _, _, _, _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
            have hps' := fun p => (hps₁' p).trans (by
              obtain ⟨sa, _, hsa, _, hcp⟩ := hpsConv p.val (by omega) (by omega)
              exact ih.conv hsa hΓ hctx (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right hcp)
            have hind : is₁' = hst₁.indices := funext hst₁.no_indices.elim
            rw [Inductive.sortType_inl, hind] at hmaj₁'
            have hmaj' := hmaj₁'.trans (ih.conv hs1' hΓ hctx hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef)
            have hleft := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps₁' hmaj₁'
            have hright := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps' hmaj'
            rw [← hst₁.projTerm_eq_recr] at hht₁
            exact Defeq.retype hE hΓ (hleft.symm.trans hright) hht₁
        · simp at hmatchDef
      | @proj _ _ _ _ η₂ _ hs₂ c₂ hi₂ ls₂ v₂ ps₂ _ fieldIdx₂ _ _ hluU₂ hlu₂ hfi₂ hOK₂ hdmaj₂ =>
        cases fieldIdx₂ with
        | inr _ =>
          simp only [Sum.map_inr] at hfi₂; subst hfi₂; simp at hmatchDef
        | inl f₂ =>
          simp only [Sum.map_inl] at hfi₂; subst hfi₂
          dsimp only at hmatchDef
          split at hmatchDef
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, rfl⟩, hfeq⟩ := hc
            cases Option.some.inj (hlu₂.symm.trans hlu₁)
            obtain rfl := hst₁.ctor_unique c₂
            have hfEq' : (⟨_, hf₁⟩ : Fin _) = f₂ := Fin.ext hfeq
            subst hfEq'
            have hB := hE.inductiveWF η₁
            rw [hst₁.projTerm_eq_recr] at hht₁
            have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
            have ⟨ps₂', _, _, is₂', maj₂', _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
            have hind₁ : is₁' = hst₁.indices := funext hst₁.no_indices.elim
            have hind₂ : is₂' = hi₂.elim := funext hi₂.elim
            rw [Inductive.sortType_inl, hind₁] at hmaj₁'
            rw [Inductive.sortType_inl, hind₂] at hmaj₂'
            have hmajConv := ih.conv hs3 hΓ hctx hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef
            have htyEq : E[Γ] ⊢ .ind η₁ _ (fun j => ⟦_⟧) ps₁' hst₁.indices ≡
                .ind η₁ _ ls₂ ps₂' hi₂.elim typ :=
              Defeq.uniqTy hE hΓ hmajConv.right hmaj₂'.right
            have htyDef : E[Γ] ⊢ .ind η₁ _ (fun j => ⟦_⟧) ps₁' hst₁.indices ≡
                .ind η₁ _ ls₂ ps₂' hi₂.elim : .sort (E.get η₁).block.level{fun j => ⟦_⟧} :=
              typeEq_sort_left hE hΓ htyEq (Defeq.indDF (fun p => (hps₁' p).left) hst₁.no_indices.elim)
            have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
            subst hlevEq
            have hps12 : ∀ p, E[Γ] ⊢ ps₁' p ≡ ps₂ p : (E.get η₁).block.paramType (fun j => ⟦_⟧) ps₁' p := fun p =>
              have hmid := Defeq.retype hE hΓ (hpsEq p).choose_spec (hps₁' p).left
              hmid.trans (Defeq.retype hE hΓ (hps₂' p) hmid.right)
            have hps2u : ∀ p, E[Γ] ⊢ ps₂ p : _ := fun p => hB.paramType_conv p hps₂'
            have hmaj₂Ty := (TypeEq.ofDefEq (Defeq.indDF (is₁ := hi₂.elim) (is₂ := hi₂.elim) hps₂' fun i => hi₂.elim i)).conv hmaj₂'.right
            have hisEq : (fun a : Fin _ => (hi₂.elim a : Expr ζ ℓ vctx.size)) = hst₁.no_indices.elim :=
              funext fun a => hi₂.elim a
            rw [hisEq] at hmaj₂Ty
            have hleft := hst₁.projTerm_congr hB ⟨_, hf₁⟩ hps₁' hmaj₁'
            have hright := hst₁.projTerm_congr hB ⟨_, hf₁⟩ hps12 (hmaj₁'.trans hmajConv)
            have hstCongr := hleft.symm.trans hright
            have hbridge := (hOK₂.defeq_structProj hst₁ ⟨_, hf₁⟩ hE hΓ hps2u hmaj₂Ty).symm
            rw [← hst₁.projTerm_eq_recr] at hht₁
            exact Defeq.retype hE hΓ (hstCongr.trans (Defeq.retype hE hΓ hbridge hstCongr.right)) hht₁
          · simp at hmatchDef
      | _ => simp at hmatchDef
    | natLit hlu₁ =>
      cases hhd₂ with
      | natLit hlu₂ =>
        simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
        obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatchDef
        cases Option.some.inj (hlu₁.symm.trans hlu₂)
        exact hht₁
      | _ => simp at hmatchDef
    | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
      cases hhd₂ with
      | strLit hN₂ hL₂ hC₂ hON₂ hOL₂ =>
        simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
        obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatchDef
        cases Option.some.inj (hN₁.symm.trans hN₂)
        cases Option.some.inj (hL₁.symm.trans hL₂)
        cases Option.some.inj (hC₁.symm.trans hC₂)
        cases Option.some.inj (hON₁.symm.trans hON₂)
        cases Option.some.inj (hOL₁.symm.trans hOL₂)
        exact hht₁
      | _ => simp at hmatchDef
    | @proj pu₁ p₁ s₁ ι₁ η₁ ηU₁ hs₁ c₁ hi₁ ls₁ v₁ ps₁ _ fieldIdx₁ _ _ hluU₁ hlu₁ hfi₁ hOK₁ hdmaj₁ =>
      cases hhd₂ with
      | @proj pu₂ p₂ s₂ ι₂ η₂ ηU₂ hs₂ c₂ hi₂ ls₂ v₂ ps₂ _ fieldIdx₂ _ _ hluU₂ hlu₂ hfi₂ hOK₂ hdmaj₂ =>
        dsimp only at hmatchDef
        split at hmatchDef
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hfiEq⟩ := hc
          cases Option.some.inj (hluU₁.symm.trans hluU₂)
          cases Option.some.inj (hlu₁.symm.trans hlu₂)
          obtain rfl := hOK₁.ctorUnique c₂
          have hfi' : Sum.map Fin.val Fin.val fieldIdx₁ = Sum.map Fin.val Fin.val fieldIdx₂ := by
            rw [← hfi₁, ← hfi₂]; exact hfiEq
          have hfieldEq : fieldIdx₁ = fieldIdx₂ := by
            cases fieldIdx₁ <;> cases fieldIdx₂ <;> simp [Fin.ext_iff] at hfi' ⊢ <;> exact hfi'
          subst hfieldEq
          exact canonicalProjTerm_coherent hE hΓ hOK₁ hOK₂ hht₁ hht₂
            (fun h₁ h₂ => ih.conv hs3 hΓ hctx hdmaj₁ hdmaj₂ h₁ h₂ hmatchDef)
        · simp at hmatchDef
      | @structProj p₂ s₂ f₂ ι₂ η₂ hs₂ _ c₂ hst₂ hf₂ _ _ _ _ _ _ hlu₂ _ _ _ _ hdmaj₂ =>
        cases fieldIdx₁ with
        | inr _ =>
          simp only [Sum.map_inr] at hfi₁; subst hfi₁; simp at hmatchDef
        | inl f₁ =>
          simp only [Sum.map_inl] at hfi₁; subst hfi₁
          dsimp only at hmatchDef
          split at hmatchDef
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, rfl⟩, hfeq⟩ := hc
            cases Option.some.inj (hlu₁.symm.trans hlu₂)
            obtain rfl := hst₂.ctor_unique c₁
            have hfEq' : f₁ = ⟨_, hf₂⟩ := Fin.ext hfeq
            subst hfEq'
            have hB := hE.inductiveWF η₁
            rw [hst₂.projTerm_eq_recr] at hht₂
            have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
            have ⟨ps₂', _, _, is₂', maj₂', _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
            have hind₁ : is₁' = hi₁.elim := funext hi₁.elim
            have hind₂ : is₂' = hst₂.indices := funext hst₂.no_indices.elim
            rw [Inductive.sortType_inl, hind₁] at hmaj₁'
            rw [Inductive.sortType_inl, hind₂] at hmaj₂'
            have hmajConv := ih.conv hs3 hΓ hctx hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef
            have htyEq : E[Γ] ⊢ .ind η₁ ⟨s₁, hs₁⟩ ls₁ ps₁' hi₁.elim ≡
                .ind η₁ ⟨s₁, hs₁⟩ (fun j => ⟦_⟧) ps₂' hst₂.indices typ :=
              Defeq.uniqTy hE hΓ hmajConv.right hmaj₂'.right
            have htyDef : E[Γ] ⊢ .ind η₁ ⟨s₁, hs₁⟩ ls₁ ps₁' hi₁.elim ≡
                .ind η₁ ⟨s₁, hs₁⟩ (fun j => ⟦_⟧) ps₂' hst₂.indices : .sort (E.get η₁).block.level{ls₁} :=
              typeEq_sort_left hE hΓ htyEq (Defeq.indDF (fun p => (hps₁' p).left) hi₁.elim)
            have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
            subst hlevEq
            have hps1u : ∀ p, E[Γ] ⊢ ps₁ p : _ := fun p => hB.paramType_conv p hps₁'
            have hps12 : ∀ p, E[Γ] ⊢ ps₁ p ≡ _ : (E.get η₁).block.paramType _ ps₁ p := fun p =>
              have hmid := Defeq.retype hE hΓ (hpsEq p).choose_spec (hps₁' p).left
              Defeq.retype hE hΓ (((hps₁' p).symm.trans hmid).trans (Defeq.retype hE hΓ (hps₂' p) hmid.right)) (hps1u p)
            have hmaj₁Ty : E[Γ] ⊢ _ : .ind η₁ ⟨s₁, hs₁⟩ _ ps₁ hst₂.no_indices.elim :=
              (TypeEq.ofDefEq (Defeq.indDF hps₁' fun i => hi₁.elim i)).conv hmaj₁'.right
            have hmaj12 : E[Γ] ⊢ _ ≡ _ : .ind η₁ ⟨s₁, hs₁⟩ _ ps₁ hst₂.indices :=
              (TypeEq.ofDefEq (Defeq.indDF hps₁' fun i => hi₁.elim i)).conv hmajConv
            have hbridge := hOK₁.defeq_structProj hst₂ ⟨_, hf₂⟩ hE hΓ hps1u hmaj₁Ty
            have hstCongr := hst₂.projTerm_congr hB ⟨_, hf₂⟩ hps12 hmaj12
            exact Defeq.retype hE hΓ (hbridge.trans (Defeq.retype hE hΓ hstCongr hbridge.right)) hht₁
          · simp at hmatchDef
      | _ => simp at hmatchDef

private theorem conv_step_structEta_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {w₁ w₂ : Val} {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size}
    {st4 s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs4 : StoreInv E ℓ st4)
    (hr₁ : Val.Rep E Γ w₁ r₁) (hr₂ : Val.Rep E Γ w₂ r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match inferValM kE ka ℓ fuel vctx w₁ st4 with
      | .ok (t₁, st5) =>
        match inferValM kE ka ℓ fuel vctx w₂ st5 with
        | .ok (t₂, st6) =>
          match whnfM kE ka ℓ fuel true vctx t₁ st6 with
          | .ok (.neutral (.head (.ind pos s fls)) spT, st7) =>
            if s == 0 then
              match kE[pos]? with
              | some (.inductive kI) =>
                if kI.isStructure && spT.length == kI.params.size then
                  let vps := Array.mk spT.reverse
                  let (tyEq, st8) := convM kE ka ℓ fuel vctx (.neutral (.head (.ind pos 0 fls)) spT) t₂ st7
                  if tyEq then
                    match kI.ctors[0]?.bind (·[0]?) with
                    | some kc =>
                      if kc.ordinary.isEmpty then (true, st8)
                      else if isMatchingStructCtor pos kI.params.size kc.ordinary.size w₁ ||
                          isMatchingStructCtor pos kI.params.size kc.ordinary.size w₂ then
                        let ps₁ := Array.ofFn fun f : Fin kc.ordinary.size =>
                          Val.neutral (.structProj pos 0 f.val fls vps w₁) []
                        let ps₂ := Array.ofFn fun f : Fin kc.ordinary.size =>
                          Val.neutral (.structProj pos 0 f.val fls vps w₂) []
                        all2ArrStore (convM kE ka ℓ fuel vctx) ps₁ ps₂ st8
                      else (false, st8)
                    | none => (false, st8)
                  else (false, st8)
                else (false, st7)
              | _ => (false, st7)
            else (false, st7)
          | .ok (_, st7) => (false, st7)
          | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
        | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
      | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hi₁ : inferValM kE ka ℓ fuel vctx w₁ st4 with
  | error _ => rw [hi₁] at hconv; cases hconv
  | «ok» q1 =>
    rw [hi₁] at hconv; dsimp only at hconv
    obtain ⟨t₁, st5⟩ := q1
    have hs5 := ih.inferVal_inv hs4 hi₁
    cases hi₂ : inferValM kE ka ℓ fuel vctx w₂ st5 with
    | error _ => rw [hi₂] at hconv; cases hconv
    | «ok» q2 =>
      rw [hi₂] at hconv; dsimp only at hconv
      obtain ⟨t₂, st6⟩ := q2
      have hs6 := ih.inferVal_inv hs5 hi₂
      cases hwt₁ : whnfM kE ka ℓ fuel true vctx t₁ st6 with
      | error _ => rw [hwt₁] at hconv; cases hconv
      | «ok» q3 =>
        rw [hwt₁] at hconv; dsimp only at hconv
        obtain ⟨wt₁, st7⟩ := q3
        have hs7 := ih.whnf_inv hs6 hwt₁
        cases wt₁ with
        | neutral vh spT =>
          cases vh with
          | head kh =>
            cases kh with
            | ind pos s fls =>
              by_cases hs0_b : (s == 0) = true
              · simp only [hs0_b, ↓reduceIte] at hconv
                simp only [beq_iff_eq] at hs0_b; subst hs0_b
                cases hkI : kE[pos]? with
                | none => simp [hkI] at hconv
                | some ent =>
                  simp only [hkI] at hconv
                  cases ent with
                  | «inductive» kI =>
                    by_cases hst_b : (kI.isStructure && spT.length == kI.params.size) = true
                    · simp only [hst_b, ↓reduceIte] at hconv
                      simp only [Bool.and_eq_true, beq_iff_eq] at hst_b
                      obtain ⟨hist, hspTLen⟩ := hst_b
                      cases hct₂ : convM kE ka ℓ fuel vctx (.neutral (.head (.ind pos 0 fls)) spT) t₂ st7 with
                      | mk tyEq st8 =>
                        rw [hct₂] at hconv; dsimp only at hconv
                        have hs8 := ih.conv_inv hs7 hct₂
                        cases tyEq with
                        | false => simp at hconv
                        | true =>
                          simp only [↓reduceIte] at hconv
                          obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hs4 hΓ hctx hr₁ ⟨T₁, ht₁'⟩ hi₁
                          obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hs5 hΓ hctx hr₂ ⟨T₂, ht₂'⟩ hi₂
                          obtain ⟨rT₁, hrT₁, hdefT₁⟩ := ih.whnf hs6 hΓ hctx ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hwt₁
                          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
                          obtain ⟨hs0, hc0, hns1, hstStruct⟩ := KInductive.isStructure_sound hden hist
                          have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
                          obtain ⟨rls, ps', hls, hdls, hdps, _, hrT₁Ind⟩ :=
                            indHead_unindexed_inv hE hΓ hlu hs0 hstStruct.no_indices hrT₁ (by omega)
                          have hcs0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0
                          have hc0' : 0 < kI.ctors[0].size := by rw [hden.ctorsRow ⟨0, hs0⟩]; exact hc0
                          simp only [Array.getElem?_eq_getElem hcs0, Option.bind_some,
                            Array.getElem?_eq_getElem hc0'] at hconv
                          have ⟨_, hT₁'_sort⟩ := hr₁_T₁'.regular
                          have hrT₁_def := hdefT₁ _ hT₁'_sort
                          have hrT₁_ind := hrT₁Ind _ hrT₁_def.right
                          have hr₁_ind0 : E[Γ] ⊢ r₁ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices :=
                            (TypeEq.ofDefEq (hrT₁_def.trans hrT₁_ind)).conv hr₁_T₁'
                          have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                          have hT12 := ih.conv hs7 hΓ hctx hrT₁ ht₂'_rep hrT₁_def.right hT₂'_sort hct₂
                          have hr₂_ind0 : E[Γ] ⊢ r₂ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices :=
                            (TypeEq.ofDefEq (hT12.symm.trans hrT₁_ind)).conv hr₂_T₂'
                          have ⟨_, hind_sort⟩ := hr₁_ind0.regular
                          have hB := hE.inductiveWF η
                          have ⟨ps₁', _, hps₁', _, _⟩ := Defeq.ind_inv hind_sort
                          have hpsu : ∀ p, E[Γ] ⊢ ps' p : (E.get η).block.paramType (fun j => ⟦rls j⟧) ps' p :=
                            fun p => hB.paramType_conv p hps₁'
                          have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
                          have hvpsSz : (Array.mk spT.reverse).size = ι.nparams := by simp [hspTLen, hnp]
                          have hfds_eq : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
                              E[Γ] ⊢ hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₁ ≡
                                hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₂ :
                                ((((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).ordinary f).type.instL fun j => ⟦rls j⟧).subst
                                  (Fin.append ps' fun prev : Fin f.val =>
                                    hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' (prev.castLE f.isLt.le) r₁) := by
                            split at hconv
                            · rename_i hemp
                              simp only [Array.isEmpty_iff_size_eq_zero, hcden.ordinarySize] at hemp
                              intro f; exact absurd f.isLt (by omega)
                            · split at hconv; swap; simp at hconv
                              obtain ⟨_, _, hprojsConv⟩ :=
                                all2ArrStore_eq_true hs8 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hconv
                              intro f
                              have hp1 := hstStruct.projTerm_hasType hB f hΓ hpsu hr₁_ind0
                              have hp2 := hstStruct.projTerm_hasType hB f hΓ hpsu hr₂_ind0
                              have hrep1 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls (Array.mk spT.reverse) w₁) [])
                                  (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₁) :=
                                .neutral (sp' := [])
                                  (.structProj hs0 hns1 hstStruct f.isLt hlu hls hdls hvpsSz hdps hr₁)
                                  rfl (fun _ hi => absurd hi (by simp))
                              have hrep2 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls (Array.mk spT.reverse) w₂) [])
                                  (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₂) :=
                                .neutral (sp' := [])
                                  (.structProj hs0 hns1 hstStruct f.isLt hlu hls hdls hvpsSz hdps hr₂)
                                  rfl (fun _ hi => absurd hi (by simp))
                              have hflt : f.val < (kI.ctors[0][0]).ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
                              obtain ⟨sa, _, hsa, _, hcf⟩ := hprojsConv f.val (by simp [hflt]) (by simp [hflt])
                              simp only [Array.getElem_ofFn] at hcf
                              have hpeq := ih.conv hsa hΓ hctx hrep1 hrep2 hp1 hp2 hcf
                              rwa [hstStruct.projType_eq] at hpeq
                          have hreb₁ := hstStruct.rebuildTerm_hasType hB hstStruct.indices hΓ hpsu hr₁_ind0
                          have hreb₂ := hstStruct.rebuildTerm_hasType hB hstStruct.indices hΓ hpsu hr₂_ind0
                          have heta₁ := Defeq.etaStruct hstStruct hpsu hr₁_ind0 hreb₁
                          have heta₂ := Defeq.etaStruct hstStruct hpsu hr₂_ind0 hreb₂
                          have hrebEq : E[Γ] ⊢ hstStruct.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₁ ≡
                              hstStruct.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₂ :
                              .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices := by
                            have hctor := Defeq.ctorDF
                              (recFds₁ := hstStruct.recursive) (recFds₂ := hstStruct.recursive)
                              (recFieldLevels := (hstStruct.no_recursive _ _).elim)
                              hpsu hfds_eq (hstStruct.no_recursive _ _).elim
                              (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsu (fun g _ => hfds_eq g))
                              (hstStruct.no_recursive _ _).elim
                              (Defeq.indDF hpsu hstStruct.no_indices.elim)
                            have hindEq : ((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).targetIndex
                                (fun j => ⟦rls j⟧) ps' (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' · r₁) =
                                hstStruct.indices := funext hstStruct.no_indices.elim
                            rwa [hindEq] at hctor
                          exact Defeq.retype hE hΓ (heta₁.symm.trans (hrebEq.trans heta₂)) ht₁'
                    · simp only [Bool.not_eq_true] at hst_b; simp [hst_b] at hconv
                  | _ => simp at hconv
              · simp only [Bool.not_eq_true] at hs0_b; simp [hs0_b] at hconv
            | _ => simp at hconv
          | _ => simp at hconv
        | _ => simp at hconv

private theorem conv_step_wild_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {w₁ w₂ : Val} {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size}
    {st2 s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ w₁ r₁) (hr₂ : Val.Rep E Γ w₂ r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (let (sameDef, st2b) := convSameHeadDefM kE ℓ vctx (convM kE ka ℓ fuel vctx) w₁ w₂ st2
     if sameDef then (true, st2b)
     else if probeAborted st2b then (false, { st2b with hitFuel := true })
     else
       match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
         (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ w₂ st2b with
       | (some b, st3) => (b, st3)
       | (none, st3) =>
         if probeAborted st3 then (false, { st3 with hitFuel := true })
         else
           convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
             (whnfM kE ka ℓ fuel true vctx) (inferValM kE ka ℓ fuel vctx)
             (convM kE ka ℓ fuel vctx) w₁ w₂ st3) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  suffices hbody : ∀ {st3}, StoreInv E ℓ st3 →
      convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
        (whnfM kE ka ℓ fuel true vctx) (inferValM kE ka ℓ fuel vctx)
        (convM kE ka ℓ fuel vctx) w₁ w₂ st3 = (true, s') →
      E[Γ] ⊢ r₁ ≡ r₂ : T₁ by
    cases hsd : convSameHeadDefM kE ℓ vctx (convM kE ka ℓ fuel vctx) w₁ w₂ st2 with
    | mk sameDef st2b =>
      rw [hsd] at hconv; dsimp only at hconv
      have hs2b := (convSameHeadDefM_pres (ih.conv_pres vctx) w₁ w₂).pres sameDef st2 st2b hs2 hsd
      cases sameDef with
      | true =>
        unfold convSameHeadDefM at hsd
        cases hdef₁_info : getDefInfo kE w₁ with
        | none => rw [hdef₁_info] at hsd; cases hsd
        | some info₁ =>
          rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
          cases hdef₂_info : getDefInfo kE w₂ with
          | none => rw [hdef₁_info, hdef₂_info] at hsd; cases hsd
          | some info₂ =>
            rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
            rw [hdef₁_info, hdef₂_info] at hsd; dsimp only at hsd
            by_cases hcond : (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true
            · simp only [hcond, ↓reduceIte] at hsd
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hlvEq⟩ := hcond
              obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₁_info
              obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₂_info
              cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
              cases hhd₁ with | const hlu₁ hls₁ hdls₁ =>
              cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
              cases hhd₂ with | const hlu₂ hls₂ hdls₂ =>
              have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
              cases hpair
              have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
              by_cases hfast : spEqualCached vctx sp₁ sp₂ st2 = true
              · obtain ⟨hspLen, hspPost⟩ := spEqualCached_sound hE hs2 hfast
                exact applySpine_congr hE hΓ (by omega)
                  (fun h₁t _ => by rw [hlv] at h₁t ⊢; exact h₁t)
                  (fun i hi₁ hi₂ {_ _} h₁t h₂t =>
                    hspPost i (by omega) (by omega) hΓ hctx
                      (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t)
                  ht₁' ht₂'
              · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hsd
                obtain ⟨hspLen, hspConv⟩ := runSameHeadProbe_eq_true (ih.conv_pres vctx) hs2 hsd
                exact applySpine_congr hE hΓ (by omega)
                  (fun h₁t _ => by rw [hlv] at h₁t ⊢; exact h₁t)
                  (fun i hi₁ hi₂ {_ _} h₁t h₂t => by
                    rcases hspConv i (by omega) (by omega) with heqi | ⟨sa, _, hsa, hci⟩
                    · exact Val.Rep.coherent hE hΓ (hsp₁ i (by omega))
                        (heqi ▸ hsp₂ i (by omega)) h₁t h₂t
                    · exact ih.conv hsa hΓ hctx (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t hci)
                  ht₁' ht₂'
            · simp only [Bool.not_eq_true] at hcond
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, false_and] at hsd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hconv
        split at hconv
        · cases hconv
        cases hpi_c : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
            (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ w₂ st2b with
        | mk rOk st3 =>
          rw [hpi_c] at hconv
          have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx) _ _ rOk st2b st3 hs2b hpi_c
          cases rOk with
          | some bOk =>
            cases bOk with
            | true => exact conv_step_proofIrrel_sound hE ih hΓ hctx hr₁ hr₂ ht₁' ht₂' hs2b hpi_c
            | false => cases hconv
          | none =>
            dsimp only at hconv
            split at hconv
            · cases hconv
            exact hbody hs3 hconv
  intro st3 hs3 hconv
  unfold convWildcardM at hconv
  cases hdef₁_info : getDefInfo kE w₁ with
  | some info₁ =>
    rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
    cases hdef₂_info : getDefInfo kE w₂ with
    | some info₂ =>
      rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
      rw [hdef₁_info, hdef₂_info] at hconv
      dsimp only at hconv
      by_cases hgt1 : h₁ > h₂
      · simp only [hgt1, ↓reduceIte] at hconv
        cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
        | error _ => rw [hev] at hconv; cases hconv
        | «ok» q1 =>
          rw [hev] at hconv; dsimp only at hconv
          cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
          | error _ => rw [hfold] at hconv; cases hconv
          | «ok» q2 =>
            rw [hfold] at hconv; dsimp only at hconv
            obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
              getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev hfold
            exact he₁'.trans (ih.conv hs2' hΓ hctx hr₁' hr₂ he₁'.right ht₂' hconv)
      · simp only [hgt1, ↓reduceIte] at hconv
        by_cases hgt2 : h₂ > h₁
        · simp only [hgt2, ↓reduceIte] at hconv
          cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
          | error _ => rw [hev] at hconv; cases hconv
          | «ok» q1 =>
            rw [hev] at hconv; dsimp only at hconv
            cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
            | error _ => rw [hfold] at hconv; cases hconv
            | «ok» q2 =>
              rw [hfold] at hconv; dsimp only at hconv
              obtain ⟨hs2', r₂', hr₂', he₂'⟩ :=
                getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₂ ht₂' hdef₂_info hev hfold
              have hc := ih.conv hs2' hΓ hctx hr₁ hr₂' ht₁' he₂'.right hconv
              exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
        · simp only [hgt2, ↓reduceIte] at hconv
          cases hev1 : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
          | error _ => rw [hev1] at hconv; cases hconv
          | «ok» q1 =>
            rw [hev1] at hconv; dsimp only at hconv
            cases hfold1 : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
            | error _ => rw [hfold1] at hconv; cases hconv
            | «ok» q2 =>
              rw [hfold1] at hconv; dsimp only at hconv
              obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
                getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev1 hfold1
              cases hev2 : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) q2.2 with
              | error _ => rw [hev2] at hconv; cases hconv
              | «ok» q3 =>
                rw [hev2] at hconv; dsimp only at hconv
                cases hfold2 : foldrSpineMStore (applyM kE ka ℓ fuel) q3.1 sp₂ q3.2 with
                | error _ => rw [hfold2] at hconv; cases hconv
                | «ok» q4 =>
                  rw [hfold2] at hconv; dsimp only at hconv
                  obtain ⟨hs4', r₂', hr₂', he₂'⟩ :=
                    getDefInfo_unfold_sound hE hkE ih hs2' hΓ hr₂ ht₂' hdef₂_info hev2 hfold2
                  have hc := ih.conv hs4' hΓ hctx hr₁' hr₂' he₁'.right he₂'.right hconv
                  exact he₁'.trans (hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right))
    | none =>
      rw [hdef₁_info, hdef₂_info] at hconv; dsimp only at hconv
      cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
      | error _ => rw [hev] at hconv; cases hconv
      | «ok» q1 =>
        rw [hev] at hconv; dsimp only at hconv
        cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
        | error _ => rw [hfold] at hconv; cases hconv
        | «ok» q2 =>
          rw [hfold] at hconv; dsimp only at hconv
          obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
            getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev hfold
          exact he₁'.trans (ih.conv hs2' hΓ hctx hr₁' hr₂ he₁'.right ht₂' hconv)
  | none =>
    cases hdef₂_info : getDefInfo kE w₂ with
    | some info₂ =>
      rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
      rw [hdef₁_info, hdef₂_info] at hconv; dsimp only at hconv
      cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
      | error _ => rw [hev] at hconv; cases hconv
      | «ok» q1 =>
        rw [hev] at hconv; dsimp only at hconv
        cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
        | error _ => rw [hfold] at hconv; cases hconv
        | «ok» q2 =>
          rw [hfold] at hconv; dsimp only at hconv
          obtain ⟨hs2', r₂', hr₂', he₂'⟩ :=
            getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₂ ht₂' hdef₂_info hev hfold
          have hc := ih.conv hs2' hΓ hctx hr₁ hr₂' ht₁' he₂'.right hconv
          exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
    | none =>
      rw [hdef₁_info, hdef₂_info] at hconv
      dsimp only at hconv
      cases hhdEq : convHeadEqM ℓ (convM kE ka ℓ fuel vctx) w₁ w₂ st3 with
      | mk hEq st4 =>
        rw [hhdEq] at hconv; dsimp only at hconv
        have hs4 := (convHeadEqM_pres (ih.conv_pres vctx) _ _).pres _ _ _ hs3 hhdEq
        cases hEq with
        | true => exact conv_step_headEq_sound hE ih hΓ hctx hs3 hr₁ hr₂ ht₁' ht₂' hhdEq
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hconv
          cases hpab : probeAborted st4 with
          | true => rw [hpab] at hconv; simp only [↓reduceIte] at hconv; cases hconv
          | false =>
          rw [hpab] at hconv; simp only [Bool.false_eq_true, ↓reduceIte] at hconv
          split at hconv
          · split at hconv; swap; · simp at hconv
            cases hr₁ with | @neutral _ _ _ sp1 hhd1 hlen1 _ =>
            cases sp1 with | cons _ _ => simp at hlen1 | nil =>
            cases hhd1 with | natLit hluN =>
            obtain ⟨rexp, hrexp, hdefexp⟩ := natLitExpand1_rep hE hΓ hluN _
            have hexp := hdefexp T₁ ht₁'
            exact hexp.trans (ih.conv hs4 hΓ hctx hrexp hr₂ hexp.right ht₂' hconv)
          · split at hconv; swap; · simp at hconv
            cases hr₂ with | @neutral _ _ _ sp2 hhd2 hlen2 _ =>
            cases sp2 with | cons _ _ => simp at hlen2 | nil =>
            cases hhd2 with | natLit hluN =>
            obtain ⟨rexp, hrexp, hdefexp⟩ := natLitExpand1_rep hE hΓ hluN _
            have hexp := hdefexp T₂ ht₂'
            have hc := ih.conv hs4 hΓ hctx hr₁ hrexp ht₁' hexp.right hconv
            exact hc.trans (Defeq.retype hE hΓ hexp.symm hc.right)
          · simp at hconv
          · cases hr₁ with | @neutral _ spA₁ _ sp1' hhd1 hlen1 hsp1 =>
            cases hhd1 with | strLit hN hL hC hON hOL =>
            cases hev : evalM kE ka ℓ fuel (KStrPos.expand _ _) (VEnv.mk #[] []) st4 with
            | error _ => rw [hev] at hconv; cases hconv
            | «ok» q1 =>
              rw [hev] at hconv; dsimp only at hconv
              have hs5 := ih.eval_inv hs4 hev
              obtain ⟨re, hre, hdefe⟩ := ih.eval hs4 hΓ
                (KStrPos.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL _)
                (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
              cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 _ q1.2 with
              | error _ => rw [hfold] at hconv; cases hconv
              | «ok» q2 =>
                rw [hfold] at hconv; dsimp only at hconv
                obtain ⟨hs6, r₁', hr₁', hdefr₁'⟩ :=
                  foldrSpineM_apply_sound hE ih hs5 hΓ hre hlen1 hsp1 hfold
                have h1 := applySpine_head_defeq hE hΓ (fun {Th'} h => by
                  have h1 := hdefe _ (by rw [strLit_instL_subst_eq]; exact h)
                  rwa [strLit_instL_subst_eq] at h1) ht₁'
                have he₁' := h1.trans (hdefr₁' T₁ h1.right)
                exact he₁'.trans (ih.conv hs6 hΓ hctx hr₁' hr₂ he₁'.right ht₂' hconv)
          · cases hr₂ with | @neutral _ spA₂ _ sp2' hhd2 hlen2 hsp2 =>
            cases hhd2 with | strLit hN hL hC hON hOL =>
            cases hev : evalM kE ka ℓ fuel (KStrPos.expand _ _) (VEnv.mk #[] []) st4 with
            | error _ => rw [hev] at hconv; cases hconv
            | «ok» q1 =>
              rw [hev] at hconv; dsimp only at hconv
              have hs5 := ih.eval_inv hs4 hev
              obtain ⟨re, hre, hdefe⟩ := ih.eval hs4 hΓ
                (KStrPos.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL _)
                (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
              cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 _ q1.2 with
              | error _ => rw [hfold] at hconv; cases hconv
              | «ok» q2 =>
                rw [hfold] at hconv; dsimp only at hconv
                obtain ⟨hs6, r₂', hr₂', hdefr₂'⟩ :=
                  foldrSpineM_apply_sound hE ih hs5 hΓ hre hlen2 hsp2 hfold
                have h1 := applySpine_head_defeq hE hΓ (fun {Th'} h => by
                  have h1 := hdefe _ (by rw [strLit_instL_subst_eq]; exact h)
                  rwa [strLit_instL_subst_eq] at h1) ht₂'
                have he₂' := h1.trans (hdefr₂' T₂ h1.right)
                have hc := ih.conv hs6 hΓ hctx hr₁ hr₂' ht₁' he₂'.right hconv
                exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
          · split at hconv
            · cases hconv
            · exact conv_step_structEta_sound hE hkE ih hΓ hctx hs4 hr₁ hr₂ ht₁' ht₂' hconv

private theorem conv_step_eta_right_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {w₁ : Val} {d₂ b₂ : KExpr} {ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ w₁ r₁) (hr₂ : Val.Rep E Γ (.lam d₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
       (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ (.lam d₂ ρ₂ b₂) st2 with
     | (some b, st3) => (b, st3)
     | (none, st3) =>
       if probeAborted st3 then (false, { st3 with hitFuel := true })
       else match getDefInfo kE w₁ with
       | some (_, fls₁, val₁, _, sp₁) =>
         match evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
         | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
         | .ok (vb, st4) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₁ st4 with
           | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
           | .ok (w₁', st5) => convM kE ka ℓ fuel vctx w₁' (.lam d₂ ρ₂ b₂) st5
       | none => convM kE ka ℓ fuel vctx (.lam d₂ ρ₂ b₂) w₁ st3) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hpi_c : convProofIrrelM kE ℓ (inferValM kE ka ℓ fuel vctx)
      (whnfM kE ka ℓ fuel true vctx) (convM kE ka ℓ fuel vctx) w₁ (.lam d₂ ρ₂ b₂) st2 with
  | mk rOk st3 =>
    rw [hpi_c] at hconv
    have hs3 := convProofIrrelM_pres (ih.inferVal_pres vctx) (ih.whnf_pres true vctx) (ih.conv_pres vctx) _ _ rOk st2 st3 hs2 hpi_c
    cases rOk with
    | some bOk =>
      cases bOk with
      | true => exact conv_step_proofIrrel_sound hE ih hΓ hctx hr₁ hr₂ ht₁' ht₂' hs2 hpi_c
      | false => cases hconv
    | none =>
      dsimp only at hconv
      split at hconv
      · cases hconv
      cases hdef₁_info : getDefInfo kE w₁ with
      | some info₁ =>
        rcases info₁ with ⟨pos₁, fls₁, val₁, ht₁_h, sp₁'⟩
        rw [hdef₁_info] at hconv; dsimp only at hconv
        cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
        | error _ => rw [hev] at hconv; cases hconv
        | «ok» q1 =>
          rw [hev] at hconv; dsimp only at hconv
          cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁' q1.2 with
          | error _ => rw [hfold] at hconv; cases hconv
          | «ok» q2 =>
            rw [hfold] at hconv; dsimp only at hconv
            obtain ⟨hs5, r₁', hr₁', he₁'⟩ :=
              getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev hfold
            exact he₁'.trans (ih.conv hs5 hΓ hctx hr₁' hr₂ he₁'.right ht₂' hconv)
      | none =>
        rw [hdef₁_info] at hconv; dsimp only at hconv
        have h21 := ih.conv hs3 hΓ hctx hr₂ hr₁ ht₂' ht₁' hconv
        exact Defeq.retype hE hΓ h21.symm ht₁'

private theorem conv_step_lam_lam_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {d₁ d₂ b₁ b₂ : KExpr} {ρ₁ ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.lam d₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ (.lam d₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match evalM kE ka ℓ fuel d₁ ρ₁ st2 with
      | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
      | .ok (vd₁, st3) =>
        match evalM kE ka ℓ fuel d₂ ρ₂ st3 with
        | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
        | .ok (vd₂, st4) =>
          let (domOk, st5) := convM kE ka ℓ fuel vctx vd₁ vd₂ st4
          if domOk then
            let x := Val.neutral (.var vctx.size) []
            let vctx' := vctx.push vd₁
            match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₁, st6) =>
              match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st6 with
              | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
              | .ok (vb₂, st7) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st7
          else (false, st5)) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hr₁ with | lam hρ₁ hd₁ hb₁ =>
  cases hr₂ with | lam hρ₂ hd₂ hb₂ =>
  cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st2 with
  | error _ => rw [hevd₁] at hconv; cases hconv
  | «ok» q1 =>
    rw [hevd₁] at hconv; dsimp only at hconv
    obtain ⟨vd₁, st3⟩ := q1
    have hs3 := ih.eval_inv hs2 hevd₁
    cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st3 with
    | error _ => rw [hevd₂] at hconv; cases hconv
    | «ok» q2 =>
      rw [hevd₂] at hconv; dsimp only at hconv
      obtain ⟨vd₂, st4⟩ := q2
      have hs4 := ih.eval_inv hs3 hevd₂
      cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st4 with
      | mk domOk st5 =>
        rw [hcd] at hconv; dsimp only at hconv
        have hs5 := ih.conv_inv hs4 hcd
        cases domOk with
        | false => simp at hconv
        | true =>
          simp only [↓reduceIte] at hconv
          cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st5 with
          | error _ => rw [hevb₁] at hconv; cases hconv
          | «ok» q3 =>
            rw [hevb₁] at hconv; dsimp only at hconv
            obtain ⟨vb₁, st6⟩ := q3
            have hs6 := ih.eval_inv hs5 hevb₁
            cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var vctx.size) [])) st6 with
            | error _ => rw [hevb₂] at hconv; cases hconv
            | «ok» q4 =>
              rw [hevb₂] at hconv; dsimp only at hconv
              obtain ⟨vb₂, st7⟩ := q4
              have hs7 := ih.eval_inv hs6 hevb₂
              have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
              have ⟨B₂, hbody₂, hT₂⟩ := Defeq.lam_inv ht₂' hΓ
              have ⟨_, hπ₁⟩ := hT₁.right
              have ⟨_, hπ₂⟩ := hT₂.right
              have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
              have ⟨⟨u₂, hD₂⟩, _⟩ := hπ₂.forallE_inv
              obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs2 hΓ hd₁ hρ₁ hevd₁
              obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs3 hΓ hd₂ hρ₂ hevd₂
              have heD₁ := hdefD₁ _ hD₁
              have heD₂ := hdefD₂ _ hD₂
              have hD12' := ih.conv hs4 hΓ hctx hrD₁ hrD₂ heD₁.right heD₂.right hcd
              have hD12 : E[Γ] ⊢ _ ≡ _ : .sort u₁ :=
                heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
              have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
              have hctx' : VCtxRep E (Γ.snoc _) (vctx.push vd₁) := hctx.push_conv hrD₁ (.ofDefEq heD₁)
              obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hs5 hΓ' hb₁ (EnvRep.push_fresh _ hρ₁) hevb₁
              obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.eval hs6 hΓ' hb₂ (EnvRep.push_fresh _ hρ₂) hevb₂
              have heb₁ := hdefb₁ B₁ hbody₁
              have heb₂ := hdefb₂ B₂ (Defeq.snocConv hD12.symm hbody₂)
              have hcb' := ih.conv hs7 hΓ' hctx' hrb₁ hrb₂ heb₁.right heb₂.right hconv
              have hb12 : E[Γ.snoc _] ⊢ _ ≡ _ : B₁ :=
                heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
              exact hT₁.symm.conv (.lamDF hD12 hB₁ (Defeq.snocConv hD12 hB₁) hb12 (Defeq.snocConv hD12 hb12))

private theorem conv_step_pi_pi_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {d₁ d₂ b₁ b₂ : KExpr} {ρ₁ ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.pi d₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ (.pi d₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match evalM kE ka ℓ fuel d₁ ρ₁ st2 with
      | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
      | .ok (vd₁, st3) =>
        match evalM kE ka ℓ fuel d₂ ρ₂ st3 with
        | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
        | .ok (vd₂, st4) =>
          let (domOk, st5) := convM kE ka ℓ fuel vctx vd₁ vd₂ st4
          if domOk then
            let x := Val.neutral (.var vctx.size) []
            let vctx' := vctx.push vd₁
            match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₁, st6) =>
              match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st6 with
              | .error hf => (false, { st6 with hitFuel := st6.hitFuel || hf })
              | .ok (vb₂, st7) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st7
          else (false, st5)) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
  cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
  cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st2 with
  | error _ => rw [hevd₁] at hconv; cases hconv
  | «ok» q1 =>
    rw [hevd₁] at hconv; dsimp only at hconv
    obtain ⟨vd₁, st3⟩ := q1
    have hs3 := ih.eval_inv hs2 hevd₁
    cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st3 with
    | error _ => rw [hevd₂] at hconv; cases hconv
    | «ok» q2 =>
      rw [hevd₂] at hconv; dsimp only at hconv
      obtain ⟨vd₂, st4⟩ := q2
      have hs4 := ih.eval_inv hs3 hevd₂
      cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st4 with
      | mk domOk st5 =>
        rw [hcd] at hconv; dsimp only at hconv
        have hs5 := ih.conv_inv hs4 hcd
        cases domOk with
        | false => simp at hconv
        | true =>
          simp only [↓reduceIte] at hconv
          cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st5 with
          | error _ => rw [hevb₁] at hconv; cases hconv
          | «ok» q3 =>
            rw [hevb₁] at hconv; dsimp only at hconv
            obtain ⟨vb₁, st6⟩ := q3
            have hs6 := ih.eval_inv hs5 hevb₁
            cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var vctx.size) [])) st6 with
            | error _ => rw [hevb₂] at hconv; cases hconv
            | «ok» q4 =>
              rw [hevb₂] at hconv; dsimp only at hconv
              obtain ⟨vb₂, st7⟩ := q4
              have hs7 := ih.eval_inv hs6 hevb₂
              have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
              have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
              obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs2 hΓ hd₁ hρ₁ hevd₁
              obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs3 hΓ hd₂ hρ₂ hevd₂
              exact conv_step_pi_comb_sound hE ih hΓ hctx hD₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hrD₂ (hdefD₂ _ hD₂) hs4 hcd
                (fun hΓ' _ =>
                  let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hs5 hΓ' hb₁ (EnvRep.push_fresh _ hρ₁) hevb₁
                  ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
                (fun hΓ' _ hD12 =>
                  let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hs6 hΓ' hb₂ (EnvRep.push_fresh _ hρ₂) hevb₂
                  ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
                hs7 hconv

private theorem conv_step_pi_lamType_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {d₁ b₁ b₂ : KExpr} {vd₂ : Val} {ρ₁ ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.pi d₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ (.lamType vd₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match evalM kE ka ℓ fuel d₁ ρ₁ st2 with
      | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
      | .ok (vd₁, st3) =>
        let (domOk, st4) := convM kE ka ℓ fuel vctx vd₁ vd₂ st3
        if domOk then
          let x := Val.neutral (.var vctx.size) []
          let vctx' := vctx.push vd₁
          match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st4 with
          | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
          | .ok (vb₁, st5) =>
            match inferOnlyM kE ka ℓ fuel vctx' b₂ (ρ₂.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₂, st6) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st6
        else (false, st4)) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
  cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
  cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st2 with
  | error _ => rw [hevd₁] at hconv; cases hconv
  | «ok» q1 =>
    rw [hevd₁] at hconv; dsimp only at hconv
    obtain ⟨vd₁, st3⟩ := q1
    have hs3 := ih.eval_inv hs2 hevd₁
    cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st3 with
    | mk domOk st4 =>
      rw [hcd] at hconv; dsimp only at hconv
      have hs4 := ih.conv_inv hs3 hcd
      cases domOk with
      | false => simp at hconv
      | true =>
        simp only [↓reduceIte] at hconv
        cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st4 with
        | error _ => rw [hevb₁] at hconv; cases hconv
        | «ok» q2 =>
          rw [hevb₁] at hconv; dsimp only at hconv
          obtain ⟨vb₁, st5⟩ := q2
          have hs5 := ih.eval_inv hs4 hevb₁
          cases hinf₂ : inferOnlyM kE ka ℓ fuel (vctx.push vd₁) b₂ (ρ₂.push (.neutral (.var vctx.size) [])) st5 with
          | error _ => rw [hinf₂] at hconv; cases hconv
          | «ok» q3 =>
            rw [hinf₂] at hconv; dsimp only at hconv
            obtain ⟨vb₂, st6⟩ := q3
            have hs6 := ih.inferOnly_inv hs5 hinf₂
            have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
            have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
            obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs2 hΓ hd₁ hρ₁ hevd₁
            exact conv_step_pi_comb_sound hE ih hΓ hctx hD₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hdom₂ hD₂ hs3 hcd
              (fun hΓ' _ =>
                let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hs4 hΓ' hb₁ (EnvRep.push_fresh _ hρ₁) hevb₁
                ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
              (fun hΓ' hctx' hD12 =>
                have hty₂' := Defeq.snocConv hD12.symm hty₂
                let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hs5 hΓ' hctx' hb₂ (EnvRep.push_fresh _ hρ₂) ⟨_, hty₂'⟩ hinf₂
                ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
              hs6 hconv

private theorem conv_step_lamType_pi_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {vd₁ : Val} {d₂ b₁ b₂ : KExpr} {ρ₁ ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.lamType vd₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ (.pi d₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (match evalM kE ka ℓ fuel d₂ ρ₂ st2 with
      | .error hf => (false, { st2 with hitFuel := st2.hitFuel || hf })
      | .ok (vd₂, st3) =>
        let (domOk, st4) := convM kE ka ℓ fuel vctx vd₁ vd₂ st3
        if domOk then
          let x := Val.neutral (.var vctx.size) []
          let vctx' := vctx.push vd₁
          match inferOnlyM kE ka ℓ fuel vctx' b₁ (ρ₁.push x) st4 with
          | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
          | .ok (vb₁, st5) =>
            match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₂, st6) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st6
        else (false, st4)) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
  cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
  cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st2 with
  | error _ => rw [hevd₂] at hconv; cases hconv
  | «ok» q1 =>
    rw [hevd₂] at hconv; dsimp only at hconv
    obtain ⟨vd₂, st3⟩ := q1
    have hs3 := ih.eval_inv hs2 hevd₂
    cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st3 with
    | mk domOk st4 =>
      rw [hcd] at hconv; dsimp only at hconv
      have hs4 := ih.conv_inv hs3 hcd
      cases domOk with
      | false => simp at hconv
      | true =>
        simp only [↓reduceIte] at hconv
        cases hinf₁ : inferOnlyM kE ka ℓ fuel (vctx.push vd₁) b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st4 with
        | error _ => rw [hinf₁] at hconv; cases hconv
        | «ok» q2 =>
          rw [hinf₁] at hconv; dsimp only at hconv
          obtain ⟨vb₁, st5⟩ := q2
          have hs5 := ih.inferOnly_inv hs4 hinf₁
          cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var vctx.size) [])) st5 with
          | error _ => rw [hevb₂] at hconv; cases hconv
          | «ok» q3 =>
            rw [hevb₂] at hconv; dsimp only at hconv
            obtain ⟨vb₂, st6⟩ := q3
            have hs6 := ih.eval_inv hs5 hevb₂
            have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
            have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
            obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs2 hΓ hd₂ hρ₂ hevd₂
            exact conv_step_pi_comb_sound hE ih hΓ hctx hD₁ hT₁ hdom₁ hD₁ hrD₂ (hdefD₂ _ hD₂) hs3 hcd
              (fun hΓ' hctx' =>
                let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hs4 hΓ' hctx' hb₁ (EnvRep.push_fresh _ hρ₁) ⟨_, hty₁⟩ hinf₁
                ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
              (fun hΓ' _ hD12 =>
                let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hs5 hΓ' hb₂ (EnvRep.push_fresh _ hρ₂) hevb₂
                ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
              hs6 hconv

private theorem conv_step_lamType_lamType_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {vd₁ vd₂ : Val} {b₁ b₂ : KExpr} {ρ₁ ρ₂ : VEnv}
    {r₁ r₂ T₁ T₂ : Expr ζ ℓ vctx.size} {st2 s' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs2 : StoreInv E ℓ st2)
    (hr₁ : Val.Rep E Γ (.lamType vd₁ ρ₁ b₁) r₁) (hr₂ : Val.Rep E Γ (.lamType vd₂ ρ₂ b₂) r₂)
    (ht₁' : E[Γ] ⊢ r₁ : T₁) (ht₂' : E[Γ] ⊢ r₂ : T₂)
    (hconv : (let (domOk, st3) := convM kE ka ℓ fuel vctx vd₁ vd₂ st2
      if domOk then
        let x := Val.neutral (.var vctx.size) []
        let vctx' := vctx.push vd₁
        match inferOnlyM kE ka ℓ fuel vctx' b₁ (ρ₁.push x) st3 with
        | .error hf => (false, { st3 with hitFuel := st3.hitFuel || hf })
        | .ok (vb₁, st4) =>
          match inferOnlyM kE ka ℓ fuel vctx' b₂ (ρ₂.push x) st4 with
          | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
          | .ok (vb₂, st5) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st5
      else (false, st3)) = (true, s')) :
    E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
  cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
  cases hcd : convM kE ka ℓ fuel vctx vd₁ vd₂ st2 with
  | mk domOk st3 =>
    rw [hcd] at hconv; dsimp only at hconv
    have hs3 := ih.conv_inv hs2 hcd
    cases domOk with
    | false => simp at hconv
    | true =>
      simp only [↓reduceIte] at hconv
      cases hinf₁ : inferOnlyM kE ka ℓ fuel (vctx.push vd₁) b₁ (ρ₁.push (.neutral (.var vctx.size) [])) st3 with
      | error _ => rw [hinf₁] at hconv; cases hconv
      | «ok» q1 =>
        rw [hinf₁] at hconv; dsimp only at hconv
        obtain ⟨vb₁, st4⟩ := q1
        have hs4 := ih.inferOnly_inv hs3 hinf₁
        cases hinf₂ : inferOnlyM kE ka ℓ fuel (vctx.push vd₁) b₂ (ρ₂.push (.neutral (.var vctx.size) [])) st4 with
        | error _ => rw [hinf₂] at hconv; cases hconv
        | «ok» q2 =>
          rw [hinf₂] at hconv; dsimp only at hconv
          obtain ⟨vb₂, st5⟩ := q2
          have hs5 := ih.inferOnly_inv hs4 hinf₂
          have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
          have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
          exact conv_step_pi_comb_sound hE ih hΓ hctx hD₁ hT₁ hdom₁ hD₁ hdom₂ hD₂ hs2 hcd
            (fun hΓ' hctx' =>
              let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hs3 hΓ' hctx' hb₁ (EnvRep.push_fresh _ hρ₁) ⟨_, hty₁⟩ hinf₁
              ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
            (fun hΓ' hctx' hD12 =>
              have hty₂' := Defeq.snocConv hD12.symm hty₂
              let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hs4 hΓ' hctx' hb₂ (EnvRep.push_fresh _ hρ₂) ⟨_, hty₂'⟩ hinf₂
              ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
            hs5 hconv

private theorem conv_step_pi_lamType_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (d₁ b₁ b₂ : KExpr) (vd₂ : Val) (ρ₁ ρ₂ : VEnv)
    (b : Bool) (s2 s' : Store) (hs2 : StoreInv E ℓ s2)
    (h : (match evalM kE ka ℓ fuel d₁ ρ₁ s2 with
      | .error hf => (false, { s2 with hitFuel := s2.hitFuel || hf })
      | .ok (vd₁, st3) =>
        let (domOk, st4) := convM kE ka ℓ fuel vctx vd₁ vd₂ st3
        if domOk then
          let x := Val.neutral (.var vctx.size) []
          let vctx' := vctx.push vd₁
          match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st4 with
          | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
          | .ok (vb₁, st5) =>
            match inferOnlyM kE ka ℓ fuel vctx' b₂ (ρ₂.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₂, st6) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st6
        else (false, st4)) = (b, s')) : StoreInv E ℓ s' := by
  cases h1 : evalM kE ka ℓ fuel d₁ ρ₁ s2 with
  | error _ => rw [h1] at h; cases h; exact hs2
  | «ok» q1 =>
    rw [h1] at h; dsimp only at h
    exact conv_step_dom_body_pres ih vctx q1.1 vd₂ _ _ b q1.2 s' (ih.eval_inv hs2 h1) (ih.eval_pres _ _) (ih.inferOnly_pres _ _ _) h

private theorem conv_step_lamType_pi_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vctx : VCtx) (vd₁ : Val) (d₂ b₁ b₂ : KExpr) (ρ₁ ρ₂ : VEnv)
    (b : Bool) (s2 s' : Store) (hs2 : StoreInv E ℓ s2)
    (h : (match evalM kE ka ℓ fuel d₂ ρ₂ s2 with
      | .error hf => (false, { s2 with hitFuel := s2.hitFuel || hf })
      | .ok (vd₂, st3) =>
        let (domOk, st4) := convM kE ka ℓ fuel vctx vd₁ vd₂ st3
        if domOk then
          let x := Val.neutral (.var vctx.size) []
          let vctx' := vctx.push vd₁
          match inferOnlyM kE ka ℓ fuel vctx' b₁ (ρ₁.push x) st4 with
          | .error hf => (false, { st4 with hitFuel := st4.hitFuel || hf })
          | .ok (vb₁, st5) =>
            match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st5 with
            | .error hf => (false, { st5 with hitFuel := st5.hitFuel || hf })
            | .ok (vb₂, st6) => convM kE ka ℓ fuel vctx' vb₁ vb₂ st6
        else (false, st4)) = (b, s')) : StoreInv E ℓ s' := by
  cases h1 : evalM kE ka ℓ fuel d₂ ρ₂ s2 with
  | error _ => rw [h1] at h; cases h; exact hs2
  | «ok» q1 =>
    rw [h1] at h; dsimp only at h
    exact conv_step_dom_body_pres ih vctx vd₁ q1.1 _ _ b q1.2 s' (ih.eval_inv hs2 h1) (ih.inferOnly_pres _ _ _) (ih.eval_pres _ _) h

private theorem conv_step_recrPre_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ vctx.size}
    {s_in s0 : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hs_in : StoreInv E ℓ s_in)
    (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (hpre : convRecrPreM ℓ (convM kE ka ℓ fuel vctx) v₁ v₂ s_in = (true, s0)) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  unfold convRecrPreM at hpre
  split at hpre
  · split at hpre; swap; · simp at hpre
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨_, hspLen, hspConv⟩ :=
      all2ListStore_eq_true hs_in (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hpre
    cases hv₁ with | neutral hhd₁ hlen₁ hsp₁ =>
    cases hv₂ with | neutral hhd₂ hlen₂ hsp₂ =>
    cases hhd₁ with | head hkh₁ =>
    cases hhd₂ with | head hkh₂ =>
    refine applySpine_congr hE hΓ (by omega) (fun {Th₁ Th₂} hht₁ hht₂ => ?_)
      (fun i hi₁ hi₂ {_ _} h₁t h₂t => by
        obtain ⟨sa, _, hsa, _, hci⟩ := hspConv i (by omega) (by omega)
        exact ih.conv hsa hΓ hctx (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t hci)
      ht₁ ht₂
    have hHeq := KHead.levelEq_sound (fun h hr₁ hr₂ => kLevelEq_sound h hr₁ hr₂)
      hcond.1 hkh₁ hkh₂
    rw [← hHeq]; exact hht₁
  · cases hpre

-- `conv_step` handles all Val×Val conversion branches (sort, pi, lam, eta, proof-irrel, structure-eta, delta, head congruence) in one mutual step
private theorem conv_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ihAll : ∀ m ≤ fuel, FuelSound kE ka E ℓ m) :
    ∀ {vctx : VCtx} {v₁ v₂ : Val} {res : Bool} {st st' : Store},
      StoreInv E ℓ st →
      convM kE ka ℓ (fuel + 1) vctx v₁ v₂ st = (res, st') →
      StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ vctx v₁ v₂) := by
  have ih := ihAll fuel (Nat.le_refl fuel)
  intro vctx v₁ v₂ res st st' hst hconv
  unfold convM convMStep at hconv
  refine withConvCache_sound hE hst
    (fun heq => by
      subst heq
      intro n Γ e₁ e₂ T₁ T₂ hΓ _ hr₁ hr₂ ht₁ ht₂
      exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁ ht₂)
    ?_ ?_ hconv
  · -- Goal 1: `StoreInv` preservation on the core conversion body
    intro b s_in s' hs_in h
    cases hpre : convRecrPreM ℓ (convM kE ka ℓ fuel vctx) v₁ v₂ s_in with | mk rPre s0 =>
    rw [hpre] at h; dsimp only at h
    have hs0 := (convRecrPreM_pres (ih.conv_pres vctx) v₁ v₂).pres rPre s_in s0 hs_in hpre
    cases rPre with
    | true => simp only [↓reduceIte] at h; cases h; exact hs0
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h; exact hs0
    cases hw₁ : whnfM kE ka ℓ fuel false vctx v₁ { s0 with hitFuel := false } with
    | error _ => rw [hw₁] at h; cases h; exact hs0
    | «ok» p1 =>
      rcases p1 with ⟨w₁, s1⟩
      rw [hw₁] at h; dsimp only at h
      have hs1 := ih.whnf_inv (st := { s0 with hitFuel := false }) hs0 hw₁
      cases hw₂ : whnfM kE ka ℓ fuel false vctx v₂ s1 with
      | error _ => rw [hw₂] at h; cases h; exact hs1
      | «ok» p2 =>
        rcases p2 with ⟨w₂, s2⟩
        rw [hw₂] at h; dsimp only at h
        have hs2 := ih.whnf_inv hs1 hw₂
        cases heq : (w₁ == w₂) with
        | true => rw [heq] at h; simp only [↓reduceIte] at h; cases h; exact hs2
        | false =>
          rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases w₁ with
          | sort l₁ =>
            cases w₂ with
            | sort _ => cases h; exact hs2
            | lam d₂ ρ₂ b₂ => exact conv_step_eta_right_pres ih vctx (.sort l₁) d₂ b₂ ρ₂ b s2 s' hs2 h
            | pi _ _ _ | lamType _ _ _ | neutral _ _ => exact conv_step_wild_pres ih vctx _ _ b s2 s' hs2 h
          | pi d₁ ρ₁ b₁ =>
            cases w₂ with
            | pi d₂ ρ₂ b₂ => exact conv_step_pair_eval_pres ih vctx d₁ d₂ ρ₁ ρ₂ _ _ b s2 s' hs2 (ih.eval_pres _ _) (ih.eval_pres _ _) h
            | lamType vd₂ ρ₂ b₂ => exact conv_step_pi_lamType_pres ih vctx d₁ b₁ b₂ vd₂ ρ₁ ρ₂ b s2 s' hs2 h
            | lam d₂ ρ₂ b₂ => exact conv_step_eta_right_pres ih vctx (.pi d₁ ρ₁ b₁) d₂ b₂ ρ₂ b s2 s' hs2 h
            | sort _ | neutral _ _ => exact conv_step_wild_pres ih vctx _ _ b s2 s' hs2 h
          | lamType vd₁ ρ₁ b₁ =>
            cases w₂ with
            | pi d₂ ρ₂ b₂ => exact conv_step_lamType_pi_pres ih vctx vd₁ d₂ b₁ b₂ ρ₁ ρ₂ b s2 s' hs2 h
            | lamType vd₂ ρ₂ b₂ =>
              exact conv_step_dom_body_pres ih vctx vd₁ vd₂ _ _ b s2 s' hs2 (ih.inferOnly_pres _ _ _) (ih.inferOnly_pres _ _ _) h
            | lam d₂ ρ₂ b₂ => exact conv_step_eta_right_pres ih vctx (.lamType vd₁ ρ₁ b₁) d₂ b₂ ρ₂ b s2 s' hs2 h
            | sort _ | neutral _ _ => exact conv_step_wild_pres ih vctx _ _ b s2 s' hs2 h
          | lam d₁ ρ₁ b₁ =>
            cases w₂ with
            | lam d₂ ρ₂ b₂ => exact conv_step_pair_eval_pres ih vctx d₁ d₂ ρ₁ ρ₂ _ _ b s2 s' hs2 (ih.eval_pres _ _) (ih.eval_pres _ _) h
            | sort l₂ => exact conv_step_eta_left_pres ih vctx d₁ b₁ ρ₁ (.sort l₂) b s2 s' hs2 h
            | pi d₂ ρ₂ b₂ => exact conv_step_eta_left_pres ih vctx d₁ b₁ ρ₁ (.pi d₂ ρ₂ b₂) b s2 s' hs2 h
            | lamType vd₂ ρ₂ b₂ => exact conv_step_eta_left_pres ih vctx d₁ b₁ ρ₁ (.lamType vd₂ ρ₂ b₂) b s2 s' hs2 h
            | neutral h₂ sp₂ => exact conv_step_eta_left_pres ih vctx d₁ b₁ ρ₁ (.neutral h₂ sp₂) b s2 s' hs2 h
          | neutral h₁ sp₁ =>
            cases w₂ with
            | lam d₂ ρ₂ b₂ => exact conv_step_eta_right_pres ih vctx (.neutral h₁ sp₁) d₂ b₂ ρ₂ b s2 s' hs2 h
            | sort _ | pi _ _ _ | lamType _ _ _ | neutral _ _ => exact conv_step_wild_pres ih vctx _ _ b s2 s' hs2 h
  · -- Goal 2: semantic `ConvPost` when the core conversion body returns `(true, s')`
    intro s_in s' hs_in hconv n Γ e₁ e₂ T₁ T₂ hΓ hctx hv₁ hv₂ ht₁ ht₂
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    cases hpre : convRecrPreM ℓ (convM kE ka ℓ fuel vctx) v₁ v₂ s_in with | mk rPre s0 =>
    rw [hpre] at hconv; dsimp only at hconv
    have hs0 := (convRecrPreM_pres (ih.conv_pres vctx) v₁ v₂).pres rPre s_in s0 hs_in hpre
    cases rPre with
    | true => exact conv_step_recrPre_sound hE ih hΓ hctx hs_in hv₁ hv₂ ht₁ ht₂ hpre
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hconv
    cases hpab : probeAborted s0 with
    | true => rw [hpab] at hconv; simp only [↓reduceIte] at hconv; cases hconv
    | false =>
    rw [hpab] at hconv; simp only [Bool.false_eq_true, ↓reduceIte] at hconv
    cases hw₁ : whnfM kE ka ℓ fuel false vctx v₁ { s0 with hitFuel := false } with
    | error _ => rw [hw₁] at hconv; cases hconv
    | «ok» p1 =>
      rcases p1 with ⟨w₁, st1⟩
      rw [hw₁] at hconv; dsimp only at hconv
      have hs1 := ih.whnf_inv (st := { s0 with hitFuel := false }) hs0 hw₁
      cases hw₂ : whnfM kE ka ℓ fuel false vctx v₂ st1 with
      | error _ => rw [hw₂] at hconv; cases hconv
      | «ok» p2 =>
        rcases p2 with ⟨w₂, st2⟩
        rw [hw₂] at hconv; dsimp only at hconv
        have hs2 := ih.whnf_inv hs1 hw₂
        obtain ⟨r₁, hr₁, hdef₁⟩ := ih.whnf (st := { s0 with hitFuel := false }) hs0 hΓ hctx hv₁ ⟨T₁, ht₁⟩ hw₁
        obtain ⟨r₂, hr₂, hdef₂⟩ := ih.whnf hs1 hΓ hctx hv₂ ⟨T₂, ht₂⟩ hw₂
        have he₁ : E[Γ] ⊢ e₁ ≡ r₁ : T₁ := hdef₁ T₁ ht₁
        have he₂ : E[Γ] ⊢ e₂ ≡ r₂ : T₂ := hdef₂ T₂ ht₂
        have ht₁' : E[Γ] ⊢ r₁ : T₁ := he₁.right
        have ht₂' : E[Γ] ⊢ r₂ : T₂ := he₂.right
        suffices hr12 : E[Γ] ⊢ r₁ ≡ r₂ : T₁ by
          exact he₁.trans (hr12.trans (Defeq.retype hE hΓ he₂.symm hr12.right))
        cases hbeq2 : (w₁ == w₂) with
        | true =>
          obtain rfl := Val.eq_of_beq hbeq2
          exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁' ht₂'
        | false =>
          rw [hbeq2] at hconv; simp only [Bool.false_eq_true, ↓reduceIte] at hconv
          cases w₁ with
          | sort l₁ =>
            cases w₂ with
            | sort l₂ =>
              simp only [Prod.mk.injEq] at hconv
              cases hr₁ with | sort hl₁ =>
              cases hr₂ with | sort hl₂ =>
              have heq := kLevelEq_sound hconv.1 hl₁ hl₂
              rw [← heq]; exact ht₁'
            | lam d₂ ρ₂ b₂ =>
              exact conv_step_eta_right_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | pi _ _ _ | lamType _ _ _ | neutral _ _ =>
              exact conv_step_wild_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
          | pi d₁ ρ₁ b₁ =>
            cases w₂ with
            | pi d₂ ρ₂ b₂ =>
              exact conv_step_pi_pi_sound hE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | lamType vd₂ ρ₂ b₂ =>
              exact conv_step_pi_lamType_sound hE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | lam d₂ ρ₂ b₂ =>
              exact conv_step_eta_right_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | sort _ | neutral _ _ =>
              exact conv_step_wild_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
          | lamType vd₁ ρ₁ b₁ =>
            cases w₂ with
            | pi d₂ ρ₂ b₂ =>
              exact conv_step_lamType_pi_sound hE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | lamType vd₂ ρ₂ b₂ =>
              exact conv_step_lamType_lamType_sound hE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | lam d₂ ρ₂ b₂ =>
              exact conv_step_eta_right_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | sort _ | neutral _ _ =>
              exact conv_step_wild_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
          | lam d₁ ρ₁ b₁ =>
            cases w₂ with
            | lam d₂ ρ₂ b₂ =>
              exact conv_step_lam_lam_sound hE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | sort _ | pi _ _ _ | lamType _ _ _ | neutral _ _ =>
              exact conv_step_eta_left_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
          | neutral h₁ sp₁ =>
            cases w₂ with
            | lam d₂ ρ₂ b₂ =>
              exact conv_step_eta_right_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv
            | sort _ | pi _ _ _ | lamType _ _ _ | neutral _ _ =>
              exact conv_step_wild_sound hE hkE ih hΓ hctx hs2 hr₁ hr₂ ht₁' ht₂' hconv

/-! ### Step 7: `quote_step` -/

private theorem quote_array_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel m : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {vs : Array Val} {es : Fin m → Expr ζ ℓ vctx.size}
    {ks : Array KExpr} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hsz : vs.size = m)
    (hrep : ∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hty : ∀ i : Fin m, ∃ T, E[Γ] ⊢ es i : T)
    (hmap : mapMStore (quoteM kE ka ℓ fuel vctx) vs st = .ok (ks, st')) :
    ks.size = m ∧ StoreInv E ℓ st' ∧
      ∃ rs : Fin m → Expr ζ ℓ vctx.size,
        (∀ i : Fin m, KExpr.Denotes E ℓ vctx.size (ks[i.val]'(by have := (mapMStore_eq_some hst (fun _ _ _ _ hs h => ih.quote_inv hs h) hmap).2.1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ rs i : T := by
  obtain ⟨hst', hksz, hget⟩ := mapMStore_eq_some hst (fun _ _ _ _ hs h => ih.quote_inv hs h) hmap
  have hsz' : ks.size = m := hksz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ vctx.size,
        KExpr.Denotes E ℓ vctx.size (ks[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ r : T := fun i => by
    obtain ⟨sa, _, hsa, _, hq⟩ := hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt)
    exact ih.quote hsa hΓ hctx (hrep i) (hty i) hq
  choose rs hrs hdef using hall
  exact ⟨hsz', hst', rs, hrs, hdef⟩

private theorem foldrSpineM_quote_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {qh ke : KExpr} {h' rh : Expr ζ ℓ vctx.size}
    {vsp : List Val} {sp' : List (Expr ζ ℓ vctx.size)} {T0 : Expr ζ ℓ vctx.size} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hqh : KExpr.Denotes E ℓ vctx.size qh rh)
    (hdefh : ∀ Th, E[Γ] ⊢ h' : Th → E[Γ] ⊢ h' ≡ rh : Th)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : E[Γ] ⊢ applySpine h' sp' : T0)
    (hfold : foldrSpineMStore (fun acc a => do
      let qa ← quoteM kE ka ℓ fuel vctx a
      pure (.app acc qa)) qh vsp st = .ok (ke, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ vctx.size,
        KExpr.Denotes E ℓ vctx.size ke r ∧
        ∀ T, E[Γ] ⊢ applySpine h' sp' : T → E[Γ] ⊢ applySpine h' sp' ≡ r : T := by
  induction vsp generalizing sp' ke T0 st' with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore] at hfold
      obtain ⟨rfl, rfl⟩ := hfold
      exact ⟨hst, rh, hqh, hdefh⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [applySpine_cons] at ht0 ⊢
      have ⟨_, _, hft0, hat0, _⟩ := Defeq.app_inv ht0
      unfold foldrSpineMStore at hfold
      cases hf : foldrSpineMStore (fun acc a => do let qa ← quoteM kE ka ℓ fuel vctx a; pure (.app acc qa)) qh vsp st with
      | error _ => rw [hf] at hfold; cases hfold
      | «ok» p =>
        rw [hf] at hfold; dsimp only at hfold
        obtain ⟨qmid, smid⟩ := p
        obtain ⟨qa, s1, hqa, hpure⟩ := storeM_bind_eq_some hfold
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hpure
        obtain ⟨hsmid, rmid, hrmid, hdefmid⟩ := ihsp hlen
          (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft0 hf
        have hs1 := ih.quote_inv hsmid hqa
        obtain ⟨ra, hra, hdefa⟩ := ih.quote hsmid hΓ hctx (hsp 0 (Nat.zero_lt_succ _)) ⟨_, hat0⟩ hqa
        refine ⟨hs1, .app rmid ra, .app hrmid hra, fun T ht => ?_⟩
        have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
        have ⟨_, hπ⟩ := hft.regular
        have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
        have hmf := hdefmid _ hft
        have hma := hdefa _ hat
        exact hres.symm.conv (.appDF ht₁ ht' hmf hma (ht'.inst_congr hma))

private theorem quote_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vctx : VCtx} {v : Val} {ke : KExpr} {st st' : Store},
      StoreInv E ℓ st →
      quoteM kE ka ℓ (fuel + 1) vctx v st = .ok (ke, st') →
      (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n},
        E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
        ∃ r : Expr ζ ℓ n, KExpr.Denotes E ℓ n ke r ∧
          ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T) ∧ StoreInv E ℓ st' := by
  intro vctx v ke st st' hst hq
  have hst' : StoreInv E ℓ st' :=
    (show StorePres (StoreInv E ℓ) (quoteM kE ka ℓ (fuel + 1) vctx v) by
      cases v <;> (dsimp only [quoteM, quoteMStep]; store_pres ih)).pres ke st st' hst hq
  refine ⟨?_, hst'⟩
  intro n Γ e hΓ hctx hv ⟨T0, hT0⟩
  have hvctxSz : vctx.size = n := hctx.1
  subst hvctxSz
  unfold quoteM quoteMStep at hq
  cases hv with
  | sort hl =>
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    exact ⟨.sort ⟦_⟧, .sort hl, fun _ ht => ht⟩
  | lam hρ hdom hbody =>
    obtain ⟨vd, s1, hevd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qd, s2, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s3, hevb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s4, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.eval_inv hst hevd
    have hs2 := ih.quote_inv hs1 hqd
    have hs3 := ih.eval_inv hs2 hevb
    have ⟨B0, hbody0, hT0_inv⟩ := Defeq.lam_inv hT0 hΓ
    have ⟨_, hπ0⟩ := hT0_inv.right
    have ⟨⟨u0, hD0⟩, ⟨_, hB0⟩⟩ := hπ0.forallE_inv
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hst hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hs1 hΓ hctx hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    have hctx' : VCtxRep E (Γ.snoc _) (vctx.push vd) := hctx.push_conv hrD (.ofDefEq heD)
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hs2 hΓ' hbody (EnvRep.push_fresh _ hρ) hevb
    have heB := hdefB _ hbody0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs3 hΓ' hctx' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.lam qD qB, .lam hqD hqB, fun T hT => ?_⟩
    have ⟨B, hbodyT, hT_inv⟩ := Defeq.lam_inv hT hΓ
    have ⟨_, hπ⟩ := hT_inv.right
    have ⟨⟨_, hDT⟩, ⟨_, hBT⟩⟩ := hπ.forallE_inv
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hbodyT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.lamDF hD2 hBT (Defeq.snocConv hD2 hBT) hB2 (Defeq.snocConv hD2 hB2))
  | pi hρ hdom hbody =>
    obtain ⟨vd, s1, hevd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qd, s2, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s3, hevb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s4, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.eval_inv hst hevd
    have hs2 := ih.quote_inv hs1 hqd
    have hs3 := ih.eval_inv hs2 hevb
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hst hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hs1 hΓ hctx hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    have hctx' : VCtxRep E (Γ.snoc _) (vctx.push vd) := hctx.push_conv hrD (.ofDefEq heD)
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hs2 hΓ' hbody (EnvRep.push_fresh _ hρ) hevb
    have heB := hdefB _ hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs3 hΓ' hctx' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | lamType hdom hρ hbody hty =>
    obtain ⟨qd, s1, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s2, hinf, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s3, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.quote_inv hst hqd
    have hs2 := ih.inferOnly_inv hs1 hinf
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hst hΓ hctx hdom ⟨_, hD0⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    have hctx' : VCtxRep E (Γ.snoc _) (vctx.push _) := hctx.push hΓ' hdom
    obtain ⟨rB, hrB, hty_rB⟩ := ih.inferOnly hs1 hΓ' hctx' hbody (EnvRep.push_fresh _ hρ) ⟨_, hty⟩ hinf
    have heB := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs2 hΓ' hctx' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD2 := hdefqD _ hDT
    have hB1 := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | neutral hhd hlen hsp =>
    dsimp only at hq
    have ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
    obtain ⟨qh, sH, hH, hfold⟩ := storeM_bind_eq_some hq
    have hfinish : ∀ {rh : Expr ζ ℓ vctx.size},
        StoreInv E ℓ sH →
        KExpr.Denotes E ℓ vctx.size qh rh →
        (∀ Th, E[Γ] ⊢ _ : Th → E[Γ] ⊢ _ ≡ rh : Th) →
        ∃ r : Expr ζ ℓ vctx.size,
          KExpr.Denotes E ℓ vctx.size ke r ∧
          ∀ T, E[Γ] ⊢ applySpine _ _ : T → E[Γ] ⊢ applySpine _ _ ≡ r : T :=
      fun hsH hrh hdefh => (foldrSpineM_quote_sound ih hsH hΓ hctx hrh hdefh hlen hsp hT0 hfold).2
    cases hhd with
    | @var lvl hlt =>
      simp only [hlt, ↓reduceIte] at hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hfin : (⟨vctx.size - 1 - (vctx.size - 1 - lvl), by omega⟩ : Var vctx.size) = ⟨lvl, hlt⟩ := Fin.ext (by dsimp; omega)
      exact hfinish hst (hfin ▸ KExpr.Denotes.bvar (by omega)) (fun _ ht => ht)
    | const hlu hls hdls =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.const hlu hls hdls) (fun _ ht => ht)
    | head hkh =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.head hkh) (fun _ ht => ht)
    | @structProj _ s _ ι η hs hns1 c hstStruct hf _ vps vmaj _ _ _ hlu hls hdls hps hdps hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      simp only [hkI] at hH
      obtain ⟨qps, s1, hqps, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qmaj, s2, hqmaj, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hsz_s : s = 0 := by omega
      subst hsz_s
      have hnc : 0 < ι.nctors ⟨0, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
      have hc0 : c = ⟨0, hnc⟩ := (hstStruct.ctor_unique ⟨0, hnc⟩).symm
      subst hc0
      rw [hstStruct.projTerm_eq_recr] at hheadTy0
      have ⟨_, _, _, _, _, _, hps0, _, _, _, hmaj0, _, _⟩ := Defeq.recr_inv hheadTy0
      obtain ⟨hqpsSz, hs1, rps, hrps, hdefps⟩ := quote_array_sound ih hst hΓ hctx hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      have hs2 := ih.quote_inv hs1 hqmaj
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hs1 hΓ hctx hdmaj ⟨_, hmaj0.right⟩ hqmaj
      refine hfinish hs2 (kQuoteStructProj_denotes hns1 hlu hden hstStruct hls hdls hqpsSz hrps ⟨_, hf⟩ hrmaj) (fun Th hTh => ?_)
      rw [hstStruct.projTerm_eq_recr] at hTh
      have ⟨ps₁, _, _, is₁, maj₁, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hind : is₁ = hstStruct.indices := funext hstStruct.no_indices.elim
      rw [Inductive.sortType_inl, hind] at hmaj₁
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hleft := hstStruct.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₁ hmaj₁
      have hright := hstStruct.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₂ hmaj₂
      rw [← hstStruct.projTerm_eq_recr] at hTh
      exact Defeq.retype hE hΓ (hleft.symm.trans hright) hTh
    | natLit hlu =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.natLit hlu) (fun _ hTh => hTh)
    | strLit hN hL hC hON hOL =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.strLit hN hL hC hON hOL) (fun _ hTh => hTh)
    | @proj pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
      obtain ⟨qmaj, s1, hqmaj, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqmaj
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
      have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy0 : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hst hΓ hctx hdmaj ⟨_, hmajTy0⟩ hqmaj
      refine hfinish hs1 (.proj (ps' := psP) hs hi hluU hlu hfi hOK hrmaj) (fun Th hTh => ?_)
      have hmeq := hdefmaj _ hmajTy0
      exact Defeq.retype hE hΓ (hOK.congr hE hpsu hmeq) hTh

/-! ### Step 8: `buildGenericParamsM_sound`, `checkGenericProj_sound`, and `infer_step` -/

private theorem buildGenericParamsM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {kI : KInductive}
    {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {pAcc : List Val} {pCtx : VCtx} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hbuild : buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params st = .ok ((pAcc, pCtx), st')) :
    StoreInv E ℓ st' ∧ pAcc.length = ι.nparams ∧
      VCtxRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) pCtx ∧
      EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
        (VEnv.mk fls pAcc) rls Subst.id := by
  have hB := hE.inductiveWF η
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hparamsWF : TeleWF E (fun _ => True) .nil ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) := by
    simpa using hB.params.instLevel (Q := fun _ => True) (fun j => (⟦rls j⟧ : Level ℓ)) fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢ ok := by
    simpa using hparamsWF.appendCtxWF (Γ := .nil) .nil
  have hgo : ∀ (rem : Nat) (i : Nat) (acc : List Val) (vctx : VCtx) (s0 : Store)
      (_ : rem = kI.params.size - i) (_ : i ≤ kI.params.size)
      (_ : StoreInv E ℓ s0) (_ : acc.length = i) (_ : vctx.tys.size = i),
      (∀ (idx : Nat) (hidx : idx < i),
        Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (acc[idx]'(by omega)) (.var ⟨i - 1 - idx, by omega⟩)) →
      (∀ (lvl : Nat) (hlt : lvl < i),
        ∃ T : Expr ζ ℓ ι.nparams,
          Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
            (vctx.tys[lvl]'(by omega)) T ∧
          E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
            ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨lvl, by omega⟩ ≡ T typ) →
      buildGenericParamsM.go (evalM kE ka ℓ fuel) fls kI.params i acc vctx s0 = .ok ((pAcc, pCtx), st') →
      StoreInv E ℓ st' ∧ pAcc.length = ι.nparams ∧
        VCtxRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) pCtx ∧
        EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (VEnv.mk fls pAcc) rls Subst.id := by
    intro rem
    induction rem with
    | zero =>
      intro i acc vctx s0 hrem hle hs0 hlen hvlen hacc hvctx hb
      have hi : i = kI.params.size := by omega
      subst hi
      unfold buildGenericParamsM.go at hb
      simp only [lt_irrefl, ↓reduceDIte] at hb
      obtain ⟨hpair, rfl⟩ := storeM_pure_eq_some hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      refine ⟨hs0, by omega, ⟨by omega, fun lvl hlt => hvctx lvl (by omega)⟩,
        EnvRep.mk (by simp [hls]) (fun j => by simpa using hdls j) (by simp; omega) fun idx hidx => ?_⟩
      simpa [Subst.id, hnp] using hacc idx (by omega)
    | succ rem ihR =>
      intro i acc vctx s0 hrem hle hs0 hlen hvlen hacc hvctx hb
      have hi_lt : i < kI.params.size := by omega
      unfold buildGenericParamsM.go at hb
      simp only [hi_lt, ↓reduceDIte] at hb
      obtain ⟨vty, s1, hev, hb⟩ := storeM_bind_eq_some hb
      have hs1 := ih.eval_inv hs0 hev
      have hρi : EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (VEnv.mk fls acc) rls (fun v : Var (0 + i) => .var ⟨v.val, by omega⟩) :=
        EnvRep.mk (by simp [hls]) (fun j => by simpa using hdls j) (by simp; omega) fun idx hidx => by
          have hfin : (⟨0 + i - 1 - idx, by omega⟩ : Var (0 + i)).val = i - 1 - idx := by simp
          have := hacc idx (by omega)
          simpa [hfin] using this
      have hentDen := hden.params.entries i (by omega)
      obtain ⟨rTy, hrTy, hdefTy⟩ := ih.eval hs0 hΓ₀ hentDen hρi hev
      have hi_np : i < ι.nparams := by omega
      have hvarTy : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
          .var ⟨i, hi_np⟩ : ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨i, hi_np⟩ :=
        hΓ₀.var ⟨i, hi_np⟩
      have hgetEq : ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨i, hi_np⟩ =
          (((E.get η).block.params.entry (Nat.zero_le (0 + i)) (by omega)).instL fun j => ⟦rls j⟧).subst
            (fun v : Var (0 + i) => .var ⟨v.val, by omega⟩) := by
        have h1 := Ctx.get_subst ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) Subst.id ⟨i, hi_np⟩ i hi_np rfl
        rw [Expr.subst_id, ← Ctx.entry_instL] at h1
        rw [h1]
        have haux : ∀ (a : Nat) (ha : a = i) (h1 : 0 ≤ a) (h2 : a < ι.nparams),
            (((E.get η).block.params.entry (Nat.zero_le i) hi_np).instL fun j => ⟦rls j⟧).subst
              (fun v : Var i => .var ⟨v.val, Nat.lt_trans v.isLt hi_np⟩) =
            (((E.get η).block.params.entry h1 h2).instL fun j => ⟦rls j⟧).subst
              (fun v : Var a => .var ⟨v.val, Nat.lt_trans v.isLt h2⟩) := by
          rintro _ rfl _ _; rfl
        exact haux (0 + i) (Nat.zero_add i) _ _
      obtain ⟨u, hu⟩ := hvarTy.regular
      have htyEq := hdefTy (.sort u) (hgetEq ▸ hu)
      have hnewRep : Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (.neutral (.var i) []) (.var ⟨i, hi_np⟩) :=
        .neutral (sp' := []) (.var hi_np) rfl (fun _ h => absurd h (by simp))
      refine ihR (i + 1) ((.neutral (.var i) []) :: acc) (vctx.push vty) s1 (by omega) (by omega) hs1
        (by simp [hlen]) (by simp [VCtx.push, hvlen]) (fun idx hidx => ?_) (fun lvl hlt => ?_) hb
      · cases idx with
        | zero => simpa using hnewRep
        | succ j =>
          have hj : j < i := by omega
          have hfin : (⟨i + 1 - 1 - (j + 1), by omega⟩ : Var ι.nparams) = ⟨i - 1 - j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [List.getElem_cons_succ, hfin]
          exact hacc j hj
      · by_cases hlt' : lvl < i
        · have hidx : (vctx.push vty).tys[lvl]'(by simp [VCtx.push, hvlen]; omega) =
              vctx.tys[lvl]'(by omega) := Array.getElem_push_lt (by omega)
          rw [hidx]; exact hvctx lvl hlt'
        · have hlvleq : lvl = i := by omega
          subst hlvleq
          have hidx : (vctx.push vty).tys[lvl]'(by simp [VCtx.push, hvlen]) = vty := by
            simpa [VCtx.push, hvlen] using Array.getElem_push_eq (xs := vctx.tys) (x := vty)
          rw [hidx]
          exact ⟨rTy, hrTy, hgetEq ▸ TypeEq.ofDefEq htyEq⟩
  exact hgo kI.params.size 0 [] VCtx.empty st (by omega) (Nat.zero_le _) hst rfl rfl
    (fun _ hi => by omega) (fun _ hi => by omega) hbuild

private theorem instSubst_noProj_lift_hρ {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {ρ₁ ρ₂ : Subst ζ ℓ k n}
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var k) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U) :
    ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx ζ ℓ (n + 1) p), E[Γ.snoc A ++ Δ] ⊢ ok →
      ∀ (v : Var (k + 1)) (U : Expr ζ ℓ p),
        E[Γ.snoc A ++ Δ] ⊢ Expr.wkLE hnp (ρ₁.lift v) : U →
        E[Γ.snoc A ++ Δ] ⊢ Expr.wkLE hnp (ρ₁.lift v) ≡ Expr.wkLE hnp (ρ₂.lift v) : U := by
  intro p hnp Δ hΓΔ v U hu₁
  cases v using Fin.lastCases with
  | last =>
    simp only [Subst.lift_last] at hu₁ ⊢
    exact hu₁
  | cast u =>
    simp only [Subst.lift_castSucc, Expr.wkLE_wk] at hu₁ ⊢
    have hΔ' : ∀ {q : Nat} (Δ' : Ctx ζ ℓ (n + 1) q), Γ.snoc A ++ Δ' = Γ ++ (Ctx.snoc .nil A ++ Δ') := by
      intro q Δ'
      induction Δ' with
      | nil => rfl
      | snoc _ _ ih => exact congrArg (Ctx.snoc · _) ih
    rw [hΔ' Δ] at hΓΔ hu₁ ⊢
    exact hρ p (Nat.le_of_succ_le hnp) (Ctx.snoc .nil A ++ Δ) hΓΔ u U hu₁

private abbrev InstSubstIH {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k : Nat}
    (fls : Array FLevel) (rls : Fin ℓ₀ → RawLevel ℓ)
    (subs : Array KExpr) (σ₀ : Subst ζ ℓ m k) (Γ₀ : Ctx ζ ℓ 0 k) (bound : Nat) : Prop :=
  ∀ {c : Nat} {e : KExpr} {e₀ : Expr ζ ℓ₀ (m + c)},
    sizeOf e < bound →
    e.noProj = true →
    KExpr.Denotes E ℓ₀ (m + c) e e₀ →
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ : Expr ζ ℓ (k + c)}
      {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n},
      (∀ i : Fin m, e₀.mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U) →
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ (k + c) (e.instSubst fls subs c) e₁ →
      (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U) →
      (∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
        ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩) →
      E[Γ] ⊢ e₁.subst ρ₁ : T →
      E[Γ] ⊢ e₁.subst ρ₁ ≡ ((e₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T

private theorem instSubst_defeq_ctor {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos s ci : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fls' : Array FLevel} {fps ffds frec : Array KExpr}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {hs : s < ι.nsorts} {hc : ci < ι.nctors ⟨s, hs⟩}
    {rls' : Fin ι.nlevels → RawLevel ℓ₀}
    {ps₀ : Fin ι.nparams → Expr ζ ℓ₀ (m + c)}
    {fds₀ : Fin (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nfields → Expr ζ ℓ₀ (m + c)}
    {rec₀ : Fin (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nrecFields → Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.ctor pos s ci fls' fps ffds frec).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls'.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls'[j.val]'(hls.symm ▸ j.isLt)) (rls' j))
    (hps : fps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ₀ (m + c) (fps[p.val]'(hps.symm ▸ p.isLt)) (ps₀ p))
    (hfds : ffds.size = (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nfields)
    (hdfds : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nfields, KExpr.Denotes E ℓ₀ (m + c) (ffds[f.val]'(hfds.symm ▸ f.isLt)) (fds₀ f))
    (hrec : frec.size = (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nrecFields)
    (hdrec : ∀ r : Fin (ι.ctors ⟨s, hs⟩ ⟨ci, hc⟩).nrecFields, KExpr.Denotes E ℓ₀ (m + c) (frec[r.val]'(hrec.symm ▸ r.isLt)) (rec₀ r))
    (hσ₀Ty : ∀ i : Fin m, (Expr.ctor η ⟨s, hs⟩ ⟨ci, hc⟩ (fun j => ⟦rls' j⟧) ps₀ fds₀ rec₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.ctor pos s ci fls' fps ffds frec).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.ctor pos s ci fls' fps ffds frec))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.ctor η ⟨s, hs⟩ ⟨ci, hc⟩ (fun j => ⟦rls' j⟧) ps₀ fds₀ rec₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | ctor hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hleq : ∀ j, _ = _ := fun j =>
    (hdls₁ j).unique (by
      have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
      simpa only [Array.getElem_map] using h)
  have hfn := funext fun j =>
    (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hfn]
  have hB := hE.inductiveWF η
  have ⟨ps₁', fds₁', rec₁', hps₁', hfds₁', hrec₁', _, hT₁⟩ := Defeq.ctor_inv ht₁
  have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
    have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.1 p.val (by simp [hps])
      simpa using h
    have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
      hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inl ⟨p, hm⟩))
    have hlt : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf (KExpr.ctor pos s ci fls' fps ffds frec) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show p.val < fps.size from hps.symm ▸ p.isLt)); simp_wf; omega
    have hd1 := hdps₁ p; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hps₁' p).trans (ih hlt hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
  have hfds' : ∀ f, E[Γ] ⊢ fds₁' f ≡ _ : _ := fun f => by
    have hf_np : (ffds[f.val]'(hfds.symm ▸ f.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.2 f.val (by simp [hfds])
      simpa using h
    have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
      hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inr ⟨f, hm⟩))
    have hlt : sizeOf (ffds[f.val]'(hfds.symm ▸ f.isLt)) < sizeOf (KExpr.ctor pos s ci fls' fps ffds frec) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show f.val < ffds.size from hfds.symm ▸ f.isLt)); simp_wf; omega
    have hd1 := hdfds₁ f; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hfds₁' f).trans (ih hlt hf_np (hdfds f) hment hΓ hd1 hρ hbase (hfds₁' f).right)
  have hrec' : ∀ r, E[Γ] ⊢ rec₁' r ≡ _ : _ := fun r => by
    have hr_np : (frec[r.val]'(hrec.symm ▸ r.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.2 r.val (by simp [hrec])
      simpa using h
    have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
      hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inr ⟨r, hm⟩)
    have hlt : sizeOf (frec[r.val]'(hrec.symm ▸ r.isLt)) < sizeOf (KExpr.ctor pos s ci fls' fps ffds frec) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show r.val < frec.size from hrec.symm ▸ r.isLt)); simp_wf; omega
    have hd1 := hdrec₁ r; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hrec₁' r).trans (ih hlt hr_np (hdrec r) hment hΓ hd1 hρ hbase (hrec₁' r).right)
  have hleft := Defeq.ctorDF hps₁' hfds₁' hrec₁'
    (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁' (fun g _ => hfds₁' g))
    (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁' hfds₁').choose_spec)
    (Defeq.indDF hps₁' fun i => hB.targetIndex_congr _ _ i hps₁' hfds₁')
  have hright := Defeq.ctorDF hps' hfds' hrec'
    (fun f => hB.ordinaryFieldExpr_congr _ _ f hps' (fun g _ => hfds' g))
    (fun f => (hB.recursiveFieldExpr_congr _ _ f hps' hfds').choose_spec)
    (Defeq.indDF hps' fun i => hB.targetIndex_congr _ _ i hps' hfds')
  exact hT₁.symm.conv (hleft.symm.trans hright)

private theorem instSubst_defeq_recr {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos : Nat}
    {sNat : Nat ⊕ Nat} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fls' : Array FLevel} {fl' : FLevel} {fps fms fmins fis : Array KExpr} {fmaj : KExpr}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {rls' : Fin ι.nlevels → RawLevel ℓ₀} {rl' : RawLevel ℓ₀}
    {ps₀ : Fin ι.nparams → Expr ζ ℓ₀ (m + c)}
    {ms₀ : ι.SortIdx → Expr ζ ℓ₀ (m + c)}
    {mins₀ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ₀ (m + c)}
    {is₀ : Fin (ι.allNindices s) → Expr ζ ℓ₀ (m + c)}
    {maj₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hs : sNat = ι.sortIdxToSum s)
    (hls : fls'.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls'[j.val]'(hls.symm ▸ j.isLt)) (rls' j))
    (hdl : FLevel.Denotes fl' rl')
    (hps : fps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ₀ (m + c) (fps[p.val]'(hps.symm ▸ p.isLt)) (ps₀ p))
    (hms : fms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, KExpr.Denotes E ℓ₀ (m + c) (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms₀ t))
    (hmins : fmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (ci : Fin (ι.allNctors t)), KExpr.Denotes E ℓ₀ (m + c) (fmins[ι.minorIdx t ci]'(hmins.symm ▸ ι.minorIdx_lt t ci)) (mins₀ t ci))
    (his : fis.size = ι.allNindices s)
    (hdis : ∀ i : Fin (ι.allNindices s), KExpr.Denotes E ℓ₀ (m + c) (fis[i.val]'(his.symm ▸ i.isLt)) (is₀ i))
    (hdmaj : KExpr.Denotes E ℓ₀ (m + c) fmaj maj₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.recr η s (fun j => ⟦rls' j⟧) ⟦rl'⟧ ps₀ ms₀ mins₀ is₀ maj₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.recr η s (fun j => ⟦rls' j⟧) ⟦rl'⟧ ps₀ ms₀ mins₀ is₀ maj₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | recr hlu₁ hs₁ hls₁ hdls₁ hdl₁ hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  have hseq := IndSig.sortIdxToSum_inj (hs.symm.trans hs₁)
  subst hseq
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hleq : ∀ j, _ = _ := fun j =>
    (hdls₁ j).unique (by
      have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
      simpa only [Array.getElem_map] using h)
  have hfn := funext fun j =>
    (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
  have hlEq :=
    (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hdl₁.unique (hdl.inst hfls hdfls))).trans (level_inst_mk _ _).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hfn, ← hlEq]
  have hB := hE.inductiveWF η
  have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁', hms₁', hmins₁', his₁', hmaj₁', hres₁', hT₁⟩ :=
    Defeq.recr_inv ht₁
  have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
    have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.1.1.1 p.val (by simp [hps])
      simpa using h
    have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
      hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hm⟩))))))
    have hlt : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show p.val < fps.size from hps.symm ▸ p.isLt)); simp_wf; omega
    have hd1 := hdps₁ p; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hps₁' p).trans (ih hlt hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
  have hms' : ∀ t, E[Γ] ⊢ ms₁' t ≡ _ : _ := fun t => by
    have ht_np : (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.1.1.2 (ι.motiveIdx t) (by simp [hms, ι.motiveIdx_lt t])
      simpa using h
    have hlt : sizeOf (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) < sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show ι.motiveIdx t < fms.size from hms.symm ▸ ι.motiveIdx_lt t)); simp_wf; omega
    have hd1 := hdms₁ t; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hms₁' t).trans (ih hlt ht_np (hdms t) (fun i hm => hσ₀Ty i (by
        simp [Expr.mentions, List.any_eq_true]
        cases t with
        | inl s₀ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s₀, hm⟩)))))
        | inr a₀ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a₀, hm⟩))))))
      hΓ hd1 hρ hbase (hms₁' t).right)
  have hmins' : ∀ t ci, E[Γ] ⊢ mins₁' t ci ≡ _ : _ := fun t ci => by
    have ht_np : (fmins[ι.minorIdx t ci]'(hmins.symm ▸ ι.minorIdx_lt t ci)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.1.2 (ι.minorIdx t ci) (by simp [hmins, ι.minorIdx_lt t ci])
      simpa using h
    have hlt : sizeOf (fmins[ι.minorIdx t ci]'(hmins.symm ▸ ι.minorIdx_lt t ci)) < sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show ι.minorIdx t ci < fmins.size from hmins.symm ▸ ι.minorIdx_lt t ci)); simp_wf; omega
    have hd1 := hdmins₁ t ci; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hmins₁' t ci).trans (ih hlt ht_np (hdmins t ci) (fun i hm => hσ₀Ty i (by
        simp [Expr.mentions, List.any_eq_true]
        cases t with
        | inl s₀ => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s₀, ci, hm⟩)))
        | inr a₀ => exact Or.inl (Or.inl (Or.inr ⟨a₀, ci, hm⟩))))
      hΓ hd1 hρ hbase (hmins₁' t ci).right)
  have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i => by
    have hi_np : (fis[i.val]'(his.symm ▸ i.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1.2 i.val (by simp [his])
      simpa using h
    have hment : ∀ j : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ j : U := fun j hm =>
      hσ₀Ty j (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inr ⟨i, hm⟩))
    have hlt : sizeOf (fis[i.val]'(his.symm ▸ i.isLt)) < sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show i.val < fis.size from his.symm ▸ i.isLt)); simp_wf; omega
    have hd1 := hdis₁ i; simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (his₁' i).trans (ih hlt hi_np (hdis i) hment hΓ hd1 hρ hbase (his₁' i).right)
  have hmajLt : sizeOf fmaj < sizeOf (KExpr.recr pos sNat fls' fl' fps fms fmins fis fmaj) := by simp_wf; omega
  have hmaj' :=
    hmaj₁'.trans (ih hmajLt hnoProj.2 hdmaj (fun j hm => hσ₀Ty j (by simp [Expr.mentions, hm]))
      hΓ hdmaj₁ hρ hbase hmaj₁'.right)
  have hres' := hB.motiveResult_congr s hΓ hps' (hms' s) his' hmaj'
  exact hT₁.symm.conv
    ((Defeq.recrDF hallowed hps₁' hms₁' hmins₁' his₁' hmaj₁' hres₁').symm.trans
      (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))

-- 17-case well-founded recursion over `KExpr.instSubst`
private theorem instSubst_defeq_quotLift {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fl₁' fl₂' : FLevel} {fα fr fβ ff fh fa : KExpr}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {rl₁ rl₂ : RawLevel ℓ₀}
    {α₀ r₀ β₀ f₀ h₀ a₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.quotLift pos fl₁' fl₂' fα fr fβ ff fh fa).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl₁ : FLevel.Denotes fl₁' rl₁) (hl₂ : FLevel.Denotes fl₂' rl₂)
    (hα : KExpr.Denotes E ℓ₀ (m + c) fα α₀) (hr : KExpr.Denotes E ℓ₀ (m + c) fr r₀)
    (hβ : KExpr.Denotes E ℓ₀ (m + c) fβ β₀) (hf : KExpr.Denotes E ℓ₀ (m + c) ff f₀)
    (hh : KExpr.Denotes E ℓ₀ (m + c) fh h₀) (ha : KExpr.Denotes E ℓ₀ (m + c) fa a₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α₀ r₀ β₀ f₀ h₀ a₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.quotLift pos fl₁' fl₂' fα fr fβ ff fh fa).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.quotLift pos fl₁' fl₂' fα fr fβ ff fh fa))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α₀ r₀ β₀ f₀ h₀ a₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @quotLift _ _ _ _ _ _ rl₁' rl₂' _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hl₁' hl₂' hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hlEq₁ : (⟦rl₁'⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl₁⟧ := by
    rw [hl₁'.unique (hl₁.inst hfls hdfls)]; exact (level_inst_mk rls rl₁).symm
  have hlEq₂ : (⟦rl₂'⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl₂⟧ := by
    rw [hl₂'.unique (hl₂.inst hfls hdfls)]; exact (level_inst_mk rls rl₂).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hlEq₁, ← hlEq₂]
  have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁', hr₁'', hβ₁', hf₁', hh₁', ha₁', hT₁⟩ := Defeq.quotLift_prem ht₁
  have hα' := hα₁'.trans (ih (by simp_wf; omega) hnoProj.1.1.1.1.1 hα
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
  have hr' := hr₁''.trans (ih (by simp_wf; omega) hnoProj.1.1.1.1.2 hr
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
  have hβ' := hβ₁'.trans (ih (by simp_wf; omega) hnoProj.1.1.1.2 hβ
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hβ₁ hρ hbase hβ₁'.right)
  have hf' := hf₁'.trans (ih (by simp_wf; omega) hnoProj.1.1.2 hf
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'.right)
  have hh' := hh₁'.trans (ih (by simp_wf; omega) hnoProj.1.2 hh
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hh₁ hρ hbase hh₁'.right)
  have ha' := ha₁'.trans (ih (by simp_wf; omega) hnoProj.2 ha
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
  exact hT₁.symm.conv
    ((Defeq.quotLiftDF hα₁' hr₁'' hβ₁' hf₁' hh₁' ha₁').symm.trans
      (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))

private theorem instSubst_defeq_quotInd {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fl' : FLevel} {fα fr fβ ff fa : KExpr}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {rl : RawLevel ℓ₀}
    {α₀ r₀ β₀ f₀ a₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.quotInd pos fl' fα fr fβ ff fa).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl' rl)
    (hα : KExpr.Denotes E ℓ₀ (m + c) fα α₀) (hr : KExpr.Denotes E ℓ₀ (m + c) fr r₀)
    (hβ : KExpr.Denotes E ℓ₀ (m + c) fβ β₀) (hf : KExpr.Denotes E ℓ₀ (m + c) ff f₀)
    (ha : KExpr.Denotes E ℓ₀ (m + c) fa a₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.quotInd η ⟦rl⟧ α₀ r₀ β₀ f₀ a₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.quotInd pos fl' fα fr fβ ff fa).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.quotInd pos fl' fα fr fβ ff fa))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.quotInd η ⟦rl⟧ α₀ r₀ β₀ f₀ a₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @quotInd _ _ _ _ _ rl₁ _ _ _ _ _ _ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ hβ₁ hf₁ ha₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
    rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hlEq]
  have ⟨α₁', r₁', β₁', f₁', a₁', hα₁', hr₁'', hβ₁', hf₁', ha₁', hres₁', hT₁⟩ := Defeq.quotInd_prem ht₁
  have hα' := hα₁'.trans (ih (by simp_wf; omega) hnoProj.1.1.1.1 hα
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
  have hr' := hr₁''.trans (ih (by simp_wf; omega) hnoProj.1.1.1.2 hr
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
  have hβ' := hβ₁'.trans (ih (by simp_wf; omega) hnoProj.1.1.2 hβ
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hβ₁ hρ hbase hβ₁'.right)
  have hf' := hf₁'.trans (ih (by simp_wf; omega) hnoProj.1.2 hf
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'.right)
  have ha' := ha₁'.trans (ih (by simp_wf; omega) hnoProj.2 ha
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
  have ⟨_, hm⟩ := hβ₁'.regular
  have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
  have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app _ _ : .prop :=
    .appDF hq hp hβ' ha' (hp.inst_congr ha')
  exact hT₁.symm.conv
    ((Defeq.quotIndDF hα₁' hr₁'' hβ₁' hf₁' ha₁' hres₁').symm.trans
      (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))

private theorem instSubst_defeq_letE {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {ft fv fb : KExpr} {t₀ v₀ : Expr ζ ℓ₀ (m + c)} {b₀ : Expr ζ ℓ₀ (m + c + 1)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (hnoProj : (KExpr.letE ft fv fb).noProj = true)
    (ht : KExpr.Denotes E ℓ₀ (m + c) ft t₀) (hv : KExpr.Denotes E ℓ₀ (m + c) fv v₀)
    (hb : KExpr.Denotes E ℓ₀ (m + c + 1) fb b₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.letE t₀ v₀ b₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.letE ft fv fb).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.letE ft fv fb))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.letE t₀ v₀ b₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @letE _ _ _ _ _ v₁ b₁ ht₁d hv₁d hb₁d =>
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  have ⟨B₁, ⟨_, hty₁⟩, hval₁, hinst₁, hA₁⟩ := Defeq.letE_inv ht₁ hΓ
  have hty := ih (by simp_wf; omega) hnoProj.1.1 ht
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase hty₁
  have hval := ih (by simp_wf; omega) hnoProj.1.2 hv
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hv₁d hρ hbase hval₁
  set ev₁ := v₁.subst ρ₁
  set ev₂ := ((v₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂
  have hρ' : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c + 1)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend ρ₁ ev₁) v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend ρ₁ ev₁) v) ≡ Expr.wkLE hnp ((Subst.extend ρ₂ ev₂) v) : U := by
    intro p hnp Δ hΓΔ v U hu₁
    cases v using Fin.lastCases with
    | last =>
      simp only [Subst.extend_last] at hu₁ ⊢
      exact Defeq.retype hE hΓΔ (Defeq.wkLE hnp Δ hval) hu₁
    | cast u =>
      simp only [Subst.extend_castSucc] at hu₁ ⊢
      exact hρ p hnp Δ hΓΔ u U hu₁
  obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
  have hbase' : ∃ (hkn' : k ≤ n) (Δ₀' : Ctx ζ ℓ k n),
      Γ = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, (Subst.extend ρ₂ ev₂) (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
    ⟨hkn, Δ₀, hΓeq, fun v => by
      change (Subst.extend ρ₂ ev₂) ((Ren.wkN c v).castSucc) = _
      rw [Subst.extend_castSucc, hρ₂base v]⟩
  have hinst₁' : E[Γ] ⊢ b₁.subst (Subst.extend ρ₁ ev₁) : B₁ := by
    simpa [Expr.inst_subst_lift] using hinst₁
  have hbody := ih (c := c + 1) (by simp_wf; omega) hnoProj.2 hb
    (fun i hm => hσ₀Ty i (by
      have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
      simp [Expr.mentions, h, hm]))
    hΓ hb₁d hρ' hbase' hinst₁'
  have hzeta₁ := WHRed.zeta_defeq hE hΓ ht₁
  have hbody' : E[Γ] ⊢ (b₁.subst ρ₁.lift).inst ev₁ ≡
      ((((b₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN (c + 1))).subst ρ₂.lift)).inst ev₂ : T := by
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift]
    exact hA₁.symm.conv hbody
  have hval₂ := Defeq.defeqDF hty hval.right
  have ⟨_, hTsort⟩ := hbody'.right.regular
  have hzeta₂ := Defeq.zeta hty.right hval₂ hTsort hbody'.right
  exact hzeta₁.trans (hbody'.trans hzeta₂.symm)

private theorem instSubst_defeq_bvar {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c idx : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (hsubs : subs.size = m)
    (hdsubs : ∀ i : Fin m, KExpr.Denotes E ℓ k (subs[i.val]'(hsubs.symm ▸ i.isLt)) (σ₀ i))
    (hidx : idx < m + c)
    (hσ₀Ty : ∀ i : Fin m, (Expr.var (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) : Expr ζ ℓ₀ (m + c)).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.bvar idx).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.var (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) : Expr ζ ℓ₀ (m + c)).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  by_cases hlt : idx < c
  · simp only [hlt, ↓reduceIte] at he₁
    cases he₁ with | bvar _ =>
    have hvar : (Expr.var (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) : Expr ζ ℓ₀ (m + c)) =
        .var (Fin.natAdd m ⟨c - 1 - idx, by omega⟩) := by
      congr 1; exact Fin.ext (by simp; omega)
    have hvarK : (⟨k + c - 1 - idx, by omega⟩ : Var (k + c)) =
        Fin.natAdd k ⟨c - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    rw [hvar]
    dsimp only [Expr.instL, Expr.subst]; rw [Subst.liftN_var, ← hvarK]
    simpa [Expr.wkLE_refl] using hρ n (Nat.le_refl n) .nil hΓ ⟨k + c - 1 - idx, by omega⟩ T
      (by simpa [Expr.wkLE_refl] using ht₁)
  · simp only [hlt, ↓reduceIte] at he₁
    have hidx' : idx - c < m := by omega
    have hidx'Sz : idx - c < subs.size := hsubs.symm ▸ hidx'
    simp only [hidx'Sz, ↓reduceDIte] at he₁
    let i : Fin m := ⟨m - 1 - (idx - c), by omega⟩
    have hget : subs[subs.size - 1 - (idx - c)] = subs[i.val]'(hsubs.symm ▸ i.isLt) := by
      congr 1; simp [i, hsubs]
    rw [hget] at he₁
    have hvar : (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) = Ren.wkN c i :=
      Fin.ext (by simp [Ren.wkN, i]; omega)
    rw [hvar] at hσ₀Ty ⊢
    have hment : (Expr.var (Ren.wkN c i) : Expr ζ ℓ₀ (m + c)).mentions (Ren.wkN c i) = true := by
      simp [Expr.mentions]
    obtain ⟨U, hU⟩ := hσ₀Ty i hment
    have hsub2 : ((Expr.var (Ren.wkN c i) : Expr ζ ℓ₀ (m + c)).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c) =
        (σ₀ i).wkN c := by
      dsimp only [Expr.instL, Expr.subst]
      exact Subst.liftN_castAdd σ₀ i c
    rw [hsub2]
    obtain ⟨hkn, Δ₀, rfl, hρ₂base⟩ := hbase
    have hwkEq : ((σ₀ i).wkN c).subst ρ₂ = Expr.wkLE hkn (σ₀ i) := by
      rw [Expr.wkN_eq_rename, Expr.rename_subst, Expr.wkLE, ← Expr.subst_id ((σ₀ i).rename _), Expr.rename_subst]
      congr 1; funext v; exact hρ₂base v
    have ht₂ : E[Γ₀ ++ Δ₀] ⊢ ((σ₀ i).wkN c).subst ρ₂ : Expr.wkLE hkn U := by
      rw [hwkEq]; exact Defeq.wkLE hkn Δ₀ hU
    have he₂ : KExpr.Denotes E ℓ (k + c) ((subs[i.val]'(hsubs.symm ▸ i.isLt)).lift 0 c) ((σ₀ i).wkN c) := by
      have h := KExpr.lift_denotes (c := 0) (d := c) (hdsubs i)
      simpa [Ren.liftN, Expr.wkN_eq_rename] using h
    have hcoh := KExpr.Denotes.subst_coherent hE he₁ he₂ hΓ (ls := Level.param)
      (fun p hnp Δ hΓΔ v U₁ _ hu₁ _ => hρ p hnp Δ hΓΔ v U₁ hu₁)
      (by rw [Expr.instL_param]; exact ht₁)
      (by rw [Expr.instL_param]; exact ht₂)
    simpa [Expr.instL_param] using hcoh

private theorem instSubst_defeq_ind {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos s : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fls' : Array FLevel} {fps fis : Array KExpr}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {hs : s < ι.nsorts}
    {rls' : Fin ι.nlevels → RawLevel ℓ₀}
    {ps₀ : Fin ι.nparams → Expr ζ ℓ₀ (m + c)}
    {is₀ : Fin (ι.nindices ⟨s, hs⟩) → Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.ind pos s fls' fps fis).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls'.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls'[j.val]'(hls.symm ▸ j.isLt)) (rls' j))
    (hps : fps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ₀ (m + c) (fps[p.val]'(hps.symm ▸ p.isLt)) (ps₀ p))
    (his : fis.size = ι.nindices ⟨s, hs⟩)
    (hdis : ∀ i : Fin (ι.nindices ⟨s, hs⟩), KExpr.Denotes E ℓ₀ (m + c) (fis[i.val]'(his.symm ▸ i.isLt)) (is₀ i))
    (hσ₀Ty : ∀ i : Fin m, (Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls' j⟧) ps₀ is₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.ind pos s fls' fps fis).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.ind pos s fls' fps fis))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls' j⟧) ps₀ is₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hleq : ∀ j, _ = _ := fun j =>
    (hdls₁ j).unique (by
      have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
      simpa only [Array.getElem_map] using h)
  have hfn := funext fun j =>
    (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hfn]
  have ⟨ps₁', is₁', hps₁', his₁', hT₁⟩ := Defeq.ind_inv ht₁
  have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
    have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.1 p.val (by simp [hps])
      simpa using h
    have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
      hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl ⟨p, hm⟩)
    have hlt : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf (KExpr.ind pos s fls' fps fis) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show p.val < fps.size from hps.symm ▸ p.isLt)); simp_wf; omega
    have hd1 := hdps₁ p
    simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (hps₁' p).trans (ih hlt hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
  have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i => by
    have hi_np : (fis[i.val]'(his.symm ▸ i.isLt)).noProj = true := by
      have h := Array.all_eq_true.mp hnoProj.2 i.val (by simp [his])
      simpa using h
    have hment : ∀ j : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ j : U := fun j hm =>
      hσ₀Ty j (by simp [Expr.mentions, List.any_eq_true]; exact Or.inr ⟨i, hm⟩)
    have hlt : sizeOf (fis[i.val]'(his.symm ▸ i.isLt)) < sizeOf (KExpr.ind pos s fls' fps fis) := by
      have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show i.val < fis.size from his.symm ▸ i.isLt)); simp_wf; omega
    have hd1 := hdis₁ i
    simp only [Array.getElem_map, Array.getElem_attach] at hd1
    exact (his₁' i).trans (ih hlt hi_np (hdis i) hment hΓ hd1 hρ hbase (his₁' i).right)
  exact hT₁.symm.conv ((Defeq.indDF hps₁' his₁').symm.trans (Defeq.indDF hps' his'))

private theorem instSubst_defeq_lam {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {ft fb : KExpr} {t₀ : Expr ζ ℓ₀ (m + c)} {b₀ : Expr ζ ℓ₀ (m + c + 1)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hnoProj : (KExpr.lam ft fb).noProj = true)
    (ht : KExpr.Denotes E ℓ₀ (m + c) ft t₀) (hb : KExpr.Denotes E ℓ₀ (m + c + 1) fb b₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.lam t₀ b₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.lam ft fb).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.lam ft fb))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.lam t₀ b₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @lam _ _ _ t₁' _ ht₁d hb₁d =>
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  have ⟨_, hb₁', hchain₁⟩ := ht₁.lam_inv hΓ
  have ⟨_, hpi₁⟩ := hchain₁.right
  have ⟨ht₁'@⟨_, ht₁''⟩, _⟩ := hpi₁.forallE_inv
  have hD := ih (by simp_wf; omega) hnoProj.1 ht
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase ht₁''
  have hΓ' : E[Γ.snoc (t₁'.subst ρ₁)] ⊢ ok := hΓ.snoc ht₁'
  obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
  have hbase' : ∃ (hkn' : k ≤ n + 1) (Δ₀' : Ctx ζ ℓ k (n + 1)),
      Γ.snoc (t₁'.subst ρ₁) = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, ρ₂.lift (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
    ⟨Nat.le_succ_of_le hkn, Δ₀.snoc (t₁'.subst ρ₁), by rw [hΓeq]; rfl, fun v => by
      change ρ₂.lift ((Ren.wkN c v).castSucc) = _
      rw [Subst.lift_castSucc, hρ₂base v]
      dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]; simp only [Nat.lt_of_lt_of_le v.isLt hkn, ↓reduceDIte]; rfl⟩
  have hB := ih (c := c + 1) (by simp_wf; omega) hnoProj.2 hb
    (fun i hm => hσ₀Ty i (by
      have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
      simp [Expr.mentions, h, hm]))
    hΓ' hb₁d (instSubst_noProj_lift_hρ hρ) hbase' hb₁'
  have ⟨_, htb⟩ := hb₁'.regular
  exact hchain₁.symm.conv (Defeq.lamDF hD htb (Defeq.snocConv hD htb) hB (Defeq.snocConv hD hB))

private theorem instSubst_defeq_forallE {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {ft fb : KExpr} {t₀ : Expr ζ ℓ₀ (m + c)} {b₀ : Expr ζ ℓ₀ (m + c + 1)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hnoProj : (KExpr.forallE ft fb).noProj = true)
    (ht : KExpr.Denotes E ℓ₀ (m + c) ft t₀) (hb : KExpr.Denotes E ℓ₀ (m + c + 1) fb b₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.forallE t₀ b₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.forallE ft fb).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.forallE ft fb))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.forallE t₀ b₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @forallE _ _ _ t₁' _ ht₁d hb₁d =>
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  have ⟨l₁, u₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
  have hD := ih (by simp_wf; omega) hnoProj.1 ht
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase hD₁
  have hΓ' : E[Γ.snoc (t₁'.subst ρ₁)] ⊢ ok := hΓ.snoc ⟨_, hD₁⟩
  obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
  have hbase' : ∃ (hkn' : k ≤ n + 1) (Δ₀' : Ctx ζ ℓ k (n + 1)),
      Γ.snoc (t₁'.subst ρ₁) = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, ρ₂.lift (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
    ⟨Nat.le_succ_of_le hkn, Δ₀.snoc (t₁'.subst ρ₁), by rw [hΓeq]; rfl, fun v => by
      change ρ₂.lift ((Ren.wkN c v).castSucc) = _
      rw [Subst.lift_castSucc, hρ₂base v]
      dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]; simp only [Nat.lt_of_lt_of_le v.isLt hkn, ↓reduceDIte]; rfl⟩
  have hB := ih (c := c + 1) (by simp_wf; omega) hnoProj.2 hb
    (fun i hm => hσ₀Ty i (by
      have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
      simp [Expr.mentions, h, hm]))
    hΓ' hb₁d (instSubst_noProj_lift_hρ hρ) hbase' hB₁
  exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConv hD hB))

private theorem instSubst_defeq_const {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos nlevels : Nat}
    {kind : ConstKind} {η : Head ζ (.const kind nlevels)}
    {fls fls' : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ} {rls' : Fin nlevels → RawLevel ℓ₀}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ : Ctx ζ ℓ 0 n}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hlu : ζ.lookup pos = some ⟨.const kind nlevels, η⟩)
    (hsz : fls'.size = nlevels)
    (hdrls : ∀ j : Fin nlevels, FLevel.Denotes (fls'[j.val]'(hsz.symm ▸ j.isLt)) (rls' j))
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.const pos fls').instSubst fls subs c) e₁)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.const η fun j => (⟦rls' j⟧ : Level ℓ₀)).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @const _ _ _ _ _ _ rls₁ hlu₁ hsz₁ hdrls₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  have hleq : ∀ j : Fin nlevels, rls₁ j = (rls' j).inst rls := fun j =>
    (hdrls₁ j).unique (by
      have h : FLevel.Denotes ((fls'[j.val]'(hsz.symm ▸ j.isLt)).inst fls) ((rls' j).inst rls) :=
        (hdrls j).inst hfls hdfls
      simpa only [Array.getElem_map] using h)
  have hfn : (fun j => (⟦rls₁ j⟧ : Level ℓ)) = fun j => Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rls' j⟧ :=
    funext fun j => (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk rls (rls' j)).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rwa [← hfn]

private theorem instSubst_defeq_quot {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ} {rl : RawLevel ℓ₀}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fl' : FLevel} {fα fr : KExpr} {α₀ r₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.quot pos fl' fα fr).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl' rl)
    (hα : KExpr.Denotes E ℓ₀ (m + c) fα α₀) (hr : KExpr.Denotes E ℓ₀ (m + c) fr r₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.quot η ⟦rl⟧ α₀ r₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.quot pos fl' fα fr).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.quot pos fl' fα fr))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.quot η ⟦rl⟧ α₀ r₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @quot _ _ _ _ _ rl₁ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
    rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hlEq]
  have ⟨hαt₁, hrt₁⟩ := Defeq.quot_formation_inv ht₁
  have hα' := ih (by simp_wf; omega) hnoProj.1 hα
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hαt₁
  have hr' := ih (by simp_wf; omega) hnoProj.2 hr
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hrt₁
  exact ht₁.quot_inv.symm.conv (.quotDF hα' hr')

private theorem instSubst_defeq_quotMk {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ} {rl : RawLevel ℓ₀}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {fl' : FLevel} {fα fr fa : KExpr} {α₀ r₀ a₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hnoProj : (KExpr.quotMk pos fl' fα fr fa).noProj = true)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl' rl)
    (hα : KExpr.Denotes E ℓ₀ (m + c) fα α₀) (hr : KExpr.Denotes E ℓ₀ (m + c) fr r₀)
    (ha : KExpr.Denotes E ℓ₀ (m + c) fa a₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.quotMk η ⟦rl⟧ α₀ r₀ a₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.quotMk pos fl' fα fr fa).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.quotMk pos fl' fα fr fa))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.quotMk η ⟦rl⟧ α₀ r₀ a₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | @quotMk _ _ _ _ _ rl₁ _ _ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ ha₁ =>
  cases Option.some.inj (hlu.symm.trans hlu₁)
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
    rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  rw [← hlEq]
  have ⟨α₁', r₁', a₁', hα₁', hr₁'', ha₁', hT₁⟩ := Defeq.quotMk_prem ht₁
  have hα' := hα₁'.trans (ih (by simp_wf; omega) hnoProj.1.1 hα
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
  have hr' := hr₁''.trans (ih (by simp_wf; omega) hnoProj.1.2 hr
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
  have ha' := ha₁'.trans (ih (by simp_wf; omega) hnoProj.2 ha
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
  exact hT₁.symm.conv ((Defeq.quotMkDF hα₁' hr₁'' ha₁').symm.trans (Defeq.quotMkDF hα' hr' ha'))

private theorem instSubst_defeq_strLit {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c : Nat}
    {sp : KStrPos} {str : String}
    {ηNat : Head ζ (.inductive Nat.sig)} {ηList : Head ζ (.inductive List.sig)}
    {ηChar : Head ζ (.inductive Char.sig)}
    {ηOfNat : Head ζ (.const .def 0)} {ηOfList : Head ζ (.const .def 0)}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ : Ctx ζ ℓ 0 n}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hN : ζ.lookup sp.natPos = some ⟨.inductive Nat.sig, ηNat⟩)
    (hL : ζ.lookup sp.listPos = some ⟨.inductive List.sig, ηList⟩)
    (hC : ζ.lookup sp.charPos = some ⟨.inductive Char.sig, ηChar⟩)
    (hON : ζ.lookup sp.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩)
    (hOL : ζ.lookup sp.stringOfListPos = some ⟨.const .def 0, ηOfList⟩)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.strLit sp str).instSubst fls subs c) e₁)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₀ (m + c)).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
  cases Option.some.inj (hN.symm.trans hN₁)
  cases Option.some.inj (hL.symm.trans hL₁)
  cases Option.some.inj (hC.symm.trans hC₁)
  cases Option.some.inj (hON.symm.trans hON₁)
  cases Option.some.inj (hOL.symm.trans hOL₁)
  have hsub : ∀ {a b : Nat} (σ : Subst ζ ℓ a b),
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ a).subst σ =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := fun σ => by
    unfold Expr.strLit Expr.stringOfList
    dsimp only [Expr.subst]; rw [Expr.charList_subst]
  have hcl : Expr.instL (fun j => (⟦rls j⟧ : Level ℓ))
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₀ (m + c)) =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
    unfold Expr.strLit Expr.stringOfList
    change (((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList)) : Expr ζ ℓ₀ (m + c)){fun j => (⟦rls j⟧ : Level ℓ)} = _
    rw [Expr.instL_app, Expr.charList_instL]
    dsimp only [InstLevel.inst, Expr.instL]; congr 1; congr 1; exact funext fun i => i.elim0
  rw [hcl, hsub, hsub, hsub]
  rwa [hsub] at ht₁

private theorem instSubst_defeq_app {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k} {Γ₀ : Ctx ζ ℓ 0 k} {Γ : Ctx ζ ℓ 0 n}
    {ff fa : KExpr} {f₀ a₀ : Expr ζ ℓ₀ (m + c)}
    {e₁ : Expr ζ ℓ (k + c)} {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hnoProj : (KExpr.app ff fa).noProj = true)
    (hf : KExpr.Denotes E ℓ₀ (m + c) ff f₀) (ha : KExpr.Denotes E ℓ₀ (m + c) fa a₀)
    (hσ₀Ty : ∀ i : Fin m, (Expr.app f₀ a₀).mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) ((KExpr.app ff fa).instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T)
    (ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf (KExpr.app ff fa))) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ (((Expr.app f₀ a₀).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  rw [KExpr.instSubst] at he₁
  cases he₁ with | app hf₁ ha₁ =>
  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
  dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
  have ⟨_, _, hf₁', ha₁', hT₁⟩ := ht₁.app_inv
  have hfg := ih (by simp_wf; omega) hnoProj.1 hf
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'
  have hab := ih (by simp_wf; omega) hnoProj.2 ha
    (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'
  have ⟨_, hpi⟩ := hf₁'.regular
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hpi.forallE_inv
  exact hT₁.symm.conv (Defeq.appDF ht ht' hfg hab (ht'.inst_congr hab))

private theorem instSubst_defeq_of_left_typed_aux {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k}
    (hE : EnvWF E)
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsubs : subs.size = m)
    (hdsubs : ∀ i : Fin m, KExpr.Denotes E ℓ k (subs[i.val]'(hsubs.symm ▸ i.isLt)) (σ₀ i))
    {Γ₀ : Ctx ζ ℓ 0 k} :
    ∀ (N : Nat) {c : Nat} {e : KExpr} {e₀ : Expr ζ ℓ₀ (m + c)},
      sizeOf e ≤ N →
      e.noProj = true →
      KExpr.Denotes E ℓ₀ (m + c) e e₀ →
      ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ : Expr ζ ℓ (k + c)}
        {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n},
        (∀ i : Fin m, e₀.mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U) →
        E[Γ] ⊢ ok →
        KExpr.Denotes E ℓ (k + c) (e.instSubst fls subs c) e₁ →
        (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
          ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
            E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
            E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U) →
        (∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
          ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩) →
        E[Γ] ⊢ e₁.subst ρ₁ : T →
        E[Γ] ⊢ e₁.subst ρ₁ ≡ ((e₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  intro N
  induction N with
  | zero =>
    intro c e e₀ hle
    cases e <;> simp at hle
  | succ N ihN =>
    intro c e e₀ hle hnoProj he₀ n Γ e₁ ρ₁ ρ₂ T hσ₀Ty hΓ he₁ hρ hbase ht₁
    have ih : InstSubstIH (E := E) fls rls subs σ₀ Γ₀ (sizeOf e) :=
      fun hlt => ihN (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle))
    cases he₀ with
    | bvar hidx =>
      exact instSubst_defeq_bvar hE hsubs hdsubs hidx hσ₀Ty hΓ he₁ hρ hbase ht₁
    | @sort _ _ rl hrl =>
      rw [KExpr.instSubst] at he₁
      cases he₁ with | sort hrl₁ =>
      have heq := hrl₁.unique (hrl.inst hfls hdfls)
      subst heq
      dsimp only [Expr.instL, Expr.subst] at ht₁ ⊢
      rw [level_inst_mk rls rl]
      exact ht₁
    | const hlu hsz hdrls =>
      exact instSubst_defeq_const hfls hdfls hlu hsz hdrls he₁ ht₁
    | @head _ _ H hkh =>
      rw [KExpr.instSubst] at he₁
      cases he₁ with | head hkh₁ =>
      have hHeq := hkh₁.unique (hkh.instL hfls hdfls)
      have h1 : Expr.instL (fun j => (⟦rls j⟧ : Level ℓ)) (H.term.wkClosed (n := m + c)) =
          (H.instL fun j => ⟦rls j⟧).term.wkClosed := by
        change (H.term.wkClosed (n := m + c)){fun j => (⟦rls j⟧ : Level ℓ)} = _
        rw [Expr.wkClosed_instL, HeadSpec.term_instL]
      rw [h1, Expr.wkClosed_subst, Expr.wkClosed_subst, Expr.wkClosed_subst, hHeq]
      rw [Expr.wkClosed_subst, hHeq] at ht₁
      exact ht₁
    | ind hs hlu hls hdls hps hdps his hdis =>
      exact instSubst_defeq_ind hfls hdfls hnoProj hlu hls hdls hps hdps his hdis hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      exact instSubst_defeq_ctor hE hfls hdfls hnoProj hlu hls hdls hps hdps hfds hdfds hrec hdrec
        hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | recr hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      exact instSubst_defeq_recr hE hfls hdfls hnoProj hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj
        hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | quot hlu hl hα hr =>
      exact instSubst_defeq_quot hfls hdfls hnoProj hlu hl hα hr hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | quotMk hlu hl hα hr ha =>
      exact instSubst_defeq_quotMk hfls hdfls hnoProj hlu hl hα hr ha hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | quotLift hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      exact instSubst_defeq_quotLift hfls hdfls hnoProj hlu hl₁ hl₂ hα hr hβ hf hh ha
        hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | quotInd hlu hl hα hr hβ hf ha =>
      exact instSubst_defeq_quotInd hfls hdfls hnoProj hlu hl hα hr hβ hf ha
        hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | @natLit _ _ _ ηNat hlu =>
      rw [KExpr.instSubst] at he₁
      cases he₁ with | natLit hlu₁ =>
      cases Option.some.inj (hlu.symm.trans hlu₁)
      rw [show Expr.instL (fun j => (⟦rls j⟧ : Level ℓ)) (Expr.natLit ηNat _) = Expr.natLit ηNat _ from
        Expr.natLit_instL _ ηNat _, Expr.natLit_subst, Expr.natLit_subst, Expr.natLit_subst]
      rwa [Expr.natLit_subst] at ht₁
    | strLit hN hL hC hON hOL =>
      exact instSubst_defeq_strLit hN hL hC hON hOL he₁ ht₁
    | proj =>
      simp [KExpr.noProj] at hnoProj
    | app hf ha =>
      exact instSubst_defeq_app hnoProj hf ha hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | lam ht hb =>
      exact instSubst_defeq_lam hnoProj ht hb hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | forallE ht hb =>
      exact instSubst_defeq_forallE hnoProj ht hb hσ₀Ty hΓ he₁ hρ hbase ht₁ ih
    | letE ht hv hb =>
      exact instSubst_defeq_letE hE hnoProj ht hv hb hσ₀Ty hΓ he₁ hρ hbase ht₁ ih

private theorem instSubst_defeq_of_left_typed {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k}
    (hE : EnvWF E)
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsubs : subs.size = m)
    (hdsubs : ∀ i : Fin m, KExpr.Denotes E ℓ k (subs[i.val]'(hsubs.symm ▸ i.isLt)) (σ₀ i))
    {Γ₀ : Ctx ζ ℓ 0 k}
    {c : Nat} {e : KExpr} {e₀ : Expr ζ ℓ₀ (m + c)}
    (hnoProj : e.noProj = true)
    (he₀ : KExpr.Denotes E ℓ₀ (m + c) e e₀)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ : Expr ζ ℓ (k + c)}
    {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hσ₀Ty : ∀ i : Fin m, e₀.mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) (e.instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ ((e₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T :=
  instSubst_defeq_of_left_typed_aux hE hfls hdfls hsubs hdsubs (sizeOf e) (Nat.le_refl _)
    hnoProj he₀ hσ₀Ty hΓ he₁ hρ hbase ht₁

private theorem checkGenericProj_sound_inl {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {kI : KInductive} {pu p : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {kc : KCtor} {f : Fin (ι.ctors s c).nfields}
    {baseTy mb : KExpr} {nf : Nat} {flExp? : Option FLevel}
    {mb' : Expr ζ ℓ (ι.nparams + 1)} {flV : FLevel} {rlV : RawLevel ℓ}
    (hE : EnvWF E)
    (hpuBlk : (E.get ηU).block = PUnit.block)
    (hluU : ζ.lookup pu = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hcden : KCtor.Denotes E η kc ((E.get η).block.ctors s c))
    (hcUnique : ∀ d : Fin (ι.nctors s), d = c)
    (hnp : kI.params.size = ι.nparams)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hΓ₁ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)] ⊢ ok)
    (hps₀ : ∀ q : Fin ι.nparams, E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q :
      (E.get η).block.paramType (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id q)
    (ihF : ∀ (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields),
      checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) = some true →
      ∃ v : Level ℓ, GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
        match fieldIdx with
        | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
        | .inr _ => True)
    (hflExpB : (match flExp? with | some flExp => kLevelEq ℓ flV flExp | none => true) = true)
    (hbi : (kc.ordinary[f.val]?.map fun fd => (fd.type, f.val, some (fd.level.inst fls))) = some (baseTy, nf, flExp?))
    (hnpB : baseTy.noProj = true)
    (hmb : kProjMotiveBody pu p s.val kI kc fls (.inl f.val) = some mb)
    (hearlB : listAllOpt (fun j =>
      if baseTy.mentions (nf - 1 - j) then
        checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
      else some true) (List.range nf) = some true)
    (hflV : FLevel.Denotes flV rlV)
    (hmbDen' : KExpr.Denotes E ℓ (ι.nparams + 1) mb mb')
    (hmbSort : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)] ⊢ mb' : .sort ⟦rlV⟧)
    (hrecAllow : (E.get η).block.RecAllowed (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rlV⟧) :
    ∃ v : Level ℓ,
      GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v (.inl f) ∧
      v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)} := by
  let Γ₁ : Ctx ζ ℓ 0 (ι.nparams + 1) :=
    (E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
  have hvarLast : KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar 0) (.var (Fin.last ι.nparams)) := by
    have hfin : (Fin.last ι.nparams : Var (ι.nparams + 1)) = ⟨ι.nparams + 1 - 1 - 0, by omega⟩ := Fin.ext (by simp)
    rw [hfin]; exact .bvar (by omega)
  have hpsDen : ∀ q : Fin ι.nparams,
      KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar (kI.params.size - q.val))
        ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk := fun q => by
    have hwk : ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk =
        .var ⟨ι.nparams + 1 - 1 - (kI.params.size - q.val), by omega⟩ := by
      dsimp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      simp only [q.isLt, ↓reduceDIte]
      congr 1; apply Fin.ext; simp [hnp]; omega
    rw [hwk]; exact .bvar (by omega)
  have hpsTy₁ : ∀ q : Fin ι.nparams, ∃ U, E[Γ₁] ⊢ ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk : U :=
    fun q => ⟨_, (hps₀ q).wk _⟩
  have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
  simp only [Array.getElem?_eq_getElem hf_lt, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hbi
  obtain ⟨rfl, rfl, rfl⟩ := hbi
  have hfdDen := (hcden.ordinary f).type
  have hearlier : ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
      ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
      GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
        (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j) := by
    intro j hj hment
    have hmentK : kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) = true := by
      have hm := KExpr.mentions_denotes hnpB hfdDen (show f.val - 1 - j.val < ι.nparams + f.val by omega)
      have hfin : (⟨ι.nparams + f.val - 1 - (f.val - 1 - j.val), by omega⟩ : Var (ι.nparams + f.val)) =
          ⟨ι.nparams + j.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hfin] at hm; exact hm.trans hment
    have hall := listAllOpt_eq_some_true hearlB j.val (List.mem_range.mpr hj)
    simp only [hmentK, ↓reduceIte] at hall
    obtain ⟨vj, hOKj, hvj⟩ := ihF (.inl j) hall
    rwa [hvj] at hOKj
  -- Check `mb` equals the `instSubst` form
  have hmbEq : mb = kc.ordinary[f.val].type.instSubst fls
      ((Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
        (Array.ofFn fun j : Fin f.val =>
          if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
            KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
          else .bvar 0)) 0 := by
    simp only [kProjMotiveBody, Array.getElem?_eq_getElem hf_lt,
      Option.map_some, Option.bind_some, hnpB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at hmb
    exact hmb.symm
  let subs := (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
    (Array.ofFn fun j : Fin f.val =>
      if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
        KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
      else .bvar 0)
  let σ₀ : Subst ζ ℓ (ι.nparams + f.val) (ι.nparams + 1) :=
    Fin.append (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
      (fun j : Fin f.val =>
        if (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ then
          canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
            (((E.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level{fun k => (⟦rls k⟧ : Level ℓ)}
            (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
            (.inl ⟨j.val, by omega⟩) (.var (Fin.last ι.nparams))
        else .var (Fin.last ι.nparams))
  have hsubsSz : subs.size = ι.nparams + f.val := by simp [subs, hnp]
  have hdsubs : ∀ i : Fin (ι.nparams + f.val),
      KExpr.Denotes E ℓ (ι.nparams + 1) (subs[i.val]'(hsubsSz.symm ▸ i.isLt)) (σ₀ i) := by
    intro i
    cases i using Fin.addCases with
    | left q =>
      have hlt : q.val < (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size := by
        simp [hnp]
      simp only [subs, σ₀, Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
      exact hpsDen q
    | right j =>
      have hge : (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size ≤
          ι.nparams + j.val := by simp [hnp]
      simp only [subs, σ₀, Fin.append_right, Fin.val_natAdd]
      rw [Array.getElem_append_right hge]
      simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
      have hmentEq : kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) =
          (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ := by
        have hm := KExpr.mentions_denotes hnpB hfdDen (show f.val - 1 - j.val < ι.nparams + f.val by omega)
        have hfin : (⟨ι.nparams + f.val - 1 - (f.val - 1 - j.val), by omega⟩ : Var (ι.nparams + f.val)) =
            ⟨ι.nparams + j.val, by omega⟩ := Fin.ext (by simp; omega)
        rwa [hfin] at hm
      rw [hmentEq]
      split
      · rename_i hment
        exact .proj s.isLt hi hluU hlu rfl (hearlier ⟨j.val, by omega⟩ j.isLt hment) hvarLast
      · exact hvarLast
  have hσ₀Ty : ∀ i : Fin (ι.nparams + f.val),
      (((E.get η).block.ctors s c).ordinary f).type.mentions (Ren.wkN 0 i) = true →
      ∃ U, E[Γ₁] ⊢ σ₀ i : U := by
    intro i hm
    have hm' : (((E.get η).block.ctors s c).ordinary f).type.mentions i = true := hm
    cases i using Fin.addCases with
    | left q => simpa [σ₀, Fin.append_left] using hpsTy₁ q
    | right j =>
      have hment : (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
        simpa [Fin.natAdd] using hm'
      simp only [σ₀, Fin.append_right, hment, ↓reduceIte]
      exact ⟨_, (hearlier ⟨j.val, by omega⟩ j.isLt hment).generic_hasType hE⟩
  have hcoh := instSubst_defeq_of_left_typed (c := 0) (Γ₀ := Γ₁)
    hE hls hdls hsubsSz hdsubs hnpB hfdDen hσ₀Ty hΓ₁ (hmbEq ▸ hmbDen')
    (fun _ _ _ _ _ _ hu => hu)
    ⟨Nat.le_refl _, .nil, rfl, fun _ => rfl⟩
    (by change E[Γ₁] ⊢ mb'.subst Subst.id : _; rw [Expr.subst_id]; exact hmbSort)
  have hmotive : E[Γ₁] ⊢
      canonicalProjMotive E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id (.inl f) : .sort ⟦rlV⟧ := by
    rw [canonicalProjMotive, canonicalOrdProjMotive]
    have hsid : ∀ e : Expr ζ ℓ (ι.nparams + 1), e.subst Expr.var = e := Expr.subst_id
    rw [hsid, hsid] at hcoh
    exact hcoh.right
  obtain ⟨rlF, hrlF, hlfEq⟩ := (hcden.ordinary f).level
  have hvlEq : (⟦rlV⟧ : Level ℓ) =
      (((E.get η).block.ctors s c).ordinary f).level{fun k => (⟦rls k⟧ : Level ℓ)} := by
    have h1 := kLevelEq_sound hflExpB hflV (hrlF.inst hls hdls)
    rw [h1, ← hlfEq]; exact (level_inst_mk _ rlF).symm
  exact ⟨⟦rlV⟧, GenericProjOK.mk_of_earlier hE hpuBlk hcUnique hrecAllow hmotive hearlier, hvlEq⟩

private theorem checkGenericProj_sound_inr {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {kI : KInductive} {pu p : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {kc : KCtor} {r : Fin (ι.ctors s c).nrecFields}
    {baseTy mb : KExpr} {nf : Nat} {flExp? : Option FLevel}
    {mb' : Expr ζ ℓ (ι.nparams + 1)} {rlV : RawLevel ℓ}
    (hE : EnvWF E)
    (hpuBlk : (E.get ηU).block = PUnit.block)
    (hluU : ζ.lookup pu = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hcden : KCtor.Denotes E η kc ((E.get η).block.ctors s c))
    (hcUnique : ∀ d : Fin (ι.nctors s), d = c)
    (hkc : kc = (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'((hden.ctorsRow s).symm ▸ c.isLt))
    (hnp : kI.params.size = ι.nparams)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hΓ₁ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)] ⊢ ok)
    (hps₀ : ∀ q : Fin ι.nparams, E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q :
      (E.get η).block.paramType (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id q)
    (ihF : ∀ (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields),
      checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) = some true →
      ∃ v : Level ℓ, GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
        match fieldIdx with
        | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
        | .inr _ => True)
    (hbi : (kc.recursive[r.val]?.map fun krf =>
      (kRecFieldTypeExpr p kI kc.ordinary.size krf, kc.ordinary.size, none)) = some (baseTy, nf, flExp?))
    (hnpB : baseTy.noProj = true)
    (hmb : kProjMotiveBody pu p s.val kI kc fls (.inr r.val) = some mb)
    (hearlB : listAllOpt (fun j =>
      if baseTy.mentions (nf - 1 - j) then
        checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
      else some true) (List.range nf) = some true)
    (hmbDen' : KExpr.Denotes E ℓ (ι.nparams + 1) mb mb')
    (hmbSort : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)] ⊢ mb' : .sort ⟦rlV⟧)
    (hrecAllow : (E.get η).block.RecAllowed (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rlV⟧) :
    ∃ v : Level ℓ,
      GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v (.inr r) ∧ True := by
  let Γ₁ : Ctx ζ ℓ 0 (ι.nparams + 1) :=
    (E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
  have hvarLast : KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar 0) (.var (Fin.last ι.nparams)) := by
    have hfin : (Fin.last ι.nparams : Var (ι.nparams + 1)) = ⟨ι.nparams + 1 - 1 - 0, by omega⟩ := Fin.ext (by simp)
    rw [hfin]; exact .bvar (by omega)
  have hpsDen : ∀ q : Fin ι.nparams,
      KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar (kI.params.size - q.val))
        ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk := fun q => by
    have hwk : ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk =
        .var ⟨ι.nparams + 1 - 1 - (kI.params.size - q.val), by omega⟩ := by
      dsimp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      simp only [q.isLt, ↓reduceDIte]
      congr 1; apply Fin.ext; simp [hnp]; omega
    rw [hwk]; exact .bvar (by omega)
  have hpsTy₁ : ∀ q : Fin ι.nparams, ∃ U, E[Γ₁] ⊢ ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk : U :=
    fun q => ⟨_, (hps₀ q).wk _⟩
  have hr_lt : r.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact r.isLt
  simp only [Array.getElem?_eq_getElem hr_lt, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hbi
  obtain ⟨rfl, rfl, rfl⟩ := hbi
  have hordSz : kc.ordinary.size = (ι.ctors s c).nfields := hcden.ordinarySize
  have hbaseDen : KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
      (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val])
      (recFieldBaseType E η s c r) := by
    rw [hordSz]
    exact hkc ▸ kRecFieldTypeExpr_denotes_base hlu hden r
  have hearlier : ∀ (j : Fin (ι.ctors s c).nfields),
      ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
      GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
        (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j) := by
    intro j hment
    have hmentK : (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions
        (kc.ordinary.size - 1 - j.val) = true := by
      have hm := KExpr.mentions_denotes hnpB hbaseDen
        (show kc.ordinary.size - 1 - j.val < ι.nparams + (ι.ctors s c).nfields by omega)
      have hfin : (⟨ι.nparams + (ι.ctors s c).nfields - 1 - (kc.ordinary.size - 1 - j.val), by omega⟩ :
          Var (ι.nparams + (ι.ctors s c).nfields)) = ⟨ι.nparams + j.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin] at hm; exact hm.trans hment
    have hall := listAllOpt_eq_some_true hearlB j.val (List.mem_range.mpr (by rw [hordSz]; exact j.isLt))
    simp only [hmentK, ↓reduceIte] at hall
    obtain ⟨vj, hOKj, hvj⟩ := ihF (.inl j) hall
    rwa [hvj] at hOKj
  have hmbEq : mb = (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).instSubst fls
      ((Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
        (Array.ofFn fun j : Fin kc.ordinary.size =>
          if (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
            KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
          else .bvar 0)) 0 := by
    simp only [kProjMotiveBody, Array.getElem?_eq_getElem hr_lt,
      Option.map_some, Option.bind_some, hnpB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at hmb
    exact hmb.symm
  let subs := (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
    (Array.ofFn fun j : Fin kc.ordinary.size =>
      if (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
        KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
      else .bvar 0)
  let σ₀ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + 1) :=
    Fin.append (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
      (fun j : Fin (ι.ctors s c).nfields =>
        if (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ then
          canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
            (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)}
            (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
            (.inl j) (.var (Fin.last ι.nparams))
        else .var (Fin.last ι.nparams))
  have hsubsSz : subs.size = ι.nparams + (ι.ctors s c).nfields := by simp [subs, hnp, hordSz]
  have hdsubs : ∀ i : Fin (ι.nparams + (ι.ctors s c).nfields),
      KExpr.Denotes E ℓ (ι.nparams + 1) (subs[i.val]'(hsubsSz.symm ▸ i.isLt)) (σ₀ i) := by
    intro i
    cases i using Fin.addCases with
    | left q =>
      have hlt : q.val < (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size := by
        simp [hnp]
      simp only [subs, σ₀, Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
      exact hpsDen q
    | right j =>
      have hge : (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size ≤
          ι.nparams + j.val := by simp [hnp]
      simp only [subs, σ₀, Fin.append_right, Fin.val_natAdd]
      rw [Array.getElem_append_right hge]
      simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
      have hmentEq : (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions
          (kc.ordinary.size - 1 - j.val) =
          (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ := by
        have hm := KExpr.mentions_denotes hnpB hbaseDen
          (show kc.ordinary.size - 1 - j.val < ι.nparams + (ι.ctors s c).nfields by omega)
        have hfin : (⟨ι.nparams + (ι.ctors s c).nfields - 1 - (kc.ordinary.size - 1 - j.val), by omega⟩ :
            Var (ι.nparams + (ι.ctors s c).nfields)) = ⟨ι.nparams + j.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [hfin] at hm
      rw [hmentEq]
      split
      · rename_i hment
        exact .proj s.isLt hi hluU hlu rfl (hearlier j hment) hvarLast
      · exact hvarLast
  have hσ₀Ty : ∀ i : Fin (ι.nparams + (ι.ctors s c).nfields),
      (recFieldBaseType E η s c r).mentions (Ren.wkN 0 i) = true →
      ∃ U, E[Γ₁] ⊢ σ₀ i : U := by
    intro i hm
    have hm' : (recFieldBaseType E η s c r).mentions i = true := hm
    cases i using Fin.addCases with
    | left q => simpa [σ₀, Fin.append_left] using hpsTy₁ q
    | right j =>
      have hment : (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
        simpa [Fin.natAdd] using hm'
      simp only [σ₀, Fin.append_right, hment, ↓reduceIte]
      exact ⟨_, (hearlier j hment).generic_hasType hE⟩
  have hcoh := instSubst_defeq_of_left_typed (c := 0) (Γ₀ := Γ₁)
    hE hls hdls hsubsSz hdsubs hnpB hbaseDen hσ₀Ty hΓ₁ (hmbEq ▸ hmbDen')
    (fun _ _ _ _ _ _ hu => hu)
    ⟨Nat.le_refl _, .nil, rfl, fun _ => rfl⟩
    (by change E[Γ₁] ⊢ mb'.subst Subst.id : _; rw [Expr.subst_id]; exact hmbSort)
  have hmotive : E[Γ₁] ⊢
      canonicalProjMotive E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id (.inr r) : .sort ⟦rlV⟧ := by
    rw [canonicalProjMotive, canonicalRecProjMotive]
    have hsid : ∀ e : Expr ζ ℓ (ι.nparams + 1), e.subst Expr.var = e := Expr.subst_id
    rw [hsid, hsid] at hcoh
    exact hcoh.right
  exact ⟨⟦rlV⟧, GenericProjOK.mk_of_earlier hE hpuBlk hcUnique hrecAllow hmotive hearlier, trivial⟩

private theorem checkGenericProj_ctx_env {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {p : Nat} {s : Fin ι.nsorts}
    {hi : IsEmpty (Fin (ι.nindices s))} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {pAcc : List Val} {pCtx : VCtx} {st1 : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hnp : kI.params.size = ι.nparams)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hΓ₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢ ok)
    (hind₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      .ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim :
      .sort (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)})
    (hbuild : buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params Store.empty = .ok ((pAcc, pCtx), st1)) :
    let Γ₁ : Ctx ζ ℓ 0 (ι.nparams + 1) :=
      (E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
        (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
    let vmajGen := Val.neutral (.var kI.params.size) []
    let vctxGen := pCtx.push (.neutral (.head (.ind p s.val fls)) pAcc)
    let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
    StoreInv E ℓ st1 ∧ VCtxRep E Γ₁ vctxGen ∧ EnvRep E Γ₁ ρGen RawLevel.param Subst.id := by
  intro Γ₁
  obtain ⟨hst1, hpAccLen, hpCtxRep, hρ0⟩ :=
    buildGenericParamsM_sound hE ih (StoreInv.empty E ℓ) hden hls hdls hbuild
  have hρ0_acc : ∀ (idx : Nat) (hidx : idx < ι.nparams),
      Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
        (pAcc[idx]'(by omega)) (.var ⟨ι.nparams - 1 - idx, by omega⟩) := by
    cases hρ0 with | mk _ _ _ hd =>
      intro idx hidx; simpa [Subst.id] using hd idx hidx
  let vmajGen := Val.neutral (.var kI.params.size) []
  let vctxGen := pCtx.push (.neutral (.head (.ind p s.val fls)) pAcc)
  let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
  have hni0 : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty hi
  have harity : (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity = ι.nparams := by
    simp [indHeadSpec, hni0]
  have hIndRep0 : Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
      (.neutral (.head (.ind p s.val fls)) pAcc)
      ((indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).term.wkClosed.apps
        (fun i : Fin (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity =>
          .var ⟨i.val, by omega⟩)) := by
    rw [apps_eq_applySpine_reverse]
    refine .neutral (.head (.ind s.isLt hlu hls hdls))
      (by simp [hpAccLen, harity]) fun idx hidx => ?_
    have hidx' : idx < ι.nparams := by omega
    have hget : (List.ofFn fun i : Fin (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity =>
        (.var ⟨i.val, by omega⟩ : Expr ζ ℓ ι.nparams)).reverse[idx]'(by simp [harity]; omega) =
        .var ⟨ι.nparams - 1 - idx, by omega⟩ := by
      rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; exact Fin.ext (by simp [harity])
    rw [hget]
    exact hρ0_acc idx hidx'
  have hIndDef0 : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      .ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim ≡
      (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).term.wkClosed.apps
        (fun i : Fin (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity =>
          .var ⟨i.val, by omega⟩) :
      .sort (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} := by
    obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (η := η) (s := s)
      (ls := fun j => (⟦rls j⟧ : Level ℓ)) hE
    have hxs : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
        (fun i : Var (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity =>
          (.var ⟨i.val, by omega⟩ : Expr ζ ℓ ι.nparams)) ⊣
        (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).tele := by
      have hteleEq : ∀ (a k : Nat) (hk : k = 0) (Γa : Ctx ζ ℓ 0 a) (hΓa : E[Γa] ⊢ ok)
          (Δ : Ctx ζ ℓ a (a + k)),
          E[Γa] ⊢ (fun i : Var (a + k) => (.var ⟨i.val, by omega⟩ : Expr ζ ℓ a)) ⊣ (Γa ++ Δ) := by
        intro a k hk Γa hΓa Δ; subst hk
        cases Δ with
        | snoc Δ' _ => have := Δ'.le; simp at *; omega
        | nil =>
          intro v
          change E[Γa] ⊢ .var v : (Γa.get v).subst Subst.id
          rw [Expr.subst_id]; exact hΓa.var v
      simpa [indHeadSpec, Inductive.argTele, Ctx.instL_append] using
        hteleEq ι.nparams (ι.nindices s) hni0 _ hΓ₀
          (((E.get η).block.indices s){fun j => (⟦rls j⟧ : Level ℓ)})
    have hbodyEq : (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).body.subst
        (fun i : Var (indHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ))).arity =>
          (.var ⟨i.val, by omega⟩ : Expr ζ ℓ ι.nparams)) =
        .ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim := by
      dsimp only [indHeadSpec, Expr.subst, Subst.id]
      congr 1; funext i; exact hi.elim i
    exact hbodyEq ▸ HeadSpec.body_defeq_apps _ hE hΓ₀ hTele hBody hxs (hbodyEq ▸ hind₀)
  have hctxGen : VCtxRep E Γ₁ vctxGen :=
    hpCtxRep.push_conv hIndRep0 (.ofDefEq hIndDef0)
  have hvmajRep : Val.Rep E Γ₁ vmajGen (.var (Fin.last ι.nparams)) := by
    have hv : Val.Rep E Γ₁ (.neutral (.var ι.nparams) []) (.var ⟨ι.nparams, Nat.lt_succ_self _⟩) :=
      .neutral (sp' := []) (.var (Nat.lt_succ_self _)) rfl (fun _ hi' => absurd hi' (by simp))
    simpa [vmajGen, hnp, Fin.last] using hv
  have hρGen : EnvRep E Γ₁ ρGen RawLevel.param Subst.id := by
    refine .mk (by simp [ρGen, FLevel.params])
      (fun j => by simpa [ρGen] using FLevel.denotes_params j)
      (by simp [ρGen, hpAccLen]) fun idx hidx => ?_
    cases idx with
    | zero =>
      have hfin : (⟨ι.nparams + 1 - 1 - 0, by omega⟩ : Var (ι.nparams + 1)) = Fin.last ι.nparams :=
        Fin.ext (by simp)
      simpa [ρGen, Subst.id, hfin, Fin.last] using hvmajRep
    | succ j =>
      have hj : j < ι.nparams := by omega
      have h1 := (hρ0_acc j hj).wk (.ind η s (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id hi.elim)
      have hlt : ι.nparams - 1 - j < ι.nparams := by omega
      have hfin : (⟨ι.nparams - 1 - j, by omega⟩ : Var (ι.nparams + 1)) =
          ⟨ι.nparams - (j + 1), by omega⟩ := Fin.ext (by simp; omega)
      have hwk1 : ((Expr.var ⟨ι.nparams - 1 - j, by omega⟩ : Expr ζ ℓ ι.nparams)).wk =
          .var ⟨ι.nparams - (j + 1), by omega⟩ := by
        dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
        simp only [hlt, ↓reduceDIte]
        exact congrArg Expr.var hfin
      rw [hwk1] at h1
      have hfin2 : (⟨ι.nparams + 1 - 1 - (j + 1), by omega⟩ : Var (ι.nparams + 1)) =
          ⟨ι.nparams - (j + 1), by omega⟩ := Fin.ext (by simp)
      have hval : (ρGen.values[j + 1]'(by simp [ρGen, hpAccLen]; omega)) = pAcc[j] := by simp [ρGen]
      rw [hval]; dsimp only [Subst.id]; rw [hfin2]; exact h1
  exact ⟨hst1, hctxGen, hρGen⟩

private theorem checkGenericProj_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {kI : KInductive} {pu p : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {kc : KCtor}
    (hE : EnvWF E) (hka : ka.Valid E)
    (hpuPos : ka.punitPos? = some pu)
    (hluU : ζ.lookup pu = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hcUnique : ∀ d : Fin (ι.nctors s), d = c)
    (hkc : kc = (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'((hden.ctorsRow s).symm ▸ c.isLt))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) :
    ∀ (fuel : Nat), (∀ m < fuel, FuelSound kE ka E ℓ m) →
      ∀ (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields),
        checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) = some true →
        ∃ v : Level ℓ,
          GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
          match fieldIdx with
          | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
          | .inr _ => True := by
  have hpuBlk : (E.get ηU).block = PUnit.block := by
    obtain ⟨ηU', hluU', hblk⟩ := hka.punit pu hpuPos
    cases Option.some.inj (hluU.symm.trans hluU')
    exact hblk
  have hcden : KCtor.Denotes E η kc ((E.get η).block.ctors s c) := hkc ▸ hden.ctors s c
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hparamsWF : TeleWF E (fun _ => True) .nil ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) := by
    simpa using (hE.inductiveWF η).params.instLevel (Q := fun _ => True) (fun j => (⟦rls j⟧ : Level ℓ)) fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢ ok := by
    simpa using hparamsWF.appendCtxWF (Γ := .nil) .nil
  have hps₀ : ∀ p : Fin ι.nparams, E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
      (E.get η).block.paramType (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id p := fun p => by
    have hvar := hΓ₀.var p
    rw [← Ctx.get_instL] at hvar
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    exact hvar
  have hind₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      .ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim :
      .sort (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} :=
    .indDF hps₀ hi.elim
  let Γ₁ : Ctx ζ ℓ 0 (ι.nparams + 1) :=
    (E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
  have hΓ₁ : E[Γ₁] ⊢ ok := hΓ₀.snoc ⟨_, hind₀⟩
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkGenericProj] at h
  | succ fuel ihF =>
    intro ihAll fieldIdx hchk
    have ih := ihAll fuel (Nat.lt_succ_self fuel)
    have ihPrev : ∀ m < fuel, FuelSound kE ka E ℓ m := fun m hm => ihAll m (Nat.lt_succ_of_lt hm)
    unfold checkGenericProj checkGenericProjStep at hchk
    dsimp only at hchk
    have hsplitIte : ∀ (b : Bool) (r : Option Bool), (if b = true then some true else r) = some true → b = true ∨ r = some true := by
      intro b r h; cases b <;> simp at h ⊢; exact h
    rcases hsplitIte _ _ hchk with hfast | hchk
    · cases fieldIdx with
      | inr r => simp at hfast
      | inl f =>
        have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
        simp only [Sum.map_inl, hf_lt, ↓reduceIte, List.all_eq_true, List.mem_range] at hfast
        have hRA : ∀ j : Fin (ι.ctors s c).nfields, j.val ≤ f.val →
            (E.get η).block.RecAllowed (fun k => (⟦rls k⟧ : Level ℓ))
              (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} := by
          intro j hj
          have h1 := hfast j.val (by omega)
          have hj_lt : j.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact j.isLt
          rw [Array.getElem?_eq_getElem hj_lt] at h1
          obtain ⟨rlj, hrlj, hljEq⟩ := (hcden.ordinary j).level
          have hinst := hrlj.inst hls hdls
          have hrec := KInductive.recAllowed_sound hden hls hdls hinst h1
          have hlvEq : (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} =
              ⟦rlj.inst rls⟧ := by
            rw [← hljEq]; exact level_inst_mk _ rlj
          rwa [hlvEq]
        exact ⟨_, GenericProjOK.of_allRecAllowed hE hpuBlk hcUnique f hRA, rfl⟩
    · have hbaseInfo : ∀ (baseTy : KExpr) (nf : Nat) (flExp? : Option FLevel),
          (match Sum.map Fin.val Fin.val fieldIdx with
            | .inl f => kc.ordinary[f]?.map fun fd => (fd.type, f, some (fd.level.inst fls))
            | .inr r => kc.recursive[r]?.map fun krf =>
                (kRecFieldTypeExpr p kI kc.ordinary.size krf, kc.ordinary.size, none)) =
          some (baseTy, nf, flExp?) →
          (if !baseTy.noProj then some false
           else match kProjMotiveBody pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) with
           | none => some false
           | some mb =>
             let earlierRes : Option Bool :=
               listAllOpt (fun j =>
                 if baseTy.mentions (nf - 1 - j) then
                   checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
                 else some true) (List.range nf)
             match earlierRes with
             | some true =>
               match buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params Store.empty with
               | .error hf => if hf then none else some false
               | .ok ((pAcc, pCtx), st1) =>
                 let np := kI.params.size
                 if pAcc.length == np && pCtx.size == np then
                   let vmajGen := Val.neutral (.var np) []
                   let vctxGen := pCtx.push (.neutral (.head (.ind p s.val fls)) pAcc)
                   let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
                   match inferM kE ka ℓ fuel vctxGen mb ρGen st1 with
                   | .error hf => if hf then none else some false
                   | .ok (tmb, st2) =>
                     match whnfM kE ka ℓ fuel true vctxGen tmb st2 with
                     | .ok (.sort v, _) =>
                       some (kI.recAllowed ℓ fls v &&
                         (match flExp? with | some flExp => kLevelEq ℓ v flExp | none => true))
                     | .ok (_, _) => some false
                     | .error hf => if hf then none else some false
                 else some false
             | other => other) = some true →
          ∃ v : Level ℓ,
            GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
            match (generalizing := false) fieldIdx with
            | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
            | .inr _ => True := by
        intro baseTy nf flExp? hbi hstep
        by_cases hnpB : baseTy.noProj = true
        · simp only [hnpB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hmb : kProjMotiveBody pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) with
          | none => rw [hmb] at hstep; cases hstep
          | some mb =>
            rw [hmb] at hstep; dsimp only at hstep
            set earlierRes := listAllOpt (fun j =>
              if baseTy.mentions (nf - 1 - j) then
                checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
              else some true) (List.range nf)
            cases hearlB : earlierRes with
            | none => rw [hearlB] at hstep; cases hstep
            | some eb =>
              cases eb with
              | false => rw [hearlB] at hstep; cases hstep
              | true =>
                rw [hearlB] at hstep; dsimp only at hstep
                split at hstep
                · split at hstep <;> cases hstep
                · rename_i pAcc pCtx st1 hbuild
                  split at hstep
                  · rename_i hlenP
                    split at hstep
                    · split at hstep <;> cases hstep
                    · rename_i tmb st2 hinf
                      split at hstep
                      · rename_i flV st3 hwh
                        simp only [Option.some.injEq, Bool.and_eq_true] at hstep
                        obtain ⟨hrecB, hflExpB⟩ := hstep
                        obtain ⟨hst1, hctxGen, hρGen⟩ :=
                          checkGenericProj_ctx_env hE ih hlu hden hnp hls hdls hΓ₀ hind₀ hbuild
                        -- 2. Apply `ih.infer` and `ih.whnf` to `mb`
                        have hst2 := ih.infer_inv hst1 hinf
                        obtain ⟨mb', Tmb, hmbDen', htmbRep, hmbTy⟩ :=
                          ih.infer hst1 hΓ₁ hctxGen hρGen (fun v => ⟨_, hΓ₁.var v⟩) rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩ hinf
                        obtain ⟨rTmb, hrTmb, hdefTmb⟩ :=
                          ih.whnf hst2 hΓ₁ hctxGen htmbRep ⟨_, hmbTy.regular.choose_spec⟩ hwh
                        cases hrTmb with | sort hflV =>
                        rename_i rlV
                        have hmbSort : E[Γ₁] ⊢ mb' : .sort ⟦rlV⟧ := by
                          have h0 := (TypeEq.ofDefEq (hdefTmb _ hmbTy.regular.choose_spec)).conv hmbTy
                          rw [Expr.subst_id] at h0
                          have hpar : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) =
                              (Level.param : Param ℓ → Level ℓ) := funext fun _ => rfl
                          rw [hpar] at h0
                          have hid : Expr.instL (Level.param : Param ℓ → Level ℓ) mb' = mb' := Expr.instL_param mb'
                          rwa [hid] at h0
                        have hrecAllow : (E.get η).block.RecAllowed (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rlV⟧ :=
                          KInductive.recAllowed_sound hden hls hdls hflV hrecB
                        cases fieldIdx with
                        | inl f =>
                          exact checkGenericProj_sound_inl hE hpuBlk hluU hlu hcden hcUnique hnp hls hdls
                            hΓ₁ hps₀ (ihF ihPrev) hflExpB hbi hnpB hmb hearlB hflV hmbDen' hmbSort hrecAllow
                        | inr r =>
                          exact checkGenericProj_sound_inr hE hpuBlk hluU hlu hden hcden hcUnique hkc hnp hls hdls
                            hΓ₁ hps₀ (ihF ihPrev) hbi hnpB hmb hearlB hmbDen' hmbSort hrecAllow
                      · cases hstep
                      · split at hstep <;> cases hstep
                  · cases hstep
        · simp only [hnpB, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      cases fieldIdx with
      | inl f =>
        simp only [Sum.map_inl] at hchk
        split at hchk
        · cases hchk
        · rename_i baseTy nf flExp? hbi
          exact hbaseInfo baseTy nf flExp? (by simpa [Sum.map_inl] using hbi) hchk
      | inr r =>
        simp only [Sum.map_inr] at hchk
        split at hchk
        · cases hchk
        · rename_i baseTy nf flExp? hbi
          exact hbaseInfo baseTy nf flExp? (by simpa [Sum.map_inr] using hbi) hchk

private theorem infer_step_proj {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 vctx.size} {ρ : VEnv}
    {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k vctx.size}
    {pu p s : Nat} {fi : Nat ⊕ Nat} {fe : KExpr} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (ihAll : ∀ m ≤ fuel, FuelSound kE ka E ℓ m)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hρ' : EnvRep E Γ ρ ls σ)
    (hσ : EnvTyped E Γ σ) (hℓ : ℓ₀ = ℓ)
    (hlsParam : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param ⟨j.val, hℓ ▸ j.isLt⟩)
    (hsurj : ∃ τ : Ren vctx.size k, ∀ j : Var vctx.size, σ (τ j) = .var j)
    (hinf : (do
      StoreM.guard (ka.punitPos? == some pu)
      let tmaj ← inferM kE ka ℓ fuel vctx fe ρ
      let wtmaj ← whnfM kE ka ℓ fuel true vctx tmaj
      match wtmaj with
      | .neutral (.head (.ind p' s' fls)) spI =>
        StoreM.guard (p' == p && s' == s)
        let some (.inductive kI) := kE[p]? | StoreM.fail
        StoreM.guard (spI.length == kI.params.size)
        let some cs := kI.ctors[s]? | StoreM.fail
        StoreM.guard (cs.size == 1)
        let some idxTele := kI.indices[s]? | StoreM.fail
        StoreM.guard idxTele.isEmpty
        let some mb := kProjMotiveBody pu p s kI cs[0]! fls fi | StoreM.fail
        StoreM.guardOpt (checkGenericProj kE ka ℓ fuel pu p s kI cs[0]! fls fi)
        let vmaj ← evalM kE ka ℓ fuel fe ρ
        evalM kE ka ℓ fuel mb (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
      | _ => StoreM.fail) st = .ok (vt, st')) :
    ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ vctx.size),
      KExpr.Denotes E ℓ₀ k (.proj pu p s fi fe) e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T' := by
  have ih := ihAll fuel (Nat.le_refl fuel)
  obtain ⟨hpuPos, hinf⟩ := storeM_guard_bind_eq_some hinf
  simp only [beq_iff_eq] at hpuPos
  obtain ⟨ηU, hluU, _⟩ := hka.punit pu hpuPos
  obtain ⟨tmaj, s1, htmaj, hinf⟩ := storeM_bind_eq_some hinf
  obtain ⟨wtmaj, s2, hwtmaj, hinf⟩ := storeM_bind_eq_some hinf
  have hs1 := ih.infer_inv hst htmaj
  have hs2 := ih.whnf_inv hs1 hwtmaj
  obtain ⟨e', Tm, heDen, hTmRep, heTy⟩ := ih.infer hst hΓ hctx hρ' hσ hℓ hlsParam hsurj htmaj
  obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hs1 hΓ hctx hTmRep ⟨_, heTy.regular.choose_spec⟩ hwtmaj
  cases wtmaj with
  | neutral vhM spI =>
    cases vhM with
    | head khM =>
      cases khM with
      | ind p' s' flsM =>
        dsimp only at hinf
        obtain ⟨hcond, hinf'⟩ := storeM_guard_bind_eq_some hinf
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hpEq, hsEq⟩ := hcond
        subst p'; subst s'
        cases hkI : kE[p]? with
        | none => rw [hkI] at hinf'; exact absurd hinf' storeM_fail_ne_some
        | some ent =>
          rw [hkI] at hinf'
          cases ent with
          | «inductive» kI =>
            dsimp only at hinf'
            obtain ⟨hspLenB, hinf'⟩ := storeM_guard_bind_eq_some hinf'
            simp only [beq_iff_eq] at hspLenB
            obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
            have hnpEq : kI.params.size = ι.nparams := by have := hden.params.size; omega
            have hspLen : spI.length = ι.nparams := hspLenB.trans hnpEq
            have hsI : s < ι.nsorts := by
              cases hrTm with | neutral hhdI _ _ =>
              cases hhdI with | head hkhI =>
              cases hkhI with | ind hsI' hluI _ _ =>
              cases Option.some.inj (hlu.symm.trans hluI)
              exact hsI'
            have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hsI
            rw [Array.getElem?_eq_getElem hs_lt] at hinf'; dsimp only at hinf'
            obtain ⟨hcs1, hinf'⟩ := storeM_guard_bind_eq_some hinf'
            simp only [beq_iff_eq] at hcs1
            have hsIdx_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hsI
            rw [Array.getElem?_eq_getElem hsIdx_lt] at hinf'; dsimp only at hinf'
            obtain ⟨hidx0, hinf'⟩ := storeM_guard_bind_eq_some hinf'
            simp only [Array.isEmpty_iff_size_eq_zero] at hidx0
            have hni0 : ι.nindices ⟨s, hsI⟩ = 0 := by have hsz := (hden.indices ⟨s, hsI⟩).size; dsimp only at hsz; omega
            have hi : IsEmpty (Fin (ι.nindices ⟨s, hsI⟩)) := ⟨fun i => absurd i.isLt (by omega)⟩
            obtain ⟨rlsI, psI, hlsI, hdlsI, _, hdpsI_rev, hIndEq⟩ :=
              indHead_unindexed_inv hE hΓ hlu hsI hi hrTm hspLen
            have hc0_lt : 0 < ι.nctors ⟨s, hsI⟩ := by rw [← hden.ctorsRow ⟨s, hsI⟩, hcs1]; omega
            let c0 : Fin (ι.nctors ⟨s, hsI⟩) := ⟨0, hc0_lt⟩
            have hcUnique : ∀ d : Fin (ι.nctors ⟨s, hsI⟩), d = c0 := fun d => by
              have : ι.nctors ⟨s, hsI⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hsI⟩, hcs1]
              exact Fin.ext (by have := d.isLt; omega)
            have hkcEq : (kI.ctors[s]'hs_lt)[0]! =
                (kI.ctors[s]'hs_lt)[c0.val]'((hden.ctorsRow ⟨s, hsI⟩).symm ▸ c0.isLt) := by
              have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
              simp [h0lt, c0]
            cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fi with
            | none => rw [hmb] at hinf'; exact absurd hinf' storeM_fail_ne_some
            | some mb =>
              rw [hmb] at hinf'; dsimp only at hinf'
              obtain ⟨hchk, hinf1⟩ := storeM_guardOpt_bind_eq_some hinf'
              obtain ⟨vmaj, s3, hevMaj, hinf2⟩ := storeM_bind_eq_some hinf1
              have hs3 := ih.eval_inv hs2 hevMaj
              obtain ⟨rmaj, hrmaj, hdefMaj⟩ := ih.eval hs2 hΓ heDen hρ' hevMaj
              have hfiValid : ∃ fieldIdx : Fin (ι.ctors ⟨s, hsI⟩ c0).nfields ⊕ Fin (ι.ctors ⟨s, hsI⟩ c0).nrecFields,
                  fi = Sum.map Fin.val Fin.val fieldIdx := by
                have hcden := hden.ctors ⟨s, hsI⟩ c0
                cases fi with
                | inl fv =>
                  have hlt : fv < ((kI.ctors[s]'hs_lt)[0]!).ordinary.size := by
                    by_contra hge
                    unfold kProjMotiveBody at hmb
                    dsimp only at hmb
                    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmb
                    simp at hmb
                  exact ⟨.inl ⟨fv, by rw [← hcden.ordinarySize, ← hkcEq]; exact hlt⟩, rfl⟩
                | inr rv =>
                  have hlt : rv < ((kI.ctors[s]'hs_lt)[0]!).recursive.size := by
                    by_contra hge
                    unfold kProjMotiveBody at hmb
                    dsimp only at hmb
                    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmb
                    simp at hmb
                  exact ⟨.inr ⟨rv, by rw [← hcden.recursiveSize, ← hkcEq]; exact hlt⟩, rfl⟩
              obtain ⟨fieldIdx, rfl⟩ := hfiValid
              obtain ⟨vP, hOK, _⟩ := checkGenericProj_sound (hi := hi) hE hka hpuPos hluU hlu hden
                hcUnique hkcEq hlsI hdlsI fuel (fun m hm => ihAll m (Nat.le_of_lt hm)) fieldIdx hchk
              have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI hmb
                (by cases fieldIdx <;> exact hOK.earlier)
              have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: spI))
                  (fun j => .param j) (Subst.extend psI rmaj) := by
                have h1 := (EnvRep.mk (ρ := VEnv.mk (FLevel.params ℓ) spI) (ls := RawLevel.param)
                  (by simp [FLevel.params]) (fun j => by simpa using FLevel.denotes_params j)
                  (by simpa using hspLen) (fun idx hidx => by simpa using hdpsI_rev idx hidx)).push hrmaj
                simpa [VEnv.push, VEnv.mk] using h1
              obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs3 hΓ hmbDen hρmb hinf2
              have heTyI : E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ :
                  .ind η ⟨s, hsI⟩ (fun j => ⟦rlsI j⟧) psI hi.elim := by
                have hTmEq := hdefTm _ heTy.regular.choose_spec
                have hTmInd := hIndEq _ hTmEq.right
                exact (TypeEq.ofDefEq (hTmEq.trans hTmInd)).conv heTy
              have hB := hE.inductiveWF η
              have ⟨ps₁', _, hps₁', _, _⟩ := Defeq.ind_inv heTyI.regular.choose_spec
              have hpsu : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                fun q => hB.paramType_conv q hps₁'
              have hmajEq := hdefMaj _ heTyI
              have hprojTyR := hOK.hasType hE hpsu hmajEq.right
              have hprojCongr := hOK.congr hE hpsu hmajEq
              have hprojTy := (Defeq.retype hE hΓ hprojCongr.symm hprojTyR).right
              have hsubEq : ((canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                    fun j => ⟦(RawLevel.param : Fin ℓ → RawLevel ℓ) j⟧).subst (Subst.extend psI rmaj) =
                  (canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst rmaj := by
                have hlp : (fun j : Fin ℓ => (⟦(RawLevel.param j : RawLevel ℓ)⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                rw [hlp]
                change Expr.subst (Subst.extend psI rmaj)
                  ((canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]
                rfl
              have ⟨_, hRsort⟩ := hprojTy.regular
              have hREq := hdefR _ (by rw [hsubEq]; exact hRsort)
              rw [hsubEq] at hREq
              subst hℓ
              have hlsFn : (fun j : Fin ℓ₀ => (⟦ls j⟧ : Level ℓ₀)) = Level.param :=
                funext fun j => hlsParam j
              obtain ⟨τ, hτ⟩ := hsurj
              let ps₀ : Fin ι.nparams → Expr ζ ℓ₀ k := fun q => (psI q).rename τ
              have hps₀Eq : (fun q => (ps₀ q).subst σ) = psI := by
                funext q
                simp only [ps₀, Expr.rename_subst]
                rw [show σ.precomp τ = Subst.id from funext hτ, Expr.subst_id]
              refine ⟨canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e', R,
                .proj hsI hi hluU hlu rfl hOK heDen, hRrep, ?_⟩
              have hinstTerm : (canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e').instL
                  (fun j => ⟦ls j⟧) =
                  canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e' := by
                rw [hlsFn]; exact Expr.instL_param _
              have heEq : (e'.instL fun j => ⟦ls j⟧).subst σ = e'.subst σ := by
                rw [hlsFn]; exact congrArg (Expr.subst σ) (Expr.instL_param _)
              rw [hinstTerm, canonicalProjTerm_subst, hps₀Eq]
              rw [heEq] at hprojTy
              exact (TypeEq.ofDefEq hREq).conv hprojTy
          | _ => exact absurd hinf' storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some
    | _ => exact absurd hinf storeM_fail_ne_some
  | _ => exact absurd hinf storeM_fail_ne_some

private theorem infer_step_happ {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {ρ : VEnv}
    {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k vctx.size}
    {fE Tf : Expr ζ ℓ vctx.size} {tf : Val} {arg : KExpr}
    {vtOut : Val} {sA sB : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx) (hρ' : EnvRep E Γ ρ ls σ)
    (hσ : EnvTyped E Γ σ) (hℓ : ℓ₀ = ℓ)
    (hlsParam : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param ⟨j.val, hℓ ▸ j.isLt⟩)
    (hsurj : ∃ τ : Ren vctx.size k, ∀ j : Var vctx.size, σ (τ j) = .var j)
    (hsA : StoreInv E ℓ sA)
    (htfRep : Val.Rep E Γ tf Tf)
    (hfTy : E[Γ] ⊢ fE : Tf)
    (hstep : (do
      let ta ← inferM kE ka ℓ fuel vctx arg ρ
      match tf with
      | .lamType vd ρ' body' => do
        StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
        let va ← evalM kE ka ℓ fuel arg ρ
        inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true vctx tf
        match wtf with
        | .pi dom ρ' body' => do
          let vd ← evalM kE ka ℓ fuel dom ρ'
          StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
          let va ← evalM kE ka ℓ fuel arg ρ
          evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType vd ρ' body' => do
          StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
          let va ← evalM kE ka ℓ fuel arg ρ
          inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
        | _ => StoreM.fail) sA = .ok (vtOut, sB)) :
    ∃ (a' : Expr ζ ℓ₀ k) (R : Expr ζ ℓ vctx.size),
      KExpr.Denotes E ℓ₀ k arg a' ∧
      Val.Rep E Γ vtOut R ∧
      E[Γ] ⊢ .app fE ((a'.instL fun j => ⟦ls j⟧).subst σ) : R := by
  obtain ⟨ta, s2, hta, hstep⟩ := storeM_bind_eq_some hstep
  have hs2 := ih.infer_inv hsA hta
  obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hsA hΓ hctx hρ' hσ hℓ hlsParam hsurj hta
  have hlamTypeCase : ∀ {vd : Val} {ρc : VEnv} {bodyc : KExpr} {D : Expr ζ ℓ vctx.size}
      {B : Expr ζ ℓ (vctx.size + 1)} {s0 : Store},
      StoreInv E ℓ s0 →
      Val.Rep E Γ (.lamType vd ρc bodyc) (.forallE D B) →
      E[Γ] ⊢ fE : .forallE D B →
      (do
        StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
        let va ← evalM kE ka ℓ fuel arg ρ
        inferOnlyM kE ka ℓ fuel vctx bodyc (ρc.push va)) s0 = .ok (vtOut, sB) →
      ∃ (R : Expr ζ ℓ vctx.size),
        Val.Rep E Γ vtOut R ∧
        E[Γ] ⊢ .app fE ((a'.instL fun j => ⟦ls j⟧).subst σ) : R := by
    intro vd ρc bodyc D B s0 hs0 hltRep hfPi hst0
    cases hltRep with | @lamType _ _ _ _ _ _ _ ls_c σ_c bodyc' hdom hρc hbodyc htyc =>
    obtain ⟨s1, hca, hst0⟩ := storeM_guardConv_bind_eq_some hst0
    obtain ⟨va, sC, hva, hst0⟩ := storeM_bind_eq_some hst0
    have hs1 := ih.conv_inv hs0 hca
    have hsC := ih.eval_inv hs1 hva
    have ⟨_, hπ⟩ := hfPi.regular
    have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hπ.forallE_inv
    have ⟨_, hTaSort⟩ := haTy.regular
    have hconvEq := ih.conv hs0 hΓ hctx htaRep hdom hTaSort hD hca
    have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : D := (TypeEq.ofDefEq hconvEq).conv haTy
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hs1 hΓ haDen hρ' hva
    have haEq := hdefa _ haTy'
    have hbodyInst : E[Γ] ⊢ (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) : B.inst ra := by
      rw [← Expr.inst_subst_lift]
      exact htyc.inst_congr haEq.right
    obtain ⟨R, hRrep, hRty⟩ := ih.inferOnly hsC hΓ hctx hbodyc (hρc.push hra) ⟨B.inst ra, hbodyInst⟩ hst0
    have hBR : E[Γ] ⊢ B.inst ra ≡ R typ := Defeq.uniqTy hE hΓ hbodyInst hRty
    have happ : E[Γ] ⊢ .app fE ((a'.instL fun j => ⟦ls j⟧).subst σ) :
        B.inst ((a'.instL fun j => ⟦ls j⟧).subst σ) :=
      Defeq.appDF hD hB hfPi haTy' (hB.inst_congr haTy')
    have hBcongr := hB.inst_congr haEq
    exact ⟨R, hRrep, ((TypeEq.ofDefEq hBcongr).trans hBR).conv happ⟩
  match (generalizing := false) tf, htfRep, hstep with
  | .lamType vd ρc bodyc, htfRep, hstep =>
    cases htfRep with | lamType hdom hρc hbodyc htyc =>
    obtain ⟨R, hRrep, happTy⟩ := hlamTypeCase hs2 (.lamType hdom hρc hbodyc htyc) hfTy hstep
    exact ⟨a', R, haDen, hRrep, happTy⟩
  | .sort _, htfRep, hstep | .lam _ _ _, htfRep, hstep | .pi _ _ _, htfRep, hstep | .neutral _ _, htfRep, hstep =>
    obtain ⟨wtf, s3, hwtf, hstep⟩ := storeM_bind_eq_some hstep
    have hs3 := ih.whnf_inv hs2 hwtf
    obtain ⟨rTf, hrTf, hdefTf⟩ := ih.whnf hs2 hΓ hctx htfRep ⟨_, hfTy.regular.choose_spec⟩ hwtf
    have ⟨_, hTfSort⟩ := hfTy.regular
    have hfTy' : E[Γ] ⊢ fE : rTf := (TypeEq.ofDefEq (hdefTf _ hTfSort)).conv hfTy
    cases wtf with
    | lamType vd ρc bodyc =>
      cases hrTf with | lamType hdom hρc hbodyc htyc =>
      obtain ⟨R, hRrep, happTy⟩ := hlamTypeCase hs3 (.lamType hdom hρc hbodyc htyc) hfTy' hstep
      exact ⟨a', R, haDen, hRrep, happTy⟩
    | pi domc ρc bodyc =>
      cases hrTf with | @pi _ _ _ _ _ ls_c σ_c _ bodyc' hρc hdomc hbodyc =>
      obtain ⟨vd, s4, hvd, hstep⟩ := storeM_bind_eq_some hstep
      obtain ⟨s5, hca, hstep⟩ := storeM_guardConv_bind_eq_some hstep
      obtain ⟨va, s6, hva, hstep⟩ := storeM_bind_eq_some hstep
      have hs4 := ih.eval_inv hs3 hvd
      have hs5 := ih.conv_inv hs4 hca
      have hs6 := ih.eval_inv hs5 hva
      have ⟨_, hπ⟩ := hfTy'.regular
      have ⟨⟨uD, hD⟩, ⟨uB, hB⟩⟩ := hπ.forallE_inv
      obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs3 hΓ hdomc hρc hvd
      have hDEq := hdefD _ hD
      have ⟨_, hTaSort⟩ := haTy.regular
      have hconvEq := ih.conv hs4 hΓ hctx htaRep hrD hTaSort hDEq.right hca
      have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : _ :=
        ((TypeEq.ofDefEq hconvEq).trans (.ofDefEq hDEq.symm)).conv haTy
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs5 hΓ haDen hρ' hva
      have haEq := hdefa _ haTy'
      obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs6 hΓ hbodyc (hρc.push hra) hstep
      have hBcongr := hB.inst_congr haEq
      have hBsub : (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) =
          ((bodyc'.instL fun j => ⟦ls_c j⟧).subst σ_c.lift).inst ra :=
        (Expr.inst_subst_lift _ _ _).symm
      have hREq := hdefR (.sort uB) (hBsub.symm ▸ hBcongr.right)
      have happ : E[Γ] ⊢ .app fE ((a'.instL fun j => ⟦ls j⟧).subst σ) : _ :=
        Defeq.appDF hD hB hfTy' haTy' (hB.inst_congr haTy')
      exact ⟨a', R, haDen, hRrep, ((TypeEq.ofDefEq hBcongr).trans (.ofDefEq (hBsub ▸ hREq))).conv happ⟩
    | _ => exact absurd hstep storeM_fail_ne_some

private theorem infer_step_headApp {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 vctx.size} {e : KExpr} {ρ : VEnv}
    {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k vctx.size}
    {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hρ' : EnvRep E Γ ρ ls σ)
    (hσ : EnvTyped E Γ σ) (hℓ : ℓ₀ = ℓ)
    (hlsParam : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param ⟨j.val, hℓ ▸ j.isLt⟩)
    (hsurj : ∃ τ : Ren vctx.size k, ∀ j : Var vctx.size, σ (τ j) = .var j)
    (hrun : (match e.asHeadApp with
      | some (kh, args) => do
        StoreM.guard (checkHeadValid kE ℓ ρ.levels kh && e.headArgSizesOk kE)
        let kh' := kh.instLevels ρ.levels
        let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
        let th ← evalM kE ka ℓ fuel tyKExpr (VEnv.mk lsEnv [])
        foldlMStore (fun tf arg => do
          let ta ← inferM kE ka ℓ fuel vctx arg ρ
          match tf with
          | Val.lamType vd ρ' body' => do
            StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
            let va ← evalM kE ka ℓ fuel arg ρ
            inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
          | _ => do
            let wtf ← whnfM kE ka ℓ fuel true vctx tf
            match wtf with
            | .pi dom ρ' body' => do
              let vd ← evalM kE ka ℓ fuel dom ρ'
              StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
              let va ← evalM kE ka ℓ fuel arg ρ
              evalM kE ka ℓ fuel body' (ρ'.push va)
            | .lamType vd ρ' body' => do
              StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
              let va ← evalM kE ka ℓ fuel arg ρ
              inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
            | _ => StoreM.fail) th args
      | none => StoreM.fail) st = .ok (vt, st')) :
    ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ vctx.size),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T' := by
  cases hρ' with | mk hρls hdρls hρvs hdρvs =>
  have hρ' : EnvRep E Γ ρ ls σ := .mk hρls hdρls hρvs hdρvs
  have happStep := fun {fE Tf tf arg vtOut sA sB} hsA htfRep hfTy hstep =>
    infer_step_happ (fE := fE) (Tf := Tf) (tf := tf) (arg := arg) (vtOut := vtOut) (sA := sA) (sB := sB)
      hE ih hΓ hctx hρ' hσ hℓ hlsParam hsurj hsA htfRep hfTy hstep
  cases has : e.asHeadApp with
  | none => rw [has] at hrun; exact absurd hrun storeM_fail_ne_some
  | some p =>
    rcases p with ⟨kh, args⟩
    rw [has] at hrun; dsimp only at hrun
    obtain ⟨hcond, hrun⟩ := storeM_guard_bind_eq_some hrun
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hvalid, hsizes⟩ := hcond
    obtain ⟨⟨lsEnv, tyKExpr⟩, htyK, hrun⟩ := storeM_ofOption_bind_eq_some hrun
    obtain ⟨th, s1, hth, hfold⟩ := storeM_bind_eq_some hrun
    have hs1 := ih.eval_inv hst hth
    obtain ⟨H₀, hhd₀, hTele, hBody⟩ := checkHeadValid_sound hE hkE hρls hdρls hvalid
    have hhd := hhd₀.instL hρls hdρls
    obtain ⟨ℓ_ty, rls_ty, ty', hlsEnv, hdrls_ty, htyDen, htyEq⟩ := headTypeKExpr_denotes hkE hhd htyK
    obtain ⟨rTh, hrTh, hdefTh⟩ := ih.eval hst hΓ htyDen (EnvRep.of_nil hlsEnv hdrls_ty) hth
    have hheadTy0 := (H₀.instL fun j => ⟦ls j⟧).term_hasType (Γ := Γ) hTele hBody
    have hsubTy : (ty'.instL fun j => ⟦rls_ty j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 vctx.size) =
        (H₀.instL fun j => ⟦ls j⟧).type.wkClosed := by
      change Expr.subst Fin.elim0 (ty'{fun j => (⟦rls_ty j⟧ : Level ℓ)}) = _
      rw [htyEq]; exact Expr.subst_closed (n := vctx.size) _ Fin.elim0
    have hheadTy : E[Γ] ⊢ (H₀.instL fun j => ⟦ls j⟧).term.wkClosed : rTh := by
      have ⟨_, hTySort⟩ := hheadTy0.regular
      have hEq := hdefTh _ (hsubTy.symm ▸ hTySort)
      rw [hsubTy] at hEq
      exact (TypeEq.ofDefEq hEq).conv hheadTy0
    obtain ⟨_, steps, sts, hstep0, _, hstepLast, _, hstsInv, hstepFn⟩ :=
      foldlMStore_eq_some hs1
        (fun acc arg acc' sA sB hsA hstStep =>
          (StorePres.bind (ih.infer_pres vctx arg ρ) fun ta =>
            match acc with
            | .lamType vd ρ' body' =>
              StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
                StorePres.bind (ih.eval_pres arg ρ) fun va => ih.inferOnly_pres vctx body' (ρ'.push va)
            | .sort _ | .lam _ _ _ | .pi _ _ _ | .neutral _ _ =>
              StorePres.bind (ih.whnf_pres true vctx _) fun wtf =>
                match wtf with
                | .pi dom ρ' body' =>
                  StorePres.bind (ih.eval_pres dom ρ') fun vd =>
                    StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
                      StorePres.bind (ih.eval_pres arg ρ) fun va => ih.eval_pres body' (ρ'.push va)
                | .lamType vd ρ' body' =>
                  StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
                    StorePres.bind (ih.eval_pres arg ρ) fun va => ih.inferOnly_pres vctx body' (ρ'.push va)
                | .sort _ | .lam _ _ _ | .neutral _ _ => StorePres.fail).pres acc' sA sB hsA hstStep)
        hfold
    have hind : ∀ (m : Nat) (hm : m ≤ args.size),
        ∃ (argsM : Fin m → Expr ζ ℓ₀ k) (Tm : Expr ζ ℓ vctx.size),
          (∀ i : Fin m, KExpr.Denotes E ℓ₀ k (args[i.val]'(by omega)) (argsM i)) ∧
          Val.Rep E Γ (steps ⟨m, by omega⟩) Tm ∧
          E[Γ] ⊢ ((H₀.instL fun j => ⟦ls j⟧).term.wkClosed).apps
            (fun i : Fin m => ((argsM i).instL fun j => ⟦ls j⟧).subst σ) : Tm := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨Fin.elim0, rTh, fun i => i.elim0, ?_, ?_⟩
        · rw [hstep0]; exact hrTh
        · simpa [Expr.apps] using hheadTy
      | succ m ihm =>
        intro hm
        obtain ⟨argsM, Tm, hargsM, hTmRep, hfTy⟩ := ihm (Nat.le_of_lt hm)
        have hstM := hstepFn ⟨m, hm⟩
        have hcast : (⟨m, hm⟩ : Fin args.size).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have hsucc : (⟨m, hm⟩ : Fin args.size).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
        rw [hcast, hsucc] at hstM
        obtain ⟨a', Tm1, haDen, hTm1Rep, happTy⟩ :=
          happStep (hstsInv ⟨m, by omega⟩) hTmRep hfTy hstM
        let argsM1 : Fin (m + 1) → Expr ζ ℓ₀ k := fun i =>
          if hi : i.val < m then argsM ⟨i.val, hi⟩ else a'
        refine ⟨argsM1, Tm1, fun i => ?_, hTm1Rep, ?_⟩
        · by_cases hi : i.val < m
          · simp only [argsM1, hi, ↓reduceDIte]; exact hargsM ⟨i.val, hi⟩
          · have heq : i.val = m := by omega
            simp only [argsM1, hi, ↓reduceDIte]
            simpa [heq] using haDen
        · rw [Expr.apps_last]
          have hinit : (fun i : Fin m => ((argsM1 i.castSucc).instL fun j => ⟦ls j⟧).subst σ) =
              (fun i : Fin m => ((argsM i).instL fun j => ⟦ls j⟧).subst σ) := by
            funext i; simp [argsM1, i.isLt]
          have hlast : argsM1 (Fin.last m) = a' := by simp [argsM1]
          rw [hinit, hlast]
          exact happTy
    obtain ⟨args', Tlast, hargsDen, hTlastRep, happsTy⟩ := hind args.size (Nat.le_refl _)
    obtain ⟨e', heDen, hback⟩ := KExpr.asHeadApp_denotes_backward hE hkE has hsizes hhd₀ hargsDen
    refine ⟨e', Tlast, heDen, ?_, hback hΓ happsTy⟩
    have hfin : (⟨args.size, Nat.lt_succ_self _⟩ : Fin (args.size + 1)) = Fin.last args.size := Fin.ext rfl
    rw [hfin, hstepLast] at hTlastRep
    exact hTlastRep

-- Large case split over every `KExpr` constructor for the unified `inferM` induction step.
private theorem infer_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (ihAll : ∀ m ≤ fuel, FuelSound kE ka E ℓ m) :
    ∀ {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferM kE ka ℓ (fuel + 1) vctx e ρ st = .ok (vt, st') →
      InferPost E ℓ vctx e ρ vt ∧ StoreInv E ℓ st' := by
  have ih := ihAll fuel (Nat.le_refl fuel)
  intro vctx e ρ vt_out st st_out hst hinf
  unfold inferM inferMStep at hinf
  refine withCache_sound (Inv := StoreInv E ℓ) (Post := InferPost E ℓ vctx e ρ) hst
    (fun s v₀ hs hlu => hs.2.2.2.2.1 vctx e ρ v₀ hlu)
    (fun s v₀ hs hp => hs.insertInfer hp)
    ?_ ?_ hinf
  · -- Goal 1: `StoreInv` preservation on the core `inferM` body
    have hheadPres : StorePres (StoreInv E ℓ) (match e.asHeadApp with
        | some (kh, args) => do
          StoreM.guard (checkHeadValid kE ℓ ρ.levels kh && e.headArgSizesOk kE)
          let kh' := kh.instLevels ρ.levels
          let (lsEnv, tyKExpr) ← StoreM.ofOption (headTypeKExpr kE kh')
          let th ← evalM kE ka ℓ fuel tyKExpr (VEnv.mk lsEnv [])
          foldlMStore (fun tf arg => do
            let ta ← inferM kE ka ℓ fuel vctx arg ρ
            match tf with
            | .lamType vd ρ' body' => do
              StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
              let va ← evalM kE ka ℓ fuel arg ρ
              inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
            | _ => do
              let wtf ← whnfM kE ka ℓ fuel true vctx tf
              match wtf with
              | .pi dom ρ' body' => do
                let vd ← evalM kE ka ℓ fuel dom ρ'
                StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
                let va ← evalM kE ka ℓ fuel arg ρ
                evalM kE ka ℓ fuel body' (ρ'.push va)
              | .lamType vd ρ' body' => do
                StoreM.guardConv (convM kE ka ℓ fuel vctx ta vd)
                let va ← evalM kE ka ℓ fuel arg ρ
                inferOnlyM kE ka ℓ fuel vctx body' (ρ'.push va)
              | _ => StoreM.fail) th args
        | none => StoreM.fail) := by
      cases e.asHeadApp with
      | none => exact StorePres.fail
      | some p => rcases p with ⟨kh, args⟩; dsimp only; store_pres ih
    refine (?_ : StorePres (StoreInv E ℓ) _).pres
    cases e with
    | head _ | ind _ _ _ _ _ | ctor _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _
    | quot _ _ _ _ | quotMk _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ => exact hheadPres
    | proj pu p s fi e =>
      refine StorePres.bind (StorePres.guard _) fun _ =>
        StorePres.bind (ih.infer_pres vctx e ρ) fun tmaj =>
        StorePres.bind (ih.whnf_pres true vctx tmaj) fun wtmaj => ?_
      cases wtmaj with
      | neutral hh spI =>
        cases hh with
        | head kh =>
          cases kh with
          | ind p' s' fls =>
            refine StorePres.bind (StorePres.guard _) fun _ => ?_
            cases kE[p]? with
            | none => exact StorePres.fail
            | some ent =>
              cases ent with
              | «inductive» kI =>
                refine StorePres.bind (StorePres.guard _) fun _ => ?_
                cases kI.ctors[s]? with
                | none => exact StorePres.fail
                | some cs =>
                  refine StorePres.bind (StorePres.guard _) fun _ => ?_
                  cases kI.indices[s]? with
                  | none => exact StorePres.fail
                  | some idxTele =>
                    refine StorePres.bind (StorePres.guard _) fun _ => ?_
                    dsimp only
                    cases kProjMotiveBody pu p s kI cs[0]! fls fi with
                    | none => exact StorePres.fail
                    | some mb =>
                      exact StorePres.bind (StorePres.guardOpt _) fun _ =>
                        StorePres.bind (ih.eval_pres e ρ) fun _ => ih.eval_pres mb _
              | _ => exact StorePres.fail
          | _ => exact StorePres.fail
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | bvar idx => exact StorePres.bind (StorePres.ofOption _) fun v => ih.inferVal_pres vctx v
    | sort fl => exact StorePres.bind (StorePres.guard _) fun _ => StorePres.pure _
    | const pos fls =>
      refine StorePres.bind (StorePres.ofOption _) fun p =>
        StorePres.bind (StorePres.guard _) fun _ => ih.eval_pres p.2 _
    | natLit _ _ => exact StorePres.bind (StorePres.guard _) fun _ => StorePres.pure _
    | strLit spStr _ =>
      cases ka.strPos? with
      | none => exact StorePres.fail
      | some sa => exact StorePres.bind (StorePres.guard _) fun _ => ih.eval_pres _ _
    | app f a =>
      refine StorePres.bind (ih.infer_pres vctx f ρ) fun tf =>
        StorePres.bind (ih.infer_pres vctx a ρ) fun ta => ?_
      cases tf with
      | lamType vd ρ' body' =>
        exact StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
          StorePres.bind (ih.eval_pres a ρ) fun va => ih.inferOnly_pres vctx body' (ρ'.push va)
      | _ =>
        refine StorePres.bind (ih.whnf_pres true vctx _) fun wtf => ?_
        cases wtf with
        | pi dom ρ' body' =>
          exact StorePres.bind (ih.eval_pres dom ρ') fun vd =>
            StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
              StorePres.bind (ih.eval_pres a ρ) fun va => ih.eval_pres body' (ρ'.push va)
        | lamType vd ρ' body' =>
          exact StorePres.bind (StorePres.guardConv (ih.conv_pres vctx ta vd)) fun _ =>
            StorePres.bind (ih.eval_pres a ρ) fun va => ih.inferOnly_pres vctx body' (ρ'.push va)
        | _ => exact StorePres.fail
    | lam dom body =>
      refine StorePres.bind (ih.infer_pres vctx dom ρ) fun td =>
        StorePres.bind (ih.whnf_pres true vctx td) fun wtd => ?_
      cases wtd with
      | sort _ =>
        exact StorePres.bind (ih.eval_pres dom ρ) fun vd =>
          StorePres.bind (ih.infer_pres (vctx.push vd) body _) fun _ => StorePres.pure _
      | _ => exact StorePres.fail
    | forallE dom body =>
      refine StorePres.bind (ih.infer_pres vctx dom ρ) fun td =>
        StorePres.bind (ih.whnf_pres true vctx td) fun wtd => ?_
      cases wtd with
      | sort _ =>
        refine StorePres.bind (ih.eval_pres dom ρ) fun vd =>
          StorePres.bind (ih.infer_pres (vctx.push vd) body _) fun tb =>
          StorePres.bind (ih.whnf_pres true (vctx.push vd) tb) fun wtb => ?_
        cases wtb with
        | sort _ => exact StorePres.pure _
        | _ => exact StorePres.fail
      | _ => exact StorePres.fail
    | letE ty val body =>
      refine StorePres.bind (ih.infer_pres vctx ty ρ) fun tty =>
        StorePres.bind (ih.whnf_pres true vctx tty) fun wtty => ?_
      cases wtty with
      | sort _ =>
        exact StorePres.bind (ih.eval_pres ty ρ) fun vty =>
          StorePres.bind (ih.infer_pres vctx val ρ) fun tval =>
            StorePres.bind (StorePres.guardConv (ih.conv_pres vctx tval vty)) fun _ =>
              StorePres.bind (ih.eval_pres val ρ) fun vval =>
                ih.infer_pres vctx body (ρ.push vval)
      | _ => exact StorePres.fail
  · -- Goal 2: semantic `InferPost` on the core `inferM` body
    intro vt st' hinf n ℓ₀ k Γ ls σ hΓ hctx hρ hσ hℓ hlsParam hsurj
    have hvctxSz : vctx.size = n := hctx.1
    subst hvctxSz
    change ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ vctx.size),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T'
    cases hρ with | mk hρls hdρls hρvs hdρvs =>
    have hρ' : EnvRep E Γ ρ ls σ := .mk hρls hdρls hρvs hdρvs
    have happStep := fun {fE Tf tf arg vtOut sA sB} hsA htfRep hfTy hstep =>
      infer_step_happ (fE := fE) (Tf := Tf) (tf := tf) (arg := arg) (vtOut := vtOut) (sA := sA) (sB := sB)
        hE ih hΓ hctx hρ' hσ hℓ hlsParam hsurj hsA htfRep hfTy hstep
    cases e with
    | bvar idx =>
      obtain ⟨v, hv, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      have hlt : idx < k := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hv; cases hv
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
      subst hv
      have hrep := hdρvs idx hlt
      obtain ⟨T, hT, hty⟩ := ih.inferVal hst hΓ hctx hrep (hσ ⟨k - 1 - idx, by omega⟩) hinf
      exact ⟨.var ⟨k - 1 - idx, by omega⟩, T, .bvar hlt, hT, by dsimp only [Expr.instL, Expr.subst]; exact hty⟩
    | sort fl =>
      obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      rw [hρls] at hv
      obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
      refine ⟨.sort ⟦rl⟧, .sort ⟦(rl.inst ls).succ⟧, .sort hrl,
        .sort (.succ (hrl.inst hρls hdρls)), ?_⟩
      dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk]
      exact Defeq.sortDF
    | const pos fls =>
      obtain ⟨p, hgc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      cases p with | mk nlevels ty =>
      obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨hflsSz, hflsVal⟩ := hv
      rw [hρls] at hflsVal
      obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
      obtain ⟨kind, η, hlu, htyDen⟩ := hkE.getConst hgc
      have hρc : EnvRep E Γ (VEnv.mk (fls.map (·.inst ρ.levels)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
        .mk (by simp [hflsSz]) (by simpa using envRep_inst_levels hflsSz hdrls hρls hdρls) rfl (fun _ hi => absurd hi (by omega))
      obtain ⟨r, hr, hdefr⟩ := ih.eval hst hΓ htyDen hρc hinf
      have hwf := hE.constEntryWF η
      have ⟨u, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
      have hsub : ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.elim0 : Subst ζ ℓ 0 vctx.size) =
          ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).wkClosed :=
        Expr.subst_closed (n := vctx.size) _ (Fin.elim0 : Subst ζ ℓ 0 vctx.size)
      have hct_eq := hsub ▸ hdefr _ (hsub.symm ▸ hct)
      refine ⟨.const η (fun j => ⟦rls j⟧), r, .const hlu hflsSz hdrls, hr, ?_⟩
      dsimp only [Expr.instL, Expr.subst]; rw [level_mk_inst_fn]
      exact (TypeEq.ofDefEq hct_eq).conv (Defeq.constDF hct)
    | head _ | ind _ _ _ _ _ | ctor _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _
    | quot _ _ _ _ | quotMk _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ =>
      exact infer_step_headApp hE hkE ih hst hΓ hctx hρ' hσ hℓ hlsParam hsurj hinf
    | natLit np num =>
      obtain ⟨hnp, hinf⟩ := storeM_guard_bind_eq_some hinf
      simp only [beq_iff_eq] at hnp
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      obtain ⟨ηNat, hluNat⟩ := hka.nat np hnp
      refine ⟨Expr.natLit ηNat num, Expr.nat ηNat, .natLit hluNat, nat_head_rep hluNat, ?_⟩
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst]
      exact Expr.natLit_typed (E := E) (Γ := Γ) ηNat num
    | strLit spStr str =>
      cases hsp : ka.strPos? with
      | none => rw [hsp] at hinf; exact absurd hinf storeM_fail_ne_some
      | some sa =>
        rw [hsp] at hinf; dsimp only at hinf
        obtain ⟨hposEq, hinf⟩ := storeM_guard_bind_eq_some hinf
        simp only [beq_iff_eq] at hposEq
        obtain ⟨ηNat, ηList, ηChar, ηOfNat, ηOfList, strTy, strLv,
            hN, hL, hC, hON, hOL, hStrTyDen, hstrTy', htyStr⟩ :=
          strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
        rw [hposEq] at hN hL hC hON hOL
        obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hinf
        refine ⟨Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str, rT,
          .strLit hN hL hC hON hOL, hrT, ?_⟩
        rw [strLit_instL_subst_eq]
        exact (TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr
    | proj pu p s fi fe =>
      exact infer_step_proj hE hkE hka ihAll hst hΓ hctx hρ' hσ hℓ hlsParam hsurj hinf
    | app f a =>
      obtain ⟨tf, s1, htf, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hst hΓ hctx hρ' hσ hℓ hlsParam hsurj htf
      obtain ⟨a', R, haDen, hvtRep, happTy⟩ := happStep (ih.infer_inv hst htf) htfRep hfTy hinf
      exact ⟨.app f' a', R, .app hfDen haDen, hvtRep, by dsimp only [Expr.instL, Expr.subst]; exact happTy⟩
    | lam dom body =>
      obtain ⟨td, s1, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtd, s2, hwtd, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htd
      have hs2 := ih.whnf_inv hs1 hwtd
      cases wtd with
      | sort u =>
        obtain ⟨vd, s3, hvd, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tb, s4, htb, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvd
        obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hst hΓ hctx hρ' hσ hℓ hlsParam hsurj htd
        obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hs1 hΓ hctx htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
        cases hrTd with | sort hu =>
        have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
        obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs2 hΓ hdomDen hρ' hvd
        have hDEq := hdefD _ hdomSort
        have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
        have hctx' : VCtxRep E (Γ.snoc rD) (vctx.push vd) := hctx.push hΓ' hrD
        have hρ_lift := EnvRep.push_fresh rD hρ'
        have hσ_lift := envTyped_lift hΓ' hσ
        have hsurj_lift : ∃ τ' : Ren (vctx.size + 1) (k + 1), ∀ j : Var (vctx.size + 1), σ.lift (τ' j) = .var j := by
          obtain ⟨τ, hτ⟩ := hsurj
          refine ⟨τ.lift, fun j => ?_⟩
          cases j using Fin.lastCases with
          | last => simp [Ren.lift, Subst.lift_last]
          | cast v => rw [Ren.lift_castSucc, Subst.lift_castSucc, hτ v]; dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]; simp only [v.isLt, ↓reduceDIte]
        obtain ⟨body', B, hbodyDen, _, hbodyTy⟩ := ih.infer hs3 hΓ' hctx' hρ_lift hσ_lift hℓ hlsParam hsurj_lift htb
        have hbodyTy' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
            (body'.instL fun j => ⟦ls j⟧).subst σ.lift : B :=
          Defeq.snocConv hDEq.symm hbodyTy
        have ⟨uB, hBsort⟩ := hbodyTy.regular
        have hBsort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢ B : .sort uB :=
          Defeq.snocConv hDEq.symm hBsort
        have hlamTy := Defeq.lamDF hDEq hBsort' hBsort hbodyTy' hbodyTy
        have hπEq := Defeq.forallEDF hDEq hBsort' hBsort
        refine ⟨.lam dom' body', .forallE rD B, .lam hdomDen hbodyDen,
          .lamType hrD hρ' hbodyDen hbodyTy, ?_⟩
        dsimp only [Expr.instL, Expr.subst]
        exact (TypeEq.ofDefEq hπEq).conv hlamTy.left
      | _ => exact absurd hinf storeM_fail_ne_some
    | forallE dom body =>
      obtain ⟨td, s1, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtd, s2, hwtd, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htd
      have hs2 := ih.whnf_inv hs1 hwtd
      cases wtd with
      | sort u =>
        obtain ⟨vd, s3, hvd, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tb, s4, htb, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨wtb, s5, hwtb, hinf⟩ := storeM_bind_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvd
        have hs4 := ih.infer_inv hs3 htb
        cases wtb with
        | sort w =>
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hst hΓ hctx hρ' hσ hℓ hlsParam hsurj htd
          obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hs1 hΓ hctx htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
          cases hrTd with | sort hu =>
          have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
            (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
          obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs2 hΓ hdomDen hρ' hvd
          have hDEq := hdefD _ hdomSort
          have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
          have hctx' : VCtxRep E (Γ.snoc rD) (vctx.push vd) := hctx.push hΓ' hrD
          have hsurj_lift : ∃ τ' : Ren (vctx.size + 1) (k + 1), ∀ j : Var (vctx.size + 1), σ.lift (τ' j) = .var j := by
            obtain ⟨τ, hτ⟩ := hsurj
            refine ⟨τ.lift, fun j => ?_⟩
            cases j using Fin.lastCases with
            | last => simp [Ren.lift, Subst.lift_last]
            | cast v => rw [Ren.lift_castSucc, Subst.lift_castSucc, hτ v]; dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]; simp only [v.isLt, ↓reduceDIte]
          obtain ⟨body', Tb, hbodyDen, htbRep, hbodyTy⟩ :=
            ih.infer hs3 hΓ' hctx' (EnvRep.push_fresh rD hρ') (envTyped_lift hΓ' hσ) hℓ hlsParam hsurj_lift htb
          obtain ⟨rTb, hrTb, hdefTb⟩ := ih.whnf hs4 hΓ' hctx' htbRep ⟨_, hbodyTy.regular.choose_spec⟩ hwtb
          cases hrTb with | sort hw =>
          have hbodySort : E[Γ.snoc rD] ⊢ (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
            (TypeEq.ofDefEq (hdefTb _ hbodyTy.regular.choose_spec)).conv hbodyTy
          have hbodySort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
              (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
            Defeq.snocConv hDEq.symm hbodySort
          refine ⟨.forallE dom' body', .sort ⟦RawLevel.imax _ _⟧, .forallE hdomDen hbodyDen,
            .sort (.imax hu hw), ?_⟩
          dsimp only [Expr.instL, Expr.subst]
          exact Defeq.forallEDF hdomSort hbodySort' hbodySort'
        | _ => exact absurd hinf storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some
    | letE ty val body =>
      obtain ⟨tty, s1, htty, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtty, s2, hwtty, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htty
      have hs2 := ih.whnf_inv hs1 hwtty
      cases wtty with
      | sort _ =>
        obtain ⟨vty, s3, hvty, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tval, s4, htval, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨s5, hcval, hinf⟩ := storeM_guardConv_bind_eq_some hinf
        obtain ⟨vval, s6, hvval, hinf⟩ := storeM_bind_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvty
        have hs4 := ih.infer_inv hs3 htval
        have hs5 := ih.conv_inv hs4 hcval
        have hs6 := ih.eval_inv hs5 hvval
        obtain ⟨ty', Tty, htyDen, httyRep, htyTy⟩ := ih.infer hst hΓ hctx hρ' hσ hℓ hlsParam hsurj htty
        obtain ⟨rTty, hrTty, hdefTty⟩ := ih.whnf hs1 hΓ hctx httyRep ⟨_, htyTy.regular.choose_spec⟩ hwtty
        cases hrTty with | sort _ =>
        have htySort : E[Γ] ⊢ (ty'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTty _ htyTy.regular.choose_spec)).conv htyTy
        obtain ⟨rTy, hrTy, hdefTy⟩ := ih.eval hs2 hΓ htyDen hρ' hvty
        have hTyEq := hdefTy _ htySort
        obtain ⟨val', Tval, hvalDen, htvalRep, hvalTy⟩ := ih.infer hs3 hΓ hctx hρ' hσ hℓ hlsParam hsurj htval
        have hvalTy' : E[Γ] ⊢ (val'.instL fun j => ⟦ls j⟧).subst σ : (ty'.instL fun j => ⟦ls j⟧).subst σ :=
          ((TypeEq.ofDefEq (ih.conv hs4 hΓ hctx htvalRep hrTy hvalTy.regular.choose_spec hTyEq.right hcval)).trans
            (.ofDefEq hTyEq.symm)).conv hvalTy
        obtain ⟨rVal, hrVal, hdefVal⟩ := ih.eval hs5 hΓ hvalDen hρ' hvval
        have hValEq := hdefVal _ hvalTy'
        have hsurj_ext : ∃ τ' : Ren vctx.size (k + 1), ∀ j : Var vctx.size, (σ.extend rVal) (τ' j) = .var j := by
          obtain ⟨τ, hτ⟩ := hsurj
          exact ⟨fun j => (τ j).castSucc, fun j => by rw [Subst.extend_castSucc, hτ j]⟩
        obtain ⟨body', R, hbodyDen, hvtRep, hbodyTy⟩ :=
          ih.infer hs6 hΓ hctx (hρ'.push hrVal) (hσ.extend hValEq.right) hℓ hlsParam hsurj_ext hinf
        have hbodyV : E[Γ] ⊢ ((body'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((val'.instL fun j => ⟦ls j⟧).subst σ) : R := by
          rw [Expr.inst_subst_lift]
          have hcongr : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend rVal) ≡
              (body'.instL fun j => ⟦ls j⟧).subst (σ.extend ((val'.instL fun j => ⟦ls j⟧).subst σ)) : R := by
            refine Defeq.subst_congr_or_eq hE hΓ ?_ hbodyTy
            intro w
            cases w using Fin.lastCases with
            | last => exact .inr ⟨_, by simpa using hValEq.symm⟩
            | cast v => exact .inl (by simp)
          exact hcongr.right
        have ⟨_, hRsort⟩ := hbodyV.regular
        refine ⟨.letE ty' val' body', R, .letE htyDen hvalDen hbodyDen, hvtRep, ?_⟩
        dsimp only [Expr.instL, Expr.subst]
        exact (Defeq.zeta htySort hvalTy' hRsort hbodyV).left
      | _ => exact absurd hinf storeM_fail_ne_some

/-! ### Mutual Fuel Induction & Public Stage 1 + Stage 3 Soundness Theorems -/

private theorem fuelSound_strong {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) :
    ∀ (fuel : Nat) (m : Nat), m ≤ fuel → FuelSound kE ka E ℓ m
  | 0, m, hm => by
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst h0
    exact
      ⟨fun _ h => by simp [evalM] at h,
       fun _ h => by simp [applyM] at h,
       fun _ h => by simp [whnfM] at h,
       fun hst h => by
         simp only [whnfToNatM] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨fun hres => absurd hres (by simp), hst⟩,
       fun _ h => by simp [inferValM] at h,
       fun _ h => by simp [inferOnlyM] at h,
       fun hst h => by
         simp only [convM, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hst, fun hf => by cases hf⟩,
       fun _ h => by simp [quoteM] at h,
       fun _ h => by simp [inferM] at h⟩
  | fuel + 1, m, hm => by
    by_cases hlt : m ≤ fuel
    · exact fuelSound_strong (ℓ := ℓ) hE hkE hka fuel m hlt
    · have hmEq : m = fuel + 1 := by omega
      subst hmEq
      have ihAll := fuelSound_strong (ℓ := ℓ) hE hkE hka fuel
      have ih := ihAll fuel (Nat.le_refl fuel)
      exact
        ⟨eval_step hE ih,
         apply_step hE ih,
         whnf_step hE hkE hka ih,
         whnfToNat_step hE ih,
         inferVal_step hE hkE hka ih,
         inferOnly_step hE hkE hka ih,
         conv_step hE hkE ihAll,
         quote_step hE hkE ih,
         infer_step hE hkE hka ihAll⟩

private theorem fuelSound_ind {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (fuel : Nat) :
    FuelSound kE ka E ℓ fuel :=
  fuelSound_strong hE hkE hka fuel fuel (Nat.le_refl fuel)

/-! #### Memoised (`Store`-threading) soundness theorems -/

/-- Soundness of memoised value evaluation (`evalM`). -/
theorem evalM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (hev : evalM kE ka ℓ fuel e ρ st = .ok (v, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ v r ∧
        ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).eval_inv hst hev,
   (fuelSound_ind hE hkE hka fuel).eval hst hΓ he hρ hev⟩

/-- Soundness of stateful value application (`applyM`). -/
theorem applyM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (happ : applyM kE ka ℓ fuel vf va st = .ok (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).apply_inv hst happ,
   (fuelSound_ind hE hkE hka fuel).apply hst hΓ hf ha happ⟩

/-- Soundness of memoised weak-head normalization (`whnfM`). -/
theorem whnfM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hw : whnfM kE ka ℓ fuel unfoldDelta vctx v st = .ok (w, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ w r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).whnf_inv hst hw,
   (fuelSound_ind hE hkE hka fuel).whnf hst hΓ hctx hv ht hw⟩

/-- Soundness of memoised value type inference (`inferValM`). -/
theorem inferValM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hinf : inferValM kE ka ℓ fuel vctx v st = .ok (vt, st')) :
    StoreInv E ℓ st' ∧
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).inferVal_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).inferVal hst hΓ hctx hv ht hinf⟩

/-- Soundness of memoised unchecked type inference on well-typed expressions (`inferOnlyM`). -/
theorem inferOnlyM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (hinf : inferOnlyM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) :
    StoreInv E ℓ st' ∧
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).inferOnly_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).inferOnly hst hΓ hctx he hρ ht hinf⟩

/-- Soundness of memoised strong definitional equality on values (`convM`), preserving `StoreInv`
even when returning `false`. -/
theorem convM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hconv : convM kE ka ℓ fuel vctx v₁ v₂ st = (res, st')) :
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ vctx v₁ v₂) :=
  (fuelSound_ind hE hkE hka fuel).2.2.2.2.2.2.1 hst hconv

/-- Soundness of memoised type conversion on values (`convTypesM`). -/
theorem convTypesM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val}
    {A B : Expr ζ ℓ n} {u₁ u₂ : Level ℓ} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv₁ : Val.Rep E Γ v₁ A) (hv₂ : Val.Rep E Γ v₂ B)
    (hA : E[Γ] ⊢ A : .sort u₁) (hB : E[Γ] ⊢ B : .sort u₂)
    (hconv : convTypesM kE ka ℓ fuel vctx v₁ v₂ st = (true, st')) :
    StoreInv E ℓ st' ∧ (E[Γ] ⊢ A ≡ B typ) :=
  have ⟨hs', hpost⟩ := convM_sound hE hkE hka hst hconv
  ⟨hs', .ofDefEq (hpost rfl hΓ hctx hv₁ hv₂ hA hB)⟩

/-- Soundness of stateful value readback (`quoteM`). -/
theorem quoteM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hq : quoteM kE ka ℓ fuel vctx v st = .ok (ke, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).quote_inv hst hq,
   (fuelSound_ind hE hkE hka fuel).quote hst hΓ hctx hv ht hq⟩

/-- Soundness of memoised full type inference (`inferM`) under `EnvTyped`. -/
theorem inferM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hΓ : E[Γ] ⊢ ok) (hctx : VCtxRep E Γ vctx)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hinf : inferM kE ka ℓ fuel vctx e ρ st = .ok (vt, st'))
    (hℓ : ℓ₀ = ℓ)
    (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j) :
    StoreInv E ℓ st' ∧
      ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
        KExpr.Denotes E ℓ₀ k e e' ∧
        Val.Rep E Γ vt T ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).infer_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).infer hst hΓ hctx hρ hσ hℓ hls hsurj hinf⟩

/-! #### Store-invariant preservation theorems (context-free) -/

theorem evalM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : evalM kE ka ℓ fuel e ρ st = .ok (v, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).eval_inv hst h

theorem applyM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vf va vr : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : applyM kE ka ℓ fuel vf va st = .ok (vr, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).apply_inv hst h

theorem whnfM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat} {unfoldDelta : Bool}
    {vctx : VCtx} {v w : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : whnfM kE ka ℓ fuel unfoldDelta vctx v st = .ok (w, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).whnf_inv hst h

theorem inferValM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {v vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferValM kE ka ℓ fuel vctx v st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).inferVal_inv hst h

theorem inferOnlyM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferOnlyM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).inferOnly_inv hst h

theorem convM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : convM kE ka ℓ fuel vctx v₁ v₂ st = (res, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).conv_inv hst h

theorem quoteM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {v : Val} {ke : KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : quoteM kE ka ℓ fuel vctx v st = .ok (ke, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).quote_inv hst h

theorem inferM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vctx : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferM kE ka ℓ fuel vctx e ρ st = .ok (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).infer_inv hst h

/-! #### Pure entry-point soundness theorems (starting from `Store.empty`) -/

private theorem except_toOption_eq_some {ε α : Type} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | «ok» x => cases h; rfl

/-- Soundness of value evaluation (`eval`). -/
theorem eval_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (hev : eval kE ℓ fuel e ρ ka = some v) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T := by
  unfold eval at hev
  rw [Option.map_eq_some_iff] at hev
  obtain ⟨⟨v', st'⟩, hev', rfl⟩ := hev
  exact (evalM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ he hρ (except_toOption_eq_some hev')).2

/-- Soundness of value application (`apply`). -/
theorem apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (happ : apply kE ℓ fuel vf va ka = some vr) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T := by
  unfold apply at happ
  rw [Option.map_eq_some_iff] at happ
  obtain ⟨⟨vr', st'⟩, happ', rfl⟩ := happ
  exact (applyM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hf ha (except_toOption_eq_some happ')).2

/-- Soundness of weak-head normalization (`whnf`). -/
theorem whnf_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hw : whnf kE ℓ fuel unfoldDelta vctx v ka = some w) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  unfold whnf at hw
  rw [Option.map_eq_some_iff] at hw
  obtain ⟨⟨w', st'⟩, hw', rfl⟩ := hw
  exact (whnfM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hctx hv ht (except_toOption_eq_some hw')).2

/-- Soundness of value type inference (`inferVal`). -/
theorem inferVal_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hinf : inferVal kE ℓ fuel vctx v ka = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T := by
  unfold inferVal at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferValM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hctx hv ht (except_toOption_eq_some hinf')).2

/-- Soundness of unchecked type inference on well-typed expressions (`inferOnly`). -/
theorem inferOnly_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (hinf : inferOnly kE ℓ fuel vctx e ρ ka = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  unfold inferOnly at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferOnlyM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hctx he hρ ht (except_toOption_eq_some hinf')).2

/-- Soundness of strong definitional equality on values (`conv`). -/
theorem conv_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (hconv : conv kE ℓ fuel vctx v₁ v₂ ka = true) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  unfold conv at hconv
  cases hc : convM kE ka ℓ fuel vctx v₁ v₂ Store.empty with
  | mk b st' =>
    rw [hc] at hconv; dsimp only at hconv; subst hconv
    exact (convM_sound hE hkE hka (StoreInv.empty E ℓ) hc).2 rfl hΓ hctx hv₁ hv₂ ht₁ ht₂

/-- Soundness of type conversion on values (`convTypes`, `TypeEqSpec`). -/
theorem convTypes_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val}
    {A B : Expr ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hv₁ : Val.Rep E Γ v₁ A) (hv₂ : Val.Rep E Γ v₂ B)
    (hA : E[Γ] ⊢ A : .sort u₁) (hB : E[Γ] ⊢ B : .sort u₂)
    (hconv : convTypes kE ℓ fuel vctx v₁ v₂ ka = true) :
    E[Γ] ⊢ A ≡ B typ :=
  .ofDefEq (conv_sound hE hkE hka hΓ hctx hv₁ hv₂ hA hB hconv)

/-- Soundness of value readback (`quote`). -/
theorem quote_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hq : quote kE ℓ fuel vctx v ka = some ke) :
    ∃ r : Expr ζ ℓ n,
      KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  unfold quote at hq
  rw [Option.map_eq_some_iff] at hq
  obtain ⟨⟨ke', st'⟩, hq', rfl⟩ := hq
  exact (quoteM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hctx hv ht (except_toOption_eq_some hq')).2

/-- Soundness of full type inference (`infer`) under `EnvTyped`. -/
theorem infer_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {vctx : VCtx} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hinf : infer kE ℓ fuel vctx e ρ ka = some vt)
    (hℓ : ℓ₀ = ℓ)
    (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j) :
    ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧
      Val.Rep E Γ vt T ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  unfold infer at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hctx hρ hσ (except_toOption_eq_some hinf') hℓ hls hsurj).2

end Metalean.Checker.Value
