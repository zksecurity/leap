import Layered.Nbe.Motives
import Metalean.Checker.Acceleration.Decide

/-!
# Metalean Equations for the Remaining 7 `NatOp`s and `WorldAgreesC.nativeSound` Discharge

Proves pure-`Metalean` `NatOpEq` theorems (zero `sorry`, zero `EIO`/`bv_decide`, pure
`[propext, Classical.choice, Quot.sound]`) for the 7 non-primitive-recursive `Nat` operations
not covered by `AccelVerify.lean` (`Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.gcd`, `Nat.land`,
`Nat.lor`, `Nat.xor`), abstracting over both Lean 4.29/4.34 inductive `Decidable` and Lean 4.35
structure `Decidable` via `Metalean.Checker.Acceleration.Decide.Reduces`:

1. **Shared decidability predicates & non-dependent `dite`** (`DecLe`, `DecEqNat`, `DecEqBool`,
   `cdite_reduces`).
2. **Fuel-recursion engine** (`fuelRec_natOpEq`) → `natDiv_eq` (`Nat.div`) and `natMod_eq`
   (`Nat.mod`), plus `natShiftRight_eq` (`Nat.shiftRight`).
3. **Well-founded fuel-fixpoint engine** (`natFix_natOpEq`, matching `WellFounded.Nat.fix`) →
   `natGcd_eq` (`Nat.gcd`), `natBitwise_eq`, `natLand_eq` (`Nat.land`), `natLor_eq` (`Nat.lor`),
   and `natXor_eq` (`Nat.xor`).
4. **End-to-end `WorldAgreesC.nativeSound` discharge** (`litN_defeq_natLit`,
   `nativeSound_of_all_natOpEq`) covering all 14 `nbe.NatOp` variants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Metalean.Checker.Acceleration
open Leap.EndStatement (denoteCoord litC litN)
open Layered.Nbe

namespace Layered.Nbe.Sound

/-! ### 0. Small Closed-Term Helpers -/

private theorem wk_sort0 {ζ : Sigs} {ℓ n : Nat} (u : Level ℓ) :
    (Expr.sort u : Expr ζ ℓ n).wk = .sort u := rfl

private theorem wk_nat0 {ζ : Sigs} {ℓ n : Nat} (ηNat : Head ζ (.inductive Nat.sig)) :
    (Expr.nat ηNat : Expr ζ ℓ n).wk = Expr.nat ηNat := by
  simp [Expr.nat, Expr.wk, Fin.fun_vecEmpty]

private theorem wk_false0 {ζ : Sigs} {ℓ n : Nat} (ηFalse : Head ζ (.inductive False.sig)) :
    (Expr.false ηFalse : Expr ζ ℓ n).wk = Expr.false ηFalse := by
  simp [Expr.false, Expr.wk, Fin.fun_vecEmpty]

private abbrev nil0 (ζ : Sigs) : Metalean.Ctx ζ 0 0 0 := .nil

private theorem subst_wk_id0 {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) (w : Expr ζ ℓ n) :
    e.wk.subst (Subst.extend Subst.id w) = e := by
  simpa using Expr.wk_subst_extend (σ := Subst.id) (e₁ := e) (e₂ := w)

private theorem false_typed0 {ζ : Sigs} {E : Env ζ} (ηFalse : Head ζ (.inductive False.sig)) :
    E[nil0 ζ] ⊢ Expr.false ηFalse : .sort (E.get ηFalse).block.level{(![] : Fin 0 → Level 0)} :=
  Defeq.indDF (E := E) (Γ := nil0 ζ) (η := ηFalse) (s := ⟨0, by decide⟩) (ls := ![])
    (fun p => p.elim0) (fun i => i.elim0)

private theorem nat_typed0 {ζ : Sigs} {E : Env ζ} (ηNat : Head ζ (.inductive Nat.sig)) :
    E[nil0 ζ] ⊢ Expr.nat ηNat : .sort (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} :=
  Defeq.indDF (E := E) (Γ := nil0 ζ) (η := ηNat) (s := ⟨0, by decide⟩) (ls := ![])
    (fun p => p.elim0) (fun i => i.elim0)

private theorem bool_typed0 {ζ : Sigs} {E : Env ζ} (ηBool : Head ζ (.inductive Bool.sig)) :
    E[nil0 ζ] ⊢ Expr.bool ηBool : .sort (E.get ηBool).block.level{(![] : Fin 0 → Level 0)} :=
  Defeq.indDF (E := E) (Γ := nil0 ζ) (η := ηBool) (s := ⟨0, by decide⟩) (ls := ![])
    (fun p => p.elim0) (fun i => i.elim0)

private theorem wk_bool0 {ζ : Sigs} {ℓ n : Nat} (ηBool : Head ζ (.inductive Bool.sig)) :
    (Expr.bool ηBool : Expr ζ ℓ n).wk = Expr.bool ηBool := by
  simp [Expr.bool, Expr.wk, Fin.fun_vecEmpty]

/-! ### 1. Representation-Independent Decidability Predicates -/

section NatOps

variable {ζ : Sigs} (E : Env ζ) (ηNat : Head ζ (.inductive Nat.sig))
  {kd : ConstKind} (ηDite : Head ζ (.const kd 1))
  (ηFalse : Head ζ (.inductive False.sig))

/-- `Nat.le a b` in `Metalean` (`ℓ = 0, n = 0`). -/
abbrev natLe (ηLe : Head ζ (.inductive Nat.le.sig)) (a b : Expr ζ 0 0) : Expr ζ 0 0 :=
  .ind ηLe 0 ![] ![a] ![b]

/-- `dite (b ≤ a) (Nat.decLe b a) t e` reduces to branch `decide (b ≤ a)` on closed numerals. -/
def DecLe (ηLe : Head ζ (.inductive Nat.le.sig)) {kl : ConstKind}
    (ηDecLe : Head ζ (.const kl 0)) : Prop :=
  ∀ b a : Nat,
    Decide.Reduces E ηNat ηDite ηFalse
      (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
      (Expr.op₂ ηDecLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
      (decide (b ≤ a))

/-- `dite (a = b) (instDecidableEqNat a b) t e` reduces to branch `(a == b)` on closed numerals. -/
def DecEqNat (ηEq : Head ζ (.inductive Eq.sig)) {ki : ConstKind}
    (ηInst : Head ζ (.const ki 0)) : Prop :=
  ∀ a b : Nat,
    Decide.Reduces E ηNat ηDite ηFalse
      (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat b))
      (Expr.op₂ ηInst (Expr.natLit ηNat a) (Expr.natLit ηNat b))
      (a == b)

/-- `dite (a = b) (instDecidableEqBool a b) t e` reduces to branch `(a == b)` on closed booleans. -/
def DecEqBool (ηEq : Head ζ (.inductive Eq.sig)) (ηBool : Head ζ (.inductive Bool.sig))
    {ki : ConstKind} (ηInst : Head ζ (.const ki 0)) : Prop :=
  ∀ a b : Bool,
    Decide.Reduces E ηNat ηDite ηFalse
      (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) (Expr.boolLit ηBool a) (Expr.boolLit ηBool b))
      (Expr.op₂ ηInst (Expr.boolLit ηBool a) (Expr.boolLit ηBool b))
      (a == b)

/-- Non-dependent `dite P d (fun _ => t) (fun _ => e)` at `Nat` reduces to `cond v t e`
whenever `Decide.Reduces E ηNat ηDite ηFalse P d v` holds (works uniformly for both inductive
and structure `Decidable`). -/
theorem cdite_reduces {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kd : ConstKind} {ηDite : Head ζ (.const kd 1)}
    {ηFalse : Head ζ (.inductive False.sig)}
    {P d t e : Expr ζ 0 0} {v : Bool} {uP : Level 0}
    (hred : Decide.Reduces E ηNat ηDite ηFalse P d v)
    (hP : E[#t[]] ⊢ P : .sort uP)
    (ht : E[#t[]] ⊢ t : Expr.nat ηNat)
    (he : E[#t[]] ⊢ e : Expr.nat ηNat) :
    E[#t[]] ⊢ Expr.dite ηDite (Expr.nat ηNat) P d
        (.lam P t.wk) (.lam (Expr.not ηFalse P) e.wk) ≡
      cond v t e : Expr.nat ηNat := by
  have hFalse := false_typed0 (E := E) ηFalse
  have hFalseWk : E[(nil0 ζ).snoc P] ⊢ Expr.false ηFalse :
      .sort (E.get ηFalse).block.level{(![] : Fin 0 → Level 0)} := by
    simpa [wk_false0, wk_sort0] using hFalse.wk P
  have hNot : E[nil0 ζ] ⊢ Expr.not ηFalse P :
      .sort (Level.imax uP (E.get ηFalse).block.level{(![] : Fin 0 → Level 0)}) :=
    Defeq.forallEDF hP hFalseWk hFalseWk
  have hNatTy := nat_typed0 (E := E) ηNat
  have hNatWkP : E[(nil0 ζ).snoc P] ⊢ Expr.nat ηNat :
      .sort (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} := by
    simpa [wk_nat0, wk_sort0] using hNatTy.wk P
  have hNatWkNot : E[(nil0 ζ).snoc (Expr.not ηFalse P)] ⊢ Expr.nat ηNat :
      .sort (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} := by
    simpa [wk_nat0, wk_sort0] using hNatTy.wk (Expr.not ηFalse P)
  have htWk : E[(nil0 ζ).snoc P] ⊢ t.wk : Expr.nat ηNat := by
    simpa [wk_nat0] using ht.wk P
  have heWk : E[(nil0 ζ).snoc (Expr.not ηFalse P)] ⊢ e.wk : Expr.nat ηNat := by
    simpa [wk_nat0] using he.wk (Expr.not ηFalse P)
  have htLam : E[nil0 ζ] ⊢ .lam P t.wk : .forallE P (Expr.nat ηNat) :=
    Defeq.lamDF hP hNatWkP hNatWkP htWk htWk
  have heLam : E[nil0 ζ] ⊢ .lam (Expr.not ηFalse P) e.wk : .forallE (Expr.not ηFalse P) (Expr.nat ηNat) :=
    Defeq.lamDF hNot hNatWkNot hNatWkNot heWk heWk
  obtain ⟨w, hw, hdite⟩ := hred (.lam P t.wk) (.lam (Expr.not ηFalse P) e.wk) htLam heLam
  have hNatInst : ∀ x : Expr ζ 0 0, (Expr.nat ηNat : Expr ζ 0 1).inst x = Expr.nat ηNat := by
    intro x; unfold Expr.inst; simpa [wk_nat0] using subst_wk_id0 (Expr.nat ηNat : Expr ζ 0 0) x
  cases v with
  | true =>
    simp only [Bool.cond_true] at hw hdite ⊢
    have hbeta : E[nil0 ζ] ⊢ .app (.lam P t.wk) w ≡ t : Expr.nat ηNat := by
      have htInst : t.wk.inst w = t := subst_wk_id0 t w
      have hb := Defeq.beta hP hNatWkP htWk hw
        (by rw [hNatInst]; exact hNatTy) (by rw [hNatInst, htInst]; exact ht)
      rwa [hNatInst, htInst] at hb
    exact hdite.trans hbeta
  | false =>
    simp only [Bool.cond_false] at hw hdite ⊢
    have hbeta : E[nil0 ζ] ⊢ .app (.lam (Expr.not ηFalse P) e.wk) w ≡ e : Expr.nat ηNat := by
      have heInst : e.wk.inst w = e := subst_wk_id0 e w
      have hb := Defeq.beta hNot hNatWkNot heWk hw
        (by rw [hNatInst]; exact hNatTy) (by rw [hNatInst, heInst]; exact he)
      rwa [hNatInst, heInst] at hb
    exact hdite.trans hbeta

/-! ### 2. Fuel-Recursion Engine (`Nat.div`, `Nat.mod`) and `Nat.shiftRight` -/

/-- **General fuel-recursion soundness (`Nat.div.go`, `Nat.modCore.go`):**
for any fuel-indexed recursion `go y hy fuel x h` entered by `entry x y` with step wrapper `step`
and base result `base`, if `DecLe`, `NatOpEq` for `Nat.sub`, and the closed step/base unfolding
equations hold, then `entry (natLit a) (natLit b) ≡ natLit (f a b) : nat`. -/
theorem fuelRec_natOpEq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kd kl ks : ConstKind} {ηDite : Head ζ (.const kd 1)}
    {ηFalse : Head ζ (.inductive False.sig)}
    {ηLe : Head ζ (.inductive Nat.le.sig)} {ηDecLe : Head ζ (.const kl 0)}
    {ηSub : Head ζ (.const ks 0)}
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (entry : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (step : Expr ζ 0 0 → Expr ζ 0 0)
    (base : Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (fuelLemma : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (f : Nat → Nat → Nat)
    (hDecLe : DecLe E ηNat ηDite ηFalse ηLe ηDecLe)
    (hSub : NatOpEq E ηNat ηSub Nat.sub)
    (hLtSucc : ∀ a : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (a + 1)))
    (hFuelLemma : ∀ (a b k : Nat) (hy hle h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ hle : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy hle h :
        natLe ηLe (Expr.succ ηNat (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b)))
          (Expr.natLit ηNat k))
    (hLeCongr : ∀ (x₁ x₂ k : Expr ζ 0 0),
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ k : Expr.nat ηNat →
      E[#t[]] ⊢ natLe ηLe (Expr.succ ηNat x₁) k ≡ natLe ηLe (Expr.succ ηNat x₂) k : .sort .zero)
    (hEntryUnfold : ∀ a b : Nat,
      ∃ (onTrue onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onTrue : .forallE (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ entry (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            onTrue onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
          E[#t[]] ⊢ .app onTrue p ≡
            go (Expr.natLit ηNat b) p (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat a)
              (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) →
          E[#t[]] ⊢ .app onFalse p ≡ base (Expr.natLit ηNat a) : Expr.nat ηNat))
    (hGoStep : ∀ (b k a : Nat) (hy h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      ∃ (stepTrue stepFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ stepTrue : .forallE (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ stepFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat (k + 1)) (Expr.natLit ηNat a) h ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            stepTrue stepFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
          E[#t[]] ⊢ .app stepTrue p ≡
            step (go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k)
              (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b))
              (fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy p h)) :
            Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) →
          E[#t[]] ⊢ .app stepFalse p ≡ base (Expr.natLit ηNat a) : Expr.nat ηNat))
    (hGoCongr : ∀ (b k : Nat) (hy x₁ x₂ h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ h : natLe ηLe (Expr.succ ηNat x₁) (Expr.natLit ηNat k) →
      E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₁ h ≡
        go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₂ h : Expr.nat ηNat)
    (hStepCongr : ∀ r₁ r₂ : Expr ζ 0 0,
      E[#t[]] ⊢ r₁ ≡ r₂ : Expr.nat ηNat →
      E[#t[]] ⊢ step r₁ ≡ step r₂ : Expr.nat ηNat)
    (hStepComp : ∀ a b : Nat, 0 < b → b ≤ a →
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ step (Expr.natLit ηNat (f (a - b) b)) ≡ Expr.natLit ηNat (f a b) : Expr.nat ηNat)
    (hBaseComp : ∀ a b : Nat, b = 0 ∨ a < b →
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ base (Expr.natLit ηNat a) ≡ Expr.natLit ηNat (f a b) : Expr.nat ηNat) :
    ∀ a b : Nat,
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ entry (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
        Expr.natLit ηNat (f a b) : Expr.nat ηNat := by
  have hgo : ∀ (b : Nat) (hb : 0 < b) (hy : Expr ζ 0 0)
      (_hhy : E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
      (k a : Nat) (ha : a < k) (hfuel : Expr ζ 0 0)
      (_hh : E[#t[]] ⊢ hfuel : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat k)),
      E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) (Expr.natLit ηNat a) hfuel ≡
        Expr.natLit ηNat (f a b) : Expr.nat ηNat := by
    intro b hb hy hhy k
    induction k with
    | zero => intro a ha; omega
    | succ k ih =>
      intro a ha hfuel hh
      obtain ⟨sT, sF, hsT, hsF, hstepEq, hsTBeta, hsFBeta⟩ := hGoStep b k a hy hfuel hhy hh
      obtain ⟨p, hp, hdite⟩ := hDecLe b a sT sF hsT hsF
      by_cases hba : b ≤ a
      · simp only [hba, decide_true, Bool.cond_true] at hp hdite
        have c₂ := hsTBeta p hp
        have hfl := hFuelLemma a b k hy p hfuel hhy hp hh
        have hsubEq : E[nil0 ζ] ⊢ Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
            Expr.natLit ηNat (a - b) : Expr.nat ηNat := hSub (nil0 ζ) a b
        have hgoC := hGoCongr b k hy _ _ _ hhy hsubEq hfl
        have hfl' : E[#t[]] ⊢
            fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy p hfuel :
            natLe ηLe (Expr.natLit ηNat (a - b + 1)) (Expr.natLit ηNat k) :=
          Defeq.defeqDF (hLeCongr _ _ (Expr.natLit ηNat k) hsubEq (Expr.natLit_typed ηNat k)) hfl
        have hrec := ih (a - b) (by omega) _ hfl'
        have c₃ := hStepCongr _ _ (hgoC.trans hrec)
        exact hstepEq.trans (hdite.trans (c₂.trans (c₃.trans (hStepComp a b hb hba))))
      · simp only [hba, decide_false, Bool.cond_false] at hp hdite
        have c₂ := hsFBeta p hp
        exact hstepEq.trans (hdite.trans (c₂.trans (hBaseComp a b (.inr (Nat.lt_of_not_le hba)))))
  intro a b
  obtain ⟨onT, onF, honT, honF, hunf, honTBeta, honFBeta⟩ := hEntryUnfold a b
  obtain ⟨p, hp, hdite⟩ := hDecLe 1 b onT onF honT honF
  by_cases hb : 1 ≤ b
  · simp only [hb, decide_true, Bool.cond_true] at hp hdite
    have c₂ := honTBeta p hp
    have c₃ := hgo b hb p hp (a + 1) a (Nat.lt_succ_self a) _ (hLtSucc a)
    exact hunf.trans (hdite.trans (c₂.trans c₃))
  · simp only [hb, decide_false, Bool.cond_false] at hp hdite
    have c₂ := honFBeta p hp
    exact hunf.trans (hdite.trans (c₂.trans (hBaseComp a b (.inl (by omega)))))

/-- **Op 8 (`Nat.div`):** pure-`Metalean` proof of `NatOpEq E ηNat ηDiv Nat.div` via
`fuelRec_natOpEq` (`Nat.div.go`). -/
theorem natDiv_eq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kd kl ks kop : ConstKind} {ηDite : Head ζ (.const kd 1)}
    {ηFalse : Head ζ (.inductive False.sig)}
    {ηLe : Head ζ (.inductive Nat.le.sig)} {ηDecLe : Head ζ (.const kl 0)}
    {ηSub : Head ζ (.const ks 0)} {ηDiv : Head ζ (.const kop 0)}
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (fuelLemma : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (hDecLe : DecLe E ηNat ηDite ηFalse ηLe ηDecLe)
    (hSub : NatOpEq E ηNat ηSub Nat.sub)
    (hLtSucc : ∀ a : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (a + 1)))
    (hFuelLemma : ∀ (a b k : Nat) (hy hle h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ hle : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy hle h :
        natLe ηLe (Expr.succ ηNat (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b)))
          (Expr.natLit ηNat k))
    (hLeCongr : ∀ (x₁ x₂ k : Expr ζ 0 0),
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ k : Expr.nat ηNat →
      E[#t[]] ⊢ natLe ηLe (Expr.succ ηNat x₁) k ≡ natLe ηLe (Expr.succ ηNat x₂) k : .sort .zero)
    (hEntryUnfold : ∀ a b : Nat,
      ∃ (onTrue onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onTrue : .forallE (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ Expr.op₂ ηDiv (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            onTrue onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
          E[#t[]] ⊢ .app onTrue p ≡
            go (Expr.natLit ηNat b) p (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat a)
              (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) →
          E[#t[]] ⊢ .app onFalse p ≡ Expr.zero ηNat : Expr.nat ηNat))
    (hGoStep : ∀ (b k a : Nat) (hy h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      ∃ (stepTrue stepFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ stepTrue : .forallE (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ stepFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat (k + 1)) (Expr.natLit ηNat a) h ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            stepTrue stepFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
          E[#t[]] ⊢ .app stepTrue p ≡
            Expr.succ ηNat (go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k)
              (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b))
              (fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy p h)) :
            Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) →
          E[#t[]] ⊢ .app stepFalse p ≡ Expr.zero ηNat : Expr.nat ηNat))
    (hGoCongr : ∀ (b k : Nat) (hy x₁ x₂ h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ h : natLe ηLe (Expr.succ ηNat x₁) (Expr.natLit ηNat k) →
      E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₁ h ≡
        go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₂ h : Expr.nat ηNat) :
    NatOpEq E ηNat ηDiv Nat.div :=
  NatOpEq.ofClosed <|
    fuelRec_natOpEq go (Expr.op₂ ηDiv) (Expr.succ ηNat) (fun _ => Expr.zero ηNat)
      ltSuccSelf fuelLemma Nat.div hDecLe hSub hLtSucc hFuelLemma hLeCongr hEntryUnfold hGoStep hGoCongr
      (fun _ _ hr => Expr.succ_congr hr)
      (fun a b hb hba => by
        change E[#t[]] ⊢ Expr.natLit ηNat ((a - b) / b + 1) ≡ Expr.natLit ηNat (a / b) : Expr.nat ηNat
        rw [Nat.div_eq_sub_div hb hba]
        exact Expr.natLit_typed ηNat _)
      (fun a b h => by
        change E[#t[]] ⊢ Expr.natLit ηNat 0 ≡ Expr.natLit ηNat (a / b) : Expr.nat ηNat
        rw [Nat.div_eq_zero_iff.mpr h]
        exact Expr.natLit_typed ηNat 0)

/-- **Op 9 (`Nat.mod`):** pure-`Metalean` proof of `NatOpEq E ηNat ηMod Nat.mod` via
`fuelRec_natOpEq` (`Nat.modCore.go`) plus `Nat.mod`'s outer `0`/`succ` dispatch. -/
theorem natMod_eq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kd kl ks km kop : ConstKind} {ηDite : Head ζ (.const kd 1)}
    {ηFalse : Head ζ (.inductive False.sig)}
    {ηLe : Head ζ (.inductive Nat.le.sig)} {ηDecLe : Head ζ (.const kl 0)}
    {ηSub : Head ζ (.const ks 0)} {ηModCore : Head ζ (.const km 0)}
    {ηMod : Head ζ (.const kop 0)}
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (fuelLemma : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (hDecLe : DecLe E ηNat ηDite ηFalse ηLe ηDecLe)
    (hSub : NatOpEq E ηNat ηSub Nat.sub)
    (hLtSucc : ∀ a : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (a + 1)))
    (hFuelLemma : ∀ (a b k : Nat) (hy hle h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ hle : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy hle h :
        natLe ηLe (Expr.succ ηNat (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b)))
          (Expr.natLit ηNat k))
    (hLeCongr : ∀ (x₁ x₂ k : Expr ζ 0 0),
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ k : Expr.nat ηNat →
      E[#t[]] ⊢ natLe ηLe (Expr.succ ηNat x₁) k ≡ natLe ηLe (Expr.succ ηNat x₂) k : .sort .zero)
    (hCoreUnfold : ∀ a b : Nat,
      ∃ (onTrue onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onTrue : .forallE (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ Expr.op₂ ηModCore (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b))
            onTrue onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
          E[#t[]] ⊢ .app onTrue p ≡
            go (Expr.natLit ηNat b) p (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat a)
              (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b)) →
          E[#t[]] ⊢ .app onFalse p ≡ Expr.natLit ηNat a : Expr.nat ηNat))
    (hGoStep : ∀ (b k a : Nat) (hy h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ h : natLe ηLe (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat (k + 1)) →
      ∃ (stepTrue stepFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ stepTrue : .forallE (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ stepFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat (k + 1)) (Expr.natLit ηNat a) h ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            stepTrue stepFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a) →
          E[#t[]] ⊢ .app stepTrue p ≡
            go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k)
              (Expr.op₂ ηSub (Expr.natLit ηNat a) (Expr.natLit ηNat b))
              (fuelLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) (Expr.natLit ηNat k) hy p h) :
            Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat a)) →
          E[#t[]] ⊢ .app stepFalse p ≡ Expr.natLit ηNat a : Expr.nat ηNat))
    (hGoCongr : ∀ (b k : Nat) (hy x₁ x₂ h : Expr ζ 0 0),
      E[#t[]] ⊢ hy : natLe ηLe (Expr.natLit ηNat 1) (Expr.natLit ηNat b) →
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ h : natLe ηLe (Expr.succ ηNat x₁) (Expr.natLit ηNat k) →
      E[#t[]] ⊢ go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₁ h ≡
        go (Expr.natLit ηNat b) hy (Expr.natLit ηNat k) x₂ h : Expr.nat ηNat)
    (hModZero : ∀ b : Nat,
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηMod (Expr.zero ηNat) (Expr.natLit ηNat b) ≡
        Expr.zero ηNat : Expr.nat ηNat)
    (hModSucc : ∀ a b : Nat,
      ∃ (onTrue onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onTrue :
          .forallE (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1))) (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1))))
            (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ Expr.op₂ ηMod (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat b) ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1)))
            (Expr.op₂ ηDecLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1)))
            onTrue onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p : natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1)) →
          E[#t[]] ⊢ .app onTrue p ≡
            Expr.op₂ ηModCore (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat b) : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p :
            Expr.not ηFalse (natLe ηLe (Expr.natLit ηNat b) (Expr.natLit ηNat (a + 1))) →
          E[#t[]] ⊢ .app onFalse p ≡ Expr.natLit ηNat (a + 1) : Expr.nat ηNat)) :
    NatOpEq E ηNat ηMod Nat.mod := by
  have hCore :=
    fuelRec_natOpEq go (Expr.op₂ ηModCore) id id ltSuccSelf fuelLemma Nat.mod
      hDecLe hSub hLtSucc hFuelLemma hLeCongr hCoreUnfold hGoStep hGoCongr
      (fun _ _ hr => hr)
      (fun a b _ hba => by
        change E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.natLit ηNat ((a - b) % b) ≡ Expr.natLit ηNat (a % b) : Expr.nat ηNat
        rw [Nat.mod_eq_sub_mod hba]
        exact Expr.natLit_typed ηNat _)
      (fun a b h => by
        change E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.natLit ηNat a ≡ Expr.natLit ηNat (a % b) : Expr.nat ηNat
        rcases h with rfl | h
        · rw [Nat.mod_zero]; exact Expr.natLit_typed ηNat a
        · rw [Nat.mod_eq_of_lt h]; exact Expr.natLit_typed ηNat a)
  refine NatOpEq.ofClosed fun a b => ?_
  cases a with
  | zero =>
    change E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηMod (Expr.zero ηNat) (Expr.natLit ηNat b) ≡
      Expr.natLit ηNat (0 % b) : Expr.nat ηNat
    rw [Nat.zero_mod]
    exact hModZero b
  | succ a =>
    obtain ⟨onT, onF, honT, honF, hunf, honTBeta, honFBeta⟩ := hModSucc a b
    obtain ⟨p, hp, hdite⟩ := hDecLe b (a + 1) onT onF honT honF
    by_cases hba : b ≤ a + 1
    · simp only [hba, decide_true, Bool.cond_true] at hp hdite
      exact hunf.trans (hdite.trans ((honTBeta p hp).trans (hCore (a + 1) b)))
    · simp only [hba, decide_false, Bool.cond_false] at hp hdite
      change E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηMod (Expr.natLit ηNat (a + 1)) (Expr.natLit ηNat b) ≡
        Expr.natLit ηNat ((a + 1) % b) : Expr.nat ηNat
      rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hba)]
      exact hunf.trans (hdite.trans (honFBeta p hp))

/-- **Op 10 (`Nat.shiftRight`):** pure-`Metalean` proof of `NatOpEq E ηNat ηShr Nat.shiftRight`
by induction on the shift count using `NatOpEq E ηNat ηDiv Nat.div`. -/
theorem natShiftRight_eq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kdiv kop : ConstKind} {ηDiv : Head ζ (.const kdiv 0)} {ηShr : Head ζ (.const kop 0)}
    (hDiv : NatOpEq E ηNat ηDiv Nat.div)
    (hBase : ∀ a : Nat,
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηShr (Expr.natLit ηNat a) (Expr.zero ηNat) ≡
        Expr.natLit ηNat a : Expr.nat ηNat)
    (hStep : ∀ a c : Nat,
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηShr (Expr.natLit ηNat a) (Expr.natLit ηNat (c + 1)) ≡
        Expr.op₂ ηDiv (Expr.op₂ ηShr (Expr.natLit ηNat a) (Expr.natLit ηNat c))
          (Expr.natLit ηNat 2) : Expr.nat ηNat)
    (hDivCongr : ∀ x₁ x₂ : Expr ζ 0 0,
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[(#t[] : Metalean.Ctx ζ 0 0 0)] ⊢ Expr.op₂ ηDiv x₁ (Expr.natLit ηNat 2) ≡
        Expr.op₂ ηDiv x₂ (Expr.natLit ηNat 2) : Expr.nat ηNat) :
    NatOpEq E ηNat ηShr Nat.shiftRight := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero => exact hBase a
  | succ c ih =>
    have hEq : Nat.shiftRight a (c + 1) = Nat.div (Nat.shiftRight a c) 2 := rfl
    rw [hEq]
    exact (hStep a c).trans ((hDivCongr _ _ ih).trans (hDiv #t[] (Nat.shiftRight a c) 2))

/-! ### 3. Well-Founded Fuel-Fixpoint Engine (`Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`) -/

/-- Clean `WellFounded.Nat.fix` strong-induction engine (`Nat.gcd._unary`, `Nat.bitwise._unary`):
proves `NatOpEq E ηNat ηOp f` from the single-step `fix.go` unfolding and `BodyEval` property. -/
theorem natFix_eval
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kop : ConstKind} {ηOp : Head ζ (.const kop 0)}
    {ηLe : Head ζ (.inductive Nat.le.sig)}
    (sig : Expr ζ 0 0)
    (pair : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (μ : Expr ζ 0 0 → Expr ζ 0 0)
    (recTy : Expr ζ 0 0 → Expr ζ 0 0)
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (recFn : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (body : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (recProof : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (f : Nat → Nat → Nat)
    (hLtSucc : ∀ a b : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (a + 1)))
    (hEntry : ∀ a b : Nat,
      E[#t[]] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
        go (Expr.natLit ηNat (a + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))
          (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat)
    (hGoUnfold : ∀ (k a b : Nat) (hx : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      (E[#t[]] ⊢ recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx :
        recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) ∧
      (E[#t[]] ⊢ go (Expr.natLit ηNat (k + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx ≡
        body (Expr.natLit ηNat a) (Expr.natLit ηNat b)
          (recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) :
        Expr.nat ηNat))
    (hRecStep : ∀ (k a b a' b' : Nat) (hx y hy : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ y ≡ pair (Expr.natLit ηNat a') (Expr.natLit ηNat b') : sig →
      E[#t[]] ⊢ hy :
        natLe ηLe (Expr.succ ηNat (μ y)) (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) →
      (E[#t[]] ⊢ .app (.app (recFn (Expr.natLit ηNat k)
            (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) y) hy ≡
          go (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))
            (recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy) :
          Expr.nat ηNat) ∧
      (E[#t[]] ⊢ recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy :
          natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))))
            (Expr.natLit ηNat k)))
    (hBodyEval : ∀ (a b : Nat) (R : Expr ζ 0 0),
      E[#t[]] ⊢ R : recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) →
      (∀ (a' b' : Nat) (_hlt : a' < a) (y hy : Expr ζ 0 0),
        E[#t[]] ⊢ y ≡ pair (Expr.natLit ηNat a') (Expr.natLit ηNat b') : sig →
        E[#t[]] ⊢ hy :
          natLe ηLe (Expr.succ ηNat (μ y)) (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) →
        E[#t[]] ⊢ .app (.app R y) hy ≡ Expr.natLit ηNat (f a' b') : Expr.nat ηNat) →
      E[#t[]] ⊢ body (Expr.natLit ηNat a) (Expr.natLit ηNat b) R ≡
        Expr.natLit ηNat (f a b) : Expr.nat ηNat) :
    NatOpEq E ηNat ηOp f := by
  have hgo : ∀ (k a b : Nat) (_ha : a < k) (hx : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat k) →
      E[#t[]] ⊢ go (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx ≡
        Expr.natLit ηNat (f a b) : Expr.nat ηNat := by
    intro k
    induction k with
    | zero => intro a _ ha; omega
    | succ k ih =>
      intro a b ha hx hhx
      obtain ⟨hRTy, hunf⟩ := hGoUnfold k a b hx hhx
      have hrec : ∀ (a' b' : Nat) (_hlt : a' < a) (y hy : Expr ζ 0 0),
          E[#t[]] ⊢ y ≡ pair (Expr.natLit ηNat a') (Expr.natLit ηNat b') : sig →
          E[#t[]] ⊢ hy :
            natLe ηLe (Expr.succ ηNat (μ y)) (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) →
          E[#t[]] ⊢ .app (.app (recFn (Expr.natLit ηNat k)
              (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) y) hy ≡
            Expr.natLit ηNat (f a' b') : Expr.nat ηNat := by
        intro a' b' hlt y hy hyEq hhy
        obtain ⟨hstep, hprf⟩ := hRecStep k a b a' b' hx y hy hhx hyEq hhy
        exact hstep.trans (ih a' b' (by omega) _ hprf)
      exact hunf.trans (hBodyEval a b _ hRTy hrec)
  refine NatOpEq.ofClosed fun a b => ?_
  exact (hEntry a b).trans (hgo (a + 1) a b (Nat.lt_succ_self a) _ (hLtSucc a b))

/-- **Op 11 (`Nat.gcd`):** pure-`Metalean` proof of `NatOpEq E ηNat ηGcd Nat.gcd` via
`natFix_eval`, `DecEqNat`, and `NatOpEq` for `Nat.mod`. -/
theorem natGcd_eq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kd ki km kop : ConstKind} {ηDite : Head ζ (.const kd 1)}
    {ηFalse : Head ζ (.inductive False.sig)} {ηEq : Head ζ (.inductive Eq.sig)}
    {ηInstEqNat : Head ζ (.const ki 0)} {ηLe : Head ζ (.inductive Nat.le.sig)}
    {ηMod : Head ζ (.const km 0)} {ηGcd : Head ζ (.const kop 0)}
    (sig : Expr ζ 0 0)
    (pair : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (μ : Expr ζ 0 0 → Expr ζ 0 0)
    (recTy : Expr ζ 0 0 → Expr ζ 0 0)
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (recFn : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (body : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (recProof : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (recLemma : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (hDecEqNat : DecEqNat E ηNat ηDite ηFalse ηEq ηInstEqNat)
    (hMod : NatOpEq E ηNat ηMod Nat.mod)
    (hLtSucc : ∀ a b : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (a + 1)))
    (hEntry : ∀ a b : Nat,
      E[#t[]] ⊢ Expr.op₂ ηGcd (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
        go (Expr.natLit ηNat (a + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))
          (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat)
    (hGoUnfold : ∀ (k a b : Nat) (hx : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      (E[#t[]] ⊢ recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx :
        recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) ∧
      (E[#t[]] ⊢ go (Expr.natLit ηNat (k + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx ≡
        body (Expr.natLit ηNat a) (Expr.natLit ηNat b)
          (recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) :
        Expr.nat ηNat))
    (hRecStep : ∀ (k a b a' b' : Nat) (hx y hy : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ y ≡ pair (Expr.natLit ηNat a') (Expr.natLit ηNat b') : sig →
      E[#t[]] ⊢ hy :
        natLe ηLe (Expr.succ ηNat (μ y)) (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) →
      (E[#t[]] ⊢ .app (.app (recFn (Expr.natLit ηNat k)
            (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) y) hy ≡
          go (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))
            (recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy) :
          Expr.nat ηNat) ∧
      (E[#t[]] ⊢ recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy :
          natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))))
            (Expr.natLit ηNat k)))
    (hPairCongr : ∀ x₁ x₂ y₁ y₂ : Expr ζ 0 0,
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ y₁ ≡ y₂ : Expr.nat ηNat →
      E[#t[]] ⊢ pair x₁ y₁ ≡ pair x₂ y₂ : sig)
    (hRecLemmaTy : ∀ (a b : Nat) (p : Expr ζ 0 0),
      E[#t[]] ⊢ p :
        Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)) →
      E[#t[]] ⊢ recLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) p :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.op₂ ηMod (Expr.natLit ηNat b) (Expr.natLit ηNat a))
            (Expr.natLit ηNat a))))
          (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
    (hBodyUnfold : ∀ (a b : Nat) (R : Expr ζ 0 0),
      E[#t[]] ⊢ R : recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) →
      ∃ (onTrue onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onTrue :
          .forallE (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
            (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse
            (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)))
            (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ body (Expr.natLit ηNat a) (Expr.natLit ηNat b) R ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
            (Expr.op₂ ηInstEqNat (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
            onTrue onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p :
            Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0) →
          E[#t[]] ⊢ .app onTrue p ≡ Expr.natLit ηNat b : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p :
            Expr.not ηFalse
              (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)) →
          E[#t[]] ⊢ .app onFalse p ≡
            .app (.app R (pair (Expr.op₂ ηMod (Expr.natLit ηNat b) (Expr.natLit ηNat a))
                (Expr.natLit ηNat a)))
              (recLemma (Expr.natLit ηNat a) (Expr.natLit ηNat b) p) : Expr.nat ηNat)) :
    NatOpEq E ηNat ηGcd Nat.gcd :=
  natFix_eval sig pair μ recTy go recFn body ltSuccSelf recProof Nat.gcd
    hLtSucc hEntry hGoUnfold hRecStep fun a b R hR hrec => by
      obtain ⟨onT, onF, honT, honF, hunf, honTBeta, honFBeta⟩ := hBodyUnfold a b R hR
      obtain ⟨p, hp, hdite⟩ := hDecEqNat a 0 onT onF honT honF
      by_cases ha₀ : a = 0
      · subst ha₀
        simp only [beq_self_eq_true, Bool.cond_true] at hp hdite
        rw [Nat.gcd_zero_left]
        exact hunf.trans (hdite.trans (honTBeta p hp))
      · rw [beq_eq_false_iff_ne.mpr ha₀, Bool.cond_false] at hp hdite
        have hy := hPairCongr _ _ _ _ (hMod #t[] b a) (Expr.natLit_typed ηNat a)
        have hq := hRecLemmaTy a b p hp
        rw [Nat.gcd_rec]
        exact hunf.trans (hdite.trans ((honFBeta p hp).trans
          (hrec (b % a) a (Nat.mod_lt b (Nat.pos_of_ne_zero ha₀)) _ _ hy hq)))

/-- **General `Nat.bitwise` soundness (`Nat.land`, `Nat.lor`, `Nat.xor`):**
pure-`Metalean` proof of `NatOpEq E ηNat ηOp (Nat.bitwise fl)` via `natFix_eval`, `DecEqNat`,
`DecEqBool`, `Decide.DecideEqNat`, and `NatOpEq` for `Nat.add`, `Nat.div`, `Nat.mod`. -/
theorem natBitwise_eq
    {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)} {ηBool : Head ζ (.inductive Bool.sig)}
    {kd kin kib kdec ka kdiv km kop : ConstKind}
    {ηDite : Head ζ (.const kd 1)} {ηFalse : Head ζ (.inductive False.sig)}
    {ηEq : Head ζ (.inductive Eq.sig)}
    {ηInstEqNat : Head ζ (.const kin 0)} {ηInstEqBool : Head ζ (.const kib 0)}
    {ηDecide : Head ζ (.const kdec 0)}
    {ηLe : Head ζ (.inductive Nat.le.sig)}
    {ηAdd : Head ζ (.const ka 0)} {ηDiv : Head ζ (.const kdiv 0)}
    {ηMod : Head ζ (.const km 0)} {ηOp : Head ζ (.const kop 0)}
    (fExpr : Expr ζ 0 0) (fl : Bool → Bool → Bool)
    (sig : Expr ζ 0 0)
    (pair : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (μ : Expr ζ 0 0 → Expr ζ 0 0)
    (recTy : Expr ζ 0 0 → Expr ζ 0 0)
    (go : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (recFn : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (body : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (ltSuccSelf : Expr ζ 0 0 → Expr ζ 0 0)
    (recProof : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (recLemma : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0)
    (hDecEqNat : DecEqNat E ηNat ηDite ηFalse ηEq ηInstEqNat)
    (hDecEqBool : DecEqBool E ηNat ηDite ηFalse ηEq ηBool ηInstEqBool)
    (hDecideEqNat : Decide.DecideEqNat E ηNat ηEq ηInstEqNat ηBool ηDecide)
    (hAdd : NatOpEq E ηNat ηAdd Nat.add)
    (hDiv : NatOpEq E ηNat ηDiv Nat.div)
    (hMod : NatOpEq E ηNat ηMod Nat.mod)
    (hfEval : ∀ u v : Bool,
      E[#t[]] ⊢ .app (.app fExpr (Expr.boolLit ηBool u)) (Expr.boolLit ηBool v) ≡
        Expr.boolLit ηBool (fl u v) : Expr.bool ηBool)
    (hfCongr : ∀ u₁ u₂ v₁ v₂ : Expr ζ 0 0,
      E[#t[]] ⊢ u₁ ≡ u₂ : Expr.bool ηBool →
      E[#t[]] ⊢ v₁ ≡ v₂ : Expr.bool ηBool →
      E[#t[]] ⊢ .app (.app fExpr u₁) v₁ ≡ .app (.app fExpr u₂) v₂ : Expr.bool ηBool)
    (hAddCongr : ∀ x₁ x₂ y₁ y₂ : Expr ζ 0 0,
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ y₁ ≡ y₂ : Expr.nat ηNat →
      E[#t[]] ⊢ Expr.op₂ ηAdd x₁ y₁ ≡ Expr.op₂ ηAdd x₂ y₂ : Expr.nat ηNat)
    (hDecideCongr : ∀ x₁ x₂ : Expr ζ 0 0,
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢
        (.appList (.const ηDecide ![])
          (List.cons (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) x₁ (Expr.natLit ηNat 1))
            (List.cons (Expr.op₂ ηInstEqNat x₁ (Expr.natLit ηNat 1)) List.nil))) ≡
        (.appList (.const ηDecide ![])
          (List.cons (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) x₂ (Expr.natLit ηNat 1))
            (List.cons (Expr.op₂ ηInstEqNat x₂ (Expr.natLit ηNat 1)) List.nil))) : Expr.bool ηBool)
    (hIfTrueCongr : ∀ (b₁ b₂ x y : Expr ζ 0 0),
      E[#t[]] ⊢ b₁ ≡ b₂ : Expr.bool ηBool →
      E[#t[]] ⊢ x : Expr.nat ηNat →
      E[#t[]] ⊢ y : Expr.nat ηNat →
      E[#t[]] ⊢
        Expr.dite ηDite (Expr.nat ηNat)
          (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₁ (Expr.boolLit ηBool true))
          (Expr.op₂ ηInstEqBool b₁ (Expr.boolLit ηBool true))
          (.lam (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₁ (Expr.boolLit ηBool true)) x.wk)
          (.lam (Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₁ (Expr.boolLit ηBool true))) y.wk) ≡
        Expr.dite ηDite (Expr.nat ηNat)
          (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₂ (Expr.boolLit ηBool true))
          (Expr.op₂ ηInstEqBool b₂ (Expr.boolLit ηBool true))
          (.lam (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₂ (Expr.boolLit ηBool true)) x.wk)
          (.lam (Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) b₂ (Expr.boolLit ηBool true))) y.wk) :
        Expr.nat ηNat)
    (hEqBoolTy : ∀ b : Bool,
      E[nil0 ζ] ⊢ Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) (Expr.boolLit ηBool b)
        (Expr.boolLit ηBool true) : .sort .zero)
    (hEqNatTy : ∀ n : Nat,
      E[nil0 ζ] ⊢ Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat n)
        (Expr.natLit ηNat 0) : .sort .zero)
    (hLtSucc : ∀ a b : Nat,
      E[#t[]] ⊢ ltSuccSelf (Expr.natLit ηNat a) :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (a + 1)))
    (hEntry : ∀ a b : Nat,
      E[#t[]] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
        go (Expr.natLit ηNat (a + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))
          (ltSuccSelf (Expr.natLit ηNat a)) : Expr.nat ηNat)
    (hGoUnfold : ∀ (k a b : Nat) (hx : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      (E[#t[]] ⊢ recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx :
        recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) ∧
      (E[#t[]] ⊢ go (Expr.natLit ηNat (k + 1)) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx ≡
        body (Expr.natLit ηNat a) (Expr.natLit ηNat b)
          (recFn (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) :
        Expr.nat ηNat))
    (hRecStep : ∀ (k a b a' b' : Nat) (hx y hy : Expr ζ 0 0),
      E[#t[]] ⊢ hx :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
          (Expr.natLit ηNat (k + 1)) →
      E[#t[]] ⊢ y ≡ pair (Expr.natLit ηNat a') (Expr.natLit ηNat b') : sig →
      E[#t[]] ⊢ hy :
        natLe ηLe (Expr.succ ηNat (μ y)) (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))) →
      (E[#t[]] ⊢ .app (.app (recFn (Expr.natLit ηNat k)
            (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx) y) hy ≡
          go (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))
            (recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy) :
          Expr.nat ηNat) ∧
      (E[#t[]] ⊢ recProof (Expr.natLit ηNat k) (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) hx y hy :
          natLe ηLe (Expr.succ ηNat (μ (pair (Expr.natLit ηNat a') (Expr.natLit ηNat b'))))
            (Expr.natLit ηNat k)))
    (hPairCongr : ∀ x₁ x₂ y₁ y₂ : Expr ζ 0 0,
      E[#t[]] ⊢ x₁ ≡ x₂ : Expr.nat ηNat →
      E[#t[]] ⊢ y₁ ≡ y₂ : Expr.nat ηNat →
      E[#t[]] ⊢ pair x₁ y₁ ≡ pair x₂ y₂ : sig)
    (hRecLemmaTy : ∀ (a b : Nat) (p : Expr ζ 0 0),
      E[#t[]] ⊢ p :
        Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)) →
      E[#t[]] ⊢ recLemma (Expr.natLit ηNat a) p :
        natLe ηLe (Expr.succ ηNat (μ (pair (Expr.op₂ ηDiv (Expr.natLit ηNat a) (Expr.natLit ηNat 2))
            (Expr.op₂ ηDiv (Expr.natLit ηNat b) (Expr.natLit ηNat 2)))))
          (μ (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b))))
    (hBodyUnfold : ∀ (a b : Nat) (R : Expr ζ 0 0),
      E[#t[]] ⊢ R : recTy (pair (Expr.natLit ηNat a) (Expr.natLit ηNat b)) →
      let ifTrue := fun (bExpr x y : Expr ζ 0 0) =>
        Expr.dite ηDite (Expr.nat ηNat)
          (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))
          (Expr.op₂ ηInstEqBool bExpr (Expr.boolLit ηBool true))
          (.lam (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true)) x.wk)
          (.lam (Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))) y.wk)
      let decOdd := fun (n : Nat) =>
        .appList (.const ηDecide ![])
          (List.cons (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat)
            (Expr.op₂ ηMod (Expr.natLit ηNat n) (Expr.natLit ηNat 2)) (Expr.natLit ηNat 1))
           (List.cons (Expr.op₂ ηInstEqNat
            (Expr.op₂ ηMod (Expr.natLit ηNat n) (Expr.natLit ηNat 2)) (Expr.natLit ηNat 1)) List.nil))
      let leftBranch :=
        ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
          (Expr.natLit ηNat b) (Expr.natLit ηNat 0)
      let rightZero :=
        ifTrue (.app (.app fExpr (Expr.boolLit ηBool true)) (Expr.boolLit ηBool false))
          (Expr.natLit ηNat a) (Expr.natLit ηNat 0)
      ∃ (onFalse : Expr ζ 0 0),
        (E[#t[]] ⊢ onFalse :
          .forallE (Expr.not ηFalse
            (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)))
            (Expr.nat ηNat)) ∧
        (E[#t[]] ⊢ body (Expr.natLit ηNat a) (Expr.natLit ηNat b) R ≡
          Expr.dite ηDite (Expr.nat ηNat)
            (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
            (Expr.op₂ ηInstEqNat (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
            (.lam (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
              leftBranch.wk)
            onFalse : Expr.nat ηNat) ∧
        (∀ p, E[#t[]] ⊢ p :
            Expr.not ηFalse
              (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0)) →
          let rCall :=
            .app (.app R (pair (Expr.op₂ ηDiv (Expr.natLit ηNat a) (Expr.natLit ηNat 2))
                (Expr.op₂ ηDiv (Expr.natLit ηNat b) (Expr.natLit ηNat 2))))
              (recLemma (Expr.natLit ηNat a) p)
          let bitsBranch :=
            ifTrue (.app (.app fExpr (decOdd a)) (decOdd b))
              (Expr.op₂ ηAdd (Expr.op₂ ηAdd rCall rCall) (Expr.natLit ηNat 1))
              (Expr.op₂ ηAdd rCall rCall)
          E[#t[]] ⊢ .app onFalse p ≡
            Expr.dite ηDite (Expr.nat ηNat)
              (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat b) (Expr.natLit ηNat 0))
              (Expr.op₂ ηInstEqNat (Expr.natLit ηNat b) (Expr.natLit ηNat 0))
              (.lam (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat b) (Expr.natLit ηNat 0))
                rightZero.wk)
              (.lam (Expr.not ηFalse
                (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat b) (Expr.natLit ηNat 0)))
                bitsBranch.wk) : Expr.nat ηNat)) :
    NatOpEq E ηNat ηOp (Nat.bitwise fl) := by
  let ifTrue : Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 → Expr ζ 0 0 := fun bExpr x y =>
    Expr.dite ηDite (Expr.nat ηNat)
      (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))
      (Expr.op₂ ηInstEqBool bExpr (Expr.boolLit ηBool true))
      (.lam (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true)) x.wk)
      (.lam (Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))) y.wk)
  have ifTrueEval : ∀ {bExpr x y : Expr ζ 0 0} {v : Bool} {m n : Nat},
      E[#t[]] ⊢ bExpr ≡ Expr.boolLit ηBool v : Expr.bool ηBool →
      E[#t[]] ⊢ x ≡ Expr.natLit ηNat m : Expr.nat ηNat →
      E[#t[]] ⊢ y ≡ Expr.natLit ηNat n : Expr.nat ηNat →
      E[#t[]] ⊢
        Expr.dite ηDite (Expr.nat ηNat)
          (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))
          (Expr.op₂ ηInstEqBool bExpr (Expr.boolLit ηBool true))
          (.lam (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true)) x.wk)
          (.lam (Expr.not ηFalse (Expr.eq ηEq (.succ .zero) (Expr.bool ηBool) bExpr (Expr.boolLit ηBool true))) y.wk) ≡
        Expr.natLit ηNat (cond v m n) : Expr.nat ηNat := by
    intro bExpr x y v m n hb hx hy
    have c₁ := hIfTrueCongr bExpr (Expr.boolLit ηBool v) x y hb hx.left hy.left
    have c₂ := cdite_reduces (hDecEqBool v true) (hEqBoolTy v) hx.left hy.left
    cases v with
    | true => exact c₁.trans (c₂.trans hx)
    | false => exact c₁.trans (c₂.trans hy)
  have decOddEval : ∀ n : Nat,
      E[#t[]] ⊢
        (.appList (.const ηDecide ![])
          (List.cons (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat)
            (Expr.op₂ ηMod (Expr.natLit ηNat n) (Expr.natLit ηNat 2)) (Expr.natLit ηNat 1))
           (List.cons (Expr.op₂ ηInstEqNat
            (Expr.op₂ ηMod (Expr.natLit ηNat n) (Expr.natLit ηNat 2)) (Expr.natLit ηNat 1)) List.nil))) ≡
        Expr.boolLit ηBool (n % 2 == 1) : Expr.bool ηBool := fun n =>
    (hDecideCongr _ _ (hMod #t[] n 2)).trans (hDecideEqNat (n % 2) 1)
  refine natFix_eval sig pair μ recTy go recFn body ltSuccSelf recProof (Nat.bitwise fl)
    hLtSucc hEntry hGoUnfold hRecStep fun a b R hR hrec => ?_
  obtain ⟨onF, honF, hunf, honFBeta⟩ := hBodyUnfold a b R hR
  have ha : E[nil0 ζ] ⊢ Expr.natLit ηNat a : Expr.nat ηNat := Expr.natLit_typed ηNat a
  have hb : E[nil0 ζ] ⊢ Expr.natLit ηNat b : Expr.nat ηNat := Expr.natLit_typed ηNat b
  have hz : E[nil0 ζ] ⊢ Expr.natLit ηNat 0 : Expr.nat ηNat := Expr.natLit_typed ηNat 0
  have hleft := ifTrueEval (hfEval false true) hb hz
  have hFalse := false_typed0 (E := E) ηFalse
  have hNatTy := nat_typed0 (E := E) ηNat
  have hNatWkA : E[(nil0 ζ).snoc (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))] ⊢
      Expr.nat ηNat : .sort (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} := by
    simpa [wk_nat0, wk_sort0] using hNatTy.wk
      (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
  have hLeftWk : E[(nil0 ζ).snoc (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))] ⊢
      (ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
        (Expr.natLit ηNat b) (Expr.natLit ηNat 0)).wk : Expr.nat ηNat := by
    simpa [ifTrue, wk_nat0] using hleft.left.wk
      (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
  have honT : E[nil0 ζ] ⊢
      .lam (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
        (ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
          (Expr.natLit ηNat b) (Expr.natLit ηNat 0)).wk :
      .forallE (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat a) (Expr.natLit ηNat 0))
        (Expr.nat ηNat) :=
    Defeq.lamDF (hEqNatTy a) hNatWkA hNatWkA hLeftWk hLeftWk
  obtain ⟨p, hp, hdite⟩ := hDecEqNat a 0 _ onF honT honF
  by_cases ha₀ : a = 0
  · subst ha₀
    simp only [beq_self_eq_true, Bool.cond_true] at hp hdite
    have hbeta : E[nil0 ζ] ⊢
        .app (.lam (Expr.eq ηEq (.succ .zero) (Expr.nat ηNat) (Expr.natLit ηNat 0) (Expr.natLit ηNat 0))
          (ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
            (Expr.natLit ηNat b) (Expr.natLit ηNat 0)).wk) p ≡
        ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
          (Expr.natLit ηNat b) (Expr.natLit ηNat 0) : Expr.nat ηNat := by
      have hNatInst : (Expr.nat ηNat : Expr ζ 0 1).inst p = Expr.nat ηNat := by
        unfold Expr.inst; simpa [wk_nat0] using subst_wk_id0 (Expr.nat ηNat : Expr ζ 0 0) p
      have hBodyInst : (ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
          (Expr.natLit ηNat b) (Expr.natLit ηNat 0)).wk.inst p =
          ifTrue (.app (.app fExpr (Expr.boolLit ηBool false)) (Expr.boolLit ηBool true))
            (Expr.natLit ηNat b) (Expr.natLit ηNat 0) :=
        subst_wk_id0 _ p
      have h := Defeq.beta (hEqNatTy 0) hNatWkA hLeftWk hp
        (by rw [hNatInst]; exact hNatTy)
        (by rw [hNatInst, hBodyInst]; exact hleft.left)
      rwa [hNatInst, hBodyInst] at h
    have e : Nat.bitwise fl 0 b = cond (fl false true) b 0 := by
      rw [Nat.bitwise_zero_left]
      cases fl false true <;> rfl
    rw [e]
    exact hunf.trans (hdite.trans (hbeta.trans hleft))
  · rw [beq_eq_false_iff_ne.mpr ha₀, Bool.cond_false] at hp hdite
    have c₃ := honFBeta p hp
    have hy := hPairCongr _ _ _ _ (hDiv #t[] a 2) (hDiv #t[] b 2)
    have hq := hRecLemmaTy a b p hp
    have hcall := hrec (a / 2) (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha₀) (by decide)) _ _ hy hq
    have hdbl := (hAddCongr _ _ _ _ hcall hcall).trans (hAdd #t[] _ _)
    have hdbl₁ := (hAddCongr _ _ _ _ hdbl (Expr.natLit_typed ηNat 1)).trans (hAdd #t[] _ 1)
    have hbits := (hfCongr _ _ _ _ (decOddEval a) (decOddEval b)).trans (hfEval _ _)
    have hBitsRes := ifTrueEval hbits hdbl₁ hdbl
    have hRightZeroRes := ifTrueEval (hfEval true false) ha hz
    have c₄ := cdite_reduces (hDecEqNat b 0) (hEqNatTy b) hRightZeroRes.left hBitsRes.left
    by_cases hb₀ : b = 0
    · subst hb₀
      simp only [beq_self_eq_true, Bool.cond_true] at c₄
      have e : Nat.bitwise fl a 0 = cond (fl true false) a 0 := by
        rw [Nat.bitwise_zero_right]
        cases fl true false <;> simp
      rw [e]
      exact hunf.trans (hdite.trans (c₃.trans (c₄.trans hRightZeroRes)))
    · rw [beq_eq_false_iff_ne.mpr hb₀, Bool.cond_false] at c₄
      have e : Nat.bitwise fl a b = cond (fl (a % 2 == 1) (b % 2 == 1))
          (Nat.bitwise fl (a / 2) (b / 2) + Nat.bitwise fl (a / 2) (b / 2) + 1)
          (Nat.bitwise fl (a / 2) (b / 2) + Nat.bitwise fl (a / 2) (b / 2)) := by
        conv_lhs => unfold Nat.bitwise
        simp only [ha₀, hb₀, ↓reduceIte]
        cases fl (a % 2 == 1) (b % 2 == 1) <;> rfl
      rw [e]
      exact hunf.trans (hdite.trans (c₃.trans (c₄.trans hBitsRes)))

/-- **Op 12 (`Nat.land`):** `Nat.land = Nat.bitwise and`. -/
theorem natLand_eq_of_bitwise {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kop : ConstKind} {ηLand : Head ζ (.const kop 0)}
    (h : NatOpEq E ηNat ηLand (Nat.bitwise and)) :
    NatOpEq E ηNat ηLand Nat.land := h

/-- **Op 13 (`Nat.lor`):** `Nat.lor = Nat.bitwise or`. -/
theorem natLor_eq_of_bitwise {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kop : ConstKind} {ηLor : Head ζ (.const kop 0)}
    (h : NatOpEq E ηNat ηLor (Nat.bitwise or)) :
    NatOpEq E ηNat ηLor Nat.lor := h

/-- **Op 14 (`Nat.xor`):** `Nat.xor = Nat.bitwise bne`. -/
theorem natXor_eq_of_bitwise {E : Env ζ} {ηNat : Head ζ (.inductive Nat.sig)}
    {kop : ConstKind} {ηXor : Head ζ (.const kop 0)}
    (h : NatOpEq E ηNat ηXor (Nat.bitwise bne)) :
    NatOpEq E ηNat ηXor Nat.xor := h

end NatOps

/-! ### 4. Complete 14-Op Discharge of `WorldAgreesC.nativeSound` -/

/-- Named Peano expansion `litN L.E L.B k` is definitionally equal to `Expr.natLit ηNat k` at
type `Expr.nat ηNat` whenever `Nat.zero` and `Nat.succ` denote the constructors of `ηNat`. -/
theorem litN_defeq_natLit {L : LogicalWorld}
    {ηNat : Head L.ζ (.inductive Nat.sig)}
    {zeroT succT : Expr L.ζ 0 0}
    (hZeroLit : litC L.E L.B `Nat.zero List.nil = some zeroT)
    (hSuccLit : litC L.E L.B `Nat.succ List.nil = some succT)
    (hZeroEq : L.E[(#t[] : Metalean.Ctx L.ζ 0 0 0)] ⊢ zeroT ≡ Expr.zero ηNat : Expr.nat ηNat)
    (hSuccTy : L.E[(#t[] : Metalean.Ctx L.ζ 0 0 0)] ⊢ succT : .forallE (Expr.nat ηNat) (Expr.nat ηNat))
    (hSuccBeta : ∀ x : Expr L.ζ 0 0,
      L.E[(#t[] : Metalean.Ctx L.ζ 0 0 0)] ⊢ x : Expr.nat ηNat →
      L.E[(#t[] : Metalean.Ctx L.ζ 0 0 0)] ⊢ .app succT x ≡ Expr.succ ηNat x : Expr.nat ηNat) :
    ∀ k : Nat, ∃ t : Expr L.ζ 0 0,
      litN L.E L.B k = some t ∧
      (L.E[(#t[] : Metalean.Ctx L.ζ 0 0 0)] ⊢ t ≡ Expr.natLit ηNat k : Expr.nat ηNat) := by
  intro k
  induction k with
  | zero => exact ⟨zeroT, hZeroLit, hZeroEq⟩
  | succ k ih =>
    obtain ⟨t, hlit, heq⟩ := ih
    refine ⟨.app succT t, by simp [litN, hSuccLit, hlit], ?_⟩
    have hApp : L.E[nil0 L.ζ] ⊢
        .app succT t ≡ .app succT (Expr.natLit ηNat k) : Expr.nat ηNat := by
      have hNat := nat_typed0 (E := L.E) ηNat
      have hNatWk : L.E[(nil0 L.ζ).snoc (Expr.nat ηNat)] ⊢ Expr.nat ηNat :
          .sort (L.E.get ηNat).block.level{(![] : Fin 0 → Level 0)} := by
        simpa [wk_nat0, wk_sort0] using hNat.wk (Expr.nat ηNat)
      have hsub : ∀ w : Expr L.ζ 0 0, (Expr.nat ηNat : Expr L.ζ 0 1).inst w = Expr.nat ηNat := by
        intro w; unfold Expr.inst; simpa [wk_nat0] using subst_wk_id0 (Expr.nat ηNat : Expr L.ζ 0 0) w
      have h := Defeq.appDF hNat hNatWk hSuccTy heq (by rw [hsub, hsub]; exact hNat)
      rwa [hsub] at h
    exact hApp.trans (hSuccBeta (Expr.natLit ηNat k) (Expr.natLit_typed ηNat k))

private theorem op2_congr_litN {ζ : Sigs} {E : Env ζ}
    {ηNat : Head ζ (.inductive Nat.sig)} {kd : ConstKind} {ηOp : Head ζ (.const kd 0)}
    {R0 : Expr ζ 0 0} {R1 : Expr ζ 0 1} {R2 : Expr ζ 0 2} {uR : Level 0}
    {a' b' r' : Expr ζ 0 0} {x y : Nat}
    (hR0Ty : E[nil0 ζ] ⊢ R0 : .sort uR)
    (hR0wk : R0.wk = R1)
    (hR1wk : R1.wk = R2)
    (hR2sub : ∀ w : Expr ζ 0 0, R2.subst (Subst.lift (Subst.extend Subst.id w)) = R1)
    (hR1sub : ∀ w : Expr ζ 0 0, R1.subst (Subst.extend Subst.id w) = R0)
    (hOpTy : E[nil0 ζ] ⊢ .const ηOp ![] :
      .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) R2))
    (ha : E[nil0 ζ] ⊢ a' ≡ Expr.natLit ηNat x : Expr.nat ηNat)
    (hb : E[nil0 ζ] ⊢ b' ≡ Expr.natLit ηNat y : Expr.nat ηNat)
    (hOpEq : E[nil0 ζ] ⊢
      Expr.op₂ ηOp (Expr.natLit ηNat x) (Expr.natLit ηNat y) ≡ r' : R0) :
    E[nil0 ζ] ⊢ .app (.app (.const ηOp ![]) a') b' ≡ r' : R0 := by
  have hNat := nat_typed0 (E := E) ηNat
  have hNat1 : E[(nil0 ζ).snoc (Expr.nat ηNat)] ⊢ Expr.nat ηNat :
      .sort (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} := by
    simpa [wk_nat0, wk_sort0] using hNat.wk (Expr.nat ηNat)
  have hR1Ty : E[(nil0 ζ).snoc (Expr.nat ηNat)] ⊢ R1 : .sort uR := by
    simpa [hR0wk, wk_sort0] using hR0Ty.wk (Expr.nat ηNat)
  have hR2Ty : E[((nil0 ζ).snoc (Expr.nat ηNat)).snoc (Expr.nat ηNat)] ⊢ R2 : .sort uR := by
    simpa [hR1wk, wk_sort0] using hR1Ty.wk (Expr.nat ηNat)
  have hPi1 : E[nil0 ζ] ⊢ .forallE (Expr.nat ηNat) R1 :
      .sort (Level.imax (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} uR) :=
    Defeq.forallEDF hNat hR1Ty hR1Ty
  have hPi2 : E[(nil0 ζ).snoc (Expr.nat ηNat)] ⊢ .forallE (Expr.nat ηNat) R2 :
      .sort (Level.imax (E.get ηNat).block.level{(![] : Fin 0 → Level 0)} uR) :=
    Defeq.forallEDF hNat1 hR2Ty hR2Ty
  have hPiSub : ∀ w : Expr ζ 0 0,
      (Expr.forallE (Expr.nat ηNat) R2).inst w = Expr.forallE (Expr.nat ηNat) R1 := by
    intro w; unfold Expr.inst; simp only [Expr.subst]; congr 1
    · simpa [wk_nat0] using subst_wk_id0 (Expr.nat ηNat : Expr ζ 0 0) w
    · exact hR2sub w
  have h1 : E[nil0 ζ] ⊢ .app (.const ηOp ![]) a' ≡
      .app (.const ηOp ![]) (Expr.natLit ηNat x) : .forallE (Expr.nat ηNat) R1 := by
    have h := Defeq.appDF hNat hPi2 hOpTy ha (by rw [hPiSub, hPiSub]; exact hPi1)
    rwa [hPiSub] at h
  have h2 : E[nil0 ζ] ⊢ .app (.app (.const ηOp ![]) a') b' ≡
      Expr.op₂ ηOp (Expr.natLit ηNat x) (Expr.natLit ηNat y) : R0 := by
    have h := Defeq.appDF hNat hR1Ty h1 hb (by unfold Expr.inst; rw [hR1sub, hR1sub]; exact hR0Ty)
    unfold Expr.inst at h
    rw [hR1sub] at h
    exact h
  exact h2.trans hOpEq

/-- **Complete 14-op discharge of `WorldAgreesC.nativeSound`:**
once `Nat`/`Bool` literals denote their `Metalean` heads and every authorized `nbe.NatOp`
definition satisfies `NatOpEq` (for the 12 `Nat`-valued ops, including `div`, `mod`, `gcd`,
`land`, `lor`, `xor`, `shiftRight`) or `BoolOpEq` (for `beq`, `ble`), the entire
`WorldAgreesC.nativeSound` obligation holds unconditionally. -/
theorem nativeSound_of_all_natOpEq {W : World} {L : LogicalWorld}
    {ηNat : Head L.ζ (.inductive Nat.sig)} {ηBool : Head L.ζ (.inductive Bool.sig)}
    {zeroT succT : Expr L.ζ 0 0}
    (hZeroLit : litC L.E L.B `Nat.zero List.nil = some zeroT)
    (hSuccLit : litC L.E L.B `Nat.succ List.nil = some succT)
    (hZeroEq : L.E[.nil] ⊢ zeroT ≡ Expr.zero ηNat : Expr.nat ηNat)
    (hSuccTy : L.E[.nil] ⊢ succT : .forallE (Expr.nat ηNat) (Expr.nat ηNat))
    (hSuccBeta : ∀ x : Expr L.ζ 0 0,
      L.E[.nil] ⊢ x : Expr.nat ηNat →
      L.E[.nil] ⊢ .app succT x ≡ Expr.succ ηNat x : Expr.nat ηNat)
    (hBoolTrue : ∀ b, W.ReservedSafe W.known.bool_true b →
      ∃ bocc brc, L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some (Expr.boolLit ηBool true))
    (hBoolFalse : ∀ b, W.ReservedSafe W.known.bool_false b →
      ∃ bocc brc, L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some (Expr.boolLit ηBool false))
    (hOps : ∀ cname op occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      L.B.resolve cname = some occ → L.B.coord occ = some rc →
      ∃ (kd : ConstKind) (ηOp : Head L.ζ (.const kd 0)),
        rc = .const kd 0 ηOp ∧
        match op with
        | .Add =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.add
        | .Sub =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.sub
        | .Mul =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.mul
        | .Pow =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.pow
        | .Div =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.div
        | .Mod =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.mod
        | .Gcd =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.gcd
        | .Land =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.land
        | .Lor =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.lor
        | .Xor =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.xor
        | .ShiftLeft =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.shiftLeft
        | .ShiftRight =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) ∧
          NatOpEq L.E ηNat ηOp Nat.shiftRight
        | .Beq =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.bool ηBool))) ∧
          BoolOpEq L.E ηNat ηBool ηOp Nat.beq
        | .Ble =>
          (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.bool ηBool))) ∧
          BoolOpEq L.E ηNat ηBool ηOp Nat.ble) :
    ∀ cname op x y r occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      NativeResult W op x y r →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litN L.E L.B x = some a' ∧
        litN L.E L.B y = some b' ∧
        (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
            denoteCoord L.E L.B brc List.nil = some r') ∧
        (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  have hLit := litN_defeq_natLit hZeroLit hSuccLit hZeroEq hSuccTy hSuccBeta
  have hNatSub2 : ∀ w : Expr L.ζ 0 0,
      (Expr.nat ηNat : Expr L.ζ 0 2).subst (Subst.lift (Subst.extend Subst.id w)) = Expr.nat ηNat := by
    intro w; simp [Expr.nat, Expr.subst, Fin.fun_vecEmpty]
  have hNatSub1 : ∀ w : Expr L.ζ 0 0,
      (Expr.nat ηNat : Expr L.ζ 0 1).subst (Subst.extend Subst.id w) = Expr.nat ηNat := by
    intro w; simp [Expr.nat, Expr.subst, Fin.fun_vecEmpty]
  have hBoolSub2 : ∀ w : Expr L.ζ 0 0,
      (Expr.bool ηBool : Expr L.ζ 0 2).subst (Subst.lift (Subst.extend Subst.id w)) = Expr.bool ηBool := by
    intro w; simp [Expr.bool, Expr.subst, Fin.fun_vecEmpty]
  have hBoolSub1 : ∀ w : Expr L.ζ 0 0,
      (Expr.bool ηBool : Expr L.ζ 0 1).subst (Subst.extend Subst.id w) = Expr.bool ηBool := by
    intro w; simp [Expr.bool, Expr.subst, Fin.fun_vecEmpty]
  have hDenConst : ∀ (kd : ConstKind) (ηOp : Head L.ζ (.const kd 0)),
      denoteCoord (ℓ := 0) L.E L.B (.const kd 0 ηOp) List.nil = some (.const ηOp ![]) := by
    intro kd ηOp
    simp only [denoteCoord, Leap.EndStatement.listToFinFun, List.length_nil, ↓reduceDIte, Option.map_some]
    congr 2; funext i; exact i.elim0
  have mkNat : ∀ {kd : ConstKind} {ηOp : Head L.ζ (.const kd 0)} {f : Nat → Nat → Nat} {x y : Nat},
      (L.E[nil0 L.ζ] ⊢ .const ηOp ![] : .forallE (Expr.nat ηNat) (.forallE (Expr.nat ηNat) (Expr.nat ηNat))) →
      NatOpEq L.E ηNat ηOp f →
      ∃ (h' a' b' T r' : Expr L.ζ 0 0),
        denoteCoord L.E L.B (.const kd 0 ηOp) List.nil = some h' ∧
        litN L.E L.B x = some a' ∧
        litN L.E L.B y = some b' ∧
        (∀ z, CVal.nat (f x y) = .nat z → litN L.E L.B z = some r') ∧
        (∀ bname cls, CVal.nat (f x y) = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
            denoteCoord L.E L.B brc List.nil = some r') ∧
        (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
    intro kd ηOp f x y hTy hEq
    obtain ⟨ax, haxLit, haxEq⟩ := hLit x
    obtain ⟨by_, hbyLit, hbyEq⟩ := hLit y
    obtain ⟨rz, hrzLit, hrzEq⟩ := hLit (f x y)
    refine ⟨.const ηOp ![], ax, by_, Expr.nat ηNat, rz, hDenConst kd ηOp, haxLit, hbyLit,
      fun z hz => (by cases hz; exact hrzLit), fun _ _ h => (by cases h), ?_⟩
    exact op2_congr_litN (nat_typed0 ηNat) (wk_nat0 ηNat) (wk_nat0 ηNat) hNatSub2 hNatSub1
      hTy haxEq hbyEq ((hEq .nil x y).trans hrzEq.symm)
  intro cname op x y r occ rc hcls hop hauth hres hresN hcoN
  obtain ⟨kd, ηOp, rfl, hOpSpec⟩ := hOps cname op occ rc hcls hop hauth hresN hcoN
  cases op with
  | Add => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Sub => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Mul => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Pow => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Div => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Mod => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Gcd => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Land => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Lor => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Xor => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | ShiftLeft => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | ShiftRight => cases hres; exact mkNat hOpSpec.1 hOpSpec.2
  | Beq =>
    obtain ⟨ax, haxLit, haxEq⟩ := hLit x
    obtain ⟨by_, hbyLit, hbyEq⟩ := hLit y
    dsimp only [NativeResult] at hres
    split at hres
    · rename_i hxy
      obtain ⟨b, hsafe, ⟨cls', hcls', rfl⟩⟩ := hres
      obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hBoolTrue b hsafe
      refine ⟨.const ηOp ![], ax, by_, Expr.bool ηBool, Expr.boolLit ηBool true,
        hDenConst kd ηOp, haxLit, hbyLit, fun _ h => (by cases h),
        fun bn _ h => (by cases h; exact ⟨bocc, brc, hbRes, hbCo, hbDen⟩), ?_⟩
      have heq : Nat.beq x y = true := hxy
      exact op2_congr_litN (bool_typed0 ηBool) (wk_bool0 ηBool) (wk_bool0 ηBool) hBoolSub2 hBoolSub1
        hOpSpec.1 haxEq hbyEq (heq ▸ hOpSpec.2 .nil x y)
    · rename_i hxy
      obtain ⟨b, hsafe, ⟨cls', hcls', rfl⟩⟩ := hres
      obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hBoolFalse b hsafe
      refine ⟨.const ηOp ![], ax, by_, Expr.bool ηBool, Expr.boolLit ηBool false,
        hDenConst kd ηOp, haxLit, hbyLit, fun _ h => (by cases h),
        fun bn _ h => (by cases h; exact ⟨bocc, brc, hbRes, hbCo, hbDen⟩), ?_⟩
      have heq : Nat.beq x y = false := by
        cases h : Nat.beq x y with
        | false => rfl
        | true => exact (hxy h).elim
      exact op2_congr_litN (bool_typed0 ηBool) (wk_bool0 ηBool) (wk_bool0 ηBool) hBoolSub2 hBoolSub1
        hOpSpec.1 haxEq hbyEq (heq ▸ hOpSpec.2 .nil x y)
  | Ble =>
    obtain ⟨ax, haxLit, haxEq⟩ := hLit x
    obtain ⟨by_, hbyLit, hbyEq⟩ := hLit y
    dsimp only [NativeResult] at hres
    split at hres
    · rename_i hxy
      obtain ⟨b, hsafe, ⟨cls', hcls', rfl⟩⟩ := hres
      obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hBoolTrue b hsafe
      refine ⟨.const ηOp ![], ax, by_, Expr.bool ηBool, Expr.boolLit ηBool true,
        hDenConst kd ηOp, haxLit, hbyLit, fun _ h => (by cases h),
        fun bn _ h => (by cases h; exact ⟨bocc, brc, hbRes, hbCo, hbDen⟩), ?_⟩
      have heq : Nat.ble x y = true := Nat.ble_eq.mpr hxy
      exact op2_congr_litN (bool_typed0 ηBool) (wk_bool0 ηBool) (wk_bool0 ηBool) hBoolSub2 hBoolSub1
        hOpSpec.1 haxEq hbyEq (heq ▸ hOpSpec.2 .nil x y)
    · rename_i hxy
      obtain ⟨b, hsafe, ⟨cls', hcls', rfl⟩⟩ := hres
      obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hBoolFalse b hsafe
      refine ⟨.const ηOp ![], ax, by_, Expr.bool ηBool, Expr.boolLit ηBool false,
        hDenConst kd ηOp, haxLit, hbyLit, fun _ h => (by cases h),
        fun bn _ h => (by cases h; exact ⟨bocc, brc, hbRes, hbCo, hbDen⟩), ?_⟩
      have heq : Nat.ble x y = false := by
        cases h : Nat.ble x y with
        | false => rfl
        | true => exact (hxy (Nat.ble_eq.mp h)).elim
      exact op2_congr_litN (bool_typed0 ηBool) (wk_bool0 ηBool) (wk_bool0 ηBool) hBoolSub2 hBoolSub1
        hOpSpec.1 haxEq hbyEq (heq ▸ hOpSpec.2 .nil x y)

#print axioms natDiv_eq
#print axioms natMod_eq
#print axioms natShiftRight_eq
#print axioms natGcd_eq
#print axioms natBitwise_eq
#print axioms natLand_eq_of_bitwise
#print axioms natLor_eq_of_bitwise
#print axioms natXor_eq_of_bitwise
#print axioms nativeSound_of_all_natOpEq

end Layered.Nbe.Sound
