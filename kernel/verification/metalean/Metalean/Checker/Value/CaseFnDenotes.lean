/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.BuilderDenotes
import Metalean.Syntax.Inductive.Iota
import Metalean.Syntax.Inductive.Recursor.Substitution

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Helper casts, renamings, and left-weakening / right-lifting for telescopes -/

theorem KExpr.Denotes.heqCast {ζ : Sigs} {E : Env ζ} {ℓ k₁ k₂ : Nat}
    {ke : KExpr} {e₁ : Expr ζ ℓ k₁} {e₂ : Expr ζ ℓ k₂}
    (hk : k₁ = k₂) (he : e₁ ≍ e₂) (h : KExpr.Denotes E ℓ k₁ ke e₁) :
    KExpr.Denotes E ℓ k₂ ke e₂ := by
  subst hk; cases eq_of_heq he; exact h

theorem KTele.Denotes.heqCast {ζ : Sigs} {E : Env ζ} {ℓ a₁ a₂ b₁ b₂ : Nat}
    {kt : Array KExpr} {Δ₁ : Ctx ζ ℓ a₁ b₁} {Δ₂ : Ctx ζ ℓ a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hΔ : Δ₁ ≍ Δ₂) (h : KTele.Denotes E ℓ a₁ b₁ kt Δ₁) :
    KTele.Denotes E ℓ a₂ b₂ kt Δ₂ := by
  subst ha; subst hb; cases eq_of_heq hΔ; exact h

theorem Ctx.entry_heq {ζ : Sigs} {ℓ a b p₁ p₂ : Nat} (Δ : Ctx ζ ℓ a b)
    (hp : p₁ = p₂) (h₁ : a ≤ p₁) (h₁' : p₁ < b) (h₂ : a ≤ p₂) (h₂' : p₂ < b) :
    Δ.entry h₁ h₁' ≍ Δ.entry h₂ h₂' := by
  subst hp; rfl

/-- Left-shift renaming `v ↦ m + v` from `a + k` to `m + a + k`. -/
def addLeftRen (m a k : Nat) : Ren (a + k) (m + a + k) :=
  fun v => ⟨m + v.val, by have := v.isLt; omega⟩

/-- Add `m` outermost variables to a telescope `Δ : Ctx ζ ℓ a (a + k)`. -/
def Ctx.wkLeft {ζ : Sigs} {ℓ a : Nat} (m : Nat) :
    {k : Nat} → Ctx ζ ℓ a (a + k) → Ctx ζ ℓ (m + a) (m + a + k)
  | 0, _ => .nil
  | k + 1, .snoc Δ t => .snoc (Ctx.wkLeft m Δ) (t.rename (addLeftRen m a k))

theorem KExpr.Denotes.wkLeftAt {ζ : Sigs} {E : Env ζ} {ℓ m a k : Nat}
    {ke : KExpr} {e : Expr ζ ℓ (a + k)} (h : KExpr.Denotes E ℓ (a + k) ke e) :
    KExpr.Denotes E ℓ (m + a + k) ke (e.rename (addLeftRen m a k)) := by
  have hd := h.wkLeft m
  have hcast : m + (a + k) = m + a + k := by omega
  have heq : e.rename (Fin.natAdd m) ≍ e.rename (addLeftRen m a k) := by
    have hren : (Fin.natAdd (m := a + k) m : Ren (a + k) (m + (a + k))) ≍ addLeftRen m a k :=
      Function.hfunext rfl fun v₁ v₂ hv => by
        cases eq_of_heq hv
        exact (Fin.heq_ext_iff hcast).2 rfl
    exact congr(Expr.rename (target := $hcast) $hren $rfl)
  exact hd.heqCast hcast heq

theorem Ctx.wkLeft_entry {ζ : Sigs} {ℓ a k : Nat} (m : Nat) (Δ : Ctx ζ ℓ a (a + k))
    (j : Nat) (hj : j < k) :
    (Ctx.wkLeft m Δ).entry (p := m + a + j) (Nat.le_add_right (m + a) j) (by omega) =
      (Δ.entry (p := a + j) (Nat.le_add_right a j) (by omega)).rename (addLeftRen m a j) := by
  induction Δ using Tele.addInduction with
  | nil => omega
  | snoc k Δ t ih =>
    by_cases heq : j = k
    · subst heq
      simp only [Ctx.wkLeft, Ctx.entry_snoc_self]
    · have hlt : j < k := by omega
      simp only [Ctx.wkLeft, Ctx.entry_snoc_of_lt _ _ _ _ (by omega : m + a + j < m + a + k),
        Ctx.entry_snoc_of_lt _ _ _ _ (by omega : a + j < a + k)]
      exact ih hlt

theorem KTele.Denotes.wkLeft {ζ : Sigs} {E : Env ζ} {ℓ a k : Nat} (m : Nat)
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a (a + k)} (h : KTele.Denotes E ℓ a (a + k) kt Δ) :
    KTele.Denotes E ℓ (m + a) (m + a + k) kt (Ctx.wkLeft m Δ) := by
  refine ⟨by have := h.size; omega, fun j hj => ?_⟩
  have hj' : j < k := by omega
  rw [Ctx.wkLeft_entry m Δ j hj']
  exact (h.entries j (by omega)).wkLeftAt

theorem Ctx.wkLeft_instL {ζ : Sigs} {ℓ ℓ' a k : Nat} (m : Nat) (ls : Param ℓ → Level ℓ')
    (Δ : Ctx ζ ℓ a (a + k)) :
    (Ctx.wkLeft m Δ){ls} = Ctx.wkLeft m (Δ{ls}) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.wkLeft m Δ){ls} (t.rename (addLeftRen m a k)){ls} =
      Tele.snoc (Ctx.wkLeft m Δ{ls}) (t{ls}.rename (addLeftRen m a k))
    rw [ih, Expr.instL_rename]

theorem Expr.subst_rename_addLeftAt {ζ : Sigs} {ℓ m a n c : Nat}
    (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ a n) (e : Expr ζ ℓ (a + c)) :
    (e.rename (addLeftRen m a c)).subst (Subst.liftN (Fin.append σ₁ σ₂) c) =
      e.subst (σ₂.liftN c) := by
  rw [Expr.rename_subst]
  congr 1; funext v
  simp only [Subst.precomp, addLeftRen, subst_liftN_apply_bd]
  by_cases hv : v.val < a
  · have hmv : m + v.val < m + a := by omega
    simp only [hv, hmv, ↓reduceDIte]
    have hfin : (⟨m + v.val, hmv⟩ : Fin (m + a)) = Fin.natAdd m ⟨v.val, hv⟩ := Fin.ext (by simp)
    rw [hfin, Fin.append_right]
  · have hnmv : ¬ (m + v.val < m + a) := by omega
    simp only [hv, hnmv, ↓reduceDIte]
    congr 1; apply Fin.ext; simp; omega

theorem Ctx.wkLeft_substN {ζ : Sigs} {ℓ m a n k : Nat}
    (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ a n) (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (Fin.append σ₁ σ₂) k (Ctx.wkLeft m Δ) = Ctx.substN σ₂ k Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.substN (Fin.append σ₁ σ₂) k (Ctx.wkLeft m Δ)) _ =
      Tele.snoc (Ctx.substN σ₂ k Δ) _
    rw [ih, Expr.subst_rename_addLeftAt]

/-- Shift a telescope `Δ : Ctx ζ ℓ a (a + k)` by `d` free variables on the right of `a`. -/
def Ctx.liftTele {ζ : Sigs} {ℓ a : Nat} (d : Nat) :
    {k : Nat} → Ctx ζ ℓ a (a + k) → Ctx ζ ℓ (a + d) (a + d + k)
  | 0, _ => .nil
  | k + 1, .snoc Δ t => .snoc (Ctx.liftTele d Δ) (t.rename (Ren.liftN (Ren.wkN d) k))

theorem Ctx.liftTele_entry {ζ : Sigs} {ℓ a k : Nat} (d : Nat) (Δ : Ctx ζ ℓ a (a + k))
    (j : Nat) (hj : j < k) :
    (Ctx.liftTele d Δ).entry (p := a + d + j) (Nat.le_add_right (a + d) j) (by omega) =
      (Δ.entry (p := a + j) (Nat.le_add_right a j) (by omega)).rename (Ren.liftN (Ren.wkN d) j) := by
  induction Δ using Tele.addInduction with
  | nil => omega
  | snoc k Δ t ih =>
    by_cases heq : j = k
    · subst heq
      simp only [Ctx.liftTele, Ctx.entry_snoc_self]
    · have hlt : j < k := by omega
      simp only [Ctx.liftTele, Ctx.entry_snoc_of_lt _ _ _ _ (by omega : a + d + j < a + d + k),
        Ctx.entry_snoc_of_lt _ _ _ _ (by omega : a + j < a + k)]
      exact ih hlt

theorem KTele.Denotes.lift {ζ : Sigs} {E : Env ζ} {ℓ a k d : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a (a + k)} (h : KTele.Denotes E ℓ a (a + k) kt Δ) :
    KTele.Denotes E ℓ (a + d) (a + d + k) (kTeleLift kt d) (Ctx.liftTele d Δ) := by
  have hsz : kt.size = k := by have := h.size; omega
  refine ⟨by simp [kTeleLift, hsz], fun j hj => ?_⟩
  have hj' : j < k := by omega
  simp only [kTeleLift, Array.getElem_ofFn]
  rw [Ctx.liftTele_entry d Δ j hj']
  exact KExpr.lift_denotes (c := j) (d := d) (h.entries j (by omega))

theorem ren_liftN_wkN_apply {a d c : Nat} (v : Var (a + c)) :
    (Ren.liftN (Ren.wkN d) c v).val = if v.val < a then v.val else v.val + d := by
  induction c with
  | zero =>
    have hlt : v.val < a := v.isLt
    simp [Ren.liftN, Ren.wkN, hlt]
  | succ c ih =>
    cases v using Fin.lastCases with
    | last =>
      change (Ren.lift (Ren.liftN (Ren.wkN d) c) (Fin.last (a + c))).val = _
      rw [Ren.lift_last]
      simp [show ¬ (a + c < a) by omega]; omega
    | cast v =>
      change (Ren.lift (Ren.liftN (Ren.wkN d) c) v.castSucc).val = _
      rw [Ren.lift_castSucc]
      simpa using ih v

theorem Ctx.pi_wkN {ζ : Sigs} {ℓ a d k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (e : Expr ζ ℓ (a + k)) :
    (Ctx.pi e Δ).wkN d = Ctx.pi (e.rename (Ren.liftN (Ren.wkN d) k)) (Ctx.liftTele d Δ) := by
  induction Δ using Tele.addInduction with
  | nil =>
    simp only [Ctx.liftTele, Ctx.pi, Tele.foldr, Expr.wkN_eq_rename, Ren.liftN]
  | snoc k Δ t ih =>
    change (Ctx.pi (.forallE t e) Δ).wkN d =
      Ctx.pi (.forallE (t.rename (Ren.liftN (Ren.wkN d) k))
        (e.rename (Ren.liftN (Ren.wkN d) (k + 1)))) (Ctx.liftTele d Δ)
    rw [ih]
    rfl

theorem Ctx.substN_wkN_vars {ζ : Sigs} {ℓ m a d k : Nat}
    (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v : Var a => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + a + d))) k Δ =
      Ctx.liftTele d (Ctx.wkLeft m Δ) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.substN _ k Δ) _ = Tele.snoc (Ctx.liftTele d (Ctx.wkLeft m Δ)) _
    rw [ih, Expr.rename_rename, ← Expr.subst_vars]
    congr 1; congr 1; funext v
    dsimp only [Ren.comp, addLeftRen]
    rw [subst_liftN_apply_bd]
    by_cases hv : v.val < a
    · have hmv : m + v.val < m + a := by omega
      rw [dite_eq_left hv, Expr.wkN_eq_rename]
      dsimp only [Expr.rename, Ren.wkN]
      congr 1; apply Fin.ext
      change (Fin.castAdd k (⟨m + v.val, by omega⟩ : Var (m + a + d))).val =
        ((Ren.wkN d).liftN k (⟨m + v.val, by omega⟩ : Var (m + a + k))).val
      rw [ren_liftN_wkN_apply]; simp [hmv]
    · have hnmv : ¬ (m + v.val < m + a) := by omega
      rw [dite_eq_right hv]
      congr 1; apply Fin.ext
      change m + a + d + (v.val - a) =
        ((Ren.wkN d).liftN k (⟨m + v.val, by omega⟩ : Var (m + a + k))).val
      rw [ren_liftN_wkN_apply]; simp [hnmv]; omega

theorem KTele.Denotes.append {ζ : Sigs} {E : Env ζ} {ℓ a b c : Nat}
    {kt₁ kt₂ : Array KExpr} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h₁ : KTele.Denotes E ℓ a b kt₁ Δ₁) (h₂ : KTele.Denotes E ℓ b c kt₂ Δ₂) :
    KTele.Denotes E ℓ a c (kt₁ ++ kt₂) (Δ₁ ++ Δ₂) := by
  have hab := Δ₁.le
  have hbc := Δ₂.le
  refine ⟨by have := h₁.size; have := h₂.size; simp; omega, fun j hj => ?_⟩
  by_cases hlt : j < b - a
  · have hlt1 : j < kt₁.size := by have := h₁.size; omega
    rw [Array.getElem_append_left hlt1]
    rw [Ctx.entry_append_left Δ₁ Δ₂ (Nat.le_add_right a j) (by omega) (by omega)]
    exact h₁.entries j hlt
  · have hge1 : kt₁.size ≤ j := by have := h₁.size; omega
    rw [Array.getElem_append_right hge1]
    rw [Ctx.entry_append_right Δ₁ Δ₂ (Nat.le_add_right a j) (by omega) (by omega)]
    have hidx : j - kt₁.size = a + j - b := by have := h₁.size; omega
    have hden := h₂.entries (a + j - b) (by omega)
    have hcast : b + (a + j - b) = a + j := by omega
    have h1 : (kt₂[j - kt₁.size]'(by have := h₁.size; have := h₂.size; omega)) =
        kt₂[a + j - b]'(by have := h₂.size; omega) := by congr 1
    rw [h1]
    exact hden.heqCast hcast (Ctx.entry_heq Δ₂ hcast (by omega) (by omega) (by omega) (by omega))

theorem KTele.Denotes.castEnd {ζ : Sigs} {E : Env ζ} {ℓ a b b' : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} (h : b = b')
    (hd : KTele.Denotes E ℓ a b kt Δ) :
    KTele.Denotes E ℓ a b' kt (Δ.castEnd h) := by
  subst h; exact hd

private theorem fin_foldr_cast {α : Type _} {n₁ n₂ : Nat} (h : n₁ = n₂)
    (f : Fin n₁ → α → α) (init : α) :
    Fin.foldr n₁ f init = Fin.foldr n₂ (fun i => f (i.cast h.symm)) init := by
  subst h; rfl

private theorem fin_foldr_add {α : Type _} (m n : Nat) (f : Fin (m + n) → α → α) (init : α) :
    Fin.foldr (m + n) f init =
      Fin.foldr m (fun i => f (i.castAdd n)) (Fin.foldr n (fun j => f (j.natAdd m)) init) := by
  induction m with
  | zero =>
    rw [Fin.foldr_zero, fin_foldr_cast (Nat.zero_add n)]
    congr 1; funext j acc
    congr 1; apply Fin.ext; simp
  | succ m ih =>
    have hs : m + 1 + n = (m + n) + 1 := by omega
    rw [fin_foldr_cast hs, Fin.foldr_succ, Fin.foldr_succ]
    congr 1
    rw [ih (fun i => f (i.succ.cast hs.symm))]
    refine congrArg₂ (Fin.foldr m) ?_ ?_
    · funext i acc; congr 1
    · exact congrArg (fun g => Fin.foldr n g init)
        (funext fun j => funext fun acc => congrArg (fun x => f x acc) (Fin.ext (by simp; omega)))

theorem kPiTele_append (ts₁ ts₂ : Array KExpr) (body : KExpr) :
    kPiTele (ts₁ ++ ts₂) body = kPiTele ts₁ (kPiTele ts₂ body) := by
  unfold kPiTele
  rw [fin_foldr_cast Array.size_append, fin_foldr_add]
  refine congrArg₂ (Fin.foldr ts₁.size) ?_ ?_
  · funext i acc
    have hlt : i.val < ts₁.size := i.isLt
    change KExpr.forallE ((ts₁ ++ ts₂)[i.val]'(by simp; omega)) acc = KExpr.forallE ts₁[i.val] acc
    rw [Array.getElem_append_left hlt]
  · exact congrArg (fun g => Fin.foldr ts₂.size g body)
      (funext fun j => funext fun acc => by
        have hge : ts₁.size ≤ ts₁.size + j.val := Nat.le_add_right _ _
        change KExpr.forallE ((ts₁ ++ ts₂)[ts₁.size + j.val]'(by simp)) acc = KExpr.forallE ts₂[j.val] acc
        rw [Array.getElem_append_right hge]; simp only [Nat.add_sub_cancel_left])

/-! ### Flattening motives and minors for `EnvRep` -/

/-- Flatten `ms : ι.SortIdx → Expr` into `Fin ι.motiveCount → Expr`. -/
def flattenMotives {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    (ms : ι.SortIdx → Expr ζ ℓ n) : Fin ι.motiveCount → Expr ζ ℓ n := fun i =>
  if h : i.val < ι.nsorts then ms (.inl ⟨i.val, h⟩)
  else ms (.inr ⟨i.val - ι.nsorts, by have := i.isLt; unfold IndSig.motiveCount at this; omega⟩)

theorem flattenMotives_motiveIdx {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    (ms : ι.SortIdx → Expr ζ ℓ n) (t : ι.SortIdx) :
    flattenMotives ms ⟨ι.motiveIdx t, ι.motiveIdx_lt t⟩ = ms t := by
  cases t with
  | inl s => simp [flattenMotives, IndSig.motiveIdx, s.isLt]
  | inr a =>
    have hnot : ¬ (ι.nsorts + a.val < ι.nsorts) := by omega
    simp [flattenMotives, IndSig.motiveIdx, hnot]

theorem primaryMinorOffset_succ_lt (ι : IndSig) {s : Nat} (hs : s < ι.nsorts) :
    ι.primaryMinorOffset (s + 1) = ι.primaryMinorOffset s + ι.nctors ⟨s, hs⟩ := by
  simp [IndSig.primaryMinorOffset, hs]

theorem auxMinorOffset_succ_lt (ι : IndSig) {a : Nat} (ha : a < ι.nnested) :
    ι.auxMinorOffset (a + 1) = ι.auxMinorOffset a + ι.auxNctors ⟨a, ha⟩ := by
  simp [IndSig.auxMinorOffset, ha]

def decodePrimaryMinor (ι : IndSig) (i : Fin ι.minorCount) :
    (s : Nat) → s ≤ ι.nsorts → i.val < ι.primaryMinorOffset s →
    (t : ι.SortIdx) × Fin (ι.allNctors t)
  | 0, _, h => absurd h (by simp [IndSig.primaryMinorOffset])
  | s + 1, hs, h =>
    if hlt : i.val < ι.primaryMinorOffset s then
      decodePrimaryMinor ι i s (by omega) hlt
    else
      ⟨.inl ⟨s, by omega⟩, ⟨i.val - ι.primaryMinorOffset s, by
        have hstep := primaryMinorOffset_succ_lt ι (show s < ι.nsorts by omega)
        change i.val - ι.primaryMinorOffset s < ι.nctors ⟨s, by omega⟩
        omega⟩⟩

def decodeAuxMinor (ι : IndSig) (i : Fin ι.minorCount) :
    (a : Nat) → a ≤ ι.nnested → i.val < ι.auxMinorOffset a →
    (t : ι.SortIdx) × Fin (ι.allNctors t)
  | 0, _, h => decodePrimaryMinor ι i ι.nsorts (Nat.le_refl _)
      (by simpa [IndSig.auxMinorOffset] using h)
  | a + 1, ha, h =>
    if hlt : i.val < ι.auxMinorOffset a then
      decodeAuxMinor ι i a (by omega) hlt
    else
      ⟨.inr ⟨a, by omega⟩, ⟨i.val - ι.auxMinorOffset a, by
        have hstep := auxMinorOffset_succ_lt ι (show a < ι.nnested by omega)
        change i.val - ι.auxMinorOffset a < ι.auxNctors ⟨a, by omega⟩
        omega⟩⟩

/-- Decode a flat minor index `i : Fin ι.minorCount` back to `⟨t, c⟩`. -/
def decodeMinorIdx (ι : IndSig) (i : Fin ι.minorCount) :
    (t : ι.SortIdx) × Fin (ι.allNctors t) :=
  decodeAuxMinor ι i ι.nnested (Nat.le_refl _) i.isLt

theorem primaryMinorOffset_mono (ι : IndSig) {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    ι.primaryMinorOffset s₁ ≤ ι.primaryMinorOffset s₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [IndSig.primaryMinorOffset]
    split <;> omega

theorem auxMinorOffset_mono (ι : IndSig) {a₁ a₂ : Nat} (h : a₁ ≤ a₂) :
    ι.auxMinorOffset a₁ ≤ ι.auxMinorOffset a₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [IndSig.auxMinorOffset]
    split <;> omega

theorem decodePrimaryMinor_succ (ι : IndSig) (i : Fin ι.minorCount) (s : Nat)
    (hs : s + 1 ≤ ι.nsorts) (h : i.val < ι.primaryMinorOffset (s + 1)) :
    decodePrimaryMinor ι i (s + 1) hs h =
      if hlt : i.val < ι.primaryMinorOffset s then
        decodePrimaryMinor ι i s (by omega) hlt
      else
        ⟨.inl ⟨s, by omega⟩, ⟨i.val - ι.primaryMinorOffset s, by
          have hstep := primaryMinorOffset_succ_lt ι (show s < ι.nsorts by omega)
          change i.val - ι.primaryMinorOffset s < ι.nctors ⟨s, by omega⟩
          omega⟩⟩ := rfl

theorem decodeAuxMinor_zero (ι : IndSig) (i : Fin ι.minorCount) (h : i.val < ι.auxMinorOffset 0) :
    decodeAuxMinor ι i 0 (Nat.zero_le _) h =
      decodePrimaryMinor ι i ι.nsorts (Nat.le_refl _) (by simpa [IndSig.auxMinorOffset] using h) := rfl

theorem decodeAuxMinor_succ (ι : IndSig) (i : Fin ι.minorCount) (a : Nat)
    (ha : a + 1 ≤ ι.nnested) (h : i.val < ι.auxMinorOffset (a + 1)) :
    decodeAuxMinor ι i (a + 1) ha h =
      if hlt : i.val < ι.auxMinorOffset a then
        decodeAuxMinor ι i a (by omega) hlt
      else
        ⟨.inr ⟨a, by omega⟩, ⟨i.val - ι.auxMinorOffset a, by
          have hstep := auxMinorOffset_succ_lt ι (show a < ι.nnested by omega)
          change i.val - ι.auxMinorOffset a < ι.auxNctors ⟨a, by omega⟩
          omega⟩⟩ := rfl

theorem decodeMinorIdx_minorIdx (ι : IndSig) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    decodeMinorIdx ι ⟨ι.minorIdx t c, ι.minorIdx_lt t c⟩ = ⟨t, c⟩ := by
  have hfp : ∀ (k : Nat) (hk : k ≤ ι.nsorts) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (hs : s.val < k) (hlt : ι.minorIdx (.inl s) c < ι.primaryMinorOffset k),
      decodePrimaryMinor ι ⟨ι.minorIdx (.inl s) c, ι.minorIdx_lt (.inl s) c⟩ k hk hlt =
        ⟨.inl s, c⟩ := by
    intro k
    induction k with
    | zero => intro _ _ _ hs _; omega
    | succ k ih =>
      intro hk s c hs hlt
      rw [decodePrimaryMinor_succ]
      by_cases hsk : s.val < k
      · have hlt' : ι.minorIdx (.inl s) c < ι.primaryMinorOffset k := by
          have hstep := primaryMinorOffset_succ_lt ι s.isLt
          simp only [Fin.eta] at hstep
          have h1 : ι.primaryMinorOffset s.val + c.val < ι.primaryMinorOffset (s.val + 1) := by
            rw [hstep]; have := c.isLt; omega
          exact Nat.lt_of_lt_of_le h1 (primaryMinorOffset_mono ι hsk)
        simp only [hlt', ↓reduceDIte]
        exact ih (by omega) s c hsk hlt'
      · have hseq : s.val = k := by omega
        have hnot : ¬ (ι.minorIdx (.inl s) c < ι.primaryMinorOffset k) := by
          dsimp only [IndSig.minorIdx]; rw [hseq]; omega
        simp only [hnot, ↓reduceDIte]
        cases s with | mk sv hsv =>
        cases hseq
        simp only [IndSig.minorIdx, Sigma.mk.inj_iff, true_and, heq_eq_eq]
        exact Fin.ext (by simp)
  have hfa_inl : ∀ (k : Nat) (hk : k ≤ ι.nnested) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (hlt : ι.minorIdx (.inl s) c < ι.auxMinorOffset k),
      decodeAuxMinor ι ⟨ι.minorIdx (.inl s) c, ι.minorIdx_lt (.inl s) c⟩ k hk hlt =
        ⟨.inl s, c⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk s c hlt
      rw [decodeAuxMinor_zero]
      exact hfp ι.nsorts (Nat.le_refl _) s c s.isLt hlt
    | succ k ih =>
      intro hk s c hlt
      rw [decodeAuxMinor_succ]
      have hlt' : ι.minorIdx (.inl s) c < ι.auxMinorOffset k := by
        have h1 : ι.minorIdx (.inl s) c < ι.primaryMinorOffset ι.nsorts := by
          dsimp only [IndSig.minorIdx]
          have hstep := primaryMinorOffset_succ_lt ι s.isLt
          simp only [Fin.eta] at hstep
          have h2 : ι.primaryMinorOffset s.val + c.val < ι.primaryMinorOffset (s.val + 1) := by
            rw [hstep]; have := c.isLt; omega
          exact Nat.lt_of_lt_of_le h2 (primaryMinorOffset_mono ι s.isLt)
        exact Nat.lt_of_lt_of_le h1 (auxMinorOffset_mono ι (Nat.zero_le k))
      simp only [hlt', ↓reduceDIte]
      exact ih (by omega) s c hlt'
  have hfa_inr : ∀ (k : Nat) (hk : k ≤ ι.nnested) (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
      (ha : a.val < k) (hlt : ι.minorIdx (.inr a) c < ι.auxMinorOffset k),
      decodeAuxMinor ι ⟨ι.minorIdx (.inr a) c, ι.minorIdx_lt (.inr a) c⟩ k hk hlt =
        ⟨.inr a, c⟩ := by
    intro k
    induction k with
    | zero => intro _ _ _ ha _; omega
    | succ k ih =>
      intro hk a c ha hlt
      rw [decodeAuxMinor_succ]
      by_cases hak : a.val < k
      · have hlt' : ι.minorIdx (.inr a) c < ι.auxMinorOffset k := by
          dsimp only [IndSig.minorIdx]
          have hstep := auxMinorOffset_succ_lt ι a.isLt
          simp only [Fin.eta] at hstep
          have h1 : ι.auxMinorOffset a.val + c.val < ι.auxMinorOffset (a.val + 1) := by
            rw [hstep]; have := c.isLt; omega
          exact Nat.lt_of_lt_of_le h1 (auxMinorOffset_mono ι hak)
        simp only [hlt', ↓reduceDIte]
        exact ih (by omega) a c hak hlt'
      · have haeq : a.val = k := by omega
        have hnot : ¬ (ι.minorIdx (.inr a) c < ι.auxMinorOffset k) := by
          dsimp only [IndSig.minorIdx]; rw [haeq]; omega
        simp only [hnot, ↓reduceDIte]
        cases a with | mk av hav =>
        cases haeq
        simp only [IndSig.minorIdx, Sigma.mk.inj_iff, true_and, heq_eq_eq]
        exact Fin.ext (by simp)
  cases t with
  | inl s => exact hfa_inl ι.nnested (Nat.le_refl _) s c (ι.minorIdx_lt (.inl s) c)
  | inr a => exact hfa_inr ι.nnested (Nat.le_refl _) a c a.isLt (ι.minorIdx_lt (.inr a) c)

theorem minorIdx_decodeMinorIdx (ι : IndSig) (j : Fin ι.minorCount) :
    ι.minorIdx (decodeMinorIdx ι j).1 (decodeMinorIdx ι j).2 = j.val := by
  have hfp : ∀ (k : Nat) (hk : k ≤ ι.nsorts) (hlt : j.val < ι.primaryMinorOffset k),
      ι.minorIdx (decodePrimaryMinor ι j k hk hlt).1 (decodePrimaryMinor ι j k hk hlt).2 = j.val := by
    intro k
    induction k with
    | zero => intro _ hlt; simp [IndSig.primaryMinorOffset] at hlt
    | succ k ih =>
      intro hk hlt
      generalize hp : decodePrimaryMinor ι j (k + 1) hk hlt = p
      rw [decodePrimaryMinor_succ] at hp
      split at hp
      · subst hp; exact ih (by omega) _
      · subst hp; simp only [IndSig.minorIdx]; omega
  have hfa : ∀ (k : Nat) (hk : k ≤ ι.nnested) (hlt : j.val < ι.auxMinorOffset k),
      ι.minorIdx (decodeAuxMinor ι j k hk hlt).1 (decodeAuxMinor ι j k hk hlt).2 = j.val := by
    intro k
    induction k with
    | zero => intro _ hlt; exact hfp ι.nsorts (Nat.le_refl _) hlt
    | succ k ih =>
      intro hk hlt
      generalize hp : decodeAuxMinor ι j (k + 1) hk hlt = p
      rw [decodeAuxMinor_succ] at hp
      split at hp
      · subst hp; exact ih (by omega) _
      · subst hp; simp only [IndSig.minorIdx]; omega
  exact hfa ι.nnested (Nat.le_refl _) j.isLt

def flattenMinors {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n) :
    Fin ι.minorCount → Expr ζ ℓ n := fun i =>
  let ⟨t, c⟩ := decodeMinorIdx ι i
  mins t c

theorem flattenMinors_minorIdx {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    flattenMinors mins ⟨ι.minorIdx t c, ι.minorIdx_lt t c⟩ = mins t c := by
  dsimp only [flattenMinors]
  rw [decodeMinorIdx_minorIdx]

/-! ### `EnvRep` builders for `caseEnv` and `ihEnv` -/

/-- Build `EnvRep` for `caseEnv := VEnv.mk fls (vps.toList.reverse ++ vms.toList.reverse)`. -/
theorem EnvRep.of_caseEnv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {vms vps : Array Val}
    {ms : ι.SortIdx → Expr ζ ℓ n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms t))
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps p)) :
    EnvRep E Γ (VEnv.mk fls (vps.toList.reverse ++ vms.toList.reverse)) rls
      (Fin.append (flattenMotives ms) ps) := by
  have hdmsFlat : ∀ i : Fin ι.motiveCount,
      Val.Rep E Γ (vms[i.val]'(hms.symm ▸ i.isLt)) (flattenMotives ms i) := by
    intro i
    unfold flattenMotives
    split
    · rename_i hlt; simpa [IndSig.motiveIdx] using hdms (.inl ⟨i.val, hlt⟩)
    · rename_i hge
      have ha : i.val - ι.nsorts < ι.nnested := by
        have := i.isLt; unfold IndSig.motiveCount at this; omega
      have heq : ι.motiveIdx (.inr ⟨i.val - ι.nsorts, ha⟩) = i.val := by
        simp [IndSig.motiveIdx]; omega
      simpa [heq] using hdms (.inr ⟨i.val - ι.nsorts, ha⟩)
  exact EnvRep.of_reverse_append hls hdls hms hdmsFlat hps hdps

/-- Build `EnvRep` for the 5-block IH environment `fieldsRev ++ psRev ++ [r] ++ minsRev ++ msRev`. -/
theorem EnvRep.of_ihEnv {ζ : Sigs} {E : Env ζ} {ℓ n nfieldVars : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vms vmins vps vfields : Array Val} {vr : Val}
    {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {r : Expr ζ ℓ n}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fields : Fin nfieldVars → Expr ζ ℓ n}
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins t c))
    (hdr : Val.Rep E Γ vr r)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps p))
    (hfields : vfields.size = nfieldVars)
    (hdfields : ∀ f : Fin nfieldVars,
      Val.Rep E Γ (vfields[f.val]'(hfields.symm ▸ f.isLt)) (fields f)) :
    EnvRep E Γ
      (VEnv.mk (fls.push fl)
        (vfields.toList.reverse ++ vps.toList.reverse ++ [vr] ++
          vmins.toList.reverse ++ vms.toList.reverse))
      (snocFn rls rl)
      (Fin.append
        (Fin.append (Fin.append (flattenMotives ms) (flattenMinors mins)) (fun _ : Fin 1 => r))
        (Fin.append ps fields)) := by
  have hdmsFlat : ∀ i : Fin ι.motiveCount,
      Val.Rep E Γ (vms[i.val]'(hms.symm ▸ i.isLt)) (flattenMotives ms i) := by
    intro i
    unfold flattenMotives
    split
    · rename_i hlt; simpa [IndSig.motiveIdx] using hdms (.inl ⟨i.val, hlt⟩)
    · rename_i hge
      have ha : i.val - ι.nsorts < ι.nnested := by
        have := i.isLt; unfold IndSig.motiveCount at this; omega
      have heq : ι.motiveIdx (.inr ⟨i.val - ι.nsorts, ha⟩) = i.val := by
        simp [IndSig.motiveIdx]; omega
      simpa [heq] using hdms (.inr ⟨i.val - ι.nsorts, ha⟩)
  have hdminsFlat : ∀ i : Fin ι.minorCount,
      Val.Rep E Γ (vmins[i.val]'(hmins.symm ▸ i.isLt)) (flattenMinors mins i) := by
    intro i
    unfold flattenMinors
    have hidx : ι.minorIdx (decodeMinorIdx ι i).1 (decodeMinorIdx ι i).2 = i.val :=
      minorIdx_decodeMinorIdx ι i
    simpa [hidx] using hdmins (decodeMinorIdx ι i).1 (decodeMinorIdx ι i).2
  have h_ms_mins := EnvRep.of_reverse_append (by simp [hls]) (denotes_push_level hls hdls hdl)
    hms hdmsFlat hmins hdminsFlat
  obtain ⟨_, _, hvs_mm, hval_mm⟩ := h_ms_mins
  simp only [VEnv.values_mk] at hvs_mm hval_mm
  have h_pf := EnvRep.of_reverse_append (by simp [hls]) (denotes_push_level hls hdls hdl)
    hps hdps hfields hdfields
  obtain ⟨_, _, hvs_pf, hval_pf⟩ := h_pf
  simp only [VEnv.values_mk] at hvs_pf hval_pf
  have hlenTot : (vfields.toList.reverse ++ vps.toList.reverse ++ [vr] ++
      vmins.toList.reverse ++ vms.toList.reverse).length =
      ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) := by
    simp [hms, hmins, hps, hfields]; omega
  refine .mk (by simp [hls]) (fun j => by simpa using denotes_push_level hls hdls hdl j)
    (by simpa using hlenTot) fun idx hidx => ?_
  simp only [VEnv.values_mk]
  have hlistEq : vfields.toList.reverse ++ vps.toList.reverse ++ [vr] ++
      vmins.toList.reverse ++ vms.toList.reverse =
      (vfields.toList.reverse ++ vps.toList.reverse) ++
        (vr :: (vmins.toList.reverse ++ vms.toList.reverse)) := by
    simp [List.append_assoc]
  have hlenPF : (vfields.toList.reverse ++ vps.toList.reverse).length = ι.nparams + nfieldVars := by
    simp [hps, hfields]; omega
  have hget : (vfields.toList.reverse ++ vps.toList.reverse ++ [vr] ++
      vmins.toList.reverse ++ vms.toList.reverse)[idx]'(hlenTot.symm ▸ hidx) =
      ((vfields.toList.reverse ++ vps.toList.reverse) ++
        (vr :: (vmins.toList.reverse ++ vms.toList.reverse)))[idx]'(by rw [← hlistEq]; exact hlenTot.symm ▸ hidx) := by
    simp only [hlistEq]
  rw [hget]
  by_cases hlt : idx < ι.nparams + nfieldVars
  · rw [List.getElem_append_left (by omega)]
    have hv : (⟨ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) - 1 - idx, by omega⟩ :
        Var (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
        Fin.natAdd (ι.motiveCount + ι.minorCount + 1) ⟨ι.nparams + nfieldVars - 1 - idx, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hv, Fin.append_right]
    exact hval_pf idx hlt
  · rw [List.getElem_append_right (by omega)]
    by_cases hzero : idx = ι.nparams + nfieldVars
    · subst hzero
      have hv : (⟨ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) - 1 -
          (ι.nparams + nfieldVars), by omega⟩ :
          Var (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
          Fin.castAdd (ι.nparams + nfieldVars)
            (Fin.natAdd (ι.motiveCount + ι.minorCount) ⟨0, by omega⟩) :=
        Fin.ext (by simp)
      rw [hv, Fin.append_left, Fin.append_right]
      have h0 : ι.nparams + nfieldVars - (vfields.toList.reverse ++ vps.toList.reverse).length = 0 := by
        rw [hlenPF]; omega
      simp only [h0, List.getElem_cons_zero]
      exact hdr
    · have hgt : idx - (vfields.toList.reverse ++ vps.toList.reverse).length =
          (idx - (ι.nparams + nfieldVars) - 1) + 1 := by rw [hlenPF]; omega
      have hidx2 : idx - (ι.nparams + nfieldVars) - 1 < ι.motiveCount + ι.minorCount := by omega
      have hcons : (vr :: (vmins.toList.reverse ++ vms.toList.reverse))[
          idx - (vfields.toList.reverse ++ vps.toList.reverse).length]'(by rw [hlenPF, List.length_cons, hvs_mm]; omega) =
          (vmins.toList.reverse ++ vms.toList.reverse)[idx - (ι.nparams + nfieldVars) - 1]'(by
            rw [hvs_mm]; exact hidx2) := by
        simp only [hgt, List.getElem_cons_succ]
      rw [hcons]
      have hv : (⟨ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) - 1 - idx, by omega⟩ :
          Var (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
          Fin.castAdd (ι.nparams + nfieldVars)
            (Fin.castAdd 1 ⟨ι.motiveCount + ι.minorCount - 1 - (idx - (ι.nparams + nfieldVars) - 1), by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [hv, Fin.append_left, Fin.append_left]
      exact hval_mm (idx - (ι.nparams + nfieldVars) - 1) hidx2

/-! ### Unified `mkRecIHExpr` specification (covers BOTH primary and auxiliary iota IHs) -/

/-- Unified specification of `mkRecIHExpr` for both primary `RecField.iotaIH` and auxiliary `AuxCtor.iotaIH`,
quantified over all field substitutions `fields` and recursive argument `r` for a single shared `e'`. -/
theorem mkRecIHExpr_spec_forall {ζ : Sigs} {E : Env ζ} {ℓ n pos nfieldVars arity : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {target : ι.SortIdx}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    {ktele kindices : Array KExpr}
    {tele : Ctx ζ ι.nlevels (ι.nparams + nfieldVars) (ι.nparams + nfieldVars + arity)}
    {indices : Fin (ι.allNindices target) → Expr ζ ι.nlevels (ι.nparams + nfieldVars + arity)}
    (htele : KTele.Denotes E ι.nlevels (ι.nparams + nfieldVars) (ι.nparams + nfieldVars + arity)
      ktele tele)
    (hindSz : kindices.size = ι.allNindices target)
    (hindices : ∀ i : Fin (ι.allNindices target),
      KExpr.Denotes E ι.nlevels (ι.nparams + nfieldVars + arity)
        (kindices[i.val]'(hindSz.symm ▸ i.isLt)) (indices i))
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n) :
    let M := ι.motiveCount + ι.minorCount + 1
    ∃ e' : Expr ζ (ι.nlevels + 1) (M + (ι.nparams + nfieldVars)),
      KExpr.Denotes E (ι.nlevels + 1) (M + (ι.nparams + nfieldVars))
        (mkRecIHExpr pos ι.nlevels ι.nparams ι.motiveCount ι.minorCount nfieldVars
          (IndSig.sortIdxToSum target) ktele kindices) e' ∧
      ∀ (fields : Fin nfieldVars → Expr ζ ℓ n) (r : Expr ζ ℓ n),
        let σ := Fin.append
          (Fin.append (Fin.append (flattenMotives ms) (flattenMinors mins)) (fun _ : Fin 1 => r))
          (Fin.append ps fields)
        (e'.instL (snocFn ls l)).subst σ =
          Ctx.lam
            (.recr η target ls l
              (fun i => (ps i).wkN arity)
              (fun t => (ms t).wkN arity)
              (fun t c => (mins t c).wkN arity)
              (fun i => (indices i){ls}.subst (Subst.liftN (Fin.append ps fields) arity))
              (r.applyBound arity))
            (Ctx.substN (Fin.append ps fields) arity tele{ls}) := by
  intro M
  have harity : ktele.size = arity := by have := htele.size; omega
  let liftLvl : Param ι.nlevels → Level (ι.nlevels + 1) := fun j => .param j.castSucc
  have hteleDen : KTele.Denotes E (ι.nlevels + 1)
      (M + (ι.nparams + nfieldVars)) (M + (ι.nparams + nfieldVars) + arity)
      ktele (Ctx.wkLeft M tele{liftLvl}) :=
    htele.wkLevel.wkLeft M
  let D := M + (ι.nparams + nfieldVars) + arity
  let body' : Expr ζ (ι.nlevels + 1) D :=
    .recr η target
      (fun j => (⟦RawLevel.param j.castSucc⟧ : Level (ι.nlevels + 1)))
      (⟦RawLevel.param (Fin.last ι.nlevels)⟧ : Level (ι.nlevels + 1))
      (fun p => .var ⟨M + p.val, by omega⟩)
      (fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩)
      (fun t c => .var ⟨ι.motiveCount + ι.minorIdx t c, by have := ι.minorIdx_lt t c; omega⟩)
      (fun i => ((indices i){liftLvl}).rename (addLeftRen M (ι.nparams + nfieldVars) arity))
      (Expr.applyBound (n := M + (ι.nparams + nfieldVars))
        (.var ⟨ι.motiveCount + ι.minorCount, by omega⟩) arity)
  have hbodyDen : KExpr.Denotes E (ι.nlevels + 1) D
      (KExpr.recr pos (IndSig.sortIdxToSum target) (FLevel.params ι.nlevels) (.param ι.nlevels)
        (kBlockVars (ktele.size + nfieldVars) ι.nparams)
        (kBlockVars (ktele.size + nfieldVars + ι.nparams + 1 + ι.minorCount) ι.motiveCount)
        (kBlockVars (ktele.size + nfieldVars + ι.nparams + 1) ι.minorCount)
        kindices
        (kApplyBound (.bvar (ktele.size + nfieldVars + ι.nparams)) ktele.size))
      body' := by
    refine .recr hlu rfl (by simp)
      (fun j => by simp only [FLevel.params, Array.getElem_ofFn]; exact .param (Nat.lt_succ_of_lt j.isLt))
      (.param (Nat.lt_succ_self _))
      (by simp [kBlockVars])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := D)
          (base := arity + nfieldVars) (count := ι.nparams) (by omega) p
        have hidx : D - (arity + nfieldVars) - ι.nparams + p.val = M + p.val := by omega
        simpa [harity, hidx] using h)
      (by simp [kBlockVars])
      (fun t => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := D)
          (base := arity + nfieldVars + ι.nparams + 1 + ι.minorCount)
          (count := ι.motiveCount) (by omega) ⟨ι.motiveIdx t, ι.motiveIdx_lt t⟩
        have hidx : D - (arity + nfieldVars + ι.nparams + 1 + ι.minorCount) - ι.motiveCount +
            ι.motiveIdx t = ι.motiveIdx t := by omega
        simpa [harity, hidx] using h)
      (by simp [kBlockVars])
      (fun t c => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := D)
          (base := arity + nfieldVars + ι.nparams + 1)
          (count := ι.minorCount) (by omega) ⟨ι.minorIdx t c, ι.minorIdx_lt t c⟩
        have hidx : D - (arity + nfieldVars + ι.nparams + 1) - ι.minorCount +
            ι.minorIdx t c = ι.motiveCount + ι.minorIdx t c := by omega
        simpa [harity, hidx] using h)
      hindSz
      (fun i => (hindices i).wkLevel.wkLeftAt)
      (by
        rw [harity]
        have hr_wk : ((Expr.var ⟨ι.motiveCount + ι.minorCount, by omega⟩ :
            Expr ζ (ι.nlevels + 1) (M + (ι.nparams + nfieldVars))).wkN arity) =
            .var ⟨D - 1 - (arity + nfieldVars + ι.nparams), by omega⟩ := by
          rw [Expr.wkN_eq_rename]
          dsimp only [Expr.rename, Ren.wkN]
          congr 1; apply Fin.ext; simp [D, M]; omega
        exact kApplyBound_denotes (k := M + (ι.nparams + nfieldVars)) (a := arity)
          (by rw [hr_wk]; exact .bvar (by omega)))
  refine ⟨Ctx.lam body' (Ctx.wkLeft M tele{liftLvl}), ?_, ?_⟩
  · unfold mkRecIHExpr
    exact kLamTele_denotes hteleDen hbodyDen
  · intro fields r σ
    change (Ctx.lam body' (Ctx.wkLeft M tele{liftLvl})){snocFn ls l}.subst σ = _
    rw [Ctx.lam_instL, Ctx.lam_subst]
    have hteleEq : Ctx.substN σ arity ((Ctx.wkLeft M tele{liftLvl}){snocFn ls l}) =
        Ctx.substN (Fin.append ps fields) arity tele{ls} := by
      rw [Ctx.wkLeft_instL, Ctx.instL_instL, Ctx.wkLeft_substN]
      congr 1; congr 1; funext j; simp [liftLvl, Level.inst_param, snocFn_castSucc]
    rw [hteleEq]
    congr 1
    dsimp only [body']
    rw [Expr.inst_recr]
    dsimp only [Expr.subst, InstLevel.inst_tuple]
    congr 1
    · funext j
      change (Level.param j.castSucc){snocFn ls l} = ls j
      rw [Level.inst_param, snocFn_castSucc]
    · change (Level.param (Fin.last ι.nlevels)){snocFn ls l} = l
      rw [Level.inst_param, snocFn_last]
    · funext p
      rw [Expr.inst_var]; dsimp only [Expr.subst]
      rw [subst_liftN_apply_bd,
        dite_eq_left (show M + p.val < ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) by omega)]
      have hv1 : (⟨M + p.val, by omega⟩ : Fin (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
          Fin.natAdd (ι.motiveCount + ι.minorCount + 1) (Fin.castAdd nfieldVars p) := Fin.ext (by simp [M])
      dsimp only [σ]
      rw [hv1, Fin.append_right, Fin.append_left]
    · funext t
      have ht := ι.motiveIdx_lt t
      change ((Expr.var ⟨ι.motiveIdx t, by omega⟩ : Expr ζ (ι.nlevels + 1) D){snocFn ls l}).subst
        (Subst.liftN σ arity) = (ms t).wkN arity
      rw [Expr.inst_var]; dsimp only [Expr.subst]
      rw [subst_liftN_apply_bd,
        dite_eq_left (show ι.motiveIdx t < ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) by omega)]
      have hv1 : (⟨ι.motiveIdx t, by omega⟩ : Fin (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
          Fin.castAdd (ι.nparams + nfieldVars)
            (Fin.castAdd 1 (Fin.castAdd ι.minorCount ⟨ι.motiveIdx t, ht⟩)) := Fin.ext (by simp)
      dsimp only [σ]
      rw [hv1, Fin.append_left, Fin.append_left, Fin.append_left, flattenMotives_motiveIdx]
    · funext t c
      have hc := ι.minorIdx_lt t c
      change ((Expr.var ⟨ι.motiveCount + ι.minorIdx t c, by omega⟩ : Expr ζ (ι.nlevels + 1) D){snocFn ls l}).subst
        (Subst.liftN σ arity) = (mins t c).wkN arity
      rw [Expr.inst_var]; dsimp only [Expr.subst]
      rw [subst_liftN_apply_bd,
        dite_eq_left (show ι.motiveCount + ι.minorIdx t c < ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) by omega)]
      have hv1 : (⟨ι.motiveCount + ι.minorIdx t c, by omega⟩ : Fin (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
          Fin.castAdd (ι.nparams + nfieldVars)
            (Fin.castAdd 1 (Fin.natAdd ι.motiveCount ⟨ι.minorIdx t c, hc⟩)) := Fin.ext (by simp)
      dsimp only [σ]
      rw [hv1, Fin.append_left, Fin.append_left, Fin.append_right, flattenMinors_minorIdx]
    · funext i
      rw [Expr.instL_rename, Expr.instL_instL, Expr.subst_rename_addLeftAt]
      congr 2; funext j
      change (Level.param j.castSucc){snocFn ls l} = ls j
      rw [Level.inst_param, snocFn_castSucc]
    · rw [Expr.applyBound_eq_apps, Expr.applyBound_eq_apps, Expr.instL_apps, Expr.subst_apps]
      congr 1
      · rw [Expr.wkN_instL, Expr.wkN_eq_rename, Expr.rename_subst, Expr.inst_var]
        dsimp only [Subst.precomp, Expr.subst, Ren.wkN]
        have hca : (Fin.castAdd arity (⟨ι.motiveCount + ι.minorCount, by omega⟩ :
            Fin (M + (ι.nparams + nfieldVars))) : Var D).val <
            ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars) := by
          simp only [Fin.val_castAdd]; omega
        rw [subst_liftN_apply_bd, dite_eq_left hca]
        have hv1 : (⟨(Fin.castAdd arity (⟨ι.motiveCount + ι.minorCount, by omega⟩ :
            Fin (M + (ι.nparams + nfieldVars)))).val, hca⟩ :
            Fin (ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars))) =
            Fin.castAdd (ι.nparams + nfieldVars)
              (Fin.natAdd (ι.motiveCount + ι.minorCount) ⟨0, by omega⟩) := Fin.ext (by simp)
        dsimp only [σ]
        rw [hv1, Fin.append_left, Fin.append_right]
      · funext j
        change ((Expr.var (Fin.natAdd (M + (ι.nparams + nfieldVars)) j) : Expr ζ (ι.nlevels + 1) D){snocFn ls l}).subst
          (Subst.liftN σ arity) = .var (Fin.natAdd n j)
        rw [Expr.inst_var]; dsimp only [Expr.subst]
        rw [subst_liftN_apply_bd,
          dite_eq_right (show ¬ ((Fin.natAdd (M + (ι.nparams + nfieldVars)) j).val <
            ι.motiveCount + ι.minorCount + 1 + (ι.nparams + nfieldVars)) by simp [M])]
        congr 1; apply Fin.ext; simp [M]

theorem mkRecIHExpr_spec {ζ : Sigs} {E : Env ζ} {ℓ n pos nfieldVars arity : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {target : ι.SortIdx}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    {ktele kindices : Array KExpr}
    {tele : Ctx ζ ι.nlevels (ι.nparams + nfieldVars) (ι.nparams + nfieldVars + arity)}
    {indices : Fin (ι.allNindices target) → Expr ζ ι.nlevels (ι.nparams + nfieldVars + arity)}
    (htele : KTele.Denotes E ι.nlevels (ι.nparams + nfieldVars) (ι.nparams + nfieldVars + arity)
      ktele tele)
    (hindSz : kindices.size = ι.allNindices target)
    (hindices : ∀ i : Fin (ι.allNindices target),
      KExpr.Denotes E ι.nlevels (ι.nparams + nfieldVars + arity)
        (kindices[i.val]'(hindSz.symm ▸ i.isLt)) (indices i))
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n)
    (fields : Fin nfieldVars → Expr ζ ℓ n)
    (r : Expr ζ ℓ n) :
    let M := ι.motiveCount + ι.minorCount + 1
    let σ := Fin.append
      (Fin.append (Fin.append (flattenMotives ms) (flattenMinors mins)) (fun _ : Fin 1 => r))
      (Fin.append ps fields)
    ∃ e' : Expr ζ (ι.nlevels + 1) (M + (ι.nparams + nfieldVars)),
      KExpr.Denotes E (ι.nlevels + 1) (M + (ι.nparams + nfieldVars))
        (mkRecIHExpr pos ι.nlevels ι.nparams ι.motiveCount ι.minorCount nfieldVars
          (IndSig.sortIdxToSum target) ktele kindices) e' ∧
      (e'.instL (snocFn ls l)).subst σ =
        Ctx.lam
          (.recr η target ls l
            (fun i => (ps i).wkN arity)
            (fun t => (ms t).wkN arity)
            (fun t c => (mins t c).wkN arity)
            (fun i => (indices i){ls}.subst (Subst.liftN (Fin.append ps fields) arity))
            (r.applyBound arity))
          (Ctx.substN (Fin.append ps fields) arity tele{ls}) :=
  let ⟨e', hden, heq⟩ := mkRecIHExpr_spec_forall hlu htele hindSz hindices ls l ps ms mins
  ⟨e', hden, heq fields r⟩

/-! ### Case-function type helpers -/

private theorem expr_var_heq {ζ : Sigs} {ℓ n₁ n₂ : Nat} (hn : n₁ = n₂)
    {v₁ : Var n₁} {v₂ : Var n₂} (hv : v₁.val = v₂.val) :
    (Expr.var v₁ : Expr ζ ℓ n₁) ≍ (Expr.var v₂ : Expr ζ ℓ n₂) := by
  subst hn; cases Fin.ext hv; rfl

private theorem Expr.rename_apps {ζ : Sigs} {ℓ n m k : Nat} (ρ : Ren n m)
    (f : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) :
    (f.apps args).rename ρ = (f.rename ρ).apps (fun i => (args i).rename ρ) := by
  rw [← Expr.subst_vars, Expr.subst_apps]
  simp only [Expr.subst_vars]

private theorem Expr.wkN_var {ζ : Sigs} {ℓ n d : Nat} (v : Var n) :
    (Expr.var v : Expr ζ ℓ n).wkN d = .var ⟨v.val, by have := v.isLt; omega⟩ := by
  rw [Expr.wkN_eq_rename]; rfl

private theorem subst_addLeft_liftN {ζ : Sigs} {ℓ m a c : Nat}
    (e : Expr ζ ℓ (a + c)) :
    e.subst (Subst.liftN (fun v : Var a => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + a))) c) =
      e.rename (addLeftRen m a c) := by
  rw [← Expr.subst_vars]
  congr 1; funext v
  simp only [addLeftRen, subst_liftN_apply_bd]
  by_cases hv : v.val < a
  · simp only [hv, ↓reduceDIte, Expr.wkN_var]
  · simp only [hv, ↓reduceDIte]
    congr 1; apply Fin.ext; simp; omega

private theorem Expr.rename_subst_liftN_addLeft {ζ : Sigs} {ℓ m a b c : Nat}
    (σ : Subst ζ ℓ b a) (e : Expr ζ ℓ (b + c)) :
    (e.subst (σ.liftN c)).rename (addLeftRen m a c) =
      e.subst (Subst.liftN (fun q => (σ q).rename (addLeftRen m a 0)) c) := by
  rw [Expr.subst_rename]
  congr 1; funext v
  dsimp only [Subst.rename]
  rw [subst_liftN_apply_bd, subst_liftN_apply_bd]
  by_cases hv : v.val < b
  · rw [dite_eq_left hv, dite_eq_left hv, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
    congr 1
  · rw [dite_eq_right hv, dite_eq_right hv]
    dsimp only [Expr.rename, addLeftRen]
    congr 1; apply Fin.ext; simp; omega

private theorem KExpr.Denotes.wkN_two {ζ : Sigs} {E : Env ζ} {ℓ k d₁ d₂ : Nat}
    {ke : KExpr} {e : Expr ζ ℓ k} (h : KExpr.Denotes E ℓ k ke e) :
    KExpr.Denotes E ℓ (k + d₁ + d₂) (ke.lift 0 (d₁ + d₂)) ((e.wkN d₁).wkN d₂) := by
  have hd := KExpr.lift0_denotes (d := d₁ + d₂) h
  have hwk : e.wkN (d₁ + d₂) ≍ (e.wkN d₁).wkN d₂ := by
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
    have hren : (Ren.wkN (d₁ + d₂) : Ren k (k + (d₁ + d₂))) ≍
        (Ren.wkN d₂).comp (Ren.wkN d₁) :=
      Function.hfunext rfl fun v₁ v₂ hv => by
        cases eq_of_heq hv
        exact (Fin.heq_ext_iff (by omega)).2 rfl
    exact congr(Expr.rename (target := $(by omega)) $hren $rfl)
  exact hd.heqCast (by omega) hwk

private theorem KExpr.Denotes.wkN_three {ζ : Sigs} {E : Env ζ} {ℓ k d₁ d₂ d₃ : Nat}
    {ke : KExpr} {e : Expr ζ ℓ k} (h : KExpr.Denotes E ℓ k ke e) :
    KExpr.Denotes E ℓ (k + d₁ + d₂ + d₃) (ke.lift 0 (d₁ + d₂ + d₃))
      (((e.wkN d₁).wkN d₂).wkN d₃) := by
  have hd := KExpr.lift0_denotes (d := d₁ + d₂ + d₃) h
  have h1 : e.wkN (d₁ + d₂ + d₃) ≍ (((e.wkN d₁).wkN d₂).wkN d₃) := by
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
      Expr.rename_rename, Expr.rename_rename]
    have hren : (Ren.wkN (d₁ + d₂ + d₃) : Ren k (k + (d₁ + d₂ + d₃))) ≍
        (Ren.wkN d₃).comp ((Ren.wkN d₂).comp (Ren.wkN d₁)) :=
      Function.hfunext rfl fun v₁ v₂ hv => by
        cases eq_of_heq hv
        exact (Fin.heq_ext_iff (by omega)).2 rfl
    exact congr(Expr.rename (target := $(by omega)) $hren $rfl)
  exact hd.heqCast (by omega) h1

private theorem Ctx.liftTele_add {ζ : Sigs} {ℓ a d₁ d₂ k : Nat}
    (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.liftTele (d₁ + d₂) Δ ≍ Ctx.liftTele d₂ (Ctx.liftTele d₁ Δ) := by
  have hsum : a + (d₁ + d₂) = a + d₁ + d₂ := by omega
  induction Δ using Tele.addInduction with
  | nil => exact congr(Tele.nil (a := $hsum))
  | snoc k Δ t ih =>
    have hren : (Ren.liftN (Ren.wkN (d₁ + d₂)) k : Ren (a + k) (a + (d₁ + d₂) + k)) ≍
        (Ren.liftN (Ren.wkN d₂) k).comp (Ren.liftN (Ren.wkN d₁) k) :=
      Function.hfunext rfl fun v₁ v₂ hv => by
        cases eq_of_heq hv
        refine (Fin.heq_ext_iff (by omega)).2 ?_
        simp only [Ren.comp, ren_liftN_wkN_apply]
        split
        · rename_i hlt; simp [show v₁.val < a + d₁ by omega]
        · rename_i hge; simp [show ¬ (v₁.val + d₁ < a + d₁) by omega]; omega
    have ht : t.rename (Ren.liftN (Ren.wkN (d₁ + d₂)) k) ≍
        (t.rename (Ren.liftN (Ren.wkN d₁) k)).rename (Ren.liftN (Ren.wkN d₂) k) := by
      rw [Expr.rename_rename]
      exact congr(Expr.rename (target := $(by omega)) $hren $rfl)
    have hbk : (a + (d₁ + d₂)).add k = (a + d₁ + d₂).add k := by rw [Nat.add_assoc]
    exact congr(Tele.snoc (a := $hsum) (b := $hbk) $ih $ht)

private theorem Ctx.substN_addLeftAt_wkN {ζ : Sigs} {ℓ m a b d k : Nat}
    (Δ : Ctx ζ ℓ (a + b) (a + b + k)) :
    Ctx.liftTele d (Ctx.wkLeft m Δ) ≍
      Ctx.substN (fun v : Var (a + b) => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + a + b + d))) k Δ := by
  have h1 := (Ctx.substN_wkN_vars (m := m) (a := a + b) (d := d) Δ).symm
  have hcast : m + (a + b) + d = m + a + b + d := by omega
  have hsub :
      (fun v : Var (a + b) => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + (a + b) + d))) ≍
      (fun v : Var (a + b) => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + a + b + d))) :=
    Function.hfunext rfl fun v₁ v₂ hv => by
      cases eq_of_heq hv
      exact expr_var_heq hcast rfl
  exact (heq_of_eq h1).trans (congr(Ctx.substN (n := $hcast) $hsub k Δ))

private theorem Ctx.liftTele_zero {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.liftTele 0 Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.liftTele 0 Δ) _ = Tele.snoc Δ t
    rw [ih]
    have hren : Ren.liftN (Ren.wkN (n := a) 0) k = Ren.id := by
      funext v; apply Fin.ext; simp [ren_liftN_wkN_apply, Ren.id]
    rw [hren, Expr.rename_id]

private theorem subst_addLeft_wkN_rename {ζ : Sigs} {ℓ m a d r c : Nat}
    {A : Nat} (hA : A = m + a + d)
    (e : Expr ζ ℓ (a + c)) :
    (e.rename (addLeftRen m a c)).rename (Ren.liftN (Ren.wkN (d + r)) c) ≍
      (e.subst (Subst.liftN (fun v : Var a => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ A)) c)).rename
        (Ren.liftN (Ren.wkN r) c) := by
  subst hA
  rw [Expr.rename_rename, ← Expr.subst_vars, Expr.subst_rename]
  have hcast : m + a + (d + r) + c = m + a + d + r + c := by omega
  have hfn :
      (fun v : Var (a + c) =>
        (Expr.var ((Ren.liftN (Ren.wkN (d + r)) c) (addLeftRen m a c v)) : Expr ζ ℓ (m + a + (d + r) + c))) ≍
      Subst.rename (Ren.liftN (Ren.wkN r) c)
        (Subst.liftN (fun v : Var a => (Expr.var ⟨m + v.val, by have := v.isLt; omega⟩ : Expr ζ ℓ (m + a + d))) c) :=
    Function.hfunext rfl fun v₁ v₂ hv => by
      cases eq_of_heq hv
      dsimp only [Subst.rename, addLeftRen]
      rw [subst_liftN_apply_bd]
      by_cases hlt : v₁.val < a
      · have hmv : m + v₁.val < m + a := by omega
        have hmv2 : m + v₁.val < m + a + d := by omega
        rw [dite_eq_left hlt, Expr.wkN_var]
        dsimp only [Expr.rename]
        exact expr_var_heq hcast (by simp [ren_liftN_wkN_apply, hmv, hmv2])
      · have hnmv : ¬ (m + v₁.val < m + a) := by omega
        have hge2 : ¬ (m + a + d + (v₁.val - a) < m + a + d) := by omega
        rw [dite_eq_right hlt]
        dsimp only [Expr.rename]
        exact expr_var_heq hcast (by simp [ren_liftN_wkN_apply, hnmv, hge2]; omega)
  exact congr(Expr.subst (n := $hcast) $hfn $rfl)

/-! ### Primary case-function type specification (`kPrimaryCaseFnTypeExpr_spec`) -/

private theorem primaryCase_ih_applyBound_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {s₀ : Fin ι.nsorts} {c : Fin (ι.nctors s₀)} {r : Nat} (hr' : r < (ι.ctors s₀ c).nrecFields) :
    let M := ι.motiveCount
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
        (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
      (kApplyBound
        (.bvar ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ + r + ((ι.ctors s₀ c).nrecFields - 1 - r)))
        ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩))
      ((((ι.ctors s₀ c).fieldRecursive ⟨r, hr'⟩).applyBound
          ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)).rename
          (Ren.liftN (Ren.wkN r) ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩))) := by
  intro M
  have hab : (((ι.ctors s₀ c).fieldRecursive ⟨r, hr'⟩).applyBound
      ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)).rename
      (Ren.liftN (Ren.wkN r) ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)) =
      (Expr.var ⟨M + ι.nparams + (ι.ctors s₀ c).nfields + r, by omega⟩ :
        Expr ζ ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r)).applyBound
        ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩) := by
    rw [Expr.applyBound_eq_apps, Expr.applyBound_eq_apps, Expr.rename_apps]
    congr 1
    · dsimp only [CtorSig.fieldRecursive]
      rw [Expr.wkN_var, Expr.wkN_var]
      dsimp only [Expr.rename]
      congr 1; apply Fin.ext
      rw [ren_liftN_wkN_apply]
      dsimp only; rw [Fin.val_natAdd]
      rw [ite_eq_left (show M + ι.nparams + (ι.ctors s₀ c).nfields + r <
        M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields by omega)]
    · funext j
      dsimp only [Expr.rename]
      congr 1; apply Fin.ext
      rw [ren_liftN_wkN_apply, Fin.val_natAdd, Fin.val_natAdd,
        ite_eq_right (show ¬ (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + j.val <
          M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) by omega)]
      omega
  rw [hab]
  refine kApplyBound_denotes ?_
  rw [Expr.wkN_var]
  have hidx : M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
      (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ - 1 -
      ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ + r + ((ι.ctors s₀ c).nrecFields - 1 - r)) =
      M + ι.nparams + (ι.ctors s₀ c).nfields + r := by omega
  have hbv := KExpr.Denotes.bvar (E := E) (ℓ := ι.nlevels)
    (k := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
      (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
    (idx := (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ + r + ((ι.ctors s₀ c).nrecFields - 1 - r)) (by omega)
  exact (congrArg (fun x => KExpr.Denotes E ι.nlevels _ _ (Expr.var x)) (Fin.ext hidx)).mp hbv

private theorem primaryCase_ih_tele_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) {r : Nat} (hr' : r < (ι.ctors s₀ c).nrecFields) :
    let M := ι.motiveCount
    let kc := (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt))[c.val]'((hden.ctorsRow s₀).symm ▸ c.isLt)
    let hr_lt : r < kc.recursive.size := by rw [(hden.ctors s₀ c).recursiveSize]; exact hr'
    KTele.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r)
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
        (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
      (kTeleLift (kc.recursive[r]'hr_lt).tele (kc.recursive.size + r))
      (Ctx.liftTele r
        (Ctx.substN (fun v : Var (ι.nparams + (ι.ctors s₀ c).nfields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)))
          ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩) ((I.ctors s₀ c).recursive ⟨r, hr'⟩).tele)) := by
  intro M kc hr_lt
  have hcden := hden.ctors s₀ c
  have hnr : kc.recursive.size = (ι.ctors s₀ c).nrecFields := hcden.recursiveSize
  have hrfden := hcden.recursive ⟨r, hr'⟩
  have htele_heq :
      Ctx.liftTele ((ι.ctors s₀ c).nrecFields + r) (Ctx.wkLeft M ((I.ctors s₀ c).recursive ⟨r, hr'⟩).tele) ≍
      Ctx.liftTele r
        (Ctx.substN (fun v : Var (ι.nparams + (ι.ctors s₀ c).nfields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)))
          ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩) ((I.ctors s₀ c).recursive ⟨r, hr'⟩).tele) :=
    (Ctx.liftTele_add (d₁ := (ι.ctors s₀ c).nrecFields) (d₂ := r) _).trans
      (congr(Ctx.liftTele (a := $(by omega)) r
        $(Ctx.substN_addLeftAt_wkN (m := M) (a := ι.nparams) (b := (ι.ctors s₀ c).nfields)
          (d := (ι.ctors s₀ c).nrecFields) ((I.ctors s₀ c).recursive ⟨r, hr'⟩).tele)))
  exact (congrArg (fun x => KTele.Denotes E ι.nlevels _ _ (kTeleLift (kc.recursive[r]'hr_lt).tele (x + r)) _) hnr).mpr
    (((hrfden.tele.wkLeft M).lift (d := (ι.ctors s₀ c).nrecFields + r)).heqCast
      (by omega) (by omega) htele_heq)

private theorem primaryCase_ih_motive_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) {r : Nat} (hr' : r < (ι.ctors s₀ c).nrecFields) :
    let M := ι.motiveCount
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
    let kc := (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt))[c.val]'((hden.ctorsRow s₀).symm ▸ c.isLt)
    let hr_lt : r < kc.recursive.size := by rw [(hden.ctors s₀ c).recursiveSize]; exact hr'
    let krf := kc.recursive[r]'hr_lt
    let arity := krf.tele.size
    let shift := kc.recursive.size + r
    let mIdx := arity + r + kc.recursive.size + kc.ordinary.size + kI.params.size +
      (kI.motiveCount - 1 - kI.motiveIdx krf.target)
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
        (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
      (kApps (.bvar mIdx) (krf.indices.map (·.lift arity shift)))
      (Expr.apps
        (((ms₀ ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩)).wkN (ι.ctors s₀ c).nfields).wkN
            (ι.ctors s₀ c).nrecFields |>.wkN ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
          |>.rename (Ren.liftN (Ren.wkN r) ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)))
        (fun i =>
          (((I.ctors s₀ c).recursive ⟨r, hr'⟩).instantiatedIndices η Level.param
            (fun v : Var (ι.nparams + (ι.ctors s₀ c).nfields) =>
              (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
                Expr ζ ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields))) i).rename
            (Ren.liftN (Ren.wkN r) ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)))) := by
  intro M ms₀ kc hr_lt krf arity shift mIdx
  have hcden := hden.ctors s₀ c
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnf : kc.ordinary.size = (ι.ctors s₀ c).nfields := hcden.ordinarySize
  have hnr : kc.recursive.size = (ι.ctors s₀ c).nrecFields := hcden.recursiveSize
  have hM : kI.motiveCount = M := hden.motiveCount_eq
  have hrfden := hcden.recursive ⟨r, hr'⟩
  have harity : arity = (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ := by
    have hsz := hrfden.tele.size
    change arity =
      ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ -
        (ι.nparams + (ι.ctors s₀ c).nfields) at hsz
    omega
  refine kApps_denotes ?_ ((Array.size_map ..).trans hrfden.indicesSize) (fun i => ?_)
  · dsimp only [ms₀]
    rw [Expr.wkN_var, Expr.wkN_var, Expr.wkN_var]
    dsimp only [Expr.rename]
    have hltM : ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩) < M :=
      ι.motiveIdx_lt ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩)
    have hrenVal : ((Ren.wkN (n := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) r).liftN
        ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
        ⟨ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩), by omega⟩).val =
        ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩) := by
      rw [ren_liftN_wkN_apply]; simp [show ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩) <
        M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields by omega]
    have hmEq : kI.motiveIdx krf.target =
        ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩) := by
      rw [hrfden.targetEq, hden.motiveIdx_eq]
    have hfin : ((Ren.wkN (n := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) r).liftN
        ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
        ⟨ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩), by omega⟩) =
        ⟨M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r +
          (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ - 1 -
          ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ + r + (ι.ctors s₀ c).nrecFields +
            (ι.ctors s₀ c).nfields + ι.nparams +
            (M - 1 - ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩))), by omega⟩ :=
      Fin.ext (by rw [hrenVal]; dsimp only; omega)
    have hmIdxEq :
        mIdx =
        (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ + r + (ι.ctors s₀ c).nrecFields +
          (ι.ctors s₀ c).nfields + ι.nparams +
          (M - 1 - ι.motiveIdx ((ι.ctors s₀ c).recursiveTarget ⟨r, hr'⟩)) := by
      dsimp only [mIdx]; rw [harity, hnr, hnf, hnp, hM, hmEq]
    rw [hfin]
    exact (congrArg (fun idx => KExpr.Denotes E ι.nlevels _ (.bvar idx) _) hmIdxEq).mpr (.bvar (by omega))
  · simp only [Array.getElem_map]
    dsimp only [RecField.instantiatedIndices]
    rw [Expr.instL_param]
    have hliftEq :
        (krf.indices[i.val]'(by have := i.isLt; rw [hrfden.indicesSize]; exact this)).lift arity shift =
        (krf.indices[i.val]'(by have := i.isLt; rw [hrfden.indicesSize]; exact this)).lift
          ((ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩) ((ι.ctors s₀ c).nrecFields + r) :=
      congrArg₂ (fun a b => KExpr.lift a (b + r) _) harity hnr
    have hd0 := KExpr.lift_denotes (c := (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
      (d := (ι.ctors s₀ c).nrecFields + r) ((hrfden.indices i).wkLeftAt (m := M))
    have hheq := subst_addLeft_wkN_rename (m := M) (a := ι.nparams + (ι.ctors s₀ c).nfields)
      (d := (ι.ctors s₀ c).nrecFields) (r := r) (c := (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩)
      (A := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
      (by omega) (((I.ctors s₀ c).recursive ⟨r, hr'⟩).indices i |>.instSelf η)
    exact (congrArg (fun k => KExpr.Denotes E ι.nlevels _ k _) hliftEq).mpr (hd0.heqCast (by omega) hheq)

private theorem primaryCase_field_append {ζ : Sigs} {ι : IndSig}
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
    Fin.append ((ι.ctors s₀ c).fieldParams ps₀) (ι.ctors s₀ c).fieldOrdinary =
      fun v : Var (ι.nparams + (ι.ctors s₀ c).nfields) =>
        (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
          Expr ζ ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) := by
  intro M ps₀
  funext v
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left]
    dsimp only [CtorSig.fieldParams, ps₀]
    rw [Expr.wkN_var, Expr.wkN_var]
    rfl
  | right f =>
    rw [Fin.append_right]
    dsimp only [CtorSig.fieldOrdinary]
    rw [Expr.wkN_var]
    congr 1; apply Fin.ext
    dsimp only [Fin.natAdd]; omega

private theorem primaryCase_ih_entry_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) {r : Nat} (hr' : r < (ι.ctors s₀ c).nrecFields) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun p => .var ⟨M + p.val, Nat.add_lt_add_left p.isLt M⟩
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, Nat.lt_add_right ι.nparams (ι.motiveIdx_lt t)⟩
    let kc := (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt))[c.val]'((hden.ctorsRow s₀).symm ▸ c.isLt)
    let hr_lt : r < kc.recursive.size := (hden.ctors s₀ c).recursiveSize.symm ▸ hr'
    let krf := kc.recursive[r]'hr_lt
    let arity := krf.tele.size
    let shift := kc.recursive.size + r
    let mIdx := arity + r + kc.recursive.size + kc.ordinary.size + kI.params.size +
      (kI.motiveCount - 1 - kI.motiveIdx krf.target)
    let rIdx := arity + r + (kc.recursive.size - 1 - r)
    let tele := kTeleLift krf.tele shift
    let idxs := krf.indices.map (·.lift arity shift)
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + r)
      (kPiTele tele (.app (kApps (.bvar mIdx) idxs) (kApplyBound (.bvar rIdx) arity)))
      (((I.ctors s₀ c).ihType η Level.param ps₀ ms₀ ⟨r, hr'⟩).wkN r) := by
  intro M ps₀ ms₀ kc hr_lt krf arity shift mIdx rIdx tele idxs
  have hcden := hden.ctors s₀ c
  have hnr : kc.recursive.size = (ι.ctors s₀ c).nrecFields := hcden.recursiveSize
  have hrfden := hcden.recursive ⟨r, hr'⟩
  have harity : arity = (ι.ctors s₀ c).recursiveArity ⟨r, hr'⟩ :=
    hrfden.tele.size.trans (Nat.add_sub_cancel_left _ _)
  dsimp only [Ctor.ihType, Ctor.ihTypeWith, RecField.ihType,
    RecField.instantiatedTelescope]
  rw [Ctx.pi_wkN, Ctx.instL_param, primaryCase_field_append s₀ c]
  refine kPiTele_denotes (primaryCase_ih_tele_denotes hden s₀ c hr') ?_
  dsimp only [Inductive.motiveResult, Expr.rename]
  rw [Expr.rename_apps]
  refine .app (primaryCase_ih_motive_denotes hden s₀ c hr') ?_
  dsimp only [rIdx]
  rw [harity, hnr]
  exact primaryCase_ih_applyBound_denotes hr'

private theorem primaryCase_ih_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun p => .var ⟨M + p.val, Nat.add_lt_add_left p.isLt M⟩
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, Nat.lt_add_right ι.nparams (ι.motiveIdx_lt t)⟩
    let kc := (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt))[c.val]'((hden.ctorsRow s₀).symm ▸ c.isLt)
    KTele.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
      (Array.ofFn fun r : Fin kc.recursive.size =>
        let krf := kc.recursive[r]
        let arity := krf.tele.size
        let shift := kc.recursive.size + r.val
        let mIdx := arity + r.val + kc.recursive.size + kc.ordinary.size + kI.params.size +
          (kI.motiveCount - 1 - kI.motiveIdx krf.target)
        let rIdx := arity + r.val + (kc.recursive.size - 1 - r.val)
        let tele := kTeleLift krf.tele shift
        let idxs := krf.indices.map (·.lift arity shift)
        kPiTele tele (.app (kApps (.bvar mIdx) idxs) (kApplyBound (.bvar rIdx) arity)))
      ((I.ctors s₀ c).ihTele η Level.param ps₀ ms₀) := by
  intro M ps₀ ms₀ kc
  have hnr : kc.recursive.size = (ι.ctors s₀ c).nrecFields := (hden.ctors s₀ c).recursiveSize
  refine ⟨(Array.size_ofFn ..).trans (hnr.trans (Nat.add_sub_cancel_left _ _).symm), fun r hr => ?_⟩
  have hr' : r < (ι.ctors s₀ c).nrecFields := by rw [Nat.add_sub_cancel_left] at hr; exact hr
  rw [Array.getElem_ofFn]
  dsimp only [Ctor.ihTele]
  rw [Ctx.entry_ofTypes (f := ⟨r, hr'⟩)]
  exact primaryCase_ih_entry_denotes hden s₀ c hr'

private theorem primaryCase_ret_denotes {ζ : Sigs} {E : Env ζ} {pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI I)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
    let kc := (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt))[c.val]'((hden.ctorsRow s₀).symm ▸ c.isLt)
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
      (.app (kApps (.bvar (kc.recursive.size + kc.recursive.size + kc.ordinary.size + kI.params.size +
          (kI.motiveCount - 1 - s₀.val)))
          (kc.targetIndices.map (·.lift 0 (kc.recursive.size + kc.recursive.size))))
        (.ctor pos s₀.val c.val (FLevel.params kI.nlevels)
          (kBlockVars (kc.recursive.size + kc.recursive.size + kc.ordinary.size) kI.params.size)
          (kBlockVars (kc.recursive.size + kc.recursive.size) kc.ordinary.size)
          (kBlockVars kc.recursive.size kc.recursive.size)))
      (I.caseType η Level.param ps₀ ms₀ s₀ c) := by
  intro M ps₀ ms₀ kc
  have hcden := hden.ctors s₀ c
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnf : kc.ordinary.size = (ι.ctors s₀ c).nfields := hcden.ordinarySize
  have hnr : kc.recursive.size = (ι.ctors s₀ c).nrecFields := hcden.recursiveSize
  have hM : kI.motiveCount = M := hden.motiveCount_eq
  unfold Inductive.caseType Inductive.motiveResult
  refine .app ?_ ?_
  · refine kApps_denotes ?_ ((Array.size_map ..).trans hcden.targetSize) (fun i => ?_)
    · simp only [ms₀, Expr.wkN_var, IndSig.motiveIdx]
      have hltM : s₀.val < M := by unfold M IndSig.motiveCount; have := s₀.isLt; omega
      have hidx : M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields - 1 -
          ((ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nfields + ι.nparams + (M - 1 - s₀.val)) =
          s₀.val := by omega
      have hbv := KExpr.Denotes.bvar (E := E) (ℓ := ι.nlevels)
        (k := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
        (idx := (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nfields + ι.nparams + (M - 1 - s₀.val))
        (by omega)
      simpa [hnr, hnf, hnp, hM, hidx] using hbv
    · simp only [Array.getElem_map, Ctor.targetIndex, Expr.instL_param]
      have hti1 := KExpr.Denotes.wkN_two (d₁ := (ι.ctors s₀ c).nrecFields)
        (d₂ := (ι.ctors s₀ c).nrecFields)
        ((hcden.targetIndices i).wkLeftAt (m := M) (a := ι.nparams) (k := (ι.ctors s₀ c).nfields))
      have hsub :
          ((((I.ctors s₀ c).targetIndices i).rename (addLeftRen M ι.nparams (ι.ctors s₀ c).nfields)).wkN
            (ι.ctors s₀ c).nrecFields).wkN (ι.ctors s₀ c).nrecFields =
          ((I.ctors s₀ c).targetIndices i).subst
            (Fin.append ((ι.ctors s₀ c).caseParams ps₀) (ι.ctors s₀ c).caseOrdinary) := by
        rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename,
          ← Expr.subst_vars]
        congr 1; funext v
        cases v using Fin.addCases with
        | left p =>
          simp only [Fin.append_left, CtorSig.caseParams, CtorSig.fieldParams, ps₀,
            Expr.wkN_var, Ren.comp, Ren.wkN, addLeftRen]
          rfl
        | right f =>
          simp only [Fin.append_right, CtorSig.caseOrdinary, CtorSig.fieldOrdinary,
            Expr.wkN_var, Ren.comp, Ren.wkN, addLeftRen]
          congr 1; apply Fin.ext; simp; omega
      rw [hnr, ← hsub]
      exact hti1
  · refine .ctor s₀.isLt c.isLt hlu (by simp [hden.nlevelsEq])
      (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
      (by simp [kBlockVars, hnp])
      (fun p => by
        simp only [CtorSig.caseParams, CtorSig.fieldParams, ps₀, Expr.wkN_var]
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
          (base := (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nfields)
          (count := ι.nparams) (by omega) p
        have hidx : M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields -
            ((ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nfields) - ι.nparams + p.val =
            M + p.val := by omega
        simpa [hnr, hnf, hnp, hidx] using h)
      (by simp [kBlockVars, hnf])
      (fun f => by
        simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_var]
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
          (base := (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
          (count := (ι.ctors s₀ c).nfields) (by omega) f
        have hidx : M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields -
            ((ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields) - (ι.ctors s₀ c).nfields + f.val =
            M + ι.nparams + f.val := by omega
        simpa [hnr, hnf, hidx] using h)
      (by simp [kBlockVars, hnr])
      (fun r => by
        simp only [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.wkN_var]
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)
          (base := (ι.ctors s₀ c).nrecFields) (count := (ι.ctors s₀ c).nrecFields) (by omega) r
        have hidx : M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields -
            (ι.ctors s₀ c).nrecFields - (ι.ctors s₀ c).nrecFields + r.val =
            M + ι.nparams + (ι.ctors s₀ c).nfields + r.val := by omega
        simpa [hnr, hidx] using h)

/-- Specification of `kPrimaryCaseFnTypeExpr`: denotes `E.allCaseFnType` on `(.inl s₀, c)`. -/
theorem kPrimaryCaseFnTypeExpr_spec {ζ : Sigs} {E : Env ζ} {ℓ n pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n) :
    let M := ι.motiveCount
    ∃ e' : Expr ζ ι.nlevels (M + ι.nparams),
      KExpr.Denotes E ι.nlevels (M + ι.nparams)
        (kPrimaryCaseFnTypeExpr pos s₀.val c.val kI) e' ∧
      e'{ls}.subst (Fin.append (flattenMotives ms) ps) =
        E.allCaseFnType η ls ps ms (.inl s₀) c := by
  intro M
  let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
  let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
    fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
  let e' : Expr ζ ι.nlevels (M + ι.nparams) :=
    E.allCaseFnType η Level.param ps₀ ms₀ (.inl s₀) c
  refine ⟨e', ?_, ?_⟩
  · unfold kPrimaryCaseFnTypeExpr
    have hs₀ : s₀.val < kI.ctors.size := by rw [hden.ctorsSize]; exact s₀.isLt
    have hc : c.val < kI.ctors[s₀.val].size := by rw [hden.ctorsRow s₀]; exact c.isLt
    simp only [hs₀, hc, ↓reduceDIte]
    have hcden := hden.ctors s₀ c
    have hnf : (kI.ctors[s₀.val][c.val]).ordinary.size = (ι.ctors s₀ c).nfields := hcden.ordinarySize
    have hnr : (kI.ctors[s₀.val][c.val]).recursive.size = (ι.ctors s₀ c).nrecFields := hcden.recursiveSize
    have he'_eq : e' =
        (((E.get η).block.ctors s₀ c).ordinaryFieldTele η Level.param ps₀).pi
          ((((E.get η).block.ctors s₀ c).recursiveFieldTeleAux (E.get η).block η Level.param
              (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
              (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0)
              (ι.ctors s₀ c).nrecFields le_rfl).pi
            ((((E.get η).block.ctors s₀ c).ihTele η Level.param ps₀ ms₀).pi
              ((E.get η).block.caseType η Level.param ps₀ ms₀ s₀ c))) := by
      dsimp only [e', Env.allCaseFnType, Env.allCaseTele, Env.allCaseType,
        Env.allFieldTele, Env.allIhTele, Ctor.fieldTele, Ctx.pi]
      rw [Tele.foldr_append, Tele.foldr_append]
    rw [he'_eq]
    have hord : KTele.Denotes E ι.nlevels (M + ι.nparams) (M + ι.nparams + (ι.ctors s₀ c).nfields)
        ((kI.ctors[s₀.val][c.val]).ordinary.map (·.type))
        (((E.get η).block.ctors s₀ c).ordinaryFieldTele η Level.param ps₀) := by
      refine ⟨by simp [hnf], fun j hj => ?_⟩
      have hj' : j < (ι.ctors s₀ c).nfields := by omega
      simp only [Array.getElem_map]
      rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_entry (f := ⟨j, hj'⟩), Expr.instL_param]
      change KExpr.Denotes E ι.nlevels (M + ι.nparams + j) _
        ((((E.get η).block.ctors s₀ c).ordinary ⟨j, hj'⟩).type.subst (Subst.liftN ps₀ j))
      rw [subst_addLeft_liftN (m := M) (a := ι.nparams) (c := j)]
      exact (hcden.ordinary ⟨j, hj'⟩).type.wkLeftAt
    have hrec : KTele.Denotes E ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields)
        (M + ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
        (Array.ofFn fun r : Fin (kI.ctors[s₀.val][c.val]).recursive.size =>
          (kRecFieldTypeExpr pos kI (kI.ctors[s₀.val][c.val]).ordinary.size
            (kI.ctors[s₀.val][c.val]).recursive[r]).lift 0 r.val)
        (((E.get η).block.ctors s₀ c).recursiveFieldTeleAux (E.get η).block η Level.param
          (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
          (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0)
          (ι.ctors s₀ c).nrecFields le_rfl) := by
      refine ⟨by simp [hnr], fun r hr => ?_⟩
      have hr' : r < (ι.ctors s₀ c).nrecFields := by omega
      simp only [Array.getElem_ofFn]
      dsimp only [Ctor.recursiveFieldTeleAux]
      rw [Ctx.entry_ofTypes (f := ⟨r, hr'⟩)]
      obtain ⟨rfe', hrfeDen, hrfeEq⟩ :=
        kRecFieldTypeExpr_spec hlu hden ⟨r, hr'⟩ Level.param
          (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
          (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0)
      have hrfeEq' : ((((E.get η).block.ctors s₀ c).recursive ⟨r, hr'⟩).instantiatedType (E.get η).block η Level.param
          (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
          (Fin.append (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
            (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0))) =
          rfe'.rename (addLeftRen M ι.nparams (ι.ctors s₀ c).nfields) := by
        change ((E.get η).block.ctors s₀ c).recursiveFieldExpr (E.get η).block η Level.param
          (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
          (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0) ⟨r, hr'⟩ = _
        rw [← hrfeEq, Expr.instL_param, ← Expr.subst_vars]
        congr 1; funext v
        cases v using Fin.addCases with
        | left p => simp only [Fin.append_left, ps₀, Expr.wkN_var, addLeftRen]; rfl
        | right f => simp only [Fin.append_right, Expr.boundVars, addLeftRen]; congr 1; apply Fin.ext; simp; omega
      change KExpr.Denotes E ι.nlevels (M + ι.nparams + (ι.ctors s₀ c).nfields + r) _
        (((((E.get η).block.ctors s₀ c).recursive ⟨r, hr'⟩).instantiatedType (E.get η).block η Level.param
          (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
          (Fin.append (fun p => (ps₀ p).wkN (ι.ctors s₀ c).nfields)
            (Expr.boundVars (M + ι.nparams) (ι.ctors s₀ c).nfields 0))).wkN r)
      rw [hrfeEq', hnf]
      exact KExpr.lift0_denotes (d := r) (hrfeDen.wkLeftAt (m := M) (a := ι.nparams) (k := (ι.ctors s₀ c).nfields))
    exact kPiTele_denotes hord (kPiTele_denotes hrec
      (kPiTele_denotes (primaryCase_ih_denotes hden s₀ c) (primaryCase_ret_denotes hlu hden s₀ c)))
  · dsimp only [e']
    rw [Env.allCaseFnType_instL, Env.allCaseFnType_subst]
    congr 1
    · funext p
      dsimp only [ps₀, InstLevel.inst_tuple]; rw [Expr.inst_var]; dsimp only [Expr.subst]
      have hfin : (⟨M + p.val, by omega⟩ : Fin (M + ι.nparams)) = Fin.natAdd M p := Fin.ext rfl
      rw [hfin, Fin.append_right]
    · funext t
      change ((ms₀ t){ls}).subst (Fin.append (flattenMotives ms) ps) = ms t
      dsimp only [ms₀]; rw [Expr.inst_var]; dsimp only [Expr.subst]
      have hfin : (⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩ : Fin (M + ι.nparams)) =
          Fin.castAdd ι.nparams ⟨ι.motiveIdx t, ι.motiveIdx_lt t⟩ := Fin.ext rfl
      rw [hfin, Fin.append_left, flattenMotives_motiveIdx]

/-! ### Auxiliary case-function type specification (`kAuxCaseFnTypeExpr_spec`) -/

private theorem auxCase_ih_applyBound_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)} {r : Nat} (hr' : r < (ι.auxCtors a c).nIhs) :
    let M := ι.motiveCount
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
        (ι.auxCtors a c).ihArity ⟨r, hr'⟩)
      (kApplyBound
        (.bvar ((ι.auxCtors a c).ihArity ⟨r, hr'⟩ + r +
          ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields - 1 -
            ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val)))
        ((ι.auxCtors a c).ihArity ⟨r, hr'⟩))
      (((Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
          ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩)).applyBound
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩)).rename
          (Ren.liftN (Ren.wkN r) ((ι.auxCtors a c).ihArity ⟨r, hr'⟩))) := by
  intro M
  have hfp : Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
      ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩) =
      (Expr.var ⟨M + ι.nparams + ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val,
        by have := ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).isLt; omega⟩ :
        Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) := by
    have hgen : ∀ x : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields),
        Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive x =
        (Expr.var ⟨M + ι.nparams + x.val, by have := x.isLt; omega⟩ :
          Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) := by
      intro x
      cases x using Fin.addCases with
      | left f => simp [AuxCtorSig.fieldOrdinary]; apply Fin.ext; simp
      | right rf => simp [AuxCtorSig.fieldRecursive]; apply Fin.ext; simp; omega
    exact hgen _
  have hab : ((Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
      ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩)).applyBound
      ((ι.auxCtors a c).ihArity ⟨r, hr'⟩)).rename
      (Ren.liftN (Ren.wkN r) ((ι.auxCtors a c).ihArity ⟨r, hr'⟩)) =
      (Expr.var ⟨M + ι.nparams + ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val,
        by have := ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).isLt; omega⟩ :
        Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r)).applyBound
        ((ι.auxCtors a c).ihArity ⟨r, hr'⟩) := by
    rw [hfp, Expr.applyBound_eq_apps, Expr.applyBound_eq_apps, Expr.rename_apps]
    congr 1
    · rw [Expr.wkN_var, Expr.wkN_var]; dsimp only [Expr.rename]
      congr 1; apply Fin.ext
      rw [ren_liftN_wkN_apply]
      have := ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).isLt
      rw [ite_eq_left (show M + ι.nparams + ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val <
        M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields by omega)]
    · funext j
      dsimp only [Expr.rename]
      congr 1; apply Fin.ext
      rw [ren_liftN_wkN_apply, Fin.val_natAdd, Fin.val_natAdd,
        ite_eq_right (show ¬ (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + j.val <
          M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) by omega)]
      omega
  rw [hab]
  refine kApplyBound_denotes ?_
  rw [Expr.wkN_var]
  have hltp := ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).isLt
  have hidx : M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
      (ι.auxCtors a c).ihArity ⟨r, hr'⟩ - 1 -
      ((ι.auxCtors a c).ihArity ⟨r, hr'⟩ + r +
        ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields - 1 -
          ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val)) =
      M + ι.nparams + ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val := by omega
  have hbv := KExpr.Denotes.bvar (E := E) (ℓ := ι.nlevels)
    (k := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
      (ι.auxCtors a c).ihArity ⟨r, hr'⟩)
    (idx := (ι.auxCtors a c).ihArity ⟨r, hr'⟩ + r +
      ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields - 1 -
        ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val)) (by omega)
  have hfin : (⟨M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
      (ι.auxCtors a c).ihArity ⟨r, hr'⟩ - 1 -
      ((ι.auxCtors a c).ihArity ⟨r, hr'⟩ + r +
        ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields - 1 -
          ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val)), by omega⟩ :
      Var (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
        (ι.auxCtors a c).ihArity ⟨r, hr'⟩)) =
    ⟨M + ι.nparams + ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val, by omega⟩ := Fin.ext hidx
  rw [hfin] at hbv
  exact hbv

private theorem auxCase_ih_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {kIa : KInductive}
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hkIa_den : KInductive.Denotes E ((E.get η).block.auxSorts a).head kIa
      (E.get ((E.get η).block.auxSorts a).head).block) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
    let kaux := kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)
    let hcs : kaux.sort < kIa.ctors.size := by
      rw [hkIa_den.ctorsSize, (hden.auxSorts a).sortEq]; exact ((E.get η).block.auxSorts a).sort.isLt
    let hcA : c.val < kIa.ctors[kaux.sort].size := by
      have h1 : kIa.ctors[kaux.sort] =
          kIa.ctors[((E.get η).block.auxSorts a).sort.val]'(hkIa_den.ctorsSize.symm ▸ ((E.get η).block.auxSorts a).sort.isLt) := by
        congr 1; exact (hden.auxSorts a).sortEq
      rw [h1, hkIa_den.ctorsRow ((E.get η).block.auxSorts a).sort, ((E.get η).block.auxSorts a).nctors_eq]
      exact c.isLt
    let kcA := kIa.ctors[kaux.sort][c.val]
    let kac := kaux.ctors[c.val]'((hden.auxSorts a).ctorsSize.symm ▸ c.isLt)
    KTele.Denotes E ι.nlevels
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
      (Array.ofFn fun r : Fin kac.ihFieldPos.size =>
        let arity := (kac.ihTele[r]?.map Array.size).getD 0
        let target := kac.ihTarget[r]?.getD (.inl 0)
        let fieldPos := kac.ihFieldPos[r]
        let tele := kTeleLift (kac.ihTele[r]?.getD #[]) r.val
        let idxs := (kac.ihIndices[r]?.getD #[]).map (·.lift arity r.val)
        let mIdx := arity + r.val + kcA.recursive.size + kcA.ordinary.size + kI.params.size +
          (kI.motiveCount - 1 - kI.motiveIdx target)
        let fIdx := arity + r.val + (kcA.ordinary.size + kcA.recursive.size - 1 - fieldPos)
        kPiTele tele (.app (kApps (.bvar mIdx) idxs) (kApplyBound (.bvar fIdx) arity)))
      (E.allIhTele η Level.param ps₀ ms₀ (.inr a) c) := by
  intro M ps₀ ms₀ kaux hcs hcA kcA kac
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  let c' : Fin (aux.containerSig.nctors aux.sort) := c.cast aux.nctors_eq.symm
  have hkcA_eq : kcA =
      (kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c'.val]'(
        (hkIa_den.ctorsRow aux.sort).symm ▸ c'.isLt) := by
    simp only [kcA, c', Fin.val_cast]; congr 2; exact hauxden.sortEq
  have hkcAden : KCtor.Denotes E aux.head kcA ((E.get aux.head).block.ctors aux.sort c') := by
    rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c'
  have hacden := hauxden.ctors c
  have harity_eq := aux.ctorArity_eq c
  have hnf : kcA.ordinary.size = (ι.auxCtors a c).ctorNfields := by
    rw [hkcAden.ordinarySize]; exact harity_eq.1
  have hnr : kcA.recursive.size = (ι.auxCtors a c).ctorNrecFields := by
    rw [hkcAden.recursiveSize]; exact harity_eq.2
  have hnih : kac.ihFieldPos.size = (ι.auxCtors a c).nIhs := hacden.ihFieldPosSize
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hM : kI.motiveCount = M := hden.motiveCount_eq
  refine ⟨by simp [hnih], fun r hr => ?_⟩
  have hr' : r < (ι.auxCtors a c).nIhs := by omega
  simp only [Array.getElem_ofFn]
  dsimp only [Env.allIhTele, AuxCtor.ihTypesTele]
  rw [Ctx.entry_ofTypes (f := ⟨r, hr'⟩)]
  have ht_lt : r < kac.ihTele.size := by rw [hacden.ihTeleSize]; exact hr'
  have htg_lt : r < kac.ihTarget.size := by rw [hacden.ihTargetSize]; exact hr'
  have hi_lt : r < kac.ihIndices.size := by rw [hacden.ihIndicesSize]; exact hr'
  have hfp_lt : r < kac.ihFieldPos.size := by omega
  have hgetT : kac.ihTele[(⟨r, hfp_lt⟩ : Fin kac.ihFieldPos.size)]? = some (kac.ihTele[r]'ht_lt) :=
    Array.getElem?_eq_getElem ht_lt
  have hgetTg : kac.ihTarget[(⟨r, hfp_lt⟩ : Fin kac.ihFieldPos.size)]? = some (kac.ihTarget[r]'htg_lt) :=
    Array.getElem?_eq_getElem htg_lt
  have hgetI : kac.ihIndices[(⟨r, hfp_lt⟩ : Fin kac.ihFieldPos.size)]? = some (kac.ihIndices[r]'hi_lt) :=
    Array.getElem?_eq_getElem hi_lt
  have hgetF : kac.ihFieldPos[(⟨r, hfp_lt⟩ : Fin kac.ihFieldPos.size)] = kac.ihFieldPos[r]'hfp_lt := rfl
  simp only [hgetT, hgetTg, hgetI, hgetF, Fin.val_mk, Option.map_some, Option.getD_some]
  have htele_den0 := hacden.ihTele ⟨r, hr'⟩
  have harity : (kac.ihTele[r]'ht_lt).size = (ι.auxCtors a c).ihArity ⟨r, hr'⟩ := by
    have hsz := htele_den0.size
    change (kac.ihTele[r]'ht_lt).size =
      ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity ⟨r, hr'⟩ -
        (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) at hsz
    omega
  have hfs : Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps₀) (ι.auxCtors a c).fieldOrdinary)
        (ι.auxCtors a c).fieldRecursive =
      fun v : Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
        (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
          Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) := by
    funext v
    cases v using Fin.addCases with
    | left u =>
      cases u using Fin.addCases with
      | left p => simp [AuxCtorSig.fieldParams, ps₀]
      | right f => simp [AuxCtorSig.fieldOrdinary]; apply Fin.ext; simp; omega
    | right rf =>
      simp [AuxCtorSig.fieldRecursive]; apply Fin.ext; simp; omega
  dsimp only [AuxCtor.ihType, AuxCtor.ihTypeWith,
    AuxCtor.instantiatedIhTele, AuxCtor.instantiatedIhIndices]
  rw [Ctx.pi_wkN, Ctx.instL_param, hfs]
  have htele_heq :
      Ctx.liftTele r (Ctx.wkLeft M (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η)) ≍
      Ctx.liftTele r
        (Ctx.substN (fun v : Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)))
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩) (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η)) := by
    have h1 := Ctx.substN_addLeftAt_wkN (m := M) (a := ι.nparams + (ι.auxCtors a c).ctorNfields)
      (b := (ι.auxCtors a c).ctorNrecFields) (d := 0) (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η)
    rw [Ctx.liftTele_zero] at h1
    have h2 :
        Ctx.substN (fun v : Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + (ι.nparams + (ι.auxCtors a c).ctorNfields) + (ι.auxCtors a c).ctorNrecFields + 0)))
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩) (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η) ≍
        Ctx.substN (fun v : Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)))
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩) (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η) :=
      congr(Ctx.substN (n := $(by omega))
        $(Function.hfunext rfl fun v₁ v₂ hv => by cases eq_of_heq hv; exact expr_var_heq (by omega) rfl)
        _ _)
    exact congr(Ctx.liftTele (a := $(by omega)) r $(h1.trans h2))
  have htele_den : KTele.Denotes E ι.nlevels
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r)
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
        (ι.auxCtors a c).ihArity ⟨r, hr'⟩)
      (kTeleLift (kac.ihTele[r]'ht_lt) r)
      (Ctx.liftTele r
        (Ctx.substN (fun v : Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
          (Expr.var ⟨M + v.val, by have := v.isLt; omega⟩ :
            Expr ζ ι.nlevels (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)))
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩) (((aux.ctors c).ihTele ⟨r, hr'⟩).instSelf η))) :=
    ((htele_den0.wkLeft M).lift (d := r)).heqCast (by omega) (by omega) htele_heq
  refine kPiTele_denotes htele_den ?_
  dsimp only [Inductive.motiveResult, Expr.rename]
  rw [Expr.rename_apps]
  refine .app ?_ ?_
  · refine kApps_denotes ?_ ((Array.size_map ..).trans (hacden.ihIndicesRow ⟨r, hr'⟩)) (fun i => ?_)
    · dsimp only [ms₀]
      rw [Expr.wkN_var, Expr.wkN_var, Expr.wkN_var]
      dsimp only [Expr.rename]
      have hltM : ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩) < M :=
        ι.motiveIdx_lt ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩)
      have hrenVal : ((Ren.wkN (n := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) r).liftN
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩)
          ⟨ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩), by omega⟩).val =
          ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩) := by
        rw [ren_liftN_wkN_apply]; simp [show ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩) <
          M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields by omega]
      have hmEq : kI.motiveIdx (kac.ihTarget[r]'htg_lt) =
          ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩) := by
        rw [hacden.ihTarget ⟨r, hr'⟩, hden.motiveIdx_eq]
      have hfin : ((Ren.wkN (n := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) r).liftN
          ((ι.auxCtors a c).ihArity ⟨r, hr'⟩)
          ⟨ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩), by omega⟩) =
          ⟨M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + r +
            (ι.auxCtors a c).ihArity ⟨r, hr'⟩ - 1 -
            ((ι.auxCtors a c).ihArity ⟨r, hr'⟩ + r + (ι.auxCtors a c).ctorNrecFields +
              (ι.auxCtors a c).ctorNfields + ι.nparams +
              (M - 1 - ι.motiveIdx ((ι.auxCtors a c).ihTarget ⟨r, hr'⟩))), by omega⟩ :=
        Fin.ext (by rw [hrenVal]; dsimp only; omega)
      rw [hfin, harity, hnr, hnf, hnp, hM, hmEq]
      exact .bvar (by omega)
    · simp only [Array.getElem_map]
      dsimp only [AuxCtor.instantiatedIhIndices]
      rw [Expr.instL_param, harity]
      have h0 := KExpr.lift_denotes (c := (ι.auxCtors a c).ihArity ⟨r, hr'⟩) (d := 0 + r)
        ((hacden.ihIndices ⟨r, hr'⟩ i).wkLeftAt (m := M))
      have hheq := subst_addLeft_wkN_rename (m := M)
        (a := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (d := 0) (r := r) (c := (ι.auxCtors a c).ihArity ⟨r, hr'⟩)
        (A := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (by omega) (((aux.ctors c).ihIndices ⟨r, hr'⟩ i).instSelf η)
      rw [Nat.zero_add] at h0 hheq
      exact h0.heqCast (by omega) hheq
  · have hfpos : kac.ihFieldPos[r] = ((ι.auxCtors a c).ihFieldPos ⟨r, hr'⟩).val :=
      hacden.ihFieldPos ⟨r, hr'⟩
    rw [harity, hnf, hnr, hfpos]
    exact auxCase_ih_applyBound_denotes hr'

private theorem auxCase_ret_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {kIa : KInductive}
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hkIa_den : KInductive.Denotes E ((E.get η).block.auxSorts a).head kIa
      (E.get ((E.get η).block.auxSorts a).head).block) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
    let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
      fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
    let kaux := kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)
    let hcs : kaux.sort < kIa.ctors.size := by
      rw [hkIa_den.ctorsSize, (hden.auxSorts a).sortEq]; exact ((E.get η).block.auxSorts a).sort.isLt
    let hcA : c.val < kIa.ctors[kaux.sort].size := by
      have h1 : kIa.ctors[kaux.sort] =
          kIa.ctors[((E.get η).block.auxSorts a).sort.val]'(hkIa_den.ctorsSize.symm ▸ ((E.get η).block.auxSorts a).sort.isLt) := by
        congr 1; exact (hden.auxSorts a).sortEq
      rw [h1, hkIa_den.ctorsRow ((E.get η).block.auxSorts a).sort, ((E.get η).block.auxSorts a).nctors_eq]
      exact c.isLt
    let kcA := kIa.ctors[kaux.sort][c.val]
    let kac := kaux.ctors[c.val]'((hden.auxSorts a).ctorsSize.symm ▸ c.isLt)
    KExpr.Denotes E ι.nlevels
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
      (.app (kApps (.bvar (kac.ihFieldPos.size + kcA.recursive.size + kcA.ordinary.size + kI.params.size +
          (kI.motiveCount - 1 - kI.motiveIdx (.inr a.val))))
          (kcA.targetIndices.map fun ti =>
            (ti.instSubst kaux.levels kaux.params kcA.ordinary.size).lift 0
              (kcA.recursive.size + kac.ihFieldPos.size)))
        (.ctor kaux.containerPos kaux.sort c.val kaux.levels
          (kaux.params.map (·.lift 0 (kcA.ordinary.size + kcA.recursive.size + kac.ihFieldPos.size)))
          (kBlockVars (kcA.recursive.size + kac.ihFieldPos.size) kcA.ordinary.size)
          (kBlockVars kac.ihFieldPos.size kcA.recursive.size)))
      (E.allCaseType η Level.param ps₀ ms₀ (.inr a) c) := by
  intro M ps₀ ms₀ kaux hcs hcA kcA kac
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  let c' : Fin (aux.containerSig.nctors aux.sort) := c.cast aux.nctors_eq.symm
  have hsort_eq : (⟨kaux.sort, by rw [hauxden.sortEq]; exact aux.sort.isLt⟩ :
      Fin aux.containerSig.nsorts) = aux.sort := Fin.ext hauxden.sortEq
  have hkcA_eq : kcA =
      (kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c'.val]'(
        (hkIa_den.ctorsRow aux.sort).symm ▸ c'.isLt) := by
    simp only [kcA, c', Fin.val_cast]; congr 2; exact hauxden.sortEq
  have hkcAden : KCtor.Denotes E aux.head kcA ((E.get aux.head).block.ctors aux.sort c') := by
    rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c'
  have hacden := hauxden.ctors c
  have harity_eq := aux.ctorArity_eq c
  have hnf : kcA.ordinary.size = (ι.auxCtors a c).ctorNfields := by
    rw [hkcAden.ordinarySize]; exact harity_eq.1
  have hnr : kcA.recursive.size = (ι.auxCtors a c).ctorNrecFields := by
    rw [hkcAden.recursiveSize]; exact harity_eq.2
  have hnih : kac.ihFieldPos.size = (ι.auxCtors a c).nIhs := hacden.ihFieldPosSize
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hM : kI.motiveCount = M := hden.motiveCount_eq
  choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
  have hauxLs_eq : (E.get η).block.auxLevels a Level.param = fun j => ⟦rlsAux j⟧ := by
    funext j; simp [Inductive.auxLevels, hrlAuxEq j]
  dsimp only [Env.allCaseType, Inductive.motiveResult]
  refine .app ?_ ?_
  · refine kApps_denotes ?_ (by simp [hkcAden.targetSize, aux.nindices_eq]) (fun i => ?_)
    · simp only [ms₀, Expr.wkN_var]
      have hmEq : kI.motiveIdx (.inr a.val) = ι.motiveIdx (.inr a) := hden.motiveIdx_eq (.inr a)
      have hltM := ι.motiveIdx_lt (.inr a)
      have hidx : M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs - 1 -
          ((ι.auxCtors a c).nIhs + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ctorNfields + ι.nparams +
            (M - 1 - ι.motiveIdx (.inr a))) = ι.motiveIdx (.inr a) := by omega
      have hbv := KExpr.Denotes.bvar (E := E) (ℓ := ι.nlevels)
        (k := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
        (idx := (ι.auxCtors a c).nIhs + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ctorNfields + ι.nparams +
          (M - 1 - ι.motiveIdx (.inr a))) (by omega)
      simpa [hnih, hnr, hnf, hnp, hM, hmEq, hidx] using hbv
    · simp only [Array.getElem_map, Env.allTargetIndex, Ctor.targetIndex]
      let tiExpr : Expr ζ aux.containerSig.nlevels
          (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c').nfields) :=
        ((E.get aux.head).block.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)
      have hinst := KExpr.instSubst_denotes hauxden.levelsSize hrlsAux hauxden.paramsSize
        hauxden.params (c := (aux.containerSig.ctors aux.sort c').nfields)
        (hkcAden.targetIndices (i.cast aux.nindices_eq.symm))
      have hwk := KExpr.Denotes.wkN_two (d₁ := (ι.auxCtors a c).ctorNrecFields)
        (d₂ := (ι.auxCtors a c).nIhs)
        (hinst.wkLeftAt (m := M) (a := ι.nparams) (k := (aux.containerSig.ctors aux.sort c').nfields))
      have hnfEq : (aux.containerSig.ctors aux.sort c').nfields = (ι.auxCtors a c).ctorNfields :=
        harity_eq.1
      have heq_ti :
          (((Expr.subst (Subst.liftN (fun q => (aux.params q).instSelf η)
                (aux.containerSig.ctors aux.sort c').nfields)
              (tiExpr{fun j => (⟦rlsAux j⟧ : Level ι.nlevels)})).rename
            (addLeftRen M ι.nparams (aux.containerSig.ctors aux.sort c').nfields)).wkN
              (ι.auxCtors a c).ctorNrecFields).wkN (ι.auxCtors a c).nIhs ≍
          Expr.subst
            (Fin.append ((E.get η).block.auxParams η a Level.param ((ι.auxCtors a c).caseParams ps₀))
              (fun f => (ι.auxCtors a c).caseOrdinary (f.cast harity_eq.1)))
            (tiExpr{(E.get η).block.auxLevels a Level.param}) := by
        rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename,
          Expr.subst_rename, hauxLs_eq]
        have hcast : M + ι.nparams + (aux.containerSig.ctors aux.sort c').nfields +
            (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs =
            M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).nIhs := by omega
        have hfn :
            Subst.rename
              ((Ren.wkN (ι.auxCtors a c).nIhs).comp
                ((Ren.wkN (ι.auxCtors a c).ctorNrecFields).comp
                  (addLeftRen M ι.nparams (aux.containerSig.ctors aux.sort c').nfields)))
              (Subst.liftN (fun q => (aux.params q).instSelf η)
                (aux.containerSig.ctors aux.sort c').nfields) ≍
            Fin.append ((E.get η).block.auxParams η a Level.param ((ι.auxCtors a c).caseParams ps₀))
              (fun f => (ι.auxCtors a c).caseOrdinary (f.cast harity_eq.1)) :=
          Function.hfunext rfl fun v₁ v₂ hv => by
            cases eq_of_heq hv
            cases v₁ using Fin.addCases with
            | left q =>
              have hrhs : Fin.append ((E.get η).block.auxParams η a Level.param ((ι.auxCtors a c).caseParams ps₀))
                  (fun f => (ι.auxCtors a c).caseOrdinary (f.cast harity_eq.1))
                  (Fin.castAdd (aux.containerSig.ctors aux.sort c').nfields q) =
                  ((aux.params q).instSelf η).subst ((ι.auxCtors a c).caseParams ps₀) := by
                rw [Fin.append, Fin.addCases_left]
                simp only [Inductive.auxParams, Expr.instL_param]; rfl
              rw [hrhs]
              simp only [Subst.rename, Fin.val_castAdd, subst_liftN_apply_bd, q.isLt, ↓reduceDIte]
              rw [Expr.wkN_eq_rename, Expr.rename_rename, ← Expr.subst_vars]
              have hfn2 :
                  (fun p : Var ι.nparams =>
                    (Expr.var (((Ren.wkN (ι.auxCtors a c).nIhs).comp
                      ((Ren.wkN (ι.auxCtors a c).ctorNrecFields).comp
                        (addLeftRen M ι.nparams (aux.containerSig.ctors aux.sort c').nfields)))
                      (Ren.wkN (aux.containerSig.ctors aux.sort c').nfields p)) :
                      Expr ζ ι.nlevels (M + ι.nparams + (aux.containerSig.ctors aux.sort c').nfields +
                        (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs))) ≍
                  (ι.auxCtors a c).caseParams ps₀ :=
                Function.hfunext rfl fun p₁ p₂ hp => by
                  cases eq_of_heq hp
                  simp only [Ren.comp, Ren.wkN, addLeftRen, AuxCtorSig.caseParams, AuxCtorSig.fieldParams, ps₀, Expr.wkN_var]
                  exact expr_var_heq hcast (by simp)
              exact congr(Expr.subst (n := $hcast) $hfn2 $rfl)
            | right f =>
              have hrhs : Fin.append ((E.get η).block.auxParams η a Level.param ((ι.auxCtors a c).caseParams ps₀))
                  (fun f => (ι.auxCtors a c).caseOrdinary (f.cast harity_eq.1))
                  (Fin.natAdd aux.containerSig.nparams f) =
                  (ι.auxCtors a c).caseOrdinary (f.cast harity_eq.1) := by
                rw [Fin.append, Fin.addCases_right]
              rw [hrhs]
              dsimp only [Subst.rename, AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]
              rw [subst_liftN_apply_bd,
                dite_eq_right (by rw [Fin.val_natAdd]; omega)]
              dsimp only [Expr.rename, Ren.comp, Ren.wkN, addLeftRen]
              rw [Expr.wkN_var, Expr.wkN_var]
              exact expr_var_heq hcast (by simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]; omega)
        exact congr(Expr.subst (n := $hcast) $hfn $rfl)
      rw [hkcAden.ordinarySize, hnr, hnih]
      exact hwk.heqCast (by omega) heq_ti
  · unfold Inductive.auxCtorTerm
    have hsortVal : kaux.sort = aux.sort.val := hauxden.sortEq
    have hctorEq :
        KExpr.ctor kaux.containerPos kaux.sort c.val kaux.levels
          (kaux.params.map (·.lift 0 (kcA.ordinary.size + kcA.recursive.size + kac.ihFieldPos.size)))
          (kBlockVars (kcA.recursive.size + kac.ihFieldPos.size) kcA.ordinary.size)
          (kBlockVars kac.ihFieldPos.size kcA.recursive.size) =
        KExpr.ctor kaux.containerPos aux.sort.val c'.val kaux.levels
          (kaux.params.map (·.lift 0 (kcA.ordinary.size + kcA.recursive.size + kac.ihFieldPos.size)))
          (kBlockVars (kcA.recursive.size + kac.ihFieldPos.size) kcA.ordinary.size)
          (kBlockVars kac.ihFieldPos.size kcA.recursive.size) := by
      simp only [hsortVal, c', Fin.val_cast]
    rw [hctorEq, hauxLs_eq]
    refine .ctor aux.sort.isLt c'.isLt hauxden.containerLookup hauxden.levelsSize hrlsAux
      ((Array.size_map ..).trans hauxden.paramsSize)
      (fun q => by
        simp only [Array.getElem_map]
        have hwk := KExpr.Denotes.wkN_three (d₁ := (ι.auxCtors a c).ctorNfields)
          (d₂ := (ι.auxCtors a c).ctorNrecFields) (d₃ := (ι.auxCtors a c).nIhs)
          ((hauxden.params q).wkLeftAt (m := M) (a := ι.nparams) (k := 0))
        have heqp : (E.get η).block.auxParams η a Level.param ((ι.auxCtors a c).caseParams ps₀) q =
            ((((aux.params q).instSelf η).rename (addLeftRen M ι.nparams 0)).wkN (ι.auxCtors a c).ctorNfields
              |>.wkN (ι.auxCtors a c).ctorNrecFields).wkN (ι.auxCtors a c).nIhs := by
          simp only [Inductive.auxParams, Expr.instL_param]
          rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
            Expr.rename_rename, Expr.rename_rename, Expr.rename_rename, ← Expr.subst_vars]
          congr 1; funext p
          simp [AuxCtorSig.caseParams, AuxCtorSig.fieldParams, ps₀, Ren.comp, Ren.wkN, addLeftRen]
        rw [heqp, hnf, hnr, hnih]
        exact hwk)
      (by simp only [kBlockVars, Array.size_ofFn, hnf]; exact harity_eq.1.symm)
      (fun f => by
        simp only [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary, Expr.wkN_var]
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
          (base := (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
          (count := (ι.auxCtors a c).ctorNfields)
          (by omega) (f.cast harity_eq.1)
        have hidx : M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs -
            ((ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs) - (ι.auxCtors a c).ctorNfields + f.val =
            M + ι.nparams + f.val := by omega
        simpa [hnf, hnr, hnih, hidx] using h)
      (by simp only [kBlockVars, Array.size_ofFn, hnr]; exact harity_eq.2.symm)
      (fun r => by
        simp only [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive, Expr.wkN_var]
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs)
          (base := (ι.auxCtors a c).nIhs) (count := (ι.auxCtors a c).ctorNrecFields)
          (by omega) (r.cast harity_eq.2)
        have hidx : M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs -
            (ι.auxCtors a c).nIhs - (ι.auxCtors a c).ctorNrecFields + r.val =
            M + ι.nparams + (ι.auxCtors a c).ctorNfields + r.val := by omega
        simpa [hnr, hnih, hidx] using h)

private theorem auxCase_field_denotes {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI kIa : KInductive}
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hkIa_den : KInductive.Denotes E ((E.get η).block.auxSorts a).head kIa
      (E.get ((E.get η).block.auxSorts a).head).block) :
    let M := ι.motiveCount
    let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
    let ha : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
    let hcs : (kI.auxSorts[a.val]).sort < kIa.ctors.size := by
      rw [hkIa_den.ctorsSize, (hden.auxSorts a).sortEq]; exact ((E.get η).block.auxSorts a).sort.isLt
    let hcA_lt : c.val < kIa.ctors[(kI.auxSorts[a.val]).sort].size := by
      have h1 : kIa.ctors[(kI.auxSorts[a.val]).sort] =
          kIa.ctors[((E.get η).block.auxSorts a).sort.val]'(hkIa_den.ctorsSize.symm ▸ ((E.get η).block.auxSorts a).sort.isLt) := by
        congr 1; exact (hden.auxSorts a).sortEq
      rw [h1, hkIa_den.ctorsRow ((E.get η).block.auxSorts a).sort, ((E.get η).block.auxSorts a).nctors_eq]; exact c.isLt
    KTele.Denotes E ι.nlevels (M + ι.nparams)
      (M + ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      ((Array.ofFn fun f : Fin (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size =>
          ((kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary[f]).type.instSubst
            (kI.auxSorts[a.val]).levels (kI.auxSorts[a.val]).params f.val) ++
        Array.ofFn fun r : Fin (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive.size =>
          ((kRecFieldTypeExpr (kI.auxSorts[a.val]).containerPos kIa
            (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size
            (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive[r]).instSubst
              (kI.auxSorts[a.val]).levels (kI.auxSorts[a.val]).params
              (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size).lift 0 r.val)
      (E.allFieldTele η Level.param ps₀ (.inr a) c) := by
  intro M ps₀ ha hcs hcA_lt
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  let c' : Fin (aux.containerSig.nctors aux.sort) := c.cast aux.nctors_eq.symm
  have hkcA_eq : kIa.ctors[(kI.auxSorts[a.val]).sort][c.val] =
      (kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c'.val]'(
        (hkIa_den.ctorsRow aux.sort).symm ▸ c'.isLt) := by
    simp only [c', Fin.val_cast]; congr 2; exact hauxden.sortEq
  have hkcAden : KCtor.Denotes E aux.head (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val])
      ((E.get aux.head).block.ctors aux.sort c') := by
    rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c'
  have harity_eq := aux.ctorArity_eq c
  choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
  have hauxLs_eq : (E.get η).block.auxLevels a Level.param = fun j => ⟦rlsAux j⟧ := by
    funext j; simp [Inductive.auxLevels, hrlAuxEq j]
  have hauxPs_eq : (E.get η).block.auxParams η a Level.param ps₀ =
      fun q => ((aux.params q).instSelf η).rename (addLeftRen M ι.nparams 0) := by
    funext q
    simp only [Inductive.auxParams, Expr.instL_param]
    exact subst_addLeft_liftN (m := M) (a := ι.nparams) (c := 0) ((aux.params q).instSelf η)
  have hord : KTele.Denotes E ι.nlevels (M + ι.nparams)
      (M + ι.nparams + (aux.containerSig.ctors aux.sort c').nfields)
      (Array.ofFn fun f : Fin (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size =>
        ((kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary[f]).type.instSubst
          (kI.auxSorts[a.val]).levels (kI.auxSorts[a.val]).params f.val)
      (((E.get aux.head).block.ctors aux.sort c').ordinaryFieldTele aux.head
        ((E.get η).block.auxLevels a Level.param) ((E.get η).block.auxParams η a Level.param ps₀)) := by
    refine ⟨by simp [hkcAden.ordinarySize], fun j hj => ?_⟩
    have hj' : j < (aux.containerSig.ctors aux.sort c').nfields := by omega
    simp only [Array.getElem_ofFn, Ctor.ordinaryFieldTele,
      Ctor.ordinaryFieldTeleAux_entry (f := ⟨j, hj'⟩), hauxLs_eq, hauxPs_eq]
    have hinst := KExpr.instSubst_denotes hauxden.levelsSize hrlsAux hauxden.paramsSize
      hauxden.params (c := j) (hkcAden.ordinary ⟨j, hj'⟩).type
    have hwk := hinst.wkLeftAt (m := M)
    rw [Expr.rename_subst_liftN_addLeft] at hwk
    exact hwk
  have hrec : KTele.Denotes E ι.nlevels
      (M + ι.nparams + (aux.containerSig.ctors aux.sort c').nfields)
      (M + ι.nparams + (aux.containerSig.ctors aux.sort c').nfields +
        (aux.containerSig.ctors aux.sort c').nrecFields)
      (Array.ofFn fun r : Fin (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive.size =>
        ((kRecFieldTypeExpr (kI.auxSorts[a.val]).containerPos kIa
          (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size
          (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive[r]).instSubst
            (kI.auxSorts[a.val]).levels (kI.auxSorts[a.val]).params
            (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size).lift 0 r.val)
      (((E.get aux.head).block.ctors aux.sort c').recursiveFieldTeleAux (E.get aux.head).block aux.head
        ((E.get η).block.auxLevels a Level.param)
        (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
        (Expr.boundVars (M + ι.nparams) (aux.containerSig.ctors aux.sort c').nfields 0)
        (aux.containerSig.ctors aux.sort c').nrecFields le_rfl) := by
    refine ⟨by simp [hkcAden.recursiveSize], fun r hr => ?_⟩
    have hr' : r < (aux.containerSig.ctors aux.sort c').nrecFields := by omega
    have hr'' : r < (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive.size := by
      rw [hkcAden.recursiveSize]; exact hr'
    simp only [Array.getElem_ofFn]
    dsimp only [Ctor.recursiveFieldTeleAux]
    rw [Ctx.entry_ofTypes (f := ⟨r, hr'⟩)]
    obtain ⟨(rfe' : Expr ζ aux.containerSig.nlevels
        (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c').nfields)), hrfeDen, hrfeEq⟩ :=
      kRecFieldTypeExpr_spec hauxden.containerLookup hkIa_den (s := aux.sort) (c := c') ⟨r, hr'⟩
        ((E.get η).block.auxLevels a Level.param)
        (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
        (Expr.boundVars (M + ι.nparams) (aux.containerSig.ctors aux.sort c').nfields 0)
    have hrfeDen' : KExpr.Denotes E aux.containerSig.nlevels
        (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c').nfields)
        (kRecFieldTypeExpr (kI.auxSorts[a.val]).containerPos kIa
          (kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).ordinary.size
          ((kIa.ctors[(kI.auxSorts[a.val]).sort][c.val]).recursive[r]'hr'')) rfe' := by
      rw [hkcAden.ordinarySize]
      simpa [hkcA_eq] using hrfeDen
    have hinst := KExpr.instSubst_denotes hauxden.levelsSize hrlsAux hauxden.paramsSize
      hauxden.params (c := (aux.containerSig.ctors aux.sort c').nfields) hrfeDen'
    have hwk := KExpr.lift0_denotes (d := r)
      (hinst.wkLeftAt (m := M) (a := ι.nparams) (k := (aux.containerSig.ctors aux.sort c').nfields))
    have heq_rec : ((((E.get aux.head).block.ctors aux.sort c').recursive ⟨r, hr'⟩).instantiatedType
        (E.get aux.head).block aux.head ((E.get η).block.auxLevels a Level.param)
        (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
        (Fin.append (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
          (Expr.boundVars (M + ι.nparams) (aux.containerSig.ctors aux.sort c').nfields 0))) =
        (Expr.subst
          (Subst.liftN (fun q => (aux.params q).instSelf η)
            (aux.containerSig.ctors aux.sort c').nfields)
          (rfe'{fun j => (⟦rlsAux j⟧ : Level ι.nlevels)})).rename
          (addLeftRen M ι.nparams (aux.containerSig.ctors aux.sort c').nfields) := by
      change ((E.get aux.head).block.ctors aux.sort c').recursiveFieldExpr
        (E.get aux.head).block aux.head ((E.get η).block.auxLevels a Level.param)
        (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
        (Expr.boundVars (M + ι.nparams) (aux.containerSig.ctors aux.sort c').nfields 0) ⟨r, hr'⟩ = _
      rw [← hrfeEq, Expr.rename_subst_liftN_addLeft, hauxLs_eq]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q =>
        rw [Fin.append_left, subst_liftN_apply_bd, dite_eq_left (by rw [Fin.val_castAdd]; exact q.isLt)]
        rw [hauxPs_eq]; rfl
      | right f =>
        rw [Fin.append_right, subst_liftN_apply_bd,
          dite_eq_right (by rw [Fin.val_natAdd]; omega)]
        dsimp only [Expr.boundVars]
        congr 1; apply Fin.ext; simp
    change KExpr.Denotes E ι.nlevels _ _
      (((((E.get aux.head).block.ctors aux.sort c').recursive ⟨r, hr'⟩).instantiatedType
        (E.get aux.head).block aux.head ((E.get η).block.auxLevels a Level.param)
        (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
        (Fin.append (fun p => ((E.get η).block.auxParams η a Level.param ps₀ p).wkN
          (aux.containerSig.ctors aux.sort c').nfields)
          (Expr.boundVars (M + ι.nparams) (aux.containerSig.ctors aux.sort c').nfields 0))).wkN r)
    rw [heq_rec]
    exact (congrArg (fun x => KExpr.Denotes E ι.nlevels _
      (KExpr.lift 0 r (KExpr.instSubst (kI.auxSorts[a.val]).levels (kI.auxSorts[a.val]).params x _)) _)
      hkcAden.ordinarySize).mpr hwk
  exact (hord.append hrec).castEnd (by rw [harity_eq.1, harity_eq.2])

/-- Specification of `kAuxCaseFnTypeExpr`: denotes `E.allCaseFnType` on `(.inr a, c)`. -/
theorem kAuxCaseFnTypeExpr_spec {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ n pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hE : KEnv.Denotes kE E)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n) :
    let M := ι.motiveCount
    ∃ e' : Expr ζ ι.nlevels (M + ι.nparams),
      KExpr.Denotes E ι.nlevels (M + ι.nparams)
        (kAuxCaseFnTypeExpr kE pos a.val c.val kI) e' ∧
      e'{ls}.subst (Fin.append (flattenMotives ms) ps) =
        E.allCaseFnType η ls ps ms (.inr a) c := by
  intro M
  let ps₀ : Fin ι.nparams → Expr ζ ι.nlevels (M + ι.nparams) := fun p => .var ⟨M + p.val, by omega⟩
  let ms₀ : ι.SortIdx → Expr ζ ι.nlevels (M + ι.nparams) :=
    fun t => .var ⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩
  let e' : Expr ζ ι.nlevels (M + ι.nparams) :=
    E.allCaseFnType η Level.param ps₀ ms₀ (.inr a) c
  refine ⟨e', ?_, ?_⟩
  · have ha : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
    have hauxden := hden.auxSorts a
    let aux := (E.get η).block.auxSorts a
    obtain ⟨kIa, hkIa_eq, hkIa_den⟩ := hE.getInd_of_lookup hauxden.containerLookup
    have hcs : (kI.auxSorts[a.val]).sort < kIa.ctors.size := by
      rw [hkIa_den.ctorsSize, hauxden.sortEq]; exact aux.sort.isLt
    have hcA_lt : c.val < kIa.ctors[(kI.auxSorts[a.val]).sort].size := by
      have h1 : kIa.ctors[(kI.auxSorts[a.val]).sort] =
          kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt) := by
        congr 1; exact hauxden.sortEq
      rw [h1, hkIa_den.ctorsRow aux.sort, aux.nctors_eq]; exact c.isLt
    have hcAux_lt : c.val < (kI.auxSorts[a.val]).ctors.size := by rw [hauxden.ctorsSize]; exact c.isLt
    unfold kAuxCaseFnTypeExpr
    simp only [ha, ↓reduceDIte, hkIa_eq, hcs, hcA_lt, hcAux_lt, and_self]
    have he'_eq : e' =
        (E.allFieldTele η Level.param ps₀ (.inr a) c).pi
          ((E.allIhTele η Level.param ps₀ ms₀ (.inr a) c).pi
            (E.allCaseType η Level.param ps₀ ms₀ (.inr a) c)) := by
      dsimp only [e', Env.allCaseFnType, Env.allCaseTele, Ctx.pi]
      rw [Tele.foldr_append]
    rw [he'_eq, ← kPiTele_append]
    exact kPiTele_denotes (auxCase_field_denotes hden a c hkIa_den) (kPiTele_denotes
      (auxCase_ih_denotes hden a c hkIa_den)
      (auxCase_ret_denotes hden a c hkIa_den))
  · dsimp only [e']
    rw [Env.allCaseFnType_instL, Env.allCaseFnType_subst]
    congr 1
    · funext p
      dsimp only [ps₀, InstLevel.inst_tuple]; rw [Expr.inst_var]; dsimp only [Expr.subst]
      have hfin : (⟨M + p.val, by omega⟩ : Fin (M + ι.nparams)) = Fin.natAdd M p := Fin.ext rfl
      rw [hfin, Fin.append_right]
    · funext t
      change ((ms₀ t){ls}).subst (Fin.append (flattenMotives ms) ps) = ms t
      dsimp only [ms₀]; rw [Expr.inst_var]; dsimp only [Expr.subst]
      have hfin : (⟨ι.motiveIdx t, by have := ι.motiveIdx_lt t; omega⟩ : Fin (M + ι.nparams)) =
          Fin.castAdd ι.nparams ⟨ι.motiveIdx t, ι.motiveIdx_lt t⟩ := Fin.ext rfl
      rw [hfin, Fin.append_left, flattenMotives_motiveIdx]

end Metalean.Checker.Value
