/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Mathlib.Data.Fintype.Shrink
public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.SetSemantics.Soundness.NoRec
import Metalean.SetSemantics.Environment.Telescope
import Metalean.SetTheory.ZFC.Aczel.Universe
import Metalean.SetTheory.ZFC.FixedPoint
import Metalean.SetTheory.ZFC.SmallSupport
public import Metalean.Typing.Inductive
import Metalean.Typing.Map

/-!
# Set-theoretic consistency model for nested inductive blocks

Constructs the positive-level per-slice fixed-point model (for ground valuations with
`I.level{ls}.eval ![] ≥ 1`) of a genuinely nested inductive block `I` (`ι.nnested ≠ 0`) certified
by `I.NestedSupported₀ E₀` (assembled with `NestedZero` into `Env.Model (E₀.snoc (.inductive I))`
in `NestedModel`), using:
- parameter-independent constructor packing (`entryValue (tagOf s c) (packFin vfds (tuple vrecFds))`)
- direct well-founded rank induction for monotonicity of container fibres
- a single `WType`-bounded universe set `W ∈ U_ level`
- Knaster-Tarski least fixed point `P := lfp (prod (U_ ambient) W) Φ`
- well-founded recursion on `ZFSet.rank` for the mutual primary/auxiliary recursor.
-/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-! ## General helper lemmas -/

theorem packFin_cast {k₁ k₂ : Nat} (h : k₁ = k₂) (v : Slots.{u} k₁) (tail : ZFSet.{u}) :
    packFin (fun f : Fin k₂ => v (f.cast h.symm)) tail = packFin v tail := by
  subst h; rfl

theorem tuple_cast {k₁ k₂ : Nat} (h : k₁ = k₂) (v : Fin k₁ → ZFSet.{u}) :
    tuple (fun f : Fin k₂ => v (f.cast h.symm)) = tuple v := by
  subst h; rfl

/-- Guard a set so it always lies in `U_ level`. -/
noncomputable def guardU (level : Nat) (A : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in if A ∈ U_ level then A else ∅

theorem guardU_mem_type (level : Nat) (A : ZFSet.{u}) : guardU level A ∈ U_ level := by
  classical
  unfold guardU
  split
  · assumption
  · exact empty_mem_type

theorem guardU_eq_of_mem {level : Nat} {A : ZFSet.{u}} (h : A ∈ U_ level) :
    guardU level A = A := by
  classical
  exact ite_eq_left h

theorem levelOK_mem_type {u₀ l level : Nat}
    (hpos : l ≠ 0) (hle : l ≤ level + 1) (hok : Nat.imax u₀ l ≤ l)
    {A : ZFSet.{u}} (hA : A ∈ S_ u₀) : A ∈ U_ level :=
  mem_type_of_mem_sort (Nat.le_trans (Nat.le_of_imax_le hok hpos) hle) hA

theorem Ctx.proj_instL {ζ : Sigs} {ℓ ℓ' a k : Nat} (ls : Param ℓ → Level ℓ')
    (f : Fin k) (Δ : Ctx ζ ℓ a (a + k)) :
    (Δ.proj f){ls} = (Δ{ls}).proj f := by
  rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry, Ctx.entry_instL]

theorem Ctx.proj_substN {ζ : Sigs} {ℓ a b k : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + k)) (f : Fin k) :
    (Δ.substN σ k).proj f = (Δ.proj f).subst (Subst.liftN σ f.val) := by
  induction f using Fin.lastInduction with
  | last k =>
    cases Δ with
    | snoc Δ t => simp [Ctx.substN]
  | cast f ih =>
    cases Δ with
    | snoc Δ t => simpa [Ctx.substN] using ih Δ

theorem SemCtx.append_iff {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {a k : Nat}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)}
    {γ : Slots.{u} a} {δ : Slots.{u} k} :
    ε[![]] ⊨ Fin.append γ δ : (Γ ++ Δ) ↔
      (ε[![]] ⊨ γ : Γ) ∧
      ∀ f : Fin k, δ f ∈ ε[Fin.append γ (fun g : Fin f.val => δ (g.castLE f.isLt.le))]⟦Δ.proj f⟧ := by
  have hcast {p : Nat} (hp : p < a) :
      (Fin.append γ δ ∘ fun v : Fin p => v.castLE (by omega)) =
      (γ ∘ fun v : Fin p => v.castLE hp.le) := by
    funext v
    change Fin.append γ δ ((v.castLE hp.le).castAdd k) = γ (v.castLE hp.le)
    rw [Fin.append_left]
  have hcastR (f : Fin k) :
      (Fin.append γ δ ∘ fun v : Fin (a + f.val) => v.castLE (by omega)) =
      Fin.append γ (fun g : Fin f.val => δ (g.castLE f.isLt.le)) := by
    funext v
    cases v using Fin.addCases with
    | left p =>
      change Fin.append γ δ (p.castAdd k) = _
      rw [Fin.append_left, Fin.append_left]
    | right g =>
      have h : ((Fin.natAdd a g).castLE (by omega) : Fin (a + k)) = Fin.natAdd a (g.castLE f.isLt.le) := by
        ext; simp
      change Fin.append γ δ ((Fin.natAdd a g).castLE (by omega)) = _
      rw [h, Fin.append_right, Fin.append_right]
  constructor
  · intro h
    refine ⟨fun p => ?_, fun f => ?_⟩
    · have hp := h (p.castAdd k)
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.castAdd k) p.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt (by omega),
        Expr.denote_rename, hcast p.isLt] at hp
      rw [Ctx.get_eq_entry_rename Γ p p.val p.isLt rfl, Expr.denote_rename]
      simpa only [Fin.append_left] using hp
    · have hf := h (Fin.natAdd a f)
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (Fin.natAdd a f) (a + f.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        ← Ctx.proj_eq_entry, Expr.denote_rename, hcastR f] at hf
      simpa only [Fin.append_right] using hf
  · rintro ⟨hΓ, hΔ⟩ v
    cases v using Fin.addCases with
    | left p =>
      have hp := hΓ p
      rw [Ctx.get_eq_entry_rename Γ p p.val p.isLt rfl, Expr.denote_rename] at hp
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.castAdd k) p.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt (by omega),
        Expr.denote_rename, hcast p.isLt]
      simpa only [Fin.append_left] using hp
    | right f =>
      have hf := hΔ f
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (Fin.natAdd a f) (a + f.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        ← Ctx.proj_eq_entry, Expr.denote_rename, hcastR f]
      simpa only [Fin.append_right] using hf

theorem SemTele.lam_eq_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂} {f : Slots.{u} k → ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧) :
    (Ctx.denote ε₁ ![] Δ₁).lam (fun s => f (fun j => s (Fin.natAdd a₁ j))) γ₁ =
    (Ctx.denote ε₂ ![] Δ₂).lam (fun s => f (fun j => s (Fin.natAdd a₂ j))) γ₂ := by
  induction k with
  | zero =>
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => exact congrArg f (funext fun j => Fin.elim0 j)
      | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
    | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ₁ with
    | snoc Δ₁ t₁ =>
      cases Δ₂ with
      | snoc Δ₂ t₂ =>
        change (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
            Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
          (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
            Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂
        have h1 : (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
            (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₁[Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j))]⟦t₁⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₁ j)) x)) γ₁ := by
          apply SemTele.fold_congr (Ctx.denote ε₁ ![] Δ₁) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₁
          intro s hs
          have hbase : (fun p : Fin a₁ => s (p.castAdd k)) = γ₁ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₁)) hs
          have hsEq : Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        have h2 : (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂ =
            (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j))]⟦t₂⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₂ j)) x)) γ₂ := by
          apply SemTele.fold_congr (Ctx.denote ε₂ ![] Δ₂) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₂
          intro s hs
          have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
          have hsEq : Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        rw [h1, h2]
        have hlast (δ : Slots k) : ε₁[Fin.append γ₁ δ]⟦t₁⟧ = ε₂[Fin.append γ₂ δ]⟦t₂⟧ := by
          simpa using hdom (Fin.last k) δ
        have hprev (j : Fin k) (δ : Slots j.val) :
            ε₁[Fin.append γ₁ δ]⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ]⟦Ctx.proj j Δ₂⟧ := by
          simpa using hdom j.castSucc δ
        simpa only [hlast] using ih (Δ₁ := Δ₁) (Δ₂ := Δ₂)
          (f := fun δ => Aczel.lam ε₂[Fin.append γ₂ δ]⟦t₂⟧ fun x => f (Fin.snoc δ x)) hprev

theorem SemTele.reachable_iff_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (δ : Slots.{u} k) :
    Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ) ↔
    Reachable (· = γ₂) (Ctx.denote ε₂ ![] Δ₂) (Fin.append γ₂ δ) := by
  have hpref {a : Nat} (γ : Slots.{u} a) (j : Fin k) :
      (fun x : Fin (a + j.val) => Fin.append γ δ (x.castLE (by omega))) =
      Fin.append γ (fun g : Fin j.val => δ (g.castLE j.isLt.le)) := by
    funext x
    cases x using Fin.addCases with
    | left p =>
      change Fin.append γ δ (p.castAdd k) = _
      rw [Fin.append_left, Fin.append_left]
    | right g =>
      have h : ((Fin.natAdd a g).castLE (by omega) : Fin (a + k)) = Fin.natAdd a (g.castLE j.isLt.le) := by
        ext; simp
      rw [h, Fin.append_right, Fin.append_right]
  rw [Realizes.denote.reachable_iff, Realizes.denote.reachable_iff]
  constructor <;> rintro ⟨_, hmem⟩
  · refine ⟨by funext p; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left p => exact absurd p.isLt (Nat.not_lt.mpr hv)
    | right j =>
      have hj := hmem (Fin.natAdd a₁ j) (Nat.le_add_right _ _)
      change Fin.append γ₁ δ (Fin.natAdd a₁ j) ∈
          ε₁[fun x : Fin (a₁ + j.val) => Fin.append γ₁ δ (x.castLE (by omega))]⟦
            Δ₁.entry (Nat.le_add_right _ _) (by omega)⟧ at hj
      rw [← Ctx.proj_eq_entry, hpref γ₁ j] at hj
      change Fin.append γ₂ δ (Fin.natAdd a₂ j) ∈
          ε₂[fun x : Fin (a₂ + j.val) => Fin.append γ₂ δ (x.castLE (by omega))]⟦
            Δ₂.entry (Nat.le_add_right _ _) (by omega)⟧
      rw [← Ctx.proj_eq_entry, hpref γ₂ j, ← hdom j]
      simpa only [Fin.append_right] using hj
  · refine ⟨by funext p; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left p => exact absurd p.isLt (Nat.not_lt.mpr hv)
    | right j =>
      have hj := hmem (Fin.natAdd a₂ j) (Nat.le_add_right _ _)
      change Fin.append γ₂ δ (Fin.natAdd a₂ j) ∈
          ε₂[fun x : Fin (a₂ + j.val) => Fin.append γ₂ δ (x.castLE (by omega))]⟦
            Δ₂.entry (Nat.le_add_right _ _) (by omega)⟧ at hj
      rw [← Ctx.proj_eq_entry, hpref γ₂ j] at hj
      change Fin.append γ₁ δ (Fin.natAdd a₁ j) ∈
          ε₁[fun x : Fin (a₁ + j.val) => Fin.append γ₁ δ (x.castLE (by omega))]⟦
            Δ₁.entry (Nat.le_add_right _ _) (by omega)⟧
      rw [← Ctx.proj_eq_entry, hpref γ₁ j, hdom j]
      simpa only [Fin.append_right] using hj

theorem SemTele.mem_pi_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    {cod₁ : Dom.{u} (a₁ + k)} {cod₂ : Dom.{u} (a₂ + k)} {fn : ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (hcod : ∀ δ : Slots.{u} k,
      Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₂ (Fin.append γ₂ δ))
    (hfn : fn ∈ (Δ₁.denote ε₁ ![]).pi cod₁ γ₁) :
    fn ∈ (Δ₂.denote ε₂ ![]).pi cod₂ γ₂ := by
  have hid := (SemTele.lamAt_id (Ctx.denote ε₁ ![] Δ₁) cod₁ γ₁ fn hfn).symm
  simp only [SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] at hid
  change fn = (Ctx.denote ε₁ ![] Δ₁).lam (fun final => Aczel.apps fn fun f => final (Fin.natAdd a₁ f)) γ₁ at hid
  rw [hid, SemTele.lam_eq_of_proj_eq hdom (f := fun δ => Aczel.apps fn δ)]
  refine Reachable.lam_mem_pi (reach := (· = γ₂)) (fun s hs => ?_) γ₂ rfl
  let δ : Slots k := fun j => s (Fin.natAdd a₂ j)
  have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
    simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
  have hsEq : Fin.append γ₂ δ = s := by
    rw [← hbase]; exact Fin.append_castAdd_natAdd
  rw [← hsEq] at hs ⊢
  have hs1 : Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) :=
    (SemTele.reachable_iff_of_proj_eq hdom δ).mpr hs
  have happ : Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) := by
    have h := Reachable.apps_mem_of_base hs1 (fun p => by simp) hfn
    simpa only [Fin.append_right] using h
  simpa only [Fin.append_right] using hcod δ hs1 happ

private theorem Ctx.take_snoc_le' {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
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

private theorem Ctx.take_take' {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    {k j : Nat} (hk : k ≤ d) (hj : j ≤ k) :
    (Δ.take k hk).take j hj = Δ.take j (Nat.le_trans hj hk) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((Δ.take k hk).take j _).snoc ((Δ.take k hk).proj ⟨j, hj⟩) =
      (Δ.take j _).snoc (Δ.proj ⟨j, Nat.le_trans hj hk⟩)
    rw [ih (by omega), Ctx.take_proj]
    rfl

theorem SemTele.reachable_iff_of_proj_eq_reachable {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      Reachable (· = γ₁) (Ctx.denote ε₁ ![] (Δ₁.take j.val j.isLt.le)) (Fin.append γ₁ δ) →
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (δ : Slots.{u} k) :
    Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ) ↔
    Reachable (· = γ₂) (Ctx.denote ε₂ ![] Δ₂) (Fin.append γ₂ δ) := by
  induction k with
  | zero =>
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil =>
        have h1 : Fin.append γ₁ δ = γ₁ := by funext x; simp
        have h2 : Fin.append γ₂ δ = γ₂ := by funext x; simp
        rw [h1, h2]
        constructor <;> intro _ <;> exact .nil rfl
      | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
    | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ₁ with
    | snoc Δ₁ t₁ =>
      cases Δ₂ with
      | snoc Δ₂ t₂ =>
        have hprev : ∀ (j : Fin k) (δ' : Slots.{u} j.val),
            Reachable (· = γ₁) (Ctx.denote ε₁ ![] (Ctx.take Δ₁ j.val j.isLt.le)) (Fin.append γ₁ δ') →
            ε₁[Fin.append γ₁ δ']⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ']⟦Ctx.proj j Δ₂⟧ := by
          intro j δ' hr
          have h := hdom j.castSucc δ'
          simp only [Fin.val_castSucc] at h
          rw [Ctx.take_snoc_le' Δ₁ t₁ j.val j.isLt.le, Ctx.proj_castSucc, Ctx.proj_castSucc] at h
          exact h hr
        have hlast : ∀ (δ' : Slots.{u} k),
            Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ') →
            ε₁[Fin.append γ₁ δ']⟦t₁⟧ = ε₂[Fin.append γ₂ δ']⟦t₂⟧ := by
          intro δ' hr
          have h := hdom (Fin.last k) δ'
          simp only [Fin.val_last] at h
          rw [Ctx.take_snoc_le' Δ₁ t₁ k le_rfl, Ctx.take_full, Ctx.proj_last, Ctx.proj_last] at h
          exact h hr
        have hsnoc {a : Nat} (γ : Slots.{u} a) :
            Fin.append γ δ = Slots.snoc (Fin.append γ (Fin.init δ)) (δ (Fin.last k)) := by
          funext x
          cases x using Fin.lastCases with
          | last =>
            have hx : (Fin.last (a + k) : Fin (a + k + 1)) = Fin.natAdd a (Fin.last k) := by ext; simp
            change Fin.append γ δ (Fin.last (a + k)) = _
            rw [hx, Fin.append_right]; simp [Slots.snoc]
          | cast x =>
            simp only [Slots.snoc, Fin.snoc_castSucc]
            cases x using Fin.addCases with
            | left p =>
              change Fin.append γ δ (p.castAdd (k + 1)) = Fin.append γ (Fin.init δ) (p.castAdd k)
              rw [Fin.append_left, Fin.append_left]
            | right g =>
              have hx : ((Fin.natAdd a g).castSucc : Fin (a + (k + 1))) = Fin.natAdd a g.castSucc := by ext; simp
              rw [hx, Fin.append_right, Fin.append_right]; rfl
        have hih := ih (Δ₁ := Δ₁) (Δ₂ := Δ₂) hprev (Fin.init δ)
        rw [hsnoc γ₁, hsnoc γ₂]
        change Reachable (· = γ₁) ((Ctx.denote ε₁ ![] Δ₁).snoc (fun γ => ε₁[γ]⟦t₁⟧))
            (Slots.snoc (Fin.append γ₁ (Fin.init δ)) (δ (Fin.last k))) ↔
          Reachable (· = γ₂) ((Ctx.denote ε₂ ![] Δ₂).snoc (fun γ => ε₂[γ]⟦t₂⟧))
            (Slots.snoc (Fin.append γ₂ (Fin.init δ)) (δ (Fin.last k)))
        constructor <;> intro h
        · have hinit₁ : Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ (Fin.init δ)) := by
            simpa only [Slots.snoc, Fin.init_snoc] using Reachable.init h
          have hl₁ : δ (Fin.last k) ∈ ε₁[Fin.append γ₁ (Fin.init δ)]⟦t₁⟧ := by
            simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using Reachable.last h
          rw [hlast (Fin.init δ) hinit₁] at hl₁
          exact .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hih.mp hinit₁)
            (by simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hl₁)
        · have hinit₂ : Reachable (· = γ₂) (Ctx.denote ε₂ ![] Δ₂) (Fin.append γ₂ (Fin.init δ)) := by
            simpa only [Slots.snoc, Fin.init_snoc] using Reachable.init h
          have hinit₁ := hih.mpr hinit₂
          have hl₂ : δ (Fin.last k) ∈ ε₂[Fin.append γ₂ (Fin.init δ)]⟦t₂⟧ := by
            simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using Reachable.last h
          rw [← hlast (Fin.init δ) hinit₁] at hl₂
          exact .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hinit₁)
            (by simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hl₂)

theorem SemTele.lam_eq_of_proj_eq_reachable {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂} {f : Slots.{u} k → ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      Reachable (· = γ₁) (Ctx.denote ε₁ ![] (Δ₁.take j.val j.isLt.le)) (Fin.append γ₁ δ) →
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧) :
    (Ctx.denote ε₁ ![] Δ₁).lam (fun s => f (fun j => s (Fin.natAdd a₁ j))) γ₁ =
    (Ctx.denote ε₂ ![] Δ₂).lam (fun s => f (fun j => s (Fin.natAdd a₂ j))) γ₂ := by
  induction k with
  | zero =>
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => exact congrArg f (funext fun j => Fin.elim0 j)
      | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
    | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ₁ with
    | snoc Δ₁ t₁ =>
      cases Δ₂ with
      | snoc Δ₂ t₂ =>
        have hprev : ∀ (j : Fin k) (δ : Slots.{u} j.val),
            Reachable (· = γ₁) (Ctx.denote ε₁ ![] (Ctx.take Δ₁ j.val j.isLt.le)) (Fin.append γ₁ δ) →
            ε₁[Fin.append γ₁ δ]⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ]⟦Ctx.proj j Δ₂⟧ := by
          intro j δ hr
          have h := hdom j.castSucc δ
          simp only [Fin.val_castSucc] at h
          rw [Ctx.take_snoc_le' Δ₁ t₁ j.val j.isLt.le, Ctx.proj_castSucc, Ctx.proj_castSucc] at h
          exact h hr
        have hlast : ∀ (δ : Slots.{u} k),
            Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ) →
            ε₁[Fin.append γ₁ δ]⟦t₁⟧ = ε₂[Fin.append γ₂ δ]⟦t₂⟧ := by
          intro δ hr
          have h := hdom (Fin.last k) δ
          simp only [Fin.val_last] at h
          rw [Ctx.take_snoc_le' Δ₁ t₁ k le_rfl, Ctx.take_full, Ctx.proj_last, Ctx.proj_last] at h
          exact h hr
        change (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
            Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
          (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
            Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂
        have h1 : (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
            (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₂[Fin.append γ₂ (fun j => s (Fin.natAdd a₁ j))]⟦t₂⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₁ j)) x)) γ₁ := by
          apply SemTele.fold_congr (Ctx.denote ε₁ ![] Δ₁) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₁
          intro s hs
          have hbase : (fun p : Fin a₁ => s (p.castAdd k)) = γ₁ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₁)) hs
          have hsEq : Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          have hs' : Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j))) := by
            rwa [hsEq]
          have htEq : ε₁[s]⟦t₁⟧ = ε₂[Fin.append γ₂ (fun j => s (Fin.natAdd a₁ j))]⟦t₂⟧ :=
            (congrArg (fun γ => ε₁[γ]⟦t₁⟧) hsEq.symm).trans (hlast _ hs')
          rw [htEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        have h2 : (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂ =
            (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j))]⟦t₂⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₂ j)) x)) γ₂ := by
          apply SemTele.fold_congr (Ctx.denote ε₂ ![] Δ₂) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₂
          intro s hs
          have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
          have hsEq : Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        rw [h1, h2]
        exact ih (Δ₁ := Δ₁) (Δ₂ := Δ₂)
          (f := fun δ => Aczel.lam ε₂[Fin.append γ₂ δ]⟦t₂⟧ fun x => f (Fin.snoc δ x)) hprev

theorem SemTele.mem_pi_of_proj_eq_reachable {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    {cod₁ : Dom.{u} (a₁ + k)} {cod₂ : Dom.{u} (a₂ + k)} {fn : ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      Reachable (· = γ₁) (Ctx.denote ε₁ ![] (Δ₁.take j.val j.isLt.le)) (Fin.append γ₁ δ) →
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (hcod : ∀ δ : Slots.{u} k,
      Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₂ (Fin.append γ₂ δ))
    (hfn : fn ∈ (Δ₁.denote ε₁ ![]).pi cod₁ γ₁) :
    fn ∈ (Δ₂.denote ε₂ ![]).pi cod₂ γ₂ := by
  have hid := (SemTele.lamAt_id (Ctx.denote ε₁ ![] Δ₁) cod₁ γ₁ fn hfn).symm
  simp only [SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] at hid
  change fn = (Ctx.denote ε₁ ![] Δ₁).lam (fun final => Aczel.apps fn fun f => final (Fin.natAdd a₁ f)) γ₁ at hid
  rw [hid, SemTele.lam_eq_of_proj_eq_reachable hdom (f := fun δ => Aczel.apps fn δ)]
  refine Reachable.lam_mem_pi (reach := (· = γ₂)) (fun s hs => ?_) γ₂ rfl
  let δ : Slots k := fun j => s (Fin.natAdd a₂ j)
  have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
    simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
  have hsEq : Fin.append γ₂ δ = s := by
    rw [← hbase]; exact Fin.append_castAdd_natAdd
  rw [← hsEq] at hs ⊢
  have hs1 : Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) :=
    (SemTele.reachable_iff_of_proj_eq_reachable hdom δ).mpr hs
  have happ : Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) := by
    have h := Reachable.apps_mem_of_base hs1 (fun p => by simp) hfn
    simpa only [Fin.append_right] using h
  simpa only [Fin.append_right] using hcod δ hs1 happ

theorem SemCtx.of_reachable_denote {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {a b : Nat}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a b}
    {γ : Slots.{u} a} (hγ : ε[![]] ⊨ γ : Γ)
    {s : Slots.{u} b} (hs : Reachable (· = γ) (Δ.denote ε ![]) s) :
    ε[![]] ⊨ s : (Γ ++ Δ) := by
  induction Δ with
  | nil =>
    cases hs with
    | nil h => rw [h]; exact hγ
  | snoc Δ t ih =>
    cases hs with
    | snoc hs' ht =>
      intro v
      have hsEq := (Fin.snoc_init_self s).symm
      cases v using Fin.lastCases with
      | last =>
        rw [show Γ ++ Δ.snoc t = (Γ ++ Δ).snoc t from rfl, Ctx.get_last, hsEq, Expr.denote_wk]
        simpa only [Fin.snoc_last] using ht
      | cast w =>
        rw [show Γ ++ Δ.snoc t = (Γ ++ Δ).snoc t from rfl, Ctx.get_castSucc, hsEq, Expr.denote_wk]
        simpa only [Fin.snoc_castSucc] using ih hs' w

theorem SemCtx.reachable_denote {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {a k : Nat}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)}
    {γ : Slots.{u} a} {δ : Slots.{u} k}
    (h : ε[![]] ⊨ Fin.append γ δ : (Γ ++ Δ)) :
    Reachable (· = γ) (Δ.denote ε ![]) (Fin.append γ δ) :=
  Realizes.denote.reachable_of_semCtx (Γ := Γ) (Fin.append γ δ) h (by funext p; simp)

/-- Two atom interpretations agreeing on everything except `.ctor .here` and `.recr .here`
agree on any expression with `NoSelfCtorRecr`. -/
theorem Expr.denote_eq_of_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hconst : ∀ {kind nlevels} (η : Head (ζ₀.snoc (.inductive ι)) (.const kind nlevels)) ls,
      ε₁ (.const η ls) = ε₂ (.const η ls))
    (hind : ∀ {ι'} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')) s ls vps vis,
      ε₁ (.ind η s ls vps vis) = ε₂ (.ind η s ls vps vis))
    (hctor : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s c ls vps vfds vrecFds,
      ε₁ (.ctor (.there η) s c ls vps vfds vrecFds) =
      ε₂ (.ctor (.there η) s c ls vps vfds vrecFds))
    (hrecr : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s ls l vps vms vmins vis vmaj,
      ε₁ (.recr (.there η) s ls l vps vms vmins vis vmaj) =
      ε₂ (.recr (.there η) s ls l vps vms vmins vis vmaj))
    (hquot : ∀ {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) l α r,
      ε₁ (.quot η l α r) = ε₂ (.quot η l α r))
    (hquotMk : ∀ {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) l α r a,
      ε₁ (.quotMk η l α r a) = ε₂ (.quotMk η l α r a))
    (hquotLift : ∀ {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) l₁ l₂ α r β f h a,
      ε₁ (.quotLift η l₁ l₂ α r β f h a) = ε₂ (.quotLift η l₁ l₂ α r β f h a))
    (hquotInd : ∀ {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) l α r β f a,
      ε₁ (.quotInd η l α r β f a) = ε₂ (.quotInd η l α r β f a))
    {ℓ n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hno : e.NoSelfCtorRecr) (ls : Fin ℓ → Level 0) (γ : Slots.{u} n) :
    ε₁[γ]⟦e{ls}⟧ = ε₂[γ]⟦e{ls}⟧ := by
  induction e with
  | var _ => rfl
  | sort _ => rfl
  | const η ls' => exact hconst η _
  | ind η s ls' ps is ihp ihi =>
      obtain ⟨hps, his⟩ := hno
      simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
      rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
            funext fun p => ihp p (hps p) γ,
          show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
            funext fun i => ihi i (his i) γ]
      exact hind η s _ _ _
  | ctor η s c ls' ps fds recFds ihp ihf ihr =>
      cases η with
      | here => exact hno.elim
      | there η₀ =>
        obtain ⟨hps, hfds, hrecs⟩ := hno
        simp only [Expr.inst_ctor, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) γ,
            show (fun f => ε₁[γ]⟦(fds f){ls}⟧) = fun f => ε₂[γ]⟦(fds f){ls}⟧ from
              funext fun f => ihf f (hfds f) γ,
            show (fun r => ε₁[γ]⟦(recFds r){ls}⟧) = fun r => ε₂[γ]⟦(recFds r){ls}⟧ from
              funext fun r => ihr r (hrecs r) γ]
        exact hctor η₀ s c _ _ _ _
  | recr η s ls' l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
      cases η with
      | here => exact hno.elim
      | there η₀ =>
        obtain ⟨hps, hms, hmins, his, hmaj⟩ := hno
        simp only [Expr.inst_recr, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) γ,
            show (fun t => ε₁[γ]⟦InstLevel.inst ls ms t⟧) = fun t => ε₂[γ]⟦InstLevel.inst ls ms t⟧ from
              funext fun t => ihm t (hms t) γ,
            show (fun t c => ε₁[γ]⟦(mins t c){ls}⟧) = fun t c => ε₂[γ]⟦(mins t c){ls}⟧ from
              funext fun t => funext fun c => ihmin t c (hmins t c) γ,
            show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
              funext fun i => ihi i (his i) γ,
            ihmaj hmaj γ]
        exact hrecr η₀ s _ _ _ _ _ _ _
  | quot η l α r ihα ihr =>
      obtain ⟨hα, hr⟩ := hno
      simp only [Expr.inst_quot, Expr.denote, ihα hα γ, ihr hr γ]
      exact hquot η _ _ _
  | quotMk η l α r a ihα ihr iha =>
      obtain ⟨hα, hr, ha⟩ := hno
      simp only [Expr.inst_quotMk, Expr.denote, ihα hα γ, ihr hr γ, iha ha γ]
      exact hquotMk η _ _ _ _
  | quotLift η l₁ l₂ α r β f h' a ihα ihr ihβ ihf ihh iha =>
      obtain ⟨hα, hr, hβ, hf, hh, ha⟩ := hno
      simp only [Expr.inst_quotLift, Expr.denote,
        ihα hα γ, ihr hr γ, ihβ hβ γ, ihf hf γ, ihh hh γ, iha ha γ]
      exact hquotLift η _ _ _ _ _ _ _ _
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
      obtain ⟨hα, hr, hβ, hf, ha⟩ := hno
      simp only [Expr.inst_quotInd, Expr.denote,
        ihα hα γ, ihr hr γ, ihβ hβ γ, ihf hf γ, iha ha γ]
      exact hquotInd η _ _ _ _ _ _
  | app f a ihf iha =>
      obtain ⟨hf, ha⟩ := hno
      change Aczel.app ε₁[γ]⟦f{ls}⟧ ε₁[γ]⟦a{ls}⟧ = Aczel.app ε₂[γ]⟦f{ls}⟧ ε₂[γ]⟦a{ls}⟧
      rw [ihf hf γ, iha ha γ]
  | lam t b iht ihb =>
      obtain ⟨ht, hb⟩ := hno
      simp only [Expr.inst_lam, Expr.denote, iht ht γ]
      exact Aczel.lam_congr fun x _ => ihb hb (γ.snoc x)
  | forallE t b iht ihb =>
      obtain ⟨ht, hb⟩ := hno
      simp only [Expr.inst_forallE, Expr.denote, iht ht γ]
      exact Aczel.pi_congr fun x _ => ihb hb (γ.snoc x)
  | letE t v b iht ihv ihb =>
      obtain ⟨_, hv, hb⟩ := hno
      simp only [Expr.inst_letE, Expr.denote, ihv hv γ]
      exact ihb hb (γ.snoc _)

/-- Semantic constructor introduction directly from `Inductive.PublicSound`. -/
theorem Inductive.PublicSound.ctor_mem {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hpub : Inductive.PublicSound E ε η ls)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots.{u} ι.nparams) (vfds : Slots.{u} (ι.ctors s c).nfields)
    (vrecFds : Slots.{u} (ι.ctors s c).nrecFields)
    (hctx : ε[![]] ⊨ Fin.append vps vfds :
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls})
    (hrec : ∀ r, vrecFds r ∈ ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).recursive r).instantiatedType
      (E.get η).block η ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    ε (.ctor η s c ls vps vfds vrecFds) ∈
      ε (.ind η s ls vps (fun i =>
        ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧)) := by
  have hatoms : AtomsMap (𝟙 ζ) ε ε :=
    funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)
  have hrules := hpub.rules .refl hatoms
  have hη : η.map (Env.Prefix.refl (E := E)).sigs = η := (Head.functor _).map_id_apply _ η
  rw [hη] at hrules
  rw [Ctx.instL_append, SemCtx.append_iff] at hctx
  obtain ⟨hvps, hord⟩ := hctx
  let nOrd := (ι.ctors s c).nfields
  let nRec := (ι.ctors s c).nrecFields
  let γ : Slots (ι.nparams + nOrd + nRec) := Fin.append (Fin.append vps vfds) vrecFds
  let ps : Fin ι.nparams → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun p => .var ((p.castAdd nOrd).castAdd nRec)
  let fds : Fin nOrd → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun f => .var ((Fin.natAdd ι.nparams f).castAdd nRec)
  let recFds : Fin nRec → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun r => .var (Fin.natAdd (ι.nparams + nOrd) r)
  have hps_val : (fun p => ε[γ]⟦ps p⟧) = vps := by
    funext p; simp [Expr.denote, ps, γ]
  have hfds_val : (fun f => ε[γ]⟦fds f⟧) = vfds := by
    funext f; simp [Expr.denote, fds, γ]
  have hrec_val : (fun r => ε[γ]⟦recFds r⟧) = vrecFds := by
    funext r; simp [Expr.denote, recFds, γ]
  have happ_val : (fun v => ε[γ]⟦Fin.append ps fds v⟧) = Fin.append vps vfds := by
    funext v
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left, Expr.denote, ps, γ]
      exact (Fin.append_left vps vfds p).symm
    | right f =>
      simp only [Fin.append_right, Expr.denote, fds, γ, Fin.append_left]
  have hctor := hrules.ctor (n := ι.nparams + nOrd + nRec) (γ := γ) (s := s) (c := c)
    (ps₁ := ps) (ps₂ := ps) (fds₁ := fds) (fds₂ := fds) (recFds₁ := recFds) (recFds₂ := recFds)
    (fun p => ⟨rfl, by
      rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst, hps_val]
      simpa only [ps, γ, Expr.denote, Fin.append_left] using hvps p⟩)
    (fun f => ⟨rfl, by
      rw [Expr.denote_subst]
      have hf := hord f
      rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
      have hsub : (fun v : Fin (ι.nparams + f.val) =>
          ε[γ]⟦Fin.append ps (fun prev : Fin f.val => fds (prev.castLE f.isLt.le)) v⟧) =
          Fin.append vps (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le)) := by
        funext v
        cases v using Fin.addCases with
        | left p => simp [Expr.denote, ps, γ]
        | right g => simp [Expr.denote, fds, γ]
      rw [hsub]
      simpa only [fds, γ, Expr.denote, Fin.append_left, Fin.append_right, Fin.castLE_refl] using hf⟩)
    (fun r => ⟨rfl, by
      have hr := hrec r
      have hsub := Expr.denote_subst (ε := ε) (ν := ![]) γ (Fin.append ps fds)
        ((((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun p => .var (p.castAdd nOrd)) Subst.id)
      rw [happ_val] at hsub
      have hinst : ((((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun p => .var (p.castAdd nOrd)) Subst.id).subst (Fin.append ps fds) =
          (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
            ps (Fin.append ps fds) := by
        rw [RecField.instantiatedType_subst]
        congr 1
        · funext p; simp
      rw [hinst] at hsub
      rw [hsub]
      simpa only [recFds, γ, Expr.denote, Fin.append_right] using hr⟩)
  have hmem := hctor.mem
  simp only [Expr.denote, hps_val] at hmem
  rw [hfds_val, hrec_val] at hmem
  have htgt : (fun i => ε[γ]⟦((E.get η).block.ctors s c).targetIndex ls ps fds i⟧) =
      (fun i => ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧) := by
    funext i
    rw [Ctor.targetIndex, Expr.denote_subst, happ_val]
  rw [htgt] at hmem
  exact hmem

/-! ## Section 2: Candidate family atoms, container fibres, and monotonicity -/

/-- At any ground valuation `ls` where `I.level{ls}` is positive, every live container state
satisfying `NestedStateValid₀` has positive universe level. -/
theorem NestedStateValid₀.level_ne_zero_of_ne_zero {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} (hval : NestedStateValid₀ S st)
    (hpos : 0 < st.sig.nctors st.sort) {ls : Fin ι.nlevels → Level 0}
    (hI : I.level{ls}.eval ![] ≠ 0) :
    (E₀.get st.head).block.level{st.levels{ls}}.eval ![] ≠ 0 := by
  intro hz
  have hrel := (hval.levelRel hpos) (fun p => (ls p).eval ![])
  have hL : (E₀.get st.head).block.level{st.levels}.eval (fun p => (ls p).eval ![]) = 0 := by
    simpa only [Level.eval_inst, Function.comp_def, InstLevel.inst_apply] using hz
  have hI' : I.level.eval (fun p => (ls p).eval ![]) ≠ 0 := by
    simpa only [Level.eval_inst, Function.comp_def] using hI
  rw [Level.eval_imax, hL, Nat.imax_zero_right] at hrel
  omega

/-- At any ground valuation `ls` where `I.level{ls}` is positive, every live container state
satisfying `NestedStateValid₀` has universe level bounded by `I.level{ls}`. -/
theorem NestedStateValid₀.level_le_of_ne_zero {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} (hval : NestedStateValid₀ S st)
    (hpos : 0 < st.sig.nctors st.sort) {ls : Fin ι.nlevels → Level 0}
    (hI : I.level{ls}.eval ![] ≠ 0) :
    (E₀.get st.head).block.level{st.levels{ls}}.eval ![] ≤ I.level{ls}.eval ![] := by
  have hok := (hval.levelOk hpos) (fun p => (ls p).eval ![])
  have hI' : I.level.eval (fun p => (ls p).eval ![]) ≠ 0 := by
    simpa only [Level.eval_inst, Function.comp_def] using hI
  rw [Level.eval_imax] at hok
  unfold Nat.imax at hok
  split at hok
  · contradiction
  · have h1 : (E₀.get st.head).block.level{st.levels}.eval (fun p => (ls p).eval ![]) ≤
        I.level.eval (fun p => (ls p).eval ![]) := le_trans (Nat.le_max_left _ _) hok
    simpa only [Level.eval_inst, Function.comp_def, InstLevel.inst_apply] using h1

namespace NestedModel

section FixedParams

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
  (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
  {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
  (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
  (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
  (level : Nat) (hlevel : I.level{ls}.eval ![] = level + 1)

/-- Candidate atom assignment extending `m.atoms` with a single parameter-fixed table `X` for
`.ind .here _ ls vps _`, guarded so every fibre unconditionally lies in `U_ level = S_ (level + 1)`. -/
noncomputable def candAtoms (X : ZFSet.{u}) : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u} :=
  open Classical in
  atomBelow m.atoms fun
    | .ind .here s ls' vps' vis' =>
        if ls' = ls ∧ vps' = vps ∧ fibreOp X (sortKey s.val (encode vis')) ∈ U_ level then
          fibreOp X (sortKey s.val (encode vis'))
        else ∅
    | _ => ∅

theorem candAtoms_map (X : ZFSet.{u}) :
    AtomsMap (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι)) m.atoms (candAtoms m ls vps level X) :=
  atomBelow.map m.atoms _

include hlevel in
theorem candAtoms_hself (X : ZFSet.{u}) :
    ∀ s ls' vps' vis',
      candAtoms m ls vps level X (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]) := by
  classical
  intro s ls' vps' vis'
  change (if ls' = ls ∧ vps' = vps ∧ fibreOp X (sortKey s.val (encode vis')) ∈ U_ level then
    fibreOp X (sortKey s.val (encode vis')) else ∅) ∈ S_ (I.level{ls'}.eval ![])
  split
  · rename_i h
    obtain ⟨rfl, rfl, hmem⟩ := h
    rw [hlevel]
    exact hmem
  · cases I.level{ls'}.eval ![] with
    | zero => exact falsum_mem_truth
    | succ d => exact empty_mem_type

theorem candAtoms_here_of_mem {X : ZFSet.{u}} (s : Fin ι.nsorts) (vis : Slots (ι.nindices s))
    (hmem : fibreOp X (sortKey s.val (encode vis)) ∈ U_ level) :
    candAtoms m ls vps level X (.ind .here s ls vps vis) = fibreOp X (sortKey s.val (encode vis)) := by
  classical
  change (if ls = ls ∧ vps = vps ∧ fibreOp X (sortKey s.val (encode vis)) ∈ U_ level then
    fibreOp X (sortKey s.val (encode vis)) else ∅) = _
  exact ite_eq_left ⟨rfl, rfl, hmem⟩

/-- Parameter tuple of container state `S k` under candidate table `X`. -/
noncomputable def stateParams (k : Fin nStates) (X : ZFSet.{u}) : Slots.{u} (S k).sig.nparams :=
  fun q => (candAtoms m ls vps level X)[vps]⟦((S k).params q){ls}⟧

/-- Container fibre of state `S k` at indices `vis` under candidate table `X`. -/
noncomputable def stateFibre (k : Fin nStates) (X : ZFSet.{u})
    (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) : ZFSet.{u} :=
  m.atoms (.ind (S k).head (S k).sort ((S k).levels{ls}) (stateParams m S ls vps level k X) vis)

/-- Denotation of `st.substParams e` at `Fin.append vps vfds` under `candAtoms X` reduces to
`m.atoms` at `Fin.append (stateParams k X) vfds`. -/
theorem denote_substParams (k : Fin nStates) (X : ZFSet.{u}) {n : Nat}
    (e : Expr ζ₀ (S k).sig.nlevels ((S k).sig.nparams + n)) (vfds : Slots.{u} n) :
    (candAtoms m ls vps level X)[Fin.append vps vfds]⟦((S k).substParams e){ls}⟧ =
      m.atoms[Fin.append (stateParams m S ls vps level k X) vfds]⟦e{(S k).levels{ls}}⟧ := by
  unfold NestedState.substParams
  rw [Expr.instL_subst, Subst.instL_liftN, Expr.denote_substLiftN_append,
    ← Expr.map_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]
  rfl

/-- Denotation of `st.substParams₂ e` at `Fin.append (Fin.append vps vfds) vd` under `candAtoms X`. -/
theorem denote_substParams₂ (k : Fin nStates) (X : ZFSet.{u}) {k₁ k₂ : Nat}
    (e : Expr ζ₀ (S k).sig.nlevels ((S k).sig.nparams + k₁ + k₂))
    (vfds : Slots.{u} k₁) (vd : Slots.{u} k₂) :
    (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦((S k).substParams₂ e){ls}⟧ =
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦e{(S k).levels{ls}}⟧ := by
  unfold NestedState.substParams₂
  rw [Expr.instL_subst, Subst.instL_liftN, Subst.instL_liftN,
    Expr.denote_substLiftN_append,
    show (fun v => (candAtoms m ls vps level X)[Fin.append vps vfds]⟦Subst.liftN ((S k).params{ls}) k₁ v⟧) =
        Fin.append (stateParams m S ls vps level k X) vfds from by
      funext v
      have h := Expr.denote_substLiftN_append (ε := candAtoms m ls vps level X) (ν := ![])
        vps ((S k).params{ls}) vfds (.var v)
      simp only [Expr.subst_var, Expr.denote, InstLevel.inst_apply] at h
      exact h,
    ← Expr.map_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]

include hvalid hlevel in
/-- `stateParams k X` always satisfies `(S k)`'s parameter telescope in `m.atoms`, assuming `vps`
satisfies `I.params{ls}`. -/
theorem stateParams_semCtx (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u}) :
    m.atoms[![]] ⊨ stateParams m S ls vps level k X :
      ((E₀.get (S k).head).block.params){(S k).levels{ls}} := by
  have hvps' : (candAtoms m ls vps level X)[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := by
    intro v
    rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
    simpa only [Ctx.get_instL] using hvps v
  intro q
  have hty := soundness_noRec m (candAtoms_map m ls vps level X)
    (candAtoms_hself m ls vps level hlevel X)
    (((hvalid k).paramsTyping q).instLevel ls) vps hvps'
  have hmem := hty.mem
  simp only [Inductive.paramType_instL] at hmem
  have hblk : ((E₀.snoc (.inductive I)).get (.there (S k).head)).block =
      (E₀.get (S k).head).block.map (.step .refl) := by
    rw [Env.get, Entry.block_map]
  rw [hblk, ← Inductive.paramType_eq_get_subst, Ctx.get_instL] at hmem
  simp only [Inductive.map] at hmem
  rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_subst,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at hmem
  simp only [InstLevel.inst_apply] at hmem
  exact hmem

/-- Lifting a `SemCtx` for `I_st.params ++ ordTeleAux k` in `m.atoms` to `ctorOrdCtx` in `candAtoms X`. -/
theorem ctorOrdCtx_semCtx (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    {len : Nat} (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields)
    (vfds : Slots.{u} len)
    (hord : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X) vfds :
      ((E₀.get (S k).head).block.params ++
        (((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux len hlen)){(S k).levels{ls}}) :
    (candAtoms m ls vps level X)[![]] ⊨ Fin.append vps vfds :
      ((S k).ctorOrdCtx c len hlen){ls} := by
  rw [Ctx.instL_append, SemCtx.append_iff] at hord
  rw [NestedState.ctorOrdCtx, Ctx.instL_append, SemCtx.append_iff]
  refine ⟨fun p => ?_, fun f => ?_⟩
  · rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.get_instL]
    exact hvps p
  · have hf := hord.2 f
    rw [← Ctx.proj_instL, Ctx.proj_substN, ← Ctx.proj_instL, ← Ctx.map_proj,
      Expr.instL_subst, Subst.instL_liftN, Expr.denote_substLiftN_append,
      ← Expr.map_instL, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]
    simp only [Ctx.proj_instL, InstLevel.inst_apply]
    exact hf

/-- Lifting `SemCtx` for `I_st.params ++ ordinaryTele` together with reachability in a prefix
`tele.take len` of a recursive-field telescope to `ctorOrdCtx ++ substTele₂ (tele.take len)`. -/
theorem ctorOrdCtx_recTake_semCtx (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hord : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    {len : Nat} (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r)
    (δ : Slots.{u} len)
    (hreach : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
      (Ctx.denote m.atoms ![] (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take len hlen){(S k).levels{ls}}))
      (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ)) :
    (candAtoms m ls vps level X)[![]] ⊨ Fin.append (Fin.append vps vfds) δ :
      ((S k).ctorOrdCtx c ((S k).sig.ctors (S k).sort c).nfields le_rfl ++
        (S k).substTele₂ ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take len hlen)){ls} := by
  have hord' := ctorOrdCtx_semCtx m S ls vps level hvps k X c le_rfl vfds hord
  rw [Ctx.instL_append, SemCtx.append_iff]
  refine ⟨hord', fun j => ?_⟩
  have hsem := SemCtx.of_reachable_denote hord hreach
  rw [Ctx.instL_append, SemCtx.append_iff] at hsem
  have hj := hsem.2 j
  rw [← Ctx.proj_instL, NestedState.substTele₂, Ctx.proj_substN, ← Ctx.proj_instL, ← Ctx.map_proj,
    Expr.instL_subst, Subst.instL_liftN, Subst.instL_liftN,
    Expr.denote_substLiftN_append,
    show (fun v => (candAtoms m ls vps level X)[Fin.append vps vfds]⟦Subst.liftN ((S k).params{ls}) _ v⟧) =
        Fin.append (stateParams m S ls vps level k X) vfds from by
      funext v
      have h := Expr.denote_substLiftN_append (ε := candAtoms m ls vps level X) (ν := ![])
        vps ((S k).params{ls}) vfds (.var v)
      simp only [Expr.subst_var, Expr.denote, InstLevel.inst_apply] at h
      exact h,
    ← Expr.map_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]
  simpa only [Ctx.proj_instL, InstLevel.inst_apply] using hj

/-- Two container states related by `StateEqNoRec` denote identical fibres under `candAtoms X`. -/
theorem stateFibre_eq_of_stateEqNoRec (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (hlevel : I.level{ls}.eval ![] = level + 1)
    {st₁ st₂ : NestedState E₀ I} (heq : StateEqNoRec E₀ I st₁ st₂) (X : ZFSet.{u})
    (vis₁ : Slots.{u} (st₁.sig.nindices st₁.sort))
    (vis₂ : Slots.{u} (st₂.sig.nindices st₂.sort))
    (hvis : ∀ i : Fin (st₁.sig.nindices st₁.sort), vis₁ i = vis₂ (i.cast heq.nindices_eq)) :
    m.atoms (.ind st₁.head st₁.sort (st₁.levels{ls})
      (fun q => (candAtoms m ls vps level X)[vps]⟦(st₁.params q){ls}⟧) vis₁) =
    m.atoms (.ind st₂.head st₂.sort (st₂.levels{ls})
      (fun q => (candAtoms m ls vps level X)[vps]⟦(st₂.params q){ls}⟧) vis₂) := by
  obtain ⟨ps₁, hst₁, hps⟩ := heq
  subst hst₁
  have hvps' : (candAtoms m ls vps level X)[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := by
    intro v
    rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
    simpa only [Ctx.get_instL] using hvps v
  have hpsEq : (fun q => (candAtoms m ls vps level X)[vps]⟦(ps₁ q){ls}⟧) =
      (fun q => (candAtoms m ls vps level X)[vps]⟦(st₂.params q){ls}⟧) := by
    funext q
    exact (soundness_noRec m (candAtoms_map m ls vps level X)
      (candAtoms_hself m ls vps level hlevel X) ((hps q).instLevel ls) vps hvps').eq
  have hvisEq : vis₁ = vis₂ := funext fun i => hvis i
  rw [hpsEq, hvisEq]

/-- Evaluating `NestedTarget.sortExpr` under `candAtoms X`. -/
theorem denote_targetSortExpr (k₁ arity : Nat) (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k₁ + arity))
    (X : ZFSet.{u}) (vfds : Slots.{u} k₁) (vd : Slots.{u} arity) :
    (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
      (NestedTarget.sortExpr S k₁ arity tgt is₀){ls}⟧ =
    match tgt with
    | .inl s' =>
        candAtoms m ls vps level X (.ind .here s' ls vps
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦(is₀ i){ls}⟧))
    | .inr k' =>
        stateFibre m S ls vps level k' X
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦(is₀ i){ls}⟧) := by
  cases tgt with
  | inl s' =>
    simp only [NestedTarget.sortExpr, Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
    have hls : InstLevel.inst ls (Level.param (ℓ := ι.nlevels)) = ls := funext fun _ => rfl
    have hvps' : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
          (Expr.var ⟨p.val, by omega⟩ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + arity)){ls}⟧) = vps := by
      funext p
      have hidx : (⟨p.val, by omega⟩ : Fin (ι.nparams + k₁ + arity)) = (p.castAdd k₁).castAdd arity := rfl
      simp only [Expr.inst_var, Expr.denote, hidx, Fin.append_left]
    rw [hls, hvps']
    congr 2
    funext i
    rw [← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
  | inr k' =>
    simp only [NestedTarget.sortExpr, Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
    have hps' : (fun q => (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
        ((((S k').params q).wkN k₁).wkN arity){ls}⟧) = stateParams m S ls vps level k' X := by
      funext q
      rw [Expr.wkN_instL, Expr.wkN_instL, Expr.denote_wkN, Expr.denote_wkN]
      have hbase : (fun v : Fin ι.nparams =>
          Fin.append (Fin.append vps vfds) vd ((v.castAdd k₁).castAdd arity)) = vps := by
        funext p; simp [Fin.append_left]
      rw [hbase]; rfl
    rw [hps']
    refine (congrFun (candAtoms_map m ls vps level X) (.ind (S k').head (S k').sort _ _ _)).trans ?_
    unfold stateFibre
    congr 2
    funext i
    rw [← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]

/-- Evaluating container recursive-field target sort under `m.atoms` matches `stateFibre k' X`. -/
theorem denote_recTargetSort (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (hlevel : I.level{ls}.eval ![] = level + 1)
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (k' : Fin nStates) (hk' : NestedRecTargetMatches S (S k) c r k')
    (X : ZFSet.{u}) (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (vd : Slots.{u} (((S k).sig.ctors (S k).sort c).recursiveArity r)) :
    let st := S k
    let I_st := (E₀.get st.head).block
    let rf := (I_st.ctors st.sort c).recursive r
    let tgt := (st.sig.ctors st.sort c).recursiveTarget r
    let arity := (st.sig.ctors st.sort c).recursiveArity r
    let nOrd := (st.sig.ctors st.sort c).nfields
    ∃ vis : Slots.{u} ((S k').sig.nindices (S k').sort),
      (∀ (Y : ZFSet.{u}),
        (∀ i : Fin (st.sig.allNindices tgt),
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
            ((rf.indices i).instSelf st.head){st.levels{ls}}⟧ =
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            ((rf.indices i).instSelf st.head){st.levels{ls}}⟧) →
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          I_st.sortType st.head tgt (st.levels{ls})
            (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
            (fun i => ((rf.indices i).instSelf st.head){st.levels{ls}})⟧ =
        stateFibre m S ls vps level k' Y vis) := by
  dsimp only
  unfold NestedRecTargetMatches at hk'
  let st := S k
  let I_st := (E₀.get st.head).block
  let nOrd := (st.sig.ctors st.sort c).nfields
  let arity := (st.sig.ctors st.sort c).recursiveArity r
  suffices ∀ (tgt : st.sig.SortIdx),
      StateEqNoRec E₀ I (S k') (st.fam tgt) →
      ∀ (idxs : Fin (st.sig.allNindices tgt) → Expr (ζ₀.snoc (.inductive st.sig)) st.sig.nlevels (st.sig.nparams + nOrd + arity)),
      ∃ vis : Slots.{u} ((S k').sig.nindices (S k').sort),
        ∀ (Y : ZFSet.{u}),
          (∀ i : Fin (st.sig.allNindices tgt),
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
              ((idxs i).instSelf st.head){st.levels{ls}}⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
              ((idxs i).instSelf st.head){st.levels{ls}}⟧) →
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            I_st.sortType st.head tgt (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
              (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
          stateFibre m S ls vps level k' Y vis from
    this ((st.sig.ctors st.sort c).recursiveTarget r) hk' (((I_st.ctors st.sort c).recursive r).indices)
  intro tgt hmatch idxs
  cases tgt with
  | inl s₁ =>
    let vis₀ : Slots (st.sig.nindices s₁) := fun i =>
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
        ((idxs i).instSelf st.head){st.levels{ls}}⟧
    have hidxEq : (S k').sig.nindices (S k').sort = st.sig.nindices s₁ := hmatch.nindices_eq
    refine ⟨fun i => vis₀ (i.cast hidxEq), fun Y hidx => ?_⟩
    have hpsEq : (fun p : Fin st.sig.nparams =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          (Expr.var (p.castAdd nOrd)).wkN arity⟧) =
        stateParams m S ls vps level k Y := by
      funext p
      rw [Expr.denote_wkN]
      simp only [Expr.denote, Fin.append_left]
      exact Fin.append_left _ _ p
    have hvisEq : (fun i : Fin (st.sig.nindices s₁) =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          ((idxs i).instSelf st.head){st.levels{ls}}⟧) = vis₀ := by
      funext i; exact (hidx i).symm
    have hst : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
        I_st.sortType st.head (.inl s₁) (st.levels{ls})
          (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
          (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
        m.atoms (.ind st.head s₁ (st.levels{ls}) (stateParams m S ls vps level k Y) vis₀) := by
      simp only [Inductive.sortType_inl, Expr.denote, hpsEq, hvisEq]
    have hfin : stateFibre m S ls vps level k' Y (fun i => vis₀ (i.cast hidxEq)) =
        m.atoms (.ind st.head s₁ (st.levels{ls}) (stateParams m S ls vps level k Y) vis₀) :=
      stateFibre_eq_of_stateEqNoRec m ls vps level hvps hlevel hmatch Y
        (fun i => vis₀ (i.cast hidxEq)) vis₀ (fun _ => rfl)
    exact hst.trans hfin.symm
  | inr a₁ =>
    let aux₁ := I_st.auxSorts a₁
    let vis₀ : Slots (aux₁.containerSig.nindices aux₁.sort) := fun i =>
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
        ((idxs (i.cast aux₁.nindices_eq)).instSelf st.head){st.levels{ls}}⟧
    have hidxEq : (S k').sig.nindices (S k').sort = aux₁.containerSig.nindices aux₁.sort := hmatch.nindices_eq
    refine ⟨fun i => vis₀ (i.cast hidxEq), fun Y hidx => ?_⟩
    have hpsEq : (fun q : Fin aux₁.containerSig.nparams =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          I_st.auxParams st.head a₁ (st.levels{ls})
            (fun p => (Expr.var (p.castAdd nOrd)).wkN arity) q⟧) =
        (fun q => (candAtoms m ls vps level Y)[vps]⟦
          ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧) := by
      funext q
      rw [Inductive.auxParams, Expr.denote_subst, Expr.instL_subst, Expr.denote_subst,
        ← Expr.map_instL, ← Expr.map_instL,
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y), Expr.instL_instL]
      have hsub₁ : (fun p : Fin st.sig.nparams =>
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            (Expr.var (p.castAdd nOrd)).wkN arity⟧) = stateParams m S ls vps level k Y := by
        funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, Fin.append_left]; exact Fin.append_left _ _ p
      have hsub₂ : (fun p : Fin st.sig.nparams =>
          (candAtoms m ls vps level Y)[vps]⟦InstLevel.inst ls st.params p⟧) =
          stateParams m S ls vps level k Y := by
        funext p; rfl
      rw [hsub₁, hsub₂]
    have hvisEq : (fun i : Fin (aux₁.containerSig.nindices aux₁.sort) =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          ((idxs (i.cast aux₁.nindices_eq)).instSelf st.head){st.levels{ls}}⟧) = vis₀ := by
      funext i; exact (hidx _).symm
    have hst : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
        I_st.sortType st.head (.inr a₁) (st.levels{ls})
          (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
          (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
        m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ (st.levels{ls}))
          (fun q => (candAtoms m ls vps level Y)[vps]⟦
            ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧)
          vis₀) := by
      simp only [Inductive.sortType_inr, Expr.denote]
      rw [hpsEq, hvisEq]
    have hfin : stateFibre m S ls vps level k' Y (fun i => vis₀ (i.cast hidxEq)) =
        m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ (st.levels{ls}))
          (fun q => (candAtoms m ls vps level Y)[vps]⟦
            ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧)
          vis₀) := by
      have h := stateFibre_eq_of_stateEqNoRec m ls vps level hvps hlevel hmatch Y
        (fun i => vis₀ (i.cast hidxEq)) vis₀ (fun _ => rfl)
      dsimp only [NestedState.fam] at h
      rw [← Inductive.auxLevels_instL]
      exact h
    exact hst.trans hfin.symm

include hvalid hlevel in
/-- Monotonicity of every container fibre `stateFibre k X vis` in `X`, proved directly by
well-founded induction on `ZFSet.rank v`. -/
theorem stateFibre_mono (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X Y : ZFSet.{u}} (hXY : X ⊆ Y)
    (hX : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp X (sortKey s.val (encode vis)) ∈ U_ level)
    (hY : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp Y (sortKey s.val (encode vis)) ∈ U_ level) :
    ∀ (v : ZFSet.{u}) (k : Fin nStates) (vis : Slots ((S k).sig.nindices (S k).sort)),
      v ∈ stateFibre m S ls vps level k X vis →
      v ∈ stateFibre m S ls vps level k Y vis := by
  intro v
  induction v using (InvImage.wf ZFSet.rank Ordinal.lt_wf).induction with
  | h v ih =>
    intro k vis hv
    let st := S k
    let I_st := (E₀.get st.head).block
    have hpub := m.sound.inductivePublic st.head (st.levels{ls})
    by_cases h0 : st.sig.nctors st.sort = 0
    · exact absurd (hpub.emptySort st.sort h0 _ vis ▸ hv) (notMem_empty v)
    · have hpos : 0 < st.sig.nctors st.sort := Nat.pos_of_ne_zero h0
      have hnz : I_st.level{st.levels{ls}}.eval ![] ≠ 0 :=
        (hvalid k).level_ne_zero_of_ne_zero hpos (hlevel ▸ Nat.succ_ne_zero _)
      obtain ⟨c, vfds, vrecFds, hctxX, hrecX, htgtX, hvEq⟩ :=
        hpub.posDecode st.sort (stateParams m S ls vps level k X) vis v hnz
          (stateParams_semCtx m S hvalid ls vps level hlevel hvps k X) hv
      have hc := (hvalid k).ctors c
      let nOrd := (st.sig.ctors st.sort c).nfields
      have hctxX_split := (SemCtx.append_iff (Γ := I_st.params{st.levels{ls}})
        (Δ := ((I_st.ctors st.sort c).ordinaryTele){st.levels{ls}})).mp
        (by rwa [← Ctx.instL_append])
      -- Step A: transfer ordinary field typing from `stateParams k X` to `stateParams k Y`
      have hordY : ∀ (len : Nat) (hlen : len ≤ nOrd),
          m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k Y) (fun f : Fin len => vfds (f.castLE hlen)) :
            (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux len hlen){st.levels{ls}} := by
        intro len
        induction len with
        | zero =>
          intro _
          rw [Ctx.instL_append, SemCtx.append_iff]
          exact ⟨stateParams_semCtx m S hvalid ls vps level hlevel hvps k Y, fun f => Fin.elim0 f⟩
        | succ len ihLen =>
          intro hlen
          have hprevY := ihLen (Nat.le_of_succ_le hlen)
          have hprevX : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X)
              (fun f : Fin len => vfds (f.castLE (Nat.le_of_succ_le hlen))) :
              (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux len (Nat.le_of_succ_le hlen)){st.levels{ls}} := by
            rw [Ctx.instL_append, SemCtx.append_iff]
            refine ⟨hctxX_split.1, fun f => ?_⟩
            have hf := hctxX_split.2 (f.castLE (Nat.le_of_succ_le hlen))
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry]
            exact hf
          rw [Ctx.instL_append, SemCtx.append_iff]
          refine ⟨stateParams_semCtx m S hvalid ls vps level hlevel hvps k Y, fun f => ?_⟩
          cases f using Fin.lastCases with
          | cast f' =>
            rw [Ctx.instL_append] at hprevY
            have hf' := (SemCtx.append_iff.mp hprevY).2 f'
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry] at hf' ⊢
            exact hf'
          | last =>
            let f0 : Fin nOrd := ⟨len, hlen⟩
            let vfds_pre : Slots len := fun g => vfds (g.castLE (Nat.le_of_succ_le hlen))
            have hmemX : vfds f0 ∈ m.atoms[Fin.append (stateParams m S ls vps level k X) vfds_pre]⟦
                ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧ := by
              have hf := hctxX_split.2 f0
              rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
              simpa only [Fin.castLE_refl] using hf
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry]
            change vfds f0 ∈ m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds_pre]⟦
              ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧
            have hctx_candX := ctorOrdCtx_semCtx m S ls vps level hvps k X c (Nat.le_of_succ_le hlen) vfds_pre hprevX
            have hctx_candY := ctorOrdCtx_semCtx m S ls vps level hvps k Y c (Nat.le_of_succ_le hlen) vfds_pre hprevY
            cases hch : hc.isChild f0 with
            | false =>
              obtain ⟨ty₀, hconv, _⟩ := hc.ordNonChild f0 hch
              have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
                (candAtoms_hself m ls vps level hlevel X) (hconv.instLevel ls) _ hctx_candX
              have heqY := typeEq_noRec_denote m (candAtoms_map m ls vps level Y)
                (candAtoms_hself m ls vps level hlevel Y) (hconv.instLevel ls) _ hctx_candY
              rw [denote_substParams, ← Expr.map_instL,
                Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
              rw [denote_substParams, ← Expr.map_instL,
                Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heqY
              rw [heqY, ← heqX]
              exact hmemX
            | true =>
              rcases hc.ordChild f0 hch with ⟨arity, tele, _, tgt, indices, hconv, _⟩
              have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
                (candAtoms_hself m ls vps level hlevel X) (hconv.instLevel ls) _ hctx_candX
              have heqY := typeEq_noRec_denote m (candAtoms_map m ls vps level Y)
                (candAtoms_hself m ls vps level hlevel Y) (hconv.instLevel ls) _ hctx_candY
              rw [denote_substParams] at heqX heqY
              rw [heqX, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hmemX
              rw [heqY, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote]
              refine SemTele.mem_pi_of_proj_eq (fn := vfds f0)
                (fun j δ => by
                  rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
                    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
                    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)])
                (fun δ _ happ => ?_) hmemX
              rw [denote_targetSortExpr] at happ ⊢
              have hrank : ZFSet.rank (Aczel.apps (vfds f0) δ) < ZFSet.rank v := by
                rw [hvEq]
                exact lt_of_le_of_lt (rank_aczel_apps_le (vfds f0) δ)
                  (rank_lt_entryValue_ord (tagOf st.sort c) vfds vrecFds f0)
              cases tgt with
              | inl s' =>
                dsimp only at happ ⊢
                rw [candAtoms_here_of_mem m ls vps level s' _ (hX s' _)] at happ
                rw [candAtoms_here_of_mem m ls vps level s' _ (hY s' _)]
                exact mem_fibre.mpr (hXY (mem_fibre.mp happ))
              | inr k' =>
                dsimp only at happ ⊢
                exact ih (Aczel.apps (vfds f0) δ) hrank k' _ happ
      have hctxY : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k Y) vfds :
          (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){st.levels{ls}} := by
        simpa only [Fin.castLE_refl, Ctor.ordinaryTele] using hordY nOrd le_rfl
      -- Step B: transfer recursive fields from `stateParams k X` to `stateParams k Y`
      have hrecY : ∀ r, vrecFds r ∈ m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds]⟦
          ((I_st.ctors st.sort c).recursive r).instantiatedType I_st st.head (st.levels{ls})
            (fun p => .var (p.castAdd nOrd)) Subst.id⟧ := by
        intro r
        have hrX := hrecX r
        simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
          RecField.instantiatedIndices_id] at hrX ⊢
        rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX ⊢
        have hdom_rec (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)) (δ : Slots j.val)
            (hreachX : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
              (Ctx.denote m.atoms ![] ((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take j.val j.isLt.le))
              (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ)) :
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
              Ctx.proj j (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
              Ctx.proj j (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ := by
          revert δ hreachX
          suffices ∀ (n : Nat) (hn : n < (st.sig.ctors st.sort c).recursiveArity r) (δ : Slots n),
              Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
                (Ctx.denote m.atoms ![] ((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take n hn.le))
                (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ) →
              m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
                Ctx.proj ⟨n, hn⟩ (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ =
              m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
                Ctx.proj ⟨n, hn⟩ (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ from
            this j.val j.isLt
          intro n
          induction n using Nat.strongRecOn with
          | ind n ihN =>
            intro hn δ hreachX
            have hdomPrev : ∀ (i : Fin n) (δ' : Slots i.val),
                Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
                  (Ctx.denote m.atoms ![] (((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take n hn.le).take i.val i.isLt.le))
                  (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ') →
                m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ']⟦
                  Ctx.proj i ((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take n hn.le)⟧ =
                m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ']⟦
                  Ctx.proj i ((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take n hn.le)⟧ := by
              intro i δ' hri
              rw [Ctx.take_take'] at hri
              rw [Ctx.take_proj]
              exact ihN i.val i.isLt (Nat.lt_trans i.isLt hn) δ' hri
            have hreachY := (SemTele.reachable_iff_of_proj_eq_reachable hdomPrev δ).mp hreachX
            rw [← Ctx.take_instL] at hreachX hreachY
            have hctx_recX := ctorOrdCtx_recTake_semCtx m S ls vps level hvps k X c r vfds hctxX hn.le δ hreachX
            have hctx_recY := ctorOrdCtx_recTake_semCtx m S ls vps level hvps k Y c r vfds hctxY hn.le δ hreachY
            obtain ⟨b₀, hb₀, _⟩ := hc.recTeleNoHere r ⟨n, hn⟩
            have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
              (candAtoms_hself m ls vps level hlevel X) (hb₀.instLevel ls) _ hctx_recX
            have heqY := typeEq_noRec_denote m (candAtoms_map m ls vps level Y)
              (candAtoms_hself m ls vps level hlevel Y) (hb₀.instLevel ls) _ hctx_recY
            rw [denote_substParams₂, ← Expr.map_instL,
              Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
            rw [denote_substParams₂, ← Expr.map_instL,
              Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heqY
            rw [← Ctx.proj_instL, heqX, ← heqY]
        obtain ⟨k', hk'⟩ := hc.recTarget r
        refine SemTele.mem_pi_of_proj_eq_reachable hdom_rec (fun δ hreachX happ => ?_) hrX
        have hreachY := (SemTele.reachable_iff_of_proj_eq_reachable hdom_rec δ).mp hreachX
        have hreachX' : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] ((((I_st.ctors st.sort c).recursive r).tele.take _ le_rfl){st.levels{ls}}))
            (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ) := by
          rwa [Ctx.take_full]
        have hreachY' : Reachable (· = Fin.append (stateParams m S ls vps level k Y) vfds)
            (Ctx.denote m.atoms ![] ((((I_st.ctors st.sort c).recursive r).tele.take _ le_rfl){st.levels{ls}}))
            (Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ) := by
          rwa [Ctx.take_full]
        have hctx_recX := ctorOrdCtx_recTake_semCtx m S ls vps level hvps k X c r vfds hctxX le_rfl δ hreachX'
        have hctx_recY := ctorOrdCtx_recTake_semCtx m S ls vps level hvps k Y c r vfds hctxY le_rfl δ hreachY'
        rw [Ctx.take_full] at hctx_recX hctx_recY
        obtain ⟨vis_d, hvis_d⟩ := denote_recTargetSort m S ls vps level hvps hlevel k c r k' hk' X vfds δ
        have hidxEq (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))) :
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
              ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}}⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
              ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}}⟧ := by
          obtain ⟨r₀, T, hr₀⟩ := hc.recIdxNoHere r i
          have heqX := (soundness_noRec m (candAtoms_map m ls vps level X)
            (candAtoms_hself m ls vps level hlevel X) (hr₀.instLevel ls) _ hctx_recX).eq
          have heqY := (soundness_noRec m (candAtoms_map m ls vps level Y)
            (candAtoms_hself m ls vps level hlevel Y) (hr₀.instLevel ls) _ hctx_recY).eq
          rw [denote_substParams₂, ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
          rw [denote_substParams₂, ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heqY
          exact heqX.trans heqY.symm
        have hsimpX : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
            I_st.sortType st.head ((st.sig.ctors st.sort c).recursiveTarget r) (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN ((st.sig.ctors st.sort c).recursiveArity r))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}})⟧ =
            stateFibre m S ls vps level k' X vis_d := hvis_d X (fun _ => rfl)
        have hsimpY : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
            I_st.sortType st.head ((st.sig.ctors st.sort c).recursiveTarget r) (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN ((st.sig.ctors st.sort c).recursiveArity r))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}})⟧ =
            stateFibre m S ls vps level k' Y vis_d := hvis_d Y hidxEq
        rw [hsimpX] at happ
        rw [hsimpY]
        have hrank : ZFSet.rank (Aczel.apps (vrecFds r) δ) < ZFSet.rank v := by
          rw [hvEq]
          exact lt_of_le_of_lt (rank_aczel_apps_le (vrecFds r) δ)
            (rank_lt_entryValue_rec (tagOf st.sort c) vfds vrecFds r)
        exact ih (Aczel.apps (vrecFds r) δ) hrank k' vis_d happ
      -- Step C: target indices agree between X and Y
      have htgtY : (fun i => m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds]⟦
          ((I_st.ctors st.sort c).targetIndices i){st.levels{ls}}⟧) = vis := by
        have hctx_candX := ctorOrdCtx_semCtx m S ls vps level hvps k X c le_rfl vfds hctxX
        have hctx_candY := ctorOrdCtx_semCtx m S ls vps level hvps k Y c le_rfl vfds hctxY
        funext i
        obtain ⟨ti₀, T, hti₀⟩ := hc.targetNoHere i
        have heqX := (soundness_noRec m (candAtoms_map m ls vps level X)
          (candAtoms_hself m ls vps level hlevel X) (hti₀.instLevel ls) _ hctx_candX).eq
        have heqY := (soundness_noRec m (candAtoms_map m ls vps level Y)
          (candAtoms_hself m ls vps level hlevel Y) (hti₀.instLevel ls) _ hctx_candY).eq
        rw [denote_substParams, ← Expr.map_instL,
          Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
        rw [denote_substParams, ← Expr.map_instL,
          Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heqY
        exact heqY.trans (heqX.symm.trans (htgtX i))
      -- Step D: apply `ctor_mem` + `ctorPack` at `stateParams k Y`
      have hctor := hpub.ctor_mem st.sort c (stateParams m S ls vps level k Y) vfds vrecFds hctxY hrecY
      rw [hpub.ctorPack st.sort c (stateParams m S ls vps level k Y) vfds vrecFds hnz hctxY hrecY,
        htgtY, ← hvEq] at hctor
      exact hctor

/-- Argument set for primary constructor `(s, c)` under candidate table `X`. -/
noncomputable def primArgSet (I : Inductive ζ₀ ι) (X : ZFSet.{u})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ZFSet.{u} :=
  SemTele.sigma
    (fun γ => tupleSet fun r : Fin (ι.ctors s c).nrecFields =>
      (candAtoms m ls vps level X)[γ]⟦
        (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
          (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧)
    (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})) vps

/-- Target index key of packed argument `vargs` for primary constructor `(s, c)`. -/
noncomputable def primTargetKey (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vargs : ZFSet.{u}) : ZFSet.{u} :=
  sortKey s.val (encode fun i : Fin (ι.nindices s) =>
    m.atoms[(Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps vargs]⟦
      ((I.ctors s c).targetIndices i){ls}⟧)

/-- One step of the primary inductive fixed-point operator `Φ`. -/
noncomputable def primaryStep (I : Inductive ζ₀ ι) (X : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ range fun s : Fin ι.nsorts =>
    ⋃₀ range fun c : Fin (ι.nctors s) =>
      image (fun vargs => pair (primTargetKey m ls vps I s c vargs) (entryValue (tagOf s c) vargs))
        (primArgSet m ls vps level I X s c)

theorem mem_primArgSet {X : ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {vargs : ZFSet.{u}}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    vargs ∈ primArgSet m ls vps level I X s c ↔
      ∃ (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
        (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
        (∀ r, vrecFds r ∈ (candAtoms m ls vps level X)[Fin.append vps vfds]⟦
          (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
            (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
        vargs = packFin vfds (tuple vrecFds) := by
  unfold primArgSet
  rw [SemTele.mem_sigma]
  constructor
  · rintro ⟨hreach, htail, hpack⟩
    obtain ⟨hrecs, htup⟩ := mem_tupleSet.mp htail
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    let vfds : Slots (ι.ctors s c).nfields := fun f => Δ.values vps vargs (Fin.natAdd ι.nparams f)
    let vrecFds : Slots (ι.ctors s c).nrecFields := tupleValues _ (Δ.tail vargs)
    have hvals : Δ.values vps vargs = Fin.append vps vfds := Δ.values_eq_append vps vargs
    refine ⟨vfds, vrecFds, ?_, ?_, ?_⟩
    · rw [Ctx.instL_append]
      have h' : Reachable (· = vps) Δ (Fin.append vps vfds) := hvals ▸ hreach
      rw [SemCtx.append_iff]
      refine ⟨hvps, fun f => ?_⟩
      have hm := (Realizes.denote.reachable_iff _).mp h' |>.2 (Fin.natAdd ι.nparams f) (Nat.le_add_right _ _)
      rw [Fin.append_right] at hm
      change vfds f ∈ m.atoms[fun x : Fin (ι.nparams + f.val) =>
          Fin.append vps vfds (x.castLE (by omega))]⟦
            ((I.ctors s c).ordinaryTele{ls}).entry (Nat.le_add_right _ _) (by omega)⟧ at hm
      rw [← Ctx.proj_eq_entry] at hm
      have hcast : (fun x : Fin (ι.nparams + f.val) => Fin.append vps vfds (x.castLE (by omega))) =
          Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le)) := by
        funext x
        cases x using Fin.addCases with
        | left p =>
          change Fin.append vps vfds (p.castAdd _) = _
          rw [Fin.append_left, Fin.append_left]
        | right g =>
          have h : ((Fin.natAdd ι.nparams g).castLE (by omega) : Fin (ι.nparams + (ι.ctors s c).nfields)) =
              Fin.natAdd ι.nparams (g.castLE f.isLt.le) := by ext; simp
          rw [h, Fin.append_right, Fin.append_right]
      rwa [hcast] at hm
    · intro r
      have hr := hrecs r
      rw [hvals] at hr
      exact hr
    · rw [← hpack, ← htup, hvals, SemTele.pack_eq_packFin]
  · rintro ⟨vfds, vrecFds, hctx, hrecs, rfl⟩
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hpackEq : packFin vfds (tuple vrecFds) = Δ.pack (Fin.append vps vfds) (tuple vrecFds) :=
      (SemTele.pack_eq_packFin Δ vps vfds (tuple vrecFds)).symm
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, ← hpackEq] at hvp
    have htailEq : Δ.tail (packFin vfds (tuple vrecFds)) = tuple vrecFds := by
      rw [hpackEq, SemTele.tail_pack]
    refine ⟨?_, ?_, ?_⟩
    · rw [hvals]
      exact SemCtx.reachable_denote (Ctx.instL_append .. ▸ hctx)
    · rw [hvals, htailEq]
      exact tuple_mem_tupleSet hrecs
    · rw [hvals, htailEq, SemTele.pack_eq_packFin]

theorem mem_primaryStep {X : ZFSet.{u}} {z : ZFSet.{u}}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    z ∈ primaryStep m ls vps level I X ↔
      ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
        (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
        (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
        (∀ r, vrecFds r ∈ (candAtoms m ls vps level X)[Fin.append vps vfds]⟦
          (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
            (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
        z = pair
          (sortKey s.val (encode fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧))
          (entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) := by
  unfold primaryStep
  constructor
  · intro hz
    obtain ⟨A, hA, hzA⟩ := mem_sUnion.mp hz
    obtain ⟨s, rfl⟩ := mem_range.mp hA
    obtain ⟨B, hB, hzB⟩ := mem_sUnion.mp hzA
    obtain ⟨c, rfl⟩ := mem_range.mp hB
    obtain ⟨vargs, hvargs, rfl⟩ := mem_image.mp hzB
    obtain ⟨vfds, vrecFds, hctx, hrecs, rfl⟩ := (mem_primArgSet m ls vps level hvps).mp hvargs
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, SemTele.pack_eq_packFin] at hvp
    refine ⟨s, c, vfds, vrecFds, hctx, hrecs, ?_⟩
    unfold primTargetKey
    rw [show (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps (packFin vfds (tuple vrecFds)) =
        Fin.append vps vfds from hvals]
  · rintro ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, SemTele.pack_eq_packFin] at hvp
    refine mem_sUnion.mpr ⟨_, mem_range.mpr ⟨s, rfl⟩,
      mem_sUnion.mpr ⟨_, mem_range.mpr ⟨c, rfl⟩, mem_image.mpr ?_⟩⟩
    refine ⟨packFin vfds (tuple vrecFds), (mem_primArgSet m ls vps level hvps).mpr ⟨vfds, vrecFds, hctx, hrecs, rfl⟩, ?_⟩
    unfold primTargetKey
    rw [show (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps (packFin vfds (tuple vrecFds)) =
        Fin.append vps vfds from hvals]

include hvalid hlevel in
/-- Monotonicity of `primaryStep` on `U_ level`-fibred tables. -/
theorem primaryStep_mono
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X Y : ZFSet.{u}} (hXY : X ⊆ Y)
    (hX : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp X (sortKey s.val (encode vis)) ∈ U_ level)
    (hY : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp Y (sortKey s.val (encode vis)) ∈ U_ level) :
    primaryStep m ls vps level I X ⊆ primaryStep m ls vps level I Y := by
  intro z hz
  obtain ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩ := (mem_primaryStep m ls vps level hvps).mp hz
  refine (mem_primaryStep m ls vps level hvps).mpr ⟨s, c, vfds, vrecFds, hctx, fun r => ?_, rfl⟩
  have hrX := hrecs r
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
    RecField.instantiatedIndices_id] at hrX ⊢
  rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX ⊢
  refine SemTele.mem_pi_of_proj_eq (fn := vrecFds r)
    (fun j δ => by
      simp only [Inductive.map, Ctor.map, RecField.map]
      rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)])
    (fun δ _ happ => ?_) hrX
  let γ := Fin.append (Fin.append vps vfds) δ
  have hidxEq (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r))) :
      (candAtoms m ls vps level X)[γ]⟦
        ((((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here)){ls}⟧ =
      (candAtoms m ls vps level Y)[γ]⟦
        ((((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here)){ls}⟧ := by
    obtain ⟨e₀, he₀⟩ := hrecIdx s c r i
    have hmap : (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here) =
        e₀.map (.step .refl) := by
      change ((((I.ctors s c).recursive r).indices i).mapHead
        ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here = _
      rw [Expr.instSelf_liftSelf_step, he₀]
    rw [hmap, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)]
  suffices ∀ (tgt : ι.SortIdx)
      (idxs : Fin (ι.allNindices tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
      (∀ i, (candAtoms m ls vps level X)[γ]⟦(idxs i){ls}⟧ = (candAtoms m ls vps level Y)[γ]⟦(idxs i){ls}⟧) →
      Aczel.apps (vrecFds r) δ ∈ (candAtoms m ls vps level X)[γ]⟦
        (I.map (.step .refl)).sortType .here tgt ls
          (fun p => (Expr.var (p.castAdd _)).wkN _) (fun i => (idxs i){ls})⟧ →
      Aczel.apps (vrecFds r) δ ∈ (candAtoms m ls vps level Y)[γ]⟦
        (I.map (.step .refl)).sortType .here tgt ls
          (fun p => (Expr.var (p.castAdd _)).wkN _) (fun i => (idxs i){ls})⟧ from
    this ((ι.ctors s c).recursiveTarget r)
      (fun i => ((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here) hidxEq happ
  intro tgt idxs hidxEq' happ'
  cases tgt with
  | inl s' =>
    have hpsX : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level X)[γ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
      funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
    have hpsY : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level Y)[γ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
      funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
    simp only [Inductive.sortType_inl, Expr.denote, hpsX, hpsY] at happ' ⊢
    have hvis : (fun i => (candAtoms m ls vps level X)[γ]⟦(idxs i){ls}⟧) =
        (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs i){ls}⟧) :=
      funext fun i => hidxEq' i
    rw [hvis] at happ'
    rw [candAtoms_here_of_mem m ls vps level s' _ (hX s' _)] at happ'
    rw [candAtoms_here_of_mem m ls vps level s' _ (hY s' _)]
    exact mem_fibre.mpr (hXY (mem_fibre.mp happ'))
  | inr a =>
    have hpsEq (Z : ZFSet.{u}) : (fun q : Fin (I.auxSorts a).containerSig.nparams =>
        (candAtoms m ls vps level Z)[γ]⟦
          (I.map (.step .refl)).auxParams .here a ls
            (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧) =
        (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧) := by
      funext q
      have h1 : (I.map (.step .refl)).auxParams .here a ls
          (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q =
          (((I.auxSorts a).params q){ls}).subst
            (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) := by
        change (((((I.auxSorts a).params q).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here){ls}).subst _ = _
        rw [Expr.instSelf_liftSelf_step]
      rw [h1, Expr.denote_subst]
      have hsub : (fun p : Fin ι.nparams => (candAtoms m ls vps level Z)[γ]⟦
          (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)⟧) = vps := by
        funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
      rw [hsub]
    have hvis : (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
        (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧) =
        (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧) :=
      funext fun i => hidxEq' _
    simp only [Inductive.sortType_inr, Expr.denote] at happ' ⊢
    change Aczel.apps (vrecFds r) δ ∈ candAtoms m ls vps level X
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q : Fin (I.auxSorts a).containerSig.nparams =>
            (candAtoms m ls vps level X)[γ]⟦(I.map (.step .refl)).auxParams .here a ls
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧)
          (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
            (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) at happ'
    change Aczel.apps (vrecFds r) δ ∈ candAtoms m ls vps level Y
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q : Fin (I.auxSorts a).containerSig.nparams =>
            (candAtoms m ls vps level Y)[γ]⟦(I.map (.step .refl)).auxParams .here a ls
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧)
          (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
            (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧))
    rw [hpsEq X, hvis] at happ'
    rw [hpsEq Y]
    have hidxA : (S (auxIdx a)).sig.nindices (S (auxIdx a)).sort =
        (I.auxSorts a).containerSig.nindices (I.auxSorts a).sort := (haux a).nindices_eq
    let visA : Slots ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort) :=
      fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs ((i.cast hidxA).cast (I.auxSorts a).nindices_eq)){ls}⟧
    have hmapZ (Z : ZFSet.{u}) : candAtoms m ls vps level Z
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧)
          (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) =
        stateFibre m S ls vps level (auxIdx a) Z visA := by
      have hstep := congrFun (candAtoms_map m ls vps level Z)
        (.ind (I.auxSorts a).head (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧)
          (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧))
      have hstEq := stateFibre_eq_of_stateEqNoRec m ls vps level hvps hlevel (haux a) Z visA
        (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)
        (fun _ => rfl)
      exact hstep.trans hstEq.symm
    rw [hmapZ X] at happ'
    rw [hmapZ Y]
    exact stateFibre_mono m S hvalid ls vps level hlevel hvps hXY hX hY _ (auxIdx a) visA happ'

/-! ## Section 3: Closed universe set `W ∈ U_ level` via `WType` -/

/-- Guard every domain of a semantic telescope into `U_ level`. -/
noncomputable def guardTele (level : Nat) {a : Nat} : {b : Nat} → SemTele.{u} a b → SemTele.{u} a b
  | _, .nil => .nil
  | _, .snoc Δ d => (guardTele level Δ).snoc (fun γ => guardU level (d γ))

theorem guardTele_domsIn (level : Nat) {a b : Nat} (Δ : SemTele.{u} a b) :
    (guardTele level Δ).DomsIn level := by
  induction Δ with
  | nil => exact .nil
  | snoc Δ d ih => exact .snoc ih (fun γ => guardU_mem_type level (d γ))

/-- Every reachable domain of `Δ` lies in `U_ level`. -/
def SemTele.DomsMemAt (level : Nat) {a : Nat} (reach : Slots.{u} a → Prop) :
    {b : Nat} → SemTele.{u} a b → Prop
  | _, .nil => True
  | _, .snoc Δ d => SemTele.DomsMemAt level reach Δ ∧ ∀ γ, Reachable reach Δ γ → d γ ∈ U_ level

theorem guardTele_reachable_iff {level a b : Nat} {Δ : SemTele.{u} a b}
    {reach : Slots.{u} a → Prop} (hmem : SemTele.DomsMemAt level reach Δ) (s : Slots.{u} b) :
    Reachable reach (guardTele level Δ) s ↔ Reachable reach Δ s := by
  induction Δ with
  | nil => exact Iff.rfl
  | snoc Δ d ih =>
    obtain ⟨hmemΔ, hd⟩ := hmem
    constructor
    · intro h
      have hinit := (ih hmemΔ (Fin.init s)).mp (Reachable.init h)
      have hlast := Reachable.last h
      rw [guardU_eq_of_mem (hd _ hinit)] at hlast
      exact .snoc hinit hlast
    · intro h
      have hinit := Reachable.init h
      have hlast := Reachable.last h
      refine .snoc ((ih hmemΔ (Fin.init s)).mpr hinit) ?_
      rwa [guardU_eq_of_mem (hd _ hinit)]

theorem guardTele_lam_eq {level a b : Nat} {Δ : SemTele.{u} a b}
    {base : Slots.{u} a} (hmem : SemTele.DomsMemAt level (· = base) Δ) (f : Dom.{u} b) :
    SemTele.lam f (guardTele level Δ) base = SemTele.lam f Δ base := by
  induction Δ with
  | nil => rfl
  | snoc Δ d ih =>
    obtain ⟨hmemΔ, hd⟩ := hmem
    change SemTele.lam (fun γ => Aczel.lam (guardU level (d γ)) fun x => f (γ.snoc x))
        (guardTele level Δ) base =
      SemTele.lam (fun γ => Aczel.lam (d γ) fun x => f (γ.snoc x)) Δ base
    rw [ih hmemΔ]
    exact SemTele.fold_congr Δ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) base fun γ hγ => by
      rw [guardU_eq_of_mem (hd γ hγ)]

/-- Strip child-field slots to `∅` for parameter- and child-independent `WType` branching. -/
def stripChildren {nOrd : Nat} (isChild : Fin nOrd → Bool) (vfds : Slots.{u} nOrd) : Slots.{u} nOrd :=
  fun f => if isChild f then ∅ else vfds f

theorem stripChildren_agree {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (vfds : Slots.{u} nOrd) (k extra : Nat) (hk : k ≤ nOrd)
    (vd : Slots.{u} extra) (v : Fin (ι.nparams + k + extra))
    (havoid : childAvoidMask (ι := ι) isChild k extra hk v = false) :
    Fin.append (Fin.append vps (fun g : Fin k => vfds (g.castLE hk))) vd v =
    Fin.append (Fin.append vps (fun g : Fin k => stripChildren isChild vfds (g.castLE hk))) vd v := by
  cases v using Fin.addCases with
  | left u =>
    rw [Fin.append_left, Fin.append_left]
    cases u using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]
    | right g =>
      rw [Fin.append_right, Fin.append_right]
      unfold childAvoidMask at havoid
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.le_add_right, dite_true,
        Nat.add_lt_add_iff_left, g.isLt, Nat.add_sub_cancel_left] at havoid
      have hcl : (⟨g.val, by omega⟩ : Fin nOrd) = g.castLE hk := rfl
      rw [hcl] at havoid
      unfold stripChildren
      simp [havoid]
  | right j => rw [Fin.append_right, Fin.append_right]

/-- Guarded primary ordinary field telescope. -/
noncomputable def primOrdGuard (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    SemTele.{u} ι.nparams (ι.nparams + (ι.ctors s c).nfields) :=
  guardTele level (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls}))

/-- Guarded primary recursive-field binder telescope. -/
noncomputable def primRecGuard (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (r : Fin (ι.ctors s c).nrecFields) :
    SemTele.{u} (ι.nparams + (ι.ctors s c).nfields)
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) :=
  guardTele level (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls}))

/-- Guarded stripped-ordinary telescope for container state `(k, c)`. -/
noncomputable def stateOrdGuardAux (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort)) :
    (len : Nat) → (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields) →
    SemTele.{u} ι.nparams (ι.nparams + len)
  | 0, _ => .nil
  | len + 1, hlen =>
    let hc := (hvalid k).ctors c
    let f : Fin ((S k).sig.ctors (S k).sort c).nfields := ⟨len, hlen⟩
    let prev := stateOrdGuardAux k c len (Nat.le_of_succ_le hlen)
    if hch : hc.isChild f = false then
      let ty₀ := (hc.ordNonChild f hch).choose
      prev.snoc (fun γ => guardU level m.atoms[γ]⟦ty₀{ls}⟧)
    else
      prev.snoc (fun _ => {∅})

noncomputable def stateOrdGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort)) :
    SemTele.{u} ι.nparams (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields) :=
  stateOrdGuardAux m S hvalid ls level k c _ le_rfl

theorem stateOrdGuardAux_domsIn (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields) :
    (stateOrdGuardAux m S hvalid ls level k c len hlen).DomsIn level := by
  induction len with
  | zero => exact .nil
  | succ len ih =>
    unfold stateOrdGuardAux
    dsimp only
    split
    · exact .snoc (ih _) (fun γ => guardU_mem_type level _)
    · exact .snoc (ih _) (fun _ => singleton_mem_type empty_mem_type)

/-- Guarded binder telescope for a live child field `f` of `(k, c)`. -/
noncomputable def childGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (f : Fin ((S k).sig.ctors (S k).sort c).nfields)
    (hch : ((hvalid k).ctors c).isChild f = true) :
    SemTele.{u} (ι.nparams + f.val)
      (ι.nparams + f.val + (((hvalid k).ctors c).ordChild f hch).arity) :=
  guardTele level (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild f hch).tele{ls}))

/-- Guarded binder telescope for a recursive field `r` of container constructor `(k, c)`. -/
noncomputable def stateRecGuardAux (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) :
    (len : Nat) → (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r) →
    SemTele.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields)
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields + len)
  | 0, _ => .nil
  | len + 1, hlen =>
    let hc := (hvalid k).ctors c
    let j : Fin (((S k).sig.ctors (S k).sort c).recursiveArity r) := ⟨len, hlen⟩
    let b₀ := (hc.recTeleNoHere r j).choose
    (stateRecGuardAux k c r len (Nat.le_of_succ_le hlen)).snoc (fun γ => guardU level m.atoms[γ]⟦b₀{ls}⟧)

noncomputable def stateRecGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) :
    SemTele.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields)
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields +
        ((S k).sig.ctors (S k).sort c).recursiveArity r) :=
  stateRecGuardAux m S hvalid ls level k c r _ le_rfl

theorem stateRecGuardAux_domsIn (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r) :
    (stateRecGuardAux m S hvalid ls level k c r len hlen).DomsIn level := by
  induction len with
  | zero => exact .nil
  | succ len ih => exact .snoc (ih _) (fun γ => guardU_mem_type level _)

/-- Shapes of constructor nodes generating the closed `U_ level` set `W`. -/
inductive NodeShape (I : Inductive ζ₀ ι) : Type (u + 1)
  | prim (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ord : { γ : Slots.{u} (ι.nparams + (ι.ctors s c).nfields) //
        Reachable (· = vps) (primOrdGuard m ls level I s c) γ })
  | state (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
      (ord : { γ : Slots.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields) //
        Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ })

/-- Recursive child branches of a constructor node shape. -/
def NodeBranch (I : Inductive ζ₀ ι) : NodeShape m S hvalid ls vps level I → Type (u + 1)
  | .prim s c ord =>
      (r : Fin (ι.ctors s c).nrecFields) ×
        { d : Slots.{u} (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) //
          Reachable (· = ord.1) (primRecGuard m ls level I s c r) d }
  | .state k c ord =>
      let hc := (hvalid k).ctors c
      Sum
        ((f : { f : Fin ((S k).sig.ctors (S k).sort c).nfields //
            ∃ hch : hc.isChild f = true, NestedTarget.isLive S (hc.ordChild f hch).target }) ×
          { d : Slots.{u} (ι.nparams + f.1.val + (hc.ordChild f.1 f.2.1).arity) //
            Reachable (· = fun v => ord.1 (v.castLE (by omega)))
              (childGuard m S hvalid ls level k c f.1 f.2.1) d })
        ((r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) ×
          { d : Slots.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields +
              ((S k).sig.ctors (S k).sort c).recursiveArity r) //
            Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d })

theorem nodeShape_small_and_card (I : Inductive ζ₀ ι) :
    Small.{u} (NodeShape m S hvalid ls vps level I) ∧
    Cardinal.mk (NodeShape m S hvalid ls vps level I) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hreg : (Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level)).IsRegular := hκ.isRegular.lift
  have hsmallBase {a : Nat} (δ : Slots.{u} a) : Small.{u} { x : Slots.{u} a // x = δ } :=
    small_of_injective (f := fun _ => PUnit.unit) fun x y _ => Subtype.ext (x.2.trans y.2.symm)
  have hbase {a : Nat} (δ : Slots.{u} a) :
      Cardinal.mk { x : Slots.{u} a // x = δ } < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  let e : NodeShape m S hvalid ls vps level I ≃
      Sum
        ((s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
          { γ // Reachable (· = vps) (primOrdGuard m ls level I s c) γ })
        ((k : Fin nStates) × (c : Fin ((S k).sig.nctors (S k).sort)) ×
          { γ // Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ }) :=
    { toFun := fun
        | .prim s c ord => .inl ⟨s, c, ord⟩
        | .state k c ord => .inr ⟨k, c, ord⟩
      invFun := fun
        | .inl ⟨s, c, ord⟩ => .prim s c ord
        | .inr ⟨k, c, ord⟩ => .state k c ord
      left_inv := fun | .prim _ _ _ => rfl | .state _ _ _ => rfl
      right_inv := fun | .inl ⟨_, _, _⟩ => rfl | .inr ⟨_, _, _⟩ => rfl }
  have hsmallReach {a b : Nat} (Δ : SemTele.{u} a b) (δ : Slots.{u} a) :
      Small.{u} { γ // Reachable (· = δ) Δ γ } :=
    @Reachable.small a b (· = δ) Δ (hsmallBase δ)
  have hfinLt {α : Type} [Finite α] :
      Cardinal.lift.{u + 1, 0} (Cardinal.mk α) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) :=
    lt_of_lt_of_le (by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_lt.{0, u + 1}.mpr (Cardinal.lt_aleph0_of_finite α)) hreg.aleph0_le
  have hcard : Cardinal.mk (NodeShape m S hvalid ls vps level I) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_congr e, Cardinal.mk_sum]
    apply Cardinal.add_lt_of_lt hreg.aleph0_le
    · simp only [Cardinal.mk_sigma, Cardinal.lift_id]
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun s => ?_
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun c => ?_
      exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase vps)
    · simp only [Cardinal.mk_sigma, Cardinal.lift_id]
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun k => ?_
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun c => ?_
      exact Reachable.card_lt hκ (stateOrdGuardAux_domsIn m S hvalid ls level k c _ le_rfl) (hbase vps)
  have hsmall : Small.{u} (NodeShape m S hvalid ls vps level I) := by
    have h1 : Small.{u} ((s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
        { γ // Reachable (· = vps) (primOrdGuard m ls level I s c) γ }) :=
      @small_sigma _ _ _ (fun s => @small_sigma _ _ _ (fun c => hsmallReach _ vps))
    have h2 : Small.{u} ((k : Fin nStates) × (c : Fin ((S k).sig.nctors (S k).sort)) ×
        { γ // Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ }) :=
      @small_sigma _ _ _ (fun k => @small_sigma _ _ _ (fun c => hsmallReach _ vps))
    have : Small.{u} _ := @small_sum _ _ h1 h2
    exact small_of_injective e.injective
  exact ⟨hsmall, hcard⟩

theorem nodeBranch_small_and_card (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I) :
    Small.{u} (NodeBranch m S hvalid ls vps level I sh) ∧
    Cardinal.mk (NodeBranch m S hvalid ls vps level I sh) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hreg : (Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level)).IsRegular := hκ.isRegular.lift
  have hsmallBase {a : Nat} (δ : Slots.{u} a) : Small.{u} { x : Slots.{u} a // x = δ } :=
    small_of_injective (f := fun _ => PUnit.unit) fun x y _ => Subtype.ext (x.2.trans y.2.symm)
  have hsmallReach {a b : Nat} (Δ : SemTele.{u} a b) (δ : Slots.{u} a) :
      Small.{u} { γ // Reachable (· = δ) Δ γ } :=
    @Reachable.small a b (· = δ) Δ (hsmallBase δ)
  have hbase {a : Nat} (δ : Slots.{u} a) :
      Cardinal.mk { x : Slots.{u} a // x = δ } < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  have hfinLt {α : Type} [Finite α] :
      Cardinal.lift.{u + 1, 0} (Cardinal.mk α) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) :=
    lt_of_lt_of_le (by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_lt.{0, u + 1}.mpr (Cardinal.lt_aleph0_of_finite α)) hreg.aleph0_le
  cases sh with
  | prim s c ord =>
    dsimp only [NodeBranch]
    refine ⟨@small_sigma _ _ _ (fun r => hsmallReach _ ord.1), ?_⟩
    simp only [Cardinal.mk_sigma]
    refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun r => ?_
    exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase ord.1)
  | state k c ord =>
    dsimp only [NodeBranch]
    have h1 : Small.{u} ((f : { f : Fin ((S k).sig.ctors (S k).sort c).nfields //
        ∃ hch : ((hvalid k).ctors c).isChild f = true,
          NestedTarget.isLive S (((hvalid k).ctors c).ordChild f hch).target }) ×
        { d // Reachable (· = fun v => ord.1 (v.castLE (by omega)))
          (childGuard m S hvalid ls level k c f.1 f.2.1) d }) :=
      @small_sigma _ _ _ (fun _ => hsmallReach _ _)
    have h2 : Small.{u} ((r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) ×
        { d // Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d }) :=
      @small_sigma _ _ _ (fun _ => hsmallReach _ ord.1)
    refine ⟨@small_sum _ _ h1 h2, ?_⟩
    simp only [Cardinal.mk_sum]
    apply Cardinal.add_lt_of_lt hreg.aleph0_le
    · simp only [Cardinal.mk_sigma, Cardinal.lift_id]
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun f => ?_
      exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase _)
    · simp only [Cardinal.mk_sigma, Cardinal.lift_id]
      refine Cardinal.sum_lt_lift_of_isRegular.{0, u + 1} hreg hfinLt fun r => ?_
      exact Reachable.card_lt hκ (stateRecGuardAux_domsIn m S hvalid ls level k c r _ le_rfl) (hbase ord.1)

/-- Shrunk `WType` alpha/beta family living in `Type u` for `hκ.wType_lt`. -/
noncomputable abbrev WAlpha (I : Inductive ζ₀ ι) : Type u :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  Shrink.{u} (NodeShape m S hvalid ls vps level I)

noncomputable abbrev WBeta (I : Inductive ζ₀ ι) (a : WAlpha m S hvalid ls vps level I) : Type u :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
  letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
  Shrink.{u} (NodeBranch m S hvalid ls vps level I sh)

/-- Evaluate a `WType` node directly into a packed constructor value. -/
noncomputable def evalNode (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  match sh with
  | .prim s c ord =>
      let vfds : Slots (ι.ctors s c).nfields := fun f => ord.1 (Fin.natAdd ι.nparams f)
      let vrecFds : Slots (ι.ctors s c).nrecFields := fun r =>
        (primRecGuard m ls level I s c r).lam
          (fun d => if h : Reachable (· = ord.1) (primRecGuard m ls level I s c r) d then
            ch ⟨r, ⟨d, h⟩⟩ else ∅) ord.1
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds))
  | .state k c ord =>
      let hc := (hvalid k).ctors c
      let vfds : Slots ((S k).sig.ctors (S k).sort c).nfields := fun f =>
        if hch : hc.isChild f = true then
          if hlive : NestedTarget.isLive S (hc.ordChild f hch).target then
            (childGuard m S hvalid ls level k c f hch).lam
              (fun d => if hd : Reachable (· = fun v => ord.1 (v.castLE (by omega)))
                  (childGuard m S hvalid ls level k c f hch) d then
                ch (.inl ⟨⟨f, hch, hlive⟩, ⟨d, hd⟩⟩) else ∅)
              (fun v => ord.1 (v.castLE (by omega)))
          else ∅
        else ord.1 (Fin.natAdd ι.nparams f)
      let vrecFds : Slots ((S k).sig.ctors (S k).sort c).nrecFields := fun r =>
        (stateRecGuard m S hvalid ls level k c r).lam
          (fun d => if hd : Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d then
            ch (.inr ⟨r, ⟨d, hd⟩⟩) else ∅) ord.1
      entryValue (tagOf (S k).sort c) (packFin vfds (tuple vrecFds))

/-- Evaluate a `WType` tree into `ZFSet.{u}`. -/
noncomputable def evalTree (I : Inductive ζ₀ ι) :
    WType (WBeta m S hvalid ls vps level I) → ZFSet.{u} :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  WType.elim _ fun ⟨a, sub⟩ =>
    let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
    letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
    evalNode m S hvalid ls vps level I sh fun b =>
      sub (equivShrink (NodeBranch m S hvalid ls vps level I sh) b)

theorem evalNode_mem_type (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u})
    (hch : ∀ b, ch b ∈ U_ level) :
    evalNode m S hvalid ls vps level I sh ch ∈ U_ level := by
  classical
  have hord_mem {a k : Nat} {Δ : SemTele.{u} a (a + k)} (hdoms : Δ.DomsIn level)
      {base : Slots.{u} a} {γ : Slots.{u} (a + k)} (hreach : Reachable (· = base) Δ γ)
      (f : Fin k) : γ (Fin.natAdd a f) ∈ U_ level := by
    induction k with
    | zero => exact Fin.elim0 f
    | succ k ih =>
      cases Δ with
      | snoc Δ d =>
        have .snoc hdomsΔ hd := hdoms
        cases f using Fin.lastCases with
        | last =>
          exact mem_type_of_mem (hd (Fin.init γ)) (Reachable.last hreach)
        | cast f' =>
          have h := ih hdomsΔ (Reachable.init hreach) f'
          simpa [Fin.init] using h
  cases sh with
  | prim s c ord =>
    unfold evalNode
    refine pair_mem_type (numeral_mem_type level _)
      (packFin_mem_type (fun f => hord_mem (guardTele_domsIn level _) ord.2 f)
        (tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun r => ?_))
    refine SemTele.lam_mem_type (guardTele_domsIn level _) fun d hd => ?_
    have hd' : Reachable (· = ord.1) (primRecGuard m ls level I s c r) d := hd
    rw [dite_eq_left hd']
    exact hch _
  | state k c ord =>
    unfold evalNode
    refine pair_mem_type (numeral_mem_type level _)
      (packFin_mem_type (fun f => ?_)
        (tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun r => ?_))
    · split
      · split
        · refine SemTele.lam_mem_type (guardTele_domsIn level _) fun d hd => ?_
          have hd' : Reachable (· = fun v => ord.1 (v.castLE (by omega)))
              (childGuard m S hvalid ls level k c f _) d := hd
          rw [dite_eq_left hd']
          exact hch _
        · exact empty_mem_type
      · exact hord_mem (stateOrdGuardAux_domsIn m S hvalid ls level k c _ le_rfl) ord.2 f
    · refine SemTele.lam_mem_type (stateRecGuardAux_domsIn m S hvalid ls level k c r _ le_rfl) fun d hd => ?_
      have hd' : Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d := hd
      rw [dite_eq_left hd']
      exact hch _

theorem evalTree_mem_type (I : Inductive ζ₀ ι) (t : WType (WBeta m S hvalid ls vps level I)) :
    evalTree m S hvalid ls vps level I t ∈ U_ level := by
  induction t with
  | mk a sub ih =>
    exact evalNode_mem_type m S hvalid ls vps level I _ _ fun b => ih _

/-- The single `WType`-generated closed set `W ∈ U_ level` containing all container and primary values. -/
noncomputable def closedSet (I : Inductive ζ₀ ι) : ZFSet.{u} :=
  range (evalTree m S hvalid ls vps level I)

theorem closedSet_mem_type (I : Inductive ζ₀ ι) :
    closedSet m S hvalid ls vps level I ∈ U_ level := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have := (nodeShape_small_and_card m S hvalid ls vps level I).1
  have hαLift : Cardinal.lift.{u + 1} (Cardinal.mk (WAlpha m S hvalid ls vps level I)) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    have h := (nodeShape_small_and_card m S hvalid ls vps level I).2
    rwa [Cardinal.lift_mk_shrink'' (NodeShape m S hvalid ls vps level I)]
  have hα : Cardinal.mk (WAlpha m S hvalid ls vps level I) < Cardinal.inaccessible.{u} level :=
    Cardinal.lift_lt.mp hαLift
  have hβ (a : WAlpha m S hvalid ls vps level I) :
      Cardinal.mk (WBeta m S hvalid ls vps level I a) < Cardinal.inaccessible.{u} level := by
    let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
    have := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
    have hLift : Cardinal.lift.{u + 1} (Cardinal.mk (WBeta m S hvalid ls vps level I a)) <
        Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
      have h := (nodeBranch_small_and_card m S hvalid ls vps level I sh).2
      rwa [Cardinal.lift_mk_shrink'' (NodeBranch m S hvalid ls vps level I sh)]
    exact Cardinal.lift_lt.mp hLift
  have hw : Cardinal.mk (WType (WBeta m S hvalid ls vps level I)) < Cardinal.inaccessible.{u} level :=
    hκ.wType_lt hα hβ
  have hwShrink : Cardinal.mk (Shrink.{u} (WType (WBeta m S hvalid ls vps level I))) <
      Cardinal.inaccessible.{u} level := by
    rwa [Cardinal.mk_congr (equivShrink _).symm]
  exact range_mem_type hwShrink (evalTree_mem_type m S hvalid ls vps level I)

/-- Every value `v` built by `evalNode` from children in `closedSet` lies in `closedSet`. -/
theorem evalNode_mem_closedSet (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u})
    (hch : ∀ b, ch b ∈ closedSet m S hvalid ls vps level I) :
    evalNode m S hvalid ls vps level I sh ch ∈ closedSet m S hvalid ls vps level I := by
  have := (nodeShape_small_and_card m S hvalid ls vps level I).1
  have := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
  let a : WAlpha m S hvalid ls vps level I := equivShrink _ sh
  have hsh : (equivShrink (NodeShape m S hvalid ls vps level I)).symm a = sh :=
    (equivShrink _).symm_apply_apply sh
  have htree (b : NodeBranch m S hvalid ls vps level I sh) :
      ∃ t, evalTree m S hvalid ls vps level I t = ch b := mem_range.mp (hch b)
  let sub : WBeta m S hvalid ls vps level I a → WType (WBeta m S hvalid ls vps level I) := fun b =>
    letI := (nodeBranch_small_and_card m S hvalid ls vps level I
      ((equivShrink (NodeShape m S hvalid ls vps level I)).symm a)).1
    (htree (hsh ▸ (equivShrink _).symm b)).choose
  refine mem_range.mpr ⟨WType.mk a sub, ?_⟩
  have heq : ∀ (sh' : NodeShape m S hvalid ls vps level I) (h : sh' = sh)
      (sub' : letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        Shrink.{u} (NodeBranch m S hvalid ls vps level I sh') →
          WType (WBeta m S hvalid ls vps level I)),
      (∀ (b : NodeBranch m S hvalid ls vps level I sh'),
        letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        evalTree m S hvalid ls vps level I (sub' (equivShrink _ b)) = ch (h ▸ b)) →
      evalNode m S hvalid ls vps level I sh' (fun b =>
        letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        evalTree m S hvalid ls vps level I (sub' (equivShrink _ b))) =
      evalNode m S hvalid ls vps level I sh ch := by
    intro sh' h sub' hsub
    subst h
    congr 1
    funext b
    exact hsub b
  exact heq _ hsh sub fun b => by
    simp only [sub, Equiv.symm_apply_apply]
    exact (htree (hsh ▸ b)).choose_spec

/-! ## Section 4: `W`-closure of containers & primary step, and Knaster-Tarski fixed point `fixTable` -/

theorem EnvWF.inductiveOrdType {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ι' : IndSig} (η : Head ζ (.inductive ι')) (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (f : Fin (ι'.ctors s c).nfields) :
    let J := (E.get η).block
    E[J.params ++ (J.ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)] ⊢
      ((J.ctors s c).ordinary f).type : .sort ((J.ctors s c).ordinary f).level := by
  obtain ⟨ζ₁, E₁, I₁, pre₁, rfl, _, hB₁, -, -⟩ := hE.inductiveWF η
  let pre : E₁.as ⟶ E.as := Env.Prefix.step (entry := .inductive I₁) .refl ≫ pre₁
  have hblk : (E.get (Head.here.map pre₁.sigs)).block = I₁.map pre.sigs := by
    have h1 := congrArg Entry.block (Env.get_map pre₁ (Head.here (sig := .inductive ι')))
    rw [Entry.block_map] at h1
    change (E.get (Head.here.map pre₁.sigs)).block =
      (I₁.map (Sigs.Prefix.step .refl)).map pre₁.sigs at h1
    have hsigsAux : ∀ {ζ₂ ζ₃ : Sigs} {E₂ : Env ζ₂} {E₃ : Env ζ₃}
        (p₁ : E₁.as ⟶ E₂.as) (p₂ : E₂.as ⟶ E₃.as),
        p₁.sigs ≫ p₂.sigs = (p₁ ≫ p₂).sigs := by
      intro _ _ _ _ p₁ p₂
      induction p₂ with
      | refl => rfl
      | step _ ih => exact congrArg Sigs.Prefix.step (ih p₁)
    rw [h1, Inductive.map_comp]
    exact congrArg (fun p => Inductive.map p I₁) (hsigsAux (Env.Prefix.step .refl) pre₁)
  have hty := Defeq.map pre ((hB₁.ctors s c).ordinary f).typeExact
  have hmap : Ctx.map pre.sigs (I₁.params ++ (I₁.ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)) =
      (I₁.map pre.sigs).params ++ ((I₁.map pre.sigs).ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt) := by
    rw [Ctx.map_append, Ctor.ordinaryTeleAux_map]
    rfl
  rw [hmap] at hty
  simpa only [hblk, Inductive.map, Ctor.map, Field.map, Expr.map.sort] using hty

omit hE₀ hB S hvalid ls vps level hlevel in
theorem teleWF_domsMemAt {ζ : Sigs} {E : Env ζ} (m₀ : Env.Model.{u} E) (hE : EnvWF E)
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hΔ : TeleWF E P Γ Δ) (ls' : Fin ℓ → Level 0) {lvl : Nat}
    (hP : ∀ u, P u → u{ls'}.eval ![] ≤ lvl + 1)
    {γ : Slots.{u} a} (hγ : m₀.atoms[![]] ⊨ γ : Γ{ls'}) :
    SemTele.DomsMemAt lvl (· = γ) (Ctx.denote m₀.atoms ![] (Δ{ls'})) := by
  induction hΔ with
  | nil => trivial
  | @snoc b' Δ' t _ ht ih =>
    obtain ⟨u, hu, hty⟩ := ht
    refine ⟨ih, fun s hs => ?_⟩
    have hsem : m₀.atoms[![]] ⊨ s : (Γ ++ Δ'){ls'} := by
      rw [Ctx.instL_append]
      exact SemCtx.of_reachable_denote hγ hs
    have hmem := (soundness m₀.semDecls m₀.semDeclRules hE (hty.instLevel ls') s hsem).mem
    simp only [Expr.inst_sort, Expr.denote] at hmem
    exact mem_type_of_mem_sort (hP u hu) hmem

omit hE₀ hB S hvalid vps level hlevel in
theorem teleWFNoRec_domsMemAt {ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ε)
    (hself : ∀ s ls' vps' vis', ε (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    {a b : Nat} {P : Level ι.nlevels → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 a}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels a b}
    (hΔ : TeleWFNoRec E₀ I P Γ Δ) {lvl : Nat}
    (hP : ∀ u, P u → u{ls}.eval ![] ≤ lvl + 1)
    {γ : Slots.{u} a} (hγ : ε[![]] ⊨ γ : Γ{ls}) :
    SemTele.DomsMemAt lvl (· = γ) (Ctx.denote ε ![] (Δ{ls})) := by
  induction hΔ with
  | nil => trivial
  | @snoc b' Δ' t _ ht ih =>
    obtain ⟨u, hu, hty⟩ := ht
    refine ⟨ih, fun s hs => ?_⟩
    have hsem : ε[![]] ⊨ s : (Γ ++ Δ'){ls} := by
      rw [Ctx.instL_append]
      exact SemCtx.of_reachable_denote hγ hs
    have hmem := (soundness_noRec m hatoms hself (hty.instLevel ls) s hsem).mem
    simp only [Expr.inst_sort, Expr.denote] at hmem
    exact mem_type_of_mem_sort (hP u hu) hmem

omit hE₀ hB S hvalid ls vps level hlevel in
theorem domsMemAt_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k lvl : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ]⟦Ctx.proj j Δ₂⟧)
    (hmem : SemTele.DomsMemAt lvl (· = γ₁) (Ctx.denote ε₁ ![] Δ₁)) :
    SemTele.DomsMemAt lvl (· = γ₂) (Ctx.denote ε₂ ![] Δ₂) := by
  induction k with
  | zero =>
    cases Δ₂ with
    | nil => trivial
    | snoc Δ' _ => exact absurd Δ'.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ₁ with
    | snoc Δ₁ t₁ =>
      cases Δ₂ with
      | snoc Δ₂ t₂ =>
        obtain ⟨hmem₁, ht₁⟩ := hmem
        have hprev (j : Fin k) (δ : Slots j.val) :
            ε₁[Fin.append γ₁ δ]⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ]⟦Ctx.proj j Δ₂⟧ := by
          simpa using hdom j.castSucc δ
        refine ⟨ih hprev hmem₁, fun s hs => ?_⟩
        have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
          simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
        let δ : Slots k := fun j => s (Fin.natAdd a₂ j)
        have hsEq : Fin.append γ₂ δ = s := by
          rw [← hbase]; exact Fin.append_castAdd_natAdd
        rw [← hsEq] at hs ⊢
        have hs₁ : Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ) :=
          (SemTele.reachable_iff_of_proj_eq hprev δ).mpr hs
        have hlast : ε₁[Fin.append γ₁ δ]⟦t₁⟧ = ε₂[Fin.append γ₂ δ]⟦t₂⟧ := by
          simpa using hdom (Fin.last k) δ
        dsimp only [Ctx.denote]
        rw [← hlast]
        exact ht₁ _ hs₁

private theorem stateRecGuardAux_reach_iff
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds stripped : Slots ((S k).sig.ctors (S k).sort c).nfields)
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r)
    (b : Nat) (hb : b = (S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields + len)
    (Δ : Ctx ζ₀ 0 ((S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields) b)
    (hproj : ∀ (j : Fin len) (δ' : Slots j.val),
      Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
        (Ctx.denote m.atoms ![] ((hb ▸ Δ).take j.val j.isLt.le))
        (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ') →
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ']⟦Ctx.proj j (hb ▸ Δ)⟧ =
      m.atoms[Fin.append (Fin.append vps stripped) δ']⟦(((hvalid k).ctors c).recTeleNoHere r (j.castLE hlen)).choose{ls}⟧)
    (hmem : SemTele.DomsMemAt level (· = Fin.append (stateParams m S ls vps level k X) vfds)
      (Ctx.denote m.atoms ![] (hb ▸ Δ)))
    (δ' : Slots len) :
    Reachable (· = Fin.append vps stripped) (stateRecGuardAux m S hvalid ls level k c r len hlen)
      (Fin.append (Fin.append vps stripped) δ') ↔
    Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds) (Ctx.denote m.atoms ![] (hb ▸ Δ))
      (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ') := by
  induction len generalizing b with
  | zero =>
    cases Δ with
    | nil =>
      simp only [stateRecGuardAux, Ctx.denote]
      have hL1 : Fin.append (Fin.append vps stripped) δ' = Fin.append vps stripped := by
        funext x; simp
      have hL2 : Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ' =
          Fin.append (stateParams m S ls vps level k X) vfds := by
        funext x; simp
      rw [hL1, hL2]
      constructor <;> intro _ <;> exact .nil rfl
    | snoc Δ' _ => exact absurd Δ'.le (by omega)
  | succ len ihLen =>
    cases Δ with
    | nil => omega
    | @snoc b' Δ t =>
      have hb' : b' = (S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields + len := by omega
      subst hb'
      obtain ⟨hmemΔ, ht⟩ := hmem
      have hprevProj (j : Fin len) (δ₀ : Slots j.val)
          (hr : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] (Ctx.take Δ j.val j.isLt.le))
            (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ₀)) :
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ₀]⟦Ctx.proj j Δ⟧ =
          m.atoms[Fin.append (Fin.append vps stripped) δ₀]⟦
            (((hvalid k).ctors c).recTeleNoHere r (j.castLE (Nat.le_of_succ_le hlen))).choose{ls}⟧ := by
        have h := hproj j.castSucc δ₀
        simp only [Fin.val_castSucc] at h
        rw [Ctx.take_snoc_le' Δ t j.val j.isLt.le, Ctx.proj_castSucc] at h
        exact h hr
      have hih := ihLen (Nat.le_of_succ_le hlen) _ rfl Δ hprevProj hmemΔ (Fin.init δ')
      have hsnoc {a : Nat} (base : Slots a) :
          Fin.append base δ' = Slots.snoc (Fin.append base (Fin.init δ')) (δ' (Fin.last len)) := by
        funext x
        cases x using Fin.lastCases with
        | last =>
          have hx : (Fin.last (a + len) : Fin (a + len + 1)) = Fin.natAdd a (Fin.last len) := by ext; simp
          change Fin.append base δ' (Fin.last (a + len)) = _
          rw [hx, Fin.append_right]; simp [Slots.snoc]
        | cast x =>
          simp only [Slots.snoc, Fin.snoc_castSucc]
          cases x using Fin.addCases with
          | left p =>
            change Fin.append base δ' (p.castAdd (len + 1)) = Fin.append base (Fin.init δ') (p.castAdd len)
            rw [Fin.append_left, Fin.append_left]
          | right g =>
            have hx : ((Fin.natAdd a g).castSucc : Fin (a + (len + 1))) = Fin.natAdd a g.castSucc := by ext; simp
            rw [hx, Fin.append_right, Fin.append_right]; rfl
      rw [hsnoc (Fin.append vps stripped), hsnoc (Fin.append (stateParams m S ls vps level k X) vfds)]
      change Reachable (· = Fin.append vps stripped)
          ((stateRecGuardAux m S hvalid ls level k c r len (Nat.le_of_succ_le hlen)).snoc
            (fun γ => guardU level m.atoms[γ]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧))
          (Slots.snoc (Fin.append (Fin.append vps stripped) (Fin.init δ')) (δ' (Fin.last len))) ↔
        Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
          ((Ctx.denote m.atoms ![] Δ).snoc (fun γ => m.atoms[γ]⟦t⟧))
          (Slots.snoc (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (Fin.init δ')) (δ' (Fin.last len)))
      constructor <;> intro h
      · have hinit := hih.mp (by simpa only [Slots.snoc, Fin.init_snoc] using Reachable.init h)
        have hlast : δ' (Fin.last len) ∈ guardU level m.atoms[Fin.append (Fin.append vps stripped) (Fin.init δ')]⟦
            (((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ := by
          have hl := Reachable.last h
          simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hl
        have htEq : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (Fin.init δ')]⟦t⟧ =
            m.atoms[Fin.append (Fin.append vps stripped) (Fin.init δ')]⟦
              (((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ := by
          have h0 := hproj (Fin.last len) (Fin.init δ')
          dsimp only at h0
          simp only [Fin.val_last] at h0
          rw [Ctx.take_snoc_le' Δ t len le_rfl, Ctx.take_full, Ctx.proj_last] at h0
          exact h0 hinit
        rw [← htEq, guardU_eq_of_mem (ht _ hinit)] at hlast
        exact .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hinit)
          (by simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hlast)
      · have hinit : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] Δ) (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (Fin.init δ')) := by
          simpa only [Slots.snoc, Fin.init_snoc] using Reachable.init h
        have hlast : δ' (Fin.last len) ∈ m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (Fin.init δ')]⟦t⟧ := by
          have hl := Reachable.last h
          simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hl
        have htEq : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (Fin.init δ')]⟦t⟧ =
            m.atoms[Fin.append (Fin.append vps stripped) (Fin.init δ')]⟦
              (((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ := by
          have h0 := hproj (Fin.last len) (Fin.init δ')
          dsimp only at h0
          simp only [Fin.val_last] at h0
          rw [Ctx.take_snoc_le' Δ t len le_rfl, Ctx.take_full, Ctx.proj_last] at h0
          exact h0 hinit
        refine .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hih.mpr hinit) ?_
        have hlast' : δ' (Fin.last len) ∈ guardU level m.atoms[Fin.append (Fin.append vps stripped) (Fin.init δ')]⟦
            (((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ := by
          rwa [← htEq, guardU_eq_of_mem (ht _ hinit)]
        simpa only [Slots.snoc, Fin.init_snoc, Fin.snoc_last] using hlast'

private theorem stateRecGuardAux_lam_eq
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds stripped : Slots ((S k).sig.ctors (S k).sort c).nfields)
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r)
    (b : Nat) (hb : b = (S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields + len)
    (Δ : Ctx ζ₀ 0 ((S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields) b)
    (hproj : ∀ (j : Fin len) (δ' : Slots j.val),
      Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
        (Ctx.denote m.atoms ![] ((hb ▸ Δ).take j.val j.isLt.le))
        (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ') →
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ']⟦Ctx.proj j (hb ▸ Δ)⟧ =
      m.atoms[Fin.append (Fin.append vps stripped) δ']⟦(((hvalid k).ctors c).recTeleNoHere r (j.castLE hlen)).choose{ls}⟧)
    (hmem : SemTele.DomsMemAt level (· = Fin.append (stateParams m S ls vps level k X) vfds)
      (Ctx.denote m.atoms ![] (hb ▸ Δ)))
    (g : Slots len → ZFSet.{u}) :
    (stateRecGuardAux m S hvalid ls level k c r len hlen).lam
      (fun d => g (fun j => d (Fin.natAdd (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields) j)))
      (Fin.append vps stripped) =
    (Ctx.denote m.atoms ![] (hb ▸ Δ)).lam
      (fun d => g (fun j => d (Fin.natAdd ((S k).sig.nparams + ((S k).sig.ctors (S k).sort c).nfields) j)))
      (Fin.append (stateParams m S ls vps level k X) vfds) := by
  let nOrd := ((S k).sig.ctors (S k).sort c).nfields
  induction len generalizing b with
  | zero =>
    cases Δ with
    | nil => exact congrArg g (funext fun j => Fin.elim0 j)
    | snoc Δ' _ => exact absurd Δ'.le (by omega)
  | succ len ihLen =>
    cases Δ with
    | nil => omega
    | @snoc b' Δ t =>
      have hb' : b' = (S k).sig.nparams + nOrd + len := by omega
      subst hb'
      obtain ⟨hmemΔ, ht⟩ := hmem
      have hprevProj (j : Fin len) (δ₀ : Slots j.val)
          (hr : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] (Ctx.take Δ j.val j.isLt.le))
            (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ₀)) :
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ₀]⟦Ctx.proj j Δ⟧ =
          m.atoms[Fin.append (Fin.append vps stripped) δ₀]⟦
            (((hvalid k).ctors c).recTeleNoHere r (j.castLE (Nat.le_of_succ_le hlen))).choose{ls}⟧ := by
        have h := hproj j.castSucc δ₀
        simp only [Fin.val_castSucc] at h
        rw [Ctx.take_snoc_le' Δ t j.val j.isLt.le, Ctx.proj_castSucc] at h
        exact h hr
      have hsnocArg {a : Nat} (s : Slots (a + len)) (x : ZFSet.{u}) (j : Fin (len + 1)) :
          (s.snoc x) (Fin.natAdd a j) = Fin.snoc (α := fun _ => ZFSet.{u}) (fun i => s (Fin.natAdd a i)) x j := by
        cases j using Fin.lastCases with
        | last =>
          have hx : Fin.natAdd a (Fin.last len) = Fin.last (a + len) := by ext; simp
          rw [hx, Slots.snoc, Fin.snoc_last, Fin.snoc_last]
        | cast j =>
          have hx : Fin.natAdd a j.castSucc = (Fin.natAdd a j).castSucc := by ext; simp
          rw [hx, Slots.snoc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      change (stateRecGuardAux m S hvalid ls level k c r len (Nat.le_of_succ_le hlen)).lam
          (fun s => Aczel.lam (guardU level m.atoms[s]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧)
            fun x => g (fun j => (s.snoc x) (Fin.natAdd (ι.nparams + nOrd) j))) (Fin.append vps stripped) =
        (Ctx.denote m.atoms ![] Δ).lam
          (fun s => Aczel.lam m.atoms[s]⟦t⟧
            fun x => g (fun j => (s.snoc x) (Fin.natAdd ((S k).sig.nparams + nOrd) j)))
          (Fin.append (stateParams m S ls vps level k X) vfds)
      have h1 := SemTele.fold_congr (stateRecGuardAux m S hvalid ls level k c r len (Nat.le_of_succ_le hlen))
        Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) (Fin.append vps stripped)
        (leaf₁ := fun s => Aczel.lam (guardU level m.atoms[s]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧)
          fun x => g (fun j => (s.snoc x) (Fin.natAdd (ι.nparams + nOrd) j)))
        (leaf₂ := fun s => Aczel.lam (guardU level m.atoms[Fin.append (Fin.append vps stripped) (fun j => s (Fin.natAdd (ι.nparams + nOrd) j))]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧)
          fun x => g (Fin.snoc (fun j => s (Fin.natAdd (ι.nparams + nOrd) j)) x))
        fun s hs => by
          have hb : (fun p : Fin (ι.nparams + nOrd) => s (p.castAdd len)) = Fin.append vps stripped := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = _)) hs
          have hsEq : Fin.append (Fin.append vps stripped) (fun j => s (Fin.natAdd (ι.nparams + nOrd) j)) = s := by
            rw [← hb]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg g (funext fun j => hsnocArg s x j)
      have h2 := SemTele.fold_congr (Ctx.denote m.atoms ![] Δ)
        Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) (Fin.append (stateParams m S ls vps level k X) vfds)
        (leaf₁ := fun s => Aczel.lam m.atoms[s]⟦t⟧
          fun x => g (fun j => (s.snoc x) (Fin.natAdd ((S k).sig.nparams + nOrd) j)))
        (leaf₂ := fun s => Aczel.lam (guardU level m.atoms[Fin.append (Fin.append vps stripped) (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧)
          fun x => g (Fin.snoc (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j)) x))
        fun s hs => by
          have hb : (fun p : Fin ((S k).sig.nparams + nOrd) => s (p.castAdd len)) =
              Fin.append (stateParams m S ls vps level k X) vfds := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = _)) hs
          have hsEq : Fin.append (Fin.append (stateParams m S ls vps level k X) vfds)
              (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j)) = s := by
            rw [← hb]; exact Fin.append_castAdd_natAdd
          have hs' : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
              (Ctx.denote m.atoms ![] Δ)
              (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds)
                (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))) := by rwa [hsEq]
          have htEq : m.atoms[s]⟦t⟧ =
              m.atoms[Fin.append (Fin.append vps stripped) (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ := by
            have h0 := hproj (Fin.last len) (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))
            simp only [Fin.val_last] at h0
            rw [Ctx.take_snoc_le' Δ t len le_rfl, Ctx.take_full, Ctx.proj_last] at h0
            have hLHS : m.atoms[s]⟦t⟧ = m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))]⟦t⟧ :=
              congrArg (fun γ => m.atoms[γ]⟦t⟧) hsEq.symm
            exact hLHS.trans (h0 hs')
          have hguard : guardU level m.atoms[Fin.append (Fin.append vps stripped) (fun j => s (Fin.natAdd ((S k).sig.nparams + nOrd) j))]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧ =
              m.atoms[s]⟦t⟧ := by
            rw [← htEq]; exact guardU_eq_of_mem (ht _ hs)
          rw [hguard]
          exact Aczel.lam_congr fun x _ => congrArg g (funext fun j => hsnocArg s x j)
      change SemTele.fold Aczel.lam _ (stateRecGuardAux m S hvalid ls level k c r len (Nat.le_of_succ_le hlen)) _ =
        SemTele.fold Aczel.lam _ (Ctx.denote m.atoms ![] Δ) _
      rw [h1, h2]
      exact ihLen (Nat.le_of_succ_le hlen) _ rfl Δ hprevProj hmemΔ
        (fun δ₀ => Aczel.lam (guardU level m.atoms[Fin.append (Fin.append vps stripped) δ₀]⟦(((hvalid k).ctors c).recTeleNoHere r ⟨len, hlen⟩).choose{ls}⟧)
          fun x => g (Fin.snoc δ₀ x))

include hE₀ hvalid hlevel in
private theorem stateOrdGuardAux_reach (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots ((S k).sig.ctors (S k).sort c).nfields)
    (hnz : (E₀.get (S k).head).block.level{(S k).levels{ls}}.eval ![] ≠ 0)
    (hle : (E₀.get (S k).head).block.level{(S k).levels{ls}}.eval ![] ≤ level + 1)
    (hctxX_split : (m.atoms[![]] ⊨ stateParams m S ls vps level k X : (E₀.get (S k).head).block.params{(S k).levels{ls}}) ∧
      ∀ f : Fin ((S k).sig.ctors (S k).sort c).nfields,
        vfds f ∈ m.atoms[Fin.append (stateParams m S ls vps level k X) (fun g : Fin f.val => vfds (g.castLE f.isLt.le))]⟦
          ((((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}}).proj f⟧)
    (hprevX : ∀ (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields),
      m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X) (fun f : Fin len => vfds (f.castLE hlen)) :
        ((E₀.get (S k).head).block.params ++ ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux len hlen){(S k).levels{ls}})
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields) :
    Reachable (· = vps) (stateOrdGuardAux m S hvalid ls level k c len hlen)
      (Fin.append vps (fun f : Fin len => stripChildren ((hvalid k).ctors c).isChild vfds (f.castLE hlen))) := by
  let st := S k
  let I_st := (E₀.get st.head).block
  let hc := (hvalid k).ctors c
  let nOrd := (st.sig.ctors st.sort c).nfields
  let stripped : Slots nOrd := stripChildren hc.isChild vfds
  have hpub := m.sound.inductivePublic st.head (st.levels{ls})
  induction len with
  | zero =>
    refine .nil ?_
    funext p; exact Fin.append_left vps _ p
  | succ len ihLen =>
    have hprev := ihLen (Nat.le_of_succ_le hlen)
    let f0 : Fin nOrd := ⟨len, hlen⟩
    have happ : Fin.append vps (fun f : Fin (len + 1) => stripped (f.castLE hlen)) =
        Slots.snoc (Fin.append vps (fun f : Fin len => stripped (f.castLE (Nat.le_of_succ_le hlen))))
          (stripped f0) := by
      funext x
      cases x using Fin.lastCases with
      | last =>
        have hx : (Fin.last (ι.nparams + len) : Fin (ι.nparams + len + 1)) =
            Fin.natAdd ι.nparams (Fin.last len) := by ext; simp
        change Fin.append vps (fun f : Fin (len + 1) => stripped (f.castLE hlen))
          (Fin.last (ι.nparams + len)) = _
        rw [hx, Fin.append_right]
        have hf0 : Fin.castLE hlen (Fin.last len) = f0 := by ext; simp [f0]
        rw [hf0]
        simp [Slots.snoc]
      | cast x =>
        simp only [Slots.snoc, Fin.snoc_castSucc]
        cases x using Fin.addCases with
        | left p =>
          change Fin.append vps _ (p.castAdd (len + 1)) = Fin.append vps _ (p.castAdd len)
          rw [Fin.append_left, Fin.append_left]
        | right g =>
          have hx : ((Fin.natAdd ι.nparams g).castSucc : Fin (ι.nparams + (len + 1))) =
              Fin.natAdd ι.nparams g.castSucc := by ext; simp
          rw [hx, Fin.append_right, Fin.append_right]; rfl
    rw [happ]
    unfold stateOrdGuardAux
    dsimp only
    by_cases hch : ((hvalid k).ctors c).isChild ⟨len, hlen⟩ = false
    · simp only [hch]
      refine .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hprev) ?_
      simp only [Slots.snoc, Fin.init_snoc, Fin.snoc_last]
      have hstrip : stripped f0 = vfds f0 := by simp [stripped, stripChildren, f0, hc, hch]
      rw [hstrip]
      let ty₀ := (hc.ordNonChild f0 hch).choose
      have hconv := (hc.ordNonChild f0 hch).choose_spec.1
      have havoid := (hc.ordNonChild f0 hch).choose_spec.2
      let vfds_pre : Slots len := fun g => vfds (g.castLE (Nat.le_of_succ_le hlen))
      have hmemX : vfds f0 ∈ m.atoms[Fin.append (stateParams m S ls vps level k X) vfds_pre]⟦
          ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧ := by
        have hf := hctxX_split.2 f0
        rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
        simpa only [Fin.castLE_refl] using hf
      have htySort := (soundness m.semDecls m.semDeclRules hE₀
        ((EnvWF.inductiveOrdType hE₀ st.head st.sort c f0).instLevel (st.levels{ls}))
        (Fin.append (stateParams m S ls vps level k X) vfds_pre)
        (hprevX len (Nat.le_of_succ_le hlen))).mem
      simp only [Expr.inst_sort, Expr.denote] at htySort
      have htyU : m.atoms[Fin.append (stateParams m S ls vps level k X) vfds_pre]⟦
          ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧ ∈ U_ level := by
        have hok := hpub.ordSmall st.sort c f0 (fun p => (st.levels{ls} p).eval ![])
        have hok' : Nat.imax ((((I_st.ctors st.sort c).ordinary f0).level){st.levels{ls}}.eval ![])
            (I_st.level{st.levels{ls}}.eval ![]) ≤ I_st.level{st.levels{ls}}.eval ![] := by
          simpa only [Level.eval_inst, Level.eval_imax, Function.comp_def] using hok
        exact levelOK_mem_type hnz hle hok' htySort
      have hctx_cand := ctorOrdCtx_semCtx m S ls vps level hvps k X c
        (Nat.le_of_succ_le hlen) vfds_pre (hprevX len (Nat.le_of_succ_le hlen))
      have hconvEq := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
        (candAtoms_hself m ls vps level hlevel X) (hconv.instLevel ls) _ hctx_cand
      rw [denote_substParams, ← Expr.map_instL,
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at hconvEq
      have havoidEq : m.atoms[Fin.append vps vfds_pre]⟦ty₀{ls}⟧ =
          m.atoms[Fin.append vps (fun f : Fin len => stripped (f.castLE (Nat.le_of_succ_le hlen)))]⟦ty₀{ls}⟧ := by
        refine Expr.denote_eq_of_avoidsVar (p := childAvoidMask (ι := ι) hc.isChild len 0 (Nat.le_of_succ_le hlen))
          (by rwa [Expr.avoidsVar_instL]) fun v hv => ?_
        have h := stripChildren_agree (ι := ι) vps hc.isChild vfds len 0 (Nat.le_of_succ_le hlen) ![] v hv
        have hL : ∀ (g : Slots (ι.nparams + len)), Fin.append g (![] : Slots 0) v = g v :=
          fun g => by simp
        rw [hL, hL] at h
        exact h
      rw [hconvEq, havoidEq] at hmemX htyU
      change vfds f0 ∈ guardU level m.atoms[Fin.append vps (fun f : Fin len => stripped (f.castLE (Nat.le_of_succ_le hlen)))]⟦ty₀{ls}⟧
      rw [guardU_eq_of_mem htyU]
      exact hmemX
    · simp only [hch]
      refine .snoc (by simpa only [Slots.snoc, Fin.init_snoc] using hprev) ?_
      have hchT : hc.isChild f0 = true := by
        cases h : ((hvalid k).ctors c).isChild ⟨len, hlen⟩ <;> simp_all [f0]
      simp [Slots.snoc, stripped, stripChildren, hchT]

include hvalid in
open Classical in
private theorem stateFibre_ordField_eval
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots ((S k).sig.ctors (S k).sort c).nfields)
    (hchildDomEq : ∀ (f : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (hch : ((hvalid k).ctors c).isChild f = true)
      (j : Fin (((hvalid k).ctors c).ordChild f hch).arity) (δ : Slots j.val),
      m.atoms[Fin.append (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) δ]⟦
        ((((hvalid k).ctors c).ordChild f hch).tele{ls}).proj j⟧ =
      m.atoms[Fin.append (Fin.append vps (fun g : Fin f.val => stripChildren ((hvalid k).ctors c).isChild vfds (g.castLE f.isLt.le))) δ]⟦
        ((((hvalid k).ctors c).ordChild f hch).tele{ls}).proj j⟧)
    (hchildDomsMem : ∀ (f : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (hch : ((hvalid k).ctors c).isChild f = true),
      NestedTarget.isLive S (((hvalid k).ctors c).ordChild f hch).target →
      SemTele.DomsMemAt level (· = Fin.append vps (fun g : Fin f.val => stripChildren ((hvalid k).ctors c).isChild vfds (g.castLE f.isLt.le)))
        (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild f hch).tele{ls})))
    (hchildPi : ∀ (f : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (hch : ((hvalid k).ctors c).isChild f = true),
      vfds f ∈ (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild f hch).tele{ls})).pi
        (fun d => (candAtoms m ls vps level X)[d]⟦
          (NestedTarget.sortExpr S f.val (((hvalid k).ctors c).ordChild f hch).arity
            (((hvalid k).ctors c).ordChild f hch).target (((hvalid k).ctors c).ordChild f hch).indices){ls}⟧)
        (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))))
    (f : Fin ((S k).sig.ctors (S k).sort c).nfields) :
    (if hch : ((hvalid k).ctors c).isChild f = true then
      if _ : NestedTarget.isLive S (((hvalid k).ctors c).ordChild f hch).target then
        (childGuard m S hvalid ls level k c f hch).lam
          (fun d =>
            if _ : Reachable (· = fun x => Fin.append vps (stripChildren ((hvalid k).ctors c).isChild vfds) (x.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)))
                (childGuard m S hvalid ls level k c f hch) d then
              Aczel.apps (vfds f) (fun j => d (Fin.natAdd (ι.nparams + f.val) j))
            else ∅)
          (fun x => Fin.append vps (stripChildren ((hvalid k).ctors c).isChild vfds) (x.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)))
      else ∅
    else Fin.append vps (stripChildren ((hvalid k).ctors c).isChild vfds) (Fin.natAdd ι.nparams f)) = vfds f := by
  let st := S k
  let hc := (hvalid k).ctors c
  let nOrd := (st.sig.ctors st.sort c).nfields
  let stripped : Slots nOrd := stripChildren hc.isChild vfds
  by_cases hch : ((hvalid k).ctors c).isChild f = true
  · rw [dite_eq_left hch]
    let pf := ((hvalid k).ctors c).ordChild f hch
    by_cases hlive : NestedTarget.isLive S pf.target
    · rw [dite_eq_left hlive]
      have hbEq : (fun x : Fin (ι.nparams + f.val) => Fin.append vps stripped (x.castLE (Nat.add_le_add_left f.isLt.le ι.nparams))) =
          Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)) := by
        funext x
        cases x using Fin.addCases with
        | left p =>
          have hcl : ((p.castAdd f.val).castLE (Nat.add_le_add_left f.isLt.le ι.nparams) : Fin (ι.nparams + nOrd)) = p.castAdd nOrd := by ext; simp
          rw [hcl, Fin.append_left, Fin.append_left]
        | right g =>
          have hcl : ((Fin.natAdd ι.nparams g).castLE (Nat.add_le_add_left f.isLt.le ι.nparams) : Fin (ι.nparams + nOrd)) =
              Fin.natAdd ι.nparams (g.castLE f.isLt.le) := by ext; simp
          rw [hcl, Fin.append_right, Fin.append_right]
      have hcong := SemTele.fold_congr (childGuard m S hvalid ls level k c f hch)
        Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
        (fun x => Fin.append vps stripped (x.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)))
        (leaf₁ := fun d => if _ : Reachable (· = fun x => Fin.append vps stripped (x.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)))
            (childGuard m S hvalid ls level k c f hch) d then
            Aczel.apps (vfds f) (fun j => d (Fin.natAdd (ι.nparams + f.val) j)) else ∅)
        (leaf₂ := fun d => Aczel.apps (vfds f) (fun j => d (Fin.natAdd (ι.nparams + f.val) j)))
        fun d hd => dite_eq_left hd
      change SemTele.fold Aczel.lam _ (childGuard m S hvalid ls level k c f hch) _ = vfds f
      rw [hcong, hbEq]
      change (childGuard m S hvalid ls level k c f hch).lam _ _ = vfds f
      unfold childGuard
      rw [guardTele_lam_eq (hchildDomsMem f hch hlive),
        ← SemTele.lam_eq_of_proj_eq (hchildDomEq f hch) (f := fun δ => Aczel.apps (vfds f) δ)]
      have hid := SemTele.lamAt_id (Ctx.denote m.atoms ![] (pf.tele{ls}))
        (fun d => (candAtoms m ls vps level X)[d]⟦
          (NestedTarget.sortExpr S f.val pf.arity pf.target pf.indices){ls}⟧)
        (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le)))
        (vfds f) (hchildPi f hch)
      simpa only [SemTele.lam, SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] using hid
    · rw [dite_eq_right hlive]
      have hpi := hchildPi f hch
      have hcodEmpty : ∀ d, (candAtoms m ls vps level X)[d]⟦
          (NestedTarget.sortExpr S f.val pf.arity pf.target pf.indices){ls}⟧ = ∅ := by
        intro d
        have hauxE : ∀ (tgt : Sum (Fin ι.nsorts) (Fin nStates))
            (idxs : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + pf.arity)),
            ¬ NestedTarget.isLive S tgt →
            (candAtoms m ls vps level X)[d]⟦(NestedTarget.sortExpr S f.val pf.arity tgt idxs){ls}⟧ = ∅ := by
          intro tgt idxs hnl
          cases tgt with
          | inl s' => exact (hnl trivial).elim
          | inr k' =>
            have hk0 : (S k').sig.nctors (S k').sort = 0 := by
              unfold NestedTarget.isLive at hnl; omega
            simp only [NestedTarget.sortExpr, Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
            have hmapA := congrFun (candAtoms_map m ls vps level X)
              (.ind (S k').head (S k').sort ((S k').levels{ls})
                (fun x => (candAtoms m ls vps level X)[d]⟦((((S k').params x).wkN f.val).wkN pf.arity){ls}⟧)
                (fun x => (candAtoms m ls vps level X)[d]⟦((idxs x).map (.step .refl)){ls}⟧))
            exact (by simpa [Atom.map, Head.map] using hmapA : _ = _).trans
              ((m.sound.inductivePublic (S k').head ((S k').levels{ls})).emptySort (S k').sort hk0 _ _)
        exact hauxE pf.target pf.indices hlive
      have hpi' : vfds f ∈ SemTele.pi (fun _ => ∅) (Ctx.denote m.atoms ![] (pf.tele{ls}))
          (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) := by
        have hpi0 : vfds f ∈ SemTele.pi
            (fun d => (candAtoms m ls vps level X)[d]⟦
              (NestedTarget.sortExpr S f.val pf.arity pf.target pf.indices){ls}⟧)
            (Ctx.denote m.atoms ![] (pf.tele{ls}))
            (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) := hpi
        simpa only [hcodEmpty] using hpi0
      exact (SemTele.pi_empty_eq_empty _ _ hpi').symm
  · rw [dite_eq_right hch]
    simp only [Fin.append_right, stripChildren, ite_eq_right hch]

include hE₀ hvalid hlevel in
/-- Every value in a container fibre `stateFibre k X vis` belongs to `closedSet` whenever
every primary fibre of `X` is a subset of `closedSet`. -/
theorem stateFibre_subset_closedSet (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X : ZFSet.{u}}
    (hXsub : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      fibreOp X (sortKey s.val (encode vis)) ⊆ closedSet m S hvalid ls vps level I) :
    ∀ (v : ZFSet.{u}) (k : Fin nStates) (vis : Slots ((S k).sig.nindices (S k).sort)),
      v ∈ stateFibre m S ls vps level k X vis →
      v ∈ closedSet m S hvalid ls vps level I := by
  classical
  have hWmem : closedSet m S hvalid ls vps level I ∈ U_ level :=
    closedSet_mem_type m S hvalid ls vps level I
  have hXmem (s : Fin ι.nsorts) (vis : Slots (ι.nindices s)) :
      fibreOp X (sortKey s.val (encode vis)) ∈ U_ level :=
    mem_type_of_subset hWmem (hXsub s vis)
  intro v
  induction v using (InvImage.wf ZFSet.rank Ordinal.lt_wf).induction with
  | h v ih =>
    intro k vis hv
    let st := S k
    let I_st := (E₀.get st.head).block
    have hpub := m.sound.inductivePublic st.head (st.levels{ls})
    by_cases h0 : st.sig.nctors st.sort = 0
    · exact absurd (hpub.emptySort st.sort h0 _ vis ▸ hv) (notMem_empty v)
    · have hpos : 0 < st.sig.nctors st.sort := Nat.pos_of_ne_zero h0
      have hnz : I_st.level{st.levels{ls}}.eval ![] ≠ 0 :=
        (hvalid k).level_ne_zero_of_ne_zero hpos (hlevel ▸ Nat.succ_ne_zero _)
      have hle : I_st.level{st.levels{ls}}.eval ![] ≤ level + 1 :=
        hlevel ▸ (hvalid k).level_le_of_ne_zero hpos (hlevel ▸ Nat.succ_ne_zero _)
      obtain ⟨c, vfds, vrecFds, hctxX, hrecX, _, hvEq⟩ :=
        hpub.posDecode st.sort (stateParams m S ls vps level k X) vis v hnz
          (stateParams_semCtx m S hvalid ls vps level hlevel hvps k X) hv
      let hc := (hvalid k).ctors c
      let nOrd := (st.sig.ctors st.sort c).nfields
      let stripped : Slots nOrd := stripChildren hc.isChild vfds
      have hctxX_split := (SemCtx.append_iff (Γ := I_st.params{st.levels{ls}})
        (Δ := ((I_st.ctors st.sort c).ordinaryTele){st.levels{ls}})).mp
        (by rwa [← Ctx.instL_append])
      have hprevX (len : Nat) (hlen : len ≤ nOrd) :
          m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X) (fun f : Fin len => vfds (f.castLE hlen)) :
            (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux len hlen){st.levels{ls}} := by
        rw [Ctx.instL_append, SemCtx.append_iff]
        refine ⟨hctxX_split.1, fun f => ?_⟩
        have hf := hctxX_split.2 (f.castLE hlen)
        rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
        rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry]
        exact hf
      -- Step 1: stripped ordinary tuple is reachable in `stateOrdGuard`
      have hordReach : Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) (Fin.append vps stripped) := by
        simpa only [Fin.castLE_refl, stateOrdGuard] using
          stateOrdGuardAux_reach m hE₀ S hvalid ls vps level hlevel hvps k X c vfds hnz hle hctxX_split hprevX nOrd le_rfl
      -- Step 2: helper equalities for child fields and recursive fields
      have hchildDomEq (f : Fin nOrd) (hch : hc.isChild f = true)
          (j : Fin (hc.ordChild f hch).arity) (δ : Slots j.val) :
          m.atoms[Fin.append (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) δ]⟦
            ((hc.ordChild f hch).tele{ls}).proj j⟧ =
          m.atoms[Fin.append (Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le))) δ]⟦
            ((hc.ordChild f hch).tele{ls}).proj j⟧ := by
        rw [← Ctx.proj_instL]
        refine Expr.denote_eq_of_avoidsVar
          (p := childAvoidMask (ι := ι) hc.isChild f.val j.val f.isLt.le)
          (by rw [Expr.avoidsVar_instL]; exact (hc.ordChild f hch).teleAvoids j) fun v hv => ?_
        exact stripChildren_agree (ι := ι) vps hc.isChild vfds f.val j.val f.isLt.le δ v hv
      have hchildDomsMem (f : Fin nOrd) (hch : hc.isChild f = true)
          (hlive : NestedTarget.isLive S (hc.ordChild f hch).target) :
          SemTele.DomsMemAt level (· = Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)))
            (Ctx.denote m.atoms ![] ((hc.ordChild f hch).tele{ls})) := by
        have hctx_cand := ctorOrdCtx_semCtx m S ls vps level hvps k X c
          f.isLt.le (fun g => vfds (g.castLE f.isLt.le)) (hprevX f.val f.isLt.le)
        have hmem_cand := teleWFNoRec_domsMemAt m ls (candAtoms_map m ls vps level X)
          (candAtoms_hself m ls vps level hlevel X) ((hc.ordChild f hch).teleSmall hlive)
          (lvl := level) (fun u hu => by
            have h1 := hu (fun p => (ls p).eval ![])
            have h1' : Nat.imax (u{ls}.eval ![]) (I.level{ls}.eval ![]) ≤ I.level{ls}.eval ![] := by
              simpa only [Level.eval_inst, Level.eval_imax, Function.comp_def] using h1
            have hposI : I.level{ls}.eval ![] ≠ 0 := by omega
            exact (Nat.le_of_imax_le h1' hposI).trans (by omega)) hctx_cand
        have hmem_m : SemTele.DomsMemAt level
            (· = Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le)))
            (Ctx.denote m.atoms ![] ((hc.ordChild f hch).tele{ls})) :=
          domsMemAt_of_proj_eq (fun j δ => by
            rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
              Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.proj_instL])
            hmem_cand
        exact domsMemAt_of_proj_eq (hchildDomEq f hch) hmem_m
      have hchildPi (f : Fin nOrd) (hch : hc.isChild f = true) :
          vfds f ∈ (Ctx.denote m.atoms ![] ((hc.ordChild f hch).tele{ls})).pi
            (fun d => (candAtoms m ls vps level X)[d]⟦
              (NestedTarget.sortExpr S f.val (hc.ordChild f hch).arity
                (hc.ordChild f hch).target (hc.ordChild f hch).indices){ls}⟧)
            (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) := by
        let pf := hc.ordChild f hch
        let vfds_pre : Slots f.val := fun g => vfds (g.castLE f.isLt.le)
        have hmemX : vfds f ∈ m.atoms[Fin.append (stateParams m S ls vps level k X) vfds_pre]⟦
            ((I_st.ctors st.sort c).ordinary f).type{st.levels{ls}}⟧ := by
          have hf := hctxX_split.2 f
          rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
          simpa only [Fin.castLE_refl] using hf
        have hctx_cand := ctorOrdCtx_semCtx m S ls vps level hvps k X c
          f.isLt.le vfds_pre (hprevX f.val f.isLt.le)
        have hconvEq := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
          (candAtoms_hself m ls vps level hlevel X) (pf.conv.instLevel ls) _ hctx_cand
        rw [denote_substParams] at hconvEq
        rw [hconvEq, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hmemX
        refine SemTele.mem_pi_of_proj_eq (fn := vfds f) (fun j δ => by
          rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.proj_instL])
          (fun _ _ happ => happ) hmemX
      -- Helper for container recursive field telescopes vs `stateRecGuard`
      have hrecGuardEq (r : Fin (st.sig.ctors st.sort c).nrecFields) :
          (∀ (len : Nat) (hlen : len ≤ (st.sig.ctors st.sort c).recursiveArity r),
            let Δreal := Ctx.denote m.atoms ![] (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})
            True) := fun _ _ => trivial
      have hrecDomsMem (r : Fin (st.sig.ctors st.sort c).nrecFields) :
          SemTele.DomsMemAt level (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})) :=
        teleWF_domsMemAt m hE₀ (hpub.recSmall st.sort c r) (st.levels{ls}) (fun u hu => by
          have h1 := hu (fun p => (st.levels{ls} p).eval ![])
          have h1' : Nat.imax (u{st.levels{ls}}.eval ![]) (I_st.level{st.levels{ls}}.eval ![]) ≤
              I_st.level{st.levels{ls}}.eval ![] := by
            simpa only [Level.eval_inst, Level.eval_imax, Function.comp_def] using h1
          exact (Nat.le_of_imax_le h1' hnz).trans hle) hctxX
      -- Build a `Ctx ζ₀` matching `stateRecGuard` so we can reuse `guardTele_reachable_iff` / `guardTele_lam_eq`
      have hrecTeleProj (r : Fin (st.sig.ctors st.sort c).nrecFields)
          (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)) (δ : Slots j.val)
          (hreach : Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] ((((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).take j.val j.isLt.le))
            (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ)) :
          let b₀ := (hc.recTeleNoHere r j).choose
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
            (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}).proj j⟧ =
          m.atoms[Fin.append (Fin.append vps stripped) δ]⟦b₀{ls}⟧ := by
        dsimp only
        have hb₀ := (hc.recTeleNoHere r j).choose_spec.1
        have havoid := (hc.recTeleNoHere r j).choose_spec.2
        rw [← Ctx.take_instL] at hreach
        have hctx_rec := ctorOrdCtx_recTake_semCtx m S ls vps level hvps k X c r vfds hctxX j.isLt.le δ hreach
        have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
          (candAtoms_hself m ls vps level hlevel X) (hb₀.instLevel ls) _ hctx_rec
        rw [denote_substParams₂] at heqX
        rw [← Ctx.proj_instL]
        calc
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
              (Ctx.proj j ((I_st.ctors st.sort c).recursive r).tele){st.levels{ls}}⟧
            = (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) δ]⟦
                ((hc.recTeleNoHere r j).choose.map (.step .refl)){ls}⟧ := heqX
          _ = m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(hc.recTeleNoHere r j).choose{ls}⟧ := by
                rw [← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
          _ = m.atoms[Fin.append (Fin.append vps stripped) δ]⟦(hc.recTeleNoHere r j).choose{ls}⟧ := by
                refine Expr.denote_eq_of_avoidsVar
                  (p := childAvoidMask (ι := ι) hc.isChild nOrd j.val le_rfl)
                  (by rwa [Expr.avoidsVar_instL]) fun v hv => ?_
                have h := stripChildren_agree (ι := ι) vps hc.isChild vfds nOrd j.val le_rfl δ v hv
                simpa only [Fin.castLE_refl] using h
      have hrecReachIff (r : Fin (st.sig.ctors st.sort c).nrecFields)
          (δ : Slots ((st.sig.ctors st.sort c).recursiveArity r)) :
          Reachable (· = Fin.append vps stripped) (stateRecGuard m S hvalid ls level k c r)
            (Fin.append (Fin.append vps stripped) δ) ↔
          Reachable (· = Fin.append (stateParams m S ls vps level k X) vfds)
            (Ctx.denote m.atoms ![] (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}}))
            (Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ) :=
        stateRecGuardAux_reach_iff m S hvalid ls vps level k X c r vfds stripped
          ((st.sig.ctors st.sort c).recursiveArity r) le_rfl _ rfl
          (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})
          (fun j δ' hr => by simpa only [Fin.castLE_refl] using hrecTeleProj r j δ' hr)
          (hrecDomsMem r) δ
      have hrecLamEq (r : Fin (st.sig.ctors st.sort c).nrecFields)
          (f : Slots ((st.sig.ctors st.sort c).recursiveArity r) → ZFSet.{u}) :
          (stateRecGuard m S hvalid ls level k c r).lam
            (fun d => f (fun j => d (Fin.natAdd (ι.nparams + nOrd) j))) (Fin.append vps stripped) =
          (Ctx.denote m.atoms ![] (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})).lam
            (fun d => f (fun j => d (Fin.natAdd (st.sig.nparams + nOrd) j)))
            (Fin.append (stateParams m S ls vps level k X) vfds) :=
        stateRecGuardAux_lam_eq m S hvalid ls vps level k X c r vfds stripped
          ((st.sig.ctors st.sort c).recursiveArity r) le_rfl _ rfl
          (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})
          (fun j δ' hr => by simpa only [Fin.castLE_refl] using hrecTeleProj r j δ' hr)
          (hrecDomsMem r) f
      -- Step 3: Build `NodeShape.state` and `ch`, show all children ∈ `closedSet`, and `evalNode = v`
      let ch : NodeBranch m S hvalid ls vps level I (.state k c ⟨Fin.append vps stripped, hordReach⟩) → ZFSet.{u} := fun b =>
        match b with
        | .inl ⟨f, d⟩ =>
            Aczel.apps (vfds f.1) (fun j => d.1 (Fin.natAdd (ι.nparams + f.1.val) j))
        | .inr ⟨r, d⟩ =>
            Aczel.apps (vrecFds r) (fun j => d.1 (Fin.natAdd (ι.nparams + nOrd) j))
      have hchMem : ∀ b, ch b ∈ closedSet m S hvalid ls vps level I := by
        intro b
        cases b with
        | inl b =>
          rcases b with ⟨⟨f, hch, hlive⟩, ⟨d, hd⟩⟩
          dsimp only [ch]
          have hfLt : f.val < nOrd := f.isLt
          let pf := hc.ordChild f hch
          let δ : Slots pf.arity := fun j => d (Fin.natAdd (ι.nparams + f.val) j)
          have hbase_d : (fun x : Fin (ι.nparams + f.val) => d (x.castAdd pf.arity)) =
              Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)) := by
            have hb := Reachable.base (reach := (· = _)) hd
            funext x
            have hx := congrFun hb x
            cases x using Fin.addCases with
            | left p =>
              have hcl : ((p.castAdd f.val).castLE (by omega) : Fin (ι.nparams + nOrd)) = p.castAdd nOrd := by ext; simp
              have hca : (p.castAdd f.val).castLE (childGuard m S hvalid ls level k c f hch).le =
                  (p.castAdd f.val).castAdd pf.arity := by ext; simp
              dsimp only at hx
              rw [hca, hcl, Fin.append_left] at hx
              rw [Fin.append_left]
              exact hx
            | right g =>
              have hcl : ((Fin.natAdd ι.nparams g).castLE (by omega) : Fin (ι.nparams + nOrd)) =
                  Fin.natAdd ι.nparams (g.castLE f.isLt.le) := by ext; simp
              have hca : (Fin.natAdd ι.nparams g).castLE (childGuard m S hvalid ls level k c f hch).le =
                  (Fin.natAdd ι.nparams g).castAdd pf.arity := by ext; simp
              dsimp only at hx
              rw [hca, hcl, Fin.append_right] at hx
              rw [Fin.append_right]
              exact hx
          have hdEq : Fin.append (Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le))) δ = d := by
            rw [← hbase_d]; exact Fin.append_castAdd_natAdd
          have hd_strip : Reachable (· = Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)))
              (Ctx.denote m.atoms ![] (pf.tele{ls}))
              (Fin.append (Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le))) δ) := by
            have hd' : Reachable (· = Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)))
                (guardTele level (Ctx.denote m.atoms ![] (pf.tele{ls}))) d := by
              have hbEq : (fun x : Fin (ι.nparams + f.val) => Fin.append vps stripped (x.castLE (by omega))) =
                  Fin.append vps (fun g : Fin f.val => stripped (g.castLE f.isLt.le)) := by
                funext x
                cases x using Fin.addCases with
                | left p =>
                  have hcl : ((p.castAdd f.val).castLE (by omega) : Fin (ι.nparams + nOrd)) = p.castAdd nOrd := by ext; simp
                  rw [hcl, Fin.append_left, Fin.append_left]
                | right g =>
                  have hcl : ((Fin.natAdd ι.nparams g).castLE (by omega) : Fin (ι.nparams + nOrd)) =
                      Fin.natAdd ι.nparams (g.castLE f.isLt.le) := by ext; simp
                  rw [hcl, Fin.append_right, Fin.append_right]
              simpa only [childGuard, hbEq] using hd
            rw [← hdEq] at hd'
            exact (guardTele_reachable_iff (hchildDomsMem f hch hlive) _).mp hd'
          have hd_real : Reachable (· = Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le)))
              (Ctx.denote m.atoms ![] (pf.tele{ls}))
              (Fin.append (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) δ) :=
            (SemTele.reachable_iff_of_proj_eq (hchildDomEq f hch) δ).mpr hd_strip
          have happ := Reachable.apps_mem_of_base hd_real (fun _ => by simp) (hchildPi f hch)
          simp only [Fin.append_right] at happ
          have hmemTarget : ∀ (tgt : Sum (Fin ι.nsorts) (Fin nStates))
              (idxs : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + pf.arity)),
              Aczel.apps (vfds f) δ ∈ (candAtoms m ls vps level X)[Fin.append (Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le))) δ]⟦
                (NestedTarget.sortExpr S f.val pf.arity tgt idxs){ls}⟧ →
              Aczel.apps (vfds f) δ ∈ closedSet m S hvalid ls vps level I := by
            intro tgt idxs hmem
            rw [denote_targetSortExpr] at hmem
            cases tgt with
            | inl s' =>
              dsimp only at hmem
              rw [candAtoms_here_of_mem m ls vps level s' _ (hXmem s' _)] at hmem
              exact hXsub s' _ hmem
            | inr k' =>
              dsimp only at hmem
              have hrank : ZFSet.rank (Aczel.apps (vfds f) δ) < ZFSet.rank v := by
                rw [hvEq]
                exact lt_of_le_of_lt (rank_aczel_apps_le (vfds f) δ)
                  (rank_lt_entryValue_ord (tagOf st.sort c) vfds vrecFds f)
              exact ih (Aczel.apps (vfds f) δ) hrank k' _ hmem
          exact hmemTarget pf.target pf.indices happ
        | inr b =>
          rcases b with ⟨r, ⟨d, hd⟩⟩
          dsimp only [ch]
          let δ : Slots ((st.sig.ctors st.sort c).recursiveArity r) :=
            fun j => d (Fin.natAdd (ι.nparams + nOrd) j)
          have hbase_d : (fun x : Fin (ι.nparams + nOrd) => d (x.castAdd _)) = Fin.append vps stripped := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = _)) hd
          have hdEq : Fin.append (Fin.append vps stripped) δ = d := by
            rw [← hbase_d]; exact Fin.append_castAdd_natAdd
          rw [← hdEq] at hd
          have hd_real := (hrecReachIff r δ).mp hd
          have hrX := hrecX r
          unfold RecField.instantiatedType at hrX
          rw [RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
            Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX
          have happ := Reachable.apps_mem_of_base hd_real (fun _ => by simp) hrX
          have hδEq : (fun f => Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ
              (Fin.natAdd ((S k).sig.nparams + (st.sig.ctors st.sort c).nfields) f)) = δ :=
            funext fun f => Fin.append_right _ _ f
          rw [hδEq] at happ
          obtain ⟨k', hk'⟩ := hc.recTarget r
          obtain ⟨vis_d, hvis_d⟩ := denote_recTargetSort m S ls vps level hvps hlevel k c r k' hk' X vfds δ
          rw [hvis_d X (fun _ => rfl)] at happ
          have hrank : ZFSet.rank (Aczel.apps (vrecFds r) δ) < ZFSet.rank v := by
            rw [hvEq]
            exact lt_of_le_of_lt (rank_aczel_apps_le (vrecFds r) δ)
              (rank_lt_entryValue_rec (tagOf st.sort c) vfds vrecFds r)
          exact ih (Aczel.apps (vrecFds r) δ) hrank k' vis_d happ
      have heval : evalNode m S hvalid ls vps level I (.state k c ⟨Fin.append vps stripped, hordReach⟩) ch = v := by
        rw [hvEq]
        unfold evalNode
        dsimp only
        congr 1
        congr 1
        · funext f
          exact stateFibre_ordField_eval m S hvalid ls vps level k X c vfds
            hchildDomEq hchildDomsMem hchildPi f
        · congr 1
          funext r
          have hcong := SemTele.fold_congr (stateRecGuard m S hvalid ls level k c r)
            Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) (Fin.append vps stripped)
            (leaf₁ := fun d => if hd : Reachable (· = Fin.append vps stripped)
                (stateRecGuard m S hvalid ls level k c r) d then
                Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + nOrd) j)) else ∅)
            (leaf₂ := fun d => Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + nOrd) j)))
            fun d hd => dite_eq_left hd
          dsimp only [ch]
          change SemTele.fold Aczel.lam _ (stateRecGuard m S hvalid ls level k c r) _ = vrecFds r
          rw [hcong]
          change (stateRecGuard m S hvalid ls level k c r).lam _ _ = vrecFds r
          rw [hrecLamEq r (fun δ => Aczel.apps (vrecFds r) δ)]
          have hrX := hrecX r
          unfold RecField.instantiatedType at hrX
          rw [RecField.instantiatedTelescope_id, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX
          have hid := SemTele.lamAt_id _ _ (Fin.append (stateParams m S ls vps level k X) vfds) (vrecFds r) hrX
          simpa only [SemTele.lam, SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] using hid
      rw [← heval]
      exact evalNode_mem_closedSet m S hvalid ls vps level I _ ch hchMem

omit S hvalid vps level hlevel in
/-- Uniform universe bound for all primary sort keys at level instantiation `ls`. -/
noncomputable def keyBound (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
    (ls : Fin ι.nlevels → Level 0) : Nat :=
  let paramsModel := Classical.choice
    ((TeleWF.instLevel ls (fun _ => trivial) hB.params).model m.semDecls m.semDeclRules hE₀)
  Finset.univ.sup fun s : Fin ι.nsorts =>
    (Classical.choice ((TeleWF.instLevel ls (fun _ => trivial) (hB.indices s)).modelExtension
      m.semDecls m.semDeclRules hE₀ paramsModel)).1

omit S hvalid level hlevel in
theorem targetKey_mem_keyBound (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields)
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) :
    sortKey s.val (encode fun i : Fin (ι.nindices s) =>
      m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) ∈
      U_ (keyBound m hE₀ hB ls) := by
  let paramsModel := Classical.choice
    ((TeleWF.instLevel ls (fun _ => trivial) hB.params).model m.semDecls m.semDeclRules hE₀)
  let idxPair := Classical.choice ((TeleWF.instLevel ls (fun _ => trivial) (hB.indices s)).modelExtension
    m.semDecls m.semDeclRules hE₀ paramsModel)
  have hle : idxPair.1 ≤ keyBound m hE₀ hB ls := by
    unfold keyBound
    exact Finset.le_sup (f := fun s' : Fin ι.nsorts =>
      (Classical.choice ((TeleWF.instLevel ls (fun _ => trivial) (hB.indices s')).modelExtension
        m.semDecls m.semDeclRules hE₀ paramsModel)).1) (Finset.mem_univ s)
  have hvpsReach : Reachable ⊤ paramsModel.sem vps :=
    paramsModel.realizes.reachable_of_semCtx (Γ := #t[]) vps (by rwa [Tele.nil_append]) trivial
  let vis : Slots (ι.nindices s) := fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧
  have hvisSem : ∀ i : Fin (ι.nindices s),
      vis i ∈ m.atoms[Fin.append vps (fun prev : Fin i.val => vis (prev.castLE i.isLt.le))]⟦
        ((I.indices s){ls}).proj i⟧ := by
    intro i
    have hidx := (soundness m.semDecls m.semDeclRules hE₀
      (((hB.ctors s c).targetIndices i).instLevel ls) (Fin.append vps vfds) hctx).mem
    rw [Inductive.indexType_instL] at hidx
    dsimp only [Inductive.indexType] at hidx
    rw [Expr.denote_subst, Ctx.proj_eq_entry] at hidx
    rw [Ctx.proj_eq_entry]
    have hsub : (fun v : Fin (ι.nparams + i.val) =>
        m.atoms[Fin.append vps vfds]⟦Fin.append
          (InstLevel.inst ls fun p : Fin ι.nparams =>
            (Expr.var ⟨p.val, by omega⟩ : Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)))
          (fun prev : Fin i.val => (InstLevel.inst ls (I.ctors s c).targetIndices) (prev.castLE i.isLt.le)) v⟧) =
        Fin.append vps (fun prev : Fin i.val => vis (prev.castLE i.isLt.le)) := by
      funext v
      cases v using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, InstLevel.inst_apply, Expr.inst_var, Expr.denote]
        exact Fin.append_left vps vfds p
      | right g => simp [vis, Fin.append_right, InstLevel.inst_apply]
    have hls' : InstLevel.inst ls Level.param = ls := funext fun p => by
      rw [InstLevel.inst_apply]; rfl
    rw [hls', hsub, ← Ctx.proj_eq_entry, Ctx.proj_instL, Ctx.proj_eq_entry] at hidx
    exact hidx
  have hvisCtx : m.atoms[![]] ⊨ Fin.append vps vis : (I.params ++ I.indices s){ls} := by
    rw [Ctx.instL_append, SemCtx.append_iff]
    exact ⟨hvps, hvisSem⟩
  have hvisReach : Reachable (Reachable ⊤ paramsModel.sem) idxPair.2.sem (Fin.append vps vis) :=
    idxPair.2.realizes.reachable_of_semCtx (Γ := I.params{ls}) (Fin.append vps vis)
      (Ctx.instL_append .. ▸ hvisCtx) (by
        have hbase : (fun p : Fin ι.nparams => Fin.append vps vis (p.castLE idxPair.2.sem.le)) = vps := by
          funext p; exact Fin.append_left vps vis p
        rwa [hbase])
  have hvisMem (i : Fin (ι.nindices s)) : vis i ∈ U_ (keyBound m hE₀ hB ls) := by
    have hmemAux : ∀ {b : Nat} {Δ : SemTele.{u} ι.nparams b} (hdom : Δ.DomsIn idxPair.1)
        (γ : Slots.{u} b) (hr : Reachable (Reachable ⊤ paramsModel.sem) Δ γ)
        (v : Fin b) (hv : ι.nparams ≤ v.val), γ v ∈ U_ idxPair.1 := by
      intro b Δ hdom
      induction hdom with
      | nil => intro _ _ v hv; exact absurd v.isLt (Nat.not_lt.mpr hv)
      | snoc hdomΔ hd ih =>
        intro γ hr v hv
        cases v using Fin.lastCases with
        | last =>
          have hlast := Reachable.last hr
          exact mem_type_of_mem (hd _) hlast
        | cast v' =>
          have hv' : ι.nparams ≤ v'.val := hv
          exact ih (Fin.init γ) (Reachable.init hr) v' hv'
    have h := hmemAux idxPair.2.bounded (Fin.append vps vis) hvisReach
      (Fin.natAdd ι.nparams i) (Nat.le_add_right _ _)
    rw [Fin.append_right] at h
    exact type_mono hle h
  exact pair_mem_type (numeral_mem_type _ _) (encode_fin_mem_type hvisMem)

include hE₀ hvalid hlevel in
/-- `primaryStep` maps `Set.Iic (prod (U_ (keyBound ...)) (closedSet ...))` into itself. -/
theorem primaryStep_mapsTo
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive r).tele)
    (_hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    Set.MapsTo (primaryStep m ls vps level I)
      (Set.Iic (prod (U_ (keyBound m hE₀ hB ls)) (closedSet m S hvalid ls vps level I)))
      (Set.Iic (prod (U_ (keyBound m hE₀ hB ls)) (closedSet m S hvalid ls vps level I))) := by
  intro X hX z hz
  classical
  have hXsub (s : Fin ι.nsorts) (vis : Slots (ι.nindices s)) :
      fibreOp X (sortKey s.val (encode vis)) ⊆ closedSet m S hvalid ls vps level I :=
    fun v hv => (pair_mem_prod.mp (hX (mem_fibre.mp hv))).2
  have hWmem : closedSet m S hvalid ls vps level I ∈ U_ level :=
    closedSet_mem_type m S hvalid ls vps level I
  have hXmem (s : Fin ι.nsorts) (vis : Slots (ι.nindices s)) :
      fibreOp X (sortKey s.val (encode vis)) ∈ U_ level :=
    mem_type_of_subset hWmem (hXsub s vis)
  obtain ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩ := (mem_primaryStep m ls vps level hvps).mp hz
  refine pair_mem_prod.mpr ⟨targetKey_mem_keyBound m hE₀ hB ls vps hvps s c vfds hctx, ?_⟩
  -- Build `.prim s c` node in `closedSet`
  have hposI : I.level{ls}.eval ![] ≠ 0 := by omega
  have hordDomsMem : SemTele.DomsMemAt level (· = vps) (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})) := by
    have htele : TeleWF E₀ I.LevelOK I.params (I.ctors s c).ordinaryTele := by
      suffices ∀ (len : Nat) (hlen : len ≤ (ι.ctors s c).nfields),
          TeleWF E₀ I.LevelOK I.params ((I.ctors s c).ordinaryTeleAux len hlen) from
        this _ le_rfl
      intro len
      induction len with
      | zero => intro _; exact .nil
      | succ len ih =>
        intro hlen
        exact .snoc (ih _) ⟨((I.ctors s c).ordinary ⟨len, hlen⟩).level,
          hordSmall s c ⟨len, hlen⟩, ((hB.ctors s c).ordinary ⟨len, hlen⟩).typeExact⟩
    exact teleWF_domsMemAt m hE₀ htele ls (fun u hu => by
      have h1 := hu (fun p => (ls p).eval ![])
      have h1' : Nat.imax (u{ls}.eval ![]) (I.level{ls}.eval ![]) ≤ I.level{ls}.eval ![] := by
        simpa only [Level.eval_inst, Level.eval_imax, Function.comp_def] using h1
      exact (Nat.le_of_imax_le h1' hposI).trans (by omega)) hvps
  have hordReach : Reachable (· = vps) (primOrdGuard m ls level I s c) (Fin.append vps vfds) := by
    unfold primOrdGuard
    rw [guardTele_reachable_iff hordDomsMem]
    exact SemCtx.reachable_denote (Ctx.instL_append .. ▸ hctx)
  have hrecDomsMem (r : Fin (ι.ctors s c).nrecFields) :
      SemTele.DomsMemAt level (· = Fin.append vps vfds)
        (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls})) :=
    teleWF_domsMemAt m hE₀ (hrecSmall s c r) ls (fun u hu => by
      have h1 := hu (fun p => (ls p).eval ![])
      have h1' : Nat.imax (u{ls}.eval ![]) (I.level{ls}.eval ![]) ≤ I.level{ls}.eval ![] := by
        simpa only [Level.eval_inst, Level.eval_imax, Function.comp_def] using h1
      exact (Nat.le_of_imax_le h1' hposI).trans (by omega)) hctx
  let sh : NodeShape m S hvalid ls vps level I := .prim s c ⟨Fin.append vps vfds, hordReach⟩
  let ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u} := fun ⟨r, ⟨d, _⟩⟩ =>
    Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))
  have hchMem : ∀ b, ch b ∈ closedSet m S hvalid ls vps level I := by
    rintro ⟨r, ⟨d, hd⟩⟩
    dsimp only [ch]
    let δ : Slots ((ι.ctors s c).recursiveArity r) :=
      fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)
    have hbase_d : (fun x : Fin (ι.nparams + (ι.ctors s c).nfields) => d (x.castAdd _)) = Fin.append vps vfds := by
      simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = _)) hd
    have hdEq : Fin.append (Fin.append vps vfds) δ = d := by
      rw [← hbase_d]; exact Fin.append_castAdd_natAdd
    have hd_real : Reachable (· = Fin.append vps vfds)
        (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls}))
        (Fin.append (Fin.append vps vfds) δ) := by
      rw [← hdEq] at hd
      exact (guardTele_reachable_iff (hrecDomsMem r) _).mp hd
    have hr := hrecs r
    simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
      RecField.instantiatedIndices_id] at hr
    rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hr
    have hr' : vrecFds r ∈ (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls})).pi
        (fun d' => (candAtoms m ls vps level X)[d']⟦
          (I.map (.step .refl)).sortType .here ((ι.ctors s c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd _)).wkN _)
            (fun i => (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls})⟧)
        (Fin.append vps vfds) := by
      refine SemTele.mem_pi_of_proj_eq (fn := vrecFds r) (fun j δ' => by
        simp only [Inductive.map, Ctor.map, RecField.map]
        rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
          Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.proj_instL])
        (fun _ _ happ => happ) hr
    have happ := Reachable.apps_mem_of_base hd_real (fun _ => by simp) hr'
    simp only [Fin.append_right] at happ
    let γ := Fin.append (Fin.append vps vfds) δ
    suffices ∀ (tgt : ι.SortIdx)
        (idxs : Fin (ι.allNindices tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
        Aczel.apps (vrecFds r) δ ∈ (candAtoms m ls vps level X)[γ]⟦
          (I.map (.step .refl)).sortType .here tgt ls
            (fun p => (Expr.var (p.castAdd _)).wkN _) (fun i => (idxs i){ls})⟧ →
        Aczel.apps (vrecFds r) δ ∈ closedSet m S hvalid ls vps level I from
      this ((ι.ctors s c).recursiveTarget r)
        (fun i => ((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here) happ
    intro tgt idxs happ'
    cases tgt with
    | inl s' =>
      have hpsX : (fun p : Fin ι.nparams =>
          (candAtoms m ls vps level X)[γ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
        funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
      simp only [Inductive.sortType_inl, Expr.denote, hpsX] at happ'
      rw [candAtoms_here_of_mem m ls vps level s' _ (hXmem s' _)] at happ'
      exact hXsub s' _ happ'
    | inr a =>
      have hpsEq : (fun q : Fin (I.auxSorts a).containerSig.nparams =>
          (candAtoms m ls vps level X)[γ]⟦
            (I.map (.step .refl)).auxParams .here a ls
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧) =
          (fun q => (candAtoms m ls vps level X)[vps]⟦((I.auxSorts a).params q){ls}⟧) := by
        funext q
        have h1 : (I.map (.step .refl)).auxParams .here a ls
            (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q =
            (((I.auxSorts a).params q){ls}).subst
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) := by
          change (((((I.auxSorts a).params q).mapHead
            ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here){ls}).subst _ = _
          rw [Expr.instSelf_liftSelf_step]
        rw [h1, Expr.denote_subst]
        have hsub : (fun p : Fin ι.nparams => (candAtoms m ls vps level X)[γ]⟦
            (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)⟧) = vps := by
          funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
        rw [hsub]
      simp only [Inductive.sortType_inr, Expr.denote] at happ'
      change Aczel.apps (vrecFds r) δ ∈ candAtoms m ls vps level X
          (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
            (fun q : Fin (I.auxSorts a).containerSig.nparams =>
              (candAtoms m ls vps level X)[γ]⟦(I.map (.step .refl)).auxParams .here a ls
                (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧)
            (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
              (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) at happ'
      rw [hpsEq] at happ'
      have hidxA : (S (auxIdx a)).sig.nindices (S (auxIdx a)).sort =
          (I.auxSorts a).containerSig.nindices (I.auxSorts a).sort := (haux a).nindices_eq
      let visA : Slots ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort) :=
        fun i => (candAtoms m ls vps level X)[γ]⟦(idxs ((i.cast hidxA).cast (I.auxSorts a).nindices_eq)){ls}⟧
      have hmapX : candAtoms m ls vps level X
          (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
            (fun q => (candAtoms m ls vps level X)[vps]⟦((I.auxSorts a).params q){ls}⟧)
            (fun i => (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) =
          stateFibre m S ls vps level (auxIdx a) X visA := by
        have hstep := congrFun (candAtoms_map m ls vps level X)
          (.ind (I.auxSorts a).head (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
            (fun q => (candAtoms m ls vps level X)[vps]⟦((I.auxSorts a).params q){ls}⟧)
            (fun i => (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧))
        have hstEq := stateFibre_eq_of_stateEqNoRec m ls vps level hvps hlevel (haux a) X visA
          (fun i => (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)
          (fun _ => rfl)
        exact hstep.trans hstEq.symm
      rw [hmapX] at happ'
      exact stateFibre_subset_closedSet m hE₀ S hvalid ls vps level hlevel hvps hXsub _ (auxIdx a) visA happ'
  have heval : evalNode m S hvalid ls vps level I sh ch =
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) := by
    unfold evalNode
    dsimp only [sh]
    congr 1
    congr 1
    · funext f; exact Fin.append_right vps vfds f
    · congr 1
      funext r
      have hcong := SemTele.fold_congr (primRecGuard m ls level I s c r)
        Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) (Fin.append vps vfds)
        (leaf₁ := fun d => if h : Reachable (· = Fin.append vps vfds) (primRecGuard m ls level I s c r) d then
            Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)) else ∅)
        (leaf₂ := fun d => Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)))
        fun d hd => dite_eq_left hd
      change SemTele.fold Aczel.lam
        (fun d => if h : Reachable (· = Fin.append vps vfds) (primRecGuard m ls level I s c r) d then
          Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)) else ∅)
        (primRecGuard m ls level I s c r) (Fin.append vps vfds) = vrecFds r
      rw [hcong]
      change (primRecGuard m ls level I s c r).lam _ _ = vrecFds r
      unfold primRecGuard
      rw [guardTele_lam_eq (hrecDomsMem r)]
      have hr := hrecs r
      simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
        RecField.instantiatedIndices_id] at hr
      rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hr
      have hr' : vrecFds r ∈ (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls})).pi
          (fun d' => (candAtoms m ls vps level X)[d']⟦
            (I.map (.step .refl)).sortType .here ((ι.ctors s c).recursiveTarget r) ls
              (fun p => (Expr.var (p.castAdd _)).wkN _)
              (fun i => (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls})⟧)
          (Fin.append vps vfds) :=
        SemTele.mem_pi_of_proj_eq (fn := vrecFds r) (fun j δ' => by
          simp only [Inductive.map, Ctor.map, RecField.map]
          rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.proj_instL])
          (fun _ _ happ => happ) hr
      have hid := SemTele.lamAt_id _ _ (Fin.append vps vfds) (vrecFds r) hr'
      simpa only [SemTele.lam, SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] using hid
  rw [← heval]
  exact evalNode_mem_closedSet m S hvalid ls vps level I sh ch hchMem

/-- The Knaster-Tarski least fixed point table for the primary sorts of `I` at `(ls, vps)`. -/
noncomputable def fixTable : ZFSet.{u} :=
  ZFSet.lfp (prod (U_ (keyBound m hE₀ hB ls)) (closedSet m S hvalid ls vps level I))
    (primaryStep m ls vps level I)

theorem fixTable_subset :
    fixTable m hE₀ hB S hvalid ls vps level ⊆
      prod (U_ (keyBound m hE₀ hB ls)) (closedSet m S hvalid ls vps level I) :=
  ZFSet.lfp_subset

theorem fixTable_fibre_subset (key : ZFSet.{u}) :
    fibreOp (fixTable m hE₀ hB S hvalid ls vps level) key ⊆
      closedSet m S hvalid ls vps level I :=
  fun _ hv => (pair_mem_prod.mp (fixTable_subset m hE₀ hB S hvalid ls vps level (mem_fibre.mp hv))).2

theorem fixTable_fibre_mem_type (key : ZFSet.{u}) :
    fibreOp (fixTable m hE₀ hB S hvalid ls vps level) key ∈ U_ level :=
  mem_type_of_subset (closedSet_mem_type m S hvalid ls vps level I)
    (fixTable_fibre_subset m hE₀ hB S hvalid ls vps level key)

include hvalid hlevel in
theorem fixTable_fixed
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive r).tele)
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    primaryStep m ls vps level I (fixTable m hE₀ hB S hvalid ls vps level) =
      fixTable m hE₀ hB S hvalid ls vps level := by
  have hWmem := closedSet_mem_type m S hvalid ls vps level I
  refine ZFSet.lfp_fixed
    (primaryStep_mapsTo m hE₀ hB S hvalid ls vps level hlevel auxIdx haux hordSmall hrecSmall hrecIdx hvps) ?_
  intro X hX Y hY hXY
  have hMem (Z : ZFSet.{u}) (hZ : Z ⊆ prod (U_ (keyBound m hE₀ hB ls)) (closedSet m S hvalid ls vps level I))
      (s : Fin ι.nsorts) (vis : Slots (ι.nindices s)) :
      fibreOp Z (sortKey s.val (encode vis)) ∈ U_ level :=
    mem_type_of_subset hWmem fun _ hv => (pair_mem_prod.mp (hZ (mem_fibre.mp hv))).2
  exact primaryStep_mono m S hvalid ls vps level hlevel auxIdx haux hrecIdx hvps hXY (hMem X hX) (hMem Y hY)

include hvalid hlevel in
theorem fixTable_emptySort
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive r).tele)
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (h0 : ι.nctors s = 0) (vis : Slots.{u} (ι.nindices s)) :
    fibreOp (fixTable m hE₀ hB S hvalid ls vps level) (sortKey s.val (encode vis)) = ∅ := by
  ext v
  simp only [notMem_empty, iff_false]
  intro hv
  have hmem := mem_fibre.mp hv
  rw [← fixTable_fixed m hE₀ hB S hvalid ls vps level hlevel auxIdx haux hordSmall hrecSmall hrecIdx hvps] at hmem
  obtain ⟨s₁, c₁, _, _, _, _, heq⟩ := (mem_primaryStep m ls vps level hvps).mp hmem
  have hkey := (pair_inj.mp heq).1
  obtain rfl : s = s₁ := Fin.ext (congrArg Prod.fst (sortKey_injective hkey))
  exact Fin.elim0 (c₁.cast h0)

include hvalid hlevel in
theorem fixTable_ctor_mem
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive r).tele)
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields)
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    (hrecs : ∀ r, vrecFds r ∈ (candAtoms m ls vps level (fixTable m hE₀ hB S hvalid ls vps level))[Fin.append vps vfds]⟦(((I.map (.step .refl)).ctors s c).recursive r).instantiatedType (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) ∈
      fibreOp (fixTable m hE₀ hB S hvalid ls vps level)
        (sortKey s.val (encode fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧)) := by
  refine mem_fibre.mpr ?_
  rw [← fixTable_fixed m hE₀ hB S hvalid ls vps level hlevel auxIdx haux hordSmall hrecSmall hrecIdx hvps]
  exact (mem_primaryStep m ls vps level hvps).mpr ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩

include hvalid hlevel in
theorem fixTable_posDecode
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
      ((I.ctors s c).recursive r).tele)
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) (v : ZFSet.{u})
    (hv : v ∈ fibreOp (fixTable m hE₀ hB S hvalid ls vps level) (sortKey s.val (encode vis))) :
    ∃ (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields)
      (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
      (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      (∀ r, vrecFds r ∈ (candAtoms m ls vps level (fixTable m hE₀ hB S hvalid ls vps level))[Fin.append vps vfds]⟦(((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
          (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
      (∀ i, m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧ = vis i) ∧
      v = entryValue (tagOf s c) (packFin vfds (tuple vrecFds)) := by
  have hmem := mem_fibre.mp hv
  rw [← fixTable_fixed m hE₀ hB S hvalid ls vps level hlevel auxIdx haux hordSmall hrecSmall hrecIdx hvps] at hmem
  obtain ⟨s₁, c, vfds, vrecFds, hctx, hrecs, heq⟩ := (mem_primaryStep m ls vps level hvps).mp hmem
  obtain ⟨hkey, hvEq⟩ := pair_inj.mp heq
  obtain rfl : s = s₁ := Fin.ext (congrArg Prod.fst (sortKey_injective hkey))
  have hvis : (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) = vis :=
    (Encode.injective (congrArg Prod.snd (sortKey_injective hkey))).symm
  exact ⟨c, vfds, vrecFds, hctx, hrecs, fun i => congrFun hvis i, hvEq⟩

end FixedParams


end NestedModel

end Metalean
