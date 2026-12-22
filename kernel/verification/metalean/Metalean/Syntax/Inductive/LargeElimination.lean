/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Basic
public import Metalean.Level.Quot.Order
public import Metalean.Level.Quot.Relevance
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' : Nat}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
  {csig : CtorSig ι.nsorts ι.nnested}
  {u : Level ℓ} {ν : Param ℓ → Nat}

namespace Ctor

/-- At every valuation where the result is in Prop, each ordinary field is a proof
or is recoverable from a target index. Recursive fields require a uniformly zero result level. -/
structure Eligible (ctor : Ctor ζ ι s csig)
    (l : Level ι.nlevels) : Prop where
  ordinary (f : Fin csig.nfields) :
    (ctor.ordinary f).level ≤ l ∨
      ∃ i, (ctor.targetIndices i).isVar = some (ι.nparams + f.val)
  recursive (f : Fin csig.nrecFields) :
    l = .zero

theorem Eligible.of_zero_or_index {ctor : Ctor ζ ι s csig} {l : Level ι.nlevels}
    (ho : ∀ f, (ctor.ordinary f).level = .zero ∨
      ∃ i, (ctor.targetIndices i).isVar = some (ι.nparams + f.val))
    (hr : ∀ _ : Fin csig.nrecFields, l = .zero) : ctor.Eligible l :=
  ⟨fun f => (ho f).imp_left fun hz => by rw [hz]; exact fun _ => Nat.zero_le _, hr⟩

@[simp] theorem eligible_map (ctor : Ctor ζ₁ ι s csig)
    (pre : ζ₁ ⟶ ζ₂) (l : Level ι.nlevels) :
    (ctor.map pre).Eligible l ↔ ctor.Eligible l := by
  constructor
  · intro h
    exact ⟨fun f => by simpa [map, Field.map] using h.ordinary f, h.recursive⟩
  · intro h
    exact ⟨fun f => by simpa [map, Field.map] using h.ordinary f, h.recursive⟩

end Ctor

namespace Inductive

/-- The block has at most one inhabitant per index when its result level is zero.
This imposes no subsingleton requirement on its positive-level instances. -/
judgement Subsingleton (I : Inductive ζ ι) : Prop where

  ι.nnested = 0
  ∀ s, ∀ c c' : Fin (ι.nctors s), c = c'
  ∀ s c, (I.ctors s c).Eligible I.level
  ──────────────────── intro
  Subsingleton I

def LargeElim (I : Inductive ζ ι) : Prop :=
  I.Subsingleton ∨ Level.one ≤ I.level

def RecAllowed (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) : Prop :=
  I.Subsingleton ∨ l ≤ Level.imax l I.level{ls}

namespace Subsingleton

theorem no_nested (h : I.Subsingleton) : ι.nnested = 0 := by
  cases h with
  | intro hnested _ _ => exact hnested

theorem unique (h : I.Subsingleton) (s : Fin ι.nsorts) (c c' : Fin (ι.nctors s)) : c = c' := by
  cases h with
  | intro _ hunique _ => exact hunique s c c'

theorem eligible (h : I.Subsingleton) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.ctors s c).Eligible I.level := by
  cases h with
  | intro _ _ heligible => exact heligible s c

theorem nctors_eq_one (h : I.Subsingleton) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    ι.nctors s = 1 := by
  refine Nat.le_antisymm ?_ (Nat.zero_lt_of_lt c.isLt)
  by_contra hlt
  have h01 : (⟨0, by omega⟩ : Fin (ι.nctors s)) = ⟨1, by omega⟩ := h.unique s _ _
  simp at h01

end Subsingleton

theorem RecAllowed.subsingleton {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (h : I.RecAllowed ls l) (hl : l.eval ν ≠ 0) (hI : I.level{ls}.eval ν = 0) :
    I.Subsingleton := by
  rcases h with h | h
  · exact h
  · exact (hl ((Level.le_imax_iff.mp h) ν hI)).elim

theorem RecAllowed.zero (ls : Fin ι.nlevels → Level ℓ) : I.RecAllowed ls .zero :=
  .inr fun ν => by simp

theorem LargeElim.recAllowed (h : I.LargeElim) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    I.RecAllowed ls l := by
  rcases h with h | hlevel
  · exact .inl h
  · refine .inr (Level.le_imax_iff.mpr fun ν hzero => ?_)
    have hpositive : 1 ≤ I.level{ls}.eval ν := by
      rw [Level.eval_inst]
      exact hlevel fun p => (ls p).eval ν
    omega

theorem RecAllowed.instL {ls : Fin ι.nlevels → Level ℓ} (h : I.RecAllowed ls u)
    (ls' : Param ℓ → Level ℓ') : I.RecAllowed ls{ls'} u{ls'} := by
  rcases h with h | h
  · exact .inl h
  · refine .inr (Level.le_imax_iff.mpr fun ν hzero => ?_)
    have key := (Level.le_imax_iff.mp h) (Level.eval ν ∘ ls')
    simp only [Level.eval_inst, Function.comp_def, InstLevel.inst_tuple] at hzero key ⊢
    exact key hzero

@[simp] theorem subsingleton_map (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂) :
    (I.map pre).Subsingleton ↔ I.Subsingleton := by
  constructor <;> intro ⟨hnested, hunique, heligible⟩
  · exact ⟨hnested, hunique, fun s c => ((I.ctors s c).eligible_map pre I.level).mp (heligible s c)⟩
  · exact ⟨hnested, hunique, fun s c => ((I.ctors s c).eligible_map pre I.level).mpr (heligible s c)⟩

/-- Lemma 1.5(1): Relevance propagation to primary level for nested blocks. -/
theorem RecAllowed.level_rel_of_nested {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (hnested : 0 < ι.nnested) (h : I.RecAllowed ls l) (hl : l.rel = true) :
    I.level{ls}.rel = true := by
  rcases h with hsub | hle
  · exact absurd hsub.no_nested (by omega)
  · simp only [Level.rel, decide_eq_true_eq] at hl ⊢
    intro hzero
    apply hl
    apply Level.ext
    intro ν
    have h0 : I.level{ls}.eval ν = 0 := by rw [hzero]; rfl
    exact (Level.le_imax_iff.mp hle) ν h0

/-- Lemma 1.5(2): Relevance propagation to an inhabited auxiliary container under relevance domination. -/
theorem RecAllowed.aux_level_rel {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {containerLevel : Level ι.nlevels}
    (hnested : 0 < ι.nnested) (h : I.RecAllowed ls l) (hl : l.rel = true)
    (hdom : I.level ≤ Level.imax I.level containerLevel) :
    containerLevel{ls}.rel = true := by
  have hI : I.level{ls}.rel = true := h.level_rel_of_nested hnested hl
  simp only [Level.rel, decide_eq_true_eq] at hI ⊢
  intro hzero
  apply hI
  apply Level.ext
  intro ν
  have hc0 : containerLevel.eval (Level.eval ν ∘ ls) = 0 := by
    rw [← Level.eval_inst, hzero]; rfl
  rw [Level.eval_inst]
  exact (Level.le_imax_iff.mp hdom) (Level.eval ν ∘ ls) hc0

@[simp] theorem largeElim_map (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂) :
    (I.map pre).LargeElim ↔ I.LargeElim := by
  simp only [LargeElim, subsingleton_map]
  exact Iff.rfl

@[simp] theorem recAllowed_map (I : Inductive ζ₁ ι)
    (pre : ζ₁ ⟶ ζ₂) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (I.map pre).RecAllowed ls l ↔ I.RecAllowed ls l :=
  or_congr (I.subsingleton_map pre) Iff.rfl

end Inductive

end Metalean
