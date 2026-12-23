/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Eq
public import Metalean.Typing.Defs
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}

judgement EntryWF (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop where

  E[.nil] ⊢ t typ
  ──────────────────── «axiom» {ℓ : Nat} {t : Expr ζ ℓ 0}
  EntryWF E (.axiom t)

  E[.nil] ⊢ e : t
  E[.nil] ⊢ t typ
  ──────────────────── «opaque» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.opaque t)

  E[.nil] ⊢ t typ
  E[.nil] ⊢ e : t
  ──────────────────── «def» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.def t e)

  (E.get η).block = Eq.block
  ──────────────────── quot {qr : QuotRule} {η : Head ζ (.inductive Eq.sig)}
  EntryWF E (.quot (qr := qr) η)

  InductiveBlockWF E I
  ──────────────────── «inductive» {ι : IndSig} {I : Inductive ζ ι}
  EntryWF E (.inductive I)

theorem Expr.falseTy_isType (E : Env ζ) : E[.nil] ⊢ (.falseTy : Expr ζ 0 0) typ :=
  ⟨_, .forallEDF .sortDF (.var .sortDF) (.var .sortDF)⟩

inductive EnvWF : {ζ : Sigs} → Env ζ → Prop
  | nil :
    EnvWF .nil
  | snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} :
    EnvWF E →
    EntryWF E entry →
    EnvWF (.snoc E entry)

theorem EnvWF.comap {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.Prefix E₂) :
    EnvWF E₂ →
    EnvWF E₁ := by
  intro hE
  induction pre with
  | refl => exact hE
  | step _ ih => have .snoc hE _ := hE; exact ih hE

/-- (M10) Installed witness for an inductive head `η` in a raw environment `E`. -/
def InductiveWF (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (K : HeadRuleSet ζ := .all) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (I₀ : Inductive ζ₀ ι)
    (pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
    η = Head.here.map pre₀.sigs ∧ EnvWF E₀ ∧ InductiveBlockWF E₀ I₀ ∧ HeadRuleSet.MapsTo pre₀.sigs .noRec K ∧
      K.QuotRegular

/-- At the full rule set, the installed witness is the formation of the block in a well-formed predecessor. -/
theorem InductiveWF.all_iff {ι : IndSig} {η : Head ζ (.inductive ι)} :
    InductiveWF E η ↔
      ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (I₀ : Inductive ζ₀ ι) (pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
        η = Head.here.map pre₀.sigs ∧ EnvWF E₀ ∧ InductiveBlockWF E₀ I₀ := by
  constructor
  · rintro ⟨ζ₀, E₀, I₀, pre₀, hη, hE₀, hI₀, -, -⟩
    exact ⟨ζ₀, E₀, I₀, pre₀, hη, hE₀, hI₀⟩
  · rintro ⟨ζ₀, E₀, I₀, pre₀, hη, hE₀, hI₀⟩
    exact ⟨ζ₀, E₀, I₀, pre₀, hη, hE₀, hI₀, HeadRuleSet.MapsTo.all_right _ _, HeadRuleSet.all_quotRegular⟩

theorem InductiveWF.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ι : IndSig}
    {η : Head ζ₁ (.inductive ι)} {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂} (pre : E₁.as ⟶ E₂.as)
    (h : InductiveWF E₁ η K₁) (hK : K₁.MapsTo pre.sigs K₂ := by exact HeadRuleSet.MapsTo.all_right _ _)
    (hQ : K₂.QuotRegular := by exact HeadRuleSet.all_quotRegular) :
    InductiveWF E₂ (η.map pre.sigs) K₂ := by
  rcases h with ⟨ζ₀, E₀, I₀, pre₀, rfl, hE₀, hI₀, hK₀, -⟩
  have hsigs₀ := Env.forget.map_comp pre₀ pre
  dsimp at hsigs₀
  refine ⟨ζ₀, E₀, I₀, pre₀ ≫ pre, ?_, hE₀, hI₀, by rw [hsigs₀]; exact hK₀.comp hK, hQ⟩
  have hcomp := ConcreteCategory.congr_hom ((Head.functor _).map_comp pre₀.sigs pre.sigs) Head.here
  have hsigs := Env.forget.map_comp pre₀ pre
  dsimp at hcomp hsigs
  rw [hsigs, hcomp]

theorem EnvWF.inductiveWF {ι : IndSig} (hE : EnvWF E) (η : Head ζ (.inductive ι)) :
    InductiveWF E η := by
  induction hE with
  | nil => exact nomatch η
  | @snoc ζ₀ sig E₀ entry hE₀ hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I₀ =>
        have .«inductive» hI₀ := hentry
        exact ⟨ζ₀, E₀, I₀, 𝟙 _, rfl, hE₀, hI₀, HeadRuleSet.MapsTo.all_right _ _, HeadRuleSet.all_quotRegular⟩
    | there η₀ =>
      exact (ih η₀).map (.step .refl)

/--
It is not the case that every closed type has a closed inhabitant
This is for a particular environment.
This effectively means you cannot enter new things into the environment like
inductive types, or axioms or definitions.
However definitions are admissible because of let bindings/inlining.
-/
def Env.Con (E : Env ζ) : Prop :=
  ¬∀ t : Expr ζ 0 0, E[.nil] ⊢ t typ → ∃ e, E[.nil] ⊢ e : t

end Metalean
