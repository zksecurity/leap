/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Axioms
public import Metalean.SetSemantics.Consistency.Extension

/-!
# Relative soundness and classical model existence

Theory-side soundness in every model (`model_sound`) and model existence from an arbitrary
modeled seed along any prefix whose axioms satisfy conversion-aware `ClassicalAxiomOK` and
whose non-axiom entries satisfy a supported predicate `S` (`classical_model_exists`).
-/

public section

universe u

namespace Metalean

open ZFSet

/-- Convertible types have equal denotations in every set model. -/
theorem TypeEq.denote_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {t₁ t₂ : Expr ζ ℓ n} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hty : E[Γ] ⊢ t₁ ≡ t₂ typ) (ls : Fin ℓ → Level 0)
    {γ : Slots.{u} n} (hγ : m.atoms[![]] ⊨ γ : Γ{ls}) :
    m.atoms[γ]⟦t₁{ls}⟧ = m.atoms[γ]⟦t₂{ls}⟧ := by
  induction hty with
  | single h =>
    obtain ⟨_, h⟩ := h
    exact (soundness m.semDecls m.semDeclRules hE (h.instLevel ls) γ hγ).eq
  | tail _ h ih =>
    obtain ⟨_, h⟩ := h
    exact ih.trans (soundness m.semDecls m.semDeclRules hE (h.instLevel ls) γ hγ).eq

/-- Closed convertible types have equal denotations in every set model. -/
theorem TypeEq.denote_eq_closed {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {t₁ t₂ : Expr ζ ℓ 0} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hty : E[.nil] ⊢ t₁ ≡ t₂ typ) (ls : Fin ℓ → Level 0) :
    m.atoms[![]]⟦t₁{ls}⟧ = m.atoms[![]]⟦t₂{ls}⟧ :=
  hty.denote_eq hE m ls .nil

/-- Monomorphic (`ℓ = 0`) closed convertible types have equal denotations in every set model. -/
theorem TypeEq.denote_eq_closed₀ {ζ : Sigs} {E : Env ζ}
    {t₁ t₂ : Expr ζ 0 0} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hty : E[.nil] ⊢ t₁ ≡ t₂ typ) :
    m.atoms[![]]⟦t₁⟧ = m.atoms[![]]⟦t₂⟧ := by
  induction hty with
  | single h =>
    obtain ⟨_, h⟩ := h
    exact (soundness m.semDecls m.semDeclRules hE h ![] .nil).eq
  | tail _ h ih =>
    obtain ⟨_, h⟩ := h
    exact ih.trans (soundness m.semDecls m.semDeclRules hE h ![] .nil).eq

/-- Truth in an arbitrary set model: consistency, unprovability of `Expr.falseTy`, and
semantic validity of every derivable closed typing at every ground level instantiation. -/
theorem model_sound {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) :
    E.Con ∧ (¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : Expr.falseTy) ∧
    ∀ {ℓ : Nat} {e T : Expr ζ ℓ 0}, E[.nil] ⊢ e : T →
      ∀ ls : Fin ℓ → Level 0, m.atoms[![]]⟦e{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧ := by
  have hmem : ∀ {ℓ : Nat} {e T : Expr ζ ℓ 0}, E[.nil] ⊢ e : T →
      ∀ ls : Fin ℓ → Level 0, m.atoms[![]]⟦e{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧ := fun h ls =>
    (soundness m.semDecls m.semDeclRules hE (h.instLevel ls) ![] .nil).mem
  refine ⟨con_wf ![] m.semDecls m.semDeclRules hE, ?_, hmem⟩
  rintro ⟨e, he⟩
  have h := (soundness m.semDecls m.semDeclRules hE he ![] .nil).mem
  simp at h

/-- One of the three standard classical axioms at its declaring predecessor, up to type
conversion, or an axiom whose type already has a closed proof in `E`. -/
inductive ClassicalAxiomOK {ζ : Sigs} (E : Env ζ) : {ℓ : Nat} → Expr ζ ℓ 0 → Prop
  | quotSound {ty : Expr ζ 1 0} (ηeq : Head ζ (.inductive Eq.sig)) {qr : QuotRule} (ηquot : Head ζ (.quot qr))
      (heq : (E.get ηeq).block = Eq.block)
      (hty : E[.nil] ⊢ ty ≡ ClassicalEnv.quotSoundType ηeq ηquot typ) : ClassicalAxiomOK E ty
  | propext {ty : Expr ζ 0 0} (ηeq : Head ζ (.inductive Eq.sig)) (ηiff : Head ζ (.inductive Iff.sig))
      (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block)
      (hty : E[.nil] ⊢ ty ≡ ClassicalEnv.propextType ηeq ηiff typ) : ClassicalAxiomOK E ty
  | choice {ty : Expr ζ 1 0} (ηne : Head ζ (.inductive Nonempty.sig))
      (hne : (E.get ηne).block = Nonempty.block)
      (hty : E[.nil] ⊢ ty ≡ ClassicalEnv.classicalChoiceType ηne typ) : ClassicalAxiomOK E ty
  | provable {ℓ : Nat} {ty e : Expr ζ ℓ 0} (h : E[.nil] ⊢ e : ty) : ClassicalAxiomOK E ty

/-- Every `ClassicalAxiomOK` axiom type is inhabited at every ground level valuation in every
model of a well-formed environment `E`. -/
theorem ClassicalAxiomOK.valid {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ty : Expr ζ ℓ 0}
    (hE : EnvWF E) (m : Env.Model.{u} E) (h : ClassicalAxiomOK E ty) :
    ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧ := by
  intro ls
  cases h with
  | quotSound ηeq ηquot heq hty =>
    rw [hty.denote_eq_closed hE m ls]
    exact ClassicalEnv.quotSound_valid m heq ls
  | propext ηeq ηiff heq hiff hty =>
    rw [hty.denote_eq_closed hE m ls]
    exact ClassicalEnv.propext_valid m hiff heq ls
  | choice ηne hne hty =>
    rw [hty.denote_eq_closed hE m ls]
    exact ClassicalEnv.classicalChoice_valid m hne ls
  | provable h =>
    exact ⟨_, (soundness m.semDecls m.semDeclRules hE (h.instLevel ls) ![] .nil).mem⟩

/-- Per-entry step condition combining `ClassicalAxiomOK` on axioms with a support predicate `S`
on all other entries. -/
@[expose] def StepOK (S : Support) : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop
  | _, _, E, .axiom ty => ClassicalAxiomOK E ty
  | _, _, E, e => S E e

/-- Model existence from an arbitrary modeled seed along any well-formed prefix satisfying
`StepOK S`. -/
theorem classical_model_exists (S : Support) (ext : Extend S)
    {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} (m₀ : Env.Model.{0} E₀)
    (pre : Env.Prefix E₀ E) (hE : EnvWF E)
    (h : Env.Prefix.ForallEnv (StepOK S) pre) :
    Nonempty (Σ m : Env.Model.{0} E, ModeledPrefix (@S) (@ext) m₀ pre m) := by
  induction pre with
  | refl => exact ⟨⟨m₀, .refl⟩⟩
  | @step ζ' sig E₁ E' entry pre ih =>
    have .snoc hE' hwf := hE
    have .step hpre hentry := h
    obtain ⟨⟨m, mp⟩⟩ := ih m₀ hE' hpre
    cases entry with
    | «axiom» ty =>
      have hv := hentry.valid hE' m
      exact ⟨⟨m.addAxiom hv, .ax mp hv⟩⟩
    | «opaque» t =>
      exact ⟨⟨(ext hE' hwf nofun hentry m).1, .nonAx mp hE' hwf nofun hentry⟩⟩
    | «def» t v =>
      exact ⟨⟨(ext hE' hwf nofun hentry m).1, .nonAx mp hE' hwf nofun hentry⟩⟩
    | «inductive» I =>
      exact ⟨⟨(ext hE' hwf nofun hentry m).1, .nonAx mp hE' hwf nofun hentry⟩⟩
    | quot ηeq =>
      exact ⟨⟨(ext hE' hwf nofun hentry m).1, .nonAx mp hE' hwf nofun hentry⟩⟩

/-- Specialization of `classical_model_exists` to `Entry.SetSupported`. -/
theorem classical_model_exists_setSupported
    {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} (m₀ : Env.Model.{0} E₀)
    (pre : Env.Prefix E₀ E) (hE : EnvWF E)
    (h : Env.Prefix.ForallEnv (StepOK Entry.SetSupported) pre) :
    Nonempty (Σ m : Env.Model.{0} E,
      ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) m₀ pre m) :=
  classical_model_exists Entry.SetSupported Extend.setSupported m₀ pre hE h

end Metalean
