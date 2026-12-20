/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Builtin.Eq
public import Metalean.SetSemantics.Consistency.Inductive
public import Metalean.SetSemantics.Consistency.NestedModel

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs}

noncomputable def Env.Model.addQuotient {pre : Env ζ}
    {qr : QuotRule} {ηeq : Head ζ (.inductive Eq.sig)} (m : Env.Model.{u} pre) (hwf : EntryWF pre (.quot (qr := qr) ηeq)) :
    Env.Model.{u} (pre.snoc (.quot (qr := qr) ηeq)) := by
  have heq : Eq.Sem m.atoms ηeq :=
    have .quot hblock := hwf
    Eq.Sem.of_model m hblock
  let equality : Level 0 → ZFSet → ZFSet → ZFSet → ZFSet :=
    fun l α x y => m.atoms (.ind ηeq ⟨0, by decide⟩ (fun _ => l) ![α, x] ![y])
  let fresh : Atom (.snoc ζ (.quot qr)) 0 → ZFSet.{u}
    | .quot .here l a r => quotientCarrier ((qr.level l).eval ![]) a r
    | .quotMk .here l a r x => quotientMk ((qr.level l).eval ![]) a r x
    | .quotLift .here l₁ l₂ _ _ _ fn _ c =>
      quotientLiftResult ((qr.level l₁).eval ![]) (l₂.eval ![]) fn c
    | .quotInd .here _ _ _ _ _ _ => proof
    | _ => ∅
  have hatoms := atomBelow.map m.atoms fresh
  have hseparates (l) : EqualitySeparates (l.eval ![]) (equality l) := by
    simpa [equality] using heq.separates l
  have hequality (u b x y) : atomBelow m.atoms fresh
        (.ind (pre.snoc (.quot (qr := qr) ηeq) |>.get .here).eqHead
          ⟨0, by decide⟩ (fun _ => u) ![b, x] ![y])
      = equality u b x y :=
    congrFun hatoms (.ind ηeq ⟨0, by decide⟩ (fun _ => u) ![b, x] ![y])
  refine m.snoc fresh (.quot (Quot.RulesSound.ofValues .here equality
    hseparates hequality ?_ ?_ ?_ ?_))
  all_goals intros
  all_goals simp! [atomBelow, fresh, Head.unstep]

theorem Env.Model.atomsMap_addQuotient {pre : Env ζ}
    {qr : QuotRule} {ηeq : Head ζ (.inductive Eq.sig)} (m : Env.Model.{u} pre) (hwf : EntryWF pre (.quot (qr := qr) ηeq)) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.quot qr)) m.atoms (m.addQuotient hwf).atoms := by
  unfold Env.Model.addQuotient
  exact atomBelow.map m.atoms _

inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

/-- Model-support predicate for a single environment entry at its declaring predecessor `E`.

Scope:
- Non-inductive entries (`.def`, `.opaque`, `.quot`, and `.axiom`) satisfy `True` here;
  axiom-freedom (`¬ IsAxiom entry`) is required separately by `Env.Model.extend` and `Con`.
- An ordinary inductive block (`ι.nnested = 0`) requires `I.SetSmall E`.
- A genuinely nested inductive block (`ι.nnested ≠ 0`) requires `I.NestedSupported₀ E`, which
  covers both positive-level and vanishing-level (`Prop`, `Sort u`, `imax`) nested blocks. -/
@[expose] def Entry.SetSupported {ζ : Sigs} {sig : Sig} (E : Env ζ) : Entry ζ sig → Prop
  | .inductive (ι := ι) I => I.SetSmall E ∨ (ι.nnested ≠ 0 ∧ I.NestedSupported₀ E)
  | _ => True

inductive Env.Prefix.ForallEnv (p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop) :
    {ζ₁ ζ₂ : Sigs} → {E₁ : Env ζ₁} → {E₂ : Env ζ₂} → Env.Prefix E₁ E₂ → Prop
  | refl {ζ : Sigs} {E : Env ζ} : ForallEnv p (Env.Prefix.refl : Env.Prefix E E)
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {entry : Entry ζ₂ sig} {pre : Env.Prefix E₁ E₂} :
    ForallEnv p pre → p E₂ entry → ForallEnv p (pre.step : Env.Prefix E₁ (E₂.snoc entry))

noncomputable def Env.Model.extend {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as)
    (h : Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre)
    (hE : EnvWF E₂)
    (m : Model E₁) :
    Model E₂ := by
  induction pre with
  | refl => exact m
  | @step ζ₂ sig E₁ E₂ entry pre ih =>
    have hwf : EntryWF E₂ entry :=
      have .snoc _ hwf := hE
      hwf
    have hprefix : Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre :=
      have .step hprefix _ := h
      hprefix
    have hentry : ¬ IsAxiom entry ∧ entry.SetSupported E₂ :=
      have .step _ hentry := h
      hentry
    have hpre : EnvWF E₂ := hE.comap (.step .refl)
    let m := ih hprefix hpre m
    cases entry with
    | «axiom» type => exact (hentry.1 (.intro type)).elim
    | «opaque» => exact m.addOpaque hpre hwf
    | «def» => exact m.addDef hpre hwf
    | «inductive» I =>
      open Classical in
      if hsmall : I.SetSmall E₂ then
        exact m.addInductive hpre hwf hsmall
      else
        have hnest := hentry.2.resolve_left hsmall
        exact m.addNestedInductive hpre hwf hnest.1 hnest.2
    | quot => exact m.addQuotient hwf

/-- A per-entry model-support predicate at the entry's declaring predecessor. -/
abbrev Support := ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop

/-- A one-step model extender for non-axiom entries satisfying `S`, preserving earlier atoms. -/
abbrev Extend (S : Support) :=
  ∀ {ζ sig} {E : Env ζ} {e : Entry ζ sig}, EnvWF E → EntryWF E e →
    ¬ IsAxiom e → S E e → (m : Env.Model.{0} E) →
    {m' : Env.Model.{0} (E.snoc e) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc e)).sigs) m.atoms m'.atoms}

/-- A model built step by step along an environment prefix, using `ext` on non-axiom entries
and an explicit validity witness at each axiom entry. -/
inductive ModeledPrefix (S : Support) (ext : Extend S)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (m₀ : Env.Model.{0} E₀) :
    {ζ : Sigs} → {E : Env ζ} → Env.Prefix E₀ E → Env.Model.{0} E → Type 1 where
  | refl : ModeledPrefix (@S) (@ext) m₀ .refl m₀
  | nonAx {ζ sig} {E : Env ζ} {e : Entry ζ sig} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m) (hw : EnvWF E) (he : EntryWF E e)
      (hn : ¬ IsAxiom e) (hs : S E e) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (ext hw he hn hs m).1
  | ax {ζ ℓ} {E : Env ζ} {ty : Expr ζ ℓ 0} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m)
      (hv : ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (m.addAxiom hv)

/-- Every `ModeledPrefix` preserves the seed model's atoms along the prefix. -/
theorem ModeledPrefix.atomsMap {S : Support} {ext : Extend S}
    {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} {m₀ : Env.Model.{0} E₀}
    {pre : Env.Prefix E₀ E} {m : Env.Model.{0} E}
    (mp : ModeledPrefix (@S) (@ext) m₀ pre m) :
    AtomsMap pre.sigs m₀.atoms m.atoms := by
  induction mp with
  | refl =>
    funext a
    exact congrArg m₀.atoms ((Atom.functor 0).map_id_apply _ a)
  | @nonAx ζ' sig E' e pre' m' _ hw he hn hs ih =>
    exact ih.trans (ext hw he hn hs m').2
  | @ax ζ' ℓ E' ty pre' m' _ hv ih =>
    exact ih.trans (m'.atomsMap_addAxiom hv)

/-- One-step model extender for `Entry.SetSupported`, packaging `AtomsMap` preservation. -/
noncomputable def Extend.setSupported : Extend Entry.SetSupported := by
  intro ζ sig E e hE he hn hsupp m
  cases e with
  | «axiom» ty => exact (hn (.intro ty)).elim
  | «opaque» t => exact ⟨m.addOpaque hE he, m.atomsMap_addOpaque hE he⟩
  | «def» t v => exact ⟨m.addDef hE he, m.atomsMap_addDef hE he⟩
  | «inductive» I =>
    open Classical in
    if hsmall : I.SetSmall E then
      exact ⟨m.addInductive hE he hsmall, m.atomsMap_addInductive hE he hsmall⟩
    else
      have hnest := hsupp.resolve_left hsmall
      exact ⟨m.addNestedInductive hE he hnest.1 hnest.2,
        m.atomsMap_addNestedInductive hE he hnest.1 hnest.2⟩
  | quot ηeq => exact ⟨m.addQuotient he, m.atomsMap_addQuotient he⟩

end Metalean
