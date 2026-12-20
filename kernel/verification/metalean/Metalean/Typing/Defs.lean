/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Env
public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Quot
public import Metalean.Syntax.Structure
import Mathlib.Logic.Relation
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ : Sigs}

/-- Classification of head-indexed rules in `DefeqR`. -/
inductive HeadRuleKind where
  | indDF
  | ctorDF
  | recrDF
  | iota
  | auxIota
  | etaStruct
  | constDF
  | delta
  | quotDF
  | quotMkDF
  | quotLiftDF
  | quotIndDF
  | quotIota
  deriving DecidableEq

/-- A head-rule subset permitting selected head rules at selected declarations. -/
structure HeadRuleSet (ζ : Sigs) where
  allow : ∀ {sig : Sig}, Head ζ sig → HeadRuleKind → Prop

namespace HeadRuleSet

/-- All head rules permitted. -/
def all {ζ : Sigs} : HeadRuleSet ζ := ⟨fun _ _ => True⟩

/-- Family-only head rules on `ζ₀.snoc (.inductive ι)`: all rules at strictly earlier heads,
only `indDF` at `Head.here`. -/
def noRec {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) :=
  ⟨fun η k =>
    match η with
    | .there _ => True
    | .here => k = .indDF⟩

/-- A head-rule set is quotient-regular if `quotMkDF` implies `quotDF` at every quotient head. -/
def QuotRegular {ζ : Sigs} (K : HeadRuleSet ζ) : Prop :=
  ∀ {qr : QuotRule} (η : Head ζ (.quot qr)), K.allow η .quotMkDF → K.allow η .quotDF

theorem all_quotRegular {ζ : Sigs} : (all (ζ := ζ)).QuotRegular :=
  fun _ _ => trivial

theorem noRec_quotRegular {ζ₀ : Sigs} {ι : IndSig} :
    (noRec (ζ₀ := ζ₀) (ι := ι)).QuotRegular := by
  intro _ η _
  cases η with
  | there _ => trivial

/-- Inclusion of head-rule sets. -/
def Le {ζ : Sigs} (K₁ K₂ : HeadRuleSet ζ) : Prop :=
  ∀ {sig : Sig} (η : Head ζ sig) (k : HeadRuleKind), K₁.allow η k → K₂.allow η k

/-- Compatibility of head-rule sets along a signature prefix morphism. -/
def MapsTo {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (K₁ : HeadRuleSet ζ₁) (K₂ : HeadRuleSet ζ₂) : Prop :=
  ∀ {sig : Sig} (η : Head ζ₁ sig) (k : HeadRuleKind), K₁.allow η k → K₂.allow (η.map pre) k

theorem MapsTo.all_right {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (K₁ : HeadRuleSet ζ₁) :
    MapsTo pre K₁ .all :=
  fun _ _ _ => trivial

theorem Le.all_right {ζ : Sigs} (K : HeadRuleSet ζ) : Le K .all :=
  fun _ _ _ => trivial

end HeadRuleSet

set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢[" K "] " e₁:51 " ≡ " e₂:51 " : " t:lead => DefeqR E K Γ e₁ e₂ t
set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢[" K "] " e:51 " : " t:lead => DefeqR E K Γ e e t

/-- Definitional equality with regularity, restricted to head-rule set `K`. -/
inductive DefeqR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  | var {n} {Γ : Ctx ζ ℓ 0 n} {v : Var n} {l} :
    E[Γ] ⊢[K] Γ.get v : .sort l →
    E[Γ] ⊢[K] .var v : Γ.get v

  | symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t} :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K] e₂ ≡ e₁ : t

  | trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t} :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K] e₂ ≡ e₃ : t →
    E[Γ] ⊢[K] e₁ ≡ e₃ : t

  | sortDF {n} {Γ : Ctx ζ ℓ 0 n} {l} :
    E[Γ] ⊢[K] .sort l : .sort (.succ l)

  | constDF {n nlevels kind} {Γ : Ctx ζ ℓ 0 n}
      {η : Head ζ (.const kind nlevels)} {ls l} :
    E[Γ] ⊢[K] (E.get η).constType{ls}.wkClosed : .sort l →
    (hK : K.allow η .constDF := by trivial) →
    E[Γ] ⊢[K] .const η ls : (E.get η).constType{ls}.wkClosed

  | indDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
      {η : Head ζ (.inductive ι)} {s ls ps₁ ps₂ is₁ is₂} :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (hK : K.allow η .indDF := by trivial) →
    E[Γ] ⊢[K] .ind η s ls ps₁ is₁ ≡ .ind η s ls ps₂ is₂ :
      .sort (E.get η).block.level{ls}

  | ctorDF {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
      {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
      {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
      {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ} :
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢[K] fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢[K] recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType
        (E.get η).block η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, E[Γ] ⊢[K] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f :
        .sort (fieldLevels f)) →
    (∀ f, E[Γ] ⊢[K] ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₂ fds₂ f :
        .sort (recFieldLevels f)) →
    E[Γ] ⊢[K] .ind η s ls ps₁
        (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂
        (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls} →
    (hK : K.allow η .ctorDF := by trivial) →
    E[Γ] ⊢[K] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

  | recrDF {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
      {s : ι.SortIdx} {ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂} :
    (E.get η).block.RecAllowed ls l →
    (∀ p, E[Γ] ⊢[K] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢[K] ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    (∀ t c, E[Γ] ⊢[K] mins₁ t c ≡ mins₂ t c : E.allCaseFnType η ls ps₁ ms₁ t c) →
    (∀ i, E[Γ] ⊢[K] is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    E[Γ] ⊢[K] maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁ →
    E[Γ] ⊢[K] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l →
    (hK : K.allow η .recrDF := by trivial) →
    E[Γ] ⊢[K] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡
      .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
        Inductive.motiveResult (ms₁ s) is₁ maj₁

  | appDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ f₁ f₂ a₁ a₂ t t'} :
    E[Γ] ⊢[K] t : .sort l₁ →
    E[Γ.snoc t] ⊢[K] t' : .sort l₂ →
    E[Γ] ⊢[K] f₁ ≡ f₂ : .forallE t t' →
    E[Γ] ⊢[K] a₁ ≡ a₂ : t →
    E[Γ] ⊢[K] t'.inst a₁ ≡ t'.inst a₂ : .sort l₂ →
    E[Γ] ⊢[K] .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  | lamDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ e₁' e₂' t'} :
    E[Γ] ⊢[K] t₁ ≡ t₂ : .sort l₁ →
    E[Γ.snoc t₁] ⊢[K] t' : .sort l₂ →
    E[Γ.snoc t₂] ⊢[K] t' : .sort l₂ →
    E[Γ.snoc t₁] ⊢[K] e₁' ≡ e₂' : t' →
    E[Γ.snoc t₂] ⊢[K] e₁' ≡ e₂' : t' →
    E[Γ] ⊢[K] .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  | forallEDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'} :
    E[Γ] ⊢[K] t₁ ≡ t₂ : .sort l₁ →
    E[Γ.snoc t₁] ⊢[K] t₁' ≡ t₂' : .sort l₂ →
    E[Γ.snoc t₂] ⊢[K] t₁' ≡ t₂' : .sort l₂ →
    E[Γ] ⊢[K] .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  | defeqDF {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂} :
    E[Γ] ⊢[K] t₁ ≡ t₂ : .sort l →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t₂

  | beta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t e' t'} :
    E[Γ] ⊢[K] t : .sort l₁ →
    E[Γ.snoc t] ⊢[K] t' : .sort l₂ →
    E[Γ.snoc t] ⊢[K] e' : t' →
    E[Γ] ⊢[K] e : t →
    E[Γ] ⊢[K] t'.inst e : .sort l₂ →
    E[Γ] ⊢[K] e'.inst e : t'.inst e →
    E[Γ] ⊢[K] .app (.lam t e') e ≡ e'.inst e : t'.inst e

  | zeta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t v r e'} :
    E[Γ] ⊢[K] t : .sort l₁ →
    E[Γ] ⊢[K] v : t →
    E[Γ] ⊢[K] r : .sort l₂ →
    E[Γ] ⊢[K] e'.inst v : r →
    E[Γ] ⊢[K] .letE t v e' ≡ e'.inst v : r

  | eta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t t'} :
    E[Γ] ⊢[K] t : .sort l₁ →
    E[Γ.snoc t] ⊢[K] t' : .sort l₂ →
    E[Γ.snoc t] ⊢[K] t.wk : .sort l₁ →
    E[Γ.snoc t] ⊢[K] e.wk : .forallE t.wk (t'.wkFrom n) →
    E[Γ] ⊢[K] e : .forallE t t' →
    E[Γ] ⊢[K] .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  | etaStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι}
      {η : Head ζ (.inductive ι)} {s c ls ps is maj}
      (h : (E.get η).block.IsStructure s c) :
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢[K] maj : .ind η s ls ps is →
    E[Γ] ⊢[K] h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (hK : K.allow η .etaStruct := by trivial) →
    E[Γ] ⊢[K] h.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps is

  | proofIrrel {n} {Γ : Ctx ζ ℓ 0 n} {p h₁ h₂} :
    E[Γ] ⊢[K] p : .prop →
    E[Γ] ⊢[K] h₁ : p →
    E[Γ] ⊢[K] h₂ : p →
    E[Γ] ⊢[K] h₁ ≡ h₂ : p

  | iota {n} {Γ : Ctx ζ ℓ 0 n} {ι}
      {η : Head ζ (.inductive ι)} {s c ls u ps ms mins fds recFds} :
    (E.get η).block.RecAllowed ls u →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps u t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f, E[Γ] ⊢[K] fds f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢[K] recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType
        (E.get η).block η ls ps (Fin.append ps fds)) →
    E[Γ] ⊢[K] (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u →
    E[Γ] ⊢[K] (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    E[Γ] ⊢[K] (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    (hK : K.allow η .iota := by trivial) →
    E[Γ] ⊢[K] (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds ≡
      (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
        (E.get η).block.iotaType η ls ps ms s c fds recFds

  | auxIota {n} {Γ : Ctx ζ ℓ 0 n} {ι}
      {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
      {ls u ps ms mins fds recFds} :
    (E.get η).block.RecAllowed ls u →
    (∀ p, E[Γ] ⊢[K] ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢[K] ms t : E.allMotiveType η ls ps u t) →
    (∀ t c₁, E[Γ] ⊢[K] mins t c₁ : E.allCaseFnType η ls ps ms t c₁) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields, E[Γ] ⊢[K] fds f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
        (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields, E[Γ] ⊢[K] recFds f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
        I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
        (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) →
    E[Γ] ⊢[K] E.auxIotaType η ls ps ms a c fds recFds : .sort u →
    E[Γ] ⊢[K] E.auxIotaLhs η ls u ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds →
    E[Γ] ⊢[K] (E.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds →
    (hK : K.allow η .auxIota := by trivial) →
    E[Γ] ⊢[K] E.auxIotaLhs η ls u ps ms mins a c fds recFds ≡
      (E.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds :
        E.auxIotaType η ls ps ms a c fds recFds

  | quotDF {n} {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)} {l α₁ α₂ r₁ r₂} :
    E[Γ] ⊢[K] α₁ ≡ α₂ : .sort l →
    E[Γ] ⊢[K] r₁ ≡ r₂ : Quot.relType α₁ →
    (hK : K.allow η .quotDF := by trivial) →
    E[Γ] ⊢[K] .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (qr.level l)

  | quotMkDF {n} {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)}
      {l α₁ α₂ r₁ r₂ a₁ a₂} :
    E[Γ] ⊢[K] α₁ ≡ α₂ : .sort l →
    E[Γ] ⊢[K] r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢[K] a₁ ≡ a₂ : α₁ →
    (hK : K.allow η .quotMkDF := by trivial) →
    E[Γ] ⊢[K] .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  | quotLiftDF {n} {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂} :
    E[Γ] ⊢[K] α₁ ≡ α₂ : .sort l₁ →
    E[Γ] ⊢[K] r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢[K] β₁ ≡ β₂ : .sort l₂ →
    E[Γ] ⊢[K] f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢[K] h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢[K] a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    (hK : K.allow η .quotLiftDF := by trivial) →
    E[Γ] ⊢[K] .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
      .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  | quotIndDF {n} {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)}
      {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂} :
    E[Γ] ⊢[K] α₁ ≡ α₂ : .sort l →
    E[Γ] ⊢[K] r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢[K] β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    E[Γ] ⊢[K] f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    E[Γ] ⊢[K] a₁ ≡ a₂ : .quot η l α₁ r₁ →
    E[Γ] ⊢[K] .app β₁ a₁ ≡ .app β₂ a₂ : .prop →
    (hK : K.allow η .quotIndDF := by trivial) →
    E[Γ] ⊢[K] .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  | quotIota {n} {Γ : Ctx ζ ℓ 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)}
      {l₁ l₂ α r β f h a} :
    E[Γ] ⊢[K] α : .sort l₁ →
    E[Γ] ⊢[K] r : Quot.relType α →
    E[Γ] ⊢[K] β : .sort l₂ →
    E[Γ] ⊢[K] f : .forallE α β.wk →
    E[Γ] ⊢[K] h : Quot.compatType (E.get η).eqHead l₂ α r β f →
    E[Γ] ⊢[K] a : α →
    E[Γ] ⊢[K] .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β →
    E[Γ] ⊢[K] .app f a : β →
    (hK : K.allow η .quotIota := by trivial) →
    E[Γ] ⊢[K] .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  | delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n}
      {η : Head ζ (.const .def nlevels)} {ls u} :
    E[Γ] ⊢[K] (E.get η).constType{ls}.wkClosed : .sort u →
    E[Γ] ⊢[K] (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed →
    (hK : K.allow η .delta := by trivial) →
    E[Γ] ⊢[K] .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed

/-- Full definitional equality (`DefeqR E .all`). -/
abbrev Defeq (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop :=
  DefeqR E .all Γ e₁ e₂ t

/-- Family-only definitional equality on `E₀.snoc (.inductive I)`. -/
abbrev DefeqNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  DefeqR (E₀.snoc (.inductive I)) .noRec Γ e₁ e₂ t

set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e₁:51 " ≡ " e₂:51 " : " t:lead => Defeq E Γ e₁ e₂ t
set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e:51 " : " t:lead => Defeq E Γ e e t

namespace DefeqR

variable {E : Env ζ} {K K₁ K₂ : HeadRuleSet ζ} {ℓ n : Nat}
  {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}

theorem mono (hK : K₁.Le K₂) :
    E[Γ] ⊢[K₁] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K₂] e₁ ≡ e₂ : t := by
  intro h
  induction h with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ hr ih => exact .constDF ih (hK _ _ hr)
  | indDF _ _ hr ihps ihis => exact .indDF ihps ihis (hK _ _ hr)
  | ctorDF _ _ _ _ _ _ hr ihps ihf ihr ihft ihrt iht =>
    exact .ctorDF ihps ihf ihr ihft ihrt iht (hK _ _ hr)
  | recrDF hal _ _ _ _ _ _ hr ihps ihms ihmins ihis ihmaj ihres =>
    exact .recrDF hal ihps ihms ihmins ihis ihmaj ihres (hK _ _ hr)
  | appDF _ _ _ _ _ iht iht' ihf iha ihr => exact .appDF iht iht' ihf iha ihr
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe ihe' => exact .lamDF iht iht' iht₂' ihe ihe'
  | forallEDF _ _ _ iht ih₁ ih₂ => exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe iht'e ihee => exact .beta iht iht' ihe' ihe iht'e ihee
  | zeta _ _ _ _ iht ihv ihr ihe => exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe => exact .eta iht iht' ihtw ihew ihe
  | etaStruct h _ _ _ hr ihps ihmaj ihre => exact .etaStruct h ihps ihmaj ihre (hK _ _ hr)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hal _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact .iota hal ihps ihms ihmins ihf ihr iht ihl ihra (hK _ _ hr)
  | auxIota hal _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact .auxIota hal ihps ihms ihmins ihf ihr iht ihl ihra (hK _ _ hr)
  | quotDF _ _ hr ihα ihr => exact .quotDF ihα ihr (hK _ _ hr)
  | quotMkDF _ _ _ hr ihα ihr iha => exact .quotMkDF ihα ihr iha (hK _ _ hr)
  | quotLiftDF _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF ihα ihr ihβ ihf ihh iha (hK _ _ hr)
  | quotIndDF _ _ _ _ _ _ hr ihα ihr ihβ ihf iha ihres =>
    exact .quotIndDF ihα ihr ihβ ihf iha ihres (hK _ _ hr)
  | quotIota _ _ _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha ihl ihra =>
    exact .quotIota ihα ihr ihβ ihf ihh iha ihl ihra (hK _ _ hr)
  | delta _ _ hr iht ihv => exact .delta iht ihv (hK _ _ hr)

theorem toDefeq :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁ ≡ e₂ : t :=
  mono (HeadRuleSet.Le.all_right K)

theorem left :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K] e₁ : t :=
  fun h => h.trans h.symm

theorem right :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ] ⊢[K] e₂ : t :=
  fun h => h.symm.trans h

theorem regular :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    (hK : K.QuotRegular := by exact HeadRuleSet.all_quotRegular) →
    ∃ l : Level ℓ, E[Γ] ⊢[K] t : .sort l := by
  intro h hK
  induction h with
  | var ht => exact ⟨_, ht⟩
  | symm _ ih => exact ih
  | trans _ _ ih₁ => exact ih₁
  | sortDF => exact ⟨_, .sortDF⟩
  | constDF htype => exact ⟨_, htype.left⟩
  | indDF => exact ⟨_, .sortDF⟩
  | ctorDF _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | recrDF _ _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | appDF _ _ _ _ htype => exact ⟨_, htype.left⟩
  | lamDF ht ht' => exact ⟨_, .forallEDF ht.left ht' ht'⟩
  | forallEDF => exact ⟨_, .sortDF⟩
  | defeqDF ht => exact ⟨_, ht.right⟩
  | beta _ _ _ _ htype => exact ⟨_, htype⟩
  | zeta _ _ htype => exact ⟨_, htype⟩
  | eta ht ht' => exact ⟨_, .forallEDF ht ht' ht'⟩
  | etaStruct _ _ _ _ _ _ ihmaj _ => exact ihmaj
  | proofIrrel hp => exact ⟨_, hp⟩
  | iota _ _ _ _ _ _ htype => exact ⟨_, htype⟩
  | auxIota _ _ _ _ _ _ htype => exact ⟨_, htype⟩
  | quotDF => exact ⟨_, .sortDF⟩
  | quotMkDF hα hr _ hmk =>
    exact ⟨_, .quotDF hα.left hr.left (hK _ hmk)⟩
  | quotLiftDF _ _ hβ => exact ⟨_, hβ.left⟩
  | quotIndDF _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | quotIota _ _ hβ => exact ⟨_, hβ.left⟩
  | delta htype => exact ⟨_, htype⟩

end DefeqR

namespace Defeq

@[app_unexpander Defeq]
meta def unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $e₁ $e₂ $t) =>
    if e₁ == e₂ then
      `($E[$Γ] ⊢ $e₁ : $t)
    else
      `($E[$Γ] ⊢ $e₁ ≡ $e₂ : $t)
  | _ => throw ()

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t t₁ t₂ : Expr ζ ℓ n}

theorem var {v : Var n} {l} (h : E[Γ] ⊢ Γ.get v : .sort l) : E[Γ] ⊢ .var v : Γ.get v :=
  DefeqR.var h
theorem symm (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : E[Γ] ⊢ e₂ ≡ e₁ : t := DefeqR.symm h
theorem trans (h₁ : E[Γ] ⊢ e₁ ≡ e₂ : t) (h₂ : E[Γ] ⊢ e₂ ≡ e₃ : t) : E[Γ] ⊢ e₁ ≡ e₃ : t :=
  DefeqR.trans h₁ h₂
theorem sortDF {l} : E[Γ] ⊢ .sort l : .sort (.succ l) := DefeqR.sortDF
theorem constDF {nlevels kind} {η : Head ζ (.const kind nlevels)} {ls l}
    (h : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l) :
    E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed :=
  DefeqR.constDF h trivial
theorem indDF {ι} {η : Head ζ (.inductive ι)} {s ls ps₁ ps₂ is₁ is₂}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) :
    E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps₂ is₂ : .sort (E.get η).block.level{ls} :=
  DefeqR.indDF hps his trivial
theorem ctorDF {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hf : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (hr : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType
        (E.get η).block η ls ps₁ (Fin.append ps₁ fds₁))
    (hft : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f))
    (hrt : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps₂ fds₂ f :
        .sort (recFieldLevels f))
    (ht : E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls}) :
    E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) :=
  DefeqR.ctorDF hps hf hr hft hrt ht trivial
theorem recrDF {ι} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂}
    (hal : (E.get η).block.RecAllowed ls l)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t)
    (hmins : ∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : E.allCaseFnType η ls ps₁ ms₁ t c)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) :
    E[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡
      .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁ :=
  DefeqR.recrDF hal hps hms hmins his hmaj hres trivial
theorem appDF {l₁ l₂ f₁ f₂ a₁ a₂ t t'}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t') (ha : E[Γ] ⊢ a₁ ≡ a₂ : t)
    (hres : E[Γ] ⊢ t'.inst a₁ ≡ t'.inst a₂ : .sort l₂) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁ :=
  DefeqR.appDF ht ht' hf ha hres
theorem lamDF {l₁ l₂ t₁ t₂ e₁' e₂' t'}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (ht' : E[Γ.snoc t₁] ⊢ t' : .sort l₂) (ht₂' : E[Γ.snoc t₂] ⊢ t' : .sort l₂)
    (he₁ : E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t') (he₂ : E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t') :
    E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t' :=
  DefeqR.lamDF ht ht' ht₂' he₁ he₂
theorem forallEDF {l₁ l₂ t₁ t₂ t₁' t₂'}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (h₁ : E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂) (h₂ : E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂) :
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂) :=
  DefeqR.forallEDF ht h₁ h₂
theorem defeqDF {l} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) (he : E[Γ] ⊢ e₁ ≡ e₂ : t₁) :
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ :=
  DefeqR.defeqDF ht he
theorem beta {l₁ l₂ e t e' t'}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (he' : E[Γ.snoc t] ⊢ e' : t') (he : E[Γ] ⊢ e : t)
    (hte : E[Γ] ⊢ t'.inst e : .sort l₂) (hee : E[Γ] ⊢ e'.inst e : t'.inst e) :
    E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e :=
  DefeqR.beta ht ht' he' he hte hee
theorem zeta {l₁ l₂ t v r e'}
    (ht : E[Γ] ⊢ t : .sort l₁) (hv : E[Γ] ⊢ v : t) (hr : E[Γ] ⊢ r : .sort l₂)
    (he : E[Γ] ⊢ e'.inst v : r) :
    E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r :=
  DefeqR.zeta ht hv hr he
theorem eta {l₁ l₂ e t t'}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (htw : E[Γ.snoc t] ⊢ t.wk : .sort l₁)
    (hew : E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n))
    (he : E[Γ] ⊢ e : .forallE t t') :
    E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t' :=
  DefeqR.eta ht ht' htw hew he
theorem etaStruct {ι} {η : Head ζ (.inductive ι)} {s c ls ps is maj}
    (h : (E.get η).block.IsStructure s c)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hreb : E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is) :
    E[Γ] ⊢ h.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps is :=
  DefeqR.etaStruct h hps hmaj hreb trivial
theorem proofIrrel {p h₁ h₂} (hp : E[Γ] ⊢ p : .prop) (h1 : E[Γ] ⊢ h₁ : p) (h2 : E[Γ] ⊢ h₂ : p) :
    E[Γ] ⊢ h₁ ≡ h₂ : p :=
  DefeqR.proofIrrel hp h1 h2
theorem iota {ι} {η : Head ζ (.inductive ι)} {s c ls u ps ms mins fds recFds}
    (hal : (E.get η).block.RecAllowed ls u)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps u t)
    (hmins : ∀ t c₁, E[Γ] ⊢ mins t c₁ : E.allCaseFnType η ls ps ms t c₁)
    (hf : ∀ f, E[Γ] ⊢ fds f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hr : ∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType
        (E.get η).block η ls ps (Fin.append ps fds))
    (ht : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u)
    (hl : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (hra : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds) :
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds ≡
      (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
        (E.get η).block.iotaType η ls ps ms s c fds recFds :=
  DefeqR.iota hal hps hms hmins hf hr ht hl hra trivial
theorem auxIota {ι} {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    {ls u ps ms mins fds recFds}
    (hal : (E.get η).block.RecAllowed ls u)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps u t)
    (hmins : ∀ t c₁, E[Γ] ⊢ mins t c₁ : E.allCaseFnType η ls ps ms t c₁)
    (hf : ∀ f : Fin (ι.auxCtors a c).ctorNfields, E[Γ] ⊢ fds f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
        (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le)))
    (hr : ∀ f : Fin (ι.auxCtors a c).ctorNrecFields, E[Γ] ⊢ recFds f :
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
        I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
        (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1)))
    (ht : E[Γ] ⊢ E.auxIotaType η ls ps ms a c fds recFds : .sort u)
    (hl : E[Γ] ⊢ E.auxIotaLhs η ls u ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds)
    (hra : E[Γ] ⊢ (E.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds :
      E.auxIotaType η ls ps ms a c fds recFds) :
    E[Γ] ⊢ E.auxIotaLhs η ls u ps ms mins a c fds recFds ≡
      (E.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds :
        E.auxIotaType η ls ps ms a c fds recFds :=
  DefeqR.auxIota hal hps hms hmins hf hr ht hl hra trivial
theorem quotDF {qr : QuotRule} {η : Head ζ (.quot qr)} {l α₁ α₂ r₁ r₂}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) :
    E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (qr.level l) :=
  DefeqR.quotDF hα hr trivial
theorem quotMkDF {qr : QuotRule} {η : Head ζ (.quot qr)} {l α₁ α₂ r₁ r₂ a₁ a₂}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : α₁) :
    E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁ :=
  DefeqR.quotMkDF hα hr ha trivial
theorem quotLiftDF {qr : QuotRule} {η : Head ζ (.quot qr)} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂) (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hh : E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁) :
    E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
      .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁ :=
  DefeqR.quotLiftDF hα hr hβ hf hh ha trivial
theorem quotIndDF {qr : QuotRule} {η : Head ζ (.quot qr)} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁)
    (hres : E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop) :
    E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁ :=
  DefeqR.quotIndDF hα hr hβ hf ha hres trivial
theorem quotIota {qr : QuotRule} {η : Head ζ (.quot qr)} {l₁ l₂ α r β f h a}
    (hα : E[Γ] ⊢ α : .sort l₁) (hr : E[Γ] ⊢ r : Quot.relType α)
    (hβ : E[Γ] ⊢ β : .sort l₂) (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (hh : E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f)
    (ha : E[Γ] ⊢ a : α)
    (hl : E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β)
    (hra : E[Γ] ⊢ .app f a : β) :
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β :=
  DefeqR.quotIota hα hr hβ hf hh ha hl hra trivial
theorem delta {nlevels : Nat} {η : Head ζ (.const .def nlevels)} {ls u}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (hv : E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed) :
    E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed :=
  DefeqR.delta ht hv trivial

theorem left : E[Γ] ⊢ e₁ ≡ e₂ : t → E[Γ] ⊢ e₁ : t := DefeqR.left
theorem right : E[Γ] ⊢ e₁ ≡ e₂ : t → E[Γ] ⊢ e₂ : t := DefeqR.right

theorem regular :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    ∃ l : Level ℓ, E[Γ] ⊢ t : .sort l :=
  fun h => DefeqR.regular h HeadRuleSet.all_quotRegular

end Defeq

theorem DefeqNoRec.toDefeq {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
    DefeqNoRec E₀ I Γ e₁ e₂ t →
    (E₀.snoc (.inductive I))[Γ] ⊢ e₁ ≡ e₂ : t :=
  DefeqR.toDefeq

variable {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat} {Γ Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}

def TypeEqR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun t₁ t₂ => ∃ u, E[Γ] ⊢[K] t₁ ≡ t₂ : .sort u

abbrev TypeEq (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  TypeEqR E .all Γ

abbrev TypeEqNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) :
    Expr (ζ₀.snoc (.inductive ι)) ℓ n → Expr (ζ₀.snoc (.inductive ι)) ℓ n → Prop :=
  TypeEqR (E₀.snoc (.inductive I)) .noRec Γ

notation:65 E "[" Γ "]" " ⊢ " t₁:51 " ≡ " t₂:51 " typ" => TypeEq E Γ t₁ t₂

def SubstEqR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n m : Nat}
    (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ₁ σ₂ : Subst ζ ℓ n m) : Prop :=
  ∀ v : Var n, E[Γ₂] ⊢[K] σ₁ v ≡ σ₂ v : (Γ₁.get v).subst σ₁

abbrev SubstEq (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m)
    (σ₁ σ₂ : Subst ζ ℓ n m) : Prop :=
  SubstEqR E .all Γ₁ Γ₂ σ₁ σ₂

notation:65 E "[" Γ₂ "]" " ⊢ " σ₁:51 " ≡ " σ₂:51 " ⊣ " Γ₁:51 => SubstEq E Γ₁ Γ₂ σ₁ σ₂

@[app_unexpander SubstEq]
meta def SubstEq.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ₁ $σ₂) => `($E[$Γ₂] ⊢ $σ₁ ≡ $σ₂ ⊣ $Γ₁)
  | _ => throw ()

def SubstWFR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n m : Nat}
    (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m) : Prop :=
  SubstEqR E K Γ₁ Γ₂ σ σ

abbrev SubstWF (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) : Prop :=
  SubstWFR E .all Γ₁ Γ₂ σ

notation:65 E "[" Γ₂ "]" " ⊢ " σ:51 " ⊣ " Γ₁:51 => SubstWF E Γ₁ Γ₂ σ

@[app_unexpander SubstWF]
meta def SubstWF.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ) => `($E[$Γ₂] ⊢ $σ ⊣ $Γ₁)
  | _ => throw ()

theorem SubstEqR.left {σ₁ σ₂ : Subst ζ ℓ n m} :
    SubstEqR E K Γ₁ Γ₂ σ₁ σ₂ →
    SubstWFR E K Γ₁ Γ₂ σ₁ :=
  fun h v => (h v).left

theorem SubstEq.left {σ₁ σ₂ : Subst ζ ℓ n m} :
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁ ⊣ Γ₁ :=
  SubstEqR.left

@[implicit_reducible] def IsTypeR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  ∃ u, E[Γ] ⊢[K] t : .sort u

abbrev IsType (E : Env ζ) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  IsTypeR E .all Γ t

notation:65 E "[" Γ "]" " ⊢ " t:51 " typ" => IsType E Γ t

def CtxWFR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Γ₁ t => IsTypeR E K Γ₁ t

abbrev CtxWF (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Prop :=
  CtxWFR E .all Γ

notation:65 E "[" Γ "]" " ⊢ " "ok" => CtxWF E Γ

def TeleWFR (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n m : Nat}
    (P : Level ℓ → Prop) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  Δ.Forall fun Δ' t => ∃ u, P u ∧ E[Γ ++ Δ'] ⊢[K] t : .sort u

abbrev TeleWF (E : Env ζ) {ℓ n m : Nat}
    (P : Level ℓ → Prop) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  TeleWFR E .all P Γ Δ

abbrev TeleWFNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n m : Nat}
    (P : Level ℓ → Prop) (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m) : Prop :=
  TeleWFR (E₀.snoc (.inductive I)) .noRec P Γ Δ

variable (E) {ι : IndSig} (I : Inductive ζ ι) {nfields : Nat} {s : Fin ι.nsorts}

def Inductive.IdxWF (Γ : Ctx ζ ℓ 0 n) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Prop :=
  ∀ i, E[Γ] ⊢ is i : I.indexType ls s ps is i

/-- (M3) Unrestricted ordinary field formation: no `I.LevelOK` bound. -/
structure FieldWF (Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields))
    (fd : Field ζ ι nfields) : Prop where
  typeExact : E[Γ] ⊢ fd.type : .sort fd.level

/-- (M4) Unrestricted primary recursive-field formation with `DefeqNoRec` target indices. -/
structure RecFieldWF (Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields))
    {arity : Nat} {target : ι.SortIdx} (fd : RecField ζ ι nfields arity target) : Prop where
  tele : TeleWF E (fun _ => True) Γ fd.tele
  indices :
    ∀ i : Fin (ι.allNindices target),
      DefeqNoRec E I ((Γ ++ fd.tele).map (.step .refl))
        (fd.indices i) (fd.indices i)
        ((E.snoc (.inductive I)).allIndexType .here Level.param target
          (fun p => .var ⟨p.val, by omega⟩) fd.indices i)

/-- Primary constructor well-formedness `(M3)`–`(M5)`. -/
structure CtorWF {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ ι s csig) : Prop where
  ordinary : ∀ f,
    FieldWF E (I.params ++ ctor.ordinaryTeleAux f.val (by omega)) (ctor.ordinary f)
  recursive : ∀ f,
    RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f)
  targetIndices :
    I.IdxWF E (I.params ++ ctor.ordinaryTele) s Level.param
      (fun p => .var ⟨p.val, by omega⟩) ctor.targetIndices

/-- (M8) Auxiliary constructor IH-slot certificate in `DefeqNoRec`. -/
structure AuxCtorWF (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) : Prop where
  ihTele : ∀ f : Fin (ι.auxCtors a c).nIhs,
    let E' := E.snoc (.inductive I)
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c
    TeleWFNoRec E I (fun _ => True) Γ_F (((I.auxSorts a).ctors c).ihTele f)
  ihIndices : ∀ (f : Fin (ι.auxCtors a c).nIhs) (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))),
    let E' := E.snoc (.inductive I)
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c
    let ac := (I.auxSorts a).ctors c
    DefeqNoRec E I (Γ_F ++ ac.ihTele f)
      (ac.ihIndices f i) (ac.ihIndices f i)
      (E'.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f) i)
  ihConv : ∀ f : Fin (ι.auxCtors a c).nIhs,
    let E' := E.snoc (.inductive I)
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c
    let ac := (I.auxSorts a).ctors c
    let j := (ι.auxCtors a c).ihFieldPos f
    TypeEqNoRec E I Γ_F
      (Ctx.get ⟨ι.nparams + j.val, by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ Γ_F)
      (Ctx.pi ((E'.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
        Level.param (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f))
        (ac.ihTele f))

/-- (M6)–(M8) Auxiliary sort certificate. -/
structure AuxSortWF (a : Fin ι.nnested) : Prop where
  relevance : 0 < ι.auxNctors a →
    let aux := I.auxSorts a
    I.level ≤ I.level.imax ((E.get aux.head).block.level{aux.levels})
  params : ∀ q : Fin (I.auxSorts a).containerSig.nparams,
    let E' := E.snoc (.inductive I)
    let aux := I.auxSorts a
    DefeqNoRec E I (I.params.map (.step .refl))
      (aux.params q) (aux.params q)
      ((E'.get (.there aux.head)).block.paramType aux.levels aux.params q)
  ctors : ∀ c : Fin (ι.auxNctors a), AuxCtorWF E I a c

/-- Per-block declaration certificate `(M1)`–`(M8)`. -/
structure InductiveBlockWF (E : Env ζ) (I : Inductive ζ ι) : Prop where
  params : TeleWF E (fun _ => True) .nil I.params
  indices : ∀ s : Fin ι.nsorts,
    TeleWF E (fun _ => True) I.params (I.indices s)
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    CtorWF E I (I.ctors s c)
  auxSorts : ∀ a : Fin ι.nnested, AuxSortWF E I a

namespace HeadRuleSet

/-- A head-rule set allows every rule at every quotient head. -/
def QuotAll {ζ : Sigs} (K : HeadRuleSet ζ) : Prop :=
  ∀ {qr : QuotRule} (η : Head ζ (.quot qr)) (k : HeadRuleKind), K.allow η k

theorem all_quotAll {ζ : Sigs} : (all (ζ := ζ)).QuotAll :=
  fun _ _ => trivial

theorem MapsTo.comp {ζ₁ ζ₂ ζ₃ : Sigs} {p₁ : ζ₁ ⟶ ζ₂} {p₂ : ζ₂ ⟶ ζ₃} {K₁ : HeadRuleSet ζ₁}
    {K₂ : HeadRuleSet ζ₂} {K₃ : HeadRuleSet ζ₃} (h₁ : MapsTo p₁ K₁ K₂) (h₂ : MapsTo p₂ K₂ K₃) :
    MapsTo (p₁ ≫ p₂) K₁ K₃ := by
  intro sig η k hk
  have hmap := ConcreteCategory.congr_hom ((Head.functor sig).map_comp p₁ p₂) η
  dsimp at hmap
  rw [hmap]
  exact h₂ _ _ (h₁ _ _ hk)

end HeadRuleSet

notation:65 E "[" Γ "]" " ⊢[" K "] " t₁:51 " ≡ " t₂:51 " typ" => TypeEqR E K Γ t₁ t₂
notation:65 E "[" Γ₂ "]" " ⊢[" K "] " σ₁:51 " ≡ " σ₂:51 " ⊣ " Γ₁:51 => SubstEqR E K Γ₁ Γ₂ σ₁ σ₂
notation:65 E "[" Γ₂ "]" " ⊢[" K "] " σ:51 " ⊣ " Γ₁:51 => SubstWFR E K Γ₁ Γ₂ σ
notation:65 E "[" Γ "]" " ⊢[" K "] " t:51 " typ" => IsTypeR E K Γ t
notation:65 E "[" Γ "]" " ⊢[" K "] " "ok" => CtxWFR E K Γ

end Metalean
