/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Batteries.Data.Fin.Coding
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Fintype.Basic
public import Metalean.Data.Fin
import Metalean.Meta.DeriveFunctor

@[expose] public section

namespace Metalean

open CategoryTheory

variable {nsorts nnested : Nat}

/-- Unified sort index: primary sorts (`Fin nsorts`) and auxiliary container views (`Fin nnested`). -/
abbrev SortIdx (nsorts nnested : Nat) : Type := Fin nsorts ⊕ Fin nnested

inductive ConstKind where
  | «axiom»
  | «opaque»
  | «def»
deriving DecidableEq, Repr

/--
This is the "shape" of a constructor, consisting of only numeric data.
It tells you in what ways you can legally index into it
-/
structure CtorSig (nsorts : Nat) (nnested : Nat := 0) where
  nfields : Nat
  nrecFields : Nat
  recursiveArity : Fin nrecFields → Nat
  recursiveTarget : Fin nrecFields → SortIdx nsorts nnested
deriving DecidableEq

/--
Numeric shape of an auxiliary container constructor's recursion slots.
-/
structure AuxCtorSig (nsorts nnested : Nat) where
  ctorNfields : Nat
  ctorNrecFields : Nat
  nIhs : Nat
  ihFieldPos : Fin nIhs → Fin (ctorNfields + ctorNrecFields)
  ihArity : Fin nIhs → Nat
  ihTarget : Fin nIhs → SortIdx nsorts nnested
deriving DecidableEq

/--
This is the "shape" of an inductive type, consisting of only numeric data.
It tells you in what ways you can legally index into it
-/
structure IndSig where
  nlevels : Nat
  nparams : Nat
  nsorts : Nat
  nnested : Nat := 0
  nindices (s : Fin nsorts) : Nat
  nctors (s : Fin nsorts) : Nat
  ctors (s : Fin nsorts) (c : Fin (nctors s)) : CtorSig nsorts nnested
  auxNindices (a : Fin nnested) : Nat
  auxNctors (a : Fin nnested) : Nat
  auxCtors (a : Fin nnested) (c : Fin (auxNctors a)) : AuxCtorSig nsorts nnested
deriving DecidableEq

namespace IndSig

abbrev SortIdx (ι : IndSig) : Type := Metalean.SortIdx ι.nsorts ι.nnested

@[reducible] def totalSorts (ι : IndSig) : Nat := ι.nsorts + ι.nnested

@[reducible] def allNindices (ι : IndSig) : ι.SortIdx → Nat
  | .inl s => ι.nindices s
  | .inr a => ι.auxNindices a

@[reducible] def allNctors (ι : IndSig) : ι.SortIdx → Nat
  | .inl s => ι.nctors s
  | .inr a => ι.auxNctors a

@[reducible] def allCtorNfields (ι : IndSig) : (s : ι.SortIdx) → Fin (ι.allNctors s) → Nat
  | .inl s, c => (ι.ctors s c).nfields
  | .inr a, c => (ι.auxCtors a c).ctorNfields

@[reducible] def allCtorNrecFields (ι : IndSig) : (s : ι.SortIdx) → Fin (ι.allNctors s) → Nat
  | .inl s, c => (ι.ctors s c).nrecFields
  | .inr a, c => (ι.auxCtors a c).ctorNrecFields

@[reducible] def allCtorArity (ι : IndSig) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Nat :=
  ι.allCtorNfields s c + ι.allCtorNrecFields s c

@[reducible] def allCtorNIhs (ι : IndSig) : (s : ι.SortIdx) → Fin (ι.allNctors s) → Nat
  | .inl s, c => (ι.ctors s c).nrecFields
  | .inr a, c => (ι.auxCtors a c).nIhs

@[reducible] def allCtorIhArity (ι : IndSig) :
    (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Fin (ι.allCtorNIhs s c) → Nat
  | .inl s, c, f => (ι.ctors s c).recursiveArity f
  | .inr a, c, f => (ι.auxCtors a c).ihArity f

@[reducible] def allCtorIhTarget (ι : IndSig) :
    (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Fin (ι.allCtorNIhs s c) → ι.SortIdx
  | .inl s, c, f => (ι.ctors s c).recursiveTarget f
  | .inr a, c, f => (ι.auxCtors a c).ihTarget f

@[reducible] def allCtorIhFieldPos (ι : IndSig) :
    (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Fin (ι.allCtorNIhs s c) →
      Fin (ι.allCtorArity s c)
  | .inl s, c, f => Fin.natAdd (ι.ctors s c).nfields f
  | .inr a, c, f => (ι.auxCtors a c).ihFieldPos f

@[reducible] def motivesEnd (ι : IndSig) : Nat := ι.nparams + ι.nsorts + ι.nnested
@[reducible] def casesEnd (ι : IndSig) : Nat :=
  ι.motivesEnd + Fin.sum ι.nctors + Fin.sum ι.auxNctors
@[reducible] def recrEnd (ι : IndSig) (s : ι.SortIdx) : Nat :=
  ι.casesEnd + ι.allNindices s + 1

/-- It is sometimes convenient to defer addition of bounds -/
inductive RecrBinder (ι : IndSig) (s : ι.SortIdx) where
  | param (p : Fin ι.nparams)
  | motive (t : ι.SortIdx)
  | case (t : ι.SortIdx) (c : Fin (ι.allNctors t))
  | index (i : Fin (ι.allNindices s))
  | major

namespace RecrBinder

variable {ι : IndSig} {s : ι.SortIdx}

/-- Reify the bound -/
@[simp] abbrev resolve : RecrBinder ι s → Fin (ι.recrEnd s)
  | .param p =>
      (((((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd
        (Fin.sum ι.nctors)).castAdd (Fin.sum ι.auxNctors)).castAdd (ι.allNindices s)).castSucc
  | .motive (.inl t) =>
      (((((t.natAdd ι.nparams).castAdd ι.nnested).castAdd
        (Fin.sum ι.nctors)).castAdd (Fin.sum ι.auxNctors)).castAdd (ι.allNindices s)).castSucc
  | .motive (.inr a) =>
      ((((a.natAdd (ι.nparams + ι.nsorts)).castAdd
        (Fin.sum ι.nctors)).castAdd (Fin.sum ι.auxNctors)).castAdd (ι.allNindices s)).castSucc
  | .case (.inl t) c =>
      ((((Fin.encodeSigma ι.nctors ⟨t, c⟩).natAdd ι.motivesEnd).castAdd
        (Fin.sum ι.auxNctors)).castAdd (ι.allNindices s)).castSucc
  | .case (.inr a) c =>
      (((Fin.encodeSigma ι.auxNctors ⟨a, c⟩).natAdd
        (ι.motivesEnd + Fin.sum ι.nctors)).castAdd (ι.allNindices s)).castSucc
  | .index i => (i.natAdd ι.casesEnd).castSucc
  | .major => Fin.last _

theorem resolve_surjective : Function.Surjective (@resolve ι s) := by
  intro v
  cases v using Fin.lastCases with
  | last => exact ⟨.major, rfl⟩
  | cast v =>
    cases v using Fin.addCases with
    | right i => exact ⟨.index i, rfl⟩
    | left v =>
      cases v using Fin.addCases with
      | right tag =>
        obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
          ⟨_, Fin.encodeSigma_decodeSigma ..⟩
        exact ⟨.case (.inr a) c, rfl⟩
      | left v =>
        cases v using Fin.addCases with
        | right tag =>
          obtain ⟨⟨t, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
            ⟨_, Fin.encodeSigma_decodeSigma ..⟩
          exact ⟨.case (.inl t) c, rfl⟩
        | left v =>
          cases v using Fin.addCases with
          | right a => exact ⟨.motive (.inr a), rfl⟩
          | left v =>
            cases v using Fin.addCases with
            | left p => exact ⟨.param p, rfl⟩
            | right t => exact ⟨.motive (.inl t), rfl⟩

end RecrBinder

end IndSig

namespace Eq

@[reducible] def ctorSig : CtorSig 1 0 where
  nfields := 0
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 2
  nsorts := 1
  nnested := 0
  nindices _ := 1
  nctors _ := 1
  ctors _ _ := ctorSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors a := a.elim0

end Eq

/-- The quotient formation rule is fixed when the family enters the signature. -/
inductive QuotRule where
  | legacy
  | raised
deriving DecidableEq

/-- This is the "shape" of any constant-like head -/
inductive Sig where
  | const (kind : ConstKind) (nlevels : Nat)
  | inductive (ι : IndSig)
  | quot (rule : QuotRule)
deriving DecidableEq

/-- Snoc list of signature shapes -/
inductive Sigs where
  | nil
  | snoc (ζ : Sigs) (sig : Sig)

namespace Sigs

def length : Sigs → Nat
  | .nil => 0
  | .snoc pre _ => pre.length + 1

/-- Data that one is a prefix of the other -/
inductive Prefix (ζ : Sigs) : Sigs → Type
  | refl : Prefix ζ ζ
  | step {ζ' : Sigs} {sig : Sig} :
    Prefix ζ ζ' → Prefix ζ (.snoc ζ' sig)

def Prefix.trans {ζ₁ ζ₂ ζ₃ : Sigs} (pre : Prefix ζ₁ ζ₂) :
    Prefix ζ₂ ζ₃ → Prefix ζ₁ ζ₃
  | .refl => pre
  | .step suffix => .step (pre.trans suffix)

instance : SmallCategory Sigs where
  Hom := Prefix
  id _ := .refl
  comp := Prefix.trans
  id_comp p := by
    induction p with
    | refl => rfl
    | step p ih => simp! [ih]
  comp_id _ := rfl
  assoc p₁ p₂ p₃ := by
    induction p₃ with
    | refl => rfl
    | step p₃ ih => simp! [ih]

end Sigs

/--
A well scoped reference to something in the environment.
This is data. It's sort of similar to the literal string "Nat", which
says that you want a constant named Nat. Because this is indexed by the
shape of the thing you want, you already know what shape of thing you are looking for.
So the thing that you get is guaranteed to have that shape.
-/
inductive Head : Sigs → Sig → Type
  | here {ζ : Sigs} {sig : Sig} :
    Head (.snoc ζ sig) sig
  | there {ζ : Sigs} {sig sig₁ : Sig} :
    Head ζ sig → Head (.snoc ζ sig₁) sig
deriving DecidableEq

/-- Quotient heads at possibly different rules can be compared in this type. -/
structure QuotHead (ζ : Sigs) where
  {rule : QuotRule}
  head : Head ζ (.quot rule)
deriving DecidableEq

namespace Head

def map {sig : Sig} {ζ₁ ζ₂ : Sigs} : (ζ₁ ⟶ ζ₂) →
    Head ζ₁ sig → Head ζ₂ sig
  | .refl => id
  | .step rest => fun η => (η.map rest).there

@[reducible, functor] def functor (sig : Sig) : Sigs ⥤ Type where
  obj ζ := Head ζ sig
  map pre := ↾map pre
  map_id _ := rfl
  map_comp p₁ p₂ := by
    induction p₂ with
    | refl => rfl
    | step pre₂ ih =>
      ext η
      exact congrArg Head.there (ConcreteCategory.congr_hom ih η)

/-- Oldest-first numeric position -/
def position {ζ : Sigs} {sig : Sig} : Head ζ sig → Nat
  | @here pre _ => pre.length
  | there η => η.position

/-- Remove the newest signature entry from a head when it refers to the strict prefix -/
def unstep {sig sig₁ : Sig} {ζ : Sigs} :
    Head (.snoc ζ sig₁) sig → Option (Head ζ sig)
  | .here => none
  | .there η => some η

end Head

/-- Total kind-preserving head renaming between signature lists. -/
@[ext] structure HeadRen (ζ₁ ζ₂ : Sigs) : Type where
  apply : ∀ {sig : Sig}, Head ζ₁ sig → Head ζ₂ sig

namespace HeadRen

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {sig₀ : Sig}

def id : HeadRen ζ ζ := ⟨fun η => η⟩

def comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) : HeadRen ζ₁ ζ₃ :=
  ⟨fun η => r₂.apply (r₁.apply η)⟩

def liftSelf (r : HeadRen ζ₁ ζ₂) (sig₀ : Sig) : HeadRen (ζ₁.snoc sig₀) (ζ₂.snoc sig₀) :=
  ⟨@fun _ h => match h with
    | .here => .here
    | .there η => .there (r.apply η)⟩

def install (r : HeadRen ζ₁ ζ₂) (η₀ : Head ζ₂ sig₀) : HeadRen (ζ₁.snoc sig₀) ζ₂ :=
  ⟨@fun _ h => match h with
    | .here => η₀
    | .there η => r.apply η⟩

@[simp] theorem id_apply {sig : Sig} (η : Head ζ sig) : HeadRen.id.apply η = η := rfl

@[simp] theorem comp_apply (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) {sig : Sig}
    (η : Head ζ₁ sig) : (r₂.comp r₁).apply η = r₂.apply (r₁.apply η) := rfl

@[simp] theorem liftSelf_here (r : HeadRen ζ₁ ζ₂) (sig₀ : Sig) :
    (r.liftSelf sig₀).apply (.here : Head (ζ₁.snoc sig₀) sig₀) = .here := rfl

@[simp] theorem liftSelf_there (r : HeadRen ζ₁ ζ₂) (sig₀ : Sig) {sig : Sig} (η : Head ζ₁ sig) :
    (r.liftSelf sig₀).apply (.there η) = .there (r.apply η) := rfl

@[simp] theorem install_here (r : HeadRen ζ₁ ζ₂) (η₀ : Head ζ₂ sig₀) :
    (r.install η₀).apply (.here : Head (ζ₁.snoc sig₀) sig₀) = η₀ := rfl

@[simp] theorem install_there (r : HeadRen ζ₁ ζ₂) (η₀ : Head ζ₂ sig₀) {sig : Sig} (η : Head ζ₁ sig) :
    (r.install η₀).apply (.there η) = r.apply η := rfl

@[simp] theorem liftSelf_id (sig₀ : Sig) :
    (HeadRen.id (ζ := ζ)).liftSelf sig₀ = HeadRen.id := by
  ext sig η
  cases η <;> rfl

theorem liftSelf_comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) (sig₀ : Sig) :
    (r₂.comp r₁).liftSelf sig₀ = (r₂.liftSelf sig₀).comp (r₁.liftSelf sig₀) := by
  ext sig η
  cases η <;> rfl

theorem install_comp_liftSelf (r : HeadRen ζ₁ ζ₂) (η₁ : Head ζ₁ sig₀) :
    (HeadRen.id.install (r.apply η₁)).comp (r.liftSelf sig₀) = r.comp (HeadRen.id.install η₁) := by
  ext sig η
  cases η <;> rfl

end HeadRen

def Sigs.Prefix.toHeadRen {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) : HeadRen ζ₁ ζ₂ :=
  ⟨fun η => η.map pre⟩

@[simp] theorem Sigs.Prefix.toHeadRen_apply {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {sig : Sig}
    (η : Head ζ₁ sig) : pre.toHeadRen.apply η = η.map pre := rfl

@[simp] theorem Sigs.Prefix.toHeadRen_id {ζ : Sigs} :
    (𝟙 ζ : ζ ⟶ ζ).toHeadRen = HeadRen.id := by
  ext sig η
  rfl

theorem Sigs.Prefix.toHeadRen_comp {ζ₁ ζ₂ ζ₃ : Sigs} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) :
    (p₁ ≫ p₂).toHeadRen = p₂.toHeadRen.comp p₁.toHeadRen := by
  ext sig η
  exact ConcreteCategory.congr_hom ((Head.functor sig).map_comp p₁ p₂) η

theorem HeadRen.install_prefix_liftSelf {ζ₀ ζ₂ : Sigs} {sig₀ : Sig}
    (pre₀ : ζ₀.snoc sig₀ ⟶ ζ₂) :
    (HeadRen.id.install (Head.here.map pre₀)).comp
        (((Sigs.Prefix.step .refl).trans pre₀).toHeadRen.liftSelf sig₀) =
      pre₀.toHeadRen := by
  ext sig η
  cases η with
  | here => rfl
  | there η =>
    change η.map ((Sigs.Prefix.step .refl).trans pre₀) = (Head.there η).map pre₀
    exact ConcreteCategory.congr_hom
      ((Head.functor sig).map_comp (Sigs.Prefix.step .refl : ζ₀ ⟶ ζ₀.snoc sig₀) pre₀) η

end Metalean
