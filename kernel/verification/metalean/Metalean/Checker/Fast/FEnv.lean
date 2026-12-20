/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FCtx
public import Metalean.Data.PArray
public import Metalean.Syntax.Eq
public import Metalean.Syntax.Env
import Metalean.Meta.DeriveFunctor
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open CategoryTheory

structure FField where
  type : FExpr
  level : FLevel
deriving DecidableEq

structure FRecField where
  tele : FCtx
  indices : Array FExpr
deriving DecidableEq

structure FCtor (α : Type := FField) where
  ordinary : Array α
  recursive : Array FRecField
  targetIndices : Array FExpr
deriving DecidableEq

structure FInductive (α : Type := FField) where
  params : FCtx
  indices : Array FCtx
  level : FLevel
  ctors : Array (Array (FCtor α))
deriving DecidableEq

def FCtor.withLevels (pre : FCtor FExpr) (levels : Fin pre.ordinary.size → FLevel) : FCtor where
  ordinary := Array.ofFn fun f => ⟨pre.ordinary[f], levels f⟩
  recursive := pre.recursive
  targetIndices := pre.targetIndices

def FInductive.withLevels (pre : FInductive FExpr)
    (levels : (s : Fin pre.ctors.size) → (c : Fin pre.ctors[s].size) →
      Fin pre.ctors[s][c].ordinary.size → FLevel) : FInductive where
  params := pre.params
  indices := pre.indices
  level := pre.level
  ctors := Array.ofFn fun s => Array.ofFn fun c => pre.ctors[s][c].withLevels (levels s c)

inductive FEntry where
  | axiom (nlevels : Nat) (ft : FExpr)
  | opaque (nlevels : Nat) (ft : FExpr)
  | def (nlevels : Nat) (ft fv : FExpr)
  | inductive (ι : IndSig) (I : FInductive)
  | quot (eqPos : Nat) (rule : QuotRule)

def FEntry.sig : FEntry → Sig
  | .axiom nlevels _ => .const .axiom nlevels
  | .opaque nlevels _ => .const .opaque nlevels
  | .def nlevels _ _ => .const .def nlevels
  | .inductive ι _ => .inductive ι
  | .quot _ qr => .quot qr

def FEntry.constType? : FEntry → Option (Nat × FExpr)
  | .axiom nlevels ft | .opaque nlevels ft | .def nlevels ft _ => some (nlevels, ft)
  | .inductive _ _ | .quot _ _ => none

abbrev FEnv := PArray FEntry

variable {ℓ : Nat}

structure FField.Denotes (E : Σ ζ, Env ζ) {ι : IndSig} {nfields : Nat} (ffd : FField)
    (fd : Field E.1 ι nfields) : Prop where
  type : FExpr.Denotes E 0 ffd.type fd.type
  level : ∃ l, FLevel.Denotes ffd.level l ∧ ⟦l⟧ = fd.level

@[transport] theorem FField.Denotes.map {source target : Σ ζ, Env ζ} (f : source ⟶ target)
    {ι : IndSig} {nfields : Nat} {ffd : FField} {fd : Field source.1 ι nfields}
    (h : FField.Denotes source ffd fd) : FField.Denotes target ffd (fd.map f.sigs) where
  type := h.type.map f
  level := h.level

structure FRecField.Denotes (E : Σ ζ, Env ζ) {ι : IndSig} {nfields arity : Nat}
    {target : ι.SortIdx}
    (ffd : FRecField) (fd : RecField E.1 ι nfields arity target) : Prop where
  tele : FCtx.Denotes E ffd.tele fd.tele
  size : ffd.indices.size = ι.allNindices target
  indices : ∀ i : Fin (ι.allNindices target),
    ∃ e : Expr E.1 ι.nlevels (ι.nparams + nfields + arity),
      FExpr.Denotes E 0 (ffd.indices[i.val]'(size.symm ▸ i.isLt)) e ∧
      fd.indices i = e.map (.step .refl)

@[transport] theorem FRecField.Denotes.map {E₁ E₂ : Σ ζ, Env ζ} (pre : E₁ ⟶ E₂)
    {ι : IndSig} {nfields arity : Nat} {target : ι.SortIdx}
    {ffd : FRecField} {fd : RecField E₁.1 ι nfields arity target}
    (h : FRecField.Denotes E₁ ffd fd) :
    FRecField.Denotes E₂ ffd (fd.map pre.sigs) where
  tele := h.tele.map pre
  size := h.size
  indices i :=
    let ⟨e, he, hmap⟩ := h.indices i
    ⟨e.map pre.sigs, he.map pre, by
      change (fd.indices i).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι)) = _
      rw [hmap]
      simp [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rfl⟩

structure FCtor.Denotes (E : Σ ζ, Env ζ) {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested}
    (fctor : FCtor) (ctor : Ctor E.1 ι s csig) : Prop where
  ordinarySize : fctor.ordinary.size = csig.nfields
  ordinary : ∀ f,
    FField.Denotes E (fctor.ordinary[f.val]'(ordinarySize.symm ▸ f.isLt)) (ctor.ordinary f)
  recursiveSize : fctor.recursive.size = csig.nrecFields
  recursive : ∀ f,
    FRecField.Denotes E (fctor.recursive[f.val]'(recursiveSize.symm ▸ f.isLt))
      (ctor.recursive f)
  targetSize : fctor.targetIndices.size = ι.nindices s
  targetIndices : ∀ i,
    FExpr.Denotes E 0
      (fctor.targetIndices[i.val]'(targetSize.symm ▸ i.isLt)) (ctor.targetIndices i)

@[transport] theorem FCtor.Denotes.map {source target : Σ ζ, Env ζ} (f : source ⟶ target)
    {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested}
    {fctor : FCtor} {ctor : Ctor source.1 ι s csig}
    (h : FCtor.Denotes source fctor ctor) : FCtor.Denotes target fctor (ctor.map f.sigs) where
  ordinarySize := h.ordinarySize
  ordinary i := (h.ordinary i).map f
  recursiveSize := h.recursiveSize
  recursive i := (h.recursive i).map f
  targetSize := h.targetSize
  targetIndices i := (h.targetIndices i).map f

structure FInductive.Denotes (E : Σ ζ, Env ζ) {ι : IndSig} (fI : FInductive)
    (I : Inductive E.1 ι) :
    Prop where
  noNested : ι.nnested = 0
  params : FCtx.Denotes E fI.params I.params
  indicesSize : fI.indices.size = ι.nsorts
  indices : ∀ s,
    FCtx.Denotes E (fI.indices[s.val]'(indicesSize.symm ▸ s.isLt)) (I.indices s)
  level : ∃ l, FLevel.Denotes fI.level l ∧ ⟦l⟧ = I.level
  ctorsSize : fI.ctors.size = ι.nsorts
  ctorsRow : ∀ s, (fI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt)).size = ι.nctors s
  ctors : ∀ s c,
    FCtor.Denotes E
      ((fI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt))[c.val]'((ctorsRow s).symm ▸ c.isLt))
      (I.ctors s c)

@[transport] theorem FInductive.Denotes.map {source target : Σ ζ, Env ζ} (f : source ⟶ target)
    {ι : IndSig} {fI : FInductive} {I : Inductive source.1 ι}
    (h : FInductive.Denotes source fI I) : FInductive.Denotes target fI (I.map f.sigs) where
  noNested := h.noNested
  params := h.params.map f
  indicesSize := h.indicesSize
  indices s := (h.indices s).map f
  level := h.level
  ctorsSize := h.ctorsSize
  ctorsRow := h.ctorsRow
  ctors s c := (h.ctors s c).map f

judgement FEntry.Denotes (E : Σ ζ, Env ζ) :
    (fentry : FEntry) → (entry : Entry E.1 fentry.sig) → Prop where

  FExpr.Denotes E 0 ft t
  ──────────────────── «axiom» {nlevels ft t}
  Denotes E (.axiom nlevels ft) (.axiom t)

  FExpr.Denotes E 0 ft t
  ──────────────────── «opaque» {nlevels ft t}
  Denotes E (.opaque nlevels ft) (.opaque t)

  FExpr.Denotes E 0 ft t
  FExpr.Denotes E 0 fv v
  ──────────────────── «def» {nlevels ft fv t v}
  Denotes E (.def nlevels ft fv) (.def t v)

  FInductive.Denotes E fI I
  ──────────────────── «inductive» {ι : IndSig} {fI : FInductive} {I : Inductive E.1 ι}
  Denotes E (.inductive ι fI) (.inductive I)

  E.1.lookup eqPos = some ⟨.inductive Eq.sig, η⟩
  ──────────────────── quot {eqPos} {qr : QuotRule} {η : Head E.1 (.inductive Eq.sig)}
  Denotes E (.quot eqPos qr) (.quot η)

@[transport] theorem FEntry.Denotes.map {source target : Σ ζ, Env ζ} (f : source ⟶ target)
    {fentry : FEntry} {entry : Entry source.1 fentry.sig}
    (h : FEntry.Denotes source fentry entry) :
    FEntry.Denotes target fentry (entry.map f.sigs) := by
  cases h with
  | «axiom» ht => exact .«axiom» (ht.map f)
  | «opaque» ht => exact .«opaque» (ht.map f)
  | «def» ht hv => exact .«def» (ht.map f) (hv.map f)
  | «inductive» hI => exact .«inductive» (hI.map f)
  | quot hη => exact .quot (Env.lookup_map f hη)

judgement FEnv.Denotes : (F : FEnv) → {ζ : Sigs} → (E : Env ζ) → Prop where

  ──────────────────── nil
  Denotes ∅ .nil

  Denotes F E
  FEntry.Denotes ⟨ζ, E⟩ fentry entry
  ──────────────────── snoc {F ζ} {E : Env ζ} {fentry entry}
  Denotes (F.push fentry) (E.snoc entry)

variable {ζ : Sigs}

theorem FEnv.Denotes.size {F : FEnv} {E : Env ζ} :
    FEnv.Denotes F E →
    F.size = ζ.length := by
  intro h
  induction h with
  | nil => simp!
  | snoc _ _ ih => simp! [ih]

theorem FEnv.Denotes.get {F : FEnv} {E : Env ζ} {pos : Nat} {fentry : FEntry}
    (hfe : F[pos]? = some fentry) :
    FEnv.Denotes F E →
    ∃ η : Head ζ fentry.sig, ζ.lookup pos = some ⟨fentry.sig, η⟩ ∧
      FEntry.Denotes ⟨ζ, E⟩ fentry (E.get η) := by
  intro h
  induction h with
  | nil => simp at hfe
  | @snoc F ζ E fentry₀ entry hE he ih =>
    rw [PArray.getElem?_push] at hfe
    by_cases hpos : pos = F.size
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at hfe
      subst hfe
      refine ⟨.here, by simp! [hpos, hE.size], ?_⟩
      exact he.map (target := ⟨_, E.snoc entry⟩) (Env.Prefix.step .refl)
    · simp only [hpos] at hfe
      have ⟨η, hη, hden⟩ := ih hfe
      refine ⟨η.there,
        by simp! [hη, show pos ≠ ζ.length by rw [← hE.size]; exact hpos], ?_⟩
      exact hden.map (target := ⟨_, E.snoc entry⟩) (Env.Prefix.step .refl)

theorem FEnv.Denotes.lookup {E : Σ ζ, Env ζ} {F : FEnv} (hE : FEnv.Denotes F E.2) {pos : Nat}
    {fe : FEntry} (hfe : F[pos]? = some fe) {sig : Sig} (hsig : fe.sig = sig) :
    ∃ η : Head E.1 sig, E.1.lookup pos = some ⟨sig, η⟩ := by
  have ⟨η, hη, _⟩ := hE.get hfe
  subst hsig
  exact ⟨η, hη⟩

theorem FEnv.Denotes.inductive {F : FEnv} {E : Env ζ} {pos : Nat} {ι : IndSig} {I : FInductive}
    (hfe : F[pos]? = some (.inductive ι I)) :
    FEnv.Denotes F E →
    ∃ η : Head ζ (.inductive ι), ζ.lookup pos = some ⟨.inductive ι, η⟩ ∧
      FInductive.Denotes ⟨ζ, E⟩ I (E.get η).block := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.get η = entry at hden
  have .«inductive» hI := hden
  have hentry' : E.get (sig := .inductive ι) η = .inductive _ := hentry
  exact ⟨η, hη, by rw [hentry']; exact hI⟩

theorem FEnv.Denotes.constType {F : FEnv} {E : Σ ζ, Env ζ} {pos : Nat} {fe : FEntry}
    (hfe : F[pos]? = some fe) {nlevels : Nat} {ft : FExpr}
    (ht : fe.constType? = some (nlevels, ft)) :
    FEnv.Denotes F E.2 →
    ∃ (kind : ConstKind) (η : Head E.1 (.const kind nlevels)),
      E.1.lookup pos = some ⟨.const kind nlevels, η⟩ ∧
        FExpr.Denotes E 0 ft (E.2.get η).constType := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.2.get η = entry at hden
  cases hden with
  | «axiom» ht' =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «opaque» ht' =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «def» ht' _ =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «inductive» => cases ht
  | quot => cases ht

theorem FEnv.Denotes.quot {F : FEnv} {E : Σ ζ, Env ζ} {pos eqPos : Nat} {qr : QuotRule}
    (hfe : F[pos]? = some (.quot eqPos qr)) :
    FEnv.Denotes F E.2 →
    ∃ η : Head E.1 (.quot qr), E.1.lookup pos = some ⟨.quot qr, η⟩ ∧
      E.1.lookup eqPos = some ⟨.inductive Eq.sig, (E.2.get η).eqHead⟩ := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.2.get η = entry at hden
  have .quot hηeq := hden
  have hentry' : E.2.get (sig := .quot qr) η = .quot _ := hentry
  exact ⟨η, hη, by rw [hentry']; exact hηeq⟩

section

variable {E : Env ζ}

theorem FEntry.Denotes.inductive_inv {ι : IndSig} {I : FInductive}
    {entry : Entry ζ (.inductive ι)} :
    FEntry.Denotes ⟨ζ, E⟩ (.inductive ι I) entry →
    ∃ I', FInductive.Denotes ⟨ζ, E⟩ I I' ∧ entry = .inductive I'
  | .inductive hI => ⟨_, hI, rfl⟩

end

section

variable {E : Σ ζ, Env ζ} {ι : IndSig}

structure FRecField.NoProj (ffd : FRecField) : Prop where
  tele : ∀ t ∈ ffd.tele, t.NoProj
  indices : ∀ i ∈ ffd.indices, i.NoProj

structure FCtor.NoProj (fctor : FCtor) : Prop where
  ordinary : ∀ f ∈ fctor.ordinary, f.type.NoProj
  recursive : ∀ r ∈ fctor.recursive, r.NoProj
  targetIndices : ∀ i ∈ fctor.targetIndices, i.NoProj

structure FInductive.NoProj (fI : FInductive) : Prop where
  params : ∀ t ∈ fI.params, t.NoProj
  indices : ∀ ts ∈ fI.indices, ∀ t ∈ ts, t.NoProj
  ctors : ∀ cs ∈ fI.ctors, ∀ c ∈ cs, c.NoProj

theorem FField.Denotes.unique {nfields : Nat} {ffd : FField} {fd₁ fd₂ : Field E.1 ι nfields} :
    FField.Denotes E ffd fd₁ →
    FField.Denotes E ffd fd₂ →
    ffd.type.NoProj →
    fd₁ = fd₂ := by
  intro ⟨h₁, ⟨l₁, hl₁, he₁⟩⟩ ⟨h₂, ⟨l₂, hl₂, he₂⟩⟩ hnp
  have hlevel : fd₁.level = fd₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  exact congr(Field.mk $(h₁.unique h₂ hnp) $hlevel)

theorem FRecField.Denotes.unique {nfields arity : Nat} {target : ι.SortIdx} {ffd : FRecField}
    {fd₁ fd₂ : RecField E.1 ι nfields arity target} :
    FRecField.Denotes E ffd fd₁ →
    FRecField.Denotes E ffd fd₂ →
    ffd.NoProj →
    fd₁ = fd₂ := by
  intro h₁ h₂ hnp
  cases fd₁ with | mk tele₁ is₁ _ =>
  cases fd₂ with | mk tele₂ is₂ _ =>
  have htele : tele₁ = tele₂ := h₁.tele.unique h₂.tele hnp.tele
  have his : is₁ = is₂ := funext fun i => by
    obtain ⟨e₁, he₁, hmap₁⟩ := h₁.indices i
    obtain ⟨e₂, he₂, hmap₂⟩ := h₂.indices i
    dsimp only at hmap₁ hmap₂
    rw [hmap₁, hmap₂, he₁.unique he₂ (hnp.indices _ (Array.getElem_mem _))]
  subst htele his
  rfl

theorem FCtor.Denotes.unique {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested} {fctor : FCtor}
    {ctor₁ ctor₂ : Ctor E.1 ι s csig} :
    FCtor.Denotes E fctor ctor₁ →
    FCtor.Denotes E fctor ctor₂ →
    fctor.NoProj →
    ctor₁ = ctor₂ := fun h₁ h₂ hnp =>
  congr(Ctor.mk
    $(funext fun f => (h₁.ordinary f).unique (h₂.ordinary f)
      (hnp.ordinary _ (Array.getElem_mem _)))
    $(funext fun r => (h₁.recursive r).unique (h₂.recursive r)
      (hnp.recursive _ (Array.getElem_mem _)))
    $(funext fun i => (h₁.targetIndices i).unique (h₂.targetIndices i)
      (hnp.targetIndices _ (Array.getElem_mem _))))

theorem FInductive.Denotes.unique {fI : FInductive} {I₁ I₂ : Inductive E.1 ι} :
    FInductive.Denotes E fI I₁ →
    FInductive.Denotes E fI I₂ →
    fI.NoProj →
    I₁ = I₂ := by
  intro h₁ h₂ hnp
  have ⟨l₁, hl₁, he₁⟩ := h₁.level
  have ⟨l₂, hl₂, he₂⟩ := h₂.level
  have hlevel : I₁.level = I₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  exact congr(Inductive.mk $(h₁.params.unique h₂.params hnp.params)
    $(funext fun s => (h₁.indices s).unique (h₂.indices s)
      (hnp.indices _ (Array.getElem_mem _)))
    $hlevel
    $(funext fun s => funext fun c => (h₁.ctors s c).unique (h₂.ctors s c)
      (hnp.ctors _ (Array.getElem_mem _) _ (Array.getElem_mem _)))
    $(funext fun a => Fin.elim0 (a.cast h₁.noNested)))

end

end Metalean.Checker.Fast
