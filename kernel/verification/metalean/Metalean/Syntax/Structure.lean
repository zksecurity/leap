/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Recursor
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Env
import Metalean.Meta.DeriveFunctor

@[expose] public section

namespace Metalean

namespace Inductive

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m : Nat}
  {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure IsStructure (I : Inductive ζ₁ ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  ctor_unique : ∀ c', c' = c
  no_nested : ι.nnested = 0
  no_indices : IsEmpty (Fin (ι.nindices s))
  no_recursive : ∀ s' c', IsEmpty (Fin (ι.ctors s' c').nrecFields)
  projectable (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level ≤
      Level.imax ((I.ctors s c).ordinary f).level I.level

namespace IsStructure

variable {I : Inductive ζ₁ ι}

theorem map (h : I.IsStructure s c) (pre : ζ₁ ⟶ ζ₂) :
    (I.map pre).IsStructure s c where
  ctor_unique := h.ctor_unique
  no_nested := h.no_nested
  no_indices := h.no_indices
  no_recursive := h.no_recursive
  projectable := h.projectable

theorem recAllowed_field (h : I.IsStructure s c) (ls : Fin ι.nlevels → Level ℓ)
    (f : Fin (ι.ctors s c).nfields) :
    I.RecAllowed ls ((I.ctors s c).ordinary f).level{ls} := by
  right
  intro ν
  simpa [Level.eval_inst] using h.projectable f (Level.eval ν ∘ ls)

def indices (h : I.IsStructure s c) {α : Sort _} : Fin (ι.nindices s) → α :=
  h.no_indices.elim

def recursive (h : I.IsStructure s c) {α : Sort _} : Fin (ι.ctors s c).nrecFields → α :=
  (h.no_recursive s c).elim

/-- Constant arrow `T → T` weakened by `k` binders, used as sibling-sort motive in `projection`. -/
def siblingMotiveBody {n : Nat} (type : Expr ζ₁ ℓ n) (k : Nat) : Expr ζ₁ ℓ (n + k) :=
  .forallE (type.wkN k) (type.wkN k).wk

/-- Constant identity `fun x : T => x` weakened across a constructor case telescope,
used as sibling-constructor minor in `projection`. -/
def siblingCaseBody {n : Nat} (type : Expr ζ₁ ℓ n) (nf nr : Nat) :
    Expr ζ₁ ℓ (n + nf + nr + nr) :=
  let T := ((type.wkN nf).wkN nr).wkN nr
  .lam T (.var (Fin.last (n + nf + nr + nr)))

@[simp] theorem siblingMotiveBody_map {n : Nat} (pre : ζ₁ ⟶ ζ₂) (type : Expr ζ₁ ℓ n) (k : Nat) :
    (siblingMotiveBody type k).map pre = siblingMotiveBody (type.map pre) k := by
  simp [siblingMotiveBody]

@[simp] theorem siblingCaseBody_map {n : Nat} (pre : ζ₁ ⟶ ζ₂) (type : Expr ζ₁ ℓ n) (nf nr : Nat) :
    (siblingCaseBody type nf nr).map pre = siblingCaseBody (type.map pre) nf nr := by
  simp [siblingCaseBody]

@[simp] theorem siblingMotiveBody_instL {n : Nat} (ls' : Param ℓ → Level ℓ')
    (type : Expr ζ₁ ℓ n) (k : Nat) :
    (siblingMotiveBody type k){ls'} = siblingMotiveBody type{ls'} k := by
  simp [siblingMotiveBody]

@[simp] theorem siblingCaseBody_instL {n : Nat} (ls' : Param ℓ → Level ℓ')
    (type : Expr ζ₁ ℓ n) (nf nr : Nat) :
    (siblingCaseBody type nf nr){ls'} = siblingCaseBody type{ls'} nf nr := by
  simp [siblingCaseBody]

def projTypeWith (I : Inductive ζ₁ ι) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  let C := I.ctors s c
  (C.ordinary f).type{ls}.subst (Fin.append ps previous)

@[simp] theorem projTypeWith_map
    (pre : ζ₁ ⟶ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (projTypeWith I ls ps f previous).map pre =
      projTypeWith (I.map pre) ls
        (fun param => (ps param).map pre) f
        fun prior => (previous prior).map pre := by
  simp [projTypeWith, Inductive.map, Ctor.map, Field.map]

@[simp] theorem projTypeWith_instL
    (ls' : Param ℓ → Level ℓ')
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (projTypeWith I ls ps f previous){ls'} =
      projTypeWith I ls{ls'} ps{ls'} f previous{ls'} := by
  simp [projTypeWith, InstLevel.inst_tuple, Fin.append_comp]

def projection {n : Nat} (h : I.IsStructure s c)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n × Expr ζ₁ ℓ n :=
  let previous := fun previous : Fin f.val =>
    (projection h η ls ps
      (previous.castLT (previous.isLt.trans f.isLt)) maj).2
  let type := projTypeWith I ls ps f previous
  let u := ((I.ctors s c).ordinary f).level{ls}
  let ms : ι.SortIdx → Expr ζ₁ ℓ n := fun other =>
    match other with
    | .inr a => Fin.elim0 (a.cast h.no_nested)
    | .inl other =>
      if other = s then
        let previous : Fin f.val →
            Expr ζ₁ ℓ (n + ι.nindices s + 1) := fun previous =>
          (h.projection (n := n + ι.nindices s + 1) η ls
            (fun param => (ps param).wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (n + ι.nindices s)))).2
        Ctx.lam
          (projTypeWith I ls
            (fun param => (ps param).wkN (ι.nindices s + 1)) f previous)
          (I.motiveTele η ls ps s)
      else
        Ctx.lam (siblingMotiveBody type (ι.nindices other + 1))
          (I.motiveTele η ls ps other)
  let mins : (other : ι.SortIdx) →
      Fin (ι.allNctors other) → Expr ζ₁ ℓ n := fun other otherCtor =>
    match other with
    | .inr a => Fin.elim0 (a.cast h.no_nested)
    | .inl other =>
      if hs : other = s then
        by
          subst other
          have hc := h.ctor_unique otherCtor
          subst otherCtor
          exact Ctx.lam
            ((ι.ctors s c).caseOrdinary (n := n) f)
            (I.caseTele η ls ps ms s c)
      else
        Ctx.lam
          (siblingCaseBody type (ι.ctors other otherCtor).nfields (ι.ctors other otherCtor).nrecFields)
          (I.caseTele η ls ps ms other otherCtor)
  (type, .recr η (.inl s) ls u ps ms mins h.indices maj)

def projType (h : I.IsStructure s c)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (h.projection η ls ps f maj).1

def projTerm (h : I.IsStructure s c)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (h.projection η ls ps f maj).2

def rebuildTerm (h : I.IsStructure s c)
    (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (maj : Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  .ctor η s c ls ps (fun f => h.projTerm η ls ps f maj) h.recursive

variable (h : I.IsStructure s c)
  (pre : ζ₁ ⟶ ζ₂)
  (ls' : Param ℓ → Level ℓ')
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (f : Fin (ι.ctors s c).nfields)
  (maj : Expr ζ₁ ℓ n)

def projectionMotives : ι.SortIdx → Expr ζ₁ ℓ n
  | .inr a => Fin.elim0 (a.cast h.no_nested)
  | .inl other =>
    if other = s then
      let previous : Fin f.val →
          Expr ζ₁ ℓ (n + ι.nindices s + 1) := fun previous =>
        h.projTerm (n := n + ι.nindices s + 1) η ls
          (fun param => (ps param).wkN (ι.nindices s + 1))
          (previous.castLT (previous.isLt.trans f.isLt))
          (.var (Fin.last (n + ι.nindices s)))
      Ctx.lam
        (projTypeWith I ls
          (fun param => (ps param).wkN (ι.nindices s + 1)) f previous)
        (I.motiveTele η ls ps s)
    else
      Ctx.lam (siblingMotiveBody (h.projType η ls ps f maj) (ι.nindices other + 1))
        (I.motiveTele η ls ps other)

def projectionCases (ms : ι.SortIdx → Expr ζ₁ ℓ n) : (other : ι.SortIdx) →
    Fin (ι.allNctors other) → Expr ζ₁ ℓ n
  | .inr a, _ => Fin.elim0 (a.cast h.no_nested)
  | .inl other, otherCtor =>
    if hs : other = s then
      by
        subst other
        have hc := h.ctor_unique otherCtor
        subst otherCtor
        exact Ctx.lam ((ι.ctors s c).caseOrdinary f) (I.caseTele η ls ps ms s c)
    else
      Ctx.lam
        (siblingCaseBody (h.projType η ls ps f maj)
          (ι.ctors other otherCtor).nfields (ι.ctors other otherCtor).nrecFields)
        (I.caseTele η ls ps ms other otherCtor)

theorem projTerm_eq_recr :
    h.projTerm η ls ps f maj =
      .recr η (.inl s) ls ((I.ctors s c).ordinary f).level{ls} ps
        (h.projectionMotives η ls ps f maj)
        (h.projectionCases η ls ps f maj (h.projectionMotives η ls ps f maj)) h.indices maj := by
  have htype : h.projType η ls ps f maj =
      projTypeWith I ls ps f fun previous =>
        (h.projection η ls ps (previous.castLT (previous.isLt.trans f.isLt)) maj).2 := by
    rw [projType, projection]
  rw [projTerm, projection]
  dsimp only
  have hms : (fun other : ι.SortIdx =>
      match other with
      | .inr a => Fin.elim0 (a.cast h.no_nested)
      | .inl other =>
        if other = s then
          let previous : Fin f.val → Expr ζ₁ ℓ (n + ι.nindices s + 1) := fun previous =>
            (h.projection (n := n + ι.nindices s + 1) η ls
              (fun param => (ps param).wkN (ι.nindices s + 1))
              (previous.castLT (previous.isLt.trans f.isLt))
              (.var (Fin.last (n + ι.nindices s)))).2
          Ctx.lam (projTypeWith I ls (fun param => (ps param).wkN (ι.nindices s + 1)) f previous)
            (I.motiveTele η ls ps s)
        else
          Ctx.lam (siblingMotiveBody
            (projTypeWith I ls ps f fun previous =>
              (h.projection η ls ps (previous.castLT (previous.isLt.trans f.isLt)) maj).2)
            (ι.nindices other + 1)) (I.motiveTele η ls ps other)) =
      h.projectionMotives η ls ps f maj := by
    funext other
    cases other with
    | inr a => exact Fin.elim0 (a.cast h.no_nested)
    | inl other =>
      by_cases hEq : other = s
      · simp only [projectionMotives, hEq, ↓reduceIte, projTerm]
      · simp only [projectionMotives, hEq, ↓reduceIte, htype]
  congr 1
  funext other otherCtor
  cases other with
  | inr a => exact Fin.elim0 (a.cast h.no_nested)
  | inl other =>
    by_cases hEq : other = s
    · subst other
      have hc := h.ctor_unique otherCtor; subst otherCtor
      simp only [projectionCases, ↓reduceDIte]
      rw [hms]
    · simp only [projectionCases, hEq, ↓reduceDIte, htype]
      rw [hms]

theorem projection_map :
    (h.projection η ls ps f maj).map (Expr.map pre) (Expr.map pre) =
      (h.map pre).projection (η.map pre) ls
        (fun param => (ps param).map pre) f
        (maj.map pre) := by
  induction f using Fin.strong_induction_on generalizing n with
  | h f ih =>
    have ihMajorTerm : ∀ previous : Fin f.val,
        ((h.projection η ls ps (previous.castLT (previous.isLt.trans f.isLt)) maj).2).map pre =
          ((h.map pre).projection (η.map pre) ls (fun param => (ps param).map pre)
            (previous.castLT (previous.isLt.trans f.isLt)) (maj.map pre)).2 :=
      fun previous => congrArg Prod.snd (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt ps maj)
    have ihMotiveTerm : ∀ previous : Fin f.val,
        ((h.projection (n := n + ι.nindices s + 1) η ls
          (fun param => (ps param).wkN (ι.nindices s + 1))
          (previous.castLT (previous.isLt.trans f.isLt))
          (.var (Fin.last (n + ι.nindices s)))).2).map pre =
          ((h.map pre).projection (n := n + ι.nindices s + 1) (η.map pre) ls
            (fun param => ((ps param).map pre).wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (n + ι.nindices s)))).2 := by
      intro previous
      simpa using congrArg Prod.snd (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt
        (fun param => (ps param).wkN (ι.nindices s + 1)) (.var (Fin.last (n + ι.nindices s))))
    have hprojTypeMap : (h.projType η ls ps f maj).map pre =
        (h.map pre).projType (η.map pre) ls (fun param => (ps param).map pre) f (maj.map pre) := by
      rw [projType, projection, projType, projection]
      dsimp only
      rw [projTypeWith_map]
      congr 1; funext previous; exact ihMajorTerm previous
    have hms : ∀ other : ι.SortIdx,
        (h.projectionMotives η ls ps f maj other).map pre =
          (h.map pre).projectionMotives (η.map pre) ls (fun param => (ps param).map pre) f (maj.map pre) other := by
      intro other
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · simp [projectionMotives, hEq, projTerm, ihMotiveTerm]
        · simp [projectionMotives, hEq, hprojTypeMap]
    refine Prod.ext hprojTypeMap ?_
    change (h.projTerm η ls ps f maj).map pre =
      (h.map pre).projTerm (η.map pre) ls (fun param => (ps param).map pre) f (maj.map pre)
    rw [projTerm_eq_recr, projTerm_eq_recr]
    simp only [Expr.map.recr]
    congr 1
    · funext other; exact hms other
    · funext other otherCtor
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · subst other
          have hc := h.ctor_unique otherCtor; subst otherCtor
          simp [projectionCases, hms]
        · simp [projectionCases, hEq, hprojTypeMap, hms]
    · exact funext h.no_indices.elim

@[simp] theorem projTerm_map :
    (h.projTerm η ls ps f maj).map pre =
      (h.map pre).projTerm (η.map pre) ls
        (fun param => (ps param).map pre) f
        (maj.map pre) :=
  congrArg Prod.snd (h.projection_map pre η ls ps f maj)

@[simp] theorem rebuildTerm_map :
    (h.rebuildTerm η ls ps maj).map pre =
      (h.map pre).rebuildTerm (η.map pre) ls
        (fun param => (ps param).map pre)
        (maj.map pre) := by
  simp only [rebuildTerm, Expr.map.ctor]
  congr 1
  · funext f
    exact h.projTerm_map pre η ls ps f maj
  · exact funext (h.no_recursive s c).elim

theorem projection_instL :
    (h.projection η ls ps f maj).map (·{ls'}) (·{ls'}) =
      h.projection η ls{ls'} ps{ls'} f maj{ls'} := by
  induction f using Fin.strong_induction_on generalizing n with
  | h f ih =>
    have hwk : ((fun param => (ps param).wkN (ι.nindices s + 1)) :
        Fin ι.nparams → Expr ζ₁ ℓ (n + (ι.nindices s + 1))){ls'} =
        (fun param => (ps param){ls'}.wkN (ι.nindices s + 1)) := by
      funext param; simp
    have ihMajorTerm : ∀ previous : Fin f.val,
        ((h.projection η ls ps (previous.castLT (previous.isLt.trans f.isLt)) maj).2){ls'} =
          (h.projection η ls{ls'} ps{ls'}
            (previous.castLT (previous.isLt.trans f.isLt)) maj{ls'}).2 :=
      fun previous => congrArg Prod.snd (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt ps maj)
    have ihMotiveTerm : ∀ previous : Fin f.val,
        ((h.projection (n := n + ι.nindices s + 1) η ls
          (fun param => (ps param).wkN (ι.nindices s + 1))
          (previous.castLT (previous.isLt.trans f.isLt))
          (.var (Fin.last (n + ι.nindices s)))).2){ls'} =
          (h.projection (n := n + ι.nindices s + 1) η ls{ls'}
            (fun param => (ps param){ls'}.wkN (ι.nindices s + 1))
            (previous.castLT (previous.isLt.trans f.isLt))
            (.var (Fin.last (n + ι.nindices s)))).2 := by
      intro previous
      have h1 := congrArg Prod.snd (ih (previous.castLT (previous.isLt.trans f.isLt)) previous.isLt
        (fun param => (ps param).wkN (ι.nindices s + 1)) (.var (Fin.last (n + ι.nindices s))))
      simpa [hwk] using h1
    have hprojTypeInst : (h.projType η ls ps f maj){ls'} =
        h.projType η ls{ls'} ps{ls'} f maj{ls'} := by
      rw [projType, projection, projType, projection]
      dsimp only
      rw [projTypeWith_instL]
      congr 1; funext previous; exact ihMajorTerm previous
    have hms : ∀ other : ι.SortIdx,
        (h.projectionMotives η ls ps f maj other){ls'} =
          h.projectionMotives η ls{ls'} ps{ls'} f maj{ls'} other := by
      intro other
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · simp [projectionMotives, hEq, projTerm, ← hwk]
          congr 2; funext previous; simpa [hwk] using ihMotiveTerm previous
        · simp [projectionMotives, hEq, hprojTypeInst]
    have hmsFun : (h.projectionMotives η ls ps f maj){ls'} =
        h.projectionMotives η ls{ls'} ps{ls'} f maj{ls'} := funext hms
    refine Prod.ext hprojTypeInst ?_
    change (h.projTerm η ls ps f maj){ls'} = h.projTerm η ls{ls'} ps{ls'} f maj{ls'}
    rw [projTerm_eq_recr, projTerm_eq_recr]
    simp only [Expr.inst_recr, hmsFun]
    congr 1
    · simp [InstLevel.inst_tuple]
    · funext other otherCtor
      cases other with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl other =>
        by_cases hEq : other = s
        · subst other
          have hc := h.ctor_unique otherCtor; subst otherCtor
          simp [projectionCases, hmsFun]
        · simp [projectionCases, hEq, hprojTypeInst, hmsFun]
    · exact funext h.no_indices.elim

@[simp] theorem projTerm_instL :
    (h.projTerm η ls ps f maj){ls'} =
      h.projTerm η ls{ls'} ps{ls'} f maj{ls'} :=
  congrArg Prod.snd (h.projection_instL ls' η ls ps f maj)

@[simp] theorem rebuildTerm_instL :
    (h.rebuildTerm η ls ps maj){ls'} =
      h.rebuildTerm η ls{ls'} ps{ls'} maj{ls'} := by
  simp only [rebuildTerm, Expr.inst_ctor]
  congr 1
  · funext f
    exact h.projTerm_instL ls' η ls ps f maj
  · exact funext (h.no_recursive s c).elim

theorem ordinaryLevel_inst_eq_zero_of_eq_zero
    {c : Fin (ι.nctors s)} (h : I.IsStructure s c) (ls : Fin ι.nlevels → Level ℓ)
    (hzero : I.level{ls} = .zero) (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level{ls} = .zero := by
  apply Level.ext
  intro ν
  have hle := Level.le_imax_iff.mp (h.projectable f) (Level.eval ν ∘ ls)
  have hz : I.level.eval (Level.eval ν ∘ ls) = 0 := by
    rw [← Level.eval_inst, hzero]; rfl
  simpa [Level.eval_inst] using hle hz

end IsStructure

end Inductive

namespace Env.IsStructure

open CategoryTheory

variable {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

@[transport] theorem map {E₁ E₂ : Σ ζ, Env ζ} (pre : E₁ ⟶ E₂) {η : Head E₁.1 (.inductive ι)} :
    (E₁.2.get η).block.IsStructure s c →
    (E₂.2.get (η.map pre.sigs)).block.IsStructure s c := by
  intro h
  rw [Env.get_map, Entry.block_map]
  exact h.map _

@[simp high] theorem projTerm_map {E₁ E₂ : Σ ζ, Env ζ} (pre : E₁ ⟶ E₂)
    {η : Head E₁.1 (.inductive ι)} (h : (E₁.2.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr E₁.1 ℓ n)
    (f : Fin (ι.ctors s c).nfields) (maj : Expr E₁.1 ℓ n) :
    (h.projTerm η ls ps f maj).map pre.sigs =
      (map pre h).projTerm (η.map pre.sigs) ls
        (fun param => (ps param).map pre.sigs) f (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.projTerm_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

end Env.IsStructure

end Metalean
