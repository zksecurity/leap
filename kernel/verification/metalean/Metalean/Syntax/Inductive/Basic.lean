/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Ctx
public import Metalean.Level.Quot.Order
import Metalean.Meta.DeriveFunctor

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs}
  {ℓ ℓ' n nfields arity : Nat} {ι : IndSig} {s : Fin ι.nsorts} {target : ι.SortIdx}
  {csig : CtorSig ι.nsorts ι.nnested}

@[derive_functor ζ]
structure Field (ζ : Sigs) (ι : IndSig) (nfields : Nat) where
  type : Expr ζ ι.nlevels (ι.nparams + nfields)
  level : Level ι.nlevels

/--
Instead of saying that we have some type, and that the type looks like some pattern,
with no recursive call negatively, we take a more intrinsic approach.
Since we don't use free variables (we cannot even mention the inductive type),
we just assume it is there and state what indices we are supplying it with.
The parameters are fixed so there is nothing to supply.
Since recursive occurrences are allowed to have things to the left of arrows, we
also prescribe it a telescope of types.
Indices may refer to the current block's type former via formal self `Head.here`
(in `ζ.snoc (.inductive ι)`), subject to `NoSelfCtorRecr`.
-/
structure RecField (ζ : Sigs) (ι : IndSig) (nfields arity : Nat) (target : ι.SortIdx) where
  tele : Ctx ζ ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + arity)
  indices : Fin (ι.allNindices target) →
    Expr (ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nfields + arity)
  indices_noSelf : ∀ i, (indices i).NoSelfCtorRecr

namespace RecField

def map (pre : ζ₁ ⟶ ζ₂) (fd : RecField ζ₁ ι nfields arity target) :
    RecField ζ₂ ι nfields arity target where
  tele := fd.tele.map pre
  indices i := (fd.indices i).mapHead (pre.toHeadRen.liftSelf (.inductive ι))
  indices_noSelf i := (fd.indices_noSelf i).mapHead_liftSelf pre.toHeadRen

@[simp] theorem map_id (fd : RecField ζ ι nfields arity target) :
    fd.map (𝟙 ζ) = fd := by
  cases fd
  simp [map, Ctx.map_eq_mapHead]

@[simp] theorem map_comp (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (fd : RecField ζ₁ ι nfields arity target) :
    (fd.map p₁).map p₂ = fd.map (p₁ ≫ p₂) := by
  cases fd
  simp [map, Ctx.map_eq_mapHead, Sigs.Prefix.toHeadRen_comp, HeadRen.liftSelf_comp]

@[reducible, functor] def functor (ι : IndSig) (nfields arity : Nat) (target : ι.SortIdx) :
    Sigs ⥤ Type where
  obj ζ := RecField ζ ι nfields arity target
  map pre := ↾(map pre)
  map_id _ := by ext fd; exact map_id fd
  map_comp p₁ p₂ := by ext fd; exact (map_comp p₁ p₂ fd).symm

end RecField

/-- Auxiliary constructor IH-slot data for a nested container view `a`. -/
structure AuxCtor (ζ : Sigs) (ι : IndSig) (a : Fin ι.nnested)
    (asig : AuxCtorSig ι.nsorts ι.nnested) where
  ihTele : (f : Fin asig.nIhs) →
    Ctx (ζ.snoc (.inductive ι)) ι.nlevels
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields)
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
  ihIndices : (f : Fin asig.nIhs) →
    (i : Fin (ι.allNindices (asig.ihTarget f))) →
    Expr (ζ.snoc (.inductive ι)) ι.nlevels
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
  ihTele_noSelf : ∀ f, (ihTele f).Forall fun _ t => t.NoSelfCtorRecr
  ihIndices_noSelf : ∀ f i, (ihIndices f i).NoSelfCtorRecr

namespace AuxCtor

def map {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (pre : ζ₁ ⟶ ζ₂) (ac : AuxCtor ζ₁ ι a asig) : AuxCtor ζ₂ ι a asig where
  ihTele f := (ac.ihTele f).mapHead (pre.toHeadRen.liftSelf (.inductive ι))
  ihIndices f i := (ac.ihIndices f i).mapHead (pre.toHeadRen.liftSelf (.inductive ι))
  ihTele_noSelf f := Ctx.noSelfCtorRecr_mapHead_liftSelf pre.toHeadRen (ac.ihTele_noSelf f)
  ihIndices_noSelf f i := (ac.ihIndices_noSelf f i).mapHead_liftSelf pre.toHeadRen

@[simp] theorem map_id {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (ac : AuxCtor ζ ι a asig) : ac.map (𝟙 ζ) = ac := by
  cases ac
  simp [map]

@[simp] theorem map_comp {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (ac : AuxCtor ζ₁ ι a asig) :
    (ac.map p₁).map p₂ = ac.map (p₁ ≫ p₂) := by
  cases ac
  simp [map, Sigs.Prefix.toHeadRen_comp, HeadRen.liftSelf_comp]

@[reducible, functor] def functor (ι : IndSig) (a : Fin ι.nnested)
    (asig : AuxCtorSig ι.nsorts ι.nnested) : Sigs ⥤ Type where
  obj ζ := AuxCtor ζ ι a asig
  map pre := ↾(map pre)
  map_id _ := by ext ac; exact map_id ac
  map_comp p₁ p₂ := by ext ac; exact (map_comp p₁ p₂ ac).symm

end AuxCtor

/-- Auxiliary sort (nested container view) declaration inside an inductive block. -/
structure AuxSort (ζ : Sigs) (ι : IndSig) (a : Fin ι.nnested) where
  containerSig : IndSig
  head : Head ζ (.inductive containerSig)
  sort : Fin containerSig.nsorts
  nindices_eq : containerSig.nindices sort = ι.auxNindices a
  nctors_eq : containerSig.nctors sort = ι.auxNctors a
  ctorArity_eq : ∀ c : Fin (ι.auxNctors a),
    let c' := c.cast nctors_eq.symm
    (containerSig.ctors sort c').nfields = (ι.auxCtors a c).ctorNfields ∧
    (containerSig.ctors sort c').nrecFields = (ι.auxCtors a c).ctorNrecFields
  levels : Fin containerSig.nlevels → Level ι.nlevels
  params : Fin containerSig.nparams → Expr (ζ.snoc (.inductive ι)) ι.nlevels ι.nparams
  params_noSelf : ∀ p, (params p).NoSelfCtorRecr
  ctors : (c : Fin (ι.auxNctors a)) → AuxCtor ζ ι a (ι.auxCtors a c)

namespace AuxSort

def map {a : Fin ι.nnested} (pre : ζ₁ ⟶ ζ₂) (aux : AuxSort ζ₁ ι a) : AuxSort ζ₂ ι a where
  containerSig := aux.containerSig
  head := aux.head.map pre
  sort := aux.sort
  nindices_eq := aux.nindices_eq
  nctors_eq := aux.nctors_eq
  ctorArity_eq := aux.ctorArity_eq
  levels := aux.levels
  params p := (aux.params p).mapHead (pre.toHeadRen.liftSelf (.inductive ι))
  params_noSelf p := (aux.params_noSelf p).mapHead_liftSelf pre.toHeadRen
  ctors c := (aux.ctors c).map pre

@[simp] theorem map_id {a : Fin ι.nnested} (aux : AuxSort ζ ι a) : aux.map (𝟙 ζ) = aux := by
  cases aux
  simp [map]
  rfl

@[simp] theorem map_comp {a : Fin ι.nnested} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃)
    (aux : AuxSort ζ₁ ι a) : (aux.map p₁).map p₂ = aux.map (p₁ ≫ p₂) := by
  cases aux
  simp [map, Sigs.Prefix.toHeadRen_comp, HeadRen.liftSelf_comp]
  exact ConcreteCategory.congr_hom ((Head.functor _).map_comp p₁ p₂).symm _

@[reducible, functor] def functor (ι : IndSig) (a : Fin ι.nnested) : Sigs ⥤ Type where
  obj ζ := AuxSort ζ ι a
  map pre := ↾(map pre)
  map_id _ := by ext aux; exact map_id aux
  map_comp p₁ p₂ := by ext aux; exact (map_comp p₁ p₂ aux).symm

end AuxSort

/--
It's impossible for a recursive field to be depended on.
So for all purposes we just assume that all recursive fields come last, which is fine
since this is just weakened from what the user wrote.
That means we need some frontend translation.
-/
structure Ctor (ζ : Sigs) (ι : IndSig) (s : Fin ι.nsorts)
    (csig : CtorSig ι.nsorts ι.nnested) where
  /-- Non-recursive field -/
  ordinary (f : Fin csig.nfields) : Field ζ ι f.val
  /-- Recursive fields come last and get all the non-recursive fields in the context. -/
  recursive (f : Fin csig.nrecFields) :
    RecField ζ ι csig.nfields (csig.recursiveArity f) (csig.recursiveTarget f)
  /--
  The return type of the constructor has to choose a particular sort (within the
  mutual inductive block), and the indices for that sort. The parameters are fixed
  so there is nothing to choose.
  -/
  targetIndices : Fin (ι.nindices s) → Expr ζ ι.nlevels (ι.nparams + csig.nfields)

namespace Ctor

def map (pre : ζ₁ ⟶ ζ₂) (ctor : Ctor ζ₁ ι s csig) : Ctor ζ₂ ι s csig where
  ordinary f := (ctor.ordinary f).map pre
  recursive f := (ctor.recursive f).map pre
  targetIndices i := (ctor.targetIndices i).map pre

@[simp] theorem map_id (ctor : Ctor ζ ι s csig) : ctor.map (𝟙 ζ) = ctor := by
  cases ctor
  simp only [map, mk.injEq]
  refine ⟨funext fun f => ?_, funext fun f => RecField.map_id _, funext fun i => ?_⟩
  · exact ConcreteCategory.congr_hom ((Field.functor ι f.val).map_id ζ) _
  · simp [Expr.map_eq_mapHead]

@[simp] theorem map_comp (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (ctor : Ctor ζ₁ ι s csig) :
    (ctor.map p₁).map p₂ = ctor.map (p₁ ≫ p₂) := by
  cases ctor
  simp only [map, mk.injEq]
  refine ⟨funext fun f => ?_, funext fun f => RecField.map_comp p₁ p₂ _, funext fun i => ?_⟩
  · exact ConcreteCategory.congr_hom ((Field.functor ι f.val).map_comp p₁ p₂).symm _
  · simp [Expr.map_eq_mapHead, Sigs.Prefix.toHeadRen_comp]

@[reducible, functor] def functor (ι : IndSig) (s : Fin ι.nsorts)
    (csig : CtorSig ι.nsorts ι.nnested) : Sigs ⥤ Type where
  obj ζ := Ctor ζ ι s csig
  map pre := ↾(map pre)
  map_id _ := by ext ctor; exact map_id ctor
  map_comp p₁ p₂ := by ext ctor; exact (map_comp p₁ p₂ ctor).symm

end Ctor

/-- This is a (possibly mutual and nested) inductive block. -/
structure Inductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  indices (s : Fin ι.nsorts) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
  level : Level ι.nlevels
  ctors (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Ctor ζ ι s (ι.ctors s c)
  auxSorts (a : Fin ι.nnested) : AuxSort ζ ι a

namespace Inductive

def map (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.map pre
  indices s := (I.indices s).map pre
  level := I.level
  ctors s c := (I.ctors s c).map pre
  auxSorts a := (I.auxSorts a).map pre

@[simp] theorem map_id (I : Inductive ζ ι) : I.map (𝟙 ζ) = I := by
  cases I
  simp [map, Ctx.map_eq_mapHead]

@[simp] theorem map_comp (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (I : Inductive ζ₁ ι) :
    (I.map p₁).map p₂ = I.map (p₁ ≫ p₂) := by
  cases I
  simp [map, Ctx.map_eq_mapHead, Sigs.Prefix.toHeadRen_comp]

@[reducible, functor] def functor (ι : IndSig) : Sigs ⥤ Type where
  obj ζ := Inductive ζ ι
  map pre := ↾(map pre)
  map_id _ := by ext I; exact map_id I
  map_comp p₁ p₂ := by ext I; exact (map_comp p₁ p₂ I).symm

end Inductive

namespace Ctor

def ordinaryTeleAux (ctor : Ctor ζ ι s csig) (count : Nat)
    (hcount : count ≤ csig.nfields) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + count) :=
  match count with
  | 0 => .nil
  | count + 1 =>
    ctor.ordinaryTeleAux count (by omega)
      |>.snoc ((ctor.ordinary ⟨count, by omega⟩).type)

@[simp] theorem ordinaryTeleAux_entry (ctor : Ctor ζ ι s csig)
    (count : Nat) (hcount : count ≤ csig.nfields) (f : Fin count) :
    Ctx.entry (p := ι.nparams + f.val)
        (ctor.ordinaryTeleAux count hcount) (by omega) (by omega) =
      (ctor.ordinary (f.castLE hcount)).type := by
  induction f using Fin.lastInduction with
  | last count =>
      change (ctor.ordinaryTeleAux (count + 1) hcount).entry _ _ =
        (ctor.ordinary ⟨count, by omega⟩).type
      simp!
  | cast f ih =>
    simpa! using ih (by omega)

abbrev ordinaryTele (ctor : Ctor ζ ι s csig) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + csig.nfields) :=
  ctor.ordinaryTeleAux csig.nfields le_rfl

@[simp] theorem ordinaryTeleAux_map (pre : ζ₁ ⟶ ζ₂)
    (ctor : Ctor ζ₁ ι s csig) (count : Nat)
    (hcount : count ≤ csig.nfields) :
    (ctor.ordinaryTeleAux count hcount).map pre =
      (ctor.map pre).ordinaryTeleAux count hcount := by
  induction count with
  | zero => rfl
  | succ count ih => simp! [map, Field.map, ih]

end Ctor

namespace Inductive

def argTele (I : Inductive ζ ι) (s : Fin ι.nsorts) :
    Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  I.params ++ I.indices s

variable
  (I : Inductive ζ₁ ι)
  (pre : ζ₁ ⟶ ζ₂)
  (ls : Fin ι.nlevels → Level ℓ)
  (s : Fin ι.nsorts)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)

def paramType (f : Fin ι.nparams) : Expr ζ₁ ℓ n :=
  (I.params.entry (Nat.zero_le f.val) f.isLt){ls}.subst
    fun previous : Fin f.val => ps (previous.castLE (by omega))

def indexType
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) : Expr ζ₁ ℓ n :=
  ((I.indices s).proj f){ls}.subst
    (Fin.append ps fun previous => is (previous.castLE f.isLt.le))

@[simp] theorem paramType_map
    (f : Fin ι.nparams) :
    (I.paramType ls ps f).map pre =
      (I.map pre).paramType ls
        (fun i => (ps i).map pre) f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_map
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f).map pre =
      (I.map pre).indexType ls s
        (fun i => (ps i).map pre)
        (fun i => (is i).map pre) f := by
  simp [indexType, map]

@[simp] theorem paramType_instL (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin ι.nparams) (ls' : Param ℓ → Level ℓ') :
    (I.paramType ls ps f){ls'} = I.paramType ls{ls'} ps{ls'} f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_instL
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) (ls' : Param ℓ → Level ℓ') :
    (I.indexType ls s ps is f){ls'} =
      I.indexType ls{ls'} s ps{ls'} is{ls'} f := by
  simp [indexType]
  rfl

def indexTele (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Ctx ζ₁ ℓ n (n + ι.nindices s) :=
  (I.indices s){ls}.substN ps (ι.nindices s)

@[simp] theorem indexTele_map (I : Inductive ζ₁ ι)
    (pre : ζ₁ ⟶ ζ₂) (ls : Fin ι.nlevels → Level ℓ)
    (s : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (I.indexTele ls s ps).map pre =
      (I.map pre).indexTele ls s
        fun i => (ps i).map pre :=
  (Ctx.map_substN pre ps _ _).trans
    (congrArg (Ctx.substN _ _) ((I.indices s).map_instL pre ls))

@[simp] theorem indexTele_instL (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ls' : Param ℓ → Level ℓ') :
    (I.indexTele ls s ps){ls'} = I.indexTele ls{ls'} s ps{ls'} := by
  simp [indexTele]
  rfl

/-- Container level arguments for auxiliary view `a`. -/
def auxLevels (I : Inductive ζ₁ ι) (a : Fin ι.nnested)
    (ls : Fin ι.nlevels → Level ℓ) :
    Fin (I.auxSorts a).containerSig.nlevels → Level ℓ :=
  fun k => ((I.auxSorts a).levels k){ls}

/-- Container parameter arguments for auxiliary view `a`, installing formal self at `η`. -/
def auxParams (I : Inductive ζ₁ ι) (η : Head ζ₁ (.inductive ι))
    (a : Fin ι.nnested) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Fin (I.auxSorts a).containerSig.nparams → Expr ζ₁ ℓ n :=
  fun q => (((I.auxSorts a).params q).instSelf η){ls}.subst ps

/-- Unified type former for primary (`Sum.inl s₀`) and auxiliary (`Sum.inr a`) sorts. -/
def sortType (I : Inductive ζ₁ ι) (η : Head ζ₁ (.inductive ι))
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  match s with
  | .inl s₀ => .ind η s₀ ls ps is
  | .inr a =>
    let aux := I.auxSorts a
    .ind aux.head aux.sort (I.auxLevels a ls) (I.auxParams η a ls ps)
      (fun i => is (i.cast aux.nindices_eq))

@[simp] theorem auxLevels_map (a : Fin ι.nnested) :
    (I.map pre).auxLevels a ls = I.auxLevels a ls := rfl

@[simp] theorem auxLevels_instL (a : Fin ι.nnested) (ls' : Param ℓ → Level ℓ') :
    (I.auxLevels a ls){ls'} = I.auxLevels a ls{ls'} := by
  funext k
  simp [auxLevels, InstLevel.inst_tuple]

@[simp] theorem auxParams_map (η : Head ζ₁ (.inductive ι)) (a : Fin ι.nnested)
    (q : Fin (I.auxSorts a).containerSig.nparams) :
    (I.auxParams η a ls ps q).map pre =
      (I.map pre).auxParams (η.map pre) a ls (fun p => (ps p).map pre) q := by
  simp only [auxParams, Expr.map_subst, Expr.map_instL, Expr.map_instSelf]
  rfl

@[simp] theorem auxParams_instL (η : Head ζ₁ (.inductive ι)) (a : Fin ι.nnested)
    (ls' : Param ℓ → Level ℓ') (q : Fin (I.auxSorts a).containerSig.nparams) :
    (I.auxParams η a ls ps q){ls'} = I.auxParams η a ls{ls'} ps{ls'} q := by
  simp [auxParams]

@[simp] theorem sortType_inl (η : Head ζ₁ (.inductive ι)) (s₀ : Fin ι.nsorts)
    (is : Fin (ι.nindices s₀) → Expr ζ₁ ℓ n) :
    I.sortType η (.inl s₀) ls ps is = .ind η s₀ ls ps is := rfl

@[simp] theorem sortType_inr (η : Head ζ₁ (.inductive ι)) (a : Fin ι.nnested)
    (is : Fin (ι.auxNindices a) → Expr ζ₁ ℓ n) :
    I.sortType η (.inr a) ls ps is =
      .ind (I.auxSorts a).head (I.auxSorts a).sort (I.auxLevels a ls)
        (I.auxParams η a ls ps) (fun i => is (i.cast (I.auxSorts a).nindices_eq)) := rfl

@[simp] theorem sortType_map (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) :
    (I.sortType η s ls ps is).map pre =
      (I.map pre).sortType (η.map pre) s ls (fun p => (ps p).map pre)
        (fun i => (is i).map pre) := by
  cases s with
  | inl s₀ => rfl
  | inr a =>
    simp only [sortType_inr, Expr.map.ind, auxLevels_map]
    congr 1
    · funext q
      exact I.auxParams_map pre ls ps η a q

@[simp] theorem sortType_instL (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) (ls' : Param ℓ → Level ℓ') :
    (I.sortType η s ls ps is){ls'} = I.sortType η s ls{ls'} ps{ls'} is{ls'} := by
  cases s with
  | inl s₀ => rfl
  | inr a =>
    simp only [sortType_inr, Expr.inst_ind, auxLevels_instL]
    congr 1
    funext q
    exact I.auxParams_instL ls ps η a ls' q

end Inductive

namespace Inductive

variable {ι : IndSig} (I : Inductive ζ ι)

def LevelOK (l : Level ι.nlevels) : Prop :=
  Level.imax l I.level ≤ I.level

theorem levelOK_of_zero {l : Level ι.nlevels} :
    I.level = .zero → I.LevelOK l :=
  Level.imax_le_right_of_eq_zero

end Inductive

end Metalean
