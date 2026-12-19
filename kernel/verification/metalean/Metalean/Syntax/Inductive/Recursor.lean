/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Ctor
public import Metalean.Syntax.Env

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n nfields nsorts nnested arity k : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {target : ι.SortIdx} {csig : CtorSig ι.nsorts ι.nnested}
  {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}

variable (recFd : RecField ζ₁ ι nfields arity target)
  (ctor : Ctor ζ₁ ι s csig)
  (ac : AuxCtor ζ₁ ι a asig)
  (I : Inductive ζ₁ ι)
  (pre : ζ₁ ⟶ ζ₂)
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (l : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (ms : ι.SortIdx → Expr ζ₁ ℓ n)
  (fieldSubst : Subst ζ₁ ℓ (ι.nparams + nfields) n)
  (allSubst : Subst ζ₁ ℓ (ι.nparams + asig.ctorNfields + asig.ctorNrecFields) n)
  (r : Expr ζ₁ ℓ n)
  (ls' : Param ℓ → Level ℓ')

namespace Inductive

def motiveResult (motive : Expr ζ₁ ℓ n)
    (is : Fin k → Expr ζ₁ ℓ n) (maj : Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  .app (motive.apps is) maj

@[simp] theorem motiveResult_map
    (motive : Expr ζ₁ ℓ n) (is : Fin k → Expr ζ₁ ℓ n)
    (maj : Expr ζ₁ ℓ n) :
    (motiveResult motive is maj).map pre =
      motiveResult (motive.map pre)
        (fun i => (is i).map pre) (maj.map pre) :=
  congrArg (Expr.app · (maj.map pre))
    ((Expr.appHom.finFold k).naturality_apply pre ⟨motive, is⟩).symm

attribute [local instance] Level.category in
@[simp] theorem motiveResult_instL
    (motive : Expr ζ₁ ℓ n)
    (is : Fin k → Expr ζ₁ ℓ n) (maj : Expr ζ₁ ℓ n) :
    (motiveResult motive is maj){ls'} =
      motiveResult motive{ls'} is{ls'} maj{ls'} :=
  congrArg (Expr.app · maj{ls'})
    ((Expr.appLevelHom.finFold k).naturality_apply ls' ⟨motive, is⟩).symm

end Inductive

namespace RecField

/-- Induction hypothesis for a recursive field BEFORE earlier binders weaken it. -/
def ihType : Expr ζ₁ ℓ n :=
  (recFd.instantiatedTelescope ls fieldSubst).pi
    (Inductive.motiveResult ((ms target).wkN arity)
      (recFd.instantiatedIndices η ls fieldSubst) (r.applyBound arity))

@[simp] theorem ihType_map :
    (recFd.ihType η ls ms fieldSubst r).map pre =
      (recFd.map pre).ihType (η.map pre) ls
        (fun s => (ms s).map pre)
        (fieldSubst.map pre) (r.map pre) := by
  refine (Ctx.map_pi pre _ _).trans (congrArg₂ Ctx.pi ?_ ?_)
  · simp [Inductive.motiveResult_map, instantiatedIndices_map]
  · exact instantiatedTelescope_map pre recFd ls fieldSubst

@[simp] theorem ihType_instL :
    (recFd.ihType η ls ms fieldSubst r){ls'} =
      recFd.ihType η ls{ls'} ms{ls'} fieldSubst{ls'} r{ls'} := by
  simp! [ihType, InstLevel.inst_tuple]

end RecField

namespace Ctor

def ihTypeWith
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) : Expr ζ₁ ℓ n :=
  (ctor.recursive f).ihType η ls ms (Fin.append ps fds) (recFds f)

def ihType
    (f : Fin csig.nrecFields) :
    Expr ζ₁ ℓ (n + csig.nfields + csig.nrecFields) :=
  ctor.ihTypeWith η ls
    (fun s => ((ms s).wkN csig.nfields).wkN csig.nrecFields)
    (csig.fieldParams ps) csig.fieldOrdinary csig.fieldRecursive f

@[simp] theorem ihType_map
    (f : Fin csig.nrecFields) :
    (ctor.ihType η ls ps ms f).map pre =
      (ctor.map pre).ihType (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre) f := by
  simp [ihType, ihTypeWith, map]

@[simp] theorem ihType_instL
    (f : Fin csig.nrecFields) :
    (ctor.ihType η ls ps ms f){ls'} =
      ctor.ihType η ls{ls'} ps{ls'} ms{ls'} f := by
  simp [ihType, ihTypeWith]
  congr 2 <;> (funext i; simp)

def ihTele :
    Ctx ζ₁ ℓ (n + csig.nfields + csig.nrecFields)
      (n + csig.nfields + csig.nrecFields + csig.nrecFields) :=
  Ctx.ofTypes (ctor.ihType η ls ps ms)

@[simp] theorem ihTele_map :
    (ctor.ihTele η ls ps ms).map pre =
      (ctor.map pre).ihTele (η.map pre) ls
        (fun i => (ps i).map pre)
        fun s => (ms s).map pre := by
  simp [ihTele]

@[simp] theorem ihTele_instL :
    (ctor.ihTele η ls ps ms){ls'} =
      ctor.ihTele η ls{ls'} ps{ls'} ms{ls'} := by
  simp [ihTele, InstLevel.inst_tuple]

end Ctor

namespace AuxCtor

def instantiatedIhTele (f : Fin asig.nIhs) :
    Ctx ζ₁ ℓ n (n + asig.ihArity f) :=
  Ctx.substN allSubst (asig.ihArity f) ((ac.ihTele f).instSelf η){ls}

def instantiatedIhIndices (f : Fin asig.nIhs) :
    Fin (ι.allNindices (asig.ihTarget f)) → Expr ζ₁ ℓ (n + asig.ihArity f) :=
  fun i => ((ac.ihIndices f i).instSelf η){ls}.subst (allSubst.liftN (asig.ihArity f))

@[simp] theorem instantiatedIhTele_map (f : Fin asig.nIhs) :
    (ac.instantiatedIhTele η ls allSubst f).map pre =
      (ac.map pre).instantiatedIhTele (η.map pre) ls (allSubst.map pre) f := by
  refine (Ctx.map_substN pre allSubst (asig.ihArity f) _).trans ?_
  rw [Ctx.map_instL, Ctx.map_instSelf]
  rfl

@[simp] theorem instantiatedIhIndices_map (f : Fin asig.nIhs)
    (i : Fin (ι.allNindices (asig.ihTarget f))) :
    (ac.instantiatedIhIndices η ls allSubst f i).map pre =
      (ac.map pre).instantiatedIhIndices (η.map pre) ls (allSubst.map pre) f i := by
  simp only [instantiatedIhIndices, Expr.map_subst, Expr.map_instL, Expr.map_instSelf,
    Subst.map_liftN]
  rfl

@[simp] theorem instantiatedIhTele_instL (f : Fin asig.nIhs) :
    (ac.instantiatedIhTele η ls allSubst f){ls'} =
      ac.instantiatedIhTele η ls{ls'} allSubst{ls'} f := by
  simp [instantiatedIhTele, InstLevel.inst_tuple]

@[simp] theorem instantiatedIhIndices_instL (f : Fin asig.nIhs)
    (i : Fin (ι.allNindices (asig.ihTarget f))) :
    (ac.instantiatedIhIndices η ls allSubst f i){ls'} =
      ac.instantiatedIhIndices η ls{ls'} allSubst{ls'} f i := by
  simp [instantiatedIhIndices]

def ihTypeWith
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) : Expr ζ₁ ℓ n :=
  let σ := Fin.append (Fin.append ps fds) recFds
  (ac.instantiatedIhTele η ls σ f).pi
    (Inductive.motiveResult ((ms (asig.ihTarget f)).wkN (asig.ihArity f))
      (ac.instantiatedIhIndices η ls σ f)
      ((Fin.append fds recFds (asig.ihFieldPos f)).applyBound (asig.ihArity f)))

@[simp] theorem ihTypeWith_map
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.ihTypeWith η ls ps ms fds recFds f).map pre =
      (ac.map pre).ihTypeWith (η.map pre) ls
        (fun p => (ps p).map pre) (fun s => (ms s).map pre)
        (fun i => (fds i).map pre) (fun i => (recFds i).map pre) f := by
  refine (Ctx.map_pi pre _ _).trans (congrArg₂ Ctx.pi ?_ ?_)
  · simp only [Inductive.motiveResult_map, Expr.map_wkN, instantiatedIhIndices_map,
      Expr.map_applyBound, Subst.map_append]
    have hpos := congrFun (Fin.append_comp fds recFds (Expr.map pre)) (asig.ihFieldPos f)
    rw [hpos]
    congr 1
    funext i
    rw [Fin.append_comp]
  · simp [instantiatedIhTele_map, Fin.append_comp]

@[simp] theorem ihTypeWith_instL
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.ihTypeWith η ls ps ms fds recFds f){ls'} =
      ac.ihTypeWith η ls{ls'} ps{ls'} ms{ls'} fds{ls'} recFds{ls'} f := by
  have hpos := congrFun (Fin.append_comp fds recFds (·{ls'})) (asig.ihFieldPos f)
  simp! [ihTypeWith, InstLevel.inst_tuple, Fin.append_comp, hpos]

def ihType (f : Fin asig.nIhs) :
    Expr ζ₁ ℓ (n + asig.ctorNfields + asig.ctorNrecFields) :=
  ac.ihTypeWith η ls
    (asig.fieldParams ps)
    (fun t => ((ms t).wkN asig.ctorNfields).wkN asig.ctorNrecFields)
    asig.fieldOrdinary asig.fieldRecursive f

@[simp] theorem ihType_map (f : Fin asig.nIhs) :
    (ac.ihType η ls ps ms f).map pre =
      (ac.map pre).ihType (η.map pre) ls
        (fun p => (ps p).map pre) (fun s => (ms s).map pre) f := by
  simp [ihType]

@[simp] theorem ihType_instL (f : Fin asig.nIhs) :
    (ac.ihType η ls ps ms f){ls'} =
      ac.ihType η ls{ls'} ps{ls'} ms{ls'} f := by
  simp [ihType]
  congr 2 <;> (funext i; simp)

def ihTypesTele :
    Ctx ζ₁ ℓ (n + asig.ctorNfields + asig.ctorNrecFields)
      (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) :=
  Ctx.ofTypes (ac.ihType η ls ps ms)

@[simp] theorem ihTypesTele_map :
    (ac.ihTypesTele η ls ps ms).map pre =
      (ac.map pre).ihTypesTele (η.map pre) ls
        (fun p => (ps p).map pre) (fun s => (ms s).map pre) := by
  simp [ihTypesTele]

@[simp] theorem ihTypesTele_instL :
    (ac.ihTypesTele η ls ps ms){ls'} =
      ac.ihTypesTele η ls{ls'} ps{ls'} ms{ls'} := by
  simp [ihTypesTele, InstLevel.inst_tuple]

end AuxCtor

namespace CtorSig

def caseParams {ι : IndSig} (csig : CtorSig ι.nsorts ι.nnested)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Fin ι.nparams →
      Expr ζ₁ ℓ (n + csig.nfields + csig.nrecFields + csig.nrecFields) :=
  fun i => (csig.fieldParams ps i).wkN csig.nrecFields

def caseOrdinary (csig : CtorSig nsorts nnested) :
    Fin csig.nfields → Expr ζ₁ ℓ (n + csig.nfields + csig.nrecFields + csig.nrecFields) :=
  fun f => (csig.fieldOrdinary f).wkN csig.nrecFields

def caseRecursive (csig : CtorSig nsorts nnested) :
    Fin csig.nrecFields → Expr ζ₁ ℓ (n + csig.nfields + csig.nrecFields + csig.nrecFields) :=
  fun f => (csig.fieldRecursive f).wkN csig.nrecFields

@[simp] theorem caseParams_map {ι : IndSig} (csig : CtorSig ι.nsorts ι.nnested)
    (pre : ζ₁ ⟶ ζ₂) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (i : Fin ι.nparams) :
    (csig.caseParams ps i).map pre =
      csig.caseParams (fun i => (ps i).map pre) i := by
  simp [caseParams]

@[simp] theorem caseOrdinary_map (csig : CtorSig nsorts nnested)
    (pre : ζ₁ ⟶ ζ₂) (i : Fin csig.nfields) :
    (csig.caseOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre =
      csig.caseOrdinary i := by
  simp [caseOrdinary]

@[simp] theorem caseRecursive_map (csig : CtorSig nsorts nnested)
    (pre : ζ₁ ⟶ ζ₂) (i : Fin csig.nrecFields) :
    (csig.caseRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre =
      csig.caseRecursive i := by
  simp [caseRecursive]

@[simp] theorem caseParams_instL {ι : IndSig} (csig : CtorSig ι.nsorts ι.nnested)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (i : Fin ι.nparams) :
    (csig.caseParams ps i){ls'} = csig.caseParams ps{ls'} i := by
  simp [caseParams]

@[simp] theorem caseOrdinary_instL (csig : CtorSig nsorts nnested)
    (i : Fin csig.nfields) :
    (csig.caseOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} =
      csig.caseOrdinary i := by
  simp [caseOrdinary]

@[simp] theorem caseRecursive_instL (csig : CtorSig nsorts nnested)
    (i : Fin csig.nrecFields) :
    (csig.caseRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} =
      csig.caseRecursive i := by
  simp [caseRecursive]

end CtorSig

namespace AuxCtorSig

def caseParams {ι : IndSig} (asig : AuxCtorSig ι.nsorts ι.nnested)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Fin ι.nparams →
      Expr ζ₁ ℓ (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) :=
  fun i => (asig.fieldParams ps i).wkN asig.nIhs

def caseOrdinary (asig : AuxCtorSig nsorts nnested) :
    Fin asig.ctorNfields → Expr ζ₁ ℓ (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) :=
  fun f => (asig.fieldOrdinary f).wkN asig.nIhs

def caseRecursive (asig : AuxCtorSig nsorts nnested) :
    Fin asig.ctorNrecFields → Expr ζ₁ ℓ (n + asig.ctorNfields + asig.ctorNrecFields + asig.nIhs) :=
  fun f => (asig.fieldRecursive f).wkN asig.nIhs

@[simp] theorem caseParams_map {ι : IndSig} (asig : AuxCtorSig ι.nsorts ι.nnested)
    (pre : ζ₁ ⟶ ζ₂) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (i : Fin ι.nparams) :
    (asig.caseParams ps i).map pre = asig.caseParams (fun i => (ps i).map pre) i := by
  simp [caseParams]

@[simp] theorem caseOrdinary_map (asig : AuxCtorSig nsorts nnested)
    (pre : ζ₁ ⟶ ζ₂) (i : Fin asig.ctorNfields) :
    (asig.caseOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre = asig.caseOrdinary i := by
  simp [caseOrdinary]

@[simp] theorem caseRecursive_map (asig : AuxCtorSig nsorts nnested)
    (pre : ζ₁ ⟶ ζ₂) (i : Fin asig.ctorNrecFields) :
    (asig.caseRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre = asig.caseRecursive i := by
  simp [caseRecursive]

@[simp] theorem caseParams_instL {ι : IndSig} (asig : AuxCtorSig ι.nsorts ι.nnested)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (i : Fin ι.nparams) :
    (asig.caseParams ps i){ls'} = asig.caseParams ps{ls'} i := by
  simp [caseParams]

@[simp] theorem caseOrdinary_instL (asig : AuxCtorSig nsorts nnested)
    (i : Fin asig.ctorNfields) :
    (asig.caseOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} = asig.caseOrdinary i := by
  simp [caseOrdinary]

@[simp] theorem caseRecursive_instL (asig : AuxCtorSig nsorts nnested)
    (i : Fin asig.ctorNrecFields) :
    (asig.caseRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} = asig.caseRecursive i := by
  simp [caseRecursive]

end AuxCtorSig

namespace Inductive

def motiveTele (s : Fin ι.nsorts) :
    Ctx ζ₁ ℓ n (n + ι.nindices s + 1) :=
  (I.indexTele ls s ps).snoc
    (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun index => .var ⟨n + index.val, by omega⟩)

def motiveType (l : Level ℓ)
    (s : Fin ι.nsorts) : Expr ζ₁ ℓ n :=
  (I.motiveTele η ls ps s).pi (.sort l)

@[simp] theorem motiveTele_instL
    (s : Fin ι.nsorts) :
    (I.motiveTele η ls ps s){ls'} =
      I.motiveTele η ls{ls'} ps{ls'} s := by
  unfold motiveTele
  simp [funext_iff]

@[simp] theorem motiveType_instL
    (l : Level ℓ) (s : Fin ι.nsorts) :
    (I.motiveType η ls ps l s){ls'} =
      I.motiveType η ls{ls'} ps{ls'} l{ls'} s := by
  simp! [motiveType]

@[simp] theorem motiveTele_map (s : Fin ι.nsorts) :
    (I.motiveTele η ls ps s).map pre =
      (I.map pre).motiveTele (η.map pre) ls
        (fun i => (ps i).map pre) s := by
  simp! [motiveTele]

@[simp] theorem motiveType_map (l : Level ℓ) (s : Fin ι.nsorts) :
    (I.motiveType η ls ps l s).map pre =
      (I.map pre).motiveType (η.map pre) ls (fun i => (ps i).map pre) l s := by
  simp! [motiveType]

def caseTele (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Ctx ζ₁ ℓ n (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  let C := I.ctors s c
  C.fieldTele I η ls ps ++ C.ihTele η ls ps ms

@[simp] theorem caseTele_map (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseTele η ls ps ms s c).map pre =
      (I.map pre).caseTele (η.map pre) ls
        (fun i => (ps i).map pre) (fun s => (ms s).map pre) s c :=
  (Ctx.map_append pre _ _).trans
    congr(Tele.append
      $(Ctor.fieldTele_map _ I pre η ls ps)
      $(Ctor.ihTele_map _ pre η ls ps ms))

@[simp] theorem caseTele_instL (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseTele η ls ps ms s c){ls'} =
      I.caseTele η ls{ls'} ps{ls'} ms{ls'} s c := by
  simp [caseTele]
  rw [Ctor.fieldTele_instL]

def caseType (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Expr ζ₁ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields) :=
  letI csig := ι.ctors s c
  motiveResult
    ((((ms (.inl s)).wkN csig.nfields).wkN csig.nrecFields).wkN csig.nrecFields)
    (fun i => (I.ctors s c).targetIndex ls (csig.caseParams ps) csig.caseOrdinary i)
    (.ctor η s c ls (csig.caseParams ps) csig.caseOrdinary csig.caseRecursive)

@[simp] theorem caseType_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseType η ls ps ms s c).map pre =
      (I.map pre).caseType (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre) s c := by
  simp [caseType]
  congr 2

@[simp] theorem caseType_instL
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseType η ls ps ms s c){ls'} =
      I.caseType η ls{ls'} ps{ls'} ms{ls'} s c := by
  simp! [caseType, InstLevel.inst_tuple]

def caseFnType (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ₁ ℓ n :=
  (I.caseTele η ls ps ms s c).pi (I.caseType η ls ps ms s c)

@[simp] theorem caseFnType_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseFnType η ls ps ms s c).map pre =
      (I.map pre).caseFnType (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre) s c :=
  (Ctx.map_pi pre _ _).trans
    (congrArg₂ Ctx.pi (I.caseType_map pre η ls ps ms s c)
      (I.caseTele_map pre η ls ps ms s c))

@[simp] theorem caseFnType_instL (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.caseFnType η ls ps ms s c){ls'} =
      I.caseFnType η ls{ls'} ps{ls'} ms{ls'} s c := by
  simp [caseFnType]

/-- Container constructor expression for auxiliary view `a`, constructor `c`. -/
def auxCtorTerm (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  let aux := I.auxSorts a
  let c' := c.cast aux.nctors_eq.symm
  let h := aux.ctorArity_eq c
  .ctor aux.head aux.sort c' (I.auxLevels a ls) (I.auxParams η a ls ps)
    (fun f => fds (f.cast h.1)) (fun f => recFds (f.cast h.2))

@[simp] theorem auxCtorTerm_map (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxCtorTerm η ls ps a c fds recFds).map pre =
      (I.map pre).auxCtorTerm (η.map pre) ls (fun p => (ps p).map pre) a c
        (fun i => (fds i).map pre) (fun i => (recFds i).map pre) := by
  simp only [auxCtorTerm, Expr.map.ctor, auxLevels_map]
  congr 1
  funext q
  exact I.auxParams_map pre ls ps η a q

@[simp] theorem auxCtorTerm_instL (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxCtorTerm η ls ps a c fds recFds){ls'} =
      I.auxCtorTerm η ls{ls'} ps{ls'} a c fds{ls'} recFds{ls'} := by
  simp only [auxCtorTerm, Expr.inst_ctor, auxLevels_instL]
  congr 1
  funext q
  exact I.auxParams_instL ls ps η a ls' q

end Inductive

namespace Env

variable (E : Env ζ₁) {E₁ : Env ζ₁} {E₂ : Env ζ₂}

/-- Universe level of primary or auxiliary sort `s`. -/
def viewLevel (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) : Level ℓ :=
  let I := (E.get η).block
  match s with
  | .inl _ => I.level{ls}
  | .inr a =>
    let aux := I.auxSorts a
    (E.get aux.head).block.level{I.auxLevels a ls}

@[simp] theorem viewLevel_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s₀ : Fin ι.nsorts) :
    E.viewLevel η ls (.inl s₀) = (E.get η).block.level{ls} := rfl

@[simp] theorem viewLevel_inr (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (a : Fin ι.nnested) :
    E.viewLevel η ls (.inr a) =
      (E.get ((E.get η).block.auxSorts a).head).block.level{(E.get η).block.auxLevels a ls} := rfl

@[simp] theorem viewLevel_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (s : ι.SortIdx) :
    E₂.viewLevel (η.map pre.sigs) ls s = E₁.viewLevel η ls s := by
  cases s with
  | inl s₀ =>
    simp [viewLevel, Env.get_map pre, Entry.block_map, Inductive.map]
  | inr a =>
    unfold viewLevel
    have hI : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
      rw [Env.get_map pre, Entry.block_map]
    generalize (E₂.get (η.map pre.sigs)).block = I₂ at hI ⊢
    subst hI
    change (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block.level{(E₁.get η).block.auxLevels a ls} = _
    rw [Env.get_map pre, Entry.block_map]
    rfl

@[simp] theorem viewLevel_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ls' : Param ℓ → Level ℓ') :
    (E.viewLevel η ls s){ls'} = E.viewLevel η ls{ls'} s := by
  cases s with
  | inl s₀ => simp [viewLevel, InstLevel.inst_tuple]
  | inr a =>
    simp only [viewLevel, Level.inst_inst]
    congr 1
    funext k
    simp [Inductive.auxLevels, InstLevel.inst_tuple]

/-- Unified index telescope for primary or auxiliary sort `s`. -/
def allIndexTele (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Ctx ζ₁ ℓ n (n + ι.allNindices s) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => I.indexTele ls s₀ ps
  | .inr a =>
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    (I_a.indexTele (I.auxLevels a ls) aux.sort (I.auxParams η a ls ps)).castEnd
      (by rw [aux.nindices_eq])

/-- Unified index type for primary or auxiliary sort `s`. -/
def allIndexType (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n)
    (i : Fin (ι.allNindices s)) : Expr ζ₁ ℓ n :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => I.indexType ls s₀ ps is i
  | .inr a =>
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    I_a.indexType (I.auxLevels a ls) aux.sort (I.auxParams η a ls ps)
      (fun j => is (j.cast aux.nindices_eq)) (i.cast aux.nindices_eq.symm)

@[simp] theorem allIndexTele_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s₀ : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    E.allIndexTele η ls (.inl s₀) ps = (E.get η).block.indexTele ls s₀ ps := rfl

@[simp] theorem allIndexType_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s₀ : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.nindices s₀) → Expr ζ₁ ℓ n) (i : Fin (ι.nindices s₀)) :
    E.allIndexType η ls (.inl s₀) ps is i = (E.get η).block.indexType ls s₀ ps is i := rfl

@[simp] theorem allIndexTele_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (E₁.allIndexTele η ls s ps).map pre.sigs =
      E₂.allIndexTele (η.map pre.sigs) ls s (fun p => (ps p).map pre.sigs) := by
  cases s with
  | inl s₀ =>
    simp only [allIndexTele_inl, Inductive.indexTele_map, Env.get_map pre, Entry.block_map]
  | inr a =>
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
        Ctx.map pre.sigs (((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexTele
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)).castEnd
          (by rw [((E₁.get η).block.auxSorts a).nindices_eq])) =
        ((E₂.get (I₂.auxSorts a).head).block.indexTele (I₂.auxLevels a ls) (I₂.auxSorts a).sort
          (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))).castEnd
          (by rw [(I₂.auxSorts a).nindices_eq]) from
      this (E₂.get (η.map pre.sigs)).block (by rw [Env.get_map pre, Entry.block_map])
    rintro _ rfl
    change Tele.map _ (Tele.castEnd _ _) = _
    rw [Tele.map_castEnd]
    congr 1
    change Ctx.map pre.sigs _ = _
    rw [Inductive.indexTele_map, Inductive.auxLevels_map]
    change _ = (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block.indexTele _ _ _
    rw [Env.get_map pre, Entry.block_map]
    congr 1
    funext q
    exact (E₁.get η).block.auxParams_map pre.sigs ls ps η a q

@[simp] theorem allIndexTele_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ls' : Param ℓ → Level ℓ') :
    (E.allIndexTele η ls s ps){ls'} = E.allIndexTele η ls{ls'} s ps{ls'} := by
  cases s with
  | inl s₀ => exact (E.get η).block.indexTele_instL ls s₀ ps ls'
  | inr a =>
    change Tele.map _ (Tele.castEnd _ _) = Tele.castEnd _ _
    rw [Tele.map_castEnd]
    congr 1
    change (((E.get ((E.get η).block.auxSorts a).head).block.indexTele
      ((E.get η).block.auxLevels a ls) ((E.get η).block.auxSorts a).sort
      ((E.get η).block.auxParams η a ls ps)){ls'}) = _
    rw [Inductive.indexTele_instL, Inductive.auxLevels_instL]
    congr 1
    funext q
    exact (E.get η).block.auxParams_instL ls ps η a ls' q

@[simp] theorem allIndexType_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices s)) :
    (E₁.allIndexType η ls s ps is i).map pre.sigs =
      E₂.allIndexType (η.map pre.sigs) ls s (fun p => (ps p).map pre.sigs)
        (fun j => (is j).map pre.sigs) i := by
  cases s with
  | inl s₀ =>
    simp only [allIndexType_inl, Inductive.indexType_map, Env.get_map pre, Entry.block_map]
  | inr a =>
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
        ((E₁.get ((E₁.get η).block.auxSorts a).head).block.indexType
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxSorts a).sort
          ((E₁.get η).block.auxParams η a ls ps)
          (fun j => is (j.cast ((E₁.get η).block.auxSorts a).nindices_eq))
          (i.cast ((E₁.get η).block.auxSorts a).nindices_eq.symm)).map pre.sigs =
        (E₂.get (I₂.auxSorts a).head).block.indexType (I₂.auxLevels a ls) (I₂.auxSorts a).sort
          (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
          (fun j => (is (j.cast (I₂.auxSorts a).nindices_eq)).map pre.sigs)
          (i.cast (I₂.auxSorts a).nindices_eq.symm) from
      this (E₂.get (η.map pre.sigs)).block (by rw [Env.get_map pre, Entry.block_map])
    rintro _ rfl
    rw [Inductive.indexType_map, Inductive.auxLevels_map]
    change _ = (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block.indexType _ _ _ _ _
    rw [Env.get_map pre, Entry.block_map]
    congr 1
    funext q
    exact (E₁.get η).block.auxParams_map pre.sigs ls ps η a q

@[simp] theorem allIndexType_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (s : ι.SortIdx) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices s))
    (ls' : Param ℓ → Level ℓ') :
    (E.allIndexType η ls s ps is i){ls'} =
      E.allIndexType η ls{ls'} s ps{ls'} is{ls'} i := by
  cases s with
  | inl s₀ => exact (E.get η).block.indexType_instL ls s₀ ps is i ls'
  | inr a =>
    dsimp only [allIndexType]
    rw [Inductive.indexType_instL, Inductive.auxLevels_instL]
    congr 1
    funext q
    exact (E.get η).block.auxParams_instL ls ps η a ls' q

/-- Unified motive telescope for primary or auxiliary sort `s`. -/
def allMotiveTele (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) :
    Ctx ζ₁ ℓ n (n + ι.allNindices s + 1) :=
  (E.allIndexTele η ls s ps).snoc
    ((E.get η).block.sortType η s ls (fun i => (ps i).wkN (ι.allNindices s))
      fun index => .var ⟨n + index.val, by omega⟩)

def allMotiveType (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (l : Level ℓ) (s : ι.SortIdx) : Expr ζ₁ ℓ n :=
  (E.allMotiveTele η ls ps s).pi (.sort l)

@[simp] theorem allMotiveTele_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s₀ : Fin ι.nsorts) :
    E.allMotiveTele η ls ps (.inl s₀) = (E.get η).block.motiveTele η ls ps s₀ := rfl

@[simp] theorem allMotiveType_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (l : Level ℓ) (s₀ : Fin ι.nsorts) :
    E.allMotiveType η ls ps l (.inl s₀) = (E.get η).block.motiveType η ls ps l s₀ := rfl

@[simp] theorem allMotiveTele_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) :
    (E₁.allMotiveTele η ls ps s).map pre.sigs =
      E₂.allMotiveTele (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs) s := by
  unfold allMotiveTele
  refine congrArg₂ Tele.snoc (allIndexTele_map pre η ls s ps) ?_
  dsimp only
  rw [Inductive.sortType_map, Env.get_map pre, Entry.block_map]
  simp [Expr.map_wkN]

@[simp] theorem allMotiveType_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (l : Level ℓ) (s : ι.SortIdx) :
    (E₁.allMotiveType η ls ps l s).map pre.sigs =
      E₂.allMotiveType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs) l s := by
  simp [allMotiveType]

@[simp] theorem allMotiveTele_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) (ls' : Param ℓ → Level ℓ') :
    (E.allMotiveTele η ls ps s){ls'} = E.allMotiveTele η ls{ls'} ps{ls'} s := by
  unfold allMotiveTele
  refine congrArg₂ Tele.snoc (allIndexTele_instL E η ls s ps ls') ?_
  dsimp only
  rw [Inductive.sortType_instL]
  congr 1
  funext i
  simp

@[simp] theorem allMotiveType_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (l : Level ℓ) (s : ι.SortIdx)
    (ls' : Param ℓ → Level ℓ') :
    (E.allMotiveType η ls ps l s){ls'} = E.allMotiveType η ls{ls'} ps{ls'} l{ls'} s := by
  simp [allMotiveType]

/-- Unified public-field telescope for primary or auxiliary constructor `(s, c)`. -/
def allFieldTele (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx ζ₁ ℓ n (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => (I.ctors s₀ c).fieldTele I η ls ps
  | .inr a =>
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
      (I.auxParams η a ls ps)).castEnd (by
        have h := aux.ctorArity_eq c
        dsimp only at h
        dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]
        rw [h.1, h.2])

@[simp] theorem allFieldTele_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    E.allFieldTele η ls ps (.inl s₀) c =
      ((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls ps := rfl

@[simp] theorem allFieldTele_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E₁.allFieldTele η ls ps s c).map pre.sigs =
      E₂.allFieldTele (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs) s c := by
  cases s with
  | inl s₀ =>
    simp only [allFieldTele_inl, Ctor.fieldTele_map, Env.get_map pre, Entry.block_map]
    rfl
  | inr a =>
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
        Ctx.map pre.sigs (Tele.castEnd (b' := n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (by
            have h := ((E₁.get η).block.auxSorts a).ctorArity_eq c
            dsimp only at h
            rw [h.1, h.2])
          (((E₁.get ((E₁.get η).block.auxSorts a).head).block.ctors
            ((E₁.get η).block.auxSorts a).sort
            (c.cast ((E₁.get η).block.auxSorts a).nctors_eq.symm)).fieldTele
            (E₁.get ((E₁.get η).block.auxSorts a).head).block
            ((E₁.get η).block.auxSorts a).head
            ((E₁.get η).block.auxLevels a ls)
            ((E₁.get η).block.auxParams η a ls ps))) =
        Tele.castEnd (b' := n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (by
            have h := (I₂.auxSorts a).ctorArity_eq c
            dsimp only at h
            rw [h.1, h.2])
          (((E₂.get (I₂.auxSorts a).head).block.ctors (I₂.auxSorts a).sort
            (c.cast (I₂.auxSorts a).nctors_eq.symm)).fieldTele
            (E₂.get (I₂.auxSorts a).head).block (I₂.auxSorts a).head
            (I₂.auxLevels a ls)
            (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))) from
      this (E₂.get (η.map pre.sigs)).block (by rw [Env.get_map pre, Entry.block_map])
    rintro _ rfl
    change Tele.map _ (Tele.castEnd _ _) = _
    rw [Tele.map_castEnd]
    congr 1
    change Ctx.map pre.sigs _ = _
    rw [Ctor.fieldTele_map, Inductive.auxLevels_map]
    change _ = ((E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block.ctors _ _).fieldTele
      (E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block _ _ _
    rw [Env.get_map pre, Entry.block_map]
    congr 1
    funext q
    exact (E₁.get η).block.auxParams_map pre.sigs ls ps η a q

@[simp] theorem allFieldTele_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (ls' : Param ℓ → Level ℓ') :
    (E.allFieldTele η ls ps s c){ls'} = E.allFieldTele η ls{ls'} ps{ls'} s c := by
  cases s with
  | inl s₀ => exact ((E.get η).block.ctors s₀ c).fieldTele_instL _ η ls ps ls'
  | inr a =>
    change Tele.map _ (Tele.castEnd _ _) = Tele.castEnd _ _
    rw [Tele.map_castEnd]
    congr 1
    change ((((E.get ((E.get η).block.auxSorts a).head).block.ctors
      ((E.get η).block.auxSorts a).sort
      (c.cast ((E.get η).block.auxSorts a).nctors_eq.symm)).fieldTele
      (E.get ((E.get η).block.auxSorts a).head).block
      ((E.get η).block.auxSorts a).head
      ((E.get η).block.auxLevels a ls)
      ((E.get η).block.auxParams η a ls ps)){ls'}) = _
    rw [Ctor.fieldTele_instL, Inductive.auxLevels_instL]
    congr 1
    funext q
    exact (E.get η).block.auxParams_instL ls ps η a ls' q

/-- Unified IH telescope for primary or auxiliary constructor `(s, c)`. -/
def allIhTele (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx ζ₁ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c)
      (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + ι.allCtorNIhs s c) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => (I.ctors s₀ c).ihTele η ls ps ms
  | .inr a => ((I.auxSorts a).ctors c).ihTypesTele η ls ps ms

@[simp] theorem allIhTele_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ms : ι.SortIdx → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E₁.allIhTele η ls ps ms s c).map pre.sigs =
      E₂.allIhTele (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
        (fun t => (ms t).map pre.sigs) s c := by
  cases s with
  | inl s₀ =>
    change (((E₁.get η).block.ctors s₀ c).ihTele η ls ps ms).map pre.sigs = _
    rw [Ctor.ihTele_map]
    simp [allIhTele, Env.get_map pre, Entry.block_map, Inductive.map]
  | inr a =>
    change ((((E₁.get η).block.auxSorts a).ctors c).ihTypesTele η ls ps ms).map pre.sigs = _
    rw [AuxCtor.ihTypesTele_map]
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
        ((((E₁.get η).block.auxSorts a).ctors c).map pre.sigs).ihTypesTele (η.map pre.sigs) ls
          (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs) =
        ((I₂.auxSorts a).ctors c).ihTypesTele (η.map pre.sigs) ls
          (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs) from
      this (E₂.get (η.map pre.sigs)).block (by rw [Env.get_map pre, Entry.block_map])
    rintro _ rfl
    rfl

@[simp] theorem allIhTele_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (ls' : Param ℓ → Level ℓ') :
    (E.allIhTele η ls ps ms s c){ls'} = E.allIhTele η ls{ls'} ps{ls'} ms{ls'} s c := by
  cases s with
  | inl s₀ => exact ((E.get η).block.ctors s₀ c).ihTele_instL η ls ps ms ls'
  | inr a => exact (((E.get η).block.auxSorts a).ctors c).ihTypesTele_instL η ls ps ms ls'

/-- Unified constructor return index for primary or auxiliary constructor `(s, c)`. -/
def allTargetIndex (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ₁ ℓ n)
    (i : Fin (ι.allNindices s)) : Expr ζ₁ ℓ n :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => (I.ctors s₀ c).targetIndex ls ps fds i
  | .inr a =>
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let h := aux.ctorArity_eq c
    (I_a.ctors aux.sort c').targetIndex (I.auxLevels a ls) (I.auxParams η a ls ps)
      (fun f => fds (f.cast h.1)) (i.cast aux.nindices_eq.symm)

@[simp] theorem allTargetIndex_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (fds : Fin (ι.ctors s₀ c).nfields → Expr ζ₁ ℓ n) (i : Fin (ι.nindices s₀)) :
    E.allTargetIndex η ls ps (.inl s₀) c fds i =
      ((E.get η).block.ctors s₀ c).targetIndex ls ps fds i := rfl

@[simp] theorem allTargetIndex_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices s)) :
    (E₁.allTargetIndex η ls ps s c fds i).map pre.sigs =
      E₂.allTargetIndex (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs) s c
        (fun f => (fds f).map pre.sigs) i := by
  cases s with
  | inl s₀ =>
    simp only [allTargetIndex_inl]
    rw [Ctor.targetIndex_map, Env.get_map pre, Entry.block_map]
    rfl
  | inr a =>
    suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
        (((E₁.get ((E₁.get η).block.auxSorts a).head).block.ctors
          ((E₁.get η).block.auxSorts a).sort
          (c.cast ((E₁.get η).block.auxSorts a).nctors_eq.symm)).targetIndex
          ((E₁.get η).block.auxLevels a ls) ((E₁.get η).block.auxParams η a ls ps)
          (fun f => fds (f.cast (((E₁.get η).block.auxSorts a).ctorArity_eq c).1))
          (i.cast ((E₁.get η).block.auxSorts a).nindices_eq.symm)).map pre.sigs =
        ((E₂.get (I₂.auxSorts a).head).block.ctors (I₂.auxSorts a).sort
          (c.cast (I₂.auxSorts a).nctors_eq.symm)).targetIndex
          (I₂.auxLevels a ls) (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
          (fun f => (fds (f.cast ((I₂.auxSorts a).ctorArity_eq c).1)).map pre.sigs)
          (i.cast (I₂.auxSorts a).nindices_eq.symm) from
      this (E₂.get (η.map pre.sigs)).block (by rw [Env.get_map pre, Entry.block_map])
    rintro _ rfl
    rw [Ctor.targetIndex_map, Inductive.auxLevels_map]
    change _ = ((E₂.get (((E₁.get η).block.auxSorts a).head.map pre.sigs)).block.ctors _ _).targetIndex _ _ _ _
    rw [Env.get_map pre, Entry.block_map]
    congr 1
    funext q
    exact (E₁.get η).block.auxParams_map pre.sigs ls ps η a q

@[simp] theorem allTargetIndex_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ₁ ℓ n) (i : Fin (ι.allNindices s))
    (ls' : Param ℓ → Level ℓ') :
    (E.allTargetIndex η ls ps s c fds i){ls'} =
      E.allTargetIndex η ls{ls'} ps{ls'} s c fds{ls'} i := by
  cases s with
  | inl s₀ => exact ((E.get η).block.ctors s₀ c).targetIndex_instL ls ps ls' fds i
  | inr a =>
    dsimp only [allTargetIndex]
    rw [Ctor.targetIndex_instL, Inductive.auxLevels_instL]
    congr 1
    funext q
    exact (E.get η).block.auxParams_instL ls ps η a ls' q

/-- Unified minor-premise telescope for primary or auxiliary constructor `(s, c)`. -/
def allCaseTele (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx ζ₁ ℓ n (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + ι.allCtorNIhs s c) :=
  E.allFieldTele η ls ps s c ++ E.allIhTele η ls ps ms s c

@[simp] theorem allCaseTele_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    E.allCaseTele η ls ps ms (.inl s₀) c = (E.get η).block.caseTele η ls ps ms s₀ c := rfl

@[simp] theorem allCaseTele_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ms : ι.SortIdx → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E₁.allCaseTele η ls ps ms s c).map pre.sigs =
      E₂.allCaseTele (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
        (fun t => (ms t).map pre.sigs) s c := by
  unfold allCaseTele
  rw [Ctx.map_append, allFieldTele_map, allIhTele_map]

@[simp] theorem allCaseTele_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (ls' : Param ℓ → Level ℓ') :
    (E.allCaseTele η ls ps ms s c){ls'} = E.allCaseTele η ls{ls'} ps{ls'} ms{ls'} s c := by
  simp [allCaseTele]

/-- Unified minor-premise return type for primary or auxiliary constructor `(s, c)`. -/
def allCaseType (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Expr ζ₁ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c + ι.allCtorNIhs s c) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => I.caseType η ls ps ms s₀ c
  | .inr a =>
    letI asig := ι.auxCtors a c
    Inductive.motiveResult
      ((((ms (.inr a)).wkN asig.ctorNfields).wkN asig.ctorNrecFields).wkN asig.nIhs)
      (fun i => E.allTargetIndex η ls (asig.caseParams ps) (.inr a) c asig.caseOrdinary i)
      (I.auxCtorTerm η ls (asig.caseParams ps) a c asig.caseOrdinary asig.caseRecursive)

@[simp] theorem allCaseType_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    E.allCaseType η ls ps ms (.inl s₀) c = (E.get η).block.caseType η ls ps ms s₀ c := rfl

@[simp] theorem allCaseType_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ms : ι.SortIdx → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E₁.allCaseType η ls ps ms s c).map pre.sigs =
      E₂.allCaseType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
        (fun t => (ms t).map pre.sigs) s c := by
  cases s with
  | inl s₀ =>
    simp only [allCaseType_inl]
    rw [Inductive.caseType_map, Env.get_map pre, Entry.block_map]
  | inr a =>
    simp only [allCaseType, Inductive.motiveResult_map, Expr.map_wkN, allTargetIndex_map,
      AuxCtorSig.caseParams_map, AuxCtorSig.caseOrdinary_map, AuxCtorSig.caseRecursive_map,
      Inductive.auxCtorTerm_map, Env.get_map pre, Entry.block_map]

@[simp] theorem allCaseType_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (ls' : Param ℓ → Level ℓ') :
    (E.allCaseType η ls ps ms s c){ls'} = E.allCaseType η ls{ls'} ps{ls'} ms{ls'} s c := by
  cases s with
  | inl s₀ => exact (E.get η).block.caseType_instL η ls ps ms ls' s₀ c
  | inr a =>
    simp only [allCaseType, Inductive.motiveResult_instL, Expr.wkN_instL]
    congr 1
    · funext i
      change (E.allTargetIndex η ls ((ι.auxCtors a c).caseParams ps) (.inr a) c
        (ι.auxCtors a c).caseOrdinary i){ls'} = _
      rw [allTargetIndex_instL]
      simp [InstLevel.inst_tuple]
    · rw [Inductive.auxCtorTerm_instL]
      simp [InstLevel.inst_tuple]

/-- Unified minor-premise function type for primary or auxiliary constructor `(s, c)`. -/
def allCaseFnType (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Expr ζ₁ ℓ n :=
  (E.allCaseTele η ls ps ms s c).pi (E.allCaseType η ls ps ms s c)

@[simp] theorem allCaseFnType_inl (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    E.allCaseFnType η ls ps ms (.inl s₀) c = (E.get η).block.caseFnType η ls ps ms s₀ c := rfl

@[simp] theorem allCaseFnType_map (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ms : ι.SortIdx → Expr ζ₁ ℓ n) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E₁.allCaseFnType η ls ps ms s c).map pre.sigs =
      E₂.allCaseFnType (η.map pre.sigs) ls (fun p => (ps p).map pre.sigs)
        (fun t => (ms t).map pre.sigs) s c :=
  (Ctx.map_pi pre.sigs _ _).trans
    (congrArg₂ Ctx.pi (E₁.allCaseType_map pre η ls ps ms s c)
      (E₁.allCaseTele_map pre η ls ps ms s c))

@[simp] theorem allCaseFnType_instL (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (ls' : Param ℓ → Level ℓ') :
    (E.allCaseFnType η ls ps ms s c){ls'} = E.allCaseFnType η ls{ls'} ps{ls'} ms{ls'} s c := by
  simp [allCaseFnType]

def primaryMotiveBinders (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) : Ctx ζ₁ ℓ ι.nparams (ι.nparams + ι.nsorts) :=
  Ctx.ofTypes fun s₀ => E.allMotiveType η ls Expr.var l (.inl s₀)

def auxMotiveBinders (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) : Ctx ζ₁ ℓ (ι.nparams + ι.nsorts) ι.motivesEnd :=
  Ctx.ofTypes fun a =>
    E.allMotiveType η ls (fun p => .var (p.castAdd ι.nsorts)) l (.inr a)

def primaryCaseBinders (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) :
    Ctx ζ₁ ℓ ι.motivesEnd (ι.motivesEnd + Fin.sum ι.nctors) :=
  Ctx.ofTypes fun tag =>
    let ⟨s₀, c⟩ := Fin.decodeSigma ι.nctors tag
    E.allCaseFnType η ls
      (fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested))
      (fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
           | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts)))
      (.inl s₀) c

def auxCaseBinders (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) :
    Ctx ζ₁ ℓ (ι.motivesEnd + Fin.sum ι.nctors) ι.casesEnd :=
  Ctx.ofTypes fun tag =>
    let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag
    E.allCaseFnType η ls
      (fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)))
      (fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
           | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors)))
      (.inr a) c

def allRecrTele (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    Ctx ζ₁ ℓ 0 (ι.recrEnd s) :=
  let ps : Fin ι.nparams → Expr ζ₁ ℓ ι.casesEnd :=
    fun param => .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let maj := (E.get η).block.sortType η s ls
    (fun param => (ps param).wkN (ι.allNindices s))
    fun index : Fin (ι.allNindices s) => .var ⟨ι.casesEnd + index.val, by omega⟩
  ((E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    E.primaryCaseBinders η ls ++
    E.auxCaseBinders η ls ++
    E.allIndexTele η ls s ps).snoc maj

end Env

namespace IndSig

def recrBody (ι : IndSig) (s : ι.SortIdx) :
    Expr ζ₁ ℓ (ι.recrEnd s) :=
  Inductive.motiveResult
    (.var (RecrBinder.motive s).resolve)
    (fun index => .var (RecrBinder.index index).resolve)
    (.var RecrBinder.major.resolve)

end IndSig

end Metalean
