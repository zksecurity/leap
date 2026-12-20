module

public import SessionTheory.Nested.Tree

/-!
# Positions and specialization of annotated container copies
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

structure Key (Hd Pl : Type) where
  occ : Pl
  sort : Nat
  levels : List RawUniv
  params : List (Tree Hd)
deriving DecidableEq

structure Entry (Hd Pl : Type) where
  key : Key Hd Pl
  bodies : List (Tree Hd)

structure Container (Hd Pl : Type) where
  occ : Pl
  sortIdx : Nat
  nsorts : Nat
  nlevels : Nat
  nparams : Nat
  siblingOccs : List Pl
  levelParams : List Lean.Name
  siblingCtors : List (List (Tree Hd))

variable {Hd Pl : Type}

def Key.erase (k : Key Hd Pl) : AuxKeyAt Hd Pl :=
  ⟨k.occ, k.sort, k.levels, k.params.map Tree.erase⟩

def Entry.erase (e : Entry Hd Pl) : AuxEntryAt Hd Pl :=
  ⟨e.key.erase, e.bodies.map Tree.erase⟩

def Container.erase (ci : Container Hd Pl) : ContainerAt Hd Pl :=
  ⟨ci.occ, ci.sortIdx, ci.nsorts, ci.nlevels, ci.nparams, ci.siblingOccs, ci.levelParams,
    ci.siblingCtors.map (List.map Tree.erase)⟩

/-- Abstract only the parameter prefix. Constructor locals are permitted in the index tail. -/
theorem erase_params {np cb count : Nat} {args ds : List (Tree Hd)}
    (h : (args.take count).mapM (Tree.abstractParam np cb 0) = some ds) :
    ((args.map Tree.erase).take count).mapM (DExpr.abstractParam np cb 0) =
      some (ds.map Tree.erase) := by
  rw [← List.map_take]
  generalize args.take count = xs at *
  induction xs generalizing ds with
  | nil => simp at h; subst ds; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, rest, hr, rfl⟩ := h
    simp [← Tree.erase_abstractParam, hd, ih hr]

/-- Specializing a template preserves the occurrence and sibling sort. -/
def Key.specialize (us : List Lean.Name) (ls : List RawUniv) (ds : List (Tree Hd))
    (t : Key Hd Pl) : Option (Key Hd Pl) := do
  let levels ← t.levels.mapM fun l => (univCopy us ls l).map Prod.fst
  let params ← t.params.mapM (Tree.copyLevels us ls)
  return ⟨t.occ, t.sort, levels, params.map (Tree.instTerms ds 0)⟩

theorem Key.specialize_erase {us : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)}
    {t out : Key Hd Pl} (h : t.specialize us ls ds = some out) :
    ∃ levels params,
      t.erase.rawLevels.mapM (fun l => (univCopy us ls l).map Prod.fst) = some levels ∧
      t.erase.abstractedParams.mapM (DExpr.copyLevels us ls) = some params ∧
      out.erase = ⟨t.occ, t.sort, levels, params.map (DExpr.instTerms (ds.map Tree.erase) 0)⟩ := by
  simp only [specialize, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨levels, hl, params, hp, rfl⟩ := h
  refine ⟨levels, params.map Tree.erase, hl, ?_, ?_⟩
  · change (t.params.map Tree.erase).mapM _ = _
    generalize t.params = xs at *
    induction xs generalizing params with
    | nil => simp at hp; subst params; rfl
    | cons x xs ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      obtain ⟨y, hy, ys, hys, rfl⟩ := hp
      simp [← Tree.erase_copyLevels, hy, ih ys hys]
  · simp [erase, List.map_map, Function.comp_def, Tree.erase_instTerms]

def specializeBody (ci : Container Hd Pl) (ls : List RawUniv) (ds : List (Tree Hd))
    (ctor : Tree Hd) : Option (Tree Hd) := do
  let peeled ← ctor.peelPis ci.nparams
  let copied ← peeled.copyLevels ci.levelParams ls
  return copied.instTerms ds 0

/-- The order of both the sibling vector and each list of constructors is fixed. -/
def Siblings (ls : List RawUniv) (ci : Container Hd Pl) (ds : List (Tree Hd))
    (entries : List (Entry Hd Pl)) : Prop :=
  ∃ (ho : ci.siblingOccs.length = ci.nsorts) (hc : ci.siblingCtors.length = ci.nsorts)
    (he : entries.length = ci.nsorts), ∀ j : Fin ci.nsorts,
    let ent := entries[j.val]'(by omega)
    ent.key = ⟨ci.siblingOccs[j.val]'(by omega), j.val, ls, ds⟩ ∧
      (ci.siblingCtors[j.val]'(by omega)).mapM (specializeBody ci ls ds) = some ent.bodies

private theorem erase_bodies {ls : List RawUniv} {ci : Container Hd Pl}
    {ds ctors bodies : List (Tree Hd)}
    (h : ctors.mapM (specializeBody ci ls ds) = some bodies) :
    List.Forall₂ (fun ctor body => ∃ peeled copied, DExpr.peelPis ci.nparams ctor = some peeled ∧
      DExpr.copyLevels ci.levelParams ls peeled = some copied ∧
      body = DExpr.instTerms (ds.map Tree.erase) 0 copied)
      (ctors.map Tree.erase) (bodies.map Tree.erase) := by
  induction ctors generalizing bodies with
  | nil => simp at h; subst bodies; exact .nil
  | cons c cs ih =>
    simp only [List.mapM_cons, specializeBody, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨_, ⟨p, hp, t, ht, rfl⟩, bs, hbs, rfl⟩ := h
    refine .cons ⟨p.erase, t.erase, Tree.erase_peelPis hp, ?_, Tree.erase_instTerms ..⟩ (ih hbs)
    rw [← Tree.erase_copyLevels, ht]; rfl

theorem Siblings.erase {ls : List RawUniv} {ci : Container Hd Pl} {ds : List (Tree Hd)}
    {entries : List (Entry Hd Pl)} (h : Siblings ls ci ds entries) :
    SiblingsAt ls ci.erase (ds.map Tree.erase) (entries.map Entry.erase) := by
  obtain ⟨ho, hc, he, hj⟩ := h
  refine ⟨ho, (List.length_map ..).trans hc, (List.length_map ..).trans he, fun j => ?_⟩
  obtain ⟨hk, hb⟩ := hj j
  simp only [Container.erase, List.getElem_map, Entry.erase, hk]
  exact ⟨rfl, erase_bodies hb⟩

theorem Siblings.unique {ls : List RawUniv} {ci : Container Hd Pl} {ds : List (Tree Hd)}
    {xs ys : List (Entry Hd Pl)} (hx : Siblings ls ci ds xs) (hy : Siblings ls ci ds ys) :
    xs = ys := by
  obtain ⟨_, _, lx, fx⟩ := hx
  obtain ⟨_, _, ly, fy⟩ := hy
  apply List.ext_getElem (lx.trans ly.symm)
  intro j hj _
  obtain ⟨kx, bx⟩ := fx ⟨j, by omega⟩
  obtain ⟨ky, by'⟩ := fy ⟨j, by omega⟩
  have hk := kx.trans ky.symm
  have hb := Option.some.inj (bx.symm.trans by')
  exact congrArg₂ Entry.mk hk hb

end Leap.SessionTheory.Nested
