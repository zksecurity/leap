module

public import SessionTheory.Nested.Positions

/-!
# Renaming annotated trees

Head renaming leaves binder labels, metadata, raw universes and bound indices
untouched. Only constants and projection owners need an inverse on the input.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

namespace Tree
variable {Hd : Type} (f : Hd → Hd)

def rename : Tree Hd → Tree Hd
  | .bound i => .bound i
  | .sort u => .sort u
  | .const h ls => .const (f h) ls
  | .app t a => .app (rename t) (rename a)
  | .lam n bi t b => .lam n bi (rename t) (rename b)
  | .pi n bi t b => .pi n bi (rename t) (rename b)
  | .letE n nd t v b => .letE n nd (rename t) (rename v) (rename b)
  | .proj o i s => .proj (f o) i (rename s)
  | .mdata md e => .mdata md (rename e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit s => .byteArrayLit s

def Within (D : Hd → Prop) : Tree Hd → Prop
  | .const h _ => D h
  | .app t b | .lam _ _ t b | .pi _ _ t b => Within D t ∧ Within D b
  | .letE _ _ t v b => Within D t ∧ Within D v ∧ Within D b
  | .proj o _ s => D o ∧ Within D s
  | .mdata _ s => Within D s
  | _ => True

theorem undo {D : Hd → Prop} {g : Hd → Hd} (inv : ∀ x, D x → g (f x) = x)
    {e : Tree Hd} (he : e.Within D) : (e.rename f).rename g = e := by
  induction e <;> simp only [rename, Within] at *
  case const => rw [inv _ he]
  case app ih ih' | lam ih ih' | pi ih ih' => rw [ih he.1, ih' he.2]
  case letE ih ih' ih'' => rw [ih he.1, ih' he.2.1, ih'' he.2.2]
  case proj ih => rw [inv _ he.1, ih he.2]
  case mdata ih => rw [ih he]

theorem rename_lift (e : Tree Hd) (amount cutoff : Nat) :
    (e.lift amount cutoff).rename f = (e.rename f).lift amount cutoff := by
  induction e generalizing cutoff <;> simp only [rename, lift, *]

theorem rename_instTerms (e : Tree Hd) (ds : List (Tree Hd)) (depth : Nat) :
    (e.instTerms ds depth).rename f = (e.rename f).instTerms (ds.map (rename f)) depth := by
  induction e generalizing depth <;> simp only [rename, instTerms, *]
  simp only [List.length_map]
  split
  · rfl
  split <;> simp only [rename, rename_lift, List.getElem_map]

theorem rename_abstractParam (e : Tree Hd) (np cb d : Nat) :
    (e.rename f).abstractParam np cb d = (e.abstractParam np cb d).map (rename f) := by
  induction e generalizing d <;>
    simp only [rename, abstractParam, Option.map_some, bind, *,
      Option.map_bind, Option.bind_map, Option.map_map, Function.comp_def]
  split_ifs <;> rfl

theorem rename_copyLevels (e : Tree Hd) (ps : List Lean.Name) (ls : List RawUniv) :
    (e.rename f).copyLevels ps ls = (e.copyLevels ps ls).map (rename f) := by
  induction e <;> simp only [rename, copyLevels, Option.map_some, bind, *,
      Option.map_bind, Option.bind_map, Option.map_map, Function.comp_def]

theorem rename_peelPis (e : Tree Hd) (k : Nat) :
    (e.rename f).peelPis k = (e.peelPis k).map (rename f) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => cases e <;> simp only [peelPis, rename, ih, Option.map_none]

theorem rename_spine (e : Tree Hd) :
    (e.rename f).spine = (e.spine.1.rename f, e.spine.2.map (rename f)) := by
  induction e <;> simp only [spine, rename, *, List.map_append, List.map_cons, List.map_nil]

theorem rename_fold (xs : List (Tree Hd)) (e : Tree Hd) :
    (xs.foldl .app e).rename f = (xs.map (rename f)).foldl .app (e.rename f) := by
  induction xs generalizing e with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem rename_mapM {g g' : Tree Hd → Option (Tree Hd)}
    (comm : ∀ e, g' (e.rename f) = (g e).map (rename f)) (xs : List (Tree Hd)) :
    (xs.map (rename f)).mapM g' = (xs.mapM g).map (List.map (rename f)) := by
  induction xs <;> simp only [List.map_nil, List.map_cons, List.mapM_nil, List.mapM_cons,
    *, bind, pure, Option.map_bind, Option.bind_map, Option.map_some, Function.comp_def]

end Tree
end Leap.SessionTheory.Nested
