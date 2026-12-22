module

public import SessionTheory.Nested.RenameTree

/-!
# Transport of complete nested keys and sibling vectors
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} (f : Hd → Hd) (p : Pl → Pl)

def Key.rename (k : Key Hd Pl) : Key Hd Pl :=
  ⟨p k.occ, k.sort, k.levels, k.params.map (Tree.rename f)⟩

def Entry.rename (e : Entry Hd Pl) : Entry Hd Pl :=
  ⟨e.key.rename f p, e.bodies.map (Tree.rename f)⟩

def Container.rename (ci : Container Hd Pl) : Container Hd Pl :=
  ⟨p ci.occ, ci.sortIdx, ci.nsorts, ci.nlevels, ci.nparams, ci.siblingOccs.map p,
    ci.levelParams, ci.siblingCtors.map (List.map (Tree.rename f))⟩

def renameState (σ : State Hd Pl) : State Hd Pl :=
  (σ.1.map (Entry.rename f p), σ.2.map (List.map (Tree.rename f)))

def Key.Within (D : Hd → Prop) (P : Pl → Prop) (k : Key Hd Pl) : Prop :=
  P k.occ ∧ ∀ t ∈ k.params, t.Within D

def Reflects {α : Type} (D : α → Prop) (f : α → α) : Prop :=
  ∀ x y, D x → D y → f x = f y → x = y

private theorem Reflects.inverse {α : Type} {D : α → Prop} {r : α → α}
    (h : Reflects D r) : ∃ g : α → α, ∀ x, D x → g (r x) = x := by
  classical
  refine ⟨fun y => if hx : ∃ x, D x ∧ r x = y then hx.choose else y, fun x dx => ?_⟩
  have hx : ∃ z, D z ∧ r z = r x := ⟨x, dx, rfl⟩
  simp only [dite_eq_left hx]
  exact h _ _ hx.choose_spec.1 dx hx.choose_spec.2

variable {f p} {D : Hd → Prop} {P : Pl → Prop}

private theorem undo_params {g : Hd → Hd} (inv : ∀ x, D x → g (f x) = x)
    {xs : List (Tree Hd)} (h : ∀ t ∈ xs, t.Within D) :
    (xs.map (Tree.rename f)).map (Tree.rename g) = xs := by
  rw [List.map_map]
  exact (List.map_congr_left (f := Tree.rename g ∘ Tree.rename f) (g := id)
    (fun x hx => Tree.undo f inv (h x hx))).trans (List.map_id _)

theorem Key.rename_eq {k l : Key Hd Pl} (hf : Reflects D f) (hp : Reflects P p)
    (hk : k.Within D P) (hl : l.Within D P) :
    k.rename f p = l.rename f p ↔ k = l := by
  refine ⟨fun eq => ?_, fun h => h ▸ rfl⟩
  obtain ⟨g, inv⟩ := hf.inverse
  obtain ⟨ho, hs, hu, ht⟩ := Key.mk.inj eq
  have e := congrArg (List.map (Tree.rename g)) ht
  rw [undo_params inv hk.2, undo_params inv hl.2] at e
  have o := hp _ _ hk.1 hl.1 ho
  cases k; cases l
  exact Key.mk.injEq .. |>.mpr ⟨o, hs, hu, e⟩

variable (f p)

theorem Key.rename_specialize (us : List Lean.Name) (ls : List RawUniv) (ds : List (Tree Hd))
    (k : Key Hd Pl) :
    (k.rename f p).specialize us ls (ds.map (Tree.rename f)) =
      (k.specialize us ls ds).map (rename f p) := by
  simp only [specialize, rename, Tree.rename_mapM f (fun e => Tree.rename_copyLevels f e us ls),
    bind, pure, Option.map_bind, Option.bind_map, Option.map_some, List.map_map,
    Function.comp_def, Tree.rename_instTerms]

theorem rename_specializeBody (ci : Container Hd Pl) (ls : List RawUniv)
    (ds : List (Tree Hd)) (c : Tree Hd) :
    specializeBody (ci.rename f p) ls (ds.map (Tree.rename f)) (c.rename f) =
      (specializeBody ci ls ds c).map (Tree.rename f) := by
  simp only [specializeBody, Container.rename, Tree.rename_peelPis, Tree.rename_copyLevels,
    bind, pure, Option.map_bind, Option.bind_map, Option.map_some, Function.comp_def, Tree.rename_instTerms]

theorem Siblings.rename {ls : List RawUniv} {ci : Container Hd Pl}
    {ds : List (Tree Hd)} {es : List (Entry Hd Pl)} (h : Siblings ls ci ds es) :
    Siblings ls (ci.rename f p) (ds.map (Tree.rename f)) (es.map (Entry.rename f p)) := by
  obtain ⟨ho, hc, he, hj⟩ := h
  refine ⟨(List.length_map ..).trans ho, (List.length_map ..).trans hc,
    (List.length_map ..).trans he, fun j => ?_⟩
  obtain ⟨hk, hb⟩ := hj j
  constructor
  · simp only [Container.rename, List.getElem_map, Entry.rename, hk, Key.rename]
  · have eq := Tree.rename_mapM f (rename_specializeBody f p ci ls ds)
      (ci.siblingCtors[j.val]'(by rw [hc]; exact j.isLt))
    rw [hb] at eq
    simpa only [Container.rename, Entry.rename, List.getElem_map, Option.map_some] using eq

theorem rename_privateApp {privAt : Nat → Hd} (fixed : ∀ i, f (privAt i) = privAt i)
    (np : Nat) (lsB : List RawUniv) (cb i : Nat) (tail : List (Tree Hd)) :
    (privateApp privAt np lsB cb i tail).rename f =
      privateApp privAt np lsB cb i (tail.map (Tree.rename f)) := by
  simp [privateApp, Tree.rename_fold, List.map_ofFn, Function.comp_def, Tree.rename, fixed]

end Leap.SessionTheory.Nested
