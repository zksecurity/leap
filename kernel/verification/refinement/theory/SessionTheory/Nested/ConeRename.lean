module

public import SessionTheory.Nested.ConeRun

/-!
# Renaming from closure of the source catalogue and seeds

Erasure suffices for the domain checks. Catalogue reads themselves must
still agree on annotated containers, including the absent lookups.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {D : Hd → Prop} {P : Pl → Prop}
    {cat dest : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv} {reg regF : List (Entry Hd Pl)}
    {q outs : List (List (Tree Hd))}

theorem Entry.erase_cone (e : Entry Hd Pl) :
    EntryIn D P e.erase ↔ e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D := by
  simp only [EntryIn, erase, Key.erase, Key.Within, List.forall_mem_map, Tree.erase_cone,
    and_assoc]

theorem Container.erase_cone (ci : Container Hd Pl) :
    ContainerIn D P ci.erase ↔
      (∀ o ∈ ci.siblingOccs, P o) ∧ ∀ cs ∈ ci.siblingCtors, ∀ c ∈ cs, c.Within D := by
  simp only [ContainerIn, erase, List.forall_mem_map, Tree.erase_cone]

variable (catalogue : ∀ x ci, cat x = some ci → D x → ContainerIn D P ci.erase)
    (priv : ∀ i, D (privAt i)) (coh : Coherent cat)
    (hr : ∀ e ∈ reg, e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D)
    (hq : ∀ cs ∈ q, ∀ c ∈ cs, c.Within D)

include catalogue priv coh hr hq

theorem Queue.cone (h : Queue cat primary privAt np lsB reg q outs regF) :
    (∀ cs ∈ outs, ∀ c ∈ cs, c.Within D) ∧
    ∀ e ∈ regF, e.key.Within D P ∧ ∀ c ∈ e.bodies, c.Within D := by
  have hc : ∀ x ci, eraseCatalogue cat x = some ci → D x → ContainerIn D P ci := by
    intro x ci he hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
    exact catalogue x a ha hx
  have run := (h.project (fun _ _ => False) coh).cone hc priv
  simp only [List.forall_mem_map, Tree.erase_cone, Entry.erase_cone] at run
  exact run hr hq

theorem Queue.rename_of_cone {f : Hd → Hd} {p : Pl → Pl}
    (h : Queue cat primary privAt np lsB reg q outs regF)
    (hf : Reflects D f) (hp : Reflects P p) (prim : ∀ x ∈ primary, D x)
    (fixed : ∀ i, f (privAt i) = privAt i)
    (lookup : ∀ x, D x → dest (f x) = (cat x).map (Container.rename f p)) :
    Queue dest (primary.map f) privAt np lsB (reg.map (Entry.rename f p))
      (q.map (List.map (Tree.rename f))) (outs.map (List.map (Tree.rename f)))
      (regF.map (Entry.rename f p)) := by
  have final := (h.cone catalogue priv coh hr hq).2
  have read (c : Tree Hd) (hc : c.Within D) : Readable f p D cat dest c :=
    fun x hx => ⟨hc.read hx, lookup x (hc.read hx)⟩
  exact h.rename hf hp prim priv fixed coh.1
    (fun cs hs c hc => read c (hq cs hs c hc))
    (fun e he c hc => read c ((final e (List.mem_of_mem_drop he)).2 c hc))
    (fun e he => (final e he).1)

end Leap.SessionTheory.Nested
