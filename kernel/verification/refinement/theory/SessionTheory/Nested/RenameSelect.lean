module

public import SessionTheory.Nested.RenameGuard

/-!
# Transport of hits, misses and allocations

A successful selection locates its key in the post-state, even when it
allocated several siblings. The final registry therefore bounds every key
comparison along the run.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested

variable {Hd Pl : Type} {f : Hd → Hd} {p : Pl → Pl} {D : Hd → Prop} {P : Pl → Prop}
    {cat dest : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {reg : List (Entry Hd Pl)} {e : Tree Hd}

theorem Hit.rename {hd ls args ci} (h : Hit cat primary privAt reg e hd ls args ci)
    (hf : Reflects D f) (prim : ∀ h ∈ primary, D h)
    (priv : ∀ i, D (privAt i)) (fixed : ∀ i, f (privAt i) = privAt i)
    (read : Readable f p D cat dest e) :
    Hit dest (primary.map f) privAt (reg.map (Entry.rename f p)) (e.rename f)
      (f hd) ls (args.map (Tree.rename f)) (ci.rename f p) := by
  obtain ⟨hs, hc, hl, hn, ho⟩ := h
  refine ⟨by rw [Tree.rename_spine, hs]; rfl, ?_, hl, by rw [List.length_map]; exact hn, ?_⟩
  · rw [(read _ (Tree.spine_const hs).2).2, hc]; rfl
  · exact (rename_guard (reg := reg) hf prim priv fixed read (congrArg Prod.snd hs) ci.nparams).mpr ho

theorem Hit.reflect {hd ls args ci}
    (h : Hit dest (primary.map f) privAt (reg.map (Entry.rename f p)) (e.rename f) hd ls args ci)
    (hf : Reflects D f) (prim : ∀ h ∈ primary, D h)
    (priv : ∀ i, D (privAt i)) (fixed : ∀ i, f (privAt i) = privAt i)
    (read : Readable f p D cat dest e) :
    ∃ x xs c, Hit cat primary privAt reg e x ls xs c := by
  obtain ⟨hs, hc, hl, hn, ho⟩ := h
  obtain ⟨x, xs, sp, rfl, rfl⟩ := Tree.rename_const_spine hs
  rw [(read _ (Tree.spine_const sp).2).2] at hc
  obtain ⟨c, hcat, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [List.length_map] at hn
  exact ⟨x, xs, c, sp, hcat, hl, hn,
    (rename_guard (reg := reg) hf prim priv fixed read (congrArg Prod.snd sp) c.nparams).mp ho⟩

def Covered (D : Hd → Prop) (P : Pl → Prop) (reg : List (Entry Hd Pl)) : Prop :=
  ∀ e ∈ reg, e.key.Within D P

theorem Covered.before {σ τ : State Hd Pl} (h : Covered D P τ.1) (he : Extends σ τ) :
    Covered D P σ.1 := by
  obtain ⟨a, ha, _⟩ := he
  rw [ha] at h
  exact fun e hm => h e (List.mem_append_left a hm)

theorem Select.rename {ls} {ci : Container Hd Pl} {ds σ i τ} (h : Select ls ci ds σ i τ)
    (hf : Reflects D f) (hp : Reflects P p) (keys : Covered D P τ.1)
    (self : ci.siblingOccs[ci.sortIdx]? = some ci.occ) :
    Select ls (ci.rename f p) (ds.map (Tree.rename f))
      (renameState f p σ) i (renameState f p τ) := by
  obtain ⟨hi, hi'⟩ := h.position self
  have scope := keys _ (List.getElem_mem hi)
  rw [hi'] at scope
  cases h with
  | existing a _ =>
    refine .existing ⟨a.val, by simp [renameState]⟩ ?_
    change ((σ.1.map (Entry.rename f p))[a.val]'(by simp)).key = _
    simp only [List.getElem_map, Entry.rename, hi', Key.rename, Container.rename]
  | @allocate es miss hs lt =>
    have fresh : ∀ e ∈ (renameState f p σ).1, e.key ≠
        ⟨p ci.occ, ci.sortIdx, ls, ds.map (Tree.rename f)⟩ := by
      intro e he eq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact miss x hx ((Key.rename_eq hf hp (keys x (List.mem_append_left es hx)) scope).mp eq)
    have sel := Select.allocate (σ := renameState f p σ) (ci := ci.rename f p)
      fresh (hs.rename f p) (by simpa [Container.rename] using lt)
    simpa [renameState, List.map_map, Function.comp_def, Entry.rename, Container.rename] using sel

end Leap.SessionTheory.Nested
