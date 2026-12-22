module

public import SessionTheory.Nested.RenameSelect

/-!
# Renaming a finite discovery run

Read agreement ranges over the seeds and the specialized bodies added by
this run. Domain restrictions on keys refer only to the final registry.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {f : Hd → Hd} {p : Pl → Pl} {D : Hd → Prop} {P : Pl → Prop}
    {cat dest : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv}
    (hf : Reflects D f) (hp : Reflects P p) (prim : ∀ h ∈ primary, D h)
    (priv : ∀ i, D (privAt i)) (fixed : ∀ i, f (privAt i) = privAt i)
    (self : ∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)

include hf hp prim priv fixed self

theorem Body.rename {cb e σ out τ} (h : Body cat primary privAt np lsB cb e σ out τ)
    (read : Readable f p D cat dest e) (keys : Covered D P τ.1) :
    Body dest (primary.map f) privAt np lsB cb (e.rename f) (renameState f p σ)
      (out.rename f) (renameState f p τ) := by
  induction h with
  | @hit cb _ _ _ _ args ci ds _ _ _ hh ha sel =>
    rw [rename_privateApp f fixed, List.map_drop]
    refine .hit (ci := ci.rename f p) (hh.rename hf prim priv fixed read) ?_
      (sel.rename hf hp keys (self _ _ hh.2.1))
    change ((args.map (Tree.rename f)).take ci.nparams).mapM _ = _
    rw [← List.map_take, Tree.rename_mapM f (fun e => Tree.rename_abstractParam f e np cb 0), ha]
    rfl
  | app miss _ ha ihf iha =>
    refine .app ?_ (ihf (fun x hx => read x (.inl hx)) (keys.before ha.extendsState))
      (iha (fun x hx => read x (.inr hx)) keys)
    rintro ⟨_, _, _, _, hh⟩
    obtain ⟨x, xs, c, hc⟩ := hh.reflect hf prim priv fixed read
    exact miss ⟨x, _, xs, c, hc⟩
  | pi _ hb iht ihb =>
    exact .pi (iht (fun x hx => read x (.inl hx)) (keys.before hb.extendsState))
      (ihb (fun x hx => read x (.inr hx)) keys)
  | lam _ hb iht ihb =>
    exact .lam (iht (fun x hx => read x (.inl hx)) (keys.before hb.extendsState))
      (ihb (fun x hx => read x (.inr hx)) keys)
  | letE _ hv hb iht ihv ihb =>
    have kv := keys.before hb.extendsState
    exact .letE (iht (fun x hx => read x (.inl hx)) (kv.before hv.extendsState))
      (ihv (fun x hx => read x (.inr (.inl hx))) kv)
      (ihb (fun x hx => read x (.inr (.inr hx))) keys)
  | proj _ ih => exact .proj (ih read keys)
  | mdata _ ih => exact .mdata (ih read keys)
  | @leaf _ e _ hl => cases e <;> first | contradiction | exact .leaf trivial

theorem Ctors.rename {cs σ outs τ} (h : Ctors cat primary privAt np lsB cs σ outs τ)
    (read : ∀ c ∈ cs, Readable f p D cat dest c) (keys : Covered D P τ.1) :
    Ctors dest (primary.map f) privAt np lsB (cs.map (Tree.rename f)) (renameState f p σ)
      (outs.map (Tree.rename f)) (renameState f p τ) := by
  induction h with
  | nil => exact .nil
  | cons hb hc ih =>
    exact .cons (hb.rename hf hp prim priv fixed self (read _ List.mem_cons_self)
      (keys.before hc.delta.1)) (ih (fun c hm => read c (List.mem_cons_of_mem _ hm)) keys)

theorem Queue.rename {reg q outs regF} (h : Queue cat primary privAt np lsB reg q outs regF)
    (read : ∀ cs ∈ q, ∀ c ∈ cs, Readable f p D cat dest c)
    (new : ∀ e ∈ regF.drop reg.length, ∀ c ∈ e.bodies, Readable f p D cat dest c)
    (keys : Covered D P regF) :
    Queue dest (primary.map f) privAt np lsB (reg.map (Entry.rename f p))
      (q.map (List.map (Tree.rename f))) (outs.map (List.map (Tree.rename f)))
      (regF.map (Entry.rename f p)) := by
  induction h with
  | done => exact .done
  | step hc hq ih =>
    obtain ⟨⟨added, he, hrest⟩, _⟩ := hc.delta
    dsimp only at he hrest
    obtain ⟨more, hf', _⟩ := hq.align
    have covered : ∀ e ∈ added ++ more, ∀ c ∈ e.bodies, Readable f p D cat dest c := by
      simpa [hf', he] using new
    rw [hf'] at keys
    refine .step (hc.rename hf hp prim priv fixed self (read _ List.mem_cons_self)
      (fun e hm => keys e (List.mem_append_left more hm))) (ih ?_ ?_ (hf'.symm ▸ keys))
    · rw [hrest]
      intro cs hm
      rcases List.mem_append.mp hm with hs | hn
      · exact read cs (List.mem_cons_of_mem _ hs)
      · obtain ⟨e, hm', rfl⟩ := List.mem_map.mp hn
        exact covered e (List.mem_append_left _ hm')
    · rw [hf', List.drop_left]
      exact fun e hm => covered e (List.mem_append_right _ hm)

end Leap.SessionTheory.Nested
