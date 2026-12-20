module

public import SessionTheory.Nested.ConeTerms

/-!
# Closure of an allocation and its queued bodies
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {D : Hd → Prop} {P : Pl → Prop}

def EntryIn (D : Hd → Prop) (P : Pl → Prop) (e : AuxEntryAt Hd Pl) : Prop :=
  P e.key.containerOcc ∧ (∀ t ∈ e.key.abstractedParams, InCone D t) ∧
    ∀ c ∈ e.specializedCtorBodies, InCone D c

def ContainerIn (D : Hd → Prop) (P : Pl → Prop) (ci : ContainerAt Hd Pl) : Prop :=
  (∀ o ∈ ci.siblingOccs, P o) ∧ ∀ cs ∈ ci.siblingCtors, ∀ c ∈ cs, InCone D c

def StateIn (D : Hd → Prop) (P : Pl → Prop) (σ : RunState Hd Pl) : Prop :=
  (∀ e ∈ σ.1, EntryIn D P e) ∧ ∀ cs ∈ σ.2, ∀ c ∈ cs, InCone D c

theorem InCone.params {args ds : List (DExpr Hd)} {np cb : Nat}
    (h : ∀ t ∈ args, InCone D t)
    (ha : args.mapM (DExpr.abstractParam np cb 0) = some ds) :
    ∀ t ∈ ds, InCone D t := by
  induction args generalizing ds with
  | nil => simp at ha; subst ds; simp
  | cons a args ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ha
    obtain ⟨_, hx, _, hy, rfl⟩ := ha
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact (h _ List.mem_cons_self).abstractParam hx
    · exact ih (fun x mx => h x (List.mem_cons_of_mem _ mx)) hy t hm

theorem InCone.apps {args : List (DExpr Hd)} {e : DExpr Hd}
    (he : InCone D e) (h : ∀ t ∈ args, InCone D t) :
    InCone D (args.foldl .app e) := by
  induction args generalizing e with
  | nil => exact he
  | cons a args ih =>
    exact ih ⟨he, h _ List.mem_cons_self⟩ (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem InCone.privateApp {priv : Nat → Hd} {np cb i : Nat} {ls : List RawUniv}
    {tail : List (DExpr Hd)} (hp : D (priv i)) (ht : ∀ t ∈ tail, InCone D t) :
    InCone D (privApp priv np ls cb i tail) := by
  unfold privApp
  refine InCone.apps ?_ ?_
  · exact hp
  intro t hm
  rcases List.mem_append.mp hm with hb | ha
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb
    trivial
  · exact ht t ha

variable {ci : ContainerAt Hd Pl} {ls : List RawUniv} {ds : List (DExpr Hd)}

private theorem specialized {cs bs : List (DExpr Hd)}
    (hd : ∀ d ∈ ds, InCone D d) (hc : ∀ c ∈ cs, InCone D c)
    (h : List.Forall₂ (fun c b => ∃ peeled copied, c.peelPis ci.nparams = some peeled ∧
      peeled.copyLevels ci.levelParams ls = some copied ∧ b = copied.instTerms ds 0) cs bs) :
    ∀ b ∈ bs, InCone D b := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    intro b hm
    rcases List.mem_cons.mp hm with rfl | ht
    · obtain ⟨_, _, hp, hl, rfl⟩ := hb
      exact (((hc _ List.mem_cons_self).peel hp).copy hl).inst hd _
    · exact ih (fun c m => hc c (List.mem_cons_of_mem _ m)) b ht

theorem Delta.cone {σ τ : RunState Hd Pl} {i : Nat} (h : Delta ci ls ds σ i τ)
    (hc : ContainerIn D P ci) (hd : ∀ d ∈ ds, InCone D d) (hs : StateIn D P σ) :
    StateIn D P τ := by
  rcases h with ⟨rfl, _⟩ | ⟨es, ⟨ho, hl, he, hj⟩, _, rfl⟩
  · exact hs
  have added : ∀ e ∈ es, EntryIn D P e := by
    intro e hm
    obtain ⟨j, hje, rfl⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨hk, hb⟩ := hj ⟨j, by omega⟩
    unfold EntryIn
    rw [hk]
    exact ⟨hc.1 _ (List.getElem_mem _), hd, specialized hd (hc.2 _ (List.getElem_mem _)) hb⟩
  constructor
  · intro e hm
    exact (List.mem_append.mp hm).elim (hs.1 e) (added e)
  · intro cs hm
    rcases List.mem_append.mp hm with hq | ha
    · exact hs.2 cs hq
    · obtain ⟨e, hm', rfl⟩ := List.mem_map.mp ha
      exact (added e hm').2.2

end Leap.SessionTheory.Nested
