module

public import SessionTheory.Nested.ConeGroup

/-!
# Closure along the projected discovery run

A hit uses the catalogue only at the retained head of the spine. Allocation
closes the newly specialized work before the queue consumes it.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {D : Hd → Prop} {P : Pl → Prop}
    {cat : Hd → Option (ContainerAt Hd Pl)} {heads : List Hd} {privAt : Nat → Hd}
    {lit : LiteralKind → Hd → Prop} {np : Nat} {lsB : List RawUniv}
    (catalogue : ∀ x ci, cat x = some ci → D x → ContainerIn D P ci)
    (priv : ∀ i, D (privAt i))

include catalogue priv

theorem Positive.cone {cb e σ out τ} (h : Positive cat heads privAt lit np lsB cb e σ out τ)
    (he : InCone D e) (hs : StateIn D P σ) : InCone D out ∧ StateIn D P τ := by
  induction h with
  | hit hh ha delta _ =>
    have sp := he.spine
    rw [hh.1] at sp
    refine ⟨InCone.privateApp (priv _) (fun t ht => sp.2 t (List.mem_of_mem_drop ht)),
      delta.cone (catalogue _ _ hh.2.1 sp.1) ?_ hs⟩
    exact InCone.params (fun t ht => sp.2 t (List.mem_of_mem_take ht)) ha
  | app _ _ ih ih' | pi _ _ ih ih' | lam _ _ ih ih' =>
    obtain ⟨hx, ht⟩ := ih he.1 hs
    obtain ⟨hy, hu⟩ := ih' he.2 ht
    exact ⟨⟨hx, hy⟩, hu⟩
  | letE _ _ _ ih ih' ih'' =>
    obtain ⟨hx, ht⟩ := ih he.1 hs
    obtain ⟨hy, hu⟩ := ih' he.2.1 ht
    obtain ⟨hz, hw⟩ := ih'' he.2.2 hu
    exact ⟨⟨hx, hy, hz⟩, hw⟩
  | proj _ ih =>
    obtain ⟨hx, ht⟩ := ih he.2 hs
    exact ⟨⟨he.1, hx⟩, ht⟩
  | leaf => exact ⟨he, hs⟩

theorem PositiveCtors.cone {cs σ outs τ}
    (h : PositiveCtors cat heads privAt lit np lsB cs σ outs τ)
    (hc : ∀ c ∈ cs, InCone D c) (hs : StateIn D P σ) :
    (∀ c ∈ outs, InCone D c) ∧ StateIn D P τ := by
  induction h with
  | nil => exact ⟨by simp, hs⟩
  | cons hb _ ih =>
    obtain ⟨ho, ht⟩ := hb.cone catalogue priv (hc _ List.mem_cons_self) hs
    obtain ⟨hos, hu⟩ := ih (fun c hm => hc c (List.mem_cons_of_mem _ hm)) ht
    exact ⟨by simp only [List.forall_mem_cons]; exact ⟨ho, hos⟩, hu⟩

theorem PositiveQueue.cone {reg q outs regF}
    (h : PositiveQueue cat heads privAt lit np lsB reg q outs regF)
    (hr : ∀ e ∈ reg, EntryIn D P e) (hq : ∀ cs ∈ q, ∀ c ∈ cs, InCone D c) :
    (∀ cs ∈ outs, ∀ c ∈ cs, InCone D c) ∧ ∀ e ∈ regF, EntryIn D P e := by
  induction h with
  | done => exact ⟨by simp, hr⟩
  | step hc _ ih =>
    obtain ⟨ho, hr', hq'⟩ := hc.cone catalogue priv (hq _ List.mem_cons_self)
      ⟨hr, fun cs hm => hq cs (List.mem_cons_of_mem _ hm)⟩
    obtain ⟨hos, hf⟩ := ih hr' hq'
    exact ⟨by simp only [List.forall_mem_cons]; exact ⟨ho, hos⟩, hf⟩

end Leap.SessionTheory.Nested
