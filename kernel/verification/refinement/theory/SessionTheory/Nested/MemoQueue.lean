module

public import SessionTheory.Nested.MemoRun

/-!
# Replay of the completed work list

A second pass over the original queue and the recorded append processes
each list once. It needs no new queue items from the replacement calls.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv}

section
variable (cat : Catalogue Hd Pl) (primary : List Hd) (privAt : Nat → Hd)
    (np : Nat) (lsB : List RawUniv) (test : Tree Hd) (r : List (Entry Hd Pl))

inductive TestedCtors : List (Tree Hd) → State Hd Pl → Prop where
  | head {c cs σ} : Tested cat primary privAt np lsB test r 0 c σ → TestedCtors (c :: cs) σ
  | tail {c cs σ out τ} : Body cat primary privAt np lsB 0 c σ out τ →
      TestedCtors cs τ → TestedCtors (c :: cs) σ

inductive TestedQueue : List (Entry Hd Pl) → List (List (Tree Hd)) → Prop where
  | head {reg cs q} : TestedCtors cat primary privAt np lsB test r cs (reg, q) →
      TestedQueue reg (cs :: q)
  | tail {reg cs q outs reg' q'} : Ctors cat primary privAt np lsB cs (reg, q) outs (reg', q') →
      TestedQueue reg' q' → TestedQueue reg (cs :: q)
end

theorem Ctors.replay {cs outs σ τ} {υ : State Hd Pl}
    (h : Ctors cat primary privAt np lsB cs σ outs τ)
    (self : ∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (later : τ.1 <+: υ.1)
    (stable : ∀ t r, TestedCtors cat primary privAt np lsB t r cs σ →
      r <+: τ.1 → Miss cat primary privAt υ.1 t) :
    Ctors cat primary privAt np lsB cs υ outs υ := by
  induction h with
  | nil => exact .nil
  | cons hb hc ih =>
    have le := hc.delta.1.initial
    exact .cons (hb.replay self (le.trans later) (fun _ _ h lt => stable _ _ (.head h) (lt.trans le)))
      (ih later (fun _ _ h => stable _ _ (.tail hb h)))

theorem Queue.replay {reg q outs regF reg'} (h : Queue cat primary privAt np lsB reg q outs regF)
    (self : ∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (later : regF <+: reg')
    (stable : ∀ t r, TestedQueue cat primary privAt np lsB t r reg q →
      r <+: regF → Miss cat primary privAt reg' t) :
    Queue cat primary privAt np lsB reg' (q ++ (regF.drop reg.length).map Entry.bodies) outs reg' := by
  induction h with
  | done =>
    simp only [List.drop_length, List.map_nil, List.nil_append]
    exact .done
  | @step item rest outs outss reg₀ reg₁ q₁ regF hc hq ih =>
    obtain ⟨⟨added, he, hrest⟩, _⟩ := hc.delta
    dsimp only at he hrest
    obtain ⟨more, hf, _⟩ := hq.align
    have le : reg₁ <+: regF := ⟨more, hf.symm⟩
    have work : (item :: rest) ++ (regF.drop reg₀.length).map Entry.bodies =
        item :: (q₁ ++ (regF.drop reg₁.length).map Entry.bodies) := by
      simp [hf, he, hrest]
    rw [work]
    refine .step ?_ (ih later (fun _ _ h => stable _ _ (.tail hc h)))
    exact hc.replay self (le.trans later) (fun _ _ h lt => stable _ _ (.head h) (lt.trans le))

theorem TestedCtors.scope {t r cs σ} (h : TestedCtors cat primary privAt np lsB t r cs σ) :
    σ.1 <+: r ∧ Miss cat primary privAt r t ∧
      ∃ c ∈ cs, ∀ x, t.Occurs (· = x) → c.Occurs (· = x) := by
  induction h with
  | head ht =>
    obtain ⟨le, miss, seen⟩ := ht.scope
    exact ⟨le, miss, _, List.mem_cons_self, seen⟩
  | tail hb _ ih =>
    obtain ⟨le, miss, c, hm, seen⟩ := ih
    exact ⟨hb.extendsState.initial.trans le, miss, c, List.mem_cons_of_mem _ hm, seen⟩

/-- A tested expression reads only heads of an initial item or a body already
enqueued when this test ran. -/
theorem TestedQueue.scope {t r reg q} (h : TestedQueue cat primary privAt np lsB t r reg q) :
    ∃ added, r = reg ++ added ∧ Miss cat primary privAt r t ∧
      ∃ cs ∈ q ++ added.map Entry.bodies, ∃ c ∈ cs, ∀ x, t.Occurs (· = x) → c.Occurs (· = x) := by
  induction h with
  | head ht =>
    obtain ⟨⟨added, he⟩, miss, c, hm, seen⟩ := ht.scope
    exact ⟨added, he.symm, miss, _, List.mem_cons_self, c, hm, seen⟩
  | tail hc _ ih =>
    obtain ⟨⟨added, he, hrest⟩, _⟩ := hc.delta
    dsimp only at he hrest
    obtain ⟨more, hf, miss, cs, hm, seen⟩ := ih
    refine ⟨added ++ more, by simp [hf, he], miss, cs, List.mem_cons_of_mem _ ?_, seen⟩
    simpa [hrest] using hm

end Leap.SessionTheory.Nested
