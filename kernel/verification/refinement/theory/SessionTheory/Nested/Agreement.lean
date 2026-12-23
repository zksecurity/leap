module

public import SessionTheory.Nested.Projection

/-!
# Agreement and queue alignment for annotated discovery

Catalogue agreement is needed only on the constant heads of the initial queue and
the specialized bodies reached by the first run. The proof compares full keys.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat other : Catalogue Hd Pl} {primary : List Hd}
    {privAt : Nat → Hd} {np : Nat} {lsB : List RawUniv}

/-- Each new entry contributes one work item in append order. -/
def Extends (σ τ : State Hd Pl) : Prop :=
  ∃ added, τ.1 = σ.1 ++ added ∧ τ.2 = σ.2 ++ added.map Entry.bodies

theorem Extends.refl (σ : State Hd Pl) : Extends σ σ := ⟨List.nil, by simp⟩

theorem Extends.trans {σ τ υ : State Hd Pl} (h : Extends σ τ) (h' : Extends τ υ) :
    Extends σ υ := by
  obtain ⟨a, ha, qa⟩ := h
  obtain ⟨b, hb, qb⟩ := h'
  exact ⟨a ++ b, by simp [hb, ha, qb, qa]⟩

theorem Body.extendsState {cb e σ out τ} (h : Body cat primary privAt np lsB cb e σ out τ) :
    Extends σ τ := by
  induction h with
  | hit _ _ sel =>
    cases sel with
    | existing => exact .refl _
    | allocate => exact ⟨_, rfl, rfl⟩
  | app _ _ _ ih ih' | pi _ _ ih ih' | lam _ _ ih ih' => exact ih.trans ih'
  | letE _ _ _ ih ih' ih'' => exact (ih.trans ih').trans ih''
  | proj _ ih | mdata _ ih => exact ih
  | leaf => exact .refl _

theorem Ctors.delta {cs σ outs τ} (h : Ctors cat primary privAt np lsB cs σ outs τ) :
    Extends σ τ ∧ cs.length = outs.length := by
  induction h with
  | nil => exact ⟨.refl _, rfl⟩
  | cons hb _ ih => exact ⟨hb.extendsState.trans ih.1, congrArg Nat.succ ih.2⟩

theorem Queue.align {reg q outs reg'} (h : Queue cat primary privAt np lsB reg q outs reg') :
    ∃ added, reg' = reg ++ added ∧
      List.Forall₂ (fun xs ys => xs.length = ys.length) (q ++ added.map Entry.bodies) outs := by
  induction h with
  | done => exact ⟨List.nil, by simp, .nil⟩
  | step hc _ ih =>
    obtain ⟨⟨a, ha, qa⟩, hl⟩ := hc.delta
    dsimp only at ha qa
    obtain ⟨b, hb, htail⟩ := ih
    refine ⟨a ++ b, by simp [ha, hb], .cons hl ?_⟩
    simpa [qa] using htail

theorem Select.unique {ci : Container Hd Pl} {ls ds σ i τ j υ}
    (h : Select ls ci ds σ i τ) (h' : Select ls ci ds σ j υ) (v : Valid cat σ.1) :
    i = j ∧ τ = υ := by
  cases h with
  | existing a ha =>
    cases h' with
    | existing b hb => exact ⟨v.position (ha.trans hb.symm), rfl⟩
    | allocate miss _ _ => exact False.elim (miss _ (List.getElem_mem a.isLt) ha)
  | allocate miss hs _ =>
    cases h' with
    | existing b hb => exact False.elim (miss _ (List.getElem_mem b.isLt) hb)
    | allocate _ hs' _ => rw [hs.unique hs']; exact ⟨rfl, rfl⟩

def Agree (cat other : Catalogue Hd Pl) (e : Tree Hd) : Prop :=
  ∀ hd, e.Occurs (· = hd) → cat hd = other hd

theorem Hit.transfer {reg e hd ls args ci} (h : Hit cat primary privAt reg e hd ls args ci)
    (a : Agree cat other e) : Hit other primary privAt reg e hd ls args ci :=
  ⟨h.1, (a _ (Tree.spine_const h.1).2).symm.trans h.2.1, h.2.2⟩

private theorem hit_unique {reg e hd ls args ci hd' ls' args' ci'}
    (h : Hit cat primary privAt reg e hd ls args ci)
    (h' : Hit cat primary privAt reg e hd' ls' args' ci') :
    ls = ls' ∧ args = args' ∧ ci = ci' := by
  obtain ⟨hh, ha⟩ := Prod.mk.inj (h.1.symm.trans h'.1)
  obtain ⟨rfl, rfl⟩ := Tree.const.inj hh
  exact ⟨rfl, ha, Option.some.inj (h.2.1.symm.trans h'.2.1)⟩

theorem Body.agree {cb e σ out τ out' τ'} (h : Body cat primary privAt np lsB cb e σ out τ)
    (h' : Body other primary privAt np lsB cb e σ out' τ')
    (coh : Coherent cat) (v : Valid cat σ.1) (a : Agree cat other e) :
    out = out' ∧ τ = τ' := by
  induction h generalizing out' τ' with
  | hit hh ha hs =>
    cases h' with
    | hit hh' ha' hs' =>
      obtain ⟨rfl, rfl, rfl⟩ := hit_unique (hh.transfer a) hh'
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      obtain ⟨rfl, rfl⟩ := hs.unique hs' v
      exact ⟨rfl, rfl⟩
    | app miss _ _ => exact False.elim (miss ⟨_, _, _, _, hh.transfer a⟩)
    | leaf hl => contradiction
  | app miss hf _ ihf iha =>
    cases h' with
    | hit hh _ _ => exact False.elim (miss ⟨_, _, _, _, hh.transfer (fun hd he => (a hd he).symm)⟩)
    | app _ hf' ha' =>
      obtain ⟨rfl, rfl⟩ := ihf hf' v (fun hd he => a hd (.inl he))
      obtain ⟨rfl, rfl⟩ := iha ha' (hf.valid coh v) (fun hd he => a hd (.inr he))
      exact ⟨rfl, rfl⟩
    | leaf hl => contradiction
  | pi ht _ iht ihb | lam ht _ iht ihb =>
    cases h' <;> try contradiction
    rename_i ht' hb'
    obtain ⟨rfl, rfl⟩ := iht ht' v (fun hd he => a hd (.inl he))
    obtain ⟨rfl, rfl⟩ := ihb hb' (ht.valid coh v) (fun hd he => a hd (.inr he))
    exact ⟨rfl, rfl⟩
  | letE ht hv _ iht ihv ihb =>
    cases h' with
    | letE ht' hv' hb' =>
      obtain ⟨rfl, rfl⟩ := iht ht' v (fun hd he => a hd (.inl he))
      obtain ⟨rfl, rfl⟩ := ihv hv' (ht.valid coh v) (fun hd he => a hd (.inr (.inl he)))
      obtain ⟨rfl, rfl⟩ := ihb hb' (hv.valid coh (ht.valid coh v)) (fun hd he => a hd (.inr (.inr he)))
      exact ⟨rfl, rfl⟩
    | leaf hl => contradiction
  | proj _ ih | mdata _ ih =>
    cases h' <;> try contradiction
    rename_i hp
    obtain ⟨rfl, rfl⟩ := ih hp v a
    exact ⟨rfl, rfl⟩
  | leaf hl =>
    cases h' <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem Ctors.agree {cs σ outs τ outs' τ'} (h : Ctors cat primary privAt np lsB cs σ outs τ)
    (h' : Ctors other primary privAt np lsB cs σ outs' τ')
    (coh : Coherent cat) (v : Valid cat σ.1) (a : ∀ c ∈ cs, Agree cat other c) :
    outs = outs' ∧ τ = τ' := by
  induction h generalizing outs' τ' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons hb _ ih =>
    cases h' with
    | cons hb' hc' =>
      obtain ⟨rfl, rfl⟩ := hb.agree hb' coh v (a _ List.mem_cons_self)
      obtain ⟨rfl, rfl⟩ := ih hc' (hb.valid coh v) (fun c hm => a c (List.mem_cons_of_mem _ hm))
      exact ⟨rfl, rfl⟩

/-- Only the visited source trees need catalogue agreement. These are precisely the
seeds followed by the bodies of newly allocated members, by `Queue.align`. -/
theorem Queue.agree {reg q outs regF outs' regF'}
    (h : Queue cat primary privAt np lsB reg q outs regF)
    (h' : Queue other primary privAt np lsB reg q outs' regF')
    (coh : Coherent cat) (v : Valid cat reg)
    (a : ∀ cs ∈ q, ∀ c ∈ cs, Agree cat other c)
    (b : ∀ e ∈ regF.drop reg.length, ∀ c ∈ e.bodies, Agree cat other c) :
    outs = outs' ∧ regF = regF' := by
  induction h generalizing outs' regF' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | step hc hq ih =>
    cases h' with
    | step hc' hq' =>
      obtain ⟨rfl, eq⟩ := hc.agree hc' coh v (a _ List.mem_cons_self)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨⟨added, he, hqeq⟩, _⟩ := hc.delta
      dsimp only at he hqeq
      obtain ⟨more, hf, _⟩ := hq.align
      have covered : ∀ e ∈ added ++ more, ∀ c ∈ e.bodies, Agree cat other c := by
        simpa [hf, he] using b
      have ⟨eo, er⟩ := ih hq' (hc.valid coh v) (by
        rw [hqeq]
        intro cs hm
        rcases List.mem_append.mp hm with hs | hn
        · exact a cs (List.mem_cons_of_mem _ hs)
        · obtain ⟨e, hm', rfl⟩ := List.mem_map.mp hn
          exact covered e (List.mem_append_left _ hm')) (by
          rw [hf, List.drop_left]
          exact fun e hm => covered e (List.mem_append_right _ hm))
      exact ⟨congrArg (List.cons _) eo, er⟩

end Leap.SessionTheory.Nested
