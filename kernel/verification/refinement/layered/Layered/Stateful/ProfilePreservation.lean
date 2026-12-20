import Layered.Stateful.ProfileReturns

/-! Historical assignments are stable under the actual sequence of host returns. -/

namespace Layered.Stateful.ProfileProvenance

open Aeneas.Std Leap.Statement Leap.Statement.MultiProcess

variable {P : Type} (requested : MultiProcess.Call → P)
  {tr : MultiProcess.Transcript}

/-- An identifier that has not been allocated in this prefix is still unassigned. -/
private theorem before_input {i n : Nat} (hn : n ≤ tr.length)
    (fresh : ∀ j, j < n → ∀ ev, tr[j]? = some ev → ev.input? = some i → ¬ IsAllocEventM6 ev) :
    (ProfileHistory.atPrefix (returnEffect requested) tr n).input i = none := by
  induction n with
  | zero => rw [ProfileHistory.atPrefix_zero]; rfl
  | succ n ih =>
    have prev := ih (Nat.le_of_succ_le hn) (fun j hj => fresh j (Nat.lt_succ_of_lt hj))
    have he := List.getElem?_eq_getElem (show n < tr.length from hn)
    have hne := fresh n (Nat.lt_succ_self _) _ he
    rw [ProfileHistory.atPrefix_succ _ _ he]
    cases h : returnEffect requested tr[n] with
    | create k p =>
      have ha := (returnEffect_alloc requested _ k).mp (.inl ⟨p, h⟩)
      have hi : i ≠ k := fun e => hne (e.symm ▸ ha.2) ha.1
      simp [ProfileHistory.step, hi, prev]
    | thaw f k =>
      have ha := (returnEffect_alloc requested _ k).mp (.inr ⟨f, h⟩)
      have hi : i ≠ k := fun e => hne (e.symm ▸ ha.2) ha.1
      simp [ProfileHistory.step, hi, prev]
    | freeze | unchanged => exact prev

private theorem before_freeze {f n : Nat} (hn : n ≤ tr.length)
    (fresh : ∀ j, j < n → ∀ i, tr[j]? ≠ some (⟨.freeze i, .Ok f⟩ : MultiProcess.Event)) :
    (ProfileHistory.atPrefix (returnEffect requested) tr n).frozen f = none := by
  induction n with
  | zero => rw [ProfileHistory.atPrefix_zero]; rfl
  | succ n ih =>
    have prev := ih (Nat.le_of_succ_le hn) (fun j hj => fresh j (Nat.lt_succ_of_lt hj))
    have he := List.getElem?_eq_getElem (show n < tr.length from hn)
    rw [ProfileHistory.atPrefix_succ _ _ he]
    cases h : returnEffect requested tr[n] with
    | freeze i g =>
      have hf : f ≠ g := by
        intro e
        subst g
        exact fresh n (Nat.lt_succ_self _) i
          (he.trans (congrArg some ((returnEffect_freeze requested _ i f).mp h)))
      simp [ProfileHistory.step, hf, prev]
    | create | thaw | unchanged => exact prev

/-- The simple trace already excludes reusing either kind of handle, even after drops.
No condition on the chosen profile values is needed for preservation. -/
theorem return_extends {relied : Nat → Prop} {st : Nat → Layered.Host.SimpleStateM6}
    {dr : Nat → Draws} (hst0 : st 0 = Layered.Host.SimpleStateM6.empty)
    (hstep : ∀ t (ht : t < tr.length),
      ∃ pre, (st t).AfterCallerOps pre ∧
        Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
          (st (t + 1)) (dr (t + 1)))
    (j : Nat) (hj : j < tr.length) :
    (ProfileHistory.atPrefix (returnEffect requested) tr j).Extends
      (ProfileHistory.atPrefix (returnEffect requested) tr (j + 1)) := by
  have he := List.getElem?_eq_getElem hj
  have fresh : ∀ i, IsAllocEventM6 tr[j] ∧ tr[j].input? = some i →
      (ProfileHistory.atPrefix (returnEffect requested) tr j).input i = none := by
    rintro i ⟨ha, hi⟩
    exact before_input requested hj.le fun k hk ev hev hin _ =>
      simpleTrace_no_alloc_after_use hst0 hstep i k j ev _ hk hev he hin hi ha
  rw [ProfileHistory.atPrefix_succ _ _ he]
  cases h : returnEffect requested tr[j] with
  | unchanged => exact .refl _
  | freeze i f =>
    have hf := he.trans (congrArg some ((returnEffect_freeze requested _ i f).mp h))
    have hnone := before_freeze requested (f := f) hj.le fun k hk x hx =>
      (Nat.ne_of_lt hk) (simpleTrace_freeze_unique hstep hx hf).1
    refine ⟨fun _ _ hp => hp, ?_⟩
    intro g p hp
    have hg : g ≠ f := by rintro rfl; rw [hnone] at hp; contradiction
    simp [ProfileHistory.step, hg, hp]
  | create i p =>
    have hnone := fresh i ((returnEffect_alloc requested _ i).mp (.inl ⟨p, h⟩))
    refine ⟨?_, fun _ _ hp => hp⟩
    intro k q hq
    have hk : k ≠ i := by rintro rfl; rw [hnone] at hq; contradiction
    simp [ProfileHistory.step, hk, hq]
  | thaw f i =>
    have hnone := fresh i ((returnEffect_alloc requested _ i).mp (.inr ⟨f, h⟩))
    refine ⟨?_, fun _ _ hp => hp⟩
    intro k q hq
    have hk : k ≠ i := by rintro rfl; rw [hnone] at hq; contradiction
    simp [ProfileHistory.step, hk, hq]

end Layered.Stateful.ProfileProvenance
