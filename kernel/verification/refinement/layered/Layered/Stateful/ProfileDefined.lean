import Layered.Stateful.ProfilePreservation

/-! Definedness of the historical profile at input uses, allocations and successful freezes. -/

namespace Layered.Stateful.ProfileProvenance

open Aeneas.Std Leap.Statement Leap.Statement.MultiProcess

variable {P : Type} (requested : MultiProcess.Call → P)
  {tr : MultiProcess.Transcript} {b : BuildIdentity} {relied : Nat → Prop}
  {st : Nat → Layered.Host.SimpleStateM6} {dr : Nat → Draws}
  (hrun : MultiProcess.Runs b relied tr)
  (hst0 : st 0 = Layered.Host.SimpleStateM6.empty)
  (hstep : ∀ t (ht : t < tr.length),
    ∃ pre, (st t).AfterCallerOps pre ∧
      Layered.Host.SimpleStepM6 pureM6Program (relied t) (dr t) pre (tr[t]'ht)
        (st (t + 1)) (dr (t + 1)))

private theorem thaw_effect {ev : MultiProcess.Event} {f : FrozenId} {i : InputId}
    (h : returnEffect requested ev = .thaw f i) :
    ∃ threads, ev = ⟨.thaw f threads, i⟩ := by
  rcases ev with ⟨c, r⟩
  cases c <;> simp [returnEffect] at h
  case session c => cases c <;> simp at h
  case thaw g th =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨th, rfl⟩
  all_goals cases r <;> simp at h

include hst0 hstep in
private theorem receiver_lt {j : Nat} {ev : MultiProcess.Event} {i : InputId}
    (he : tr[j]? = some ev) (hi : ev.input? = some i) (ha : ¬ IsAllocEventM6 ev) :
    i < (st j).nextInputId := by
  have hlt := simpleTrace_input_lt_post hst0 hstep he hi
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨pre, hd, hs⟩ := hstep j hj
  rwa [simpleStepM6_nonalloc_nextInputId hs ha, hd.1] at hlt

include hrun hst0 hstep

/-- Cover all allocated inputs, including dropped ones. A thaw reads a frozen profile
assigned by an earlier return, so both assertions advance together. -/
theorem prefix_defined (n : Nat) (hn : n ≤ tr.length) :
    (∀ i, i < (st n).nextInputId →
      ∃ p, (ProfileHistory.atPrefix (returnEffect requested) tr n).input i = some p) ∧
    (∀ j, j < n → ∀ x f, tr[j]? = some (⟨.freeze x, .Ok f⟩ : MultiProcess.Event) →
      ∃ p, (ProfileHistory.atPrefix (returnEffect requested) tr n).frozen f = some p) := by
  induction n with
  | zero => simp [hst0, Layered.Host.SimpleStateM6.empty]
  | succ n ih =>
    have hn' : n < tr.length := hn
    obtain ⟨ins, frs⟩ := ih hn'.le
    have ext := return_extends requested hst0 hstep n hn'
    have he := List.getElem?_eq_getElem hn'
    constructor
    · intro i hi
      by_cases old : i < (st n).nextInputId
      · obtain ⟨p, hp⟩ := ins i old
        exact ⟨p, ext.1 i p hp⟩
      obtain ⟨pre, hd, hs⟩ := hstep n hn'
      have ha : IsAllocEventM6 tr[n] := by
        by_contra h
        rw [simpleStepM6_nonalloc_nextInputId hs h, hd.1] at hi
        exact old hi
      obtain ⟨hin, hpost⟩ := simpleStepM6_alloc_nextInputId hs ha
      rw [hd.1] at hin hpost
      rw [hpost] at hi
      have heq : i = (st n).nextInputId := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt old)
      rw [← heq] at hin
      rw [ProfileHistory.atPrefix_succ _ _ he]
      rcases (returnEffect_alloc requested _ i).mpr ⟨ha, hin⟩ with ⟨p, hp⟩ | ⟨f, hf⟩
      · exact ⟨p, by simp [hp, ProfileHistory.step]⟩
      · obtain ⟨threads, ht⟩ := thaw_effect requested hf
        obtain ⟨j, x, hj, hjx, _⟩ := thaw_in_run hrun (he.trans (congrArg some ht))
        obtain ⟨p, hp⟩ := frs j hj x f hjx
        exact ⟨p, by simp [hf, ProfileHistory.step, hp]⟩
    · intro j hj x f hjx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · obtain ⟨p, hp⟩ := frs j h x f hjx
        exact ⟨p, ext.2 f p hp⟩
      · have hx := receiver_lt hst0 hstep hjx (i := x) rfl (by simp [IsAllocEventM6])
        obtain ⟨p, hp⟩ := ins x hx
        rw [ProfileHistory.atPrefix_succ _ _ hjx]
        exact ⟨p, by simp [returnEffect, ProfileHistory.step, hp]⟩

/-- A receiver has a profile before the call, including calls that return errors. -/
theorem receiver_defined {j : Nat} {ev : MultiProcess.Event} {i : InputId}
    (he : tr[j]? = some ev) (hi : ev.input? = some i) (ha : ¬ IsAllocEventM6 ev) :
    ∃ p, (ProfileHistory.atPrefix (returnEffect requested) tr j).input i = some p :=
  (prefix_defined requested hrun hst0 hstep j (List.getElem?_eq_some_iff.mp he).1.le).1 i
    (receiver_lt hst0 hstep he hi ha)

/-- Every associated input, including a fresh result, has a profile after the return. -/
theorem input_defined_post {j : Nat} {ev : MultiProcess.Event} {i : InputId}
    (he : tr[j]? = some ev) (hi : ev.input? = some i) :
    ∃ p, (ProfileHistory.atPrefix (returnEffect requested) tr (j + 1)).input i = some p :=
  (prefix_defined requested hrun hst0 hstep (j + 1) (List.getElem?_eq_some_iff.mp he).1).1 i
    (simpleTrace_input_lt_post hst0 hstep he hi)

/-- The source before freeze, the frozen handle before thaw and the returned input
after thaw all carry the same historical profile. -/
theorem thaw_defined {i : Nat} {f : FrozenId} {threads : NonZeroUsize} {dst : InputId}
    (hev : tr[i]? = some (⟨.thaw f threads, dst⟩ : MultiProcess.Event)) :
    ∃ j src p, freezeSite tr i f = some (j, src) ∧
      (ProfileHistory.atPrefix (returnEffect requested) tr j).input src = some p ∧
      (ProfileHistory.atPrefix (returnEffect requested) tr i).frozen f = some p ∧
      (ProfileHistory.atPrefix (returnEffect requested) tr (i + 1)).input dst = some p := by
  obtain ⟨k, x, hk, hfr, _⟩ := thaw_in_run hrun hev
  have hi := (List.getElem?_eq_some_iff.mp hev).1.le
  obtain ⟨p, hp⟩ := (prefix_defined requested hrun hst0 hstep i hi).2 k hk x f hfr
  obtain ⟨j, src, hs, hsrc, hdst⟩ := thaw_return requested (return_extends requested hst0 hstep)
    (fun _ _ _ he => receiver_defined requested hrun hst0 hstep he rfl (by simp [IsAllocEventM6]))
    hev hp
  exact ⟨j, src, p, hs, hsrc, hp, hdst⟩

end Layered.Stateful.ProfileProvenance
