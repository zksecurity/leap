module

public import LeapRefinement.Statement.ProfileHistory

/-! Freshness and preservation of historical profiles, independently of live handle storage. -/

@[expose] public section

namespace Leap.Statement.ProfileHistory

variable {P : Type}

/-- Exactly the identifiers already allocated have profiles. -/
def Assigned (h : ProfileHistory P) (ni nf : Nat) : Prop :=
  (∀ i, (∃ p, h.input i = some p) ↔ i < ni) ∧
  (∀ f, (∃ p, h.frozen f = some p) ↔ f < nf)

theorem assigned_empty : (empty (P := P)).Assigned 0 0 := by
  simp [Assigned, empty]

/-- Allocation advances one counter and does not change any previous assignment. -/
private theorem assign_next (a : Nat → Option P) (n : Nat)
    (ha : ∀ i, (∃ p, a i = some p) ↔ i < n) (p : P) (i : Nat) :
    (∃ q, (if i = n then some p else a i) = some q) ↔ i < n + 1 := by
  by_cases hi : i = n
  · subst i
    simp
  · rw [ite_eq_right hi, ha]
    omega

theorem Assigned.create {h : ProfileHistory P} {ni nf : Nat} (ha : h.Assigned ni nf) (p : P) :
    (h.step (.create ni p)).Assigned (ni + 1) nf :=
  ⟨assign_next h.input ni ha.1 p, ha.2⟩

theorem Assigned.freeze {h : ProfileHistory P} {ni nf i : Nat} (ha : h.Assigned ni nf)
    (hi : i < ni) : (h.step (.freeze i nf)).Assigned ni (nf + 1) := by
  obtain ⟨p, hp⟩ := (ha.1 i).mpr hi
  simp only [step]
  rw [hp]
  exact ⟨ha.1, assign_next h.frozen nf ha.2 p⟩

theorem Assigned.thaw {h : ProfileHistory P} {ni nf f : Nat} (ha : h.Assigned ni nf)
    (hf : f < nf) : (h.step (.thaw f ni)).Assigned (ni + 1) nf := by
  obtain ⟨p, hp⟩ := (ha.2 f).mpr hf
  simp only [step]
  rw [hp]
  exact ⟨assign_next h.input ni ha.1 p, ha.2⟩

/-- Later prefixes retain the profiles of all earlier allocations, including consumed inputs. -/
def Extends (h k : ProfileHistory P) : Prop :=
  (∀ i p, h.input i = some p → k.input i = some p) ∧
  (∀ f p, h.frozen f = some p → k.frozen f = some p)

theorem Extends.refl (h : ProfileHistory P) : h.Extends h :=
  ⟨fun _ _ hp => hp, fun _ _ hp => hp⟩

theorem Extends.trans {h k l : ProfileHistory P} (hk : h.Extends k) (kl : k.Extends l) :
    h.Extends l :=
  ⟨fun i p hp => kl.1 i p (hk.1 i p hp), fun f p hp => kl.2 f p (hk.2 f p hp)⟩

theorem Assigned.create_extends {h : ProfileHistory P} {ni nf : Nat}
    (ha : h.Assigned ni nf) (q : P) : h.Extends (h.step (.create ni q)) := by
  refine ⟨fun i p hp => ?_, fun _ _ hp => hp⟩
  have hi := (ha.1 i).mp ⟨p, hp⟩
  simp [step, Nat.ne_of_lt hi, hp]

theorem Assigned.freeze_extends {h : ProfileHistory P} {ni nf : Nat}
    (ha : h.Assigned ni nf) (i : Nat) : h.Extends (h.step (.freeze i nf)) := by
  refine ⟨fun _ _ hp => hp, fun f p hp => ?_⟩
  have hf := (ha.2 f).mp ⟨p, hp⟩
  simp [step, Nat.ne_of_lt hf, hp]

theorem Assigned.thaw_extends {h : ProfileHistory P} {ni nf : Nat}
    (ha : h.Assigned ni nf) (f : Nat) : h.Extends (h.step (.thaw f ni)) := by
  refine ⟨fun i p hp => ?_, fun _ _ hp => hp⟩
  have hi := (ha.1 i).mp ⟨p, hp⟩
  simp [step, Nat.ne_of_lt hi, hp]

/-- A thaw inherits the pre-freeze profile even with other events between the two returns. -/
theorem Extends.thaw_of_freeze {h k : ProfileHistory P} {i f : Nat} {p : P}
    (hk : (h.step (.freeze i f)).Extends k) (hi : h.input i = some p) (j : Nat) :
    (k.step (.thaw f j)).input j = some p := by
  have hf := hk.2 f p (by simp [step, hi])
  simp [step, hf]

variable {Event : Type} (effect : Event → ProfileEvent P) (tr : List Event)

theorem atPrefix_zero : atPrefix effect tr 0 = empty := by
  simp [atPrefix]

theorem atPrefix_succ {j : Nat} {ev : Event} (he : tr[j]? = some ev) :
    atPrefix effect tr (j + 1) = (atPrefix effect tr j).step (effect ev) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp he
  unfold atPrefix
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

/-- Compose the single-return preservation facts of a trace simulation across any interval. -/
theorem extends_between
    (hs : ∀ j, j < tr.length → (atPrefix effect tr j).Extends (atPrefix effect tr (j + 1)))
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ tr.length) :
    (atPrefix effect tr i).Extends (atPrefix effect tr j) := by
  induction hij with
  | refl => exact .refl _
  | @step n _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hs n hj)

end Leap.Statement.ProfileHistory
