module

public import LeapRefinement.Statement.ProfileHistoryFacts

/-! Locating the unique return that first assigns a profile to a handle. -/

@[expose] public section

namespace Leap.Statement.ProfileHistory

variable {P Event : Type}

def UniqueSite (R : Nat → Prop) : Prop := ∃ j, R j ∧ ∀ k, R k → k = j

private theorem first_assignment (a : Nat → Option P) (h0 : a 0 = none)
    {n : Nat} (hs : ∀ i j q, i ≤ j → j ≤ n → a i = some q → a j = some q)
    {p : P} (hn : a n = some p) :
    UniqueSite fun j => j < n ∧ a j = none ∧ a (j + 1) = some p := by
  have hex : ∃ j, j < n ∧ a j = none ∧ a (j + 1) = some p := by
    induction n with
    | zero => simp [h0] at hn
    | succ n ih =>
      cases he : a n with
      | none => exact ⟨n, Nat.lt_succ_self _, he, hn⟩
      | some q =>
        have hq := hs n (n + 1) q (Nat.le_succ _) (Nat.le_refl _) he
        cases Option.some.inj (hq.symm.trans hn)
        obtain ⟨j, hj, hj0, hj1⟩ := ih
          (fun i j r hij hj => hs i j r hij (Nat.le_succ_of_le hj)) he
        exact ⟨j, Nat.lt_succ_of_lt hj, hj0, hj1⟩
  obtain ⟨j, hj, hj0, hj1⟩ := hex
  refine ⟨j, ⟨hj, hj0, hj1⟩, ?_⟩
  rintro k ⟨hk, hk0, hk1⟩
  rcases Nat.lt_trichotomy k j with h | h | h
  · have := hs _ _ p h (Nat.le_of_lt hj) hk1
    rw [hj0] at this
    contradiction
  · exact h
  · have := hs _ _ p h (Nat.le_of_lt hk) hj1
    rw [hk0] at this
    contradiction

variable (effect : Event → ProfileEvent P) (tr : List Event)
    (hs : ∀ j, j < tr.length → (atPrefix effect tr j).Extends (atPrefix effect tr (j + 1)))
    {n : Nat} {p : P}

include hs

/-- An assigned input originated at an explicit creator or inherited its profile at thaw. -/
theorem input_origin {iid : Nat} (hn : n ≤ tr.length)
    (hp : (atPrefix effect tr n).input iid = some p) :
    UniqueSite fun j => j < n ∧ (atPrefix effect tr j).input iid = none ∧
      ∃ ev, tr[j]? = some ev ∧ (effect ev = .create iid p ∨
        ∃ f, effect ev = .thaw f iid ∧ (atPrefix effect tr j).frozen f = some p) := by
  obtain ⟨j, ⟨hj, h0, h1⟩, hu⟩ := first_assignment
    (fun k => (atPrefix effect tr k).input iid) (by rw [atPrefix_zero]; rfl)
    (fun _ _ q hij hle => (extends_between effect tr hs hij (Nat.le_trans hle hn)).1 iid q) hp
  have he := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hn)
  refine ⟨j, ⟨hj, h0, _, he, ?_⟩, ?_⟩
  · rw [atPrefix_succ effect tr he] at h1
    have hjt := Nat.lt_of_lt_of_le hj hn
    cases hv : effect tr[j] with
    | create i q =>
      by_cases hi : iid = i
      · subst i
        simp [hv, step] at h1
        exact .inl (by rw [h1])
      · simp [hv, step, hi, h0] at h1
    | thaw f i =>
      by_cases hi : iid = i
      · subst i
        exact .inr ⟨f, rfl, by simpa [hv, step] using h1⟩
      · simp [hv, step, hi, h0] at h1
    | freeze | unchanged => simp [hv, step, h0] at h1
  · rintro k ⟨hk, hk0, ev, hev, hor⟩
    refine hu k ⟨hk, hk0, ?_⟩
    rw [atPrefix_succ effect tr hev]
    rcases hor with h | ⟨f, h, hf⟩
    · simp [h, step]
    · simp [h, step, hf]

/-- Every frozen assignment comes from the source input just before one freeze. -/
theorem frozen_origin {fid : Nat} (hn : n ≤ tr.length)
    (hp : (atPrefix effect tr n).frozen fid = some p) :
    UniqueSite fun j => j < n ∧ (atPrefix effect tr j).frozen fid = none ∧
      ∃ ev iid, tr[j]? = some ev ∧ effect ev = .freeze iid fid ∧
        (atPrefix effect tr j).input iid = some p := by
  obtain ⟨j, ⟨hj, h0, h1⟩, hu⟩ := first_assignment
    (fun k => (atPrefix effect tr k).frozen fid) (by rw [atPrefix_zero]; rfl)
    (fun _ _ q hij hle => (extends_between effect tr hs hij (Nat.le_trans hle hn)).2 fid q) hp
  have he := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hn)
  refine ⟨j, ⟨hj, h0, ?_⟩, ?_⟩
  · rw [atPrefix_succ effect tr he] at h1
    have hjt := Nat.lt_of_lt_of_le hj hn
    cases hv : effect tr[j] with
    | freeze i f =>
      by_cases hf : fid = f
      · subst f
        exact ⟨_, i, he, hv, by simpa [hv, step] using h1⟩
      · simp [hv, step, hf, h0] at h1
    | create | thaw | unchanged => simp [hv, step, h0] at h1
  · rintro k ⟨hk, hk0, ev, iid, hev, h, hi⟩
    refine hu k ⟨hk, hk0, ?_⟩
    rw [atPrefix_succ effect tr hev]
    simp [h, step, hi]

end Leap.Statement.ProfileHistory
