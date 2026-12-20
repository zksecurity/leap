import LeapRefinement.Statement.ProfileHistoryFacts
import LeapRefinement.Statement.MultiProcessSoundness

/-! The declaration history and the profile history use the same successful freeze.
The source input is read immediately before freeze, even if its handle is later dropped. -/

namespace Layered.Stateful.ProfileProvenance

open Aeneas.Std Leap.Statement Leap.Statement.MultiProcess

variable {P : Type} {tr : MultiProcess.Transcript} {i j : Nat} {fid : FrozenId} {src : InputId}

theorem freeze_event (h : freezeSite tr i fid = some (j, src)) :
    j < i ∧ tr[j]? = some (⟨.freeze src, .Ok fid⟩ : MultiProcess.Event) := by
  unfold freezeSite at h
  obtain ⟨k, hk, hv⟩ := List.exists_of_findSome?_eq_some h
  have hlt : k < i := List.mem_range.mp hk
  cases hget : tr[k]? with
  | none => simp [hget] at hv
  | some ev =>
    rcases ev with ⟨c, r⟩
    cases c <;> simp [hget] at hv
    case freeze iid =>
      cases r <;> simp at hv
      case Ok f =>
        obtain ⟨rfl, rfl, rfl⟩ := hv
        exact ⟨hlt, hget⟩

/-- The selected source is in this process and precedes the thaw. -/
theorem thaw_source (effect : MultiProcess.Event → ProfileEvent P)
    (hf : ∀ x f, effect ⟨.freeze x, .Ok f⟩ = .freeze x f)
    (ht : ∀ f threads x, effect ⟨.thaw f threads, x⟩ = .thaw f x)
    (hs : ∀ k, k < tr.length → (ProfileHistory.atPrefix effect tr k).Extends
      (ProfileHistory.atPrefix effect tr (k + 1)))
    (hsite : freezeSite tr i fid = some (j, src))
    {threads : NonZeroUsize} {dst : InputId}
    (hev : tr[i]? = some (⟨.thaw fid threads, dst⟩ : MultiProcess.Event))
    {p : P} (hp : (ProfileHistory.atPrefix effect tr j).input src = some p) :
    (ProfileHistory.atPrefix effect tr (i + 1)).input dst = some p := by
  obtain ⟨hlt, hget⟩ := freeze_event hsite
  have hi := (List.getElem?_eq_some_iff.mp hev).1
  have hpre := ProfileHistory.extends_between effect tr hs (Nat.succ_le_of_lt hlt) hi.le
  rw [ProfileHistory.atPrefix_succ effect tr hget, hf] at hpre
  rw [ProfileHistory.atPrefix_succ effect tr hev, ht]
  exact hpre.thaw_of_freeze hp dst

/-- Recover the pre-freeze assignment from the live frozen handle. The source handle
need not still be live when a later thaw returns. -/
theorem frozen_source (effect : MultiProcess.Event → ProfileEvent P)
    (hf : ∀ x f, effect ⟨.freeze x, .Ok f⟩ = .freeze x f)
    (hs : ∀ k, k < tr.length → (ProfileHistory.atPrefix effect tr k).Extends
      (ProfileHistory.atPrefix effect tr (k + 1)))
    (hlive : ∀ k x f, tr[k]? = some (⟨.freeze x, .Ok f⟩ : MultiProcess.Event) →
      ∃ q, (ProfileHistory.atPrefix effect tr k).input x = some q)
    (hi : i ≤ tr.length) (hsite : freezeSite tr i fid = some (j, src))
    {p : P} (hp : (ProfileHistory.atPrefix effect tr i).frozen fid = some p) :
    (ProfileHistory.atPrefix effect tr j).input src = some p := by
  obtain ⟨hlt, hget⟩ := freeze_event hsite
  obtain ⟨q, hq⟩ := hlive _ _ _ hget
  have hpre := ProfileHistory.extends_between effect tr hs (Nat.succ_le_of_lt hlt) hi
  rw [ProfileHistory.atPrefix_succ effect tr hget, hf] at hpre
  have hq' := hpre.2 fid q (by simp [ProfileHistory.step, hq])
  exact hq.trans (hq'.symm.trans hp)

end Layered.Stateful.ProfileProvenance
