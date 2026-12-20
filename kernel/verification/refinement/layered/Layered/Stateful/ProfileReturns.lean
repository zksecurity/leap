import Layered.Stateful.DagSim
import Layered.Stateful.ProfileFreeze

/-! Profile effects of multi-process returns and uniqueness of the allocating return. -/

namespace Layered.Stateful.ProfileProvenance

open Aeneas.Std Leap.Statement Leap.Statement.MultiProcess

variable {P : Type}

/-- Read the requested profile only on creators. Thaw inherits from the frozen handle. -/
def returnEffect (requested : MultiProcess.Call → P) (ev : MultiProcess.Event) : ProfileEvent P :=
  match ev.call, ev.ret with
  | .session (.newInput _), i => .create i (requested ev.call)
  | .newRoot _, i => .create i (requested ev.call)
  | .loadBootstrapMapped .., .Ok i => .create i (requested ev.call)
  | .loadBootstrapMappedRoot .., .Ok i => .create i (requested ev.call)
  | .thaw f _, i => .thaw f i
  | .freeze i, .Ok f => .freeze i f
  | _, _ => .unchanged

variable (requested : MultiProcess.Call → P)

theorem returnEffect_alloc (ev : MultiProcess.Event) (i : InputId) :
    ((∃ p, returnEffect requested ev = .create i p) ∨
      (∃ f, returnEffect requested ev = .thaw f i)) ↔
      IsAllocEventM6 ev ∧ ev.input? = some i := by
  rcases ev with ⟨c, r⟩
  cases c <;> simp [returnEffect, IsAllocEventM6, MultiProcess.Event.input?]
  case session c => cases c <;> simp
  all_goals cases r <;> simp

theorem returnEffect_freeze (ev : MultiProcess.Event) (i : InputId) (f : FrozenId) :
    returnEffect requested ev = .freeze i f ↔ ev = ⟨.freeze i, .Ok f⟩ := by
  rcases ev with ⟨c, r⟩
  cases c <;> simp [returnEffect]
  case session c => cases c <;> simp
  all_goals cases r <;> simp

/-- Uniqueness concerns the return itself, including any later return that would
write the same value. The simulation excludes reallocation after an input use. -/
theorem unique_input_return {F W ms ren kAt k tr}
    (sim : DagTraceSimAt F W ms ren kAt k tr)
    (hs : ∀ j, j < tr.length → (ProfileHistory.atPrefix (returnEffect requested) tr j).Extends
      (ProfileHistory.atPrefix (returnEffect requested) tr (j + 1)))
    {n : Nat} (hn : n ≤ tr.length) {i : InputId} {p : P}
    (hp : (ProfileHistory.atPrefix (returnEffect requested) tr n).input i = some p) :
    ProfileHistory.UniqueSite fun j => j < n ∧
      ∃ ev, tr[j]? = some ev ∧ IsAllocEventM6 ev ∧ ev.input? = some i := by
  obtain ⟨j, ⟨hj, _, ev, he, hor⟩, _⟩ :=
    ProfileHistory.input_origin (returnEffect requested) tr hs hn hp
  have ha := (returnEffect_alloc requested ev i).mp (by
    rcases hor with h | ⟨f, h, _⟩
    · exact .inl ⟨p, h⟩
    · exact .inr ⟨f, h⟩)
  refine ⟨j, ⟨hj, ev, he, ha⟩, ?_⟩
  rintro l ⟨_, ev', he', ha', hi'⟩
  rcases Nat.lt_trichotomy l j with h | h | h
  · exact (sim.2.1 i l j ev' ev h he' he hi' ha.2 ha.1).elim
  · exact h
  · exact (sim.2.1 i j l ev ev' h he he' ha.2 hi' ha').elim

/-- A thaw inherits the profile of the same freeze that supplies its declaration history. -/
theorem thaw_return {tr : MultiProcess.Transcript} {i : Nat} {f : FrozenId}
    {threads : NonZeroUsize} {dst : InputId} {p : P}
    (hs : ∀ j, j < tr.length → (ProfileHistory.atPrefix (returnEffect requested) tr j).Extends
      (ProfileHistory.atPrefix (returnEffect requested) tr (j + 1)))
    (hlive : ∀ j x g, tr[j]? = some (⟨.freeze x, .Ok g⟩ : MultiProcess.Event) →
      ∃ q, (ProfileHistory.atPrefix (returnEffect requested) tr j).input x = some q)
    (hev : tr[i]? = some (⟨.thaw f threads, dst⟩ : MultiProcess.Event))
    (hp : (ProfileHistory.atPrefix (returnEffect requested) tr i).frozen f = some p) :
    ∃ j src, freezeSite tr i f = some (j, src) ∧
      (ProfileHistory.atPrefix (returnEffect requested) tr j).input src = some p ∧
      (ProfileHistory.atPrefix (returnEffect requested) tr (i + 1)).input dst = some p := by
  have hi := (List.getElem?_eq_some_iff.mp hev).1.le
  obtain ⟨j, src, hsite⟩ := freeze_site_exists (returnEffect requested)
    (fun ev x g => (returnEffect_freeze requested ev x g).mp) hs hi hp
  have hsrc := frozen_source (returnEffect requested) (fun _ _ => rfl) hs hlive hi hsite hp
  exact ⟨j, src, hsite, hsrc, thaw_source (returnEffect requested) (fun _ _ => rfl)
    (fun _ _ _ => rfl) hs hsite hev hsrc⟩

end Layered.Stateful.ProfileProvenance
