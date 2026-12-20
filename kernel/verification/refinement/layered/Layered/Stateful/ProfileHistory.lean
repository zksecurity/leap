import LeapRefinement.Statement.ProfileHistoryFacts
import Layered.Host.PureM6

/-! Binding the historical profile maps to the simple host's live objects. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Statement Layered.Host

variable {P : Type} (inputProfile : parse.Input → P)
  (frozenProfile : alloc.sync.Arc snapshot.thaw.Frozen → P)

/-- The session projection retains the number of frozen allocations of its enclosing process.
For a standalone session this number is zero. -/
structure SessionProfiles (h : ProfileHistory P) (st : SimpleState) (nf : Nat) : Prop where
  assigned : h.Assigned st.nextInputId nf
  inputs : ∀ i x, st.inputs i = some x → h.input i = some (inputProfile x)

namespace SessionProfiles

theorem empty : SessionProfiles inputProfile .empty .empty 0 :=
  ⟨ProfileHistory.assigned_empty, fun _ _ he => nomatch he⟩

variable {inputProfile} {h : ProfileHistory P} {st pre : SimpleState} {nf : Nat}

theorem afterDrops (hs : SessionProfiles inputProfile h st nf) (hd : st.AfterDrops pre) :
    SessionProfiles inputProfile h pre nf := by
  obtain ⟨hi, _, ins, _⟩ := hd
  exact ⟨hi.symm ▸ hs.assigned, fun i x hx => hs.inputs i x (ins i x hx)⟩

theorem create (hs : SessionProfiles inputProfile h st nf)
    {p : P} {x : parse.Input} (hp : inputProfile x = p) :
    SessionProfiles inputProfile (h.step (.create st.nextInputId p)) (st.allocInput x) nf := by
  subst p
  refine ⟨hs.assigned.create _, ?_⟩
  intro i y hy
  simp only [SimpleState.allocInput] at hy
  split at hy
  · rename_i hi
    cases hy
    simp [ProfileHistory.step, hi]
  · rename_i hi
    simpa [ProfileHistory.step, hi] using hs.inputs i y hy

theorem update (hs : SessionProfiles inputProfile h st nf) {i : InputId} {x y : parse.Input}
    (hx : st.inputs i = some x) (hp : inputProfile y = inputProfile x) :
    SessionProfiles inputProfile h (st.updateInput i y) nf := by
  refine ⟨hs.assigned, ?_⟩
  intro j z hz
  simp only [SimpleState.updateInput] at hz
  split at hz
  · rename_i hj
    cases hz
    rw [hj, hp]
    exact hs.inputs i x hx
  · exact hs.inputs j z hz

end SessionProfiles

/-- Every live object agrees with the profile recorded at creation. The counters include
consumed objects, whose ids cannot be allocated again. -/
structure ProfilesM6 (h : ProfileHistory P) (st : SimpleStateM6) : Prop where
  assigned : h.Assigned st.nextInputId st.nextFrozenId
  inputs : ∀ i x, st.inputs i = some x → h.input i = some (inputProfile x)
  frozens : ∀ f x, st.frozens f = some x → h.frozen f = some (frozenProfile x)

namespace ProfilesM6

theorem empty : ProfilesM6 inputProfile frozenProfile .empty .empty :=
  ⟨ProfileHistory.assigned_empty, (fun _ _ he => nomatch he), (fun _ _ he => nomatch he)⟩

variable {inputProfile frozenProfile} {h : ProfileHistory P} {st pre : SimpleStateM6}

theorem afterCallerOps (hs : ProfilesM6 inputProfile frozenProfile h st)
    (hd : st.AfterCallerOps pre) : ProfilesM6 inputProfile frozenProfile h pre := by
  obtain ⟨hi, _, _, hf, _, ins, _, _, frs, _⟩ := hd
  exact ⟨by rw [hi, hf]; exact hs.assigned, fun i x hx => hs.inputs i x (ins i x hx),
    fun f x hx => hs.frozens f x (frs f x hx)⟩

theorem session (hs : ProfilesM6 inputProfile frozenProfile h st) :
    SessionProfiles inputProfile h st.toSession st.nextFrozenId :=
  ⟨hs.assigned, hs.inputs⟩

theorem withSession (hs : ProfilesM6 inputProfile frozenProfile h st)
    {k : ProfileHistory P} {post : SimpleState}
    (hp : SessionProfiles inputProfile k post st.nextFrozenId) (hf : k.frozen = h.frozen) :
    ProfilesM6 inputProfile frozenProfile k (st.withSession post) :=
  ⟨hp.assigned, hp.inputs, fun f x hx => by rw [hf]; exact hs.frozens f x hx⟩

theorem create (hs : ProfilesM6 inputProfile frozenProfile h st)
    {p : P} {x : parse.Input} (hp : inputProfile x = p) :
    ProfilesM6 inputProfile frozenProfile (h.step (.create st.nextInputId p)) (st.allocInput x) :=
  hs.withSession (hs.session.create hp) rfl

theorem update (hs : ProfilesM6 inputProfile frozenProfile h st) {i : InputId} {x y : parse.Input}
    (hx : st.inputs i = some x) (hp : inputProfile y = inputProfile x) :
    ProfilesM6 inputProfile frozenProfile h (st.updateInput i y) :=
  hs.withSession (hs.session.update hx hp) rfl

theorem freeze (hs : ProfilesM6 inputProfile frozenProfile h st)
    {i : InputId} {x : parse.Input} {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    (hx : st.inputs i = some x) (hp : frozenProfile fr = inputProfile x) :
    ProfilesM6 inputProfile frozenProfile (h.step (.freeze i st.nextFrozenId))
      ((st.dropInput i).allocFrozen fr) := by
  have hi := hs.inputs i x hx
  refine ⟨hs.assigned.freeze ((hs.assigned.1 i).mp ⟨_, hi⟩), ?_, ?_⟩
  · intro j y hy
    simp only [SimpleStateM6.allocFrozen, SimpleStateM6.dropInput, MultiProcess.setFn] at hy
    split at hy
    · cases hy
    · exact hs.inputs j y hy
  · intro f y hy
    simp only [SimpleStateM6.allocFrozen, SimpleStateM6.dropInput, MultiProcess.setFn] at hy
    split at hy
    · rename_i hf
      cases hy
      simp [ProfileHistory.step, hf, hp, hi]
    · rename_i hf
      simpa [ProfileHistory.step, hf] using hs.frozens f y hy

theorem thaw (hs : ProfilesM6 inputProfile frozenProfile h st)
    {f : MultiProcess.FrozenId} {fr : alloc.sync.Arc snapshot.thaw.Frozen} {x : parse.Input}
    (hfr : st.frozens f = some fr) (hp : inputProfile x = frozenProfile fr) :
    ProfilesM6 inputProfile frozenProfile (h.step (.thaw f st.nextInputId)) (st.allocInput x) := by
  have hf := hs.frozens f fr hfr
  have he : h.step (.thaw f st.nextInputId) = h.step (.create st.nextInputId (frozenProfile fr)) := by
    simp only [ProfileHistory.step, hf]
  rw [he]
  exact hs.create hp

end ProfilesM6
end Layered.Stateful
