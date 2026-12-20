import LeapRefinement.Statement.ProfileOrigin
import LeapRefinement.Statement.PureHost

/-! Historical profile assignments in the single-session host. -/

namespace Layered.Stateful.SessionProfile

open Leap.Statement

variable {P : Type} (requested : Call → P)

/-- Only a returned input constructor assigns a profile in a single session. -/
def effect (ev : Event) : ProfileEvent P :=
  match ev.call, ev.ret with
  | .newInput _, i => .create i (requested ev.call)
  | _, _ => .unchanged

private structure Valid (h : ProfileHistory P) (st : SimpleState) : Prop where
  assigned : h.Assigned st.nextInputId 0
  live : ∀ i x, st.inputs i = some x → i < st.nextInputId

variable {h : ProfileHistory P} {st pre post : SimpleState}

private theorem Valid.drops (v : Valid h st) (hd : st.AfterDrops pre) : Valid h pre := by
  obtain ⟨he, _, keep, _⟩ := hd
  exact ⟨he.symm ▸ v.assigned, fun i x hx => he.symm ▸ v.live i x (keep i x hx)⟩

private theorem Valid.update (v : Valid h st) {i : InputId} (hi : i < st.nextInputId)
    (x : Kernel.parse.Input) : Valid h (st.updateInput i x) := by
  refine ⟨v.assigned, ?_⟩
  intro j y hy
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact v.live j y (by simpa [SimpleState.updateInput, e] using hy)

private theorem Valid.create (v : Valid h st) (p : P) (x : Kernel.parse.Input) :
    Valid (h.step (.create st.nextInputId p)) (st.allocInput x) := by
  refine ⟨v.assigned.create p, ?_⟩
  intro j y hy
  by_cases e : j = st.nextInputId
  · subst j
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (v.live j y (by simpa [SimpleState.allocInput, e] using hy))

private theorem Valid.target (v : Valid h st) {c : Call} {args : SimpleArgs c}
    (ha : simpleArgsAt st c = some args) {i : InputId} (hi : c.targetInput = some i) :
    i < st.nextInputId := by
  cases c <;> simp only [Call.targetInput, Option.some.injEq, reduceCtorEq] at hi
  all_goals
    subst i
    simp only [simpleArgsAt, Option.bind_eq_some_iff, Bind.bind] at ha
    first
    | exact v.live _ _ ha
    | obtain ⟨x, hx, _⟩ := ha; exact v.live _ x hx

/-- At each return the previous assignments survive, receivers have a pre-call
assignment and fresh results have exactly the requested profile. -/
structure ReturnOK (h : ProfileHistory P) (ev : Event) : Prop where
  extendsHistory : h.Extends (h.step (effect requested ev))
  receiver : ∀ i, ev.call.targetInput = some i → ∃ p, h.input i = some p
  fresh : ev.call.targetInput = none → h.input ev.input = none ∧
    (h.step (effect requested ev)).input ev.input = some (requested ev.call)

private theorem Valid.step {prog : PureSessionProgram} {draws draws' : Draws} {ev : Event}
    (v : Valid h st) (hs : SimpleStep prog draws st ev post draws') :
    ReturnOK requested h ev ∧ Valid (h.step (effect requested ev)) post := by
  cases hs with
  | intro args q out staged ha _ _ leave =>
    have receiver : ∀ i, ev.call.targetInput = some i → ∃ p, h.input i = some p :=
      fun i hi => (v.assigned.1 i).mpr (v.target ha hi)
    obtain ⟨c, r⟩ := ev
    cases c <;> simp only [simpleLeaveState] at leave
    case newInput =>
      split at leave
      · rename_i he
        subst r
        cases Option.some.inj leave
        refine ⟨⟨v.assigned.create_extends _, receiver, fun _ => ⟨?_, ?_⟩⟩, v.create _ _⟩
        · change h.input st.nextInputId = none
          cases heq : h.input st.nextInputId with
          | none => rfl
          | some p => exact (Nat.lt_irrefl _ ((v.assigned.1 _).mp ⟨p, heq⟩)).elim
        · simp [effect, Event.input, ProfileHistory.step]
      · contradiction
    all_goals
      refine ⟨⟨.refl _, receiver, by simp [Call.targetInput]⟩, ?_⟩
    case checkpoint =>
      obtain ⟨x, raw⟩ := out
      have vu := v.update (v.target ha rfl) x
      cases raw <;> cases r <;> simp only at leave
      all_goals try contradiction
      all_goals split at leave
      all_goals try contradiction
      all_goals cases Option.some.inj leave; exact ⟨vu.assigned, vu.live⟩
    all_goals cases Option.some.inj leave
    case inspect.refl => exact v
    all_goals
      have vu := v.update (v.target ha rfl) out
      exact ⟨vu.assigned, vu.live⟩

private theorem returns {prog : PureSessionProgram} {draws : Draws} {tr : Transcript}
    (hs : SimpleSteps prog st draws tr) (v : Valid h st) {j : Nat} {ev : Event}
    (he : tr[j]? = some ev) :
    ReturnOK requested ((tr.take j).foldl (fun a e => a.step (effect requested e)) h) ev := by
  induction hs generalizing h j with
  | nil => simp at he
  | cons hd step _ ih =>
    obtain ⟨ok, next⟩ := (v.drops hd).step requested step
    cases j with
    | zero => cases Option.some.inj he; exact ok
    | succ j => exact ih next he

theorem return_ok {prog : PureSessionProgram} {tr : Transcript}
    (hrun : SimpleHost.RunsOf prog tr) {j : Nat} {ev : Event} (he : tr[j]? = some ev) :
    ReturnOK requested (ProfileHistory.atPrefix (effect requested) tr j) ev :=
  returns requested hrun ⟨ProfileHistory.assigned_empty, fun _ _ he => nomatch he⟩ he

theorem extends_history {prog : PureSessionProgram} {tr : Transcript}
    (hrun : SimpleHost.RunsOf prog tr) (j : Nat) (hj : j < tr.length) :
    (ProfileHistory.atPrefix (effect requested) tr j).Extends
      (ProfileHistory.atPrefix (effect requested) tr (j + 1)) := by
  have he := List.getElem?_eq_getElem hj
  rw [ProfileHistory.atPrefix_succ _ _ he]
  exact (return_ok requested hrun he).extendsHistory

/-- The creating return is unique even if two calls request the same profile. -/
theorem unique_creator {prog : PureSessionProgram} {tr : Transcript}
    (hrun : SimpleHost.RunsOf prog tr) {n : Nat} (hn : n ≤ tr.length)
    {i : InputId} {p : P} (hp : (ProfileHistory.atPrefix (effect requested) tr n).input i = some p) :
    ProfileHistory.UniqueSite fun j => j < n ∧
      ∃ threads, tr[j]? = some (⟨.newInput threads, i⟩ : Event) := by
  have hs := extends_history requested hrun
  obtain ⟨j, ⟨hj, _, ⟨c, r⟩, he, hor⟩, _⟩ :=
    ProfileHistory.input_origin (effect requested) tr hs hn hp
  have created : ∃ threads, tr[j]? = some (⟨.newInput threads, i⟩ : Event) := by
    cases c <;> simp [effect] at hor
    obtain ⟨rfl, _⟩ := hor
    exact ⟨_, he⟩
  have ordered : ∀ a b, a < b → b < n → ∀ t u,
      tr[a]? = some (⟨.newInput t, i⟩ : Event) →
      tr[b]? = some (⟨.newInput u, i⟩ : Event) → False := by
    intro a b hab hb t u ha hu
    have old := (return_ok requested hrun ha).fresh rfl
    have new := (return_ok requested hrun hu).fresh rfl
    have hm := ProfileHistory.extends_between (effect requested) tr hs
      (Nat.succ_le_of_lt hab) (Nat.le_trans hb.le hn)
    rw [ProfileHistory.atPrefix_succ _ _ ha] at hm
    cases new.1.symm.trans (hm.1 i _ old.2)
  refine ⟨j, ⟨hj, created⟩, ?_⟩
  obtain ⟨t, ht⟩ := created
  rintro k ⟨hk, u, hu⟩
  rcases Nat.lt_trichotomy k j with h | h | h
  · exact (ordered k j h hj u t hu ht).elim
  · exact h
  · exact (ordered j k h hk t u ht hu).elim

end Layered.Stateful.SessionProfile
