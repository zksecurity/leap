import Layered.Stateful.EvalPollSimQuote

/-! # The false-poll simulation as a relation on generated runs

`FalsePollSim own src R q a rest` says of a returning run from `q` to `rest` with value `a`: when the cursor is legal
and every poll the run consumed answered `false`, the source call `src` returns a value related to `a` by `R`. A body is
simulated by stating `MBodySpec spec (FalsePollSim own src R)` of its local body; the combinators below compose the
statement along binds, lifted steps, embedded bodies, group-internal calls and conditionals, splitting the consumed
prefix, the legality of the suffix and the false polls once. Every other reply stays unrestricted. -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement

/-- A run from `q` to `rest` with value `a` simulates `src` up to `R` on a legal cursor whose consumed polls answered
`false`. -/
def FalsePollSim (own : Option InputId) {α β : Type} (src : Result β) (R : α → β → Prop)
    (q : Cursor pureSignature) (a : α) (rest : Cursor pureSignature) : Prop :=
  AllReplies (LegalReply pureClosures own) q → (∀ u, q = u ++ rest → AllFalsePolls u) →
    ∃ b, src = .ok b ∧ R a b

/-- A bind returns what its continuation returns at the value its first step returns. -/
theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β} (hx : x = .ok a)
    (hf : f a = .ok y) : Aeneas.Std.bind x f = .ok y := by
  rw [hx, bind_ok, hf]

/-- A simulation up to `R` is one up to any weaker relation. -/
theorem FalsePollSim.mono {own : Option InputId} {α β : Type} {src : Result β} {R R' : α → β → Prop}
    {q rest : Cursor pureSignature} {a : α} (h : FalsePollSim own src R q a rest) (hR : ∀ a b, R a b → R' a b) :
    FalsePollSim own src R' q a rest := fun legal hfalse =>
  let ⟨b, hb, hr⟩ := h legal hfalse
  ⟨b, hb, hR a b hr⟩

section Combinators

variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A sequence simulates the source bind when its first part does and its continuation does at every related
value. The consumed prefix is split at the first part's return. -/
theorem FalsePollSim.bind (hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid)
    {α β α' β' : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {src : Result α'} {k : α' → Result β'} {R : α → α' → Prop} {R' : β → β' → Prop}
    (hm : MBodySpec spec (FalsePollSim own src R) m)
    (hg : ∀ a a', R a a' → MBodySpec spec (FalsePollSim own (k a') R') (g a)) :
    MBodySpec spec (FalsePollSim own (Aeneas.Std.bind src k) R') (m.bind g) := by
  intro callCore hcalls q y rest run legal hfalse
  obtain ⟨a, mid, front, back⟩ := MBody.evalWith_bind_ok run
  have consumed : ∀ j x q w mid, callCore j x q = .ok (w, mid) → ∃ u, q = u ++ mid :=
    fun j x q w mid h => hpre j x q w mid (hcalls j x q w mid h)
  obtain ⟨u₁, pre₁⟩ := member_prefix consumed _ _ front
  have cuts := allFalsePolls_split hfalse ⟨u₁, pre₁⟩ (member_prefix consumed _ _ back)
  obtain ⟨a', hsrc, hR⟩ := hm callCore hcalls q a mid front legal cuts.1
  obtain ⟨b, hk, hR'⟩ := hg a a' hR callCore hcalls mid y rest back (allReplies_suffix (pre₁ ▸ legal)) cuts.2
  exact ⟨b, by rw [hsrc, bind_ok]; exact hk, hR'⟩

/-- A lifted source step is simulated by the same step at a related value. -/
theorem FalsePollSim.lift {α α' : Type} {v : Result α} {v' : Result α'} {R : α → α' → Prop}
    (h : ∀ a, v = .ok a → ∃ a', v' = .ok a' ∧ R a a') :
    MBodySpec spec (FalsePollSim own v' R) (MBody.lift (I := I) (In := In) (Out := Out) v) :=
  (MBodySpec.lift v).mono fun _ a _ ha _ _ => h a ha.1

/-- A lifted source step followed by a continuation: the continuation at the step's value simulates the source. -/
theorem FalsePollSim.lift_bind {α β β' : Type} {v : Result α} {g : α → MBody pureSignature I In Out β}
    {src : Result β'} {R : β → β' → Prop}
    (h : ∀ a, v = .ok a → MBodySpec spec (FalsePollSim own src R) (g a)) :
    MBodySpec spec (FalsePollSim own src R) ((MBody.lift v).bind g) :=
  MBodySpec.lift_bind h

/-- An embedded body simulates the source when its own runs do. -/
theorem FalsePollSim.ofBody {α β : Type} {b : Body pureSignature α} {src : Result β} {R : α → β → Prop}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → FalsePollSim own src R q a rest) :
    MBodySpec spec (FalsePollSim own src R) (MBody.ofBody b) :=
  MBodySpec.ofBody h

/-- A group-internal call is simulated by its member's specification. -/
theorem FalsePollSim.call {β : Type} {j : I} {x : In j} {src : Result β} {R : Out j → β → Prop}
    (h : ∀ q w mid, spec j x q w mid → FalsePollSim own src R q w mid) :
    MBodySpec spec (FalsePollSim own src R) (MBody.call j x) :=
  (MBodySpec.call j x).mono h

/-- A conditional is simulated when each branch is. -/
theorem FalsePollSim.dite {β β' : Type} {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} {src : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, MBodySpec spec (FalsePollSim own src R) (t hp))
    (he : ∀ hp, MBodySpec spec (FalsePollSim own src R) (e hp)) :
    MBodySpec spec (FalsePollSim own src R) (_root_.dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

/-- A conditional is simulated by the source conditional on the same proposition when each branch is simulated by
the matching source branch. -/
theorem FalsePollSim.ite {β β' : Type} {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} {a b : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, MBodySpec spec (FalsePollSim own a R) (t hp))
    (he : ∀ hp, MBodySpec spec (FalsePollSim own b R) (e hp)) :
    MBodySpec spec (FalsePollSim own (if p then a else b) R) (_root_.dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp, ite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp, ite_eq_right hp]; exact he hp

end Combinators

section BodyCombinators

variable {own : Option InputId}

/-- A body simulates `src` up to `R` when each of its returning runs does. -/
def BodySim (own : Option InputId) {α β : Type} (b : Body pureSignature α) (src : Result β) (R : α → β → Prop) :
    Prop :=
  CoreSpec (FalsePollSim own src R) (b.eval b.entry)

/-- A sequence of bodies simulates the source bind when its first part does and its continuation does at every
related value. -/
theorem BodySim.bind {α β α' β' : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {src : Result α'} {k : α' → Result β'} {R : α → α' → Prop} {R' : β → β' → Prop}
    (hb : BodySim own b src R) (hg : ∀ a a', R a a' → BodySim own (g a) (k a') R') :
    BodySim own (b.bind g) (Aeneas.Std.bind src k) R' := by
  intro q y rest run legal hfalse
  obtain ⟨a, mid, front, back⟩ := body_bind_ok run
  obtain ⟨u₁, pre₁⟩ := body_prefix _ _ front
  have cuts := allFalsePolls_split hfalse ⟨u₁, pre₁⟩ (body_prefix _ _ back)
  obtain ⟨a', hsrc, hR⟩ := hb q a mid front legal cuts.1
  obtain ⟨c, hk, hR'⟩ := hg a a' hR mid y rest back (allReplies_suffix (pre₁ ▸ legal)) cuts.2
  exact ⟨c, by rw [hsrc, bind_ok]; exact hk, hR'⟩

/-- A lifted source step is simulated by the same step at a related value. -/
theorem BodySim.lift {α α' : Type} {v : Result α} {v' : Result α'} {R : α → α' → Prop}
    (h : ∀ a, v = .ok a → ∃ a', v' = .ok a' ∧ R a a') :
    BodySim own (Body.lift v) v' R := by
  intro q a rest run _ _
  exact h a (body_lift_ok run).1

/-- A lifted source step followed by a continuation: the continuation at the step's value simulates the source. -/
theorem BodySim.lift_bind {α β β' : Type} {v : Result α} {g : α → Body pureSignature β}
    {src : Result β'} {R : β → β' → Prop}
    (h : ∀ a, v = .ok a → BodySim own (g a) src R) :
    BodySim own ((Body.lift v).bind g) src R := by
  intro q y rest run
  obtain ⟨a, hv, back⟩ := body_bind_lift_ok run
  exact h a hv q y rest back

/-- A body whose runs on their exact consumed cursor simulate `src` simulates it on every cursor. -/
theorem BodySim.of_cut {α β : Type} {b : Body pureSignature α} {src : Result β} {R : α → β → Prop}
    (h : ∀ used a, AllReplies (LegalReply pureClosures own) used → b.eval b.entry used = .ok (a, []) →
      AllFalsePolls used → ∃ c, src = .ok c ∧ R a c) :
    BodySim own b src R := by
  intro q a rest run legal hfalse
  obtain ⟨used, hq, legalUsed, exact⟩ := eval_to_consumed b legal run
  exact h used a legalUsed exact (hfalse used hq)

/-- A conditional is simulated when each branch is. -/
theorem BodySim.dite {β β' : Type} {p : Prop} [Decidable p] {t : p → Body pureSignature β}
    {e : ¬p → Body pureSignature β} {src : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, BodySim own (t hp) src R) (he : ∀ hp, BodySim own (e hp) src R) :
    BodySim own (_root_.dite p t e) src R := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

/-- A conditional body is simulated by the source conditional on the same proposition when each branch is simulated
by the matching source branch. -/
theorem BodySim.ite {β β' : Type} {p : Prop} [Decidable p] {t : p → Body pureSignature β}
    {e : ¬p → Body pureSignature β} {a b : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, BodySim own (t hp) a R) (he : ∀ hp, BodySim own (e hp) b R) :
    BodySim own (_root_.dite p t e) (if p then a else b) R := by
  by_cases hp : p
  · rw [dite_eq_left hp, ite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp, ite_eq_right hp]; exact he hp

end BodyCombinators

/-! ### Success: the polls an accepted run consumed answered `false` -/

/-- A run from `q` to `rest` with value `a` that `accept` holds of, on a legal cursor, consumed only `false` polls and
returns a value `ready` holds of. -/
def SuccessPolls (own : Option InputId) {α : Type} (accept ready : α → Prop) (q : Cursor pureSignature) (a : α)
    (rest : Cursor pureSignature) : Prop :=
  AllReplies (LegalReply pureClosures own) q → accept a → (∀ u, q = u ++ rest → AllFalsePolls u) ∧ ready a

/-- On an accepted run, the false-poll simulation of the same run gives the source call, and the run's value is
ready. -/
theorem FalsePollSim.accepted {own : Option InputId} {α β : Type} {src : Result β} {R : α → β → Prop}
    {accept ready : α → Prop} {q rest : Cursor pureSignature} {a : α}
    (sim : FalsePollSim own src R q a rest) (success : SuccessPolls own accept ready q a rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (accepted : accept a) :
    ∃ b, src = .ok b ∧ R a b ∧ ready a :=
  let ⟨polls, done⟩ := success legal accepted
  let ⟨b, hb, hr⟩ := sim legal polls
  ⟨b, hb, hr, done⟩

/-- A body that reads no cancellation poll consumes only `false` polls. -/
theorem allFalsePolls_of_quiet {α : Type} {b : Body pureSignature α}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll)) {q rest : Cursor pureSignature} {a : α}
    (run : b.eval b.entry q = .ok (a, rest)) : ∀ u, q = u ++ rest → AllFalsePolls u := by
  obtain ⟨pre, cut, noPoll⟩ := quiet.eval_consumed run
  intro u hu
  have same : u = pre := List.append_cancel_right (hu.symm.trans cut)
  subst same
  intro r hr tok b' tok' tk hreq
  exact absurd (congrArg ReplyAt.site hreq) (noPoll r hr)

section SuccessCombinators

variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- An accepted sequence whose refusals propagate: an accepted value of the continuation needs an accepted first part,
whose ready value and legal remaining cursor start the continuation; the two consumed cuts compose. -/
theorem SuccessPolls.bind (hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid)
    {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {accept₁ ready₁ : α → Prop} {accept₂ ready₂ : β → Prop}
    (hm : MBodySpec spec (SuccessPolls own accept₁ ready₁) m)
    (hg : ∀ a, ready₁ a → MBodySpec spec (SuccessPolls own accept₂ ready₂) (g a))
    (hbad : ∀ a, ¬ accept₁ a → MBodySpec spec (fun _ y _ => ¬ accept₂ y) (g a)) :
    MBodySpec spec (SuccessPolls own accept₂ ready₂) (m.bind g) := by
  intro callCore hcalls q y rest run legal accepted
  obtain ⟨a, mid, front, back⟩ := MBody.evalWith_bind_ok run
  have consumed : ∀ j x q w mid, callCore j x q = .ok (w, mid) → ∃ u, q = u ++ mid :=
    fun j x q w mid h => hpre j x q w mid (hcalls j x q w mid h)
  obtain ⟨u₁, pre₁⟩ := member_prefix consumed _ _ front
  obtain ⟨u₂, pre₂⟩ := member_prefix consumed _ _ back
  by_cases first : accept₁ a
  · obtain ⟨false₁, ready⟩ := hm callCore hcalls q a mid front legal first
    obtain ⟨false₂, done⟩ := hg a ready callCore hcalls mid y rest back (allReplies_suffix (pre₁ ▸ legal)) accepted
    refine ⟨fun u hu => ?_, done⟩
    have same : u = u₁ ++ u₂ :=
      List.append_cancel_right (hu.symm.trans (by rw [pre₁, pre₂, List.append_assoc]))
    subst same
    exact allFalsePolls_append.mpr ⟨false₁ u₁ pre₁, false₂ u₂ pre₂⟩
  · exact absurd accepted (hbad a first callCore hcalls mid y rest back)

/-- A lifted step consumes nothing; its readiness is proved at its value. -/
theorem SuccessPolls.lift {α : Type} {v : Result α} {accept ready : α → Prop}
    (h : ∀ a, v = .ok a → accept a → ready a) :
    MBodySpec spec (SuccessPolls own accept ready) (MBody.lift (I := I) (In := In) (Out := Out) v) :=
  (MBodySpec.lift v).mono fun q a rest ha _ accepted => ⟨fun u hu => (by
    have same : u = [] := List.append_cancel_right (hu.symm.trans (by rw [ha.2, List.nil_append]))
    subst same
    exact fun _ h => nomatch h), h a ha.1 accepted⟩

/-- A lifted step followed by a continuation is accepted when the continuation is at the step's value. -/
theorem SuccessPolls.lift_bind {α β : Type} {v : Result α} {g : α → MBody pureSignature I In Out β}
    {accept ready : β → Prop} (h : ∀ a, v = .ok a → MBodySpec spec (SuccessPolls own accept ready) (g a)) :
    MBodySpec spec (SuccessPolls own accept ready) ((MBody.lift v).bind g) :=
  MBodySpec.lift_bind h

/-- An embedded body is accepted when its own runs are. -/
theorem SuccessPolls.ofBody {α : Type} {b : Body pureSignature α} {accept ready : α → Prop}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → SuccessPolls own accept ready q a rest) :
    MBodySpec spec (SuccessPolls own accept ready) (MBody.ofBody b) :=
  MBodySpec.ofBody h

/-- An embedded body that reads no cancellation poll consumes only `false` polls; its readiness is proved
separately. -/
theorem SuccessPolls.quiet {α : Type} {b : Body pureSignature α} {accept ready : α → Prop}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → AllReplies (LegalReply pureClosures own) q → accept a →
      ready a) :
    MBodySpec spec (SuccessPolls own accept ready) (MBody.ofBody b) :=
  SuccessPolls.ofBody fun q a rest run legal accepted =>
    ⟨allFalsePolls_of_quiet quiet run, h q a rest run legal accepted⟩

/-- A group-internal call is accepted by its member's specification. -/
theorem SuccessPolls.call {j : I} {x : In j} {accept ready : Out j → Prop}
    (h : ∀ q w mid, spec j x q w mid → SuccessPolls own accept ready q w mid) :
    MBodySpec spec (SuccessPolls own accept ready) (MBody.call j x) :=
  (MBodySpec.call j x).mono h

/-- A conditional is accepted when each branch is. -/
theorem SuccessPolls.dite {β : Type} {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} {accept ready : β → Prop}
    (ht : ∀ hp, MBodySpec spec (SuccessPolls own accept ready) (t hp))
    (he : ∀ hp, MBodySpec spec (SuccessPolls own accept ready) (e hp)) :
    MBodySpec spec (SuccessPolls own accept ready) (_root_.dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

end SuccessCombinators

section BodySuccess

variable {own : Option InputId}

/-- A body whose returning runs are accepted as `SuccessPolls` states. -/
def BodySuccess (own : Option InputId) {α : Type} (b : Body pureSignature α) (accept ready : α → Prop) : Prop :=
  CoreSpec (SuccessPolls own accept ready) (b.eval b.entry)

/-- A body whose returning runs `refuse` rejects. -/
def BodyRefuses {α : Type} (b : Body pureSignature α) (accept : α → Prop) : Prop :=
  CoreSpec (fun _ y _ => ¬ accept y) (b.eval b.entry)

/-- An accepted sequence of bodies whose refusals propagate. -/
theorem BodySuccess.bind {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {accept₁ ready₁ : α → Prop} {accept₂ ready₂ : β → Prop}
    (hb : BodySuccess own b accept₁ ready₁) (hg : ∀ a, ready₁ a → BodySuccess own (g a) accept₂ ready₂)
    (hbad : ∀ a, ¬ accept₁ a → BodyRefuses (g a) accept₂) :
    BodySuccess own (b.bind g) accept₂ ready₂ := by
  intro q y rest run legal accepted
  obtain ⟨a, mid, front, back⟩ := body_bind_ok run
  obtain ⟨u₁, pre₁⟩ := body_prefix _ _ front
  obtain ⟨u₂, pre₂⟩ := body_prefix _ _ back
  by_cases first : accept₁ a
  · obtain ⟨false₁, ready⟩ := hb q a mid front legal first
    obtain ⟨false₂, done⟩ := hg a ready mid y rest back (allReplies_suffix (pre₁ ▸ legal)) accepted
    refine ⟨fun u hu => ?_, done⟩
    have same : u = u₁ ++ u₂ :=
      List.append_cancel_right (hu.symm.trans (by rw [pre₁, pre₂, List.append_assoc]))
    subst same
    exact allFalsePolls_append.mpr ⟨false₁ u₁ pre₁, false₂ u₂ pre₂⟩
  · exact absurd accepted (hbad a first mid y rest back)

/-- A lifted step consumes nothing; its readiness is proved at its value. -/
theorem BodySuccess.lift {α : Type} {v : Result α} {accept ready : α → Prop}
    (h : ∀ a, v = .ok a → accept a → ready a) : BodySuccess own (Body.lift v) accept ready := by
  intro q a rest run _ accepted
  obtain ⟨hv, hq⟩ := body_lift_ok run
  subst hq
  refine ⟨fun u hu => ?_, h a hv accepted⟩
  have same : u = [] := List.append_cancel_right (hu.symm.trans (List.nil_append _).symm)
  subst same
  exact fun _ h => nomatch h

/-- A lifted step followed by a continuation is accepted when the continuation is at the step's value. -/
theorem BodySuccess.lift_bind {α β : Type} {v : Result α} {g : α → Body pureSignature β} {accept ready : β → Prop}
    (h : ∀ a, v = .ok a → BodySuccess own (g a) accept ready) :
    BodySuccess own ((Body.lift v).bind g) accept ready := by
  intro q y rest run
  obtain ⟨a, hv, back⟩ := body_bind_lift_ok run
  exact h a hv q y rest back

/-- A conditional body is accepted when each branch is. -/
theorem BodySuccess.dite {β : Type} {p : Prop} [Decidable p] {t : p → Body pureSignature β}
    {e : ¬p → Body pureSignature β} {accept ready : β → Prop}
    (ht : ∀ hp, BodySuccess own (t hp) accept ready) (he : ∀ hp, BodySuccess own (e hp) accept ready) :
    BodySuccess own (_root_.dite p t e) accept ready := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

/-- A lifted step rejects when its value does. -/
theorem BodyRefuses.lift {β : Type} {v : Result β} {accept : β → Prop} (h : ∀ y, v = .ok y → ¬ accept y) :
    BodyRefuses (Body.lift v) accept :=
  fun _ y _ run => h y (body_lift_ok run).1

/-- A lifted step followed by a continuation rejects when the continuation does at the step's value. -/
theorem BodyRefuses.lift_bind {α β : Type} {v : Result α} {g : α → Body pureSignature β} {accept : β → Prop}
    (h : ∀ a, v = .ok a → BodyRefuses (g a) accept) : BodyRefuses ((Body.lift v).bind g) accept := by
  intro q y rest run
  obtain ⟨a, hv, back⟩ := body_bind_lift_ok run
  exact h a hv q y rest back

end BodySuccess

end Layered.Stateful.EvalPollSim
