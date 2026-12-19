module

public import LeapRefinement.Host.BodyComposition
public import LeapRefinement.Statement.PureHost

/-! Reasoning about one returning run of a pure body: the legality of its cursor as a per-reply predicate, its
result at a fixed cursor (`atCursor`), the prefix it consumes, and forward steps through a local body's binds and
conditionals. A source proof about an extracted function replays on the function's pure member with these steps in
place of `bind_eq_ok`. -/

@[expose] public section

namespace Leap.Host.PureRun

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- A reply obeying its site's rule under the simple host at some reply state, for the public input `owner` the
call targets (fixed per public call and per nested run). The evaluator's sites neither read nor change the reply
state, so a per-reply predicate is their legality. A specification states it of its whole input cursor, including
replies its own run does not consume: every entry of a pure body consumes its whole cursor under the rules, and a
suffix of a legal cursor is legal. -/
def LegalReply (c : PureClosures) (owner : Option InputId) (r : ReplyAt pureSignature) : Prop :=
  ∃ σ σ', ReplyOK c owner σ r σ'

/-- A cursor obeying the simple host's rules from some reply state is legal reply by reply. This discharges the
whole-cursor legality premise at each entry of a pure body: a public step's cursor, a worker's run (`waitOk`) and a
caught closure's run (`catchOk`) each come with `SimpleReplies` of their whole cursor. -/
theorem SimpleReplies.allLegal {c : PureClosures} {owner : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature} (h : SimpleReplies c owner σ q σ') : AllReplies (LegalReply c owner) q := by
  induction q generalizing σ with
  | nil => intro r hr; cases hr
  | cons r q ih =>
    cases h with
    | cons hr hq =>
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨_, _, hr⟩
      · exact ih hq r' hr'

/-- A core's result at a fixed cursor. -/
noncomputable def atCursor {A B : Type} (fn : A → Core pureSignature B) (q : Cursor pureSignature) (a : A) :
    Result B :=
  Std.bind (fn a q) fun p => ok p.1

theorem atCursor_of {A B : Type} {fn : A → Core pureSignature B} {q mid : Cursor pureSignature} {a : A} {b : B}
    (h : fn a q = ok (b, mid)) : atCursor fn q a = ok b := by
  unfold atCursor; rw [h, bind_ok]

theorem of_atCursor {A B : Type} {fn : A → Core pureSignature B} {q : Cursor pureSignature} {a : A} {b : B}
    (h : atCursor fn q a = ok b) : ∃ mid, fn a q = ok (b, mid) := by
  unfold atCursor at h
  obtain ⟨⟨b', mid⟩, h1, h2⟩ := bind_eq_ok h
  cases Result.ok_injective h2
  exact ⟨mid, h1⟩

theorem allReplies_suffix {P : ReplyAt pureSignature → Prop} {u q : Cursor pureSignature}
    (h : AllReplies P (u ++ q)) : AllReplies P q :=
  fun r hr => h r (List.mem_append_right _ hr)

theorem pureCore_ok {α : Type} {x y : α} {q mid : Cursor pureSignature}
    (h : pureCore x q = ok (y, mid)) : mid = q := by
  unfold pureCore at h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- A loop of steps that each consume a prefix consumes a prefix. -/
theorem repeat_prefix {F α : Type} (step : F → Core pureSignature (Sum α F))
    (hstep : ∀ f q x mid, step f q = ok (x, mid) → ∃ u, q = u ++ mid) :
    ∀ f q a rest, repeatCore step f q = ok (a, rest) → ∃ u, q = u ++ rest := by
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, mid⟩, h, run⟩ := bind_eq_ok run
  obtain ⟨u₁, rfl⟩ := hstep _ _ _ _ h
  cases op with
  | inl out =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨u₁, rfl⟩
  | inr g =>
    obtain ⟨u₂, rfl⟩ := ih g mid a rest run
    exact ⟨u₁ ++ u₂, by rw [List.append_assoc]⟩

/-- A returning run of a body consumes a prefix of its cursor. -/
theorem body_prefix {α : Type} (b : Body pureSignature α) (f : b.Frame) {q rest : Cursor pureSignature} {a : α}
    (h : b.eval f q = ok (a, rest)) : ∃ u, q = u ++ rest := by
  refine repeat_prefix b.step (fun f q x mid hs => ?_) f q a rest h
  unfold Body.step at hs
  cases hn : b.next f <;> rw [hn] at hs
  all_goals first
    | exact ⟨[], by rw [pureCore_ok hs]; rfl⟩
    | (obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
       obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hv
       exact ⟨[_], by rw [(Prod.mk.inj (Result.ok_injective e)).2.symm]; rfl⟩)
    | simp at hs

section Plain

variable {α β : Type} {g : α → Body pureSignature β} {q rest : Cursor pureSignature} {y : β}

/-- A body's result at a fixed cursor (`atCursor` for a body outside a group, taken with its arguments). -/
noncomputable def bodyAt (b : Body pureSignature α) (q : Cursor pureSignature) : Result α :=
  Std.bind (b.eval b.entry q) fun p => ok p.1

theorem bodyAt_of {b : Body pureSignature α} {a : α} (h : b.eval b.entry q = ok (a, rest)) : bodyAt b q = ok a := by
  unfold bodyAt; rw [h, bind_ok]

theorem of_bodyAt {b : Body pureSignature α} {a : α} (h : bodyAt b q = ok a) :
    ∃ mid, b.eval b.entry q = ok (a, mid) := by
  unfold bodyAt at h
  obtain ⟨⟨a', mid⟩, h1, h2⟩ := bind_eq_ok h
  cases Result.ok_injective h2
  exact ⟨mid, h1⟩

/-- A returning run of a sequence of bodies runs the first, then the continuation at its value. -/
theorem body_bind_ok {b : Body pureSignature α}
    (h : (b.bind g).eval (b.bind g).entry q = ok (y, rest)) :
    ∃ a mid, b.eval b.entry q = ok (a, mid) ∧ (g a).eval (g a).entry mid = ok (y, rest) := by
  have h' := (Body.bind_eval_ok_iff b g).1 h
  unfold bindCore at h'
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := bind_eq_ok h'
  exact ⟨a, mid, h1, h2⟩

/-- A returning lifted step returns its value and consumes nothing. -/
theorem body_lift_ok {v : Result α} {a : α}
    (h : (Body.lift v).eval (Body.lift v).entry q = ok (a, rest)) : v = ok a ∧ rest = q := by
  have h' : liftCore (σ := pureSignature) v q = ok (a, rest) := by rw [← Body.lift_eval]; exact h
  unfold liftCore at h'
  obtain ⟨x, hx, he⟩ := bind_eq_ok h'
  cases Prod.mk.inj (Result.ok_injective he) with
  | intro h1 h2 => subst h1; subst h2; exact ⟨hx, rfl⟩

/-- A returning site read takes exactly the next reply, at its site and argument. -/
theorem body_read_ok {k : pureSignature.Site} {arg : pureSignature.Arg k} {v : pureSignature.Reply k}
    (h : (Body.read k arg).eval (Body.read k arg).entry q = ok (v, rest)) : ∃ t, q = ⟨k, arg, v, t⟩ :: rest := by
  have h' : takeReply (σ := pureSignature) k arg q = ok (v, rest) := by rw [← Body.read_eval]; exact h
  exact (takeReply_ok_iff k arg v q rest).1 h'

/-- A lifted source step in a body: the source equation, and the rest of the run on the same cursor. -/
theorem body_bind_lift_ok {v : Result α}
    (h : ((Body.lift v).bind g).eval ((Body.lift v).bind g).entry q = ok (y, rest)) :
    ∃ a, v = ok a ∧ (g a).eval (g a).entry q = ok (y, rest) := by
  obtain ⟨a, mid, h1, h2⟩ := body_bind_ok h
  obtain ⟨hv, hq⟩ := body_lift_ok h1
  subst hq
  exact ⟨a, hv, h2⟩

/-- A run of a body conditional is the run of its taken branch. -/
theorem body_dite_pos {p : Prop} [Decidable p] {t : p → Body pureSignature β} {e : ¬p → Body pureSignature β}
    (hp : p) : (dite p t e).eval (dite p t e).entry q = (t hp).eval (t hp).entry q := by
  rw [dite_eq_left hp]

theorem body_dite_neg {p : Prop} [Decidable p] {t : p → Body pureSignature β} {e : ¬p → Body pureSignature β}
    (hp : ¬p) : (dite p t e).eval (dite p t e).entry q = (e hp).eval (e hp).entry q := by
  rw [dite_eq_right hp]

end Plain

section Local

variable {I : Type} {In Out : I → Type} {cc : ∀ i, In i → Core pureSignature (Out i)}

/-- A returning run of a local body consumes a prefix of its cursor, when its oracle's runs do. -/
theorem member_prefix {α : Type} (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (m : MBody pureSignature I In Out α) (f : m.Frame) {q rest : Cursor pureSignature} {a : α}
    (h : m.evalWith cc f q = ok (a, rest)) : ∃ u, q = u ++ rest := by
  refine repeat_prefix (m.stepWith cc) (fun f q x mid hs => ?_) f q a rest h
  unfold MBody.stepWith at hs
  cases hn : m.next f <;> rw [hn] at hs
  all_goals first
    | exact ⟨[], by rw [pureCore_ok hs]; rfl⟩
    | (obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
       obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hv
       exact ⟨[_], by rw [(Prod.mk.inj (Result.ok_injective e)).2.symm]; rfl⟩)
    | (obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
       obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hv
       exact ⟨u, by rw [(Prod.mk.inj (Result.ok_injective e)).2.symm]⟩)
    | simp at hs

variable {α β : Type} {g : α → MBody pureSignature I In Out β} {q rest : Cursor pureSignature} {y : β}

/-- A lifted source step: the source equation, and the rest of the run on the same cursor. -/
theorem bind_lift_ok {v : Result α}
    (h : ((MBody.lift v).bind g).evalWith cc ((MBody.lift v).bind g).entry q = ok (y, rest)) :
    ∃ a, v = ok a ∧ (g a).evalWith cc (g a).entry q = ok (y, rest) := by
  obtain ⟨a, mid, h1, h2⟩ := MBody.evalWith_bind_ok h
  obtain ⟨hv, hq⟩ := MBody.evalWith_lift_ok h1
  subst hq
  exact ⟨a, hv, h2⟩

/-- An embedded body: its run on a prefix, and the rest of the run after it. -/
theorem bind_body_ok {b : Body pureSignature α}
    (h : ((MBody.ofBody b).bind g).evalWith cc ((MBody.ofBody b).bind g).entry q = ok (y, rest)) :
    ∃ a mid, b.eval b.entry q = ok (a, mid) ∧ (g a).evalWith cc (g a).entry mid = ok (y, rest) := by
  obtain ⟨a, mid, h1, h2⟩ := MBody.evalWith_bind_ok h
  exact ⟨a, mid, MBody.evalWith_ofBody_ok h1, h2⟩

/-- A group-internal call: the oracle's run on a prefix, and the rest of the run after it. -/
theorem bind_call_ok {j : I} {x : In j} {g : Out j → MBody pureSignature I In Out β}
    (h : ((MBody.call j x).bind g).evalWith cc ((MBody.call j x).bind g).entry q = ok (y, rest)) :
    ∃ a mid, cc j x q = ok (a, mid) ∧ (g a).evalWith cc (g a).entry mid = ok (y, rest) := by
  obtain ⟨a, mid, h1, h2⟩ := MBody.evalWith_bind_ok h
  exact ⟨a, mid, MBody.evalWith_call_ok h1, h2⟩

/-- A run of a local conditional is the run of its taken branch. -/
theorem evalWith_dite_pos {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} (hp : p) :
    (dite p t e).evalWith cc (dite p t e).entry q = (t hp).evalWith cc (t hp).entry q := by
  rw [dite_eq_left hp]

theorem evalWith_dite_neg {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} (hp : ¬p) :
    (dite p t e).evalWith cc (dite p t e).entry q = (e hp).evalWith cc (e hp).entry q := by
  rw [dite_eq_right hp]

end Local


/-! ### Runs on a consumed slice of the cursor -/

/-- The finite step sequence of a returning loop. -/
inductive RepeatRuns {F α : Type} (step : F → Core pureSignature (Sum α F)) :
    F → Cursor pureSignature → α → Cursor pureSignature → Prop where
  | done {f q a rest} : step f q = ok (.inl a, rest) → RepeatRuns step f q a rest
  | more {f q g mid a rest} : step f q = ok (.inr g, mid) → RepeatRuns step g mid a rest → RepeatRuns step f q a rest

theorem RepeatRuns.of_repeat {F α : Type} (step : F → Core pureSignature (Sum α F)) :
    ∀ f q a rest, repeatCore step f q = ok (a, rest) → RepeatRuns step f q a rest := by
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, mid⟩, h, run⟩ := bind_eq_ok run
  cases op with
  | inl out =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .done h
  | inr g => exact .more h (ih g mid a rest run)

theorem RepeatRuns.repeat {F α : Type} {step : F → Core pureSignature (Sum α F)} {f q a rest}
    (h : RepeatRuns step f q a rest) : repeatCore step f q = ok (a, rest) := by
  induction h with
  | done hs => rw [repeatCore, hs, bind_ok]; rfl
  | more hs _ ih => rw [repeatCore, hs, bind_ok]; exact ih

/-- A loop of steps that each read only the front of the cursor runs the same on any other continuation of the part
it consumed. -/
theorem repeat_reframe {F α : Type} (step : F → Core pureSignature (Sum α F))
    (hstep : ∀ f q x mid, step f q = ok (x, mid) → ∃ u, q = u ++ mid ∧ ∀ c, step f (u ++ c) = ok (x, c))
    {f q a rest} (run : repeatCore step f q = ok (a, rest)) :
    ∃ u, q = u ++ rest ∧ ∀ c, repeatCore step f (u ++ c) = ok (a, c) := by
  have hr := RepeatRuns.of_repeat step f q a rest run
  clear run
  suffices ∃ u, q = u ++ rest ∧ ∀ c, RepeatRuns step f (u ++ c) a c by
    obtain ⟨u, hu, hc⟩ := this
    exact ⟨u, hu, fun c => (hc c).repeat⟩
  induction hr with
  | done hs =>
    obtain ⟨u, rfl, hc⟩ := hstep _ _ _ _ hs
    exact ⟨u, rfl, fun c => .done (hc c)⟩
  | more hs _ ih =>
    obtain ⟨u₁, rfl, hc₁⟩ := hstep _ _ _ _ hs
    obtain ⟨u₂, rfl, hc₂⟩ := ih
    refine ⟨u₁ ++ u₂, by rw [List.append_assoc], fun c => ?_⟩
    rw [List.append_assoc]
    exact .more (hc₁ (u₂ ++ c)) (hc₂ c)

/-- One step of a body reads at most the front reply. -/
theorem body_step_reframe {α : Type} (b : Body pureSignature α) (f : b.Frame) {q mid : Cursor pureSignature}
    {x : Sum α b.Frame} (hs : b.step f q = ok (x, mid)) :
    ∃ u, q = u ++ mid ∧ ∀ c, b.step f (u ++ c) = ok (x, c) := by
  unfold Body.step at hs ⊢
  cases hn : b.next f with
  | reduce g =>
    rw [hn] at hs
    dsimp only at hs ⊢
    unfold pureCore at hs ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact ⟨[], rfl, fun c => rfl⟩
  | read k a r =>
    rw [hn] at hs
    dsimp only at hs ⊢
    unfold bindCore at hs ⊢
    obtain ⟨⟨v, mid'⟩, hv, e⟩ := bind_eq_ok hs
    obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hv
    unfold pureCore at e ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
    refine ⟨[⟨k, a, v, t⟩], rfl, fun c => ?_⟩
    rw [List.singleton_append, (takeReply_ok_iff k a v _ c).2 ⟨t, rfl⟩, bind_ok]
    rfl
  | done v =>
    rw [hn] at hs
    dsimp only at hs ⊢
    unfold pureCore at hs ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact ⟨[], rfl, fun c => rfl⟩
  | fail e => rw [hn] at hs; simp at hs
  | unwind e => rw [hn] at hs; simp at hs
  | abort e => rw [hn] at hs; simp at hs
  | diverge => rw [hn] at hs; simp at hs

/-- A returning run of a body on `u ++ rest` that leaves `rest` returns the same on `u` alone. -/
theorem body_truncate {α : Type} (b : Body pureSignature α) {f : b.Frame} {u rest : Cursor pureSignature} {a : α}
    (h : b.eval f (u ++ rest) = ok (a, rest)) : b.eval f u = ok (a, []) := by
  obtain ⟨u', he, hr⟩ := repeat_reframe b.step (fun f q x mid hs => body_step_reframe b f hs) h
  have hu : u = u' := List.append_cancel_right he
  subst hu
  have := hr []
  rw [List.append_nil] at this
  exact this

/-- `bodyAt` on the part of the cursor a returning run consumed. -/
theorem bodyAt_truncate {α : Type} {b : Body pureSignature α} {u rest : Cursor pureSignature} {a : α}
    (h : b.eval b.entry (u ++ rest) = ok (a, rest)) : bodyAt b u = ok a :=
  bodyAt_of (body_truncate b h)

end Leap.Host.PureRun
