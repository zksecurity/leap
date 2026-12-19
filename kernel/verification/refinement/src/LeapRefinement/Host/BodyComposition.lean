module

public import LeapRefinement.Host.BodyPrefix

/-! Composition of finite body frames and their consuming equations. -/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Leap.Host.Occurrence

variable {σ : Signature} {source : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}

abbrev Body.lift {α : Type} (value : Result α) : Body σ α where
  Frame := Unit
  entry := ()
  next := fun _ =>
    match value.match with
    | .ok out => .done out
    | .vis (.fail error) _ => .fail error
    | .div => .diverge

abbrev Body.read (k : σ.Site) (arg : σ.Arg k) : Body σ (σ.Reply k) where
  Frame := Option (σ.Reply k)
  entry := none
  next
    | none => .read k arg some
    | some value => .done value

def Next.translate {F G α β : Type} (frame : F → G) (value : α → Next σ G β) :
    Next σ F α → Next σ G β
  | .reduce next => .reduce (frame next)
  | .read k arg resume => .read k arg (frame ∘ resume)
  | .done out => value out
  | .fail error => .fail error
  | .diverge => .diverge
  | .unwind error => .unwind error
  | .abort error => .abort error

def Body.bind {α β : Type} (first : Body σ α) (next : α → Body σ β) : Body σ β where
  Frame := Sum first.Frame ((value : α) × (next value).Frame)
  entry := .inl first.entry
  next
    | .inl frame => (first.next frame).translate .inl (fun value => .reduce (.inr ⟨value, (next value).entry⟩))
    | .inr ⟨value, frame⟩ => ((next value).next frame).translate (fun step => .inr ⟨value, step⟩) .done

theorem Body.lift_eval {α : Type} (value : Result α) :
    (Body.lift value).eval () = liftCore (σ := σ) value := by
  funext q
  cases value using Result.cases with
  | ret out =>
    change repeatCore (Body.lift (ok out)).step () q = _
    rw [repeatCore.eq_def]
    simp [Body.lift, Body.step, pureCore, liftCore, bind_ok]
  | vis event continuation =>
    cases event with
    | fail error =>
      have same : continuation = PEmpty.elim := by
        funext bad
        exact bad.elim
      subst continuation
      change (Body.lift (Result.fail error)).eval () q = _
      change repeatCore (Body.lift (Result.fail error : Result α)).step () q =
        liftCore (Result.fail error) q
      rw [repeatCore.eq_def]
      simp [Body.lift, Body.step, bind_fail, liftCore]
  | div =>
    change repeatCore (Body.lift (Result.div : Result α)).step () q = _
    rw [repeatCore.eq_def]
    simp [Body.lift, Body.step, bind_div, liftCore]

theorem Body.read_eval (k : σ.Site) (arg : σ.Arg k) :
    (Body.read k arg).eval none = takeReply (σ := σ) k arg := by
  funext q
  change repeatCore (Body.read k arg).step none q = _
  rw [repeatCore.eq_def]
  change Std.bind (Std.bind (takeReply (σ := σ) k arg q) _) _ = _
  rw [Std.bind_assoc]
  calc
    _ = Std.bind (takeReply (σ := σ) k arg q) Result.ok := by
      apply congrArg (Std.bind (takeReply (σ := σ) k arg q))
      funext ⟨reply, rest⟩
      change Std.bind (ok ((.inr (some reply) : Sum (σ.Reply k) (Option (σ.Reply k))), rest)) _ = _
      rw [bind_ok]
      change repeatCore (Body.read k arg).step (some reply) rest = _
      rw [repeatCore.eq_def]
      simp [Body.read, Body.step, pureCore, bind_ok]
    _ = _ := Aeneas.Std.bind_pure _

private abbrev BindFrame {α β : Type} (b : Body σ α) (g : α → Body σ β) := (b.bind g).Frame

private def moveFirst {α β : Type} {b : Body σ α} (g : α → Body σ β) :
    Sum α b.Frame → BindFrame b g
  | .inl a => .inr ⟨a, (g a).entry⟩
  | .inr f => .inl f

private def moveNext {α β : Type} {b : Body σ α} (g : α → Body σ β) (a : α) :
    Sum β (g a).Frame → Sum β (BindFrame b g)
  | .inl value => .inl value
  | .inr frame => .inr (.inr ⟨a, frame⟩)

private theorem bind_step_first {α β : Type} (b : Body σ α) (g : α → Body σ β) (frame : b.Frame)
    (q : Cursor σ) :
    (b.bind g).step (.inl frame) q = (do
      let (op, rest) ← b.step frame q
      ok (.inr (moveFirst g op), rest)) := by
  unfold Body.step Body.bind
  dsimp only
  cases b.next frame <;> simp [Next.translate, moveFirst, pureCore, bindCore, bind_ok, Function.comp_def]
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := σ) k arg q))
    funext ⟨reply, rest⟩
    dsimp only [BindFrame, Body.bind]
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl

private theorem bind_step_next {α β : Type} (b : Body σ α) (g : α → Body σ β) (a : α) (frame : (g a).Frame)
    (q : Cursor σ) :
    (b.bind g).step (.inr ⟨a, frame⟩) q = (do
      let (op, rest) ← (g a).step frame q
      ok (moveNext g a op, rest)) := by
  unfold Body.step Body.bind
  dsimp only
  cases (g a).next frame <;>
    (simp [Next.translate, moveNext, pureCore, bindCore, bind_ok, Function.comp_def]; try rfl)
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := σ) k arg q))
    funext ⟨reply, rest⟩
    dsimp only [BindFrame, Body.bind]
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl

private inductive Returns {α : Type} (b : Body σ α) :
    b.Frame → Cursor σ → α → Cursor σ → Prop where
  | done {frame q a rest} (step : b.step frame q = ok (.inl a, rest)) : Returns b frame q a rest
  | more {frame next q mid a rest} (step : b.step frame q = ok (.inr next, mid))
      (later : Returns b next mid a rest) : Returns b frame q a rest

private theorem Returns.eval {α : Type} {b : Body σ α} {frame : b.Frame}
    {q rest : Cursor σ} {a : α}
    (run : Returns b frame q a rest) : b.eval frame q = ok (a, rest) := by
  induction run with
  | done step => unfold Body.eval; rw [repeatCore, step, bind_ok]; rfl
  | more step _ ih => unfold Body.eval; rw [repeatCore, step, bind_ok]; exact ih

private theorem eval_returns {α : Type} (b : Body σ α) :
    ∀ frame q a rest, b.eval frame q = ok (a, rest) → Returns b frame q a rest := by
  unfold Body.eval
  partial_induct repeatCore
  intro loop ih frame q a rest run
  obtain ⟨⟨op, mid⟩, step, run⟩ := bind_eq_ok run
  cases op with
  | inl out => cases Result.ok_injective run; exact .done step
  | inr next => exact .more step (ih next mid a rest run)

/-- The entry and return of each consumed instruction, in cursor order. -/
def cursorEvents (q : Cursor Generated.signature) : List BindEvent :=
  q.flatMap fun r => [.enter r.ticket r.site r.arg, .leave r]

private theorem Returns.to_prefix {α : Type} {b : Body Generated.signature α} {frame : b.Frame}
    {q rest : Cursor Generated.signature} {value : α} (run : Returns b frame q value rest) :
    ∃ used last, q = used ++ rest ∧
      BodyPrefix b (.running frame) (cursorEvents used) (.running last) ∧ b.next last = .done value := by
  induction run with
  | @done frame q value rest step =>
    cases shape : b.next frame with
    | reduce _ => simp [Body.step, shape, pureCore] at step
    | read site arg resume =>
      simp only [Body.step, shape] at step
      obtain ⟨_, _, out⟩ := bind_eq_ok step
      cases Result.ok_injective out
    | done a =>
      simp only [Body.step, shape, pureCore] at step
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
      cases Sum.inl.inj same
      exact ⟨[], frame, rfl, .stop _, shape⟩
    | fail _ | diverge | unwind _ | abort _ => simp [Body.step, shape] at step
  | @more frame next q mid value rest step tail ih =>
    obtain ⟨used, last, span, after, finish⟩ := ih
    cases shape : b.next frame with
    | reduce moved =>
      simp only [Body.step, shape, pureCore] at step
      obtain ⟨moved, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
      cases Sum.inr.inj moved
      exact ⟨used, last, span, .reduce shape after, finish⟩
    | read site arg resume =>
      simp only [Body.step, shape] at step
      obtain ⟨⟨reply, remaining⟩, read, out⟩ := bind_eq_ok step
      obtain ⟨moved, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      cases Sum.inr.inj moved
      obtain ⟨ticket, rfl⟩ := (takeReply_ok_iff ..).mp read
      exact ⟨_ :: used, last, congrArg (List.cons _) span, .enter shape (.leave shape after), finish⟩
    | done _ => simp [Body.step, shape, pureCore] at step
    | fail _ | diverge | unwind _ | abort _ => simp [Body.step, shape] at step

theorem Body.finished_of_eval {α : Type} {b : Body Generated.signature α} {q : Cursor Generated.signature}
    {value : α} (run : b.eval b.entry q = Result.ok (value, [])) :
    b.finished (cursorEvents q) value := by
  obtain ⟨used, last, span, prefixRun, final⟩ := (eval_returns b _ _ _ _ run).to_prefix
  rw [span, List.append_nil]
  exact ⟨last, prefixRun, final⟩

private theorem Returns.in_next {α β : Type} {b : Body σ α} {g : α → Body σ β} {a : α}
    {frame : (g a).Frame} {q rest : Cursor σ} {value : β}
    (run : Returns (g a) frame q value rest) :
    Returns (b.bind g) (.inr ⟨a, frame⟩) q value rest := by
  induction run with
  | done step => exact .done (by rw [bind_step_next, step, bind_ok]; rfl)
  | more step _ ih => exact .more (by rw [bind_step_next, step, bind_ok]; rfl) ih

private theorem Returns.in_first {α β : Type} {b : Body σ α} {g : α → Body σ β} {frame : b.Frame}
    {q mid rest : Cursor σ} {a : α} {value : β}
    (left : Returns b frame q a mid) (right : Returns (g a) (g a).entry mid value rest) :
    Returns (b.bind g) (.inl frame) q value rest := by
  induction left with
  | done step => exact .more (by rw [bind_step_first, step, bind_ok]; rfl) right.in_next
  | more step _ ih => exact .more (by rw [bind_step_first, step, bind_ok]; rfl) (ih right)

private theorem Returns.split_bind {α β : Type} {b : Body σ α} {g : α → Body σ β}
    {frame : BindFrame b g} {q rest : Cursor σ} {value : β}
    (run : Returns (b.bind g) frame q value rest) :
    match frame with
    | .inl f => ∃ a mid, Returns b f q a mid ∧ Returns (g a) (g a).entry mid value rest
    | .inr ⟨a, f⟩ => Returns (g a) f q value rest := by
  induction run with
  | @done frame q value rest step =>
    cases frame with
    | inl f =>
      rw [bind_step_first] at step
      obtain ⟨⟨op, mid⟩, _, final⟩ := bind_eq_ok step
      cases Result.ok_injective final
    | inr pair =>
      obtain ⟨a, f⟩ := pair
      rw [bind_step_next] at step
      obtain ⟨⟨op, mid⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl out => cases Result.ok_injective final; exact .done current
      | inr next => cases Result.ok_injective final
  | @more frame next q mid value rest step later ih =>
    cases frame with
    | inl f =>
      rw [bind_step_first] at step
      obtain ⟨⟨op, cursor⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl a =>
        cases Result.ok_injective final
        exact ⟨a, _, .done current, ih⟩
      | inr f' =>
        cases Result.ok_injective final
        obtain ⟨a, nextCursor, first, second⟩ := ih
        exact ⟨a, nextCursor, .more current first, second⟩
    | inr pair =>
      obtain ⟨a, f⟩ := pair
      rw [bind_step_next] at step
      obtain ⟨⟨op, cursor⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl out => cases Result.ok_injective final
      | inr f' =>
        cases Result.ok_injective final
        exact .more current ih

/-- Returning a composed body agrees with the consuming core bind, including
the intermediate cursor and the exact unused suffix. -/
theorem Body.bind_eval_ok_iff {α β : Type} (b : Body σ α) (g : α → Body σ β)
    {q rest : Cursor σ} {value : β} :
    (b.bind g).eval (b.bind g).entry q = ok (value, rest) ↔
      bindCore (b.eval b.entry) (fun a => (g a).eval (g a).entry) q = ok (value, rest) := by
  constructor
  · intro evaluated
    obtain ⟨_, _, first, second⟩ := (eval_returns _ _ _ _ _ evaluated).split_bind
    rw [bindCore, first.eval, bind_ok]
    exact second.eval
  · intro evaluated
    obtain ⟨⟨a, mid⟩, first, second⟩ := bind_eq_ok evaluated
    exact ((eval_returns _ _ _ _ _ first).in_first (eval_returns (g a) _ _ _ _ second)).eval

/-- The typed body and consuming equation return the same value and suffix
on each successful execution. -/
def Body.MatchesCore {α : Type} (b : Body σ α) (core : Core σ α) : Prop :=
  ∀ q value rest, b.eval b.entry q = ok (value, rest) ↔ core q = ok (value, rest)

theorem Body.MatchesCore.lift {α : Type} (value : Result α) :
    (Body.lift (σ := σ) value).MatchesCore (liftCore value) := by
  intro q out rest
  rw [Body.lift_eval]

theorem Body.MatchesCore.read (k : σ.Site) (arg : σ.Arg k) :
    (Body.read k arg).MatchesCore (takeReply (σ := σ) k arg) := by
  intro q out rest
  rw [Body.read_eval]

theorem Body.MatchesCore.bind {α β : Type} {first : Body σ α} {next : α → Body σ β}
    {left : Core σ α} {right : α → Core σ β}
    (firstCore : first.MatchesCore left) (nextCore : ∀ a, (next a).MatchesCore (right a)) :
    (first.bind next).MatchesCore (bindCore left right) := by
  intro q value rest
  rw [Body.bind_eval_ok_iff]
  constructor
  · intro run
    obtain ⟨⟨a, mid⟩, front, tail⟩ := bind_eq_ok run
    rw [bindCore, (firstCore q a mid).mp front, bind_ok]
    exact (nextCore a mid value rest).mp tail
  · intro run
    obtain ⟨⟨a, mid⟩, front, tail⟩ := bind_eq_ok run
    rw [bindCore, (firstCore q a mid).mpr front, bind_ok]
    exact (nextCore a mid value rest).mpr tail

/-- Each iteration retains the state it started from and the current frame of that round. -/
def Body.iterate {S R : Type} (round : S → Body σ (Sum R S)) (start : S) : Body σ R where
  Frame := (s : S) × (round s).Frame
  entry := ⟨start, (round start).entry⟩
  next := fun ⟨s, f⟩ =>
    ((round s).next f).translate (fun frame => ⟨s, frame⟩) fun
      | .inl out => .done out
      | .inr next => .reduce ⟨next, (round next).entry⟩

private def iterMove {S R : Type} (round : S → Body σ (Sum R S)) (s : S) :
    Sum (Sum R S) (round s).Frame → Sum R ((t : S) × (round t).Frame)
  | .inl (.inl out) => .inl out
  | .inl (.inr next) => .inr ⟨next, (round next).entry⟩
  | .inr f => .inr ⟨s, f⟩

private theorem iterate_step {S R : Type} (round : S → Body σ (Sum R S)) (start s : S)
    (f : (round s).Frame) (q : Cursor σ) :
    (Body.iterate round start).step ⟨s, f⟩ q = (do
      let (op, rest) ← (round s).step f q
      ok (iterMove round s op, rest)) := by
  unfold Body.step Body.iterate
  dsimp only
  cases (round s).next f <;> simp [Next.translate, iterMove, pureCore, bindCore, bind_ok, Function.comp_def]
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := σ) k arg q))
    funext ⟨v, rest⟩
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl
  case done action => cases action <;> rfl

private theorem Returns.iterate_round {S R : Type} (round : S → Body σ (Sum R S)) (start s : S)
    {f : (round s).Frame} {q mid rest} {action : Sum R S} {out : R}
    (first : Returns (round s) f q action mid)
    (later : match action with
      | .inl value => value = out ∧ mid = rest
      | .inr next => Returns (Body.iterate round start) ⟨next, (round next).entry⟩ mid out rest) :
    Returns (Body.iterate round start) ⟨s, f⟩ q out rest := by
  induction first with
  | done step =>
    rename_i f q action mid
    cases action with
    | inl value =>
      obtain ⟨rfl, rfl⟩ := later
      exact .done (by rw [iterate_step, step, bind_ok]; rfl)
    | inr next => exact .more (by rw [iterate_step, step, bind_ok]; rfl) later
  | @more f next q mid action tail step _ ih =>
    apply Returns.more (by rw [iterate_step, step, bind_ok]; rfl)
    cases action <;> exact ih later

private theorem Returns.iterate_split {S R : Type} (round : S → Body σ (Sum R S)) (start : S)
    (core : S → Core σ (Sum R S)) (agrees : ∀ s, (round s).MatchesCore (core s))
    {pair : (Body.iterate round start).Frame} {q out rest}
    (run : Returns (Body.iterate round start) pair q out rest) :
    ∃ action mid, Returns (round pair.1) pair.2 q action mid ∧
      (match action with
      | .inl value => ok (value, mid)
      | .inr next => repeatCore core next mid) = ok (out, rest) := by
  induction run with
  | @done pair q out rest step =>
    obtain ⟨s, f⟩ := pair
    rw [iterate_step] at step
    obtain ⟨⟨op, cursor⟩, front, last⟩ := bind_eq_ok step
    cases op with
    | inr f => cases Result.ok_injective last
    | inl action =>
      cases action with
      | inr next => cases Result.ok_injective last
      | inl value =>
        cases Result.ok_injective last
        exact ⟨_, _, .done front, rfl⟩
  | @more pair next q mid out rest step _ ih =>
    obtain ⟨s, f⟩ := pair
    rw [iterate_step] at step
    obtain ⟨⟨op, cursor⟩, front, last⟩ := bind_eq_ok step
    cases op with
    | inr frame =>
      cases Result.ok_injective last
      obtain ⟨action, tail, later, finish⟩ := ih
      exact ⟨_, _, .more front later, finish⟩
    | inl action =>
      cases action with
      | inl value => cases Result.ok_injective last
      | inr state =>
        cases Result.ok_injective last
        obtain ⟨a, tail, later, finish⟩ := ih
        refine ⟨_, _, .done front, ?_⟩
        change repeatCore core state _ = _
        rw [repeatCore, (agrees state _ _ _).1 later.eval, bind_ok]
        exact finish

theorem Body.MatchesCore.iterate {S R : Type} {round : S → Body σ (Sum R S)}
    {core : S → Core σ (Sum R S)} (agrees : ∀ s, (round s).MatchesCore (core s))
    (start : S) : (Body.iterate round start).MatchesCore (repeatCore core start) := by
  intro q out rest
  constructor
  · intro run
    obtain ⟨action, mid, front, later⟩ := (eval_returns _ _ _ _ _ run).iterate_split round start core agrees
    rw [repeatCore, (agrees start _ _ _).1 front.eval, bind_ok]
    exact later
  · suffices back : ∀ s q out rest, repeatCore core s q = ok (out, rest) →
        Returns (Body.iterate round start) ⟨s, (round s).entry⟩ q out rest by
      exact fun run => (back start q out rest run).eval
    partial_induct repeatCore
    intro loop ih s q out rest run
    obtain ⟨⟨action, mid⟩, front, later⟩ := bind_eq_ok run
    refine Returns.iterate_round round start s (eval_returns _ _ _ _ _ ((agrees s _ _ _).2 front)) ?_
    cases action with
    | inl value => cases Result.ok_injective later; exact ⟨rfl, rfl⟩
    | inr next => exact ih next mid out rest later

/-- A body whose own execution recovers the source on each successful run. -/
theorem RecoversOn.of_matches {P : ReplyAt σ → Prop} {α : Type} {original : Result α}
    {b : Body σ α} {core : Core σ α} (agrees : b.MatchesCore core) (h : RecoversOn P original core) :
    RecoversOn P original (b.eval b.entry) :=
  fun q x rest run => h q x rest ((agrees q x rest).1 run)

/-- A typed program that retains its suspended frames, whose execution recovers the compiled source expression.
Its consuming equation is the program's own execution. -/
structure BodyImplementation (source : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)) {α : Type}
    (original : Result α) where
  body : Body σ α
  recovers : Recovers (σ := σ) source original (body.eval body.entry)

/-- Transport recovery along an equality of the bodies, before evaluation. -/
theorem BodyImplementation.recoversBody {α : Type} {original : Result α}
    (self : BodyImplementation source original) (b : Body σ α) (h : self.body = b) :
    Recovers (σ := σ) source original (b.eval b.entry) := by
  cases h
  exact self.recovers

/-- The consuming equation of a body: its execution. -/
noncomputable def BodyImplementation.implementation {α : Type} {original : Result α} (b : BodyImplementation source original) :
    Implementation (σ := σ) source original :=
  ⟨b.body.eval b.body.entry, b.recovers⟩

theorem BodyImplementation.agrees {α : Type} {original : Result α} (b : BodyImplementation source original) :
    b.body.MatchesCore b.implementation.core :=
  fun _ _ _ => Iff.rfl

noncomputable def BodyImplementation.lift {α : Type} (original : Result α) : BodyImplementation source original :=
  ⟨Body.lift original, RecoversOn.of_matches (.lift original) (Recovers.liftCore original)⟩

noncomputable def BodyImplementation.read (site : σ.Site) (arg : σ.Arg site) :
    BodyImplementation source (source site arg) :=
  ⟨Body.read site arg, RecoversOn.of_matches (.read site arg)
    (Implementation.read (σ := σ) (call := source) site arg).recovers⟩

noncomputable def BodyImplementation.bind {α β : Type} {first : Result α} {next : α → Result β}
    (f : BodyImplementation source first) (g : ∀ a, BodyImplementation source (next a)) :
    BodyImplementation source (first >>= next) :=
  ⟨f.body.bind (fun a => (g a).body),
    RecoversOn.of_matches (f.agrees.bind (fun a => (g a).agrees))
      (Recovers.bind f.recovers (fun a => (g a).recovers))⟩

/-- Expose the composed body at a bind, keeping the implementation proof in the recovery field. -/
noncomputable def BodyImplementation.bindBody {α β : Type} {first : Result α} {next : α → Result β}
    (f : BodyImplementation source first) (g : ∀ a, BodyImplementation source (next a))
    (left : Body σ α) (right : α → Body σ β)
    (hl : f.body = left) (hr : ∀ a, (g a).body = right a) : BodyImplementation source (first >>= next) :=
  ⟨left.bind right, (f.bind g).recoversBody _ (congrArg₂ Body.bind hl (funext hr))⟩

noncomputable def BodyImplementation.of_eq {α : Type} {o₁ o₂ : Result α} (h : o₁ = o₂)
    (b : BodyImplementation source o₂) : BodyImplementation source o₁ :=
  ⟨b.body, h ▸ b.recovers⟩

/-- Compile repeated rounds when the extracted loop and the rounds have the same returns. -/
noncomputable def BodyImplementation.iterate {S R : Type} {step : S → Result (Sum R S)}
    (round : ∀ s, BodyImplementation source (step s)) (start : S) {original : Result R}
    (returns : ∀ out, original = ok out ↔ repeatSource step start = ok out) :
    BodyImplementation source original := by
  let body := Body.iterate (fun s => (round s).body) start
  have hrec := repeat_recovers (fun s => (round s).recovers) start
  have agrees := Body.MatchesCore.iterate (fun s => (round s).agrees) start
  refine ⟨body, RecoversOn.of_matches agrees fun q out rest h => ?_⟩
  obtain ⟨used, consumed, recover⟩ := hrec q out rest h
  exact ⟨used, consumed, fun m => (returns out).2 (recover m)⟩

/-- A conditional's body recovers the source when each branch's body does. -/
theorem Body.dite_recovers {P : ReplyAt σ → Prop} {c : Prop} (inst : Decidable c) {α : Type}
    {original : Result α} {b₁ : c → Body σ α} {b₂ : ¬c → Body σ α}
    (r₁ : ∀ h, RecoversOn P original ((b₁ h).eval (b₁ h).entry))
    (r₂ : ∀ h, RecoversOn P original ((b₂ h).eval (b₂ h).entry)) :
    RecoversOn P original ((@dite _ c inst b₁ b₂).eval (@dite _ c inst b₁ b₂).entry) := by
  cases inst with
  | isTrue h => exact r₁ h
  | isFalse h => exact r₂ h

/-- A conditional whose branches implement the same source: its body is the conditional of their bodies. -/
noncomputable def BodyImplementation.dite {α : Type} {original : Result α} (c : Prop) (inst : Decidable c)
    (t : c → BodyImplementation source original) (e : ¬c → BodyImplementation source original) : BodyImplementation source original :=
  ⟨@_root_.dite _ c inst (fun h => (t h).body) (fun h => (e h).body),
    Body.dite_recovers inst (fun h => (t h).recovers) (fun h => (e h).recovers)⟩

/-! ### Mutual and general recursion via an explicit `Type 0` call stack -/

/-- One local step inside a recursive group indexed by `I`: all `Next` transitions plus a
group-internal call `.call j arg resume` that suspends the caller's frame until member `j`
returns `Out j`. -/
inductive MNext (σ : Signature) (I : Type) (In Out : I → Type) (Frame Output : Type) where
  | reduce (frame : Frame)
  | read (site : σ.Site) (arg : σ.Arg site) (resume : σ.Reply site → Frame)
  | call (j : I) (arg : In j) (resume : Out j → Frame)
  | done (value : Output)
  | fail (error : Aeneas.Std.Error)
  | diverge
  | unwind (error : Aeneas.Std.Error)
  | abort (error : Aeneas.Std.Error)

/-- A local transition system for one expression inside a recursive group `(I, In, Out)`. -/
structure MBody (σ : Signature) (I : Type) (In Out : I → Type) (Output : Type) where
  Frame : Type
  entry : Frame
  next : Frame → MNext σ I In Out Frame Output

def MNext.translate {I : Type} {In Out : I → Type} {F G α β : Type}
    (mapFrame : F → G) (mapDone : α → MNext σ I In Out G β) :
    MNext σ I In Out F α → MNext σ I In Out G β
  | .reduce f => .reduce (mapFrame f)
  | .read site arg resume => .read site arg (mapFrame ∘ resume)
  | .call j arg resume => .call j arg (mapFrame ∘ resume)
  | .done v => mapDone v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

def Next.toMNext {I : Type} {In Out : I → Type} {F α : Type} :
    Next σ F α → MNext σ I In Out F α
  | .reduce f => .reduce f
  | .read site arg resume => .read site arg resume
  | .done v => .done v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

/-- Embed any already-compiled `Body σ α` (non-recursive or earlier SCC) into a local `MBody`. -/
def MBody.ofBody {I : Type} {In Out : I → Type} {α : Type} (b : Body σ α) : MBody σ I In Out α where
  Frame := b.Frame
  entry := b.entry
  next f := (b.next f).toMNext

def MBody.lift {I : Type} {In Out : I → Type} {α : Type} (original : Result α) :
    MBody σ I In Out α :=
  MBody.ofBody (Body.lift original)

def MBody.read {I : Type} {In Out : I → Type} (site : σ.Site) (arg : σ.Arg site) :
    MBody σ I In Out (σ.Reply site) :=
  MBody.ofBody (Body.read site arg)

/-- One group-internal recursive or mutual call to member `j` with argument `arg`. -/
def MBody.call {I : Type} {In Out : I → Type} (j : I) (arg : In j) : MBody σ I In Out (Out j) where
  Frame := Option (Out j)
  entry := none
  next
    | none => .call j arg some
    | some v => .done v

/-- Sequential composition of local `MBody` programs. -/
def MBody.bind {I : Type} {In Out : I → Type} {α β : Type}
    (b : MBody σ I In Out α) (g : α → MBody σ I In Out β) : MBody σ I In Out β where
  Frame := Sum b.Frame (Σ a : α, (g a).Frame)
  entry := .inl b.entry
  next
    | .inl f => (b.next f).translate .inl fun a => .reduce (.inr ⟨a, (g a).entry⟩)
    | .inr ⟨a, f⟩ => ((g a).next f).translate (fun f' => .inr ⟨a, f'⟩) .done

/-- Explicit `Type 0` continuation stack waiting for member `cur` to return `Out cur`,
eventually delivering `Out i₀` to the top-level caller. -/
inductive Cont {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) : I → Type where
  | nil : Cont bodies i₀ i₀
  | cons {caller callee : I} {arg : In caller}
      (resume : Out callee → (bodies caller arg).Frame)
      (tail : Cont bodies i₀ caller) : Cont bodies i₀ callee

/-- A suspended call stack of the recursive group: active member `cur`, its argument `arg`,
its current local frame `frame`, and the continuation stack `cont` above it. -/
structure CallFrame {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) : Type where
  cur : I
  arg : In cur
  frame : (bodies cur arg).Frame
  cont : Cont bodies i₀ cur

/-- Compile a recursive or mutually recursive group of local `MBody` programs into a standard
`Body σ (Out i₀)` with an explicit `Type 0` call stack. -/
def Body.mutual {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) (x₀ : In i₀) : Body σ (Out i₀) where
  Frame := CallFrame bodies i₀
  entry := ⟨i₀, x₀, (bodies i₀ x₀).entry, .nil⟩
  next
    | ⟨cur, arg, frame, cont⟩ =>
      match (bodies cur arg).next frame with
      | .reduce f' => .reduce ⟨cur, arg, f', cont⟩
      | .read site a resume => .read site a fun reply => ⟨cur, arg, resume reply, cont⟩
      | .call j arg' resume => .reduce ⟨j, arg', (bodies j arg').entry, .cons resume cont⟩
      | .done v =>
        match cont with
        | .nil => .done v
        | .cons resume tail => .reduce ⟨_, _, resume v, tail⟩
      | .fail e => .fail e
      | .diverge => .diverge
      | .unwind e => .unwind e
      | .abort e => .abort e

/-- Single-step semantics of a local `MBody` given an oracle `callCore` for group-internal calls. -/
noncomputable def MBody.stepWith {I : Type} {In Out : I → Type} {α : Type}
    (callCore : ∀ i, In i → Core σ (Out i))
    (m : MBody σ I In Out α) (f : m.Frame) : Core σ (Sum α m.Frame) :=
  match m.next f with
  | .reduce f' => pureCore (.inr f')
  | .read site arg resume => bindCore (takeReply site arg) fun r => pureCore (.inr (resume r))
  | .call j arg resume => bindCore (callCore j arg) fun out => pureCore (.inr (resume out))
  | .done v => pureCore (.inl v)
  | .fail e | .unwind e | .abort e => fun _ => .fail e
  | .diverge => fun _ => .div

/-- Evaluating a local `MBody` against an oracle `callCore` for group-internal calls. -/
noncomputable def MBody.evalWith {I : Type} {In Out : I → Type} {α : Type}
    (callCore : ∀ i, In i → Core σ (Out i))
    (m : MBody σ I In Out α) (f : m.Frame := m.entry) : Core σ α :=
  repeatCore (m.stepWith callCore) f

/-- Local recovery of `m : MBody σ I In Out α` for `original : Result α` under per-reply predicate
`P`, parametric in any oracle `callCore` that recovers `target` under `P`.
Specializes to `Recovers` at `P := fun r => source r.site r.arg = ok r.val`, and
to contract-indexed body transfer at `P := SiteContractOK`. -/
def MBodyRecovers {I : Type} {In Out : I → Type}
    (P : ReplyAt σ → Prop)
    (target : ∀ i, In i → Result (Out i))
    {α : Type} (original : Result α) (m : MBody σ I In Out α) : Prop :=
  ∀ (callCore : ∀ i, In i → Core σ (Out i)),
    (∀ i x, RecoversOn P (target i x) (callCore i x)) →
    RecoversOn P original (m.evalWith callCore)

/-- Every returning run of `core` satisfies `S` (start cursor, value, remaining cursor). -/
def CoreSpec {α : Type} (S : Cursor σ → α → Cursor σ → Prop) (core : Core σ α) : Prop :=
  ∀ q a rest, core q = ok (a, rest) → S q a rest

/-- A local body of a recursive group satisfies `S` for every call oracle whose runs satisfy the members'
specifications `spec`. `MBodyRecovers P target original` is the instance with
`spec i x q w mid := ∃ used, q = used ++ mid ∧ (AllReplies P used → target i x = ok w)`. -/
def MBodySpec {I : Type} {In Out : I → Type} (spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop)
    {α : Type} (S : Cursor σ → α → Cursor σ → Prop) (m : MBody σ I In Out α) : Prop :=
  ∀ (callCore : ∀ i, In i → Core σ (Out i)), (∀ i x, CoreSpec (spec i x) (callCore i x)) →
    CoreSpec S (m.evalWith callCore)

theorem Body.MatchesCore.eval_self {α : Type} (b : Body σ α) : b.MatchesCore (b.eval b.entry) :=
  fun _ _ _ => Iff.rfl

/-! #### Counted runs, local steps and the call-stack machine's steps -/

/-- Returning runs of a step function, with their number of non-final steps. -/
private inductive RunsN {F α : Type} (step : F → Core σ (Sum α F)) :
    F → Cursor σ → α → Cursor σ → Nat → Prop where
  | done {f q a rest} (h : step f q = ok (.inl a, rest)) : RunsN step f q a rest 0
  | more {f g q mid a rest n} (h : step f q = ok (.inr g, mid)) (tail : RunsN step g mid a rest n) :
      RunsN step f q a rest (n + 1)

private theorem repeat_done {F α : Type} {step : F → Core σ (Sum α F)}
    {f : F} {q rest : Cursor σ} {a : α}
    (h : step f q = ok (.inl a, rest)) : repeatCore step f q = ok (a, rest) := by
  rw [repeatCore, h, bind_ok]
  rfl

private theorem repeat_more {F α : Type} {step : F → Core σ (Sum α F)}
    {f g : F} {q mid : Cursor σ}
    (h : step f q = ok (.inr g, mid)) : repeatCore step f q = repeatCore step g mid := by
  rw [repeatCore, h, bind_ok]
  rfl

private theorem RunsN.repeat {F α : Type} {step : F → Core σ (Sum α F)}
    {f : F} {q rest : Cursor σ} {a : α} {n : Nat}
    (run : RunsN step f q a rest n) : repeatCore step f q = ok (a, rest) := by
  induction run with
  | done h => exact repeat_done h
  | more h _ ih => exact (repeat_more h).trans ih

private theorem runsN_of_repeat {F α : Type} (step : F → Core σ (Sum α F)) :
    ∀ f q a rest, repeatCore step f q = ok (a, rest) → ∃ n, RunsN step f q a rest n := by
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, mid⟩, h, run⟩ := bind_eq_ok run
  cases op with
  | inl out => cases Result.ok_injective run; exact ⟨0, .done h⟩
  | inr g =>
    obtain ⟨n, tail⟩ := ih g mid a rest run
    exact ⟨n + 1, .more h tail⟩

private theorem bindCore_ok {α β : Type} {f : Core σ α}
    {g : α → Core σ β} {q mid : Cursor σ} {v : α}
    (h : f q = ok (v, mid)) : bindCore f g q = g v mid := by
  rw [bindCore, h, bind_ok]
  rfl

section LocalSteps

variable {I : Type} {In Out : I → Type} {α : Type}
  {callCore : ∀ i, In i → Core σ (Out i)} {m : MBody σ I In Out α} {f : m.Frame}

private theorem stepWith_reduce {f' : m.Frame} (hn : m.next f = .reduce f')
    (q : Cursor σ) : m.stepWith callCore f q = ok (.inr f', q) := by
  rw [MBody.stepWith, hn]
  rfl

private theorem stepWith_read {site : σ.Site} {arg : σ.Arg site}
    {resume : σ.Reply site → m.Frame} (hn : m.next f = .read site arg resume)
    (q : Cursor σ) :
    m.stepWith callCore f q =
      bindCore (takeReply site arg) (fun r => pureCore (.inr (resume r))) q := by
  rw [MBody.stepWith, hn]

private theorem stepWith_call {j : I} {arg : In j} {resume : Out j → m.Frame}
    (hn : m.next f = .call j arg resume) (q : Cursor σ) :
    m.stepWith callCore f q =
      bindCore (callCore j arg) (fun out => pureCore (.inr (resume out))) q := by
  rw [MBody.stepWith, hn]

private theorem stepWith_done {v : α} (hn : m.next f = .done v) (q : Cursor σ) :
    m.stepWith callCore f q = ok (.inl v, q) := by
  rw [MBody.stepWith, hn]
  rfl

private theorem stepWith_fail {e : Aeneas.Std.Error} (hn : m.next f = .fail e)
    {q : Cursor σ} {p} : m.stepWith callCore f q ≠ ok p := by
  intro h
  simp [MBody.stepWith, hn] at h

private theorem stepWith_diverge (hn : m.next f = .diverge)
    {q : Cursor σ} {p} : m.stepWith callCore f q ≠ ok p := by
  intro h
  simp [MBody.stepWith, hn] at h

private theorem stepWith_unwind {e : Aeneas.Std.Error} (hn : m.next f = .unwind e)
    {q : Cursor σ} {p} : m.stepWith callCore f q ≠ ok p := by
  intro h
  simp [MBody.stepWith, hn] at h

private theorem stepWith_abort {e : Aeneas.Std.Error} (hn : m.next f = .abort e)
    {q : Cursor σ} {p} : m.stepWith callCore f q ≠ ok p := by
  intro h
  simp [MBody.stepWith, hn] at h

end LocalSteps

section MachineSteps

variable {I : Type} {In Out : I → Type} {bodies : ∀ i, In i → MBody σ I In Out (Out i)}

/-- Returning `v` to the continuation stack `cont`. -/
private def Cont.ret {i₀ : I} : {c : I} → Cont bodies i₀ c → Out c → Next σ (CallFrame bodies i₀) (Out i₀)
  | _, .nil, v => .done v
  | _, .cons resume tail, v => .reduce ⟨_, _, resume v, tail⟩

/-- The machine's transition at a frame of member `c` at `x` under the stack `k`. -/
private def mnextOf {i₀ c : I} (x : In c) (k : Cont bodies i₀ c) :
    MNext σ I In Out (bodies c x).Frame (Out c) → Next σ (CallFrame bodies i₀) (Out i₀)
  | .reduce f' => .reduce ⟨c, x, f', k⟩
  | .read site a resume => .read site a fun reply => ⟨c, x, resume reply, k⟩
  | .call j a resume => .reduce ⟨j, a, (bodies j a).entry, .cons resume k⟩
  | .done v => k.ret v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

variable {i₀ : I} {x₀ : In i₀} {c : I} {x : In c} {f : (bodies c x).Frame} {k : Cont bodies i₀ c}

private theorem mutual_next :
    (Body.mutual bodies i₀ x₀).next ⟨c, x, f, k⟩ = mnextOf x k ((bodies c x).next f) := by
  cases hn : (bodies c x).next f <;> rcases k with _ | ⟨resume, tail⟩ <;>
    simp [Body.mutual, hn, mnextOf, Cont.ret]

private theorem mstep_reduce {f' : (bodies c x).Frame} (hn : (bodies c x).next f = .reduce f')
    (k : Cont bodies i₀ c) (q : Cursor σ) :
    (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q = ok (.inr ⟨c, x, f', k⟩, q) := by
  unfold Body.step
  rw [mutual_next, hn]
  rfl

private theorem mstep_read {site : σ.Site} {a : σ.Arg site}
    {resume : σ.Reply site → (bodies c x).Frame} (hn : (bodies c x).next f = .read site a resume)
    (k : Cont bodies i₀ c) (q : Cursor σ) :
    (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q =
      bindCore (takeReply site a) (fun r => pureCore (.inr ⟨c, x, resume r, k⟩)) q := by
  unfold Body.step
  rw [mutual_next, hn]
  rfl

private theorem mstep_call {j : I} {a : In j} {resume : Out j → (bodies c x).Frame}
    (hn : (bodies c x).next f = .call j a resume) (k : Cont bodies i₀ c) (q : Cursor σ) :
    (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q =
      ok (.inr ⟨j, a, (bodies j a).entry, .cons resume k⟩, q) := by
  unfold Body.step
  rw [mutual_next, hn]
  rfl

private theorem mstep_done_nil {x : In i₀} {f : (bodies i₀ x).Frame} {v : Out i₀}
    (hn : (bodies i₀ x).next f = .done v) (q : Cursor σ) :
    (Body.mutual bodies i₀ x₀).step ⟨i₀, x, f, .nil⟩ q = ok (.inl v, q) := by
  unfold Body.step
  rw [mutual_next, hn]
  rfl

private theorem mstep_done_cons {v : Out c} (hn : (bodies c x).next f = .done v) {caller : I}
    {arg : In caller} (resume : Out c → (bodies caller arg).Frame) (tail : Cont bodies i₀ caller)
    (q : Cursor σ) :
    (Body.mutual bodies i₀ x₀).step ⟨c, x, f, .cons resume tail⟩ q =
      ok (.inr ⟨caller, arg, resume v, tail⟩, q) := by
  unfold Body.step
  rw [mutual_next, hn]
  rfl

private theorem mstep_fail {e : Aeneas.Std.Error} (hn : (bodies c x).next f = .fail e)
    {q : Cursor σ} {p} : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q ≠ ok p := by
  intro h
  unfold Body.step at h
  rw [mutual_next, hn] at h
  simp [mnextOf] at h

private theorem mstep_diverge (hn : (bodies c x).next f = .diverge)
    {q : Cursor σ} {p} : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q ≠ ok p := by
  intro h
  unfold Body.step at h
  rw [mutual_next, hn] at h
  simp [mnextOf] at h

private theorem mstep_unwind {e : Aeneas.Std.Error} (hn : (bodies c x).next f = .unwind e)
    {q : Cursor σ} {p} : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q ≠ ok p := by
  intro h
  unfold Body.step at h
  rw [mutual_next, hn] at h
  simp [mnextOf] at h

private theorem mstep_abort {e : Aeneas.Std.Error} (hn : (bodies c x).next f = .abort e)
    {q : Cursor σ} {p} : (Body.mutual bodies i₀ x₀).step ⟨c, x, f, k⟩ q ≠ ok p := by
  intro h
  unfold Body.step at h
  rw [mutual_next, hn] at h
  simp [mnextOf] at h

end MachineSteps

/-! #### Sequential composition of local bodies -/

section LocalBind

variable {I : Type} {In Out : I → Type} {α β : Type}
  {callCore : ∀ i, In i → Core σ (Out i)}
  {b : MBody σ I In Out α} {g : α → MBody σ I In Out β}

private def mbindFirst (g : α → MBody σ I In Out β) : Sum α b.Frame → (b.bind g).Frame
  | .inl a => .inr ⟨a, (g a).entry⟩
  | .inr f => .inl f

private def mbindNext (g : α → MBody σ I In Out β) (a : α) : Sum β (g a).Frame → Sum β (b.bind g).Frame
  | .inl v => .inl v
  | .inr f => .inr (.inr ⟨a, f⟩)

private theorem mbind_first_ok {f : b.Frame} {q cursor : Cursor σ}
    {op' : Sum β (b.bind g).Frame} (h : (b.bind g).stepWith callCore (.inl f) q = ok (op', cursor)) :
    ∃ op, b.stepWith callCore f q = ok (op, cursor) ∧ op' = .inr (mbindFirst g op) := by
  have hb : (b.bind g).next (.inl f) =
      (b.next f).translate .inl fun a => .reduce (.inr ⟨a, (g a).entry⟩) := rfl
  cases hn : b.next f with
  | reduce f' =>
    rw [hn] at hb
    cases Result.ok_injective ((stepWith_reduce hb q).symm.trans h)
    exact ⟨.inr f', stepWith_reduce hn q, rfl⟩
  | read site arg resume =>
    rw [hn] at hb
    obtain ⟨⟨v, rest⟩, hv, e⟩ := bind_eq_ok ((stepWith_read hb q).symm.trans h)
    cases Result.ok_injective e
    exact ⟨.inr (resume v), (stepWith_read hn q).trans (bindCore_ok hv), rfl⟩
  | call j arg resume =>
    rw [hn] at hb
    obtain ⟨⟨v, rest⟩, hv, e⟩ := bind_eq_ok ((stepWith_call hb q).symm.trans h)
    cases Result.ok_injective e
    exact ⟨.inr (resume v), (stepWith_call hn q).trans (bindCore_ok hv), rfl⟩
  | done v =>
    rw [hn] at hb
    cases Result.ok_injective ((stepWith_reduce hb q).symm.trans h)
    exact ⟨.inl v, stepWith_done hn q, rfl⟩
  | fail e => rw [hn] at hb; exact absurd h (stepWith_fail hb)
  | diverge => rw [hn] at hb; exact absurd h (stepWith_diverge hb)
  | unwind e => rw [hn] at hb; exact absurd h (stepWith_unwind hb)
  | abort e => rw [hn] at hb; exact absurd h (stepWith_abort hb)

private theorem mbind_next_ok {a : α} {f : (g a).Frame} {q cursor : Cursor σ}
    {op' : Sum β (b.bind g).Frame} (h : (b.bind g).stepWith callCore (.inr ⟨a, f⟩) q = ok (op', cursor)) :
    ∃ op, (g a).stepWith callCore f q = ok (op, cursor) ∧ op' = mbindNext g a op := by
  have hb : (b.bind g).next (.inr ⟨a, f⟩) =
      ((g a).next f).translate (fun f' => .inr ⟨a, f'⟩) .done := rfl
  cases hn : (g a).next f with
  | reduce f' =>
    rw [hn] at hb
    cases Result.ok_injective ((stepWith_reduce hb q).symm.trans h)
    exact ⟨.inr f', stepWith_reduce hn q, rfl⟩
  | read site arg resume =>
    rw [hn] at hb
    obtain ⟨⟨v, rest⟩, hv, e⟩ := bind_eq_ok ((stepWith_read hb q).symm.trans h)
    cases Result.ok_injective e
    exact ⟨.inr (resume v), (stepWith_read hn q).trans (bindCore_ok hv), rfl⟩
  | call j arg resume =>
    rw [hn] at hb
    obtain ⟨⟨v, rest⟩, hv, e⟩ := bind_eq_ok ((stepWith_call hb q).symm.trans h)
    cases Result.ok_injective e
    exact ⟨.inr (resume v), (stepWith_call hn q).trans (bindCore_ok hv), rfl⟩
  | done v =>
    rw [hn] at hb
    cases Result.ok_injective ((stepWith_done hb q).symm.trans h)
    exact ⟨.inl v, stepWith_done hn q, rfl⟩
  | fail e => rw [hn] at hb; exact absurd h (stepWith_fail hb)
  | diverge => rw [hn] at hb; exact absurd h (stepWith_diverge hb)
  | unwind e => rw [hn] at hb; exact absurd h (stepWith_unwind hb)
  | abort e => rw [hn] at hb; exact absurd h (stepWith_abort hb)

private theorem RunsN.split_mbind {fr : (b.bind g).Frame} {q rest : Cursor σ}
    {value : β} {n : Nat} (run : RunsN ((b.bind g).stepWith callCore) fr q value rest n) :
    match fr with
    | .inl f => ∃ a mid, b.evalWith callCore f q = ok (a, mid) ∧
        (g a).evalWith callCore (g a).entry mid = ok (value, rest)
    | .inr ⟨a, f⟩ => (g a).evalWith callCore f q = ok (value, rest) := by
  induction run with
  | @done fr q value rest step =>
    rcases fr with f | ⟨a, f⟩
    · obtain ⟨op, _, e⟩ := mbind_first_ok step
      cases e
    · obtain ⟨op, current, e⟩ := mbind_next_ok step
      rcases op with out | f'
      · cases e
        exact repeat_done current
      · cases e
  | @more fr next q mid value rest n step later ih =>
    rcases fr with f | ⟨a, f⟩
    · obtain ⟨op, current, e⟩ := mbind_first_ok step
      cases e
      rcases op with a | f'
      · exact ⟨a, _, repeat_done current, ih⟩
      · obtain ⟨a, mid', first, second⟩ := ih
        exact ⟨a, mid', (repeat_more current).trans first, second⟩
    · obtain ⟨op, current, e⟩ := mbind_next_ok step
      rcases op with out | f'
      · cases e
      · cases e
        exact (repeat_more current).trans ih

end LocalBind

/-! #### The call stack -/

section Stack

variable {I : Type} {In Out : I → Type} {bodies : ∀ i, In i → MBody σ I In Out (Out i)}

/-- The stack `k` of a callee's machine (from member `c` up to `j`) placed above `base`
(from `j` up to `i₀`). -/
private def Cont.append {i₀ j : I} (base : Cont bodies i₀ j) :
    {c : I} → Cont bodies j c → Cont bodies i₀ c
  | _, .nil => base
  | _, .cons resume tail => .cons resume (Cont.append base tail)

/-- After a callee run returns `w` with cursor `mid`, `base` takes `n` more steps to return
`out` with cursor `rest`. -/
private def Cont.Pops {i₀ : I} (x₀ : In i₀) : {j : I} → Cont bodies i₀ j → Out j →
    Cursor σ → Out i₀ → Cursor σ → Nat → Prop
  | _, .nil, w, mid, out, rest, _ => w = out ∧ mid = rest
  | _, .cons resume tail, w, mid, out, rest, n =>
    RunsN (Body.mutual bodies i₀ x₀).step ⟨_, _, resume w, tail⟩ mid out rest n

/-- A run of the machine above `base` splits into a run of the callee's own machine and the
rest of the run of `base`. -/
private theorem RunsN.unlift {i₀ j : I} {x₀ : In i₀} (a : In j) (base : Cont bodies i₀ j) :
    ∀ n c (x : In c) (f : (bodies c x).Frame) (k : Cont bodies j c) q out rest,
      RunsN (Body.mutual bodies i₀ x₀).step ⟨c, x, f, base.append k⟩ q out rest n →
      ∃ w mid n₁ n₂, RunsN (Body.mutual bodies j a).step ⟨c, x, f, k⟩ q w mid n₁ ∧
        base.Pops x₀ w mid out rest n₂ ∧ n₁ + n₂ ≤ n := by
  intro n
  induction n with
  | zero =>
    intro c x f k q out rest run
    cases run with
    | done h =>
      cases hn : (bodies c x).next f with
      | reduce f' => cases Result.ok_injective ((mstep_reduce hn _ _).symm.trans h)
      | read site arg resume =>
        obtain ⟨_, _, e⟩ := bind_eq_ok ((mstep_read hn _ _).symm.trans h)
        cases Result.ok_injective e
      | call j' a' resume => cases Result.ok_injective ((mstep_call hn _ _).symm.trans h)
      | done v =>
        cases k with
        | nil =>
          cases base with
          | nil =>
            cases Result.ok_injective ((mstep_done_nil hn _).symm.trans h)
            exact ⟨_, _, 0, 0, .done (mstep_done_nil hn _), ⟨rfl, rfl⟩, le_rfl⟩
          | cons r t => cases Result.ok_injective ((mstep_done_cons hn r t _).symm.trans h)
        | cons r k' =>
          cases Result.ok_injective ((mstep_done_cons hn r (base.append k') _).symm.trans h)
      | fail e => exact absurd h (mstep_fail hn)
      | diverge => exact absurd h (mstep_diverge hn)
      | unwind e => exact absurd h (mstep_unwind hn)
      | abort e => exact absurd h (mstep_abort hn)
  | succ n ih =>
    intro c x f k q out rest run
    cases run with
    | more h tail =>
      cases hn : (bodies c x).next f with
      | reduce f' =>
        cases Result.ok_injective ((mstep_reduce hn _ _).symm.trans h)
        obtain ⟨w, mid, n₁, n₂, small, pops, le⟩ := ih _ _ _ _ _ _ _ tail
        exact ⟨w, mid, n₁ + 1, n₂, .more (mstep_reduce hn _ _) small, pops, by omega⟩
      | read site arg resume =>
        obtain ⟨⟨v, cursor⟩, hv, e⟩ := bind_eq_ok ((mstep_read hn _ _).symm.trans h)
        cases Result.ok_injective e
        obtain ⟨w, mid, n₁, n₂, small, pops, le⟩ := ih _ _ _ _ _ _ _ tail
        exact ⟨w, mid, n₁ + 1, n₂, .more ((mstep_read hn _ _).trans (bindCore_ok hv)) small,
          pops, by omega⟩
      | call j' a' resume =>
        cases Result.ok_injective ((mstep_call hn _ _).symm.trans h)
        obtain ⟨w, mid, n₁, n₂, small, pops, le⟩ :=
          ih j' a' _ (.cons resume k) _ _ _ tail
        exact ⟨w, mid, n₁ + 1, n₂, .more (mstep_call hn _ _) small, pops, by omega⟩
      | done v =>
        cases k with
        | nil =>
          cases base with
          | nil => cases Result.ok_injective ((mstep_done_nil hn _).symm.trans h)
          | cons r t =>
            cases Result.ok_injective ((mstep_done_cons hn r t _).symm.trans h)
            exact ⟨_, _, 0, n, .done (mstep_done_nil hn _), tail, by omega⟩
        | cons r k' =>
          cases Result.ok_injective ((mstep_done_cons hn r (base.append k') _).symm.trans h)
          obtain ⟨w, mid, n₁, n₂, small, pops, le⟩ := ih _ _ _ k' _ _ _ tail
          exact ⟨w, mid, n₁ + 1, n₂, .more (mstep_done_cons hn r k' _) small, pops, by omega⟩
      | fail e => exact absurd h (mstep_fail hn)
      | diverge => exact absurd h (mstep_diverge hn)
      | unwind e => exact absurd h (mstep_unwind hn)
      | abort e => exact absurd h (mstep_abort hn)

variable {spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop}

/-- The machine of member `j` at `a` as a call oracle, answering only where its run satisfies `spec j a`. -/
private noncomputable def guarded (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    (spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop) (j : I) (a : In j)
    (q : Cursor σ) : Result (Out j × Cursor σ) := by
  classical
  exact if h : ∃ p : Out j × Cursor σ,
      (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = ok p ∧ spec j a q p.1 p.2
    then ok (Classical.choose h) else .div

private theorem guarded_spec (j : I) (a : In j) : CoreSpec (spec j a) (guarded bodies spec j a) := by
  intro q w rest h
  unfold guarded at h
  split at h
  · rename_i hp
    have s := (Classical.choose_spec hp).2
    rw [Result.ok_injective h] at s
    exact s
  · exact (div_not_ok h).elim

private theorem guarded_eq {j : I} {a : In j} {q mid : Cursor σ} {w : Out j}
    (run : (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = ok (w, mid))
    (cond : spec j a q w mid) :
    guarded bodies spec j a q = ok (w, mid) := by
  unfold guarded
  split
  · rename_i hp
    rw [← Result.ok_injective (run.symm.trans (Classical.choose_spec hp).1)]
  · rename_i hp
    exact absurd ⟨(w, mid), run, cond⟩ hp

/-- A machine run of member `i` at `x` with an empty stack is a local run of its body, with group-internal calls
answered by `guarded`, as long as runs shorter than `n` satisfy their specifications. -/
private theorem walk (i : I) (x : In i) (n : Nat)
    (outer : ∀ j (a : In j) q w mid n₁, n₁ < n →
      RunsN (Body.mutual bodies j a).step (Body.mutual bodies j a).entry q w mid n₁ → spec j a q w mid) :
    ∀ m, m ≤ n → ∀ (f : (bodies i x).Frame) q out rest,
      RunsN (Body.mutual bodies i x).step ⟨i, x, f, .nil⟩ q out rest m →
      (bodies i x).evalWith (guarded bodies spec) f q = ok (out, rest) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro hm f q out rest run
  cases hn : (bodies i x).next f with
  | reduce f' =>
    cases run with
    | done h => cases Result.ok_injective ((mstep_reduce hn _ _).symm.trans h)
    | more h tail =>
      cases Result.ok_injective ((mstep_reduce hn _ _).symm.trans h)
      exact (repeat_more (stepWith_reduce hn _)).trans (ih _ (by omega) (by omega) _ _ _ _ tail)
  | read site arg resume =>
    cases run with
    | done h =>
      obtain ⟨_, _, e⟩ := bind_eq_ok ((mstep_read hn _ _).symm.trans h)
      cases Result.ok_injective e
    | more h tail =>
      obtain ⟨⟨v, cursor⟩, hv, e⟩ := bind_eq_ok ((mstep_read hn _ _).symm.trans h)
      cases Result.ok_injective e
      exact (repeat_more ((stepWith_read hn _).trans (bindCore_ok hv))).trans
        (ih _ (by omega) (by omega) _ _ _ _ tail)
  | call j a resume =>
    cases run with
    | done h => cases Result.ok_injective ((mstep_call hn _ _).symm.trans h)
    | @more _ _ _ _ _ _ m' h tail =>
      cases Result.ok_injective ((mstep_call hn _ _).symm.trans h)
      obtain ⟨w, mid, n₁, n₂, small, pops, le⟩ :=
        RunsN.unlift a (.cons resume .nil) _ j a _ .nil _ _ _ tail
      have called : guarded bodies spec j a q = ok (w, mid) :=
        guarded_eq small.repeat (outer j a _ _ _ n₁ (by omega) small)
      exact (repeat_more ((stepWith_call hn _).trans (bindCore_ok called))).trans
        (ih n₂ (by omega) (by omega) _ _ _ _ pops)
  | done v =>
    cases run with
    | done h =>
      cases Result.ok_injective ((mstep_done_nil hn _).symm.trans h)
      exact repeat_done (stepWith_done hn _)
    | more h tail => cases Result.ok_injective ((mstep_done_nil hn _).symm.trans h)
  | fail e => cases run <;> exact absurd ‹_› (mstep_fail hn)
  | diverge => cases run <;> exact absurd ‹_› (mstep_diverge hn)
  | unwind e => cases run <;> exact absurd ‹_› (mstep_unwind hn)
  | abort e => cases run <;> exact absurd ‹_› (mstep_abort hn)

end Stack


theorem MBodyRecovers.of_eq {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)} {α : Type}
    {o₁ o₂ : Result α} {m : MBody σ I In Out α}
    (h : o₁ = o₂) (hm : MBodyRecovers P target o₂ m) : MBodyRecovers P target o₁ m :=
  h ▸ hm

theorem MBodyRecovers.ofBody {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)} {α : Type}
    {original : Result α} {b : Body σ α} {core : Core σ α}
    (agrees : b.MatchesCore core) (h : RecoversOn P original core) :
    MBodyRecovers P target original (MBody.ofBody b) := by
  intro callCore _ q x rest run
  have same : (MBody.ofBody (I := I) (In := In) (Out := Out) b).stepWith callCore = b.step := by
    funext f q
    have hb : (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f = (b.next f).toMNext := rfl
    unfold MBody.stepWith Body.step
    rw [hb]
    cases b.next f <;> rfl
  unfold MBody.evalWith at run
  rw [same] at run
  exact h q x rest ((agrees q x rest).1 run)

theorem MBodyRecovers.lift {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)} {α : Type}
    (original : Result α) :
    MBodyRecovers P target original (MBody.lift original) :=
  MBodyRecovers.ofBody (Body.MatchesCore.lift original) (RecoversOn.liftCore original)

theorem MBodyRecovers.read {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)}
    (site : σ.Site) (arg : σ.Arg site)
    {original : Result (σ.Reply site)}
    (h : ∀ v t, P ⟨site, arg, v, t⟩ → original = ok v) :
    MBodyRecovers P target original (MBody.read site arg) :=
  MBodyRecovers.ofBody (Body.MatchesCore.read site arg) (RecoversOn.takeReply (σ := σ) site arg h)

theorem MBodyRecovers.call {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)}
    (j : I) (arg : In j) :
    MBodyRecovers P target (target j arg) (MBody.call j arg) := by
  intro callCore recovers q x rest run
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  have first := stepWith_call (callCore := callCore) (m := MBody.call j arg) (f := none) rfl q
  cases steps with
  | done h =>
    obtain ⟨_, _, e⟩ := bind_eq_ok (first.symm.trans h)
    cases Result.ok_injective e
  | more h tail =>
    obtain ⟨⟨v, mid⟩, hv, e⟩ := bind_eq_ok (first.symm.trans h)
    cases Result.ok_injective e
    cases tail with
    | done h' =>
      cases Result.ok_injective
        ((stepWith_done (callCore := callCore) (m := MBody.call j arg) (f := some v) rfl _).symm.trans h')
      exact recovers j arg _ _ _ hv
    | more h' _ =>
      cases Result.ok_injective
        ((stepWith_done (callCore := callCore) (m := MBody.call j arg) (f := some v) rfl _).symm.trans h')

theorem MBodyRecovers.bind {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop} {target : ∀ i, In i → Result (Out i)} {α β : Type}
    {first : Result α} {next : α → Result β}
    {b : MBody σ I In Out α} {g : α → MBody σ I In Out β}
    (hb : MBodyRecovers P target first b) (hg : ∀ a, MBodyRecovers P target (next a) (g a)) :
    MBodyRecovers P target (first >>= next) (b.bind g) := by
  intro callCore recovers q y rest run
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  obtain ⟨a, mid, front, back⟩ := steps.split_mbind
  exact RecoversOn.bind (hb callCore recovers) (fun a => hg a callCore recovers) q y rest
    (by rw [bindCore_ok front]; exact back)

/-- Local reasoning about a recursive group's returning runs can use the generated subrun of
each group-internal call, along with its specification. -/
theorem Body.mutual_spec_of_runs {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    (hrec : ∀ i x, MBodySpec
      (fun j a q w mid =>
        (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = ok (w, mid) ∧
          spec j a q w mid)
      (spec i x) (bodies i x))
    (i₀ : I) (x₀ : In i₀) :
    CoreSpec (spec i₀ x₀) ((Body.mutual bodies i₀ x₀).eval (Body.mutual bodies i₀ x₀).entry) := by
  have oracle : ∀ j (a : In j), CoreSpec
      (fun q w mid =>
        (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = ok (w, mid) ∧
          spec j a q w mid) (guarded bodies spec j a) := by
    intro j a q w mid answered
    unfold guarded at answered
    split at answered
    · rename_i run
      simpa only [Result.ok_injective answered] using Classical.choose_spec run
    · exact (div_not_ok answered).elim
  have main : ∀ n j (a : In j) q w mid,
      RunsN (Body.mutual bodies j a).step (Body.mutual bodies j a).entry q w mid n → spec j a q w mid := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j a q w mid run
      exact hrec j a (guarded bodies spec) oracle q w mid
        (walk j a n (fun j' a' q' w' mid' n₁ lt small => ih n₁ lt j' a' q' w' mid' small)
          n le_rfl _ q w mid run)
  intro q out rest run
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  exact main n i₀ x₀ q out rest steps

/-- The induction over a recursive group's pure bodies: if every member's local body satisfies its specification
whenever the group-internal calls satisfy theirs, the compiled `Body.mutual` satisfies its member's specification. -/
theorem Body.mutual_spec {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    (hrec : ∀ i x, MBodySpec spec (spec i x) (bodies i x))
    (i₀ : I) (x₀ : In i₀) :
    CoreSpec (spec i₀ x₀) ((Body.mutual bodies i₀ x₀).eval (Body.mutual bodies i₀ x₀).entry) :=
  Body.mutual_spec_of_runs bodies (fun i x callCore ih =>
    hrec i x callCore (fun j a q w mid answered => (ih j a q w mid answered).2)) i₀ x₀

/-- Unfold a returning mutual body into its local member with an oracle that supplies
only actual generated subruns. -/
theorem Body.mutual_local_run {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i)) {i₀ : I} {x₀ : In i₀}
    {q rest : Cursor σ} {out : Out i₀}
    (run : (Body.mutual bodies i₀ x₀).eval (Body.mutual bodies i₀ x₀).entry q = ok (out, rest)) :
    ∃ (calls : ∀ i, In i → Core σ (Out i)),
      (∀ j a, CoreSpec
        (fun q w mid => (Body.mutual bodies j a).eval (Body.mutual bodies j a).entry q = ok (w, mid))
        (calls j a)) ∧ (bodies i₀ x₀).evalWith calls (bodies i₀ x₀).entry q = ok (out, rest) := by
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  let spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop := fun _ _ _ _ _ => True
  refine ⟨guarded bodies spec, ?_, walk i₀ x₀ n (fun _ _ _ _ _ _ _ _ => True.intro)
    n le_rfl _ q out rest steps⟩
  intro j a q w mid answered
  unfold guarded at answered
  split at answered
  · rename_i h
    simpa only [Result.ok_injective answered] using h.choose_spec.1
  · exact (div_not_ok answered).elim

/-- Main recovery theorem for the explicit call-stack machine: if every member's local `MBody`
recovers `target i x` under per-reply predicate `P`, then the compiled `Body.mutual` recovers
`target i₀ x₀` under `P`. -/
theorem Body.mutual_recovers {I : Type} {In Out : I → Type}
    {P : ReplyAt σ → Prop}
    {target : ∀ i, In i → Result (Out i)}
    (bodies : ∀ i, In i → MBody σ I In Out (Out i))
    (hrec : ∀ i x, MBodyRecovers P target (target i x) (bodies i x))
    (i₀ : I) (x₀ : In i₀) :
    RecoversOn P (target i₀ x₀)
      ((Body.mutual bodies i₀ x₀).eval (Body.mutual bodies i₀ x₀).entry) :=
  Body.mutual_spec (spec := fun i x q w mid => ∃ used, q = used ++ mid ∧ (AllReplies P used → target i x = ok w))
    bodies (fun i x callCore hc => hrec i x callCore hc) i₀ x₀

/-- A local `MBody` paired with its `sourceCall`-recovery proof against `target`. -/
structure MBodyImpl {I : Type} {In Out : I → Type} (source : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (target : ∀ i, In i → Result (Out i)) {α : Type} (original : Result α) where
  body : MBody σ I In Out α
  recovers : MBodyRecovers (fun r => source r.site r.arg = ok r.val) target original body

def MBodyImpl.of_eq {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} {α : Type} {o₁ o₂ : Result α}
    (h : o₁ = o₂) (m : MBodyImpl source target o₂) : MBodyImpl source target o₁ :=
  ⟨m.body, m.recovers.of_eq h⟩

def MBodyImpl.ofBody {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} {α : Type} {original : Result α}
    (b : BodyImplementation source original) : MBodyImpl source target original :=
  ⟨MBody.ofBody b.body, MBodyRecovers.ofBody b.agrees b.recovers⟩

def MBodyImpl.lift {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} {α : Type} (original : Result α) :
    MBodyImpl source target original :=
  ⟨MBody.lift original, MBodyRecovers.lift original⟩

noncomputable def MBodyImpl.read {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)}
    (site : σ.Site) (arg : σ.Arg site) :
    MBodyImpl source target (source site arg) :=
  ⟨MBody.read site arg, MBodyRecovers.read site arg (fun _ _ h => h)⟩

def MBodyImpl.call {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} (j : I) (arg : In j) :
    MBodyImpl source target (target j arg) :=
  ⟨MBody.call j arg, MBodyRecovers.call j arg⟩

def MBodyImpl.bind {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} {α β : Type} {first : Result α} {next : α → Result β}
    (f : MBodyImpl source target first) (g : ∀ a, MBodyImpl source target (next a)) :
    MBodyImpl source target (first >>= next) :=
  ⟨f.body.bind (fun a => (g a).body), MBodyRecovers.bind f.recovers (fun a => (g a).recovers)⟩

/-- Compare local bodies before instantiating the recursive call oracle. -/
theorem MBodyImpl.recoversBody {I : Type} {In Out : I → Type}
    {source : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}
    {target : ∀ i, In i → Result (Out i)} {α : Type} {original : Result α}
    (self : MBodyImpl source target original) (b : MBody σ I In Out α) (h : self.body = b) :
    MBodyRecovers (fun r => source r.site r.arg = ok r.val) target original b := by
  cases h
  exact self.recovers

/-- Compose local recoveries using pointwise equality of the continuation bodies. -/
def MBodyImpl.bindBody {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)} {α β : Type} {first : Result α} {next : α → Result β}
    (f : MBodyImpl source target first) (g : ∀ a, MBodyImpl source target (next a))
    (left : MBody σ I In Out α) (right : α → MBody σ I In Out β)
    (hl : f.body = left) (hr : ∀ a, (g a).body = right a) : MBodyImpl source target (first >>= next) :=
  ⟨left.bind right, (f.bind g).recoversBody _ (congrArg₂ MBody.bind hl (funext hr))⟩

theorem MBody.dite_recovers {I : Type} {In Out : I → Type} {P : ReplyAt σ → Prop}
    {target : ∀ i, In i → Result (Out i)} {c : Prop} (inst : Decidable c) {α : Type} {original : Result α}
    {b₁ : c → MBody σ I In Out α} {b₂ : ¬c → MBody σ I In Out α}
    (r₁ : ∀ h, MBodyRecovers P target original (b₁ h)) (r₂ : ∀ h, MBodyRecovers P target original (b₂ h)) :
    MBodyRecovers P target original (@dite _ c inst b₁ b₂) := by
  cases inst with
  | isTrue h => exact r₁ h
  | isFalse h => exact r₂ h

/-- A conditional of local members implementing the same source. -/
noncomputable def MBodyImpl.dite {I : Type} {In Out : I → Type} {target : ∀ i, In i → Result (Out i)} {α : Type}
    {original : Result α} (c : Prop) (inst : Decidable c) (t : c → MBodyImpl source target original)
    (e : ¬c → MBodyImpl source target original) : MBodyImpl source target original :=
  ⟨@_root_.dite _ c inst (fun h => (t h).body) (fun h => (e h).body),
    MBody.dite_recovers inst (fun h => (t h).recovers) (fun h => (e h).recovers)⟩

/-- Compile a recursive or mutually recursive group of local `MBodyImpl`s into a
`BodyImplementation source (target i₀ x₀)`. Needs only each member's unfolding equation (via
`MBodyImpl.of_eq` inside each member). -/
noncomputable def BodyImplementation.mutual {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)}
    (members : ∀ i (x : In i), MBodyImpl source target (target i x))
    (i₀ : I) (x₀ : In i₀) : BodyImplementation source (target i₀ x₀) :=
  let bodies := fun i x => (members i x).body
  ⟨Body.mutual bodies i₀ x₀, Body.mutual_recovers bodies (fun i x => (members i x).recovers) i₀ x₀⟩

/-- Convenience specialization of `BodyImplementation.mutual` for a single recursive function
(`I := Unit`, covering both tail loops and non-tail single recursion). -/
noncomputable def BodyImplementation.fix {A B : Type} {f : A → Result B}
    (member : ∀ x : A, MBodyImpl (I := Unit) (In := fun _ => A) (Out := fun _ => B) source (fun _ => f) (f x))
    (x₀ : A) : BodyImplementation source (f x₀) :=
  BodyImplementation.mutual (fun _ x => member x) () x₀

/-- A cast along an equation whose motive ignores the index is the cast value. A match on literals compiles to such
casts. -/
theorem eqRec_const {α : Sort _} {a : α} {β : Sort _} (m : β) {b : α} (h : a = b) :
    @Eq.rec α a (fun _ _ => β) m b h = m := by
  subst h; rfl

/-- `eqRec_const` for a cast function applied to its argument. -/
theorem eqRec_const_apply {α : Sort _} {a : α} {γ : Sort _} {δ : γ → Sort _} (f : (x : γ) → δ x) {b : α}
    (h : a = b) (x : γ) : @Eq.rec α a (fun _ _ => (x : γ) → δ x) f b h x = f x := by
  subst h; rfl

section Combinators

variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor σ → Out i → Cursor σ → Prop}

theorem MBodySpec.mono {α : Type} {S S' : Cursor σ → α → Cursor σ → Prop} {m : MBody σ I In Out α}
    (h : MBodySpec spec S m) (hS : ∀ q a rest, S q a rest → S' q a rest) : MBodySpec spec S' m :=
  fun callCore hc q a rest run => hS q a rest (h callCore hc q a rest run)

theorem MBodySpec.ofBody {α : Type} {S : Cursor σ → α → Cursor σ → Prop} {b : Body σ α}
    (h : CoreSpec S (b.eval b.entry)) : MBodySpec spec S (MBody.ofBody b) := by
  intro callCore _ q x rest run
  have same : (MBody.ofBody (I := I) (In := In) (Out := Out) b).stepWith callCore = b.step := by
    funext f q
    have hb : (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f = (b.next f).toMNext := rfl
    unfold MBody.stepWith Body.step
    rw [hb]
    cases b.next f <;> rfl
  unfold MBody.evalWith at run
  rw [same] at run
  exact h q x rest run

theorem MBodySpec.call (j : I) (arg : In j) : MBodySpec spec (spec j arg) (MBody.call j arg) := by
  intro callCore hc q x rest run
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  have first := stepWith_call (callCore := callCore) (m := MBody.call j arg) (f := none) rfl q
  cases steps with
  | done h =>
    obtain ⟨_, _, e⟩ := bind_eq_ok (first.symm.trans h)
    cases Result.ok_injective e
  | more h tail =>
    obtain ⟨⟨v, mid⟩, hv, e⟩ := bind_eq_ok (first.symm.trans h)
    cases Result.ok_injective e
    cases tail with
    | done h' =>
      cases Result.ok_injective
        ((stepWith_done (callCore := callCore) (m := MBody.call j arg) (f := some v) rfl _).symm.trans h')
      exact hc j arg _ _ _ hv
    | more h' _ =>
      cases Result.ok_injective
        ((stepWith_done (callCore := callCore) (m := MBody.call j arg) (f := some v) rfl _).symm.trans h')

theorem MBodySpec.bind {α β : Type} {S₁ : Cursor σ → α → Cursor σ → Prop} {S₂ : α → Cursor σ → β → Cursor σ → Prop}
    {b : MBody σ I In Out α} {g : α → MBody σ I In Out β}
    (hb : MBodySpec spec S₁ b) (hg : ∀ a, MBodySpec spec (S₂ a) (g a)) :
    MBodySpec spec (fun q y rest => ∃ a mid, S₁ q a mid ∧ S₂ a mid y rest) (b.bind g) := by
  intro callCore hc q y rest run
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ run
  obtain ⟨a, mid, front, back⟩ := steps.split_mbind
  exact ⟨a, mid, hb callCore hc q a mid front, hg a callCore hc mid y rest back⟩

/-- Any body satisfies the trivial specification. -/
theorem MBodySpec.true {α : Type} {S : Cursor σ → α → Cursor σ → Prop} {m : MBody σ I In Out α}
    (h : ∀ q a rest, S q a rest) : MBodySpec spec S m :=
  fun _ _ q a rest _ => h q a rest

/-- A lifted source step consumes no reply and returns its value. -/
theorem MBodySpec.lift {α : Type} (v : Result α) :
    MBodySpec spec (fun q a rest => v = ok a ∧ rest = q) (MBody.lift (I := I) (In := In) (Out := Out) v) := by
  refine MBodySpec.ofBody fun q a mid run => ?_
  rw [Body.lift_eval] at run
  unfold liftCore at run
  obtain ⟨y, hy, he⟩ := bind_eq_ok run
  cases Prod.mk.inj (Result.ok_injective he) with
  | intro h1 h2 => subst h1; subst h2; exact ⟨hy, rfl⟩

/-- An option match of local bodies is specified when both branches are. -/
theorem MBodySpec.option_cases {γ α : Type} {S : Cursor σ → α → Cursor σ → Prop} {o : Option γ}
    {none' : MBody σ I In Out α} {some' : γ → MBody σ I In Out α}
    (h₁ : MBodySpec spec S none') (h₂ : ∀ n, MBodySpec spec S (some' n)) :
    MBodySpec spec S (Option.casesOn (motive := fun _ => MBody σ I In Out α) o none' some') := by
  cases o
  · exact h₁
  · exact h₂ _

/-- A lifted source step consumes no reply: the rest of the body is specified for each value it returns. -/
theorem MBodySpec.lift_bind {α β : Type} {S : Cursor σ → β → Cursor σ → Prop} {v : Result α}
    {g : α → MBody σ I In Out β} (h : ∀ a, v = ok a → MBodySpec spec S (g a)) :
    MBodySpec spec S ((MBody.lift v).bind g) := by
  refine (MBodySpec.bind (S₁ := fun q a mid => v = ok a ∧ mid = q)
    (S₂ := fun a q y rest => v = ok a → S q y rest) ?_ ?_).mono ?_
  · exact MBodySpec.lift v
  · intro a
    by_cases hv : v = ok a
    · exact (h a hv).mono fun _ _ _ s _ => s
    · exact MBodySpec.true fun _ _ _ e => absurd e hv
  · rintro q y rest ⟨a, mid, ⟨hv, rfl⟩, s⟩
    exact s hv

/-- A site read consumes exactly the next reply, at its site and argument. -/
theorem MBodySpec.read_bind {β : Type} {S : Cursor σ → β → Cursor σ → Prop} {k : σ.Site} {arg : σ.Arg k}
    {g : σ.Reply k → MBody σ I In Out β}
    (h : ∀ v t, MBodySpec spec (fun q y rest => S (⟨k, arg, v, t⟩ :: q) y rest) (g v)) :
    MBodySpec spec S ((MBody.read k arg).bind g) := by
  refine (MBodySpec.bind (S₁ := fun q v mid => ∃ t, q = ⟨k, arg, v, t⟩ :: mid)
    (S₂ := fun v q y rest => ∀ t, S (⟨k, arg, v, t⟩ :: q) y rest) ?_ ?_).mono ?_
  · refine MBodySpec.ofBody fun q v mid run => ?_
    rw [Body.read_eval] at run
    exact (takeReply_ok_iff k arg v q mid).1 run
  · intro v callCore hc q y rest run t
    exact h v t callCore hc q y rest run
  · rintro q y rest ⟨v, mid, ⟨t, rfl⟩, s⟩
    exact s t

/-! #### Forward reasoning on one returning run against a fixed oracle -/

/-- A returning run of a sequence runs its first part, then the continuation at the value it returned. -/
theorem MBody.evalWith_bind_ok {α β : Type} {callCore : ∀ i, In i → Core σ (Out i)}
    {b : MBody σ I In Out α} {g : α → MBody σ I In Out β} {q rest : Cursor σ} {y : β}
    (h : (b.bind g).evalWith callCore (b.bind g).entry q = ok (y, rest)) :
    ∃ a mid, b.evalWith callCore b.entry q = ok (a, mid) ∧ (g a).evalWith callCore (g a).entry mid = ok (y, rest) := by
  obtain ⟨n, steps⟩ := runsN_of_repeat _ _ _ _ _ h
  exact steps.split_mbind

/-- A returning lifted source step returns its value and consumes nothing. -/
theorem MBody.evalWith_lift_ok {α : Type} {callCore : ∀ i, In i → Core σ (Out i)} {v : Result α}
    {q rest : Cursor σ} {a : α}
    (h : (MBody.lift (I := I) (In := In) (Out := Out) v).evalWith callCore
      (MBody.lift (I := I) (In := In) (Out := Out) v).entry q = ok (a, rest)) : v = ok a ∧ rest = q :=
  MBodySpec.lift (spec := fun _ _ _ _ _ => True) v callCore (fun _ _ _ _ _ _ => trivial) q a rest h

/-- A returning group-internal call is the oracle's run. -/
theorem MBody.evalWith_call_ok {callCore : ∀ i, In i → Core σ (Out i)} {j : I} {x : In j}
    {q rest : Cursor σ} {a : Out j}
    (h : (MBody.call j x).evalWith callCore (MBody.call (σ := σ) (Out := Out) j x).entry q = ok (a, rest)) :
    callCore j x q = ok (a, rest) :=
  MBodySpec.call (spec := fun i x q w mid => callCore i x q = ok (w, mid)) j x callCore
    (fun _ _ _ _ _ h => h) q a rest h

/-- A returning embedded body is that body's own run. -/
theorem MBody.evalWith_ofBody_ok {α : Type} {callCore : ∀ i, In i → Core σ (Out i)} {b : Body σ α}
    {q rest : Cursor σ} {a : α}
    (h : (MBody.ofBody (I := I) (In := In) (Out := Out) b).evalWith callCore
      (MBody.ofBody (I := I) (In := In) (Out := Out) b).entry q = ok (a, rest)) :
    b.eval b.entry q = ok (a, rest) :=
  MBodySpec.ofBody (spec := fun _ _ _ _ _ => True) (S := fun q a rest => b.eval b.entry q = ok (a, rest))
    (fun _ _ _ h => h) callCore (fun _ _ _ _ _ _ => trivial) q a rest h

end Combinators

end Leap.Host.Occurrence
