module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.BodyComposition

/-! A returned checkpoint draw has its linearization inside its own call brackets. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- The child starts waiting for its own counter observation. Its result has the
generated option type and the pack preserves both success and exhaustion. -/
def drawEntryCode {A : ABI} (arg : Generated.Arg DrawSite) : EntryCode (Entry.site (A := A) DrawSite arg) :=
  ⟨_, Body.read (σ := Generated.signature) DrawSite arg, id⟩

theorem drawEntry_consumes {A p} (arg : Generated.Arg DrawSite) (ticket : ResourceId p .invocation)
    (answer : Option UInt64) :
    BodyPrefix (drawEntryCode (A := A) arg).body (.running none) (drawInputs ticket arg answer)
      (.running (some (drawReply answer))) :=
  .enter rfl (.leave rfl (.stop _))

/-- Even if the prefix stops immediately after the physical update, the saved frame
contains its exact result, including a returned none at exhaustion. -/
theorem drawEntry_frames {A p} (arg : Generated.Arg DrawSite) (ticket : ResourceId p .invocation)
    (answer : Option UInt64) {before after}
    (read : BodyPrefix (drawEntryCode (A := A) arg).body before (drawInputs ticket arg answer) after) :
    before = .running none ∧ after = .running (some (drawReply answer)) := by
  cases read with
  | @reduce f _ _ _ step _ => cases f <;> cases step
  | @enter f _ _ resume _ _ _ step rest =>
    cases f with
    | some _ => cases step
    | none =>
      refine ⟨rfl, ?_⟩
      cases rest with
      | leave received exits =>
        cases received
        cases exits with
        | stop => rfl
        | reduce next _ => cases next

private def UnissuedFrom {p} (draws : DrawState p) (next : Nat) : Prop :=
  ∀ t : ResourceId p .invocation, next ≤ t.serial → draws.issued t = none

private theorem linearize_label {A p} {l : Label A p} {r : DrawRecord p}
    (event : l.drawEvent = some (.linearize r)) :
    l = ⟨⟨r.call.lane, r.call.parent⟩, .draw r.call.ticket r.call.arg r.answer⟩ := by
  obtain ⟨act, op⟩ := l
  cases op <;> simp only [Label.drawEvent, reduceCtorEq] at event
  case returnSite reply =>
    obtain ⟨site, arg, value, ticket⟩ := reply
    cases site <;> cases event
  case draw =>
    cases event
    rfl

private theorem ticket_bound {A p} {code : CodeTable A} {history : List (Label A p)}
    {s t : Activations code p} {owner : Activation p} {ticket arg reply}
    (step : ActivationStep s ⟨owner, .draw ticket arg reply⟩ t)
    (prev : ActivationHistory history s) : ticket.serial < s.nextTicket := by
  obtain ⟨_, _, _, head⟩ := step.draw_is_live
  have frames := prev.frames owner.lane
  rw [head] at frames
  cases frames with
  | cons _ issued _ _ => exact issued

private theorem advance_bound {A p} {code : CodeTable A} {history : List (Label A p)}
    {ops : PublicOps A p} {atom s t l}
    (step : BoundaryStep (code := code) ops atom history s l t)
    (prev : ActivationHistory history s.activations) (unissued : UnissuedFrom s.cells.draws s.nextTicket) :
    UnissuedFrom t.cells.draws t.nextTicket := by
  have monotone : s.nextTicket ≤ t.nextTicket := step.stack.current.monotone
  intro ticket future
  have absent := unissued ticket (monotone.trans future)
  have changeDraw := step.cells.draw
  cases ev : l.drawEvent with
  | none =>
    have same : t.cells.draws = s.cells.draws := by simpa [DrawAt, ev] using changeDraw
    simpa [same] using absent
  | some e =>
    have change : DrawStep s.cells.draws e t.cells.draws := by simpa [DrawAt, ev] using changeDraw
    generalize s.cells.draws = old at change absent
    generalize t.cells.draws = new at change ⊢
    cases change with
    | @linearize r _ _ _ _ =>
      have label := linearize_label ev
      have issued := ticket_bound (label ▸ step.stack) prev
      change r.call.ticket.serial < s.nextTicket at issued
      have ne : ticket ≠ r.call.ticket := by
        intro same
        subst ticket
        omega
      simpa [DrawState.mark, ne] using absent
    | @returned r pending =>
      have ne : ticket ≠ r.call.ticket := by
        intro same
        subst ticket
        rw [absent] at pending
        cases pending
      simpa [DrawState.mark, ne] using absent

private theorem replay_bound {A p} {code : CodeTable A} {ops : PublicOps A p} {atom history s ls t}
    (run : BoundaryReplay (code := code) ops atom history s ls t)
    (prev : ActivationHistory history s.activations) (unissued : UnissuedFrom s.cells.draws s.nextTicket) :
    UnissuedFrom t.cells.draws t.nextTicket := by
  induction run with
  | nil => exact unissued
  | cons step _ ih => exact ih (prev.step step.stack) (advance_bound step prev unissued)

private theorem begin_ticket {A p} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {ticket k arg}
    (step : ActivationStep s ⟨owner, .beginSite ticket k arg⟩ t) : ticket.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.beginSite ticket k arg)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | beginSite _ fresh _ => exact fresh

/-- The answer returned to the parent has a matching physical counter event between
the fresh instruction's entry and return on the common process log. -/
theorem BoundaryReplay.draw_between {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t prior inner later} {owner : Activation p} {ticket arg answer}
    (run : BoundaryReplay (code := code) ops atom [] s
      (prior ++ ⟨owner, .beginSite ticket DrawSite arg⟩ ::
        (inner ++ ⟨owner, .returnSite ⟨DrawSite, arg, answer, ticket.serial⟩⟩ :: later)) t)
    (emptyStacks : s.activations = Activations.empty code) (counter : s.cells.draws = DrawState.initial p) :
    ∃ i < inner.length, inner[i]? = some ⟨owner, .draw ticket arg (replyDraw answer)⟩ := by
  obtain ⟨before, after, front, enterStep, tail⟩ := run.stepAt
  have start : ActivationHistory [] s.activations := emptyStacks ▸ ActivationHistory.empty code
  have initial : UnissuedFrom s.cells.draws s.nextTicket := by rw [counter]; exact fun _ _ => rfl
  have absent := replay_bound front start initial ticket (begin_ticket enterStep.stack).ge
  have same : after.cells.draws = before.cells.draws := enterStep.cells.draw
  rw [← same] at absent
  let record : DrawRecord p := ⟨⟨owner.lane, owner.ticket, ticket, arg⟩, replyDraw answer⟩
  have atReturn : ((inner ++ ⟨owner, .returnSite ⟨DrawSite, arg, answer, ticket.serial⟩⟩ :: later).map (Label.drawEvent (A := A) (p := p)))[inner.length]? =
      some (some (.returned record)) := by
    rw [List.map_append, List.getElem?_append_right (by simp)]
    simp [record, Label.drawEvent, DrawSite]
  rcases tail.draws.returned_pending_or_earlier atReturn with pending | ⟨i, lt, linearized⟩
  · rw [show record.call.ticket = ticket from rfl, absent] at pending
    cases pending
  · rw [List.map_append, List.getElem?_append_left (by simpa using lt), List.getElem?_map] at linearized
    obtain ⟨l, read, event⟩ := Option.map_eq_some_iff.mp linearized
    exact ⟨i, lt, read.trans (congrArg some (linearize_label event))⟩

end Leap.Host.Occurrence
