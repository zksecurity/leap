module

public import LeapRefinement.Host.Occurrence
public import LeapRefinement.Host.Repeat

/-! A finite execution of one body's generated binds. The saved frame includes its
program counter and live locals. Waiting saves the continuation before an instruction
returns, so observing an entry never supplies a value to its caller. -/

@[expose] public section

namespace Leap.Host.Occurrence

inductive Next (σ : Signature) (Frame Output : Type) where
  | reduce (frame : Frame)
  | read (site : σ.Site) (arg : σ.Arg site) (resume : σ.Reply site → Frame)
  | done (value : Output)
  | fail (error : Aeneas.Std.Error)
  | diverge
  | unwind (error : Aeneas.Std.Error)
  | abort (error : Aeneas.Std.Error)

/-- The transition function is fixed by the body, including the captures at entry; its reads are sites of `σ`. -/
structure Body (σ : Signature) (Output : Type) where
  Frame : Type
  entry : Frame
  next : Frame → Next σ Frame Output

inductive CursorState (Frame : Type) where
  | running (frame : Frame)
  | waiting (frame : Frame) (ticket : Nat)

inductive BindEvent where
  | enter (ticket : Nat) (site : Generated.Site) (arg : Generated.Arg site)
  | leave (reply : ReplyAt Generated.signature)

def bindEvents {A p} (owner : Activation p) (ls : List (Label A p)) : List BindEvent :=
  ls.filterMap fun l =>
    if l.activation = owner then
      match l.observation with
      | .beginSite t k a => some (.enter t.serial k a)
      | .returnSite r => some (.leave r)
      | _ => none
    else none

/-- Reductions may stop at any intermediate frame. Only the matching return
resumes an outstanding instruction. This relation covers finite slices of loops. -/
inductive BodyPrefix {α} (b : Body Generated.signature α) :
    CursorState b.Frame → List BindEvent → CursorState b.Frame → Prop where
  | stop (atFrame) : BodyPrefix b atFrame [] atFrame
  | reduce {f g xs final} (atBind : b.next f = .reduce g)
      (tail : BodyPrefix b (.running g) xs final) :
      BodyPrefix b (.running f) xs final
  | enter {f k a resume t xs final} (atBind : b.next f = .read k a resume)
      (tail : BodyPrefix b (.waiting f t) xs final) :
      BodyPrefix b (.running f) (.enter t k a :: xs) final
  | leave {f k a resume t v xs final} (atBind : b.next f = .read k a resume)
      (tail : BodyPrefix b (.running (resume v)) xs final) :
      BodyPrefix b (.waiting f t) (.leave ⟨k, a, v, t⟩ :: xs) final

def Body.finished {α} (b : Body Generated.signature α) (xs : List BindEvent) (value : α) : Prop :=
  ∃ f, BodyPrefix b (.running b.entry) xs (.running f) ∧ b.next f = .done value

/-- The unwinding slice ends at its first actual unwind. The destructor and handler
activations which follow have their own frames. -/
def Body.unwound {α} (b : Body Generated.signature α) (xs : List BindEvent) (error : Aeneas.Std.Error) : Prop :=
  ∃ f, BodyPrefix b (.running b.entry) xs (.running f) ∧ b.next f = .unwind error

theorem BodyPrefix.append {α} {b : Body Generated.signature α} {i j k first later}
    (h : BodyPrefix b i first j) (tail : BodyPrefix b j later k) :
    BodyPrefix b i (first ++ later) k := by
  induction h with
  | stop => exact tail
  | reduce step _ ih => exact .reduce step (ih tail)
  | enter step _ ih => exact .enter step (ih tail)
  | leave step _ ih => exact .leave step (ih tail)

open Aeneas Aeneas.Std Result

def BindEvent.reply : BindEvent → Option (ReplyAt Generated.signature)
  | .leave r => some r
  | .enter .. => none

theorem bindEvents_replies {A p} (owner : Activation p) (ls : List (Label A p)) :
    (bindEvents owner ls).filterMap BindEvent.reply = cursorFor owner ls := by
  unfold bindEvents cursorFor directReply
  rw [List.filterMap_filterMap]
  congr 1
  funext l
  by_cases h : l.activation = owner
  · simp only [h, ↓reduceIte]
    cases l.observation <;> rfl
  · simp only [h, ↓reduceIte, Option.bind_none]
    cases l.observation <;> rfl

def CursorState.frame {F} : CursorState F → F
  | .running f | .waiting f _ => f

noncomputable def Body.step {σ α} (b : Body σ α) (f : b.Frame) :
    Core σ (Sum α b.Frame) :=
  match b.next f with
  | .reduce next => pureCore (.inr next)
  | .read site arg resume => bindCore (takeReply site arg) (fun v => pureCore (.inr (resume v)))
  | .done v => pureCore (.inl v)
  | .fail error | .unwind error | .abort error => fun _ => .fail error
  | .diverge => fun _ => .div

noncomputable def Body.eval {σ α} (b : Body σ α) (f : b.Frame) := repeatCore b.step f

theorem BodyPrefix.eval_append {α} {b : Body Generated.signature α} {i j events}
    (h : BodyPrefix b i events j) (suffix : Cursor Generated.signature) :
    b.eval i.frame (events.filterMap BindEvent.reply ++ suffix) = b.eval j.frame suffix := by
  induction h with
  | stop => rfl
  | @reduce f g xs final atBind tail ih =>
    change repeatCore b.step f _ = _
    rw [repeatCore]
    simpa [Body.step, atBind, pureCore, Body.eval, CursorState.frame] using ih
  | enter atBind tail ih => exact ih
  | @leave f k a resume t v xs final atBind tail ih =>
    let rest := xs.filterMap BindEvent.reply ++ suffix
    have read : takeReply (σ := Generated.signature) k a (⟨k, a, v, t⟩ :: rest) = ok (v, rest) :=
      (takeReply_ok_iff ..).2 ⟨t, rfl⟩
    change repeatCore b.step f (⟨k, a, v, t⟩ :: rest) = _
    rw [repeatCore]
    simpa [Body.step, atBind, bindCore, read, pureCore, Body.eval, CursorState.frame, rest] using ih

theorem Body.finished_eval {α} {b : Body Generated.signature α} {events value}
    (h : b.finished events value) (suffix : Cursor Generated.signature) :
    b.eval b.entry (events.filterMap BindEvent.reply ++ suffix) = ok (value, suffix) := by
  obtain ⟨f, prefixRun, done⟩ := h
  have reached := prefixRun.eval_append suffix
  change b.eval b.entry _ = b.eval f suffix at reached
  rw [reached]
  unfold Body.eval
  rw [repeatCore]
  simp [Body.step, done, pureCore]

end Leap.Host.Occurrence
