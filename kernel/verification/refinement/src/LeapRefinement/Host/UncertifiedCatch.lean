module

public import LeapRefinement.Host.UncertifiedWorkers
public import LeapRefinement.Host.SimpleBridge
meta import LeapRefinement.Host.ReadsCores

/-! The two schedules and the recheck can only send jobs from their own batch. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel

private def outsideCatch : Generated.Site → Prop
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1
  | .catchWorker_parse_Input_recheck_0 => False
  | _ => True

def CatchFrom (jobs : List parse.Job) : (k : Generated.Site) → Generated.Arg k → Prop
  | .catchWorker_parse_worker_entry_0, (s, _, _) => s.jobs.val = jobs
  | .catchWorker_parse_worker_entry_1, (s, _, _) => s.jobs.val = jobs
  | .catchWorker_parse_Input_recheck_0, (s, _, _) => s.batch.jobs.val = jobs
  | _, _ => True

private theorem otherReads {α : Type} {jobs : List parse.Job} {b : Body Generated.signature α}
    (h : b.ReadsWithin outsideCatch) : b.RequestsWithin (CatchFrom jobs) := by
  intro f k a res reach step
  have bound := h f k a res reach step
  cases k <;> first | exact bound.elim | exact trivial

private theorem bindReads {α β : Type} {jobs : List parse.Job}
    {b : Body Generated.signature α} {g : α → Body Generated.signature β}
    (h : b.RequestsWithin (CatchFrom jobs)) (tail : ∀ v, (g v).RequestsWithin (CatchFrom jobs)) :
    (b.bind g).RequestsWithin (CatchFrom jobs) :=
  Body.RequestsWithin.bind_done h fun v _ => tail v

private theorem afterLift {α β : Type} {jobs : List parse.Job} {v : α}
    {g : α → Body Generated.signature β} (tail : (g v).RequestsWithin (CatchFrom jobs)) :
    ((Body.lift (ok v)).bind g).RequestsWithin (CatchFrom jobs) := by
  refine Body.RequestsWithin.bind_done (otherReads (Body.ReadsWithin.lift _)) ?_
  rintro w ⟨f, step⟩
  simp only [Body.lift, Result.match.ok, Next.done.injEq] at step
  subst w
  exact tail

private theorem catchRead {jobs : List parse.Job} {k : Generated.Site} {a : Generated.Arg k}
    (h : CatchFrom jobs k a) :
    (Body.read (σ := Generated.signature) k a).RequestsWithin (CatchFrom jobs) := by
  intro f k' a' res _ step
  cases f with
  | none =>
    simp only [Body.read, Next.read.injEq] at step
    obtain ⟨rfl, rfl, _⟩ := step
    exact h
  | some _ => simp [Body.read] at step

theorem work_catch_from (w : parse.Work) :
    (Generated.Body.Kernel.parse.Work.run w).RequestsWithin (CatchFrom w.jobs.val) := by
  rw [Generated.Body.Kernel.parse.Work.run.eq_body]
  cases w.share
  all_goals
    iterate 4 refine afterLift ?_
    first
    | rw [Generated.Body.Kernel.parse.worker_entry.i463611463.eq_body]
    | rw [Generated.Body.Kernel.parse.worker_entry.i443521468.eq_body]
  all_goals
    refine bindReads (otherReads (Body.ReadsWithin.lift _)) ?_
    intro base
    refine bindReads (otherReads (Body.ReadsWithin.lift _)) ?_
    intro budget
    refine bindReads (catchRead (by simp only [CatchFrom, alloc.sync.Arc.deref, alloc.vec.Vec.deref, Slice.from_val])) ?_
    rintro ⟨answer, progress⟩
    cases answer
    · exact otherReads (Body.ReadsWithin.lift _)
    · apply otherReads
      reads_within

theorem recheck_catch_from (s : parse.Input) (batch : parse.Batch) (seen : Slice Bool) (before : Usize) :
    (Generated.Body.Kernel.parse.Input.recheck s batch seen before).RequestsWithin
      (CatchFrom batch.jobs.val) := by
  rw [Generated.Body.Kernel.parse.Input.recheck.eq_body]
  refine bindReads (otherReads (Body.ReadsWithin.lift _)) ?_
  intro fork
  refine bindReads (otherReads (Body.ReadsWithin.lift _)) ?_
  intro base
  refine bindReads (otherReads ?_) ?_
  · reads_within
  intro pooled
  refine bindReads (otherReads (Body.ReadsWithin.lift _)) ?_
  intro budget
  refine bindReads (catchRead rfl) ?_
  intro reply
  exact otherReads (Body.ReadsWithin.lift _)

end Leap.Host.Occurrence

namespace Leap.EndStatement

open Kernel Leap.Statement Leap.Host Leap.Host.Occurrence

def catchEntry {A : ABI} : (k : CatchKind) → k.Arg → Entry A
  | .workerCursor, a => .site .catchWorker_parse_worker_entry_0 a
  | .workerShared, a => .site .catchWorker_parse_worker_entry_1 a
  | .recheck, a => .site .catchWorker_parse_Input_recheck_0 a

/-- Job indices in a recheck refer back to the batch. Workers use the slice passed to their
range scheduler, whether local or shared. -/
def catchJobs : (k : CatchKind) → k.Arg → List parse.Job
  | .workerCursor, (s, _, _) => s.jobs.val
  | .workerShared, (s, _, _) => s.jobs.val
  | .recheck, (s, _, _) => s.batch.jobs.val

/-- A direct catch request of the parent activation, before any choice of reply. -/
def catchRequest (ticket : Nat) : (kind : CatchKind) → kind.Arg → BindEvent
  | .workerCursor, a => .enter ticket .catchWorker_parse_worker_entry_0 a
  | .workerShared, a => .enter ticket .catchWorker_parse_worker_entry_1 a
  | .recheck, a => .enter ticket .catchWorker_parse_Input_recheck_0 a

/-- The selected slice is the parent's whole queue. This uses the request argument itself
and applies even if the child has not replied or the parent catches an error. -/
theorem catchJobs_eq {α : Type} {parent : Body Generated.signature α}
    {jobs : List parse.Job} {events : List BindEvent} {last} {ticket : Nat}
    (bound : parent.RequestsWithin (CatchFrom jobs))
    (hp : BodyPrefix parent (.running parent.entry) events last)
    (kind : CatchKind) (arg : kind.Arg) (request : catchRequest ticket kind arg ∈ events) :
    catchJobs kind arg = jobs := by
  have enter := bound.enters hp ticket
  cases kind with
  | workerCursor => exact enter .catchWorker_parse_worker_entry_0 arg request
  | workerShared => exact enter .catchWorker_parse_worker_entry_1 arg request
  | recheck => exact enter .catchWorker_parse_Input_recheck_0 arg request

/-- The fine caught closure body for each `catch_worker` arm. -/
noncomputable def catchFineBody : (k : CatchKind) → k.Arg → Body Generated.signature (k.OkVal × parse.Progress)
  | .workerCursor, (s, o, f) => Leap.Host.Generated.Body.SiteSource.catchWorkerCursor s o f
  | .workerShared, (s, o, f) => Leap.Host.Generated.Body.SiteSource.catchWorkerShared s o f
  | .recheck, (s, o, f) =>
      Leap.Host.Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once f (s, o)

/-- The selected closure cannot start transport on any sequence of replies, even if a
panic discards its result or the worker is lost before returning it. -/
def OrdinaryDispatch {α : Type} (parent : Body Generated.signature α) : Prop :=
  ∀ {events last ticket}, BodyPrefix parent (.running parent.entry) events last →
    ∀ kind arg, catchRequest ticket kind arg ∈ events →
      (catchFineBody kind arg).ReadsWithin OutsideTransport

theorem ordinaryDispatch_of_jobs {α : Type} {parent : Body Generated.signature α}
    {jobs : List parse.Job} (bound : parent.RequestsWithin (CatchFrom jobs))
    (safe : UncertifiedJobs jobs) : OrdinaryDispatch parent := by
  intro events last ticket hp kind arg request
  have h : UncertifiedJobs (catchJobs kind arg) := by
    rw [catchJobs_eq bound hp kind arg request]
    exact safe
  cases kind with
  | workerCursor => obtain ⟨s, p, f⟩ := arg; exact catchCursor_uncertified s p f h
  | workerShared => obtain ⟨s, p, f⟩ := arg; exact catchShared_uncertified s p f h
  | recheck => obtain ⟨s, p, f⟩ := arg; exact recheck_uncertified s p f h

private theorem saved_prefix {A p} {code : CodeTable A} {history lane n}
    {stack : List (Saved code p)} {saved : Saved code p}
    (frames : StackHistory history lane n stack) (live : saved ∈ stack) :
    SuspendedAt saved history := by
  induction frames with
  | nil => cases live
  | cons _ _ pref _ ih =>
    rcases List.mem_cons.mp live with rfl | mem
    · exact pref
    · exact ih mem

/-- At every cut of a replay, the actual child frame uses the pinned catch wrapper.
The bound includes an outstanding request and does not require the catch to return. -/
theorem catch_activation_prefix {A : ABI} {p : Nat} {code : CodeTable A} {entry}
    {history : List (Label A p)} {state : Activations code p} {lane} {saved : Saved code p}
    (pinned : CodePinned code entry) (replay : ActivationHistory history state)
    (live : saved ∈ state.stack lane)
    (kind : CatchKind) (arg : kind.Arg) (atCatch : saved.entry = catchEntry kind arg)
    (safe : (catchFineBody kind arg).ReadsWithin OutsideTransport) :
    ∀ ticket site a, .enter ticket site a ∈ bindEvents saved.activation history → OutsideTransport site := by
  have pref := saved_prefix (replay.frames lane) live
  have bound : (code saved.entry).body.ReadsWithin OutsideTransport := by
    rw [atCatch]
    cases kind with
    | workerCursor =>
      obtain ⟨s, o, f⟩ := arg
      erw [catchEntry, pinned.site, siteEntryCode]
      exact Body.ReadsWithin.bind safe (fun _ => Body.ReadsWithin.lift _)
    | workerShared =>
      obtain ⟨s, o, f⟩ := arg
      erw [catchEntry, pinned.site, siteEntryCode]
      exact Body.ReadsWithin.bind safe (fun _ => Body.ReadsWithin.lift _)
    | recheck =>
      obtain ⟨s, o, f⟩ := arg
      erw [catchEntry, pinned.site, siteEntryCode]
      exact Body.ReadsWithin.bind safe (fun _ => Body.ReadsWithin.lift _)
  have nonleaf : saved.entry.resourceLeaf = false := by rw [atCatch]; cases kind <;> rfl
  have allowed := (bound.prefix pref).1
  simpa only [Entry.events, nonleaf, Bool.false_eq_true, ↓reduceIte] using allowed

/-- Every direct catch request of this dispatch bounds the activated child's entire
prefix at any cut of the pinned execution. The ticket ties the child to that request.
No return event is needed from either activation. -/
theorem OrdinaryDispatch.bound {α : Type} {parent : Body Generated.signature α}
    (dispatch : OrdinaryDispatch parent)
    {A : ABI} {p : Nat} {code : CodeTable A} {entry} {history : List (Label A p)}
    {state : Activations code p} {lane} {saved : Saved code p}
    (pinned : CodePinned code entry) (replay : ActivationHistory history state)
    (live : saved ∈ state.stack lane) (kind : CatchKind) (arg : kind.Arg)
    (atCatch : saved.entry = catchEntry kind arg)
    {events last} (hp : BodyPrefix parent (.running parent.entry) events last)
    (request : catchRequest saved.activation.ticket.serial kind arg ∈ events) :
    ∀ ticket site a, .enter ticket site a ∈ bindEvents saved.activation history → OutsideTransport site :=
  catch_activation_prefix pinned replay live kind arg atCatch (dispatch hp kind arg request)

theorem Run.catch_activation_prefix {b : BuildIdentity} {H : Host sessionABI}
    (r : Run b H) {j : Nat} (hj : j ≤ r.log.length)
    {lane} {saved : Saved r.code r.p} (live : saved ∈ (r.states j).activations.stack lane)
    (kind : CatchKind) (arg : kind.Arg) (atCatch : saved.entry = catchEntry kind arg)
    {α : Type} {parent : Body Generated.signature α} {events last}
    (dispatch : OrdinaryDispatch parent) (hp : BodyPrefix parent (.running parent.entry) events last)
    (request : catchRequest saved.activation.ticket.serial kind arg ∈ events) :
    ∀ ticket site a, .enter ticket site a ∈ bindEvents saved.activation (r.log.take j) → OutsideTransport site :=
  dispatch.bound r.pinned (r.history j hj) live kind arg atCatch hp request

end Leap.EndStatement
