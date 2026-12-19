module

public import LeapRefinement.Host.SessionProgram
public import LeapRefinement.Host.SiteCode
public import LeapRefinement.Host.SameHistories
public import LeapRefinement.Host.Twin.Program
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.Twin.CoarseEntry
public import LeapRefinement.Host.Twin.Same
public import LeapRefinement.Host.SameHistoriesCongr
meta import LeapRefinement.Host.SameCores

/-! Obligation 1: each entry the fine host runs admits the histories of the twin's body expanded by the fine
interpretation of the cut keys. The proofs pair the two bodies' shapes (`same_histories`), with the generated
comparisons of the cores they call (`Host/Twin/Same`). -/

@[expose] public section

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence Leap.Statement

namespace Leap.EndStatement

/-- A session call's twin entry body: its coarse entry expanded by the fine interpretation of the cut keys. -/
noncomputable def twinEntryBody (c : Call) (args : SessionArgs c) :
    Body Generated.signature (sessionEntryCode c args).Output :=
  (coarseEntry c args).body.expand Twin.fineOp

/-- Obligation 1, session entries: the pinned entry code and the twin's entry body expanded by the fine
interpretation of the cut keys admit the same histories. -/
theorem sessionEntry_sameHistories (c : Call) (args : SessionArgs c) :
    Body.SameHistories (sessionEntryCode c args).body (twinEntryBody c args) := by
  cases c with
  | inspect _ op => cases op <;> same_histories
  | viewOp _ op => cases op <;> same_histories
  | _ => same_histories

/-- Obligation 1, the checking threads: the work a pool's worker runs, as the pinned worker code embeds it, and the
twin's work body expanded. -/
theorem workRun_sameHistories (w : parse.Work) :
    Body.SameHistories (Leap.Host.Generated.Body.Kernel.parse.Work.run w)
      ((Leap.Host.Twin.Body.Kernel.parse.Work.run w).expand Twin.fineOp) := by
  same_histories

/-- Obligation 1, the `catch_worker` closures: each arm's caught body, as the pinned site code runs it, and the twin's
body expanded. -/
theorem catchCursor_sameHistories (s : parse.WorkerState parse.Cursor) (o : parse.Progress) (f : Unit) :
    Body.SameHistories (Leap.Host.Generated.Body.SiteSource.catchWorkerCursor s o f)
      ((Leap.Host.Twin.Body.PureSource.workerRunCursor s o).expand Twin.fineOp) := by
  same_histories

theorem catchShared_sameHistories (s : parse.WorkerState parse.Shared) (o : parse.Progress) (f : Unit) :
    Body.SameHistories (Leap.Host.Generated.Body.SiteSource.catchWorkerShared s o f)
      ((Leap.Host.Twin.Body.PureSource.workerRunShared s o).expand Twin.fineOp) := by
  same_histories

theorem catchRecheck_sameHistories (s : parse.RecheckState) (o : parse.Progress) (f : Unit) :
    Body.SameHistories
      (Leap.Host.Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once f (s, o))
      ((Leap.Host.Twin.Body.Kernel.parse.recheck_run s o).expand Twin.fineOp) := by
  same_histories

end Leap.EndStatement
