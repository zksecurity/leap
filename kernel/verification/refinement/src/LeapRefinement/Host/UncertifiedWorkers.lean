module

public import LeapRefinement.Host.Uncertified
public import LeapRefinement.Host.PagesRelCoarse
public import LeapRefinement.Host.Generated.Reads.Sites
meta import LeapRefinement.Host.ReadsCores

/-! Selection from an uncertified batch, including checks whose results are lost to unwinding. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint

abbrev UncertifiedJobs (jobs : List parse.Job) : Prop := ∀ j ∈ jobs, j.cert = none

private theorem index_uncertified {jobs : Slice parse.Job} {index : Usize} {job : parse.Job}
    (h : UncertifiedJobs jobs.val) (eq : Slice.index_usize jobs index = .ok job) : job.cert = none := by
  apply h
  unfold Slice.index_usize at eq
  split at eq
  · simp at eq
  next y hy =>
    cases Result.ok_injective eq
    exact List.mem_of_getElem? hy

private abbrev SafeReads {α : Type} (b : Body Generated.signature α) :=
  PagesRel.Body.RelOK (fun k _ => OutsideTransport k) (fun _ _ _ => True) (fun _ => True) b

private theorem safeReads_of_bound {α : Type} {b : Body Generated.signature α}
    (h : b.ReadsWithin OutsideTransport) : SafeReads b :=
  ⟨fun f k a res hr hn => h f k a res (PagesRel.Body.ReachesWith.toReaches hr) hn, fun _ _ _ _ => trivial⟩

private theorem bound_of_safeReads {α : Type} {b : Body Generated.signature α}
    (h : SafeReads b) : b.ReadsWithin OutsideTransport := by
  intro f k a res hr hn
  refine h.1 f k a res ?_ hn
  clear hn
  induction hr with
  | entry => exact .entry
  | reduce _ step ih => exact .reduce ih step
  | read _ _ step ih => exact .read ih step trivial

private theorem check_positions_loop_uncertified (jobs : Slice parse.Job) (order : Slice Usize)
    (t : term.Terms) (ev : env.Environment) (st : nbe.Store) (covered : alloc.vec.Vec (Usize × Usize))
    (base : term.TermsCheckpoint) (budget : parse.CheckingBudget) (stop pos : Usize)
    (h : UncertifiedJobs jobs.val) :
    (Generated.Body.Kernel.parse.check_positions_loop jobs order t ev st covered base budget stop pos).ReadsWithin
      OutsideTransport := by
  rw [Generated.Body.Kernel.parse.check_positions_loop.eq_body]
  refine bound_of_safeReads (PagesRel.Body.RelOK.block
    (InOK := fun _ args => UncertifiedJobs args.1.val) (OutOK := fun _ _ => True) ?_ () _ h)
  rintro _ ⟨js, ord, terms, env, store, cov, cp, available, last, i⟩ hj
  refine PagesRel.MBody.RelOK.dite (fun _ => ?_) (fun _ => PagesRel.MBody.RelOK.lift fun _ _ => trivial)
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
  intro idx _
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun j : parse.Job => j.cert = none)
    (PagesRel.MBody.RelOK.lift fun _ hj' => index_uncertified hj hj') ?_
  intro j hj'
  refine PagesRel.MBody.RelOK.bind (PagesRel.MBody.RelOK.ofBody
    (safeReads_of_bound (check_one_uncertified terms env store j cp available hj'))) ?_
  rintro ⟨⟨t', s', r⟩, budget'⟩ _
  cases r with
  | Err => exact PagesRel.MBody.RelOK.lift fun _ _ => trivial
  | Ok u =>
    cases u
    refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
    intro _ _
    refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
    exact fun _ _ => PagesRel.MBody.RelOK.call hj

theorem check_positions_uncertified (t : term.Terms) (ev : env.Environment) (st : nbe.Store)
    (jobs : Slice parse.Job) (order : Slice Usize) (seg : Usize × Usize) (covered : alloc.vec.Vec (Usize × Usize))
    (base : term.TermsCheckpoint) (budget : parse.CheckingBudget) (h : UncertifiedJobs jobs.val) :
    (Generated.Body.Kernel.parse.check_positions t ev st jobs order seg covered base budget).ReadsWithin
      OutsideTransport := by
  rw [Generated.Body.Kernel.parse.check_positions.eq_body]
  rcases seg with ⟨start, stop⟩
  refine Body.ReadsWithin.bind (check_positions_loop_uncertified jobs order t ev st covered base budget stop start h) ?_
  rintro ⟨_, _, _, _, _⟩
  exact Body.ReadsWithin.lift _

private theorem recheck_loop_uncertified (rs : parse.RecheckState) (t : term.Terms) (st : nbe.Store)
    (batch : parse.Batch) (stop : Usize) (base : term.TermsCheckpoint) (prog : parse.Progress) (i : Usize)
    (h : UncertifiedJobs batch.jobs.val) :
    (Generated.Body.Kernel.parse.recheck_run_loop rs t st batch stop base prog i).ReadsWithin OutsideTransport := by
  rw [Generated.Body.Kernel.parse.recheck_run_loop.eq_body]
  refine bound_of_safeReads (PagesRel.Body.RelOK.block
    (InOK := fun _ args => UncertifiedJobs args.2.2.2.1.jobs.val) (OutOK := fun _ _ => True) ?_ () _ h)
  rintro _ ⟨state, terms, store, b, last, cp, progress, idx⟩ hj
  refine PagesRel.MBody.RelOK.dite (fun _ => ?_) (fun _ => PagesRel.MBody.RelOK.lift fun _ _ => trivial)
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
  intro seen _
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun step =>
    match step with
    | .inl (_, _, nextBatch, _) => UncertifiedJobs nextBatch.jobs.val
    | .inr _ => True) ?_ ?_
  · refine PagesRel.MBody.RelOK.dite (fun _ => PagesRel.MBody.RelOK.lift ?_) (fun _ => ?_)
    · intro v hv
      cases Result.ok_injective hv
      exact hj
    refine PagesRel.MBody.RelOK.bind (Q₁ := fun v => v = b.jobs)
      (PagesRel.MBody.RelOK.lift fun _ hv => (Result.ok_injective hv).symm) ?_
    rintro _ rfl
    refine PagesRel.MBody.RelOK.bind (Q₁ := fun j : parse.Job => j.cert = none)
      (PagesRel.MBody.RelOK.lift ?_) ?_
    · intro j hidx
      change Slice.index_usize (alloc.sync.Arc.deref b.jobs).slice idx = .ok j at hidx
      exact index_uncertified hj hidx
    intro j hcert
    refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
    intro ev _
    refine PagesRel.MBody.RelOK.bind (PagesRel.MBody.RelOK.ofBody
      (safeReads_of_bound (check_one_uncertified terms ev store j cp progress.budget hcert))) ?_
    rintro ⟨⟨t', s', r⟩, budget'⟩ _
    cases r with
    | Err => exact PagesRel.MBody.RelOK.lift fun _ hv => by cases Result.ok_injective hv; trivial
    | Ok u =>
      cases u
      exact PagesRel.MBody.RelOK.lift fun _ hv => by cases Result.ok_injective hv; exact hj
  · rintro (⟨t', s', b', p'⟩ | out) hstep
    · refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
      exact fun _ _ => PagesRel.MBody.RelOK.call hstep
    · exact PagesRel.MBody.RelOK.lift fun _ _ => trivial

theorem recheck_uncertified (s : parse.RecheckState) (p : parse.Progress) (f : Unit)
    (h : UncertifiedJobs s.batch.jobs.val) :
    (Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once
      f (s, p)).ReadsWithin OutsideTransport := by
  rw [Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once.eq_body,
    Generated.Body.Kernel.parse.recheck_run.eq_body]
  refine Body.ReadsWithin.bind (recheck_loop_uncertified s s.terms s.store s.batch s.before s.base p 0#usize h) ?_
  rintro ⟨_, _, _⟩
  exact Body.ReadsWithin.lift _

private abbrev WorkerLoopIn (R : Type) := Slice parse.Job × Slice Usize × R × term.Terms × env.Environment ×
  nbe.Store × term.TermsCheckpoint × parse.Progress × alloc.vec.Vec (Usize × Usize)

private abbrev WorkerLoopOut (R : Type) := term.Terms × nbe.Store ×
  core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) × R ×
  parse.Progress × alloc.vec.Vec (Usize × Usize)

private noncomputable def workerLoopBody {R : Type}
    (next : R → MBody Generated.signature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R)
      (Option (Usize × Usize) × R)) (_ : Unit) (args : WorkerLoopIn R) :
    MBody Generated.signature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R) (WorkerLoopOut R) :=
  let (jobs, order, ranges, terms, env, store, cp, progress, covered) := args
  (next ranges).bind fun result =>
    Option.casesOn result.1
      (MBody.lift (.ok (terms, store, .Ok (), result.2, progress, covered))) fun range =>
      (MBody.lift (Slice.index_usize order range.1)).bind fun index =>
        (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.check_positions
          terms env store jobs order range covered cp progress.budget)).bind fun checked =>
          (MBody.lift (core.result.Result.is_err checked.1.2.2)).bind fun bad =>
            if _ : bad = true then
              MBody.lift (.ok (checked.1.1, checked.1.2.1, checked.1.2.2, result.2,
                { «at» := index, budget := checked.2.2 }, checked.2.1))
            else
              MBody.call () (jobs, order, result.2, checked.1.1, env, checked.1.2.1, cp,
                { «at» := index, budget := checked.2.2 }, checked.2.1)

private theorem worker_loop_uncertified {R : Type}
    (next : R → MBody Generated.signature Unit (fun _ => WorkerLoopIn R) (fun _ => WorkerLoopOut R)
      (Option (Usize × Usize) × R))
    (safe : ∀ rs, PagesRel.MBody.RelOK (fun k _ => OutsideTransport k) (fun _ _ _ => True)
      (fun _ args => UncertifiedJobs args.1.val) (fun _ _ => True) (fun _ => True) (next rs))
    (args : WorkerLoopIn R) (h : UncertifiedJobs args.1.val) :
    (Body.mutual (workerLoopBody next) () args).ReadsWithin OutsideTransport := by
  refine bound_of_safeReads (PagesRel.Body.RelOK.block
    (InOK := fun _ (a : WorkerLoopIn R) => UncertifiedJobs a.1.val) (OutOK := fun _ _ => True) ?_ () args h)
  rintro _ ⟨jobs, order, ranges, terms, env, store, cp, progress, covered⟩ hj
  refine PagesRel.MBody.RelOK.bind (safe ranges) ?_
  rintro ⟨(_ | seg), rs⟩ _
  · exact PagesRel.MBody.RelOK.lift fun _ _ => trivial
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
  intro idx _
  refine PagesRel.MBody.RelOK.bind (PagesRel.MBody.RelOK.ofBody
    (safeReads_of_bound (check_positions_uncertified terms env store jobs order seg covered cp progress.budget hj))) ?_
  intro result _
  refine PagesRel.MBody.RelOK.bind (Q₁ := fun _ => True) (PagesRel.MBody.RelOK.lift fun _ _ => trivial) ?_
  intro bad _
  exact PagesRel.MBody.RelOK.dite (fun _ => PagesRel.MBody.RelOK.lift fun _ _ => trivial)
    (fun _ => PagesRel.MBody.RelOK.call hj)

theorem catchCursor_uncertified (s : parse.WorkerState parse.Cursor) (p : parse.Progress) (f : Unit)
    (h : UncertifiedJobs s.jobs.val) :
    (Generated.Body.SiteSource.catchWorkerCursor s p f).ReadsWithin OutsideTransport := by
  rw [Generated.Body.SiteSource.catchWorkerCursor.eq_body,
    Generated.Body.Kernel.parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once.i3982780903.eq_body,
    Generated.Body.Kernel.parse.worker_run.i463125415.eq_body]
  refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
  rw [Generated.Body.Kernel.parse.worker_loop.i2696441044.eq_body]
  refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
  rw [Generated.Body.Kernel.parse.worker_loop_loop.i4026835481.eq_body]
  refine worker_loop_uncertified (R := parse.Cursor) (fun rs => MBody.lift (parse.Cursor.Insts.Leap_kernelParseRanges.next_range rs)) ?_ _ h
  intro rs
  exact PagesRel.MBody.RelOK.lift fun _ _ => trivial

theorem catchShared_uncertified (s : parse.WorkerState parse.Shared) (p : parse.Progress) (f : Unit)
    (h : UncertifiedJobs s.jobs.val) :
    (Generated.Body.SiteSource.catchWorkerShared s p f).ReadsWithin OutsideTransport := by
  rw [Generated.Body.SiteSource.catchWorkerShared.eq_body,
    Generated.Body.Kernel.parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once.i2817132188.eq_body,
    Generated.Body.Kernel.parse.worker_run.i2259731548.eq_body]
  refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
  rw [Generated.Body.Kernel.parse.worker_loop.i1799553023.eq_body]
  refine Body.ReadsWithin.bind ?_ (fun _ => Body.ReadsWithin.lift _)
  rw [Generated.Body.Kernel.parse.worker_loop_loop.i666036354.eq_body]
  refine worker_loop_uncertified (R := parse.Shared) (fun rs => MBody.ofBody (Generated.Body.Kernel.parse.Shared.Insts.Leap_kernelParseRanges.next_range rs)) ?_ _ h
  intro rs
  refine PagesRel.MBody.RelOK.ofBody (safeReads_of_bound ?_)
  reads_within

end Leap.Host.Occurrence
