module

public import LeapRefinement.Host.UncertifiedCatch
public import LeapRefinement.Host.JobFlow
public import LeapRefinement.Host.Twin.Reads
public import LeapRefinement.Host.Twin.CoarseEntry
public import LeapRefinement.Host.SessionPoolBody
meta import LeapRefinement.Host.ReadsCores

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host.Occurrence
open Leap.Refinement.Fixpoint

/-- Constraints on a submission apply at the request, irrespective of how it completes. -/
abbrev OrdinaryRequest := Jobs.ArgOK (fun j => j.cert = none)

/-- Bound every submission, without imposing any condition on replies or final values. -/
abbrev OrdinaryRequests {α : Type} (b : Body pureSignature α) :=
  Body.RelOK OrdinaryRequest (fun _ _ _ => True) (fun _ => True) b

private theorem other {α : Type} {b : Body pureSignature α}
    (h : b.ReadsWithin (fun k => Jobs.trivialSite k = true)) : OrdinaryRequests b :=
  Jobs.of_readsWithin _ h

private theorem before {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {Q : β → Prop} (h : OrdinaryRequests b)
    (tail : ∀ a, Body.RelOK OrdinaryRequest (fun _ _ _ => True) Q (g a)) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) Q (b.bind g) :=
  Body.RelOK.bind h (fun a _ => tail a)

private theorem beforeLift {α β : Type} {r : Result α} {g : α → Body pureSignature β}
    {Q : β → Prop}
    (tail : ∀ a, r = ok a → Body.RelOK OrdinaryRequest (fun _ _ _ => True) Q (g a)) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) Q ((Body.lift r).bind g) :=
  Body.RelOK.bind (Body.RelOK.lift (Q := fun v => r = ok v) (fun _ h => h)) tail

/-- A poisoned receiver cannot pass the readiness check that precedes dispatch. -/
def OrdinaryQueue (s : parse.Input) : Prop :=
  s.transaction_failed = false → UncertifiedJobs s.jobs.val

/-- Job flow for a receiver that can pass the readiness check. The generated bound
also tracks jobs left in the returned input for the next checkpoint or replay. -/
private theorem submissions {α : Type} {b : Body pureSignature α} {Q : α → Prop}
    (h : Body.RelOK OrdinaryRequest (fun _ _ _ => True) Q b) : OrdinaryRequests b :=
  ⟨h.1, fun _ _ _ _ => trivial⟩

private def refused {α ε : Type} (out : core.result.Result α ε × parse.Input) : Prop :=
  ∀ x, out.1 ≠ .Ok x

private theorem notReady {s : parse.Input} (failed : s.transaction_failed = true)
    {x} (eq : parse.transaction.Input.transaction_ready s = ok (.Ok x)) : False := by
  simp only [parse.transaction.Input.transaction_ready, failed, ↓reduceIte] at eq
  obtain ⟨_, _, eq⟩ := bind_eq_ok eq
  cases Result.ok_injective eq

private theorem failedFlush (s : parse.Input) (failed : s.transaction_failed = true) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) refused (Twin.Body.Kernel.parse.Input.flush s) := by
  rw [Twin.Body.Kernel.parse.Input.flush.eq_body, Twin.Body.Kernel.parse.Input.flush_with_order.eq_body]
  refine beforeLift ?_
  intro r eq
  cases r with
  | Ok _ => exact (notReady failed eq).elim
  | Err _ =>
    refine Body.RelOK.lift ?_
    intro v hv
    cases Result.ok_injective hv
    exact fun _ h => nomatch h

theorem flush_requests (s : parse.Input) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.Input.flush s) := by
  cases failed : s.transaction_failed with
  | false => exact submissions (Jobs.Body.Kernel.parse.Input.flush _ s (h failed))
  | true => exact submissions (failedFlush s failed)

private theorem failedCommit (s : parse.Input) (cp : parse.transaction.Checkpoint)
    (failed : s.transaction_failed = true) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) refused
      (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp) := by
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body]
  refine beforeLift ?_
  intro r _
  cases r with
  | Err _ =>
    refine Body.RelOK.lift ?_
    intro v hv
    cases Result.ok_injective hv
    exact fun _ h => nomatch h
  | Ok _ =>
    refine beforeLift ?_
    intro closes _
    refine beforeLift ?_
    intro state hs
    have same : state.1 = s := by
      split at hs <;> cases Result.ok_injective hs <;> rfl
    refine Body.RelOK.bind (Q₁ := fun branch => ∀ v, branch = .inr v → refused v) ?_ ?_
    · refine Body.RelOK.dite ?_ ?_
      · intro _
        refine before (other ?_) ?_
        · reads_within
        intro b
        refine Body.RelOK.lift ?_
        intro v hv x hx
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv
        · cases Result.ok_injective hv; cases hx
        obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        cases Result.ok_injective hv
        cases hx
        exact fun _ h => nomatch h
      · intro _
        refine Body.RelOK.lift ?_
        intro v hv x hx
        cases Result.ok_injective hv
        cases hx
    intro branch hb
    cases branch with
    | inr v =>
      refine Body.RelOK.lift ?_
      intro x hx
      cases Result.ok_injective hx
      exact hb v rfl
    | inl _ =>
      refine Body.RelOK.bind (failedFlush _ (same.symm ▸ failed)) ?_
      rintro ⟨r, st⟩ refusedFlush
      cases r with
      | Ok _ => exact (refusedFlush _ rfl).elim
      | Err _ =>
        refine Body.RelOK.lift ?_
        intro v hv
        cases Result.ok_injective hv
        exact fun _ h => nomatch h

private theorem commit (s : parse.Input) (cp : parse.transaction.Checkpoint)
    (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp) := by
  cases failed : s.transaction_failed with
  | false => exact submissions (Jobs.Body.Kernel.parse.transaction.Input.commit_checkpoint _ s (h failed) cp)
  | true => exact submissions (failedCommit s cp failed)

open Kernel.parse.artifact

private theorem failedOpen (s : parse.Input) (m : Module) (imports : ResolvedImports)
    (failed : s.transaction_failed = true) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) refused
      (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s m imports) := by
  rw [Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body]
  refine beforeLift ?_
  intro r eq
  cases r with
  | Ok _ => exact (notReady failed eq).elim
  | Err _ =>
    refine Body.RelOK.lift ?_
    intro v hv
    cases Result.ok_injective hv
    exact fun _ h => nomatch h

theorem begin_requests (s : parse.Input) (m : Module) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact s m) := by
  cases failed : s.transaction_failed with
  | false => exact submissions (Jobs.Body.Kernel.parse.artifact.Input.begin_module_artifact _ s (h failed) m)
  | true =>
    rw [Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact.eq_body]
    refine beforeLift ?_
    intro r _
    cases r with
    | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)
    | Ok _ =>
      refine before (other ?_) ?_
      · reads_within
      intro imp
      cases imp with
      | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)
      | Ok _ => exact submissions (failedOpen _ _ _ failed)

theorem import_requests (s : parse.Input) (m : Module) (bytes : Slice U8)
    (hash : Aeneas.Std.Array U8 32#usize) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact s m bytes hash) := by
  cases failed : s.transaction_failed with
  | false =>
    exact submissions (Jobs.Body.Kernel.parse.artifact.io.Input.import_module_artifact _ s (h failed) m bytes hash)
  | true =>
    rw [Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
      Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L048_0.eq_body]
    iterate 2
      refine beforeLift ?_
      intro _ _
    refine Body.RelOK.dite (fun _ => Body.RelOK.lift (fun _ _ => trivial)) ?_
    intro _
    refine before (other ?_) ?_
    · reads_within
    intro imp
    cases imp with
    | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)
    | Ok _ =>
      refine beforeLift ?_
      intro _ _
      refine beforeLift ?_
      rintro ⟨r, reader⟩ _
      cases r with
      | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)
      | Ok _ =>
        refine Body.RelOK.bind (failedOpen _ _ _ failed) ?_
        rintro ⟨out, st⟩ refusedOpen
        cases out with
        | Ok _ => exact (refusedOpen _ rfl).elim
        | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)

private theorem failedArtifactCommit (s : parse.Input) (cp : parse.transaction.Checkpoint)
    (failed : s.transaction_failed = true) :
    Body.RelOK OrdinaryRequest (fun _ _ _ => True) refused
      (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s cp) := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body]
  refine Body.RelOK.bind (failedCommit s cp failed) ?_
  rintro ⟨r, st⟩ no
  cases r with
  | Ok _ => exact (no _ rfl).elim
  | Err _ =>
    refine before (other ?_) ?_
    · reads_within
    rintro ⟨r, st⟩
    refine Body.RelOK.lift ?_
    intro v hv
    cases r <;> cases Result.ok_injective hv <;> exact fun _ h => nomatch h

theorem commit_requests (s : parse.Input) (cp : ModuleCheckpoint) (m : Module)
    (prov : manifest.Provenance) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact s cp m prov) := by
  cases failed : s.transaction_failed with
  | false =>
    exact submissions (Jobs.Body.Kernel.parse.artifact.io.Input.commit_module_artifact _ s (h failed) cp m prov)
  | true =>
    rw [Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact.eq_body]
    refine beforeLift ?_
    intro r _
    cases r with
    | Err _ => exact Body.RelOK.lift (fun _ _ => trivial)
    | Ok _ =>
      dsimp only
      rw [Twin.Body.Kernel.parse.artifact.Input.commit_hashed_artifact.i39615072.LeapRefinement.Host.Twin.Bodies.L048_0.eq_body]
      refine beforeLift ?_
      intro owns _
      cases owns with
      | Err _ => dsimp only; apply other; reads_within
      | Ok _ =>
        refine beforeLift ?_
        intro _ _
        refine Body.RelOK.dite ?_ ?_
        · intro _; apply other; reads_within
        intro _
        refine before (other ?_) ?_
        · reads_within
        intro imports
        cases imports with
        | Err _ => dsimp only; apply other; reads_within
        | Ok _ =>
          refine beforeLift ?_
          intro _ _
          refine Body.RelOK.bind (failedArtifactCommit _ _ failed) ?_
          rintro ⟨out, st⟩ no
          cases out with
          | Ok _ => exact (no _ rfl).elim
          | Err _ => dsimp only; apply other; reads_within

private theorem checkpoint (s : parse.Input) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.transaction.Input.checkpoint s) := by
  rw [Twin.Body.Kernel.parse.transaction.Input.checkpoint.eq_body]
  refine before (flush_requests _ h) ?_
  intro _
  apply other
  reads_within

private theorem query (s : parse.Input) (params : alloc.vec.Vec U32)
    (query : parse.query.Query) (n : Usize) (h : OrdinaryQueue s) :
    OrdinaryRequests (Twin.Body.Kernel.parse.query.Input.query' s params query n) := by
  rw [Twin.Body.Kernel.parse.query.Input.query'.eq_body]
  refine beforeLift ?_
  intro it _
  rw [Twin.Body.Kernel.parse.query.Input.query_loop0.eq_body]
  refine Body.RelOK.block (InOK := fun _ p => OrdinaryQueue p.2.1)
    (OutOK := fun _ _ => True) ?_ _ _ h
  rintro _ ⟨iter, input, ps, q, depth⟩ jobs
  dsimp only
  refine MBody.RelOK.bind (MBody.RelOK.lift (Q := fun _ => True) (fun _ _ => trivial)) ?_
  rintro ⟨opt, next⟩ _
  cases opt with
  | some _ =>
    refine MBody.RelOK.bind (MBody.RelOK.lift (Q := fun _ => True) (fun _ _ => trivial)) ?_
    intro r _
    cases r with
    | Ok _ => exact MBody.RelOK.call jobs
    | Err _ => exact MBody.RelOK.lift (fun _ _ => trivial)
  | none =>
    dsimp only
    refine MBody.RelOK.bind (Q₁ := fun _ => True) ?_ ?_
    · cases q <;> dsimp only
      · exact MBody.RelOK.lift (fun _ _ => trivial)
      · exact MBody.RelOK.lift (fun _ _ => trivial)
      refine MBody.RelOK.bind (MBody.RelOK.ofBody (other ?_)) ?_
      · reads_within
      intro r _
      cases r with
      | Err _ => exact MBody.RelOK.lift (fun _ _ => trivial)
      | Ok _ =>
        refine MBody.RelOK.bind (MBody.RelOK.ofBody (other ?_)) ?_
        · reads_within
        exact fun _ _ => MBody.RelOK.lift (fun _ _ => trivial)
    intro branch _
    refine MBody.RelOK.bind (Q₁ := fun _ => True) ?_ ?_
    · cases branch with
      | inr _ => exact MBody.RelOK.lift (fun _ _ => trivial)
      | inl _ =>
        refine MBody.RelOK.bind (MBody.RelOK.ofBody (other ?_)) ?_
        · reads_within
        exact fun _ _ => MBody.RelOK.lift (fun _ _ => trivial)
    intro path _
    cases path with
    | inr _ => exact MBody.RelOK.lift (fun _ _ => trivial)
    | inl val =>
      refine MBody.RelOK.bind (MBody.RelOK.ofBody (flush_requests _ jobs)) ?_
      intro out _
      cases out.1 with
      | Err _ => exact MBody.RelOK.lift (fun _ _ => trivial)
      | Ok _ =>
        dsimp only
        repeat' first
          | exact MBody.RelOK.lift (fun _ _ => trivial)
          | (refine MBody.RelOK.ofBody (other ?_); reads_within)
          | refine MBody.RelOK.bind (Q₁ := fun _ => True) ?_ (fun _ _ => ?_)
          | refine MBody.RelOK.dite (fun _ => ?_) (fun _ => ?_)
          | refine MBody.RelOK.sum_casesOn (Q₁ := fun _ => True) (Q₂ := fun _ => True)
              (by simp [SumOK]; split <;> trivial) (fun _ _ => ?_) (fun _ _ => ?_)
          | refine MBody.RelOK.coreResult_casesOn (Q₁ := fun _ => True) (Q₂ := fun _ => True)
              (by unfold CoreResultOK; split <;> trivial) (fun _ _ => ?_) (fun _ _ => ?_)
          | cases val <;> dsimp only

open Leap.EndStatement

/-- Only calls that can flush the queue require a bound on the receiver's jobs. -/
def ordinaryArgs : (c : Call) → SessionArgs c → Prop
  | .flush .., s => OrdinaryQueue s
  | .checkpoint .., s => OrdinaryQueue s
  | .commitCheckpoint .., p => OrdinaryQueue p.1
  | .whnfUnder .., p => OrdinaryQueue p.val
  | .inferUnder .., p => OrdinaryQueue p.val
  | .defEqUnder .., p => OrdinaryQueue p.val
  | _, _ => True

theorem ordinaryArgs_of_state {st : HostState} {c : Call} {a : SessionArgs c}
    (hs : ∀ i input, st.inputs i = some input → OrdinaryQueue input)
    (hat : sessionArgsAt st c = some a) : ordinaryArgs c a := by
  cases c with
  | whnfUnder iid _ _ _ | inferUnder iid _ _ _ | defEqUnder iid _ _ _ _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs iid x hx
    · cases hsub
  | commitCheckpoint iid _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, _, _, hpair⟩ := hat
    cases Option.some.inj hpair
    exact hs iid x hx
  | flush iid | checkpoint iid => exact hs iid a hat
  | _ => exact trivial

theorem session_requests (c : Call) (args : SessionArgs c) (h : ordinaryArgs c args) :
    OrdinaryRequests (coarseEntry c args).body := by
  cases c with
  | flush _ => exact flush_requests args h
  | checkpoint _ => exact checkpoint args h
  | commitCheckpoint _ _ => exact commit args.1 args.2 h
  | whnfUnder =>
    dsimp only [coarseEntry]
    rw [Twin.Body.Kernel.parse.query.Input.whnf_under.eq_body]
    exact before (query _ _ _ _ h) (fun _ => Body.RelOK.lift (fun _ _ => trivial))
  | inferUnder =>
    dsimp only [coarseEntry]
    rw [Twin.Body.Kernel.parse.query.Input.infer_under.eq_body]
    exact before (query _ _ _ _ h) (fun _ => Body.RelOK.lift (fun _ _ => trivial))
  | defEqUnder =>
    dsimp only [coarseEntry]
    rw [Twin.Body.Kernel.parse.query.Input.is_def_eq_under.eq_body]
    exact before (query _ _ _ _ h) (fun _ => Body.RelOK.lift (fun _ _ => trivial))
  | inspect _ op => cases op <;> dsimp only [coarseEntry] <;> apply other <;> reads_within
  | viewOp _ op => cases op <;> dsimp only [coarseEntry] <;> apply other <;> reads_within
  | _ => dsimp only [coarseEntry]; apply other; reads_within

/-- An operation in progress already has its caller's argument bound. -/
theorem OrdinaryRequests.inOp {α : Type} {b : Body pureSignature α}
    {k : PureSite} {a : PureSite.Arg k} {res : PureSite.Reply k → b.Frame}
    {q mid : Cursor Generated.signature} {g : (Twin.fineOp k a).Frame}
    (safe : OrdinaryRequests b)
    (path : StepsTo (b.expand Twin.fineOp).step (.caller b.entry) q (.inOp k a res g) mid) :
    OrdinaryRequest k a := by
  have reached := Body.Reaches.expand_inv (StepsTo.reaches path .entry)
  obtain ⟨⟨f, pref, read⟩, _⟩ := reached
  refine safe.1 f k a res ?_ read
  clear read
  induction pref with
  | entry => exact .entry
  | reduce _ hn ih => exact .reduce ih hn
  | read _ _ hn ih => exact .read ih hn trivial

end Leap.Host.PagesRel
