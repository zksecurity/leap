module

public import LeapRefinement.Host.SessionProgram
public import LeapRefinement.Host.SiteCode
public import LeapRefinement.Host.WorkerProgram
public import LeapRefinement.Host.Concurrent
public import LeapRefinement.Host.Twin.CoarseEntry
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.Generated.Reads
public import LeapRefinement.Host.Generated.Reads.Sites
public import LeapRefinement.Host.Generated.Reads.TwinLower
public import LeapRefinement.Host.Twin.Reads
public import LeapRefinement.Host.Twin.Reads.Sites
public import LeapRefinement.Host.ReadsWithin
meta import LeapRefinement.Host.ReadsCores

/-!
# Entry-level read-site certificates

Corollaries of the generated per-core read-site tables (`Host/Generated/Reads`, `Host/Twin/Reads`) over every entry
body, thread body, site-closure body, and cut-key interpretation a single-process session run can enter:
* `pagesGet` (`noSuperAlloc`): no session entry, worker thread, or site entry reads `.onceLockNew _ .super`.
* `nextCheckpoint` (`noAtomicUpdate`): only `Call.checkpoint` among session entries, only `Twin.fineOp .nextCheckpoint`
  among cut keys, no worker thread, and no site entry other than `.atomicUpdate` itself reads `.atomicUpdate`.
* Worker pool exclusions: handle mutex/result-sender-clone exclusions across all entries; `.send .result` exclusions on
  session entries, site entries, `Work.run`, and `Pool.impl.idle` (there is no `threadEntry_noSendResult` because the
  worker thread's outer loop is what sends results back to callers); and pool-creation / `.send .task` exclusions on
  worker threads and site entries.
* Coarse (`Twin`) site bounds: explicit `PureSite → Bool` predicates bounding `coarseEntry`, `Twin.Body.Kernel.parse.Work.run`,
  and the three `pureCatchRun` bodies (`PureSource.workerRunCursor`, `PureSource.workerRunShared`,
  `Kernel.parse.recheck_run`).
-/

@[expose] public section

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence Leap.Statement

namespace Leap.EndStatement

/-! ### `pagesGet` (`onceLockNew _ .super` exclusions on `Generated`) -/

/-- No session entry body reads `.onceLockNew k .super`. -/
theorem sessionEntry_noSuperAlloc (c : Call) (args : SessionArgs c) :
    (sessionEntryCode c args).body.ReadsWithin (fun (s : Generated.Site) => ∀ k, s ≠ .onceLockNew k .super) := by
  cases c with
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

/-- No worker-thread body reads `.onceLockNew k .super`. -/
theorem threadEntry_noSuperAlloc (start : ThreadStart) :
    (threadEntryCode (A := sessionABI) start).body.ReadsWithin
      (fun (s : Generated.Site) => ∀ k, s ≠ .onceLockNew k .super) := by
  reads_within

/-- No site entry body reads `.onceLockNew k' .super` (no site exclusion is needed because
`siteEntryCode (.onceLockNew k l) a` is `primitiveEntryCode`, which reads nothing). -/
theorem siteEntry_noSuperAlloc (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := sessionABI) k a).body.ReadsWithin
      (fun (s : Generated.Site) => ∀ k', s ≠ .onceLockNew k' .super) := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

/-- The pinned `Staged::drop` body reads only `.removeFile`. -/
theorem stagedDropEntry_readsWithin {A : ABI} (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := A) path).body.ReadsWithin (fun (s : Generated.Site) => s = .removeFile) := by
  reads_within

/-- `Staged::drop` reads no super `OnceLock` allocation. -/
theorem stagedDropEntry_noSuperAlloc (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin
      (fun (s : Generated.Site) => ∀ k', s ≠ .onceLockNew k' .super) :=
  (stagedDropEntry_readsWithin path).mono fun _ h k' => by subst h; simp

/-- `Staged::drop` reads no `.atomicUpdate`. -/
theorem stagedDropEntry_noAtomicUpdate (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) :=
  (stagedDropEntry_readsWithin path).mono fun _ h => by subst h; simp

/-- `Staged::drop` reads no handle mutex lock/unlock and no result-sender clone. -/
theorem stagedDropEntry_noHandleOrResultClone (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .mutexLock .handle ∧ s ≠ .mutexUnlock .handle ∧ s ≠ .senderClone .result) :=
  (stagedDropEntry_readsWithin path).mono fun _ h => by subst h; simp

/-- `Staged::drop` reads no pool creation or `.send .task`. -/
theorem stagedDropEntry_noPoolCreateOrSendTask (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .channelNew .task ∧ s ≠ .channelNew .result ∧ s ≠ .send .task) :=
  (stagedDropEntry_readsWithin path).mono fun _ h => by subst h; simp

/-- `Staged::drop` reads no `.send .result`. -/
theorem stagedDropEntry_noSendResult (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) :=
  (stagedDropEntry_readsWithin path).mono fun _ h => by subst h; simp

/-! ### `nextCheckpoint` (`atomicUpdate` exclusions on `Generated`) -/

/-- No session entry body other than `Call.checkpoint` reads `.atomicUpdate`. -/
theorem sessionEntry_noAtomicUpdate (c : Call) (args : SessionArgs c) (hc : ∀ iid, c ≠ .checkpoint iid) :
    (sessionEntryCode c args).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  cases c with
  | checkpoint iid => exact absurd rfl (hc iid)
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

/-- No session entry without exclusive receiver access reads `.atomicUpdate`. -/
theorem sessionEntry_noAtomicUpdate_of_nonExclusive (c : Call) (args : SessionArgs c)
    (hc : ∀ iid, receiverAccess c ≠ .exclusive iid) :
    (sessionEntryCode c args).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) :=
  sessionEntry_noAtomicUpdate c args fun iid h => hc iid (h ▸ rfl)

/-- No worker-thread body reads `.atomicUpdate`. -/
theorem threadEntry_noAtomicUpdate (start : ThreadStart) :
    (threadEntryCode (A := sessionABI) start).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  reads_within

/-- No site entry body other than `.atomicUpdate` reads `.atomicUpdate` (`siteEntryCode .atomicUpdate a` is
`drawEntryCode a`, which reads its own `.atomicUpdate` draw). -/
theorem siteEntry_noAtomicUpdate (k : Generated.Site) (a : Generated.Arg k) (hk : k ≠ .atomicUpdate) :
    (siteEntryCode (A := sessionABI) k a).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  cases k with
  | atomicUpdate => exact absurd rfl hk
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

/-- Every cut-key fine interpretation other than `.nextCheckpoint` reads no `.atomicUpdate`. -/
theorem fineOp_noAtomicUpdate (key : PureSite) (arg : PureSite.Arg key) (hk : key ≠ .nextCheckpoint) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate) := by
  cases key with
  | nextCheckpoint => exact absurd rfl hk
  | vecCapacity k => cases k <;> reads_within
  | mapCapacity k => cases k <;> reads_within
  | catchWorker k => cases k <;> reads_within
  | arcGetMut k => cases k <;> reads_within
  | arcStrongCount k => cases k <;> reads_within
  | pagesNew k => cases k <;> reads_within
  | pagesGet k => cases k <;> reads_within
  | pagesTrim k => cases k <;> reads_within
  | pagesShare k => cases k <;> reads_within
  | pagesRenewed k => cases k <;> reads_within
  | pagesBytes k => cases k <;> reads_within
  | pagesIsShared k => cases k <;> reads_within
  | _ => reads_within

/-! ### Worker-pool exclusions on `Generated` -/

/-- No session entry body reads `.mutexLock .handle`, `.mutexUnlock .handle`, or `.senderClone .result`. -/
theorem sessionEntry_noHandleOrResultClone (c : Call) (args : SessionArgs c) :
    (sessionEntryCode c args).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .mutexLock .handle ∧ s ≠ .mutexUnlock .handle ∧ s ≠ .senderClone .result) := by
  cases c with
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

/-- No worker-thread body reads `.mutexLock .handle`, `.mutexUnlock .handle`, or `.senderClone .result`. -/
theorem threadEntry_noHandleOrResultClone (start : ThreadStart) :
    (threadEntryCode (A := sessionABI) start).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .mutexLock .handle ∧ s ≠ .mutexUnlock .handle ∧ s ≠ .senderClone .result) := by
  reads_within

/-- No site entry body reads `.mutexLock .handle`, `.mutexUnlock .handle`, or `.senderClone .result`. -/
theorem siteEntry_noHandleOrResultClone (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := sessionABI) k a).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .mutexLock .handle ∧ s ≠ .mutexUnlock .handle ∧ s ≠ .senderClone .result) := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

/-- No session entry body reads `.send .result`. -/
theorem sessionEntry_noSendResult (c : Call) (args : SessionArgs c) :
    (sessionEntryCode c args).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  cases c with
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

/-- No site entry body reads `.send .result`. -/
theorem siteEntry_noSendResult (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := sessionABI) k a).body.ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

/-- The worker task body `Leap.Host.Generated.Body.Kernel.parse.Work.run` reads no `.send .result` (leaving the outer
worker loop's own result send as the sole `.send .result`). -/
theorem workRun_noSendResult (w : parse.Work) :
    (Leap.Host.Generated.Body.Kernel.parse.Work.run w).ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  reads_within

/-- The pool re-parking body `Leap.Host.Generated.Body.Kernel.parse.checkers.Pool.impl.idle` reads no `.send .result`
(leaving the outer worker loop's own result send as the sole `.send .result`). -/
theorem poolIdle_noSendResult (self : parse.checkers.Pool) (thread : parse.checkers.Thread) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.Pool.impl.idle self thread).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .send .result) := by
  reads_within

/-- No worker-thread body reads `.channelNew .result`, `.mutexNew .handle`, or `.send .task`. -/
theorem threadEntry_noPoolCreateOrSendTask (start : ThreadStart) :
    (threadEntryCode (A := sessionABI) start).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .channelNew .result ∧ s ≠ .mutexNew .handle ∧ s ≠ .send .task) := by
  reads_within

/-- No site entry body reads `.channelNew .result`, `.mutexNew .handle`, or `.send .task`. -/
theorem siteEntry_noPoolCreateOrSendTask (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := sessionABI) k a).body.ReadsWithin
      (fun (s : Generated.Site) => s ≠ .channelNew .result ∧ s ≠ .mutexNew .handle ∧ s ≠ .send .task) := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

/-! ### Coarse-site bounds on `Twin` (`pureSignature`) -/

/-- Coarse keys a single-process session entry (`coarseEntry`) can read: the stateless keys (`keepsReplyState = true`)
together with `.nextCheckpoint`, `.checkersRun`, `.handleWait`, `.catchWorker _`, and `.pagesGet _`. Excludes the file
keys, `.arcStrongCount _`, and `.arcPtrEqImage`. -/
def sessionCoarseSite : PureSite → Bool
  | .verifierAcquire | .verifierExchange | .verifierFinish
  | .vecCapacity _ | .mapCapacity _ | .storeSize | .claimRange | .claimQueueNew | .bufNew | .mappedAligned
  | .arcGetMut _ | .pagesNew _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _
  | .limitsDeclaring | .cancelNever | .cancelPoll
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _ | .pagesGet _ => true
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush | .bufIntoInner
  | .fileSyncAll | .fsRename | .fsRemoveFile | .stagingLockNew | .stagingLock | .stagingUnlock
  | .arcStrongCount _ | .arcPtrEqImage | .idleMutexNew => false

/-- Exact coarse keys `Twin.Body.Kernel.parse.Work.run` can read: the two worker `catchWorker` arms plus the
level-interner `arcGetMut` and `Univ`/`PairUnivU32` `pagesGet` used by `worker_entry` outside the catch. -/
def workRunCoarseSite : PureSite → Bool
  | .arcGetMut .levelInterner | .catchWorker .workerCursor | .catchWorker .workerShared
  | .pagesGet .PairUnivU32 | .pagesGet .Univ => true
  | .arcGetMut _ | .catchWorker .recheck | .pagesGet _
  | .verifierAcquire | .verifierExchange | .verifierFinish
  | .vecCapacity _ | .mapCapacity _ | .storeSize | .claimRange | .claimQueueNew | .bufNew | .mappedAligned
  | .pagesNew _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _
  | .limitsDeclaring | .cancelNever | .cancelPoll
  | .nextCheckpoint | .checkersRun | .handleWait
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush | .bufIntoInner
  | .fileSyncAll | .fsRename | .fsRemoveFile | .stagingLockNew | .stagingLock | .stagingUnlock
  | .arcStrongCount _ | .arcPtrEqImage | .idleMutexNew => false

/-- Coarse keys a `pureCatchRun` body can read: the stateless keys (`keepsReplyState = true`) together with `.pagesGet _`. -/
def catchCoarseSite : PureSite → Bool
  | .verifierAcquire | .verifierExchange | .verifierFinish
  | .vecCapacity _ | .mapCapacity _ | .storeSize | .claimRange | .claimQueueNew | .bufNew | .mappedAligned
  | .arcGetMut _ | .pagesNew _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _
  | .limitsDeclaring | .cancelNever | .cancelPoll | .pagesGet _ => true
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush | .bufIntoInner
  | .fileSyncAll | .fsRename | .fsRemoveFile | .stagingLockNew | .stagingLock | .stagingUnlock
  | .arcStrongCount _ | .arcPtrEqImage | .idleMutexNew => false

/-- Every coarse session entry reads only `sessionCoarseSite` keys. -/
theorem coarseEntry_sessionSites (c : Call) (args : SessionArgs c) :
    (coarseEntry c args).body.ReadsWithin (fun s => sessionCoarseSite s = true) := by
  cases c with
  | inspect _ op => cases op <;> reads_within
  | viewOp _ op => cases op <;> reads_within
  | _ => reads_within

/-- `Twin.Body.Kernel.parse.Work.run` reads only `workRunCoarseSite` keys. -/
theorem twinWorkRun_sites (w : parse.Work) :
    (Leap.Host.Twin.Body.Kernel.parse.Work.run w).ReadsWithin (fun s => workRunCoarseSite s = true) := by
  reads_within

/-- The `pureCatchRun .workerCursor` body (`PureSource.workerRunCursor`) reads only `catchCoarseSite` keys. -/
theorem twinCatchCursor_sites (s : parse.WorkerState parse.Cursor) (o : parse.Progress) :
    (Leap.Host.Twin.Body.PureSource.workerRunCursor s o).ReadsWithin (fun k => catchCoarseSite k = true) := by
  reads_within

/-- The `pureCatchRun .workerShared` body (`PureSource.workerRunShared`) reads only `catchCoarseSite` keys. -/
theorem twinCatchShared_sites (s : parse.WorkerState parse.Shared) (o : parse.Progress) :
    (Leap.Host.Twin.Body.PureSource.workerRunShared s o).ReadsWithin (fun k => catchCoarseSite k = true) := by
  reads_within

/-- The `pureCatchRun .recheck` body (`Kernel.parse.recheck_run`) reads only `catchCoarseSite` keys. -/
theorem twinCatchRecheck_sites (s : parse.RecheckState) (o : parse.Progress) :
    (Leap.Host.Twin.Body.Kernel.parse.recheck_run s o).ReadsWithin (fun k => catchCoarseSite k = true) := by
  reads_within

end Leap.EndStatement
