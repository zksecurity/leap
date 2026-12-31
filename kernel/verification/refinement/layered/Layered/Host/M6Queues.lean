import LeapRefinement.Host.ReadsCores
import Layered.Host.M6Refinement
import LeapRefinement.Host.UncertifiedEntry

/-! Link the return-order projection of a process to its live input tables, including
open calls, failures and intervening drops. -/

namespace Layered.Host.M6Refinement
open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence Leap.Host.PagesRel
open Leap.Statement.MultiProcess

def Queues (st : HostState) : Prop :=
  ∀ i input, st.inputs i = some input → OrdinaryQueue input

private theorem updateQueues {s t : HostState} {j k : Leap.Statement.InputId} {x : parse.Input}
    (prior : Queues s) (projected : Queues (t.updateInput j x)) : Queues (s.updateInput k x) := by
  intro i v hv
  change setFn s.inputs k (some x) i = some v at hv
  unfold setFn at hv
  split at hv
  · cases hv
    exact projected j x (by simp [HostState.updateInput, setFn])
  · exact prior i v hv

private theorem dropQueues {s : HostState} {k} (prior : Queues s) : Queues (s.dropInput k) := by
  intro i v hv
  change setFn s.inputs k none i = some v at hv
  unfold setFn at hv
  split at hv
  · cases hv
  · exact prior i v hv

private theorem allocQueues {s t : HostState} {x : parse.Input}
    (prior : Queues s) (projected : Queues (t.allocInput x)) : Queues (s.allocInput x) :=
  updateQueues (j := t.nextInputId) (k := s.nextInputId) (t := t) (x := x) prior projected

private theorem sessionQueues {s t u v : HostState} {c : Leap.Statement.Call}
    {a : Leap.EndStatement.SessionArgs c} {r : Leap.Statement.CallReturn c}
    {x : Leap.EndStatement.SessionWriteback c a r}
    (prior : Queues s) (projected : Queues v)
    (shadow : sessionLeaveState t c a r x = some v)
    (actual : sessionLeaveState s c a r x = some u) : Queues u := by
  cases c with
  | newInput =>
    dsimp only [sessionLeaveState] at shadow actual
    split at shadow <;> try contradiction
    split at actual <;> try contradiction
    cases Option.some.inj actual; cases Option.some.inj shadow
    exact allocQueues prior projected
  | inspect => cases Option.some.inj actual; exact prior
  | checkpoint i =>
    obtain ⟨inp, raw⟩ := x
    cases r <;> cases raw <;> dsimp only [sessionLeaveState] at actual shadow <;> try contradiction
    all_goals
      split at shadow <;> try contradiction
      split at actual <;> try contradiction
      cases Option.some.inj actual; cases Option.some.inj shadow
      exact updateQueues (j := i) (k := i) (t := t) (x := inp) prior projected
  | rollbackCheckpoint i _ =>
    cases Option.some.inj actual; cases Option.some.inj shadow
    exact updateQueues (j := i) (k := i) (t := t) (x := x) prior projected
  | _ =>
    cases Option.some.inj actual; cases Option.some.inj shadow
    exact updateQueues prior projected

private theorem loadQueues {s t u v : HostState} {r x}
    (prior : Queues s) (projected : Queues v)
    (shadow : loadLeaveState t r x = some v)
    (actual : loadLeaveState s r x = some u) : Queues u := by
  cases r <;> cases x <;> dsimp only [loadLeaveState] at actual shadow <;> try contradiction
  all_goals
    split at shadow <;> try contradiction
    split at actual <;> try contradiction
    cases Option.some.inj actual; cases Option.some.inj shadow
    first | exact prior | exact allocQueues prior projected

/-- A return writes back the same receiver in the projected event and in the replay.
Other handles may have been dropped in the meantime. -/
private theorem leaveQueues {s t u v : HostState} {c : Call} {a : Args c} {r : CallReturn c}
    {x : Writeback c a r} (prior : Queues s) (projected : Queues v)
    (shadow : leaveState t c a r x = some v)
    (actual : leaveState s c a r x = some u) : Queues u := by
  cases c with
  | session sc => exact sessionQueues prior projected shadow actual
  | loadBootstrapMapped | loadBootstrapMappedRoot => exact loadQueues prior projected shadow actual
  | newRoot | thaw | checkerPool | cloneCheckers =>
    dsimp only [leaveState] at shadow actual
    split at shadow <;> try contradiction
    split at actual <;> try contradiction
    cases Option.some.inj actual; cases Option.some.inj shadow
    first | exact prior | exact allocQueues prior projected
  | writeBootstrap =>
    cases r <;> cases x <;> dsimp only [leaveState] at actual <;> try contradiction
    all_goals try split at actual <;> try contradiction
    all_goals cases Option.some.inj actual; exact prior
  | freeze i =>
    cases r <;> cases x <;> dsimp only [leaveState] at actual shadow <;> try contradiction
    all_goals
      split at shadow <;> try contradiction
      split at actual <;> try contradiction
      cases Option.some.inj actual; cases Option.some.inj shadow
      first | exact dropQueues (k := i) prior | exact updateQueues prior projected
  | beginModuleArtifact i _ | commitModuleArtifact i _ _ _ | importModuleArtifact i _ _ _ =>
    obtain ⟨inp, raw⟩ := x
    cases r <;> cases raw <;> dsimp only [leaveState] at actual shadow <;> try contradiction
    all_goals
      split at shadow <;> try contradiction
      split at actual <;> try contradiction
      cases Option.some.inj actual; cases Option.some.inj shadow
      exact updateQueues (j := i) (k := i) (t := t) (x := inp) prior projected
  | rollbackModuleArtifact i _ | bindCheckers i _ =>
    cases Option.some.inj actual; cases Option.some.inj shadow
    exact updateQueues (j := i) (k := i) (t := t) (x := x) prior projected
  | _ =>
    cases Option.some.inj actual; cases Option.some.inj shadow
    exact updateQueues prior projected

private theorem leave_at {σ : ConcurrentRuntime} {k : Nat}
    {pre post : List (Label abi σ.p)} {l : Label abi σ.p}
    (splitLog : σ.log = pre ++ l :: post)
    (leave : isLeaveM6 (some l) = true) (count : (projectLeaveReturns pre).length = k) :
    σ.log[m6LeavePos σ k]? = some l := by
  rw [m6LeavePos_of_split σ splitLog leave count, splitLog, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem projected_return {b : Leap.Statement.BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEvent} {σ : ConcurrentRuntime} (run : ExecToConcurrent b relied pref σ)
    (qs : ∀ t, t ≤ pref.length → Queues (endState (pref.take t)))
    {owner : Activation σ.p} {c : Call} {a : Args c} {r : CallReturn c} {x : Writeback c a r}
    (mem : ⟨owner, .leaveABI c a r x⟩ ∈ σ.log) :
    ∃ t v, leaveState t c a r x = some v ∧ Queues v := by
  obtain ⟨pre, post, splitLog⟩ := List.append_of_mem mem
  let k := (projectLeaveReturns pre).length
  have hk : k < pref.length := by
    have length := congrArg List.length run.2.1
    rw [List.length_map, splitLog, projectLeaveReturnsM6_append, List.length_append] at length
    have pos : 0 < (projectLeaveReturns (⟨owner, .leaveABI c a r x⟩ :: post)).length := by
      simp [projectLeaveReturns]
    unfold k
    omega
  have original := leave_at (σ := σ) (k := k) splitLog rfl rfl
  have after := qs (k+1) hk
  rw [endStateM6_take_succ hk] at after
  have h := run.2.2 k hk
  dsimp only at h
  generalize pref[k] = ev at after h
  obtain ⟨_, act, left, inner, right, args, out, eq, count, frame, _⟩ := h
  rw [← List.cons_append, ← List.append_assoc] at eq
  have ret := leave_at (σ := σ) eq rfl count
  have same := congrArg Label.observation (Option.some.inj (original.symm.trans ret))
  dsimp only at same
  cases same
  exact ⟨_, _, frame.2, after⟩

theorem replay_queues {b : Leap.Statement.BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEvent} {σ : ConcurrentRuntime} (run : ExecToConcurrent b relied pref σ)
    (qs : ∀ t, t ≤ pref.length → Queues (endState (pref.take t))) :
    ∀ j, j ≤ σ.log.length → Queues (m6States σ j).public := by
  intro j hj
  induction j with
  | zero =>
    rw [m6States_zero, σ.start.public]
    exact fun _ _ h => nomatch h
  | succ i ih =>
    have lt : i < σ.log.length := hj
    have prior := ih lt.le
    have step := (m6States_step σ lt).publicEffect
    have mem : σ.log[i] ∈ σ.log := List.getElem_mem lt
    unfold PublicStep at step
    generalize σ.log[i] = l at mem step
    obtain ⟨owner, obs⟩ := l
    cases obs with
    | leaveABI c a ret out =>
      obtain ⟨_, _, shadow, projected⟩ := projected_return run qs mem
      exact leaveQueues prior projected shadow step
    | enterABI c a =>
      obtain ⟨_, _, he⟩ := step
      simp only [publicOps] at he
      split at he
      · rw [← Option.some.inj he]; exact prior
      · cases he
    | dropPublic d =>
      cases d <;> dsimp only [publicOps] at step
      all_goals try split at step <;> try contradiction
      all_goals rw [← Option.some.inj step]
      all_goals first | exact prior | exact dropQueues prior
    | _ => rw [step]; exact prior

/-- A submission is bounded from the actual receiver at entry, even for an
artifact call with several internal checkpoints. -/
private theorem receiver_requests {st : HostState} (qs : Queues st) (c : Call) (args : Args c)
    (hat : argsAt st c args) : OrdinaryRequests (m6CoarseBody c args) := by
  cases c with
  | session sc =>
    let session := { Leap.Statement.HostState.empty with inputs := st.inputs, tokens := st.tokens }
    apply session_requests
    apply ordinaryArgs_of_state (st := session) qs
    cases sc <;> exact hat
  | beginModuleArtifact i _ => exact begin_requests _ _ (qs i _ hat)
  | commitModuleArtifact i _ _ _ => exact commit_requests _ _ _ _ (qs i _ hat.1)
  | importModuleArtifact i _ _ _ => exact import_requests _ _ _ _ (qs i _ hat)
  | _ => dsimp only [m6CoarseBody]; apply Jobs.of_readsWithin; reads_within

private theorem entered_requests (σ : ConcurrentRuntime)
    {i : Nat} (hi : i < σ.log.length) (qs : Queues (m6States σ i).public)
    {act c args} (label : σ.log[i]? = some ⟨act, .enterABI c args⟩) :
    OrdinaryRequests (m6CoarseBody c args) := by
  have step := (m6States_step σ hi).publicEffect
  rw [Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans label)] at step
  obtain ⟨_, _, he⟩ := step
  simp only [publicOps] at he
  split at he
  · exact receiver_requests qs c args (by assumption)
  · cases he

open Leap.Statement (CatchKind)
open Leap.EndStatement (catchRequest catchFineBody catchEntry ordinaryDispatch_of_jobs)

private theorem worker_bound (σ : ConcurrentRuntime)
    (queues : ∀ i, i ≤ σ.log.length → Queues (m6States σ i).public)
    {j : Nat} (hj : j < σ.log.length) {owner : Activation σ.p} {start : ThreadStart}
    {t : ResourceId σ.p .invocation} {site : Generated.Site} {arg : Generated.Arg site}
    (label : σ.log[j] = ⟨owner, .beginSite t site arg⟩)
    (parent : ((m6States σ j).activations.stack owner.lane).head?.map Saved.entry = some (.thread start))
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest t.serial kind a = .enter t.serial site arg) :
    (catchFineBody kind a).ReadsWithin OutsideTransport := by
  obtain ⟨w, i, hi, act, tx, _, _, bound, c, args, anc, f, pos, _, rx, tk, checks, res,
      u, drops, live, _, path⟩ :=
    m6_thread_catch_dispatch σ hj label parent kind a req
  obtain ⟨e, he, root⟩ := entry_origin (log := σ.log) (fun n => (m6States σ n).activations)
    (by rw [m6States_zero, σ.start.act]) (fun n hn => (m6States_step σ hn).stack) hi.le
    (e := (act, .abi c args)) (lane := act.lane) (List.mem_map.mpr ⟨_, live, rfl⟩)
  have lt := he.trans hi
  have safe := entered_requests σ lt (queues e lt.le)
    ((List.getElem?_eq_getElem lt).trans (congrArg some (opened_abi root)))
  exact bound (ordinaryDispatch_of_jobs (work_catch_from w) (OrdinaryRequests.inOp safe path))

theorem process_worker_prefix {b : Leap.Statement.BuildIdentity} {relied : Nat → Prop}
    {pref : List CallEvent} {σ : ConcurrentRuntime} (run : ExecToConcurrent b relied pref σ)
    (qs : ∀ t, t ≤ pref.length → Queues (endState (pref.take t)))
    {j : Nat} (hj : j ≤ σ.log.length) {lane : ResourceId σ.p .lane} {saved : Saved σ.code σ.p}
    (live : saved ∈ (m6States σ j).activations.stack lane)
    (kind : CatchKind) (a : kind.Arg) (atCatch : saved.entry = catchEntry kind a) :
    ∀ ticket site arg, .enter ticket site arg ∈ bindEvents saved.activation (σ.log.take j) →
      OutsideTransport site := by
  have queues := replay_queues run qs
  refine PageCacheReplies.live_catch_bound (log := σ.log) (fun n => (m6States σ n).activations)
    (by rw [m6States_zero, σ.start.act]) (fun n hn => (m6States_step σ hn).stack)
    σ.pinned (m6History σ) ?_ ?_ hj live kind a atCatch
  · intro i hi who c x enter
    exact ⟨_, m6Entry_sameHistories c x, entered_requests σ hi (queues i hi.le) enter⟩
  · intro i hi who t k x start label parent
    exact worker_bound σ queues hi label parent

end Layered.Host.M6Refinement
