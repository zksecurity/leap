import Layered.Stateful.DagSim
import LeapRefinement.Host.ReadsCores

/-! A verifier operation would have to come from a caught worker. Check every
other entry directly against the generated bodies. A worker request appears in
the waiting parent's events at the next cut, before any response or unwind. -/

namespace Layered.Stateful

open Leap.Statement Leap.EndStatement Leap.Host Leap.Host.Occurrence

private theorem session_direct (c : Call) (args : SessionArgs c) :
    (sessionEntryCode c args).body.ReadsWithin OutsideTransport := by
  cases c with
  | inspect _ op => cases op <;> dsimp only [sessionEntryCode] <;> reads_within
  | viewOp _ op => cases op <;> dsimp only [sessionEntryCode] <;> reads_within
  | _ => dsimp only [sessionEntryCode]; reads_within

private theorem process_direct (c : MultiProcess.Call) (args : MultiProcess.Args c) :
    (MultiProcess.entryCode c args).body.ReadsWithin OutsideTransport := by
  cases c with
  | session sc => exact session_direct sc args.down
  | _ => dsimp only [MultiProcess.entryCode]; reads_within

private theorem site_direct {A : ABI} (k : Generated.Site) (x : Generated.Arg k)
    (other : ∀ kind a, Entry.site (A := A) k x ≠ catchEntry kind a) :
    (siteEntryCode (A := A) k x).body.ReadsWithin OutsideTransport := by
  cases k with
  | catchWorker_parse_worker_entry_0 => exact (other .workerCursor x rfl).elim
  | catchWorker_parse_worker_entry_1 => exact (other .workerShared x rfl).elim
  | catchWorker_parse_Input_recheck_0 => exact (other .recheck x rfl).elim
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

private theorem direct {A : ABI} {code : CodeTable A}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (pinned : CodePinned code entry)
    (calls : ∀ c a, (entry c a).body.ReadsWithin OutsideTransport)
    (e : Entry A) (other : ∀ kind a, e ≠ catchEntry kind a) :
    (code e).body.ReadsWithin OutsideTransport := by
  cases e with
  | abi c a => rw [pinned.abi]; exact calls c a
  | site k a => rw [pinned.site]; exact site_direct k a other
  | thread start => rw [pinned.thread]; reads_within
  | stagedDrop path => rw [pinned.stagedDrop]; reads_within

/-- No acquisition, exchange or finish was started, including requests still outstanding. -/
def NoTransport {A : ABI} {p : Nat} (log : List (Label A p)) : Prop :=
  ∀ owner t site arg, ⟨owner, .beginSite t site arg⟩ ∈ log → OutsideTransport site

private theorem no_transport_of_workers {A : ABI} {p : Nat} {code : CodeTable A}
    {log : List (Label A p)} (states : Nat → Activations code p)
    (step : ∀ i (hi : i < log.length), ActivationStep (states i) log[i] (states (i+1)))
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (pinned : CodePinned code entry)
    (hist : ∀ i, i ≤ log.length → ActivationHistory (log.take i) (states i))
    (calls : ∀ c a, (entry c a).body.ReadsWithin OutsideTransport)
    (workers : ∀ i, i ≤ log.length → ∀ lane (s : Saved code p), s ∈ (states i).stack lane →
      ∀ kind a, s.entry = catchEntry kind a →
      ∀ t k x, .enter t k x ∈ bindEvents s.activation (log.take i) → OutsideTransport k) :
    NoTransport log := by
  intro owner t site arg mem
  obtain ⟨i, hi, label⟩ := List.mem_iff_getElem.mp mem
  have act := step i hi
  rw [label] at act
  have cur := act.current
  change BracketStep code owner _ ((states i).stack owner.lane) (some (.beginSite t site arg))
    _ ((states (i+1)).stack owner.lane) at cur
  have frames := (hist i hi.le).frames owner.lane
  have next := workers (i+1) hi owner.lane
  generalize (states i).stack owner.lane = stack at cur frames
  generalize (states (i+1)).stack owner.lane = after at cur next
  generalize (states (i+1)).nextTicket = ticket at cur
  cases cur with
  | @beginSite _ e _ _ _ _ _ _ _ _ _ call =>
    by_cases caught : ∃ kind a, e = catchEntry kind a
    · obtain ⟨kind, a, eq⟩ := caught
      apply next _ (List.mem_cons_of_mem _ List.mem_cons_self) kind a eq t.serial site arg
      rw [List.take_add_one, List.getElem?_eq_getElem hi, label, Option.toList_some, bindEvents_append]
      exact List.mem_append_right _ (by simp [bindEvents])
    · cases frames with
      | cons _ _ suspended _ =>
        obtain ⟨_, pref, read⟩ := PageCacheReplies.parent_beginSite_read suspended call
        exact (BodyPrefix.to_stepsTo pref List.nil).readsWithin
          (direct pinned calls e (fun kind a eq => caught ⟨kind, a, eq⟩)) read

/-- Every public call and every worker in the covered session avoids verifier transport. -/
theorem session_no_transport {b : BuildIdentity} {H : Host sessionABI} (r : Run b H)
    (host : WellBehavedHost H) (caller : r.WellBehavedCaller) (covered : r.AllOff ∨ r.NoRawSound) :
    NoTransport r.log := by
  refine no_transport_of_workers (fun n => (r.states n).activations)
    (fun n hn => (r.step n hn).stack) r.pinned r.history session_direct ?_
  intro i hi lane saved live
  exact session_worker_prefix r host caller covered hi live

/-- Each selected process, including any producer, avoids verifier transport unless
distinct committed sections in the family collide. -/
theorem family_no_transport {b : BuildIdentity} {F : List MultiProcess.Transcript}
    {W : MultiProcess.ArtifactProvenance F} (laws : StdLibraryLaws)
    {scope : MultiProcess.ExecutionScope}
    (runs : ∀ k tr, F[k]? = some tr → MultiProcess.Runs b scope (MultiProcess.UsedSnapshotWrite W k) tr)
    {index : Nat} {pref : List MultiProcess.CallEvent} {σ : MultiProcess.ConcurrentRuntime}
    (atIndex : F[index]? = some (pref.map fun ev => ⟨ev.call, ev.ret⟩))
    (run : MultiProcess.ExecToConcurrent b (MultiProcess.UsedSnapshotWrite W index) pref σ)
    (covered : scope.covers pref σ) : MultiProcess.HasBlake3Collision F ∨ NoTransport σ.log := by
  open Layered.Host.M6Refinement in
    by_cases collision : MultiProcess.HasBlake3Collision F
    · exact .inl collision
    refine .inr (no_transport_of_workers (fun n => (m6States σ n).activations)
      (fun n hn => (m6States_step σ hn).stack) σ.pinned (m6History σ) process_direct ?_)
    intro i hi lane saved live kind arg entered
    exact (family_worker_prefix laws runs atIndex run covered hi live kind arg entered).resolve_left collision

end Layered.Stateful
