module

public import LeapRefinement.Host.WellBehaved
public import LeapRefinement.Statement.Runs

/-!
# Runs on the reference host from replayed runtimes

A `ConcurrentRuntime`'s replay is a run of the same build on the reference host `refHost`, with the same log, start,
code pin and caller (`ConcurrentRuntime.toRun`). This carries the existing witness runtimes over to `Run b refHost`.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-- A replay gives the resources before each of its labels, with one boundary step between each adjacent pair. -/
theorem _root_.Leap.Host.Occurrence.BoundaryReplay.states {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {atom : AtomicExecution p} {history labels : List (Label A p)} {s t : Resources code p}
    (run : BoundaryReplay ops atom history s labels t) :
    ∃ states : Nat → Resources code p, states 0 = s ∧
      ∀ (j : Nat) (hj : j < labels.length),
        BoundaryStep ops atom (history ++ labels.take j) (states j) labels[j] (states (j + 1)) := by
  induction run with
  | nil history state => exact ⟨fun _ => state, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | @cons history state label mid labels final head _ ih =>
    obtain ⟨states, h0, hstep⟩ := ih
    refine ⟨fun j => match j with | 0 => state | j + 1 => states j, rfl, ?_⟩
    intro j hj
    cases j with
    | zero => simpa [h0] using head
    | succ j =>
      have := hstep j (by simpa using hj)
      simpa [List.take_succ_cons, List.append_assoc] using this

/-- The reference host's step is the boundary step. -/
theorem hostStep_refHost {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {atom : AtomicExecution p} {history : List (Label A p)} {s t : Resources code p} {l : Label A p}
    (h : BoundaryStep ops atom history s l t) : HostStep (refHost A) ops atom history s l t :=
  ⟨h.publicEffect, h.cells, h.stack⟩

/-- A replayed runtime of build `b` is a run of `b` on the reference host. -/
def ConcurrentRuntime.toRun (σ : ConcurrentRuntime) (b : Leap.Statement.BuildIdentity) : Run b (refHost sessionABI) where
  p := σ.p
  code := σ.code
  atom := σ.atom
  log := σ.log
  states := Classical.choose σ.replay.states
  step := fun j hj => hostStep_refHost (by simpa using (Classical.choose_spec σ.replay.states).2 j hj)
  start := by
    rw [(Classical.choose_spec σ.replay.states).1]
    exact σ.start
  pinned := σ.pinned

theorem ConcurrentRuntime.toRun_log (σ : ConcurrentRuntime) (b : Leap.Statement.BuildIdentity) : (σ.toRun b).log = σ.log := rfl

/-- The run shows the runtime's returned calls. -/
theorem ConcurrentRuntime.toRun_transcript (σ : ConcurrentRuntime) (b : Leap.Statement.BuildIdentity) :
    (σ.toRun b).transcript = (projectLeaveReturns σ.log).map fun x => (⟨x.1, x.2⟩ : Leap.Statement.Event) := rfl

/-- The run's caller is the runtime's caller. -/
theorem ConcurrentRuntime.toRun_caller (σ : ConcurrentRuntime) (b : Leap.Statement.BuildIdentity) :
    (σ.toRun b).WellBehavedCaller := σ.caller

open Leap.Statement

/-- Each return in the witness updates one receiver whose raw table omits VLean.sound. -/
def CleanReturn (c : Call) (args : SessionArgs c) (ret : CallReturn c)
    (out : SessionWriteback c args ret) : Prop :=
  ∀ pre post, sessionLeaveState pre c args ret out = some post →
    ∃ i inp, post.inputs = setKey pre.inputs i (some inp) ∧ ¬ HasVLeanSound inp.env

def CleanReturns {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  ∀ owner c args ret out, ⟨owner, .leaveABI c args ret out⟩ ∈ log → CleanReturn c args ret out

def ExecPinnedClean (b : BuildIdentity) (pref : RustPrefix) : Prop :=
  ∃ σ : ConcurrentRuntime, ExecToConcurrent b pref σ ∧ CleanReturns σ.log

private theorem clean_states {b : BuildIdentity} {H : Host sessionABI} (r : Run b H)
    (hc : CleanReturns r.log) : r.NoRawSound := by
  intro i hi
  induction i with
  | zero =>
    rw [r.start.public]
    intro _ _ present
    cases present
  | succ j ih =>
    have lt : j < r.log.length := hi
    intro id s present
    have step := (r.step j lt).publicEffect
    have mem : r.log[j] ∈ r.log := List.getElem_mem lt
    unfold PublicStep at step
    generalize r.log[j] = l at mem step
    obtain ⟨owner, obs⟩ := l
    cases obs with
    | leaveABI c a ret out =>
      obtain ⟨k, inp, hset, clean⟩ := hc owner c a ret out mem _ _ step
      rw [hset, setKey] at present
      split at present
      · cases present; exact clean
      · exact ih lt.le id s present
    | enterABI c a =>
      obtain ⟨_, _, he⟩ := step
      simp only [sessionPublicOps] at he
      split at he
      · rw [← Option.some.inj he] at present
        exact ih lt.le id s present
      · cases he
    | dropPublic d =>
      cases d <;> simp only [sessionPublicOps, sessionDropState] at step <;>
        rw [← Option.some.inj step] at present
      · simp only [setKey] at present
        split at present
        · cases present
        · exact ih lt.le id s present
      · exact ih lt.le id s present
    | _ =>
      rw [step] at present
      exact ih lt.le id s present

theorem runs_of_execPinnedClean {b : BuildIdentity} {pref : RustPrefix}
    (h : ExecPinnedClean b pref) :
    Runs b (pref.map fun ev => (⟨ev.call, ev.ret⟩ : Event)) := by
  obtain ⟨σ, hconc, clean⟩ := h
  refine ⟨refHost sessionABI, refHost_wellBehaved sessionABI, σ.toRun b,
    hconc.1, σ.toRun_caller b, .inr (clean_states _ clean), ?_⟩
  rw [σ.toRun_transcript b, ← hconc.2.1, List.map_map]
  rfl

end Leap.EndStatement
