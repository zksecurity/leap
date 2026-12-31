import Layered.Session.Ordinary
import LeapRefinement.Statement.Runs
import LeapRefinement.Host.SimpleBridge

/-! The simple simulation uses the concrete public state at each return. -/

set_option autoImplicit false

open Leap.EndStatement Leap.Statement

namespace Layered.Session

theorem ordinarySteps_of_run {b : BuildIdentity} {H : Host sessionABI} (r : Run b H)
    (guarded : ∀ k (hk : k < r.transcript.length),
      OrdinaryCall (r.states (r.leavePos k)).public.toSimple r.transcript[k].call)
    (step : ∀ k (hk : k < r.transcript.length),
      SimpleStep pureSessionProgram (r.drawsBefore k) (r.states (r.leavePos k)).public.toSimple r.transcript[k]
        (r.states (r.leavePos k + 1)).public.toSimple (r.drawsBefore (k + 1))) :
    OrdinarySteps SimpleState.empty [] r.transcript := by
  have path := OrdinarySteps.of_path (tr := r.transcript)
    (fun k => (r.states (r.dropStart k)).public.toSimple)
    (fun k => (r.states (r.leavePos k)).public.toSimple) r.drawsBefore
    (fun _ hk => r.afterDrops hk) guarded (fun k hk => by
      simpa only [Run.dropStart, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using step k hk)
  simp only [Run.dropStart, ↓reduceIte, Run.drawsBefore] at path
  rw [r.start.public, HostState.empty_toSimple] at path
  exact path

end Layered.Session

namespace Leap.EndStatement

variable {b : BuildIdentity} {H : Host sessionABI}

theorem Run.NoRawSound.at_leave {r : Run b H} (absent : r.NoRawSound)
    {k : Nat} (hk : k < r.transcript.length) :
    Layered.Session.OrdinaryCall (r.states (r.leavePos k)).public.toSimple r.transcript[k].call := by
  intro i _ _ input present
  have index : k < r.leaves.length := r.transcript_length ▸ hk
  have lt : r.leavePos k < r.log.length := by
    rw [Run.leavePos_eq, List.getD_eq_getElem _ _ index]
    exact (r.mem_leaves.mp (List.getElem_mem index)).1
  exact .inr (absent _ lt.le i input present)

end Leap.EndStatement
