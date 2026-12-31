import LeapRefinement.Statement.MultiProcessHost
import Layered.Session.Ordinary

/-! The entry and pre-state used for each process step come from the same concurrent replay. -/

set_option autoImplicit false

namespace Leap.Statement.MultiProcess

variable {b : BuildIdentity} {relied : Nat → Prop} {pref : List CallEvent} {σ : ConcurrentRuntime}

theorem ConcurrentRuntime.AllOff.returned (off : σ.AllOff) (run : ExecToConcurrent b relied pref σ)
    {k : Nat} (hk : k < pref.length) : pref[k].call.offAtCreation := by
  obtain ⟨_, owner, prior, inner, later, args, _, split, _⟩ := run.2.2 k hk
  apply off owner _ args
  rw [split]
  exact List.mem_append_right _ List.mem_cons_self

end Leap.Statement.MultiProcess
