import Layered.Check.EnvInvariant
import Layered.Check.EnvOKSteps

/-!
# The Queued Jobs' Readiness

A queued job's context is dead, so its resolutions do not read the environment (`resolve_dead`).
-/

set_option autoImplicit false

open Kernel

namespace Layered.Check

theorem KnownResolutions.dead {ev ev' : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
    (h : KnownResolutions ev ctx k) (hl : ctx.live = false) : KnownResolutions ev' ctx k :=
  fun i text o ht ho => (resolve_dead ev ev' ctx text hl).trans (h i text o ht ho)

end Layered.Check
