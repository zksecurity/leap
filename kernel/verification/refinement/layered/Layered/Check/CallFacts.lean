import Layered.Check.InputBuilders
import Layered.Check.HolderTransport
import Layered.Check.NativeFrame
import Layered.Check.FlushFrames
import Layered.Check.PackageContext
import Layered.Check.DeclareFrames
import Layered.Check.NdjsonDeps

/-!
# Facts of Single Kernel Calls

What one call of the kernel keeps, stated from the input before the call to the input after it, with only the
facts the call's proof reads. The M1 entry steps and the session theorem compose these per call.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem snapshot_for_checking_nameMap {dense : Bool} {ev : env.Environment} {p}
    (h : env.Environment.snapshot_for_checking ev dense = Result.ok p) : p.2.name_map = ev.name_map := by
  unfold env.Environment.snapshot_for_checking at h
  unwind h
  all_goals
    cases Result.ok_injective h
    rfl

end Layered.Check
