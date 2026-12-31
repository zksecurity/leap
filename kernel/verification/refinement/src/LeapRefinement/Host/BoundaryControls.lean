module

public import LeapRefinement.Host.Boundary
meta import LeapRefinement.Host.ReadCheck
meta import LeapRefinement.Host.Refused

/-!
# Control of the arm-equation gate

An arm equation that lifts a source calling a stand-in, that pairs a derived core with a recovery proved outside the walked recovery modules, or that a helper builds in place of `ArmEquation.mk`, must fail `refuse_in_arms`.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

namespace Leap.EndStatement.Controls

/-- An arm equation lifting a capacity read whole. -/
def liftedRead (v : alloc.vec.Vec Std.U32) : ArmEquation :=
  ⟨Std.Usize, 0#usize, alloc.vec.Vec.capacity alloc.alloc.Global v,
    Implementation.lift (σ := signature) (call := sourceCall) (alloc.vec.Vec.capacity alloc.alloc.Global v)⟩

fails_closed "a lifted arm reaches the refused symbol"
refuse_in_arms [alloc.vec.Vec.capacity] at liftedRead

/-- The derived core's recovery, restated outside the walked recovery modules. -/
theorem newRecovers (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner) :
    type_of% (Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads false) :=
  Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads false

/-- An arm equation pairing the derived core with the restated recovery. -/
def restatedRecovery (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
    (inp : Kernel.parse.Input) : ArmEquation :=
  ⟨_, inp, Kernel.parse.Input.new threads false,
    (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new threads false) (newRecovers threads)).implementation⟩

fails_closed "is not Leap.Host.Generated.Body.Kernel.parse.Input.new's from a walked recovery module"
refuse_in_arms [alloc.vec.Vec.capacity] at restatedRecovery

/-- One arm built by `ArmEquation.mk`, the other by a helper the walk does not read. -/
def viaHelper : Bool → alloc.vec.Vec Std.U32 → ArmEquation
  | true, _ => ⟨Std.Usize, 0#usize, ok 0#usize, Implementation.lift (σ := signature) (call := sourceCall) (ok 0#usize)⟩
  | false, v => liftedRead v

fails_closed "liftedRead builds an arm equation of"
refuse_in_arms [alloc.vec.Vec.capacity] at viaHelper

end Leap.EndStatement.Controls
