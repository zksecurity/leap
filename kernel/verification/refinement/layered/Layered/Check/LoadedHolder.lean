import Layered.Check.VerdictProvenance
import LeapRefinement.Image.LoadedSeed

/-!
# The base verdict holder of a byte-loaded input

A verdict map without entries is a holder at any terms, environment and key (`holderOK_of_empty`),
so an input `from_image` returns holds its base verdicts (`from_image_holder`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Check

theorem holderOK_of_empty {t : term.Terms} {ev : env.Environment} {k : nbe.Known} {vs : NativeVerdicts}
    (empty : ∀ m yes, (m, yes) ∉ vs.contents.entries) : HolderOK t ev k vs :=
  fun _ _ m hm => absurd hm (empty m true)

theorem from_image_holder {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : parse.Input} {enabled : Bool}
    (h : Kernel.snapshot.thaw.from_image img threads enabled = Result.ok (.Ok input)) :
    HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2 :=
  holderOK_of_empty (Leap.Image.from_image_seed h).1

end Layered.Check
