module

public import LeapRefinement.Statement.KernelAPI
public import LeapRefinement.Statement.BuildPremises
public import LeapRefinement.Host.WellBehaved
public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.Statement.Host

/-!
# Runs of a build

The transcripts a process running build `b` can show: every run of the extracted kernel on a
well-behaved host (`WellBehavedHost`) under a well-behaved caller (`Run.WellBehavedCaller`),
with all inputs created in OFF mode or no raw installation of `VLean.sound`,
projected to its normally returning public calls in return order.
-/

@[expose] public section

namespace Leap.EndStatement

open Leap.Statement

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Every input creation is off, including calls still in progress at the end of the log. -/
def Run.AllOff (r : Run b H) : Prop :=
  OffEntries r.log

/-- Check the raw map at every public state, including failed returns and states before rollback. -/
def Run.NoRawSound (r : Run b H) : Prop :=
  ∀ j, j ≤ r.log.length → ∀ i input, (r.states j).public.inputs i = some input →
    ¬ HasVLeanSound input.env

end Leap.EndStatement

namespace Leap.Statement

open Aeneas.Std Leap.EndStatement

/-- `tr` is what some run of build `b` showed: the normally returning public calls (including
concurrent overlapping spans on distinct receivers under Rust's aliasing rule), in return order. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop :=
  ∃ (H : Host sessionABI) (_ : WellBehavedHost H) (r : Run b H),
    b.kernel = extractedImage ∧ r.WellBehavedCaller ∧ (r.AllOff ∨ r.NoRawSound) ∧ r.transcript = tr

end Leap.Statement
