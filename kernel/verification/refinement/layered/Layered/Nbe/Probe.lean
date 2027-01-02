import Kernel.Types
import LeapRefinement.Fixpoint

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- Inspecting the pooled flag returns the same engine search field. -/
theorem pooled_search_eq {before after : nbe.SpineSearch} {flag : Bool}
    (read : (match before with
      | .Pooled => ok (nbe.SpineSearch.Pooled, true)
      | .Bounded => ok (nbe.SpineSearch.Bounded, false)
      | .Exhausted => ok (nbe.SpineSearch.Exhausted, false)
      | .Full => ok (nbe.SpineSearch.Full, false)
      | .Scoped => ok (nbe.SpineSearch.Scoped, false)) = ok (after, flag)) :
    after = before := by
  cases before <;> exact (congrArg Prod.fst (Result.ok_injective read)).symm

/-- Inspecting the full flag returns the same engine search field. -/
theorem full_search_eq {before after : nbe.SpineSearch} {flag : Bool}
    (read : (match before with
      | .Pooled => ok (nbe.SpineSearch.Pooled, false)
      | .Bounded => ok (nbe.SpineSearch.Bounded, false)
      | .Exhausted => ok (nbe.SpineSearch.Exhausted, false)
      | .Full => ok (nbe.SpineSearch.Full, true)
      | .Scoped => ok (nbe.SpineSearch.Scoped, false)) = ok (after, flag)) :
    after = before := by
  cases before <;> exact (congrArg Prod.fst (Result.ok_injective read)).symm

/-- Reading the scoped flag preserves the search mode. -/
theorem scoped_search_eq {before after : nbe.SpineSearch} {flag : Bool}
    (read : (match before with
      | .Pooled => ok (nbe.SpineSearch.Pooled, false)
      | .Bounded => ok (nbe.SpineSearch.Bounded, false)
      | .Exhausted => ok (nbe.SpineSearch.Exhausted, false)
      | .Full => ok (nbe.SpineSearch.Full, false)
      | .Scoped => ok (nbe.SpineSearch.Scoped, true)) = ok (after, flag)) :
    after = before := by
  cases before <;> exact (congrArg Prod.fst (Result.ok_injective read)).symm

/-- Only a denied charge is eligible for recovery in the child scope. -/
theorem refused_abort_eq {before after : Option nbe.ProbeAbort} {flag : Bool}
    (read : (match before with
      | none => ok (none, false)
      | some reason => match reason with
        | .Refused => ok (before, true)
        | _ => ok (before, false)) = ok (after, flag)) :
    after = before ∧ (flag = true ↔ before = some .Refused) := by
  cases before with
  | none => cases Result.ok_injective read; simp
  | some reason => cases reason <;> cases Result.ok_injective read <;> simp

/-- After a pooled abort the probe always stops. Only the credit register can vary.
The balance calculation is pure and supplies no evidence for conversion. -/
theorem pooled_stop {α : Type} {spent : Bool} {region : Result Bool} {eligible : Prop}
    [Decidable eligible] {balance : Result U32} {keep out : α} {save : U32 → α}
    (run : (if spent = true then do
      let inside ← region
      if inside = true then ok keep
      else if eligible then do
        let n ← balance
        ok (save n)
      else ok keep
    else ok keep) = ok out) :
    out = keep ∨ ∃ n, out = save n := by
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · exact .inl (Result.ok_injective run).symm
    split at run
    · obtain ⟨n, _, run⟩ := bind_eq_ok run
      exact .inr ⟨n, (Result.ok_injective run).symm⟩
    · exact .inl (Result.ok_injective run).symm
  · exact .inl (Result.ok_injective run).symm

/-- The unpooled abort continues undecided. The pooled abort returns immediately. -/
theorem abort_choice {α : Type} {pooled spent : Bool} {region : Result Bool} {eligible : Prop}
    [Decidable eligible] {balance : Result U32} {keep out ordinary : α} {save : U32 → α}
    (run : (if pooled then (if spent = true then do
      let inside ← region
      if inside = true then ok keep
      else if eligible then do
        let n ← balance
        ok (save n)
      else ok keep
    else ok keep) else ok ordinary) = ok out) :
    out = ordinary ∨ out = keep ∨ ∃ n, out = save n := by
  split at run
  · exact .inr (pooled_stop run)
  · exact .inl (Result.ok_injective run).symm

end Layered.Nbe
