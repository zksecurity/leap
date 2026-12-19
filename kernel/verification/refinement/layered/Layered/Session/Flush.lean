import Layered.Session.Transactions
import Layered.Session.Import
import Layered.Check.FlushFrames
import Layered.Check.CallFacts

/-!
# The physical core across a flush

The worker shares the caller's universe map base across a term fork.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- The worker shares the caller’s universe map base. -/
theorem terms_fork_leased_child_map_base {t child parent' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.fork_leased t = .ok ((child, lease), parent')) :
    child.u.map.base = t.u.map.base := by
  unfold term.Terms.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨u, lv, mp⟩, u1⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).1).1
  unfold term.Universes.fork_leased at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨m, ml⟩, i⟩, hi, hu⟩ := bind_eq_ok hu
  cases (Prod.mk.inj (Result.ok_injective hu)).1
  unfold verified_interner.Interner.fork_leased at hi
  iterate 5 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨base, cloned, hi⟩ := bind_eq_ok hi
  change Result.ok t.u.map.base = .ok base at cloned
  cases Result.ok_injective cloned
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hi)).1).1
  rfl

end Layered.Session
