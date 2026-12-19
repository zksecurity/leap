module

public import Kernel.Funs
public import LeapRefinement.Fixpoint

/-! Source frames for storage writes used in reply agreement. -/

public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

private theorem record_free_bound_grow_frame {s s' : scope_backend.Storage} {index : Usize} {free : U32}
    (run : s.record_free_bound_grow index free = ok s') :
    ∃ tail base, s' = { s with free_tail := tail, free_tail_base := base } := by
  unfold scope_backend.Storage.record_free_bound_grow at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨_, _, rfl⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨_, _, rfl⟩

/-- Recording a free bound only changes the free-bound tail and its starting index. -/
theorem scope_backend.Storage.record_free_bound_frame {s s' : scope_backend.Storage} {index free : U32}
    (run : s.record_free_bound index free = ok s') :
    ∃ tail base, s' = { s with free_tail := tail, free_tail_base := base } := by
  unfold scope_backend.Storage.record_free_bound at run
  simp only [lift, bind_ok] at run
  split at run
  · exact record_free_bound_grow_frame run
  · split at run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨_, _, rfl⟩
    · split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨_, _, rfl⟩
      · exact record_free_bound_grow_frame run

end Leap.Host.Transfer
