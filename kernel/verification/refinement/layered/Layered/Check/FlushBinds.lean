import LeapRefinement.Fixpoint
import Kernel.Funs

namespace Layered.Check
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

/-- A returning flush checked the queued jobs under the store budget and found the pending clique complete. -/
theorem flush_success_binds {inp inp' : parse.Input}
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧ ∃ bb sb, parse.STORE_BASE_BYTES = Result.ok bb ∧
      parse.STORE_BYTES = Result.ok sb ∧
      parse.Input.check_queued inp (bb, sb) = Result.ok (.Ok (), inp') ∧
      parse.Input.clique_complete inp' = Result.ok (.Ok ()) := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with | false => rfl | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    simp only at h
    obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hchk, h⟩ := bind_eq_ok h
    obtain ⟨res, hand, h⟩ := bind_eq_ok h
    have hRes : res = .Ok () ∧ self1 = inp' := by
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      cases hrc : res with
      | Err e =>
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hrc] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨rfl, (Prod.mk.inj (Result.ok_injective h)).2⟩
    obtain ⟨rfl, rfl⟩ := hRes
    unfold core.result.Result.and_then at hand
    cases r1 with
    | Err _ => simp [bind_ok] at hand
    | Ok u =>
      cases u
      obtain ⟨⟨r2, b2⟩, hm, hand⟩ := bind_eq_ok hand
      simp only at hm
      obtain ⟨r3, hcall, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      have hr2 : r2 = .Ok () := by simpa using hand
      subst hr2
      unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        at hcall
      exact ⟨htfFalse, bb, sb, hbb, hsb, hchk, hcall⟩

end Layered.Check
