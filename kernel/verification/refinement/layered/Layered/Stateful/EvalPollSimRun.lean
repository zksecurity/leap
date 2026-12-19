import Layered.Stateful.EvalPollSimChecker
import Layered.Stateful.EvalPollSimCancel

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement

/-- An accepting inference from a recorded checker replays with the source token, preserving the checker postcondition. -/
theorem checker_infer_sort_accepted_replay
    {ck source ck' : check.Checker} {e level : U32} {checked : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (mode : RecordedModeOK ck.en)
    (related : CheckerEqModToken ck source) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let body := Twin.Body.Kernel.check.Checker.infer_sort ck e checked
      body.eval body.entry q = .ok ((.Ok level, ck'), rest)) :
    CheckerFalsePollPost ck ck' (.Ok level) (check.Checker.infer_sort source e checked) := by
  obtain ⟨consumed, _, legalConsumed, exactRun⟩ :=
    eval_to_consumed (Twin.Body.Kernel.check.Checker.infer_sort ck e checked) legal run
  exact checker_infer_sort_false_poll_sim wf related legalConsumed exactRun
    (checker_infer_sort_success_false_polls mode.1 legalConsumed exactRun (List.append_nil _).symm)

end Layered.Stateful.EvalPollSim
