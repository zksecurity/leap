module

public import LeapRefinement.Host.PagesRelCoarse

@[expose] public section

namespace Leap.Host.PagesRel.Jobs

open Kernel Leap.Statement Leap.Host.Occurrence

/-- Track a predicate on jobs through the input, both dispatch loops and rechecking.
There is no restriction on the replies, including those of a worker that unwinds. -/
abbrev Pred := parse.Job → Prop
def JobOK (P : Pred) (x : parse.Job) : Prop := P x
def InputOK (P : Pred) (x : parse.Input) : Prop := VecOK (JobOK P) x.jobs
def WorkOK (P : Pred) (x : parse.Work) : Prop := VecOK (JobOK P) x.jobs
def BatchOK (P : Pred) (x : parse.Batch) : Prop := VecOK (JobOK P) x.jobs
def RecheckOK (P : Pred) (x : parse.RecheckState) : Prop := BatchOK P x.batch
def EncoderOK (P : Pred) (x : parse.artifact.arena.Encoder) : Prop := InputOK P x.input

def ArgOK (P : Pred) : (k : PureSite) → PureSite.Arg k → Prop
  | .checkersRun, (_, w) => WorkOK P w
  | .catchWorker .recheck, (s, _, _) => RecheckOK P s
  | .catchWorker _, _ => False
  | _, _ => True

def ReplyOK (_ : Pred) : (k : PureSite) → PureSite.Arg k → PureSite.Reply k → Prop :=
  fun _ _ _ => True

def trivialSite : PureSite → Bool
  | .checkersRun | .catchWorker _ => false
  | _ => true

theorem of_readsWithin {α : Type} {b : Body pureSignature α} (P : Pred)
    (hrw : b.ReadsWithin (fun s => trivialSite s = true)) :
    Body.RelOK (ArgOK P) (ReplyOK P) (fun _ => True) b := by
  refine ⟨?_, fun _ _ _ _ => trivial⟩
  intro f k a res hr hn
  have simple := hrw f k a res (Body.ReachesWith.toReaches hr) hn
  cases k <;> first | exact trivial | cases simple

end Leap.Host.PagesRel.Jobs
