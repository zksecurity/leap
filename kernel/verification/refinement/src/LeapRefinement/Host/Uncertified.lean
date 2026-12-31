module

public import LeapRefinement.Host.Generated.Reads
meta import LeapRefinement.Host.ReadsCores

/-! A job without a captured certificate cannot start verifier transport. The bound is on the fine body's reads, before any choice of replies or of a worker's exit. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel

def OutsideTransport (s : Generated.Site) : Prop :=
  s ≠ .verifierAcquire ∧ s ≠ .verifierExchange ∧ s ≠ .verifierFinish

theorem check_job_uncertified (t : term.Terms) (e : env.Environment) (st : nbe.Store)
    (job : parse.Job) (h : job.cert = none) :
    (Generated.Body.Kernel.parse.check_job t e st job).ReadsWithin OutsideTransport := by
  rw [Generated.Body.Kernel.parse.check_job.eq_body]
  refine Body.ReadsWithin.bind (Body.ReadsWithin.lift _) ?_
  intro ctx
  refine Body.ReadsWithin.bind ?_ ?_
  · reads_within
  intro selected
  rw [h]
  refine Body.ReadsWithin.bind_lift_ok (v := (none : Option vlean.cert.CertifiedJob)) ?_
  refine Body.ReadsWithin.bind (Body.ReadsWithin.lift _) ?_
  intro context
  refine Body.ReadsWithin.bind (Body.ReadsWithin.lift _) ?_
  intro decl
  reads_within

theorem check_one_uncertified (t : term.Terms) (e : env.Environment) (st : nbe.Store)
    (job : parse.Job) (base : term.TermsCheckpoint) (budget : parse.CheckingBudget)
    (h : job.cert = none) :
    (Generated.Body.Kernel.parse.check_one t e st job base budget).ReadsWithin OutsideTransport := by
  rw [Generated.Body.Kernel.parse.check_one.eq_body]
  refine Body.ReadsWithin.bind ?_ ?_
  · reads_within
  intro live
  refine Body.ReadsWithin.bind (check_job_uncertified t e st job h) ?_
  reads_within

/-- This covers prefixes ending at an outstanding request and the slice before a caught unwind.
No successful exit or matching reply to the last request is required. -/
theorem check_one_prefix (t : term.Terms) (e : env.Environment) (st : nbe.Store)
    (job : parse.Job) (base : term.TermsCheckpoint) (budget : parse.CheckingBudget)
    (h : job.cert = none) (events : List BindEvent) :
    let b := Generated.Body.Kernel.parse.check_one t e st job base budget
    ∀ final, BodyPrefix b (.running b.entry) events final →
      ∀ ticket site arg, .enter ticket site arg ∈ events → OutsideTransport site := by
  intro b final hp
  exact ((check_one_uncertified t e st job base budget h).prefix hp).1

end Leap.Host.Occurrence
