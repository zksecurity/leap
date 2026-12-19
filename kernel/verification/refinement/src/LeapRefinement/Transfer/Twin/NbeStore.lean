module

public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Transfers for the `nbe.Store` sources. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning twin run of the default `nbe.Store` is the source's default store. -/
theorem nbe.Store.Insts.CoreDefaultDefault.default_src {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default).entry q = ok (r, rest)) :
    nbe.Store.Insts.CoreDefaultDefault.default = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.eq_body] at h
  unfold nbe.Store.Insts.CoreDefaultDefault.default
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

/-- A returning twin run of `nbe.Store::clear` is the source's cleared store. -/
theorem nbe.Store.clear_src {own : Option InputId} {self : nbe.Store}
    {q rest : Cursor pureSignature} {r : nbe.Store}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Store.clear self).entry q = ok (r, rest)) :
    nbe.Store.clear self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Store.clear.eq_body] at h
  unfold nbe.Store.clear
  obtain ⟨u, mid, hu, h⟩ := body_bind_ok h
  have hu' : term.Universes.Insts.CoreDefaultDefault.default = ok u :=
    Leap.Host.Transfer.term.Universes.Insts.CoreDefaultDefault.default_src hq hu
  rw [hu', bind_ok]
  exact (body_lift_ok h).1

/-- A returning store selection agrees with the source under legal replies. -/
theorem nbe.Store.for_context_src {o : Option InputId} {q rest : Cursor pureSignature}
    {st selected : nbe.Store} {ctx : synthetic.Context}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.nbe.Store.for_context st ctx
      b.eval b.entry q = .ok (selected, rest)) :
    nbe.Store.for_context st ctx = .ok selected := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Store.for_context.eq_body] at run
  obtain ⟨reset, check, run⟩ := body_bind_lift_ok run
  unfold nbe.Store.for_context
  rw [check, bind_ok]
  cases reset with
  | false =>
    replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
    exact (Leap.Host.PureRun.body_lift_ok run).1
  | true =>
    replace run := (body_dite_pos rfl).symm.trans run
    obtain ⟨⟨native, _⟩, take, run⟩ := body_bind_lift_ok run
    obtain ⟨fresh, _, defaultRun, tailRun⟩ := body_bind_ok run
    have defaultSrc := nbe.Store.Insts.CoreDefaultDefault.default_src legal defaultRun
    obtain ⟨tail, _⟩ := Leap.Host.PureRun.body_lift_ok tailRun
    simp only [↓reduceIte, take, defaultSrc, bind_ok]
    exact tail

end Leap.Host.Transfer
