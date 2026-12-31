import Layered.Session.Certificate
import LeapRefinement.Transfer.Twin.Certificate

/-! The pure worker queue cannot capture a certificate when the receiver is off or its raw
declaration table lacks the canonical support name. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Session

private theorem next_read {P : ReplyAt pureSignature → Prop} {α β : Type}
    {b : Body pureSignature α} {g : α → Body pureSignature β}
    {q rest : Cursor pureSignature} {y : β} (legal : AllReplies P q)
    (h : (b.bind g).eval (b.bind g).entry q = Result.ok (y, rest)) :
    ∃ a mid, AllReplies P mid ∧ (g a).eval (g a).entry mid = Result.ok (y, rest) := by
  obtain ⟨a, mid, step, h⟩ := body_bind_ok h
  obtain ⟨_, pre⟩ := body_prefix _ _ step
  exact ⟨a, mid, allReplies_suffix (pre ▸ legal), h⟩

private theorem no_candidate {q rest : Cursor pureSignature} {n : U32}
    (h : let b := Body.lift (σ := pureSignature) (Result.ok (none : Option U32))
         b.eval b.entry q = Result.ok (some n, rest)) : False := by
  cases Result.ok_injective (body_lift_ok h).1

/-- Only the last two reads matter. Their cursors are suffixes of the legal input cursor. -/
private theorem candidate_reads {P : ReplyAt pureSignature → Prop} {ev : env.Environment} {t : term.Terms}
    {v n : U32} {q rest : Cursor pureSignature} (legal : AllReplies P q)
    (h : let b := Twin.Body.Kernel.vlean.cert.certificate_candidate_head ev t v
         b.eval b.entry q = Result.ok (some n, rest)) :
    ∃ q₁ q₂ q₃, AllReplies P q₁ ∧ AllReplies P q₂ ∧
      (let b := Twin.Body.Kernel.vlean.cert.is_canonical_vlean_sound ev n
       b.eval b.entry q₁ = Result.ok (true, q₂)) ∧
      (let b := Twin.Body.Kernel.storage.Map.contains_key.U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl ev.decls n
       b.eval b.entry q₂ = Result.ok (true, q₃)) := by
  dsimp only at h
  rw [Twin.Body.Kernel.vlean.cert.certificate_candidate_head.eq_body] at h
  obtain ⟨_, _, legal, h⟩ := next_read legal h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨node, _, legal, h⟩ := next_read legal h
  cases node <;> try exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, legal, h⟩ := next_read legal h
  obtain ⟨flag, _, h⟩ := body_bind_lift_ok h
  cases flag
  · exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨node, _, legal, h⟩ := next_read legal h
  cases node <;> try exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨node, _, legal, h⟩ := next_read legal h
  cases node <;> try exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, legal, h⟩ := next_read legal h
  obtain ⟨flag, _, h⟩ := body_bind_lift_ok h
  cases flag
  · exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨node, _, legal, h⟩ := next_read legal h
  cases node <;> try exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, legal, h⟩ := next_read legal h
  obtain ⟨flag, _, h⟩ := body_bind_lift_ok h
  cases flag
  · exact (no_candidate h).elim
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨node, _, legal, h⟩ := next_read legal h
  cases node <;> try exact (no_candidate h).elim
  dsimp only at h
  rename_i plain
  cases plain
  · exact (no_candidate h).elim
  obtain ⟨flag, mid, nameRun, h⟩ := body_bind_ok h
  cases flag
  · exact (no_candidate h).elim
  obtain ⟨_, pre⟩ := body_prefix _ _ nameRun
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  cases Result.ok_injective hm
  obtain ⟨present, last, hasRun, h⟩ := body_bind_ok h
  cases present
  · exact (no_candidate h).elim
  cases Option.some.inj (Result.ok_injective (body_lift_ok h).1)
  exact ⟨_, mid, last, legal, allReplies_suffix (pre ▸ legal), nameRun, hasRun⟩

/-- The guarded receiver is the one read by the test, before insertion. The map can include
hidden and pending declarations, as well as a mapped base. -/
theorem candidate_absentP {o : Option InputId} {ev : env.Environment} {t : term.Terms}
    {v : U32} {head : Option U32} {q rest : Cursor pureSignature}
    (root : arenaCell ev.name_keys (0#u32).val = some .Root)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (decls : ∀ fm, ev.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (absent : ¬ HasVLeanSound ev) (legal : AllReplies (LegalReply pureClosures o) q)
    (h : let b := Twin.Body.Kernel.vlean.cert.certificate_candidate_head ev t v
         b.eval b.entry q = Result.ok (head, rest)) : head = none := by
  cases head with
  | none => rfl
  | some n =>
    obtain ⟨_, _, _, first, second, nameRun, hasRun⟩ := candidate_reads legal h
    have canonical := Leap.Host.Transfer.vlean.cert.is_canonical_vlean_sound_src keys first nameRun
    have present := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
      (m := ev.decls) (key := n) decls second hasRun
    exact (absent (hasVLeanSound_of_tests root canonical present)).elim

/-- Selection leaves the terms and value intact. The continuation for a recognized head is
arbitrary, since the mode or the raw name check rules out entering it. -/
theorem select_uncertified {α : Type} {s : parse.Input} {t : term.Terms} {value : Option U32}
    {d : env.Decl} {isThm : Bool} {q rest : Cursor pureSignature}
    {capture : U32 → U32 → Body pureSignature (Sum (Option vlean.cert.CertifiedJob) α)}
    {finish : U32 → Sum (Option vlean.cert.CertifiedJob) α →
      Body pureSignature (Sum (term.Terms × Option U32 × Option vlean.cert.CertifiedJob) α)}
    {out : Sum (term.Terms × Option U32 × Option vlean.cert.CertifiedJob) α}
    {own : Option InputId} (ordinary : OrdinaryReceiver s)
    (root : arenaCell s.env.name_keys (0#u32).val = some .Root)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (decls : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (empty : ∀ v, finish v (.inl none) = Body.lift (Result.ok (.inl (t, some v, none))))
    (run : let b : Body pureSignature (Sum (term.Terms × Option U32 × Option vlean.cert.CertifiedJob) α) :=
      if _ : s.vlean_enabled = true then
        if _ : isThm = true then
          if _ : d.unsafe_ = true then Body.lift (Result.ok (.inl (t, value, none)))
          else if _ : d.partial = true then Body.lift (Result.ok (.inl (t, value, none)))
          else Option.rec (motive := fun _ => Body pureSignature
              (Sum (term.Terms × Option U32 × Option vlean.cert.CertifiedJob) α))
            (Body.lift (Result.ok (.inl (t, none, none)))) (fun v =>
              (Twin.Body.Kernel.vlean.cert.certificate_candidate_head s.env t v).bind fun candidate =>
                (Option.rec (motive := fun _ => Body pureSignature (Sum (Option vlean.cert.CertifiedJob) α))
                  (Body.lift (Result.ok (.inl none))) (capture v) candidate).bind (finish v)) value
        else Body.lift (Result.ok (.inl (t, value, none)))
      else Body.lift (Result.ok (.inl (t, value, none)))
      b.eval b.entry q = Result.ok (out, rest)) :
    out = .inl (t, value, none) := by
  dsimp only at run
  by_cases onMode : s.vlean_enabled = true
  · replace run := (body_dite_pos onMode).symm.trans run
    by_cases thm : isThm = true
    · replace run := (body_dite_pos thm).symm.trans run
      by_cases unsafeFlag : d.unsafe_ = true
      · replace run := (body_dite_pos unsafeFlag).symm.trans run
        exact (Result.ok_injective (body_lift_ok run).1).symm
      replace run := (body_dite_neg unsafeFlag).symm.trans run
      by_cases partialFlag : d.partial = true
      · replace run := (body_dite_pos partialFlag).symm.trans run
        exact (Result.ok_injective (body_lift_ok run).1).symm
      replace run := (body_dite_neg partialFlag).symm.trans run
      cases value with
      | none => exact (Result.ok_injective (body_lift_ok run).1).symm
      | some v =>
        obtain ⟨head, mid, step, run⟩ := body_bind_ok run
        cases candidate_absentP root keys decls (ordinary.absent onMode) legal step
        obtain ⟨reply, hr, run⟩ := body_bind_lift_ok run
        cases Result.ok_injective hr
        rw [empty] at run
        exact (Result.ok_injective (body_lift_ok run).1).symm
    · replace run := (body_dite_neg thm).symm.trans run
      exact (Result.ok_injective (body_lift_ok run).1).symm
  · replace run := (body_dite_neg onMode).symm.trans run
    exact (Result.ok_injective (body_lift_ok run).1).symm

end Layered.Session
