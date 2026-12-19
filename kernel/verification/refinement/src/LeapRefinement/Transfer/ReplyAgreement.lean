module

public import LeapRefinement.Host.Accessors

@[expose] public section

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- The replies consumed by a returning core agree with the source calls. -/
def PrefixAgreement {σ : Signature} {α : Type}
    (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (legal : ReplyAt σ → Prop) (core : Core σ α) : Prop :=
  ∀ q x rest, core q = ok (x, rest) → AllReplies legal q →
    ∃ used, q = used ++ rest ∧ Matches call used

theorem PrefixAgreement.source_eq {σ : Signature} {α : Type}
    {call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)} {legal : ReplyAt σ → Prop}
    {source : Result α} {core : Core σ α} {q rest : Cursor σ} {r : α}
    (replay : Recovers call source core) (agree : PrefixAgreement call legal core)
    (run : core q = ok (r, rest)) (hq : AllReplies legal q) : source = ok r := by
  obtain ⟨consumed, consumedEq, close⟩ := replay q r rest run
  obtain ⟨used, prefixEq, hmatch⟩ := agree q r rest run hq
  have same := List.append_cancel_right (prefixEq.symm.trans consumedEq)
  exact close (same ▸ hmatch)

theorem PrefixAgreement.lift {α : Type}
    {call : (k : pureSignature.Site) → pureSignature.Arg k → Result (pureSignature.Reply k)} {legal : ReplyAt pureSignature → Prop}
    {value : Result α} :
    PrefixAgreement call legal ((Body.lift (σ := pureSignature) value).eval (Body.lift value).entry) := by
  intro q r rest run _
  exact ⟨[], (body_lift_ok run).2.symm, by simp [Matches]⟩

theorem PrefixAgreement.bind {α β : Type}
    {call : (k : pureSignature.Site) → pureSignature.Arg k → Result (pureSignature.Reply k)} {legal : ReplyAt pureSignature → Prop}
    {first : Body pureSignature α} {next : α → Body pureSignature β}
    (agreeFirst : PrefixAgreement call legal (first.eval first.entry))
    (agreeNext : ∀ a q mid, first.eval first.entry q = ok (a, mid) →
      PrefixAgreement call legal ((next a).eval (next a).entry)) :
    PrefixAgreement call legal ((first.bind next).eval (first.bind next).entry) := by
  intro q r rest run hq
  obtain ⟨a, mid, front, back⟩ := body_bind_ok run
  obtain ⟨left, hleft, agreeLeft⟩ := agreeFirst q a mid front hq
  have hmid : AllReplies legal mid := allReplies_suffix (hleft ▸ hq)
  obtain ⟨right, hright, agreeRight⟩ := agreeNext a q mid front mid r rest back hmid
  refine ⟨left ++ right, ?_, ?_⟩
  · rw [hleft, hright, List.append_assoc]
  · intro event mem
    rcases List.mem_append.mp mem with mem | mem
    · exact agreeLeft event mem
    · exact agreeRight event mem

end Leap.Host.Transfer

namespace Leap.Host.Transfer

abbrev PureReplyAgreement {α : Type} (own : Option InputId) (core : Core pureSignature α) :=
  PrefixAgreement pureSourceCall (LegalReply pureClosures own) core

/-- The state invariant is required at each local call and suffices for agreement
of its returning run on a legal cursor. -/
def MemberAgreement {I : Type} {In Out : I → Type} (own : Option InputId)
    (invariant : ∀ i, In i → Prop) (i : I) (state : In i)
    (q : Cursor pureSignature) (_ : Out i) (rest : Cursor pureSignature) : Prop :=
  invariant i state → AllReplies (LegalReply pureClosures own) q →
    ∃ used, q = used ++ rest ∧ Matches pureSourceCall used

theorem PrefixAgreement.mutual {I : Type} {In Out : I → Type}
    {own : Option InputId} {bodies : ∀ i, In i → MBody pureSignature I In Out (Out i)}
    {entry : I} {initial : In entry} (invariant : ∀ i, In i → Prop)
    (members : ∀ i state, MBodySpec (MemberAgreement (Out := Out) own invariant)
      (MemberAgreement own invariant i state) (bodies i state))
    (start : invariant entry initial) :
    PureReplyAgreement own ((Body.mutual bodies entry initial).eval (Body.mutual bodies entry initial).entry) := by
  intro q r rest run hq
  exact Body.mutual_spec bodies members entry initial q r rest run start hq

theorem MemberAgreement.introCore {I : Type} {In Out : I → Type}
    {own : Option InputId} {invariant : ∀ i, In i → Prop} {i : I} {state : In i}
    {core : Core pureSignature (Out i)}
    (agree : invariant i state → PureReplyAgreement own core) :
    CoreSpec (MemberAgreement own invariant i state) core :=
  fun q r rest run hi hq => agree hi q r rest run hq

theorem PrefixAgreement.mcall {I : Type} {In Out : I → Type}
    {own : Option InputId} {invariant : ∀ i, In i → Prop}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {i : I} {state : In i}
    (oracle : CoreSpec (MemberAgreement own invariant i state) (calls i state))
    (valid : invariant i state) :
    PureReplyAgreement own ((MBody.call i state).evalWith calls (MBody.call i state).entry) := by
  intro q r rest run hq
  exact oracle q r rest (MBody.evalWith_call_ok run) valid hq

theorem PrefixAgreement.mlift {I : Type} {In Out : I → Type}
    {own : Option InputId} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {α : Type} {v : Result α} :
    PureReplyAgreement own ((MBody.lift v).evalWith calls (MBody.lift v).entry) := by
  intro q r rest run _
  exact ⟨[], (MBody.evalWith_lift_ok run).2.symm, by simp [Matches]⟩

theorem PrefixAgreement.membed {I : Type} {In Out : I → Type}
    {own : Option InputId} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {α : Type} {body : Body pureSignature α}
    (agree : PureReplyAgreement own (body.eval body.entry)) :
    PureReplyAgreement own ((MBody.ofBody body).evalWith calls (MBody.ofBody body).entry) :=
  fun q r rest run hq => agree q r rest (MBody.evalWith_ofBody_ok run) hq

/-- Recover the source result of an embedded local call from its returning run and consumed replies. -/
theorem PrefixAgreement.msource_eq {I : Type} {In Out : I → Type}
    {own : Option InputId} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {α : Type} {b : Body pureSignature α} {source : Result α}
    {q rest : Cursor pureSignature} {r : α}
    (recovery : Recovers pureSourceCall source (b.eval b.entry))
    (agreement : PureReplyAgreement own ((MBody.ofBody b).evalWith calls (MBody.ofBody b).entry))
    (run : (MBody.ofBody b).evalWith calls (MBody.ofBody b).entry q = ok (r, rest))
    (legal : AllReplies (LegalReply pureClosures own) q) :
    source = ok r := by
  obtain ⟨consumed, consumedEq, close⟩ := recovery q r rest (MBody.evalWith_ofBody_ok run)
  obtain ⟨used, prefixEq, hmatch⟩ := agreement q r rest run legal
  exact close (List.append_cancel_right (prefixEq.symm.trans consumedEq) ▸ hmatch)

theorem PrefixAgreement.mbind {I : Type} {In Out : I → Type}
    {own : Option InputId} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {α β : Type} {first : MBody pureSignature I In Out α} {next : α → MBody pureSignature I In Out β}
    (firstAgree : PureReplyAgreement own (first.evalWith calls first.entry))
    (nextAgree : ∀ a q mid, first.evalWith calls first.entry q = ok (a, mid) →
      AllReplies (LegalReply pureClosures own) q →
      PureReplyAgreement own ((next a).evalWith calls (next a).entry)) :
    PureReplyAgreement own ((first.bind next).evalWith calls (first.bind next).entry) := by
  intro q r rest run hq
  obtain ⟨a, mid, front, back⟩ := MBody.evalWith_bind_ok run
  obtain ⟨left, hleft, agreeLeft⟩ := firstAgree q a mid front hq
  have legalMid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hleft ▸ hq)
  obtain ⟨right, hright, agreeRight⟩ := nextAgree a q mid front hq mid r rest back legalMid
  refine ⟨left ++ right, ?_, ?_⟩
  · rw [hleft, hright, List.append_assoc]
  · intro event mem
    rcases List.mem_append.mp mem with mem | mem
    · exact agreeLeft event mem
    · exact agreeRight event mem

theorem PrefixAgreement.mdite {I : Type} {In Out : I → Type}
    {own : Option InputId} {calls : ∀ i, In i → Core pureSignature (Out i)}
    {α : Type} {condition : Prop} [decision : Decidable condition]
    {yes : condition → MBody pureSignature I In Out α}
    {no : ¬condition → MBody pureSignature I In Out α}
    (hy : ∀ p, PureReplyAgreement own ((yes p).evalWith calls (yes p).entry))
    (hn : ∀ p, PureReplyAgreement own ((no p).evalWith calls (no p).entry)) :
    PureReplyAgreement own ((dite condition yes no).evalWith calls (dite condition yes no).entry) := by
  cases decision with
  | isTrue yesProof => exact hy yesProof
  | isFalse noProof => exact hn noProof

theorem PrefixAgreement.packed (k : PageRecordKind) {own : Option InputId}
    {base : storage.Base k.Elem} {index : Usize} (hb : FlatBaseOK k.record base) :
    PrefixAgreement pureSourceCall (LegalReply pureClosures own)
      ((twinGetPacked k base index).eval (twinGetPacked k base index).entry) :=
  fun _ _ _ run legal => (Leap.Host.Accessors.get_packed_replay k hb legal run).2

theorem PrefixAgreement.dite {α} {own : Option InputId} {condition : Prop} [decision : Decidable condition]
    {yes : condition → Body pureSignature α} {no : ¬condition → Body pureSignature α}
    (hy : ∀ p, PrefixAgreement pureSourceCall (LegalReply pureClosures own) ((yes p).eval (yes p).entry))
    (hn : ∀ p, PrefixAgreement pureSourceCall (LegalReply pureClosures own) ((no p).eval (no p).entry)) :
    PrefixAgreement pureSourceCall (LegalReply pureClosures own)
      ((dite condition yes no).eval (dite condition yes no).entry) := by
  cases decision with
  | isTrue yesProof => exact hy yesProof
  | isFalse noProof => exact hn noProof

end Leap.Host.Transfer
