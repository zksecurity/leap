module

public import LeapRefinement.Host.PageCacheOps
public import LeapRefinement.Host.TwinPagesRel
public import LeapRefinement.Host.SessionPoolBody
public import LeapRefinement.Host.UncertifiedRequests
public import LeapRefinement.Host.SessionCatch
public import LeapRefinement.Host.EntrySameHistories
public import LeapRefinement.Host.ProcessStart
public import LeapRefinement.Host.PublicReplay
public import LeapRefinement.Host.SameHistories
public import LeapRefinement.Host.FineReplies
meta import LeapRefinement.Host.ReadsCores

/-!
# Global replay invariant for page-cache reply provenance (`m6_pagesGet_replyOK`)

Proves that along any ABI-polymorphic `BoundaryReplay` starting from `ProcessStart` with
`CodePinned`, every realized `.pagesGet k` fine run returns a value satisfying
`ReplyOK pureClosures own s ⟨.pagesGet k, arg, reply, tk⟩ s`, with no new premises.

Structure:
1. Determinism of `Body.step`, `StepsTo`, and `RealizedBy` prefixes, plus `BodyPrefix.to_stepsTo`,
   `StepsTo.to_bodyPrefix`, and `SameHistories` bridges.
2. Fine cursor contracts (`ReplyPageOK`, `CursorPageOK`), allocation tag consistency
   (`ExpandAllocAt`, `ExpandAllocOK`, `ThreadAllocOK`, `SuperInitAllocOK`), `fineOp_eval_R_coarse`,
   `expand_prefix_relOK`, and `expand_eval_relOK`.
3. `PagesABI` interface and global inductive replay invariant `PageReplayInv` over `BoundaryReplay`.
4. Final ABI-polymorphic theorem `pagesGet_replyOK_of_replay`.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Host.Transfer Leap.Host.FinePages
open Leap.Host.PagesRel Leap.EndStatement Leap.Statement

namespace Leap.Host.PageCacheReplies

/-! ### 1. Determinism, `BodyPrefix.to_stepsTo`, and `SameHistories` bridges -/

private theorem body_step_reduce {σ : Signature} {α : Type} {b : Body σ α}
    {f g : b.Frame} (hn : b.next f = .reduce g) {q : Cursor σ} :
    b.step f q = ok (.inr g, q) := by
  simp [Body.step, hn, pureCore]

private theorem body_step_read_inv {σ : Signature} {α : Type} {b : Body σ α}
    {f f₁ : b.Frame} {k : σ.Site} {a : σ.Arg k} {res} {q q₁ : Cursor σ}
    (hn : b.next f = .read k a res) (hs : b.step f q = ok (.inr f₁, q₁)) :
    ∃ v t, q = ⟨k, a, v, t⟩ :: q₁ ∧ f₁ = res v := by
  simp only [Body.step, hn, bindCore, pureCore] at hs
  obtain ⟨⟨v, q'⟩, htk, hok⟩ := bind_eq_ok hs
  obtain ⟨hsum, hq'⟩ := Prod.mk.inj (Result.ok_injective hok)
  cases Sum.inr.inj hsum
  subst hq'
  obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htk
  exact ⟨v, t, rfl, rfl⟩

private theorem body_step_done_ne_inr {σ : Signature} {α : Type} {b : Body σ α}
    {f f₁ : b.Frame} {v : α} {q q₁ : Cursor σ}
    (hn : b.next f = .done v) (hs : b.step f q = ok (.inr f₁, q₁)) : False := by
  simp only [Body.step, hn, pureCore] at hs
  cases (Prod.mk.inj (Result.ok_injective hs)).1

private theorem body_step_stuck {σ : Signature} {α : Type} {b : Body σ α}
    {f f₁ : b.Frame} {q q₁ : Cursor σ} (hs : b.step f q = ok (.inr f₁, q₁)) :
    (∀ e, b.next f ≠ .fail e) ∧ (∀ e, b.next f ≠ .unwind e) ∧
    (∀ e, b.next f ≠ .abort e) ∧ (b.next f ≠ .diverge) := by
  refine ⟨fun e hn => ?_, fun e hn => ?_, fun e hn => ?_, fun hn => ?_⟩
  · simp [Body.step, hn] at hs
  · simp [Body.step, hn] at hs
  · simp [Body.step, hn] at hs
  · simp [Body.step, hn] at hs

/-- A successful evaluation preserves the result predicate when every consumed reply
satisfies the relation. The cursor may have an unused suffix. -/
theorem eval_relOK {σ : Signature} {α : Type} {b : Body σ α} {A R Q}
    (rel : Body.RelOK A R Q b) {q rest : Cursor σ} {x : α}
    (ev : b.eval b.entry q = ok (x, rest))
    (replies : AllReplies (fun r : ReplyAt σ => R r.site r.arg r.val) q) : Q x := by
  have reach : ∀ {f g : b.Frame} {q mid : Cursor σ}, StepsTo b.step f q g mid →
      Body.ReachesWith R b f →
      AllReplies (fun r : ReplyAt σ => R r.site r.arg r.val) q → Body.ReachesWith R b g := by
    intro f g q mid steps
    induction steps with
    | refl => exact fun hr _ => hr
    | @step f f₁ g q q₁ _ hs _ ih =>
      intro hr valid
      cases hnf : b.next f with
      | reduce fn =>
        have heq := (body_step_reduce hnf).symm.trans hs
        obtain ⟨hsum, hq⟩ := Prod.mk.inj (Result.ok_injective heq)
        cases Sum.inr.inj hsum
        subst hq
        exact ih (.reduce hr hnf) valid
      | read k a res =>
        obtain ⟨v, t, rfl, rfl⟩ := body_step_read_inv hnf hs
        exact ih (.read hr hnf (valid _ List.mem_cons_self)) (fun r h => valid r (List.mem_cons_of_mem _ h))
      | done _ => exact (body_step_done_ne_inr hnf hs).elim
      | fail e => exact ((body_step_stuck hs).1 e hnf).elim
      | unwind e => exact ((body_step_stuck hs).2.1 e hnf).elim
      | abort e => exact ((body_step_stuck hs).2.2.1 e hnf).elim
      | diverge => exact ((body_step_stuck hs).2.2.2 hnf).elim
  obtain ⟨g, steps, done⟩ := Body.eval_to_stepsTo b _ _ _ _ ev
  exact rel.2 g x (reach steps .entry replies) done

private theorem stepsTo_to_bodyPrefix_aux {α : Type} {b : Body Generated.signature α} :
    ∀ {f g : b.Frame} {q mid : Cursor Generated.signature},
      StepsTo b.step f q g mid → mid = [] →
      ∃ evs, evs.filterMap BindEvent.reply = q ∧ BodyPrefix b (.running f) evs (.running g) := by
  intro f g q mid h hmid
  induction h with
  | refl f _ => subst hmid; exact ⟨[], rfl, .stop _⟩
  | @step f f₁ g q q₁ _ hs _ ih =>
    obtain ⟨evs, hq, hp⟩ := ih hmid
    cases hnf : b.next f with
    | reduce fn =>
      have heq := (body_step_reduce hnf).symm.trans hs
      obtain ⟨hsum, hq1⟩ := Prod.mk.inj (Result.ok_injective heq)
      cases Sum.inr.inj hsum
      subst hq1
      exact ⟨evs, hq, .reduce hnf hp⟩
    | read k a res =>
      obtain ⟨v, t, rfl, rfl⟩ := body_step_read_inv hnf hs
      exact ⟨.enter t k a :: .leave ⟨k, a, v, t⟩ :: evs, by simp [List.filterMap, BindEvent.reply, hq],
        .enter hnf (.leave hnf hp)⟩
    | done _ => exact (body_step_done_ne_inr hnf hs).elim
    | fail e => exact ((body_step_stuck hs).1 e hnf).elim
    | unwind e => exact ((body_step_stuck hs).2.1 e hnf).elim
    | abort e => exact ((body_step_stuck hs).2.2.1 e hnf).elim
    | diverge => exact ((body_step_stuck hs).2.2.2 hnf).elim

theorem StepsTo.to_bodyPrefix {α : Type} {b : Body Generated.signature α}
    {f g : b.Frame} {q : Cursor Generated.signature}
    (h : StepsTo b.step f q g []) :
    ∃ evs, evs.filterMap BindEvent.reply = q ∧ BodyPrefix b (.running f) evs (.running g) :=
  stepsTo_to_bodyPrefix_aux h rfl

theorem Body.SameHistories.stepsTo_read {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b') {evs : List BindEvent} {f : b.Frame}
    {site : Generated.Site} {arg : Generated.Arg site} {res}
    (hpref : BodyPrefix b (.running b.entry) evs (.running f))
    (hnext : b.next f = .read site arg res) :
    ∃ (fr : b'.Frame) (res' : Generated.Reply site → b'.Frame),
      StepsTo b'.step b'.entry (evs.filterMap BindEvent.reply) fr [] ∧
      b'.next fr = .read site arg res' := by
  have hshows : b.Shows evs (.read site arg) :=
    ⟨f, hpref, .inl ⟨0, f, .refl f, by simp [hnext, Next.shown]⟩⟩
  obtain ⟨f', hp', hrest⟩ := (hsame evs (.read site arg)).mp hshows
  rcases hrest with ⟨n, g', hred, hsh⟩ | ⟨hne, -⟩
  · cases hnx : b'.next g' with
    | read s' a' r' =>
      simp only [hnx, Next.shown, Option.some.injEq] at hsh
      cases hsh
      have hpf : BodyPrefix b' (.running b'.entry) evs (.running g') :=
        (hp'.append hred.toPrefix).congr_events (by simp)
      have hst := BodyPrefix.to_stepsTo hpf []
      simp only [List.append_nil] at hst
      exact ⟨g', r', hst, hnx⟩
    | _ => simp [hnx, Next.shown] at hsh
  · cases hne

theorem Body.SameHistories.stepsTo_read_cursor {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b') {q : Cursor Generated.signature} {f : b.Frame}
    {site : Generated.Site} {arg : Generated.Arg site} {res}
    (hst : StepsTo b.step b.entry q f []) (hnext : b.next f = .read site arg res) :
    ∃ (fr : b'.Frame) (res' : Generated.Reply site → b'.Frame),
      StepsTo b'.step b'.entry q fr [] ∧ b'.next fr = .read site arg res' := by
  obtain ⟨evs, hq, hp⟩ := StepsTo.to_bodyPrefix hst
  obtain ⟨fr, res', hst', hnx'⟩ := Body.SameHistories.stepsTo_read hsame hp hnext
  rw [hq] at hst'
  exact ⟨fr, res', hst', hnx'⟩

theorem Body.SameHistories.finished_eval_eq {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b') {evs : List BindEvent} {v : α}
    (hfin : b.finished evs v) :
    b'.eval b'.entry (evs.filterMap BindEvent.reply) = ok (v, []) := by
  obtain ⟨f', hp', hdn'⟩ := (hsame.finished_iff).mp hfin
  have hst' := BodyPrefix.to_stepsTo hp' []
  simp only [List.append_nil] at hst'
  exact Body.stepsTo_to_eval b' hst' hdn'

theorem Body.SameHistories.eval_eq {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b') {q : Cursor Generated.signature} {v : α}
    (hev : b.eval b.entry q = ok (v, [])) :
    b'.eval b'.entry q = ok (v, []) := by
  obtain ⟨f, hst, hdn⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev
  obtain ⟨evs, hq, hp⟩ := StepsTo.to_bodyPrefix hst
  have hev' := Body.SameHistories.finished_eval_eq hsame ⟨f, hp, hdn⟩
  rwa [hq] at hev'

private theorem det_read_done_aux {σ : Signature} {α : Type} {b : Body σ α} :
    ∀ {f g₁ : b.Frame} {q m₁ : Cursor σ},
      StepsTo b.step f q g₁ m₁ → m₁ = [] →
      ∀ {g₂ : b.Frame} {m₂ : Cursor σ} {site : σ.Site} {arg : σ.Arg site} {res} {v : α},
      b.next g₁ = .read site arg res →
      StepsTo b.step f q g₂ m₂ → b.next g₂ = .done v → False := by
  intro f g₁ q m₁ h₁
  induction h₁ with
  | refl f q =>
    intro hmid g₂ m₂ site arg res v hr₁ h₂ hd₂
    subst hmid
    cases h₂ with
    | refl => rw [hr₁] at hd₂; cases hd₂
    | @step f f₂ g₂ q q₂ m₂ hs₂ h₂' =>
      obtain ⟨_, _, hq, _⟩ := body_step_read_inv hr₁ hs₂
      cases hq
  | @step f f₁ g₁ q q₁ mid hs₁ h₁' ih =>
    intro hmid g₂ m₂ site arg res v hr₁ h₂ hd₂
    cases h₂ with
    | refl => exact body_step_done_ne_inr hd₂ hs₁
    | @step _ f₂ _ _ q₂ _ hs₂ h₂' =>
      have heq := hs₁.symm.trans hs₂
      obtain ⟨hsum, hq⟩ := Prod.mk.inj (Result.ok_injective heq)
      cases Sum.inr.inj hsum
      subst hq
      exact ih hmid hr₁ h₂' hd₂

theorem StepsTo.det_read_done {σ : Signature} {α : Type} {b : Body σ α}
    {f g₁ g₂ : b.Frame} {q m₂ : Cursor σ} {site : σ.Site} {arg : σ.Arg site} {res} {v : α}
    (h₁ : StepsTo b.step f q g₁ []) (hr₁ : b.next g₁ = .read site arg res)
    (h₂ : StepsTo b.step f q g₂ m₂) (hd₂ : b.next g₂ = .done v) : False :=
  det_read_done_aux h₁ rfl hr₁ h₂ hd₂

private theorem det_prefix_aux {σ τ : Signature} {R : Type}
    {b : Body σ R} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} :
    ∀ {f f₁ : b.Frame} {cs₁ m₁ : Cursor σ},
      StepsTo b.step f cs₁ f₁ m₁ → m₁ = [] →
      ∀ {f₂ : b.Frame} {cs₂ : Cursor σ} {q used₁ used₂ : Cursor τ}
      {k₁ : σ.Site} {a₁ : σ.Arg k₁} {res₁ : σ.Reply k₁ → b.Frame} {g₁ : (op k₁ a₁).Frame}
      {s₁ : τ.Site} {sa₁ : τ.Arg s₁} {sr₁}
      {k₂ : σ.Site} {a₂ : σ.Arg k₂} {res₂ : σ.Reply k₂ → b.Frame} {g₂ : (op k₂ a₂).Frame}
      {s₂ : τ.Site} {sa₂ : τ.Arg s₂} {sr₂},
      b.next f₁ = .read k₁ a₁ res₁ →
      RealizedBy op q cs₁ used₁ →
      StepsTo (op k₁ a₁).step (op k₁ a₁).entry used₁ g₁ [] →
      (op k₁ a₁).next g₁ = .read s₁ sa₁ sr₁ →
      StepsTo b.step f cs₂ f₂ [] → b.next f₂ = .read k₂ a₂ res₂ →
      RealizedBy op q cs₂ used₂ →
      StepsTo (op k₂ a₂).step (op k₂ a₂).entry used₂ g₂ [] →
      (op k₂ a₂).next g₂ = .read s₂ sa₂ sr₂ →
      f₁ = f₂ ∧ used₁ = used₂ ∧ k₁ = k₂ ∧ HEq a₁ a₂ := by
  intro f f₁ cs₁ m₁ hst₁
  induction hst₁ with
  | refl f cs₁ =>
    intro hmid f₂ cs₂ q used₁ used₂ k₁ a₁ res₁ g₁ s₁ sa₁ sr₁ k₂ a₂ res₂ g₂ s₂ sa₂ sr₂
      hn₁ hreal₁ hop₁ hnr₁ hst₂ hn₂ hreal₂ hop₂ hnr₂
    subst hmid
    cases hreal₁ with
    | nil =>
      cases hst₂ with
      | refl =>
        cases hreal₂ with
        | nil =>
          have hEq := hn₁.symm.trans hn₂
          cases hEq
          exact ⟨rfl, rfl, rfl, HEq.rfl⟩
      | @step _ f₂' _ _ cs₂' _ hs₂ hst₂' =>
        obtain ⟨v₂, t₂, rfl, rfl⟩ := body_step_read_inv hn₁ hs₂
        cases hreal₂ with
        | cons hev₂ _ =>
          obtain ⟨g_done, hst_d, hd⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev₂
          exact (StepsTo.det_read_done hop₁ hnr₁ hst_d hd).elim
  | @step f f₁' _ cs₁ cs₁' _ hs₁ hst₁' ih =>
    intro hmid f₂ cs₂ q used₁ used₂ k₁ a₁ res₁ g₁ s₁ sa₁ sr₁ k₂ a₂ res₂ g₂ s₂ sa₂ sr₂
      hn₁ hreal₁ hop₁ hnr₁ hst₂ hn₂ hreal₂ hop₂ hnr₂
    cases hnf : b.next f with
    | reduce fn =>
      have hs₁' := (body_step_reduce hnf).symm.trans hs₁
      obtain ⟨hsum, hcs⟩ := Prod.mk.inj (Result.ok_injective hs₁')
      cases Sum.inr.inj hsum
      subst hcs
      cases hst₂ with
      | refl => rw [hnf] at hn₂; cases hn₂
      | @step _ f₂' _ _ cs₂' _ hs₂ hst₂' =>
        have hs₂' := (body_step_reduce hnf).symm.trans hs₂
        obtain ⟨hsum2, hcs2⟩ := Prod.mk.inj (Result.ok_injective hs₂')
        cases Sum.inr.inj hsum2
        subst hcs2
        exact ih hmid hn₁ hreal₁ hop₁ hnr₁ hst₂' hn₂ hreal₂ hop₂ hnr₂
    | read k a res =>
      obtain ⟨v₁, t₁, rfl, rfl⟩ := body_step_read_inv hnf hs₁
      cases hreal₁ with
      | cons hev₁ hreal₁' =>
        cases hst₂ with
        | refl =>
          cases hreal₂ with
          | nil =>
            have hEq := hnf.symm.trans hn₂
            cases hEq
            obtain ⟨g_done, hst_d, hd⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev₁
            exact (StepsTo.det_read_done hop₂ hnr₂ hst_d hd).elim
        | @step _ f₂' _ _ cs₂' _ hs₂ hst₂' =>
          obtain ⟨v₂, t₂, rfl, rfl⟩ := body_step_read_inv hnf hs₂
          cases hreal₂ with
          | cons hev₂ hreal₂' =>
            have hv := Result.ok_injective (hev₁.symm.trans hev₂)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
            exact ih hmid hn₁ hreal₁' hop₁ hnr₁ hst₂' hn₂ hreal₂' hop₂ hnr₂
    | done _ => exact (body_step_done_ne_inr hnf hs₁).elim
    | fail e => exact ((body_step_stuck hs₁).1 e hnf).elim
    | unwind e => exact ((body_step_stuck hs₁).2.1 e hnf).elim
    | abort e => exact ((body_step_stuck hs₁).2.2.1 e hnf).elim
    | diverge => exact ((body_step_stuck hs₁).2.2.2 hnf).elim

theorem RealizedBy.det_prefix {σ τ : Signature} {R : Type}
    {b : Body σ R} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {f f₁ f₂ : b.Frame} {cs₁ cs₂ : Cursor σ} {q used₁ used₂ : Cursor τ}
    {k₁ : σ.Site} {a₁ : σ.Arg k₁} {res₁ : σ.Reply k₁ → b.Frame} {g₁ : (op k₁ a₁).Frame}
    {s₁ : τ.Site} {sa₁ : τ.Arg s₁} {sr₁}
    {k₂ : σ.Site} {a₂ : σ.Arg k₂} {res₂ : σ.Reply k₂ → b.Frame} {g₂ : (op k₂ a₂).Frame}
    {s₂ : τ.Site} {sa₂ : τ.Arg s₂} {sr₂}
    (hst₁ : StepsTo b.step f cs₁ f₁ []) (hn₁ : b.next f₁ = .read k₁ a₁ res₁)
    (hreal₁ : RealizedBy op q cs₁ used₁)
    (hop₁ : StepsTo (op k₁ a₁).step (op k₁ a₁).entry used₁ g₁ [])
    (hnr₁ : (op k₁ a₁).next g₁ = .read s₁ sa₁ sr₁)
    (hst₂ : StepsTo b.step f cs₂ f₂ []) (hn₂ : b.next f₂ = .read k₂ a₂ res₂)
    (hreal₂ : RealizedBy op q cs₂ used₂)
    (hop₂ : StepsTo (op k₂ a₂).step (op k₂ a₂).entry used₂ g₂ [])
    (hnr₂ : (op k₂ a₂).next g₂ = .read s₂ sa₂ sr₂) :
    f₁ = f₂ ∧ used₁ = used₂ ∧ k₁ = k₂ ∧ HEq a₁ a₂ :=
  det_prefix_aux hst₁ rfl hn₁ hreal₁ hop₁ hnr₁ hst₂ hn₂ hreal₂ hop₂ hnr₂

private theorem RealizedBy.truncate_suffix {σ τ : Signature}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} :
    ∀ {q mid suf : Cursor τ} {cs : Cursor σ},
      RealizedBy op q cs mid →
      ∃ pre, q = pre ++ mid ∧ RealizedBy op (pre ++ suf) cs suf := by
  intro q mid suf cs h
  induction h with
  | nil => exact ⟨[], rfl, .nil _⟩
  | @cons k a v t cs q m₁ mid hev _ ih =>
    obtain ⟨pre₁, hq1, hev₁⟩ := Body.eval_truncate _ hev
    obtain ⟨pre₂, hm1, hreal₂⟩ := ih
    have hev₁' : (op k a).eval (op k a).entry (pre₁ ++ (pre₂ ++ suf)) = ok (v, pre₂ ++ suf) := by
      obtain ⟨g, hst, hdn⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev₁
      have hst' := StepsTo.append_right hst (pre₂ ++ suf)
      simp only [List.nil_append] at hst'
      exact Body.stepsTo_to_eval _ hst' hdn
    exact ⟨pre₁ ++ pre₂, by rw [hq1, hm1, List.append_assoc],
      .cons (by simpa [List.append_assoc] using hev₁') hreal₂⟩

/-- A `StepsTo` that reaches a read of `r` inside an `eval` segment `q = pre₁ ++ r :: suf`
stops at a read frame on `pre₁`. -/
private theorem eval_split_at_mem_aux {σ : Signature} {α : Type} {b : Body σ α} :
    ∀ {f g : b.Frame} {q mid : Cursor σ},
      StepsTo b.step f q g mid → mid = [] →
      ∀ pre₁ r suf, q = pre₁ ++ r :: suf →
      ∃ fr res, StepsTo b.step f pre₁ fr [] ∧ b.next fr = .read r.site r.arg res := by
  intro f g q mid h
  induction h with
  | refl f _ =>
    intro hmid pre₁ r suf hq
    subst hmid
    cases pre₁ <;> cases hq
  | @step f f₁ g q q₁ _ hs _ ih =>
    intro hmid pre₁ r suf hq
    cases hnf : b.next f with
    | reduce fn =>
      have heq := (body_step_reduce hnf).symm.trans hs
      obtain ⟨hsum, hq1⟩ := Prod.mk.inj (Result.ok_injective heq)
      cases Sum.inr.inj hsum; subst hq1
      obtain ⟨fr, res, hst, hnr⟩ := ih hmid pre₁ r suf hq
      exact ⟨fr, res, .step (body_step_reduce hnf) hst, hnr⟩
    | read k a res =>
      obtain ⟨v, t, rfl, rfl⟩ := body_step_read_inv hnf hs
      cases pre₁ with
      | nil =>
        cases hq
        exact ⟨f, res, .refl f [], hnf⟩
      | cons e ps =>
        cases hq
        obtain ⟨fr, res', hst, hnr⟩ := ih hmid ps r suf rfl
        have hst0 : b.step f (⟨k, a, v, t⟩ :: ps) = ok (.inr (res v), ps) := by
          simp [Body.step, hnf, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]
        exact ⟨fr, res', .step hst0 hst, hnr⟩
    | done _ => exact (body_step_done_ne_inr hnf hs).elim
    | fail e => exact ((body_step_stuck hs).1 e hnf).elim
    | unwind e => exact ((body_step_stuck hs).2.1 e hnf).elim
    | abort e => exact ((body_step_stuck hs).2.2.1 e hnf).elim
    | diverge => exact ((body_step_stuck hs).2.2.2 hnf).elim

private theorem eval_split_at_mem {σ : Signature} {α : Type} {b : Body σ α}
    {f g : b.Frame} {q : Cursor σ} (h : StepsTo b.step f q g [])
    (pre₁ : Cursor σ) (r : ReplyAt σ) (suf : Cursor σ) (hq : q = pre₁ ++ r :: suf) :
    ∃ fr res, StepsTo b.step f pre₁ fr [] ∧ b.next fr = .read r.site r.arg res :=
  eval_split_at_mem_aux h rfl pre₁ r suf hq

/-! ### 2. Fine cursor contracts, allocation tags, and expansion transport -/

/-- Fine-cursor contract satisfied by every `.returnSite` emitted in a replay prefix.
Every tag-lookup clause uses existential tags so `ReplyPageOK` is unconditionally covariant
in `PageTags.Le`. -/
def ReplyPageOK (tags : PageTags) (r : ReplyAt Generated.signature) : Prop :=
  match r with
  | ⟨.exclusive _, arg, reply, _⟩ => ArcReplyOK arg reply
  | ⟨.mutexLock (.residents k), arg, .Ok g, _⟩ =>
      g.cell = arg.cell ∧
      ∃ img, tags.resTag arg.cell = some (k, img) ∧ ResidentsParkedOK k img g.val
  | ⟨.onceLockGetOrInit k .super, (ol, _), sub, _⟩ =>
      ∃ img si, tags.superTag ol.cell = some (k, img, si) ∧
        ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)
  | ⟨.onceLockGetOrInit k .page, (_, (c, page)), vals, _⟩ =>
      DecodedPageOK k c.image page.val vals
  | ⟨.onceLockGetMut k, ol, (opt, back), _⟩ =>
      back = (fun _ => ol) ∧
      ∃ img si, tags.superTag ol.cell = some (k, img, si) ∧
        ∀ sub, opt = some sub →
          ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, img, si * 64 + j)
  | ⟨.onceLockTake k, ol, (opt, ol'), _⟩ =>
      ol' = ol ∧
      ∃ img pg, tags.pageTag ol.cell = some (k, img, pg) ∧
        ∀ vals, opt = some vals → DecodedPageOK k img pg vals
  | ⟨.onceLockGetMutBack _, (back, opt), ol', _⟩ =>
      ol' = back opt
  | ⟨.recv kind, _, .Ok msg, _⟩ => MsgOK (PagesValid tags) kind msg
  | ⟨.send .task, (_, task), .Err back, _⟩ => back = task
  | ⟨.catchWorker_parse_worker_entry_0, _, (.Ok v, _), _⟩ =>
      CatchOkValOK (PagesValid tags) .workerCursor v
  | ⟨.catchWorker_parse_worker_entry_1, _, (.Ok v, _), _⟩ =>
      CatchOkValOK (PagesValid tags) .workerShared v
  | ⟨.catchWorker_parse_Input_recheck_0, _, (.Ok v, _), _⟩ =>
      CatchOkValOK (PagesValid tags) .recheck v
  | _ => True

theorem ReplyPageOK.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) :
    ∀ {r : ReplyAt Generated.signature}, ReplyPageOK t₁ r → ReplyPageOK t₂ r
  | ⟨.exclusive _, _, _, _⟩, h => h
  | ⟨.mutexLock (.residents _), _, .Ok _, _⟩, ⟨hc, img, ht, hok⟩ =>
      ⟨hc, img, hle.1 _ _ ht, hok⟩
  | ⟨.mutexLock (.residents _), _, .Err _, _⟩, _ => trivial
  | ⟨.mutexLock .idle, _, _, _⟩, _ => trivial
  | ⟨.mutexLock .claimQueue, _, _, _⟩, _ => trivial
  | ⟨.mutexLock .handle, _, _, _⟩, _ => trivial
  | ⟨.mutexLock .staging, _, _, _⟩, _ => trivial
  | ⟨.onceLockGetOrInit _ .super, _, _, _⟩, ⟨img, si, ht, hsub⟩ =>
      ⟨img, si, hle.2.1 _ _ ht, fun j hj => hle.2.2 _ _ (hsub j hj)⟩
  | ⟨.onceLockGetOrInit _ .page, _, _, _⟩, h => h
  | ⟨.onceLockGetMut _, _, _, _⟩, ⟨hb, img, si, ht, hsub⟩ =>
      ⟨hb, img, si, hle.2.1 _ _ ht, fun sub hopt j hj => hle.2.2 _ _ (hsub sub hopt j hj)⟩
  | ⟨.onceLockTake _, _, _, _⟩, ⟨hol, img, pg, ht, hdec⟩ =>
      ⟨hol, img, pg, hle.2.2 _ _ ht, hdec⟩
  | ⟨.onceLockGetMutBack _, _, _, _⟩, h => h
  | ⟨.recv _, _, .Ok _, _⟩, h => MsgOK.mono (PagesValid.mono hle) h
  | ⟨.recv _, _, .Err _, _⟩, _ => trivial
  | ⟨.send .task, _, .Err _, _⟩, h => h
  | ⟨.send .task, _, .Ok _, _⟩, _ => trivial
  | ⟨.send .result, _, _, _⟩, _ => trivial
  | ⟨.catchWorker_parse_worker_entry_0, _, (.Ok _, _), _⟩, h =>
      CatchOkValOK.mono (PagesValid.mono hle) (k := .workerCursor) h
  | ⟨.catchWorker_parse_worker_entry_0, _, (.Err _, _), _⟩, _ => trivial
  | ⟨.catchWorker_parse_worker_entry_1, _, (.Ok _, _), _⟩, h =>
      CatchOkValOK.mono (PagesValid.mono hle) (k := .workerShared) h
  | ⟨.catchWorker_parse_worker_entry_1, _, (.Err _, _), _⟩, _ => trivial
  | ⟨.catchWorker_parse_Input_recheck_0, _, (.Ok _, _), _⟩, h =>
      CatchOkValOK.mono (PagesValid.mono hle) (k := .recheck) h
  | ⟨.catchWorker_parse_Input_recheck_0, _, (.Err _, _), _⟩, _ => trivial
  | ⟨.localKeyGet, _, _, _⟩, _ => trivial
  | ⟨.atomicUpdate, _, _, _⟩, _ => trivial
  | ⟨.atomicBoolLoad, _, _, _⟩, _ => trivial
  | ⟨.mappedAligned, _, _, _⟩, _ => trivial
  | ⟨.arcStrongCount _, _, _, _⟩, _ => trivial
  | ⟨.arcPtrEqImage, _, _, _⟩, _ => trivial
  | ⟨.vecCapacity _, _, _, _⟩, _ => trivial
  | ⟨.hintTailCapacity, _, _, _⟩, _ => trivial
  | ⟨.cacheCapacity, _, _, _⟩, _ => trivial
  | ⟨.verifierAcquire, _, _, _⟩, _ => trivial
  | ⟨.verifierExchange, _, _, _⟩, _ => trivial
  | ⟨.verifierFinish, _, _, _⟩, _ => trivial
  | ⟨.storeSize, _, _, _⟩, _ => trivial
  | ⟨.decodedBytes _, _, _, _⟩, _ => trivial
  | ⟨.onceLockNew _ _, _, _, _⟩, _ => trivial
  | ⟨.mutexNew _, _, _, _⟩, _ => trivial
  | ⟨.mutexUnlock _, _, _, _⟩, _ => trivial
  | ⟨.mutexIntoInner, _, _, _⟩, _ => trivial
  | ⟨.channelNew _, _, _, _⟩, _ => trivial
  | ⟨.senderClone _, _, _, _⟩, _ => trivial
  | ⟨.spawn, _, _, _⟩, _ => trivial
  | ⟨.processId, _, _, _⟩, _ => trivial
  | ⟨.fileOpen, _, _, _⟩, _ => trivial
  | ⟨.fileSyncAll, _, _, _⟩, _ => trivial
  | ⟨.fsRename, _, _, _⟩, _ => trivial
  | ⟨.removeFile, _, _, _⟩, _ => trivial
  | ⟨.bufNew, _, _, _⟩, _ => trivial
  | ⟨.bufWriteAll, _, _, _⟩, _ => trivial
  | ⟨.bufFlush, _, _, _⟩, _ => trivial
  | ⟨.bufSeek, _, _, _⟩, _ => trivial
  | ⟨.bufStreamPosition, _, _, _⟩, _ => trivial
  | ⟨.bufIntoInner, _, _, _⟩, _ => trivial

/-- Every reply in a fine cursor obeys `ReplyPageOK tags`. -/
def CursorPageOK (tags : PageTags) (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q, ReplyPageOK tags r

theorem CursorPageOK.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {q : Cursor Generated.signature}
    (h : CursorPageOK t₁ q) : CursorPageOK t₂ q :=
  fun r hr => (h r hr).mono hle

theorem CursorPageOK.subset {tags : PageTags} {q₁ q₂ : Cursor Generated.signature}
    (h : CursorPageOK tags q₂) (hsub : ∀ r ∈ q₁, r ∈ q₂) : CursorPageOK tags q₁ :=
  fun r hr => h r (hsub r hr)

theorem CursorPageOK.toTrimCursorOK {tags : PageTags} {k : PageRecordKind}
    {q : Cursor Generated.signature} (h : CursorPageOK tags q) : TrimCursorOK tags k q := by
  refine ⟨?_, ?_, ?_⟩
  · intro ol opt back t hmem
    obtain ⟨hb, img, si, ht, hsub⟩ := h _ hmem
    refine ⟨hb, ⟨img, si, ht⟩, fun sub img' si' hopt ht' => ?_⟩
    rw [ht] at ht'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj ht')).2
    exact hsub sub hopt
  · intro ol1 opt ol1' t hmem
    obtain ⟨hol, img, pg, ht, hdec⟩ := h _ hmem
    refine ⟨hol, fun vals img' pg' hopt ht' => ?_⟩
    rw [ht] at ht'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj ht')).2
    exact hdec vals hopt
  · intro back opt ol' t hmem
    exact h _ hmem

theorem CursorPageOK.toSendTaskReplyOK {tags : PageTags} {q : Cursor Generated.signature}
    (h : CursorPageOK tags q) : SendTaskReplyOK q :=
  fun _ _ _ _ hmem => h _ hmem

theorem CursorPageOK.mutexLock_of_cache {tags : PageTags} {k : PageRecordKind}
    {q : Cursor Generated.signature} (h : CursorPageOK tags q)
    {c : storage.page_cache.Cache k.Elem} (hc : CacheTagged tags c) :
    ∀ g₀ t, ⟨.mutexLock (.residents k), c.residents, .Ok g₀, t⟩ ∈ q →
      g₀.cell = c.residents.cell ∧ ResidentsParkedOK k c.image g₀.val := by
  intro g₀ t hmem
  obtain ⟨k', hk'⟩ := hc.1
  obtain ⟨hcell, img, htag, hok⟩ := h _ hmem
  rw [hk'] at htag
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj htag)
  exact ⟨hcell, hok⟩

theorem CursorPageOK.exclusive_ok {tags : PageTags} {k : OpeningArc}
    {q : Cursor Generated.signature} (h : CursorPageOK tags q)
    {a : Generated.Arg (.exclusive k)} :
    ∀ reply t, ⟨.exclusive k, a, reply, t⟩ ∈ q → ArcReplyOK a reply :=
  fun _ _ hmem => h _ hmem

/-- Allocation-tag invariant for one returning fine run of `Twin.fineOp key arg` on `q_op`. -/
def OpAllocOK (tags : PageTags) (key : PureSite) (arg : PureSite.Arg key)
    (q_op : Cursor Generated.signature) : Prop :=
  match key, arg with
  | .pagesNew k, (img, _) =>
      (∀ a m t suf, q_op = ⟨.mutexNew (.residents k), a, m, t⟩ :: suf →
        tags.resTag m.cell = some (k, img)) ∧
      (∀ pre₁ ol t suf, q_op = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
        tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁))
  | .pagesRenewed k, p =>
      (∀ a m t suf, q_op = ⟨.mutexNew (.residents k), a, m, t⟩ :: suf →
        tags.resTag m.cell = some (k, p.cache.image)) ∧
      (∀ pre₁ ol t suf, q_op = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
        tags.superTag ol.cell = some (k, p.cache.image, countOnceLockNew k .super pre₁))
  | _, _ => True

/-- Every returning fine run of `Twin.fineOp key arg` on a cursor satisfying `CursorPageOK` and
`OpAllocOK` produces a reply satisfying `R_coarse (PagesValid tags) key arg ret`. -/
theorem fineOp_eval_R_coarse (tags : PageTags) {key : PureSite} {arg : PureSite.Arg key}
    {q_op : Cursor Generated.signature} {ret : PureSite.Reply key}
    (hA : A_coarse (PagesValid tags) key arg)
    (hcur : CursorPageOK tags q_op)
    (halloc : OpAllocOK tags key arg q_op)
    (hev : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q_op = ok (ret, [])) :
    R_coarse (PagesValid tags) key arg ret := by
  cases key with
  | handleWait =>
    obtain ⟨_, _, _, _, rfl, _⟩ := handleWait_fine hev
    cases ret with
    | Err _ => trivial
    | Ok val => exact hcur _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | catchWorker ck =>
    obtain ⟨t, rfl⟩ := catchWorker_fine ck hev
    rcases ret with ⟨r_res, prog⟩
    cases ck with
    | workerCursor =>
      cases r_res with
      | Err _ => trivial
      | Ok v => exact hcur _ List.mem_cons_self
    | workerShared =>
      cases r_res with
      | Err _ => trivial
      | Ok v => exact hcur _ List.mem_cons_self
    | recheck =>
      cases r_res with
      | Err _ => trivial
      | Ok v => exact hcur _ List.mem_cons_self
  | arcGetMut kind =>
    cases kind <;> (obtain ⟨t', rfl⟩ := EndStatement.gread_ok hev) <;> exact hcur _ List.mem_cons_self
  | pagesNew k =>
    obtain ⟨img, len⟩ := arg
    exact pagesNew_eval k hev halloc.1 halloc.2
  | pagesRenewed k =>
    exact pagesRenewed_eval k hev halloc.1 halloc.2
  | pagesShare k =>
    have heq := pagesShare_eval k hev
    rw [heq]; exact hA
  | pagesTrim k =>
    obtain ⟨p, lim⟩ := arg
    exact (pagesTrim_eval tags k hA (hcur.exclusive_ok (k := .pageCache k))
      (fun g₀ t hm => (hcur.mutexLock_of_cache hA g₀ t hm).2) hcur.toTrimCursorOK hev).2
  | _ => trivial

def ExpandAllocTag (tags : PageTags) (key : PureSite) (arg : PureSite.Arg key)
    (used : Cursor Generated.signature) (r : ReplyAt Generated.signature) : Prop :=
  match key, arg, r with
  | .pagesNew k, (img, _), ⟨.mutexNew (.residents k'), _, m, _⟩ =>
      k' = k → tags.resTag m.cell = some (k, img)
  | .pagesRenewed k, p, ⟨.mutexNew (.residents k'), _, m, _⟩ =>
      k' = k → tags.resTag m.cell = some (k, p.cache.image)
  | .pagesNew k, (img, _), ⟨.onceLockNew k' .super, _, ol, _⟩ =>
      k' = k → tags.superTag ol.cell = some (k, img, countOnceLockNew k .super used)
  | .pagesRenewed k, p, ⟨.onceLockNew k' .super, _, ol, _⟩ =>
      k' = k → tags.superTag ol.cell = some (k, p.cache.image, countOnceLockNew k .super used)
  | _, _, _ => True

/-- Allocation-tag invariant at one fine reply `r` immediately following prefix `q_pre` of an
expanded coarse body `b`. -/
def ExpandAllocAt (tags : PageTags) {α : Type} (b : Body pureSignature α)
    (q_pre : Cursor Generated.signature) (r : ReplyAt Generated.signature) : Prop :=
  ∀ (key : PureSite) (arg : PureSite.Arg key) (cs : Cursor pureSignature)
    (f' : b.Frame) (resume : PureSite.Reply key → b.Frame)
    (used : Cursor Generated.signature) (g : (Twin.fineOp key arg).Frame) (res),
    StepsTo b.step b.entry cs f' [] →
    b.next f' = .read key arg resume →
    RealizedBy Twin.fineOp q_pre cs used →
    StepsTo (Twin.fineOp key arg).step (Twin.fineOp key arg).entry used g [] →
    (Twin.fineOp key arg).next g = .read r.site r.arg res →
    ExpandAllocTag tags key arg used r

theorem ExpandAllocAt.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {α : Type} {b : Body pureSignature α}
    {q_pre : Cursor Generated.signature} {r : ReplyAt Generated.signature}
    (h : ExpandAllocAt t₁ b q_pre r) : ExpandAllocAt t₂ b q_pre r := by
  intro key arg cs f' resume used g res hst hn hreal hop hnr
  have h1 := h key arg cs f' resume used g res hst hn hreal hop hnr
  cases key with
  | pagesNew k =>
    obtain ⟨img, len⟩ := arg
    cases r with
    | mk site sarg sval stk =>
      cases site with
      | mutexNew m =>
        cases m with
        | residents k' => intro hk; exact hle.1 _ _ (h1 hk)
        | _ => trivial
      | onceLockNew k' lv =>
        cases lv with
        | super => intro hk; exact hle.2.1 _ _ (h1 hk)
        | page => trivial
      | _ => trivial
  | pagesRenewed k =>
    cases r with
    | mk site sarg sval stk =>
      cases site with
      | mutexNew m =>
        cases m with
        | residents k' => intro hk; exact hle.1 _ _ (h1 hk)
        | _ => trivial
      | onceLockNew k' lv =>
        cases lv with
        | super => intro hk; exact hle.2.1 _ _ (h1 hk)
        | page => trivial
      | _ => trivial
  | _ => trivial

/-- Every reply in `q` obeys `ExpandAllocAt` for its preceding prefix. -/
def ExpandAllocOK (tags : PageTags) {α : Type} (b : Body pureSignature α)
    (q : Cursor Generated.signature) : Prop :=
  ∀ q_pre r q_suf, q = q_pre ++ r :: q_suf → ExpandAllocAt tags b q_pre r

theorem ExpandAllocOK.nil (tags : PageTags) {α : Type} (b : Body pureSignature α) :
    ExpandAllocOK tags b [] := by
  intro q_pre r q_suf h; cases q_pre <;> cases h

theorem ExpandAllocOK.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {α : Type} {b : Body pureSignature α}
    {q : Cursor Generated.signature} (h : ExpandAllocOK t₁ b q) : ExpandAllocOK t₂ b q :=
  fun q_pre r q_suf hq => (h q_pre r q_suf hq).mono hle

theorem ExpandAllocOK.of_prefix {tags : PageTags} {α : Type} {b : Body pureSignature α}
    {q₁ q₂ : Cursor Generated.signature} (h : ExpandAllocOK tags b (q₁ ++ q₂)) :
    ExpandAllocOK tags b q₁ := by
  intro q_pre r q_suf hq
  exact h q_pre r (q_suf ++ q₂) (by rw [hq, List.append_assoc]; rfl)

private theorem append_singleton_eq_append_cons {α : Type} {q pre suf : List α} {r r' x : α}
    (h : q ++ [r] = pre ++ r' :: (suf ++ [x])) :
    q = pre ++ r' :: suf ∧ r = x := by
  have h' : q ++ [r] = (pre ++ r' :: suf) ++ [x] := by simp [List.append_assoc, h]
  exact ⟨(List.append_inj_left' h' rfl), (List.cons.inj (List.append_inj_right' h' rfl)).1⟩

theorem ExpandAllocOK.snoc {tags : PageTags} {α : Type} {b : Body pureSignature α}
    {q : Cursor Generated.signature} {r : ReplyAt Generated.signature}
    (hq : ExpandAllocOK tags b q) (hr : ExpandAllocAt tags b q r) :
    ExpandAllocOK tags b (q ++ [r]) := by
  intro q_pre r' q_suf heq
  cases hlast : q_suf.reverse with
  | nil =>
    have hsuf : q_suf = [] := List.reverse_eq_nil_iff.mp hlast
    subst hsuf
    have ⟨hpair, hr'⟩ : q = q_pre ∧ r = r' := by simpa [List.append_assoc] using heq
    subst hpair; subst hr'
    exact hr
  | cons x xs =>
    have hsuf : q_suf = xs.reverse ++ [x] := by
      rw [← List.reverse_reverse q_suf, hlast]; simp
    rw [hsuf] at heq
    obtain ⟨hq_eq, _⟩ := append_singleton_eq_append_cons heq
    exact hq q_pre r' xs.reverse hq_eq

private theorem RealizedBy.append {σ τ : Signature}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} :
    ∀ {q m₁ m₂ : Cursor τ} {cs₁ cs₂ : Cursor σ},
      RealizedBy op q cs₁ m₁ → RealizedBy op m₁ cs₂ m₂ → RealizedBy op q (cs₁ ++ cs₂) m₂ := by
  intro q m₁ m₂ cs₁ cs₂ h₁ h₂
  induction h₁ with
  | nil => exact h₂
  | cons hev _ ih => exact .cons hev (ih h₂)

private theorem opAllocOK_of_expandAllocOK {tags : PageTags} {α : Type} {b : Body pureSignature α}
    {q_before q_op q_after : Cursor Generated.signature}
    {cs_before : Cursor pureSignature} {f : b.Frame} {key : PureSite} {arg : PureSite.Arg key}
    {resume : PureSite.Reply key → b.Frame} {ret : PureSite.Reply key}
    (halloc : ExpandAllocOK tags b (q_before ++ q_op ++ q_after))
    (hst_b : StepsTo b.step b.entry cs_before f [])
    (hn : b.next f = .read key arg resume)
    (hreal_b : RealizedBy Twin.fineOp q_before cs_before [])
    (hev_op : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q_op = ok (ret, [])) :
    OpAllocOK tags key arg q_op := by
  obtain ⟨g_done, hst_op, _⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev_op
  have hreal_pre : ∀ pre₁ : Cursor Generated.signature,
      RealizedBy Twin.fineOp (q_before ++ pre₁) cs_before pre₁ := by
    intro pre₁
    obtain ⟨pre0, hq0, hr0⟩ := RealizedBy.truncate_suffix (suf := pre₁) hreal_b
    rw [List.append_nil] at hq0
    rw [hq0]; exact hr0
  cases key with
  | pagesNew k =>
    obtain ⟨img, len⟩ := arg
    refine ⟨?_, ?_⟩
    · intro a m t suf hq_op
      obtain ⟨fr, res, hst_r, hnr⟩ := eval_split_at_mem hst_op [] ⟨.mutexNew (.residents k), a, m, t⟩ suf hq_op
      have hat := halloc q_before ⟨.mutexNew (.residents k), a, m, t⟩ (suf ++ q_after)
        (by rw [hq_op]; simp [List.append_assoc])
      exact hat (.pagesNew k) (img, len) cs_before f resume [] fr res
        hst_b hn (by simpa using hreal_pre []) hst_r hnr rfl
    · intro pre₁ ol t suf hq_op
      obtain ⟨fr, res, hst_r, hnr⟩ := eval_split_at_mem hst_op pre₁ ⟨.onceLockNew k .super, (), ol, t⟩ suf hq_op
      have hat := halloc (q_before ++ pre₁) ⟨.onceLockNew k .super, (), ol, t⟩ (suf ++ q_after)
        (by rw [hq_op]; simp [List.append_assoc])
      exact hat (.pagesNew k) (img, len) cs_before f resume pre₁ fr res
        hst_b hn (hreal_pre pre₁) hst_r hnr rfl
  | pagesRenewed k =>
    refine ⟨?_, ?_⟩
    · intro a m t suf hq_op
      obtain ⟨fr, res, hst_r, hnr⟩ := eval_split_at_mem hst_op [] ⟨.mutexNew (.residents k), a, m, t⟩ suf hq_op
      have hat := halloc q_before ⟨.mutexNew (.residents k), a, m, t⟩ (suf ++ q_after)
        (by rw [hq_op]; simp [List.append_assoc])
      exact hat (.pagesRenewed k) arg cs_before f resume [] fr res
        hst_b hn (by simpa using hreal_pre []) hst_r hnr rfl
    · intro pre₁ ol t suf hq_op
      obtain ⟨fr, res, hst_r, hnr⟩ := eval_split_at_mem hst_op pre₁ ⟨.onceLockNew k .super, (), ol, t⟩ suf hq_op
      have hat := halloc (q_before ++ pre₁) ⟨.onceLockNew k .super, (), ol, t⟩ (suf ++ q_after)
        (by rw [hq_op]; simp [List.append_assoc])
      exact hat (.pagesRenewed k) arg cs_before f resume pre₁ fr res
        hst_b hn (hreal_pre pre₁) hst_r hnr rfl
  | _ => trivial

/-- Core induction: every coarse `StepsTo` realized by `Twin.fineOp` on a prefix of a
`CursorPageOK` + `ExpandAllocOK` fine cursor stays inside `Body.ReachesWith (R_coarse (PagesValid tags))`. -/
private theorem stepsTo_realized_reachesWith_aux {tags : PageTags} {α : Type} {Q : α → Prop}
    {b : Body pureSignature α}
    (hb : Body.RelOK (A_coarse (PagesValid tags)) (R_coarse (PagesValid tags)) Q b) :
    ∀ {f f' : b.Frame} {cs mid : Cursor pureSignature},
      StepsTo b.step f cs f' mid → mid = [] →
      ∀ {cs_before : Cursor pureSignature}
      {q_before q_rem used : Cursor Generated.signature},
      CursorPageOK tags (q_before ++ q_rem) →
      ExpandAllocOK tags b (q_before ++ q_rem) →
      Body.ReachesWith (R_coarse (PagesValid tags)) b f →
      StepsTo b.step b.entry cs_before f [] →
      RealizedBy Twin.fineOp q_before cs_before [] →
      RealizedBy Twin.fineOp q_rem cs used →
      Body.ReachesWith (R_coarse (PagesValid tags)) b f' ∧ used <:+ q_rem := by
  intro f f' cs mid hst
  induction hst with
  | refl f cs =>
    intro hmid cs_before q_before q_rem used hcur halloc hr hst_b hreal_b hreal
    subst hmid
    cases hreal with
    | nil => exact ⟨hr, List.suffix_refl _⟩
  | @step f f₁ f' cs cs₁ _ hs hst' ih =>
    intro hmid cs_before q_before q_rem used hcur halloc hr hst_b hreal_b hreal
    cases hnf : b.next f with
    | reduce fn =>
      have heq := (body_step_reduce hnf).symm.trans hs
      obtain ⟨hsum, hcs⟩ := Prod.mk.inj (Result.ok_injective heq)
      cases Sum.inr.inj hsum; subst hcs
      have hst_b' : StepsTo b.step b.entry cs_before f₁ [] :=
        StepsTo.trans hst_b (.step (body_step_reduce hnf) (.refl f₁ []))
      exact ih hmid hcur halloc (.reduce hr hnf) hst_b' hreal_b hreal
    | read k a res =>
      obtain ⟨v, t, rfl, rfl⟩ := body_step_read_inv hnf hs
      cases hreal with
      | cons hev_op hreal' =>
        rename_i m₁
        obtain ⟨q_op, hq_rem, hev_op0⟩ := Body.eval_truncate _ hev_op
        have hA : A_coarse (PagesValid tags) k a := hb.1 f k a res hr hnf
        have hcur_op : CursorPageOK tags q_op :=
          hcur.subset (fun r hm => by rw [hq_rem]; exact List.mem_append_right _ (List.mem_append_left _ hm))
        have halloc' : ExpandAllocOK tags b (q_before ++ q_op ++ m₁) := by
          simpa [hq_rem, List.append_assoc] using halloc
        have hop_alloc : OpAllocOK tags k a q_op :=
          opAllocOK_of_expandAllocOK halloc' hst_b hnf hreal_b hev_op0
        have hR : R_coarse (PagesValid tags) k a v :=
          fineOp_eval_R_coarse tags hA hcur_op hop_alloc hev_op0
        have hst_step : b.step f [⟨k, a, v, t⟩] = ok (.inr (res v), []) := by
          simp [Body.step, hnf, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]
        have hst_b' : StepsTo b.step b.entry (cs_before ++ [⟨k, a, v, t⟩]) (res v) [] :=
          StepsTo.trans (StepsTo.append_right hst_b [⟨k, a, v, t⟩]) (.step hst_step (.refl _ []))
        have hreal_b' : RealizedBy Twin.fineOp (q_before ++ q_op) (cs_before ++ [⟨k, a, v, t⟩]) [] := by
          obtain ⟨pre0, hq0, hr0⟩ := RealizedBy.truncate_suffix (suf := q_op) hreal_b
          rw [List.append_nil] at hq0
          rw [← hq0] at hr0
          exact RealizedBy.append hr0 (.cons hev_op0 (.nil []))
        have hcur' : CursorPageOK tags ((q_before ++ q_op) ++ m₁) := by
          simpa [hq_rem, List.append_assoc] using hcur
        obtain ⟨hr', hsuf'⟩ := ih hmid hcur' (by simpa [List.append_assoc] using halloc')
          (.read hr hnf hR) hst_b' hreal_b' hreal'
        exact ⟨hr', hsuf'.trans (by rw [hq_rem]; exact List.suffix_append _ _)⟩
    | done _ => exact (body_step_done_ne_inr hnf hs).elim
    | fail e => exact ((body_step_stuck hs).1 e hnf).elim
    | unwind e => exact ((body_step_stuck hs).2.1 e hnf).elim
    | abort e => exact ((body_step_stuck hs).2.2.1 e hnf).elim
    | diverge => exact ((body_step_stuck hs).2.2.2 hnf).elim

private theorem stepsTo_realized_reachesWith {tags : PageTags} {α : Type} {Q : α → Prop}
    {b : Body pureSignature α}
    (hb : Body.RelOK (A_coarse (PagesValid tags)) (R_coarse (PagesValid tags)) Q b)
    {f f' : b.Frame} {cs_before cs : Cursor pureSignature}
    {q_before q_rem used : Cursor Generated.signature}
    (hcur : CursorPageOK tags (q_before ++ q_rem))
    (halloc : ExpandAllocOK tags b (q_before ++ q_rem))
    (hr : Body.ReachesWith (R_coarse (PagesValid tags)) b f)
    (hst_b : StepsTo b.step b.entry cs_before f [])
    (hreal_b : RealizedBy Twin.fineOp q_before cs_before [])
    (hst : StepsTo b.step f cs f' [])
    (hreal : RealizedBy Twin.fineOp q_rem cs used) :
    Body.ReachesWith (R_coarse (PagesValid tags)) b f' ∧ used <:+ q_rem :=
  stepsTo_realized_reachesWith_aux hb hst rfl hcur halloc hr hst_b hreal_b hreal

/-- Expansion transport at any fine read: decomposes a fine read of `b.expand Twin.fineOp` into
an `A_coarse`-valid `Twin.fineOp key arg` running on a suffix `used <:+ q`. -/
theorem expand_prefix_relOK {tags : PageTags} {α : Type} {Q : α → Prop}
    {b : Body pureSignature α}
    (hb : Body.RelOK (A_coarse (PagesValid tags)) (R_coarse (PagesValid tags)) Q b)
    {q : Cursor Generated.signature} {fr : (b.expand Twin.fineOp).Frame}
    {site : Generated.Site} {arg : Generated.Arg site} {res}
    (hcur : CursorPageOK tags q)
    (halloc : ExpandAllocOK tags b q)
    (hst : StepsTo (b.expand Twin.fineOp).step (b.expand Twin.fineOp).entry q fr [])
    (hnr : (b.expand Twin.fineOp).next fr = .read site arg res) :
    ∃ (key : PureSite) (arg_c : PureSite.Arg key) (cs : Cursor pureSignature)
      (f' : b.Frame) (resume : PureSite.Reply key → b.Frame)
      (used : Cursor Generated.signature) (g : (Twin.fineOp key arg_c).Frame) (res_op : _),
      StepsTo b.step b.entry cs f' [] ∧
      b.next f' = .read key arg_c resume ∧
      RealizedBy Twin.fineOp q cs used ∧
      used <:+ q ∧
      A_coarse (PagesValid tags) key arg_c ∧
      StepsTo (Twin.fineOp key arg_c).step (Twin.fineOp key arg_c).entry used g [] ∧
      (Twin.fineOp key arg_c).next g = .read site arg res_op := by
  have hpref := Body.expand_prefix hst
  cases fr with
  | caller fc =>
    simp only [Body.expand] at hnr
    cases hbc : b.next fc <;> rw [hbc] at hnr <;> simp at hnr
  | inOp key arg_c resume g =>
    obtain ⟨cs, f', used, hst_c, hnc, hreal, hop⟩ := hpref
    obtain ⟨hr_f', hsuf⟩ := stepsTo_realized_reachesWith hb (q_before := []) (cs_before := [])
      hcur halloc .entry (.refl _ []) (.nil []) hst_c hreal
    have hA : A_coarse (PagesValid tags) key arg_c := hb.1 f' key arg_c resume hr_f' hnc
    simp only [Body.expand] at hnr
    cases hng : (Twin.fineOp key arg_c).next g with
    | read s' a' r' =>
      rw [hng] at hnr
      cases hnr
      exact ⟨key, arg_c, cs, f', resume, used, g, r', hst_c, hnc, hreal, hsuf, hA, hop, hng⟩
    | _ => rw [hng] at hnr; simp at hnr

/-- Expansion transport at any returning run: a returning run of `b.expand Twin.fineOp` on a
`CursorPageOK` + `ExpandAllocOK` fine cursor returns a `Q`-valid output. -/
theorem expand_eval_relOK {tags : PageTags} {α : Type} {Q : α → Prop}
    {b : Body pureSignature α}
    (hb : Body.RelOK (A_coarse (PagesValid tags)) (R_coarse (PagesValid tags)) Q b)
    {q : Cursor Generated.signature} {out : α}
    (hcur : CursorPageOK tags q)
    (halloc : ExpandAllocOK tags b q)
    (hev : (b.expand Twin.fineOp).eval (b.expand Twin.fineOp).entry q = ok (out, [])) :
    Q out := by
  obtain ⟨cs, hev_c, hreal⟩ := Body.expand_split hev
  obtain ⟨f', hst_c, hdn⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev_c
  obtain ⟨hr_f', _⟩ := stepsTo_realized_reachesWith hb (q_before := []) (cs_before := [])
    hcur halloc .entry (.refl _ []) (.nil []) hst_c hreal
  exact hb.2 f' out hr_f' hdn

/-- No element of `q` is a `.recv .task` reply. -/
def noRecvTask (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q, r.site ≠ .recv .task

theorem workRun_noRecvTask (w : parse.Work) :
    (Leap.Host.Generated.Body.Kernel.parse.Work.run w).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .recv .task) := by
  reads_within

/-- Every reply consumed by a `Body` with `ReadsWithin P` satisfies `P`. -/
private theorem stepsTo_cursor_readsWithin_aux {σ : Signature} {α : Type} {P : σ.Site → Prop}
    {b : Body σ α} (hrw : b.ReadsWithin P) :
    ∀ {f g : b.Frame} {q mid : Cursor σ},
      StepsTo b.step f q g mid → mid = [] → b.Reaches f → ∀ r ∈ q, P r.site := by
  intro f g q mid h
  induction h with
  | refl _ _ => intro hmid _ r hm; subst hmid; cases hm
  | @step f f₁ g q q₁ _ hs _ ih =>
    intro hmid hr
    cases hnf : b.next f with
    | reduce fn =>
      have heq := (body_step_reduce hnf).symm.trans hs
      obtain ⟨hsum, hq⟩ := Prod.mk.inj (Result.ok_injective heq)
      cases Sum.inr.inj hsum; subst hq
      exact ih hmid (.reduce hr hnf)
    | read k a res =>
      obtain ⟨v, t, rfl, rfl⟩ := body_step_read_inv hnf hs
      intro r hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hrw f k a res hr hnf
      · exact ih hmid (.read v hr hnf) r hm'
    | done _ => exact (body_step_done_ne_inr hnf hs).elim
    | fail e => exact ((body_step_stuck hs).1 e hnf).elim
    | unwind e => exact ((body_step_stuck hs).2.1 e hnf).elim
    | abort e => exact ((body_step_stuck hs).2.2.1 e hnf).elim
    | diverge => exact ((body_step_stuck hs).2.2.2 hnf).elim

theorem stepsTo_cursor_readsWithin {σ : Signature} {α : Type} {P : σ.Site → Prop} {b : Body σ α}
    (hrw : b.ReadsWithin P) {f g : b.Frame} {q : Cursor σ}
    (hr : b.Reaches f) (h : StepsTo b.step f q g []) : ∀ r ∈ q, P r.site :=
  stepsTo_cursor_readsWithin_aux hrw h rfl hr

/-- Uniqueness of splitting a cursor at its last `.recv .task` element. -/
theorem split_last_recvTask_unique {u₁ u₂ q₁ q₂ : Cursor Generated.signature}
    {e₁ e₂ : ReplyAt Generated.signature}
    (he₁ : e₁.site = .recv .task) (he₂ : e₂.site = .recv .task)
    (hq₁ : noRecvTask q₁) (hq₂ : noRecvTask q₂)
    (heq : u₁ ++ e₁ :: q₁ = u₂ ++ e₂ :: q₂) :
    u₁ = u₂ ∧ e₁ = e₂ ∧ q₁ = q₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨rfl, rfl, rfl⟩
    | cons x xs =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hm : e₂ ∈ q₁ := by rw [htail]; exact List.mem_append_right _ List.mem_cons_self
      exact (hq₁ e₂ hm he₂).elim
  | cons x xs ih =>
    cases u₂ with
    | nil =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hm : e₁ ∈ q₂ := by rw [← htail]; exact List.mem_append_right _ List.mem_cons_self
      exact (hq₂ e₁ hm he₁).elim
    | cons y ys =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      obtain ⟨rfl, rfl, rfl⟩ := ih htail
      exact ⟨rfl, rfl, rfl⟩

/-- Allocation-tag invariant for a `.site (.onceLockGetOrInit k .super) (ol, (si, c))` frame. -/
def SuperInitAllocOK (tags : PageTags) (k : PageRecordKind) (si : Usize)
    (c : storage.page_cache.Cache k.Elem) (q : Cursor Generated.signature) : Prop :=
  ∀ pre₁ ol1 t suf, q = pre₁ ++ ⟨.onceLockNew k .page, (), ol1, t⟩ :: suf →
    tags.pageTag ol1.cell = some (k, c.image, si.val * 64 + countOnceLockNew k .page pre₁)

theorem SuperInitAllocOK.nil (tags : PageTags) (k : PageRecordKind) (si : Usize)
    (c : storage.page_cache.Cache k.Elem) : SuperInitAllocOK tags k si c [] := by
  intro pre₁ _ _ _ h; cases pre₁ <;> cases h

theorem SuperInitAllocOK.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {k si c q}
    (h : SuperInitAllocOK t₁ k si c q) : SuperInitAllocOK t₂ k si c q :=
  fun pre₁ ol1 t suf hq => hle.2.2 _ _ (h pre₁ ol1 t suf hq)

theorem SuperInitAllocOK.snoc_other {tags : PageTags} {k si c q} {r : ReplyAt Generated.signature}
    (h : SuperInitAllocOK tags k si c q) (hne : r.site ≠ .onceLockNew k .page) :
    SuperInitAllocOK tags k si c (q ++ [r]) := by
  intro pre₁ ol1 t suf heq
  cases hlast : suf.reverse with
  | nil =>
    have hsuf : suf = [] := List.reverse_eq_nil_iff.mp hlast
    subst hsuf
    have ⟨_, hr⟩ : q = pre₁ ∧ r = ⟨.onceLockNew k .page, (), ol1, t⟩ := by
      simpa [List.append_assoc] using heq
    subst hr
    exact (hne rfl).elim
  | cons x xs =>
    have hsuf : suf = xs.reverse ++ [x] := by rw [← List.reverse_reverse suf, hlast]; simp
    rw [hsuf] at heq
    obtain ⟨hq_eq, _⟩ := append_singleton_eq_append_cons heq
    exact h pre₁ ol1 t xs.reverse hq_eq

theorem SuperInitAllocOK.snoc_page {tags : PageTags} {k si c q} {ol1 t}
    (h : SuperInitAllocOK tags k si c q)
    (htag : tags.pageTag ol1.cell = some (k, c.image, si.val * 64 + countOnceLockNew k .page q)) :
    SuperInitAllocOK tags k si c (q ++ [⟨.onceLockNew k .page, (), ol1, t⟩]) := by
  intro pre₁ ol1' t' suf heq
  cases hlast : suf.reverse with
  | nil =>
    have hsuf : suf = [] := List.reverse_eq_nil_iff.mp hlast
    subst hsuf
    have ⟨hpre, hr⟩ : q = pre₁ ∧
        (⟨.onceLockNew k .page, (), ol1, t⟩ : ReplyAt Generated.signature) =
          ⟨.onceLockNew k .page, (), ol1', t'⟩ := by
      simpa [List.append_assoc] using heq
    subst hpre
    cases hr
    exact htag
  | cons x xs =>
    have hsuf : suf = xs.reverse ++ [x] := by rw [← List.reverse_reverse suf, hlast]; simp
    rw [hsuf] at heq
    obtain ⟨hq_eq, _⟩ := append_singleton_eq_append_cons heq
    exact h pre₁ ol1' t' xs.reverse hq_eq

/-- Allocation-tag invariant for a `.thread start` frame: after the last `.recv .task` returning
`.Ok (.Check work tx)`, the subsequent `noRecvTask` suffix obeys `ExpandAllocOK` for `Work.run work`. -/
def ThreadAllocOK (tags : PageTags) (q : Cursor Generated.signature) : Prop :=
  ∀ u queue work tx t_rv q_w,
    q = u ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: q_w →
    noRecvTask q_w →
    ExpandAllocOK tags (Leap.Host.Twin.Body.Kernel.parse.Work.run work) q_w

theorem ThreadAllocOK.nil (tags : PageTags) : ThreadAllocOK tags [] := by
  intro u _ _ _ _ _ h _; cases u <;> cases h

theorem ThreadAllocOK.mono {t₁ t₂ : PageTags} (hle : t₁.Le t₂) {q}
    (h : ThreadAllocOK t₁ q) : ThreadAllocOK t₂ q :=
  fun u queue work tx t_rv q_w hq hno => (h u queue work tx t_rv q_w hq hno).mono hle

theorem ThreadAllocOK.snoc_recvTask {tags : PageTags} {q} {r : ReplyAt Generated.signature}
    (hr : r.site = .recv .task) : ThreadAllocOK tags (q ++ [r]) := by
  intro u queue work tx t_rv q_w heq hno
  cases hlast : q_w.reverse with
  | nil =>
    have hqw : q_w = [] := List.reverse_eq_nil_iff.mp hlast
    subst hqw
    exact ExpandAllocOK.nil tags _
  | cons x xs =>
    have hqw : q_w = xs.reverse ++ [x] := by rw [← List.reverse_reverse q_w, hlast]; simp
    rw [hqw] at heq
    obtain ⟨_, hx⟩ := append_singleton_eq_append_cons heq
    subst hx
    exact (hno r (by rw [hqw]; exact List.mem_append_right _ List.mem_cons_self) hr).elim

theorem ThreadAllocOK.snoc_other {tags : PageTags} {q} {r : ReplyAt Generated.signature}
    (hq : ThreadAllocOK tags q) (hne : r.site ≠ .recv .task)
    (hnew : ∀ u queue work tx t_rv q_w,
      q = u ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: q_w →
      noRecvTask q_w →
      ExpandAllocAt tags (Leap.Host.Twin.Body.Kernel.parse.Work.run work) q_w r) :
    ThreadAllocOK tags (q ++ [r]) := by
  intro u queue work tx t_rv q_w heq hno
  cases hlast : q_w.reverse with
  | nil =>
    have hqw : q_w = [] := List.reverse_eq_nil_iff.mp hlast
    subst hqw
    have ⟨_, hr⟩ : q = u ∧ r = ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ := by
      simpa [List.append_assoc] using heq
    subst hr
    exact (hne rfl).elim
  | cons x xs =>
    have hqw : q_w = xs.reverse ++ [x] := by rw [← List.reverse_reverse q_w, hlast]; simp
    rw [hqw] at heq
    obtain ⟨hq_eq, hx⟩ := append_singleton_eq_append_cons heq
    subst hx
    have hno' : noRecvTask xs.reverse :=
      fun e hm => hno e (by rw [hqw]; exact List.mem_append_left _ hm)
    rw [hqw]
    exact (hq u queue work tx t_rv xs.reverse hq_eq hno').snoc
      (hnew u queue work tx t_rv xs.reverse hq_eq hno')

private theorem deliver_noRecvTask (task : parse.checkers.Task) (c : parse.checkers.Checkers)
    (th : parse.checkers.Thread) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .recv .task) := by
  reads_within

/-- Variant of `SessionPool.serveLoop_stepsTo_sendResult` exposing the split right after the
last `.recv .task` and proving `noRecvTask (pre_work ++ v)`. -/
theorem serveLoop_stepsTo_sendResult_split {A : ABI} {start : ThreadStart}
    {q : Cursor Generated.signature}
    {fr : (threadEntryCode (A := A) start).body.Frame}
    (h : StepsTo (threadEntryCode (A := A) start).body.step
      (threadEntryCode (A := A) start).body.entry q fr [])
    {tx res resFn}
    (hr : (threadEntryCode (A := A) start).body.next fr = .read (.send .result) (tx, res) resFn) :
    ∃ (queue : std.sync.mpsc.Receiver parse.checkers.Task) (work : parse.Work) (t_rv : Nat)
      (reusable : Bool) (u0 pre_work v : Cursor Generated.signature),
      q = u0 ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: (pre_work ++ v) ∧
      noRecvTask (pre_work ++ v) ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run work).eval
        (Leap.Host.Generated.Body.Kernel.parse.Work.run work).entry pre_work = ok ((res, reusable), []) := by
  let M : ∀ _ : Unit,
      std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread →
      MBody Generated.signature Unit
        (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
        (fun _ => Unit) Unit :=
    fun _ p =>
      (MBody.ofBody (Body.read (σ := Generated.signature) (.recv .task) p.1)).bind fun a =>
      ((core.result.Result.casesOn a
        (fun a =>
          (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver a p.2.1 p.2.2)).bind fun a =>
          MBody.lift (if a = true then ok (Sum.inr (p.1, p.2.1, p.2.2)) else ok (Sum.inl ())))
        (fun _ => MBody.lift (ok (Sum.inl ()))) :
        MBody Generated.signature Unit
          (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
          (fun _ => Unit)
          (Unit ⊕ (std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)))).bind fun a =>
      Sum.casesOn a (fun _ => MBody.lift (ok ())) (fun val => MBody.call () (val.1, val.2.1, val.2.2))
  have htr : ∀ p, (M () p).TailRec := fun p => by
    refine .bind (MBody.noCall_ofBody _) fun ra => .bind ?_ fun s => ?_
    · cases ra with
      | Err _ => exact MBody.noCall_ofBody _
      | Ok _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
    · cases s with
      | inl _ => exact .lift _
      | inr _ => exact .call _
  have hmut := StepsTo.of_mutual_tail (M := M) htr
    (fun _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) trivial h
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, hqc_suf, _, hms⟩ | ⟨v, hdv, _⟩
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    cases hn : (M () arg).next frame with
    | read k a r =>
      rw [hn] at hr
      cases hr
      dsimp only at hms
      rcases MSteps.of_bind hms with ⟨f1, rfl, _⟩ | ⟨ra, f1', q1, f2, rfl, hs_rv, hd_rv, h2⟩
      · cases f1 <;> simp [M, MBody.bind, MBody.ofBody, Body.read, Next.toMNext, MNext.translate] at hn
        cases hn
      rcases StepsTo.of_read (MSteps.of_ofBody hs_rv) with ⟨rfl, _⟩ | ⟨v_rv, t_rv, rfl, hqc_eq⟩
      · simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      subst hd_rv
      rcases MSteps.of_bind h2 with ⟨f2', rfl, h2'⟩ | ⟨s, _, q2, f3, rfl, _, _, h3⟩
      · cases v_rv with
        | Err _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h2'
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | Ok task =>
          rcases MSteps.of_bind h2' with ⟨bf, rfl, hdel⟩ | ⟨b_del, _, _, _, rfl, _, _, h_del⟩
          · simp only [M, MBody.bind, MBody.ofBody] at hn
            cases hdn : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task arg.2.1 arg.2.2).next bf <;>
              rw [hdn] at hn <;> simp [Next.toMNext, MNext.translate] at hn
            cases hn
            have hdel' := MSteps.of_ofBody hdel
            obtain ⟨htx, reusable, pre_work, v_suf, hq1_split, hpre_eval⟩ :=
              deliver_stepsTo_sendResult hdel' hdn
            have hno_q1 : noRecvTask q1 :=
              stepsTo_cursor_readsWithin (deliver_noRecvTask task arg.2.1 arg.2.2) .entry hdel'
            rw [List.append_nil] at hq1_split
            rw [hq1_split] at hno_q1
            obtain ⟨work, tx0⟩ := task
            dsimp only at htx hpre_eval
            subst htx
            obtain ⟨u0, hu0⟩ := hqc_suf
            refine ⟨arg.1, work, t_rv, reusable, u0, pre_work, v_suf, ?_, hno_q1, hpre_eval⟩
            rw [← hu0, hqc_eq, hq1_split]
          · obtain ⟨rfl, _⟩ := MSteps.of_lift h_del
            cases b_del <;> simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
      · cases s with
        | inl _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h3
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | inr _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_call h3
          simp [M, MBody.bind, MBody.call, MNext.translate] at hn
    | done _ =>
      rw [hn] at hr
      cases cont <;> simp at hr
    | _ =>
      rw [hn] at hr
      simp at hr
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    rw [hdv] at hr
    cases cont <;> simp at hr

/-! ### 3. `PagesABI` interface and global inductive replay invariant -/

/-- ABI-polymorphic contract required to prove page-cache reply provenance along a `BoundaryReplay`.
Instantiated purely from the ABI's public handle operations, `TwinPagesRel`, and `SameHistories`
with no new premises on the host or callers. -/
structure PagesABI (A : ABI) (p : Nat) (ops : PublicOps A p)
    (entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)) where
  StateOK : PagesPred → A.State → Prop
  stateOK_mono : ∀ {P Q : PagesPred} {s : A.State}, PagesPred.Le P Q → StateOK P s → StateOK Q s
  ArgsOK : PagesPred → (c : A.Call) → A.Args c → Prop
  argsOK_mono : ∀ {P Q : PagesPred} {c : A.Call} {a : A.Args c},
    PagesPred.Le P Q → ArgsOK P c a → ArgsOK Q c a
  RetOK : PagesPred → (c : A.Call) → (a : A.Args c) → (entry c a).Output → Prop
  coarseBody : (c : A.Call) → (a : A.Args c) → Body pureSignature (entry c a).Output
  sameHistories : ∀ c a, Body.SameHistories (entry c a).body ((coarseBody c a).expand Twin.fineOp)
  relOK : ∀ P c a, ArgsOK P c a →
    Body.RelOK (A_coarse P) (R_coarse P) (RetOK P c a) (coarseBody c a)
  enter_ok : ∀ (P : PagesPred) history act limits c a s t,
    (∀ enabled, P.mode enabled) → StateOK P s → ops.enter history act limits c a s = some t →
    StateOK P t ∧ ArgsOK P c a
  leave_ok : ∀ P history act c a r out s t,
    StateOK P s → RetOK P c a ((entry c a).pack ⟨r, out⟩) →
    ops.leave history act c a r out s = some t → StateOK P t
  drop_ok : ∀ P history act d s t,
    StateOK P s → ops.drop history act d s = some t → StateOK P t

/-- Entry-level precondition carried by every live activation frame on any lane. -/
def SavedEntryOK {A : ABI} {p : Nat} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) (tags : PageTags) : Entry A → Prop
  | .abi c a => abi.ArgsOK (PagesValid tags) c a
  | .site .catchWorker_parse_worker_entry_0 (st, _, _) => WorkerStateOK (PagesValid tags) st
  | .site .catchWorker_parse_worker_entry_1 (st, _, _) => WorkerStateOK (PagesValid tags) st
  | .site .catchWorker_parse_Input_recheck_0 (st, _, _) => RecheckStateOK (PagesValid tags) st
  | .site (.onceLockGetOrInit _ .super) (ol, (si, c)) =>
      CacheTagged tags c ∧ ∃ k', tags.superTag ol.cell = some (k', c.image, si.val)
  | .site (.onceLockGetOrInit k .page) (ol1, (c, pg)) =>
      CacheTagged tags c ∧ tags.pageTag ol1.cell = some (k, c.image, pg.val)
  | _ => True

theorem SavedEntryOK.mono {A : ABI} {p : Nat} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {t₁ t₂ : PageTags} (hle : t₁.Le t₂) :
    ∀ {e : Entry A}, SavedEntryOK abi t₁ e → SavedEntryOK abi t₂ e
  | .abi _ _, h => abi.argsOK_mono (PagesValid.mono hle) h
  | .thread _, _ => trivial
  | .stagedDrop _, _ => trivial
  | .site .catchWorker_parse_worker_entry_0 (_, _, _), h => WorkerStateOK.mono (PagesValid.mono hle) h
  | .site .catchWorker_parse_worker_entry_1 (_, _, _), h => WorkerStateOK.mono (PagesValid.mono hle) h
  | .site .catchWorker_parse_Input_recheck_0 (_, _, _), h => RecheckStateOK.mono (PagesValid.mono hle) h
  | .site (.onceLockGetOrInit _ .super) (_, (_, _)), ⟨hc, k', ht⟩ => ⟨hc.mono hle, k', hle.2.1 _ _ ht⟩
  | .site (.onceLockGetOrInit _ .page) (_, (_, _)), ⟨hc, ht⟩ => ⟨hc.mono hle, hle.2.2 _ _ ht⟩
  | .site .localKeyGet _, _ => trivial
  | .site .atomicUpdate _, _ => trivial
  | .site .atomicBoolLoad _, _ => trivial
  | .site .mappedAligned _, _ => trivial
  | .site (.arcStrongCount _) _, _ => trivial
  | .site .arcPtrEqImage _, _ => trivial
  | .site (.exclusive _) _, _ => trivial
  | .site (.vecCapacity _) _, _ => trivial
  | .site .hintTailCapacity _, _ => trivial
  | .site .cacheCapacity _, _ => trivial
  | .site .verifierAcquire _, _ => trivial
  | .site .verifierExchange _, _ => trivial
  | .site .verifierFinish _, _ => trivial
  | .site .storeSize _, _ => trivial
  | .site (.decodedBytes _) _, _ => trivial
  | .site (.onceLockNew _ _) _, _ => trivial
  | .site (.onceLockGetMut _) _, _ => trivial
  | .site (.onceLockGetMutBack _) _, _ => trivial
  | .site (.onceLockTake _) _, _ => trivial
  | .site (.mutexNew _) _, _ => trivial
  | .site (.mutexLock _) _, _ => trivial
  | .site (.mutexUnlock _) _, _ => trivial
  | .site .mutexIntoInner _, _ => trivial
  | .site (.channelNew _) _, _ => trivial
  | .site (.send _) _, _ => trivial
  | .site (.recv _) _, _ => trivial
  | .site (.senderClone _) _, _ => trivial
  | .site .spawn _, _ => trivial
  | .site .processId _, _ => trivial
  | .site .fileOpen _, _ => trivial
  | .site .fileSyncAll _, _ => trivial
  | .site .fsRename _, _ => trivial
  | .site .removeFile _, _ => trivial
  | .site .bufNew _, _ => trivial
  | .site .bufWriteAll _, _ => trivial
  | .site .bufFlush _, _ => trivial
  | .site .bufSeek _, _ => trivial
  | .site .bufStreamPosition _, _ => trivial
  | .site .bufIntoInner _, _ => trivial

/-- Per-frame allocation-tag invariant carried by every live activation on any lane. -/
def SavedAllocOK {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) (tags : PageTags) (history : List (Label A p))
    (sf : Saved code p) : Prop :=
  match sf.entry with
  | .abi c a => ExpandAllocOK tags (abi.coarseBody c a) (cursorFor sf.activation history)
  | .thread _ => ThreadAllocOK tags (cursorFor sf.activation history)
  | .site .catchWorker_parse_worker_entry_0 a =>
      ExpandAllocOK tags (catchTwinBody .workerCursor a) (cursorFor sf.activation history)
  | .site .catchWorker_parse_worker_entry_1 a =>
      ExpandAllocOK tags (catchTwinBody .workerShared a) (cursorFor sf.activation history)
  | .site .catchWorker_parse_Input_recheck_0 a =>
      ExpandAllocOK tags (catchTwinBody .recheck a) (cursorFor sf.activation history)
  | .site (.onceLockGetOrInit k .super) (_, (si, c)) =>
      SuperInitAllocOK tags k si c (cursorFor sf.activation history)
  | _ => True

theorem SavedAllocOK.mono {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {t₁ t₂ : PageTags} (hle : t₁.Le t₂)
    {history : List (Label A p)} {sf : Saved code p}
    (h : SavedAllocOK abi t₁ history sf) : SavedAllocOK abi t₂ history sf := by
  rcases sf with ⟨act, anc, e, fr, uw, dr⟩
  unfold SavedAllocOK at h ⊢
  dsimp only at h ⊢
  cases e with
  | abi c a => exact h.mono hle
  | thread _ => exact h.mono hle
  | stagedDrop _ => trivial
  | site k a =>
    cases k with
    | catchWorker_parse_worker_entry_0 => exact h.mono hle
    | catchWorker_parse_worker_entry_1 => exact h.mono hle
    | catchWorker_parse_Input_recheck_0 => exact h.mono hle
    | onceLockGetOrInit pk lv =>
      cases lv with
      | super => exact h.mono hle
      | page => trivial
    | _ => trivial

theorem SavedAllocOK.of_cursor_eq {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {h₁ h₂ : List (Label A p)}
    {sf₁ sf₂ : Saved code p} (he : sf₁.entry = sf₂.entry)
    (hcur : cursorFor sf₁.activation h₁ = cursorFor sf₂.activation h₂)
    (h : SavedAllocOK abi tags h₁ sf₁) : SavedAllocOK abi tags h₂ sf₂ := by
  rcases sf₁ with ⟨a₁, p₁, e₁, f₁, u₁, d₁⟩
  rcases sf₂ with ⟨a₂, p₂, e₂, f₂, u₂, d₂⟩
  dsimp only at he hcur
  subst he
  unfold SavedAllocOK at h ⊢
  dsimp only at h ⊢
  rw [← hcur]
  exact h

theorem SavedAllocOK.of_nil {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) (tags : PageTags) {history : List (Label A p)}
    {sf : Saved code p} (hcur : cursorFor sf.activation history = []) :
    SavedAllocOK abi tags history sf := by
  unfold SavedAllocOK
  cases sf.entry with
  | abi c a => rw [hcur]; exact ExpandAllocOK.nil tags _
  | thread _ => rw [hcur]; exact ThreadAllocOK.nil tags
  | stagedDrop _ => trivial
  | site k a =>
    cases k with
    | catchWorker_parse_worker_entry_0 => rw [hcur]; exact ExpandAllocOK.nil tags _
    | catchWorker_parse_worker_entry_1 => rw [hcur]; exact ExpandAllocOK.nil tags _
    | catchWorker_parse_Input_recheck_0 => rw [hcur]; exact ExpandAllocOK.nil tags _
    | onceLockGetOrInit pk lv =>
      cases lv with
      | super => rw [hcur]; exact SuperInitAllocOK.nil tags _ _ _
      | page => trivial
    | _ => trivial

/-- Global inductive invariant preserved at every step of `BoundaryReplay`. -/
structure PageReplayInv {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) (tags : PageTags)
    (history : List (Label A p)) (s : Resources code p) : Prop where
  actHist : ActivationHistory history s.activations
  cells : PageCellsInv tags s.cells
  holders : ResidentsHolderNormal s.cells
  pubOK : abi.StateOK (PagesValid tags) s.public
  logOK : ∀ l ∈ history, match l.observation with
    | .returnSite r => ReplyPageOK tags r
    | _ => True
  stackOK : ∀ lane sf, sf ∈ s.activations.stack lane →
    SavedEntryOK abi tags sf.entry ∧ SavedAllocOK abi tags history sf

theorem PageReplayInv.cursorPageOK {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {history : List (Label A p)}
    {s : Resources code p} (inv : PageReplayInv abi tags history s) (owner : Activation p) :
    CursorPageOK tags (cursorFor owner history) := by
  intro r hr
  unfold cursorFor at hr
  obtain ⟨l, hl, hdir⟩ := List.mem_filterMap.mp hr
  have hlok := inv.logOK l hl
  unfold directReply at hdir
  by_cases heq : l.activation = owner
  · simp only [heq, ↓reduceIte] at hdir
    cases hobs : l.observation with
    | returnSite r' =>
      rw [hobs] at hdir hlok
      cases Option.some.inj hdir
      exact hlok
    | _ => rw [hobs] at hdir; cases hdir
  · simp only [heq, ↓reduceIte] at hdir
    cases hobs : l.observation <;> rw [hobs] at hdir <;> cases hdir

theorem PageReplayInv.of_start {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) {base : Resources code p} {pub0 : A.State}
    (hs : ProcessStart base pub0) (hpub0 : abi.StateOK (PagesValid PageTags.empty) pub0) :
    PageReplayInv abi PageTags.empty [] base where
  actHist := hs.act ▸ ActivationHistory.empty code
  cells := PageCellsInv.of_start hs
  holders := ResidentsHolderNormal.of_start hs
  pubOK := hs.public ▸ hpub0
  logOK := fun _ h => nomatch h
  stackOK := fun lane sf h => by rw [hs.act] at h; cases h

/-! #### Cursor, stack, and cell helpers for step preservation -/

private theorem cursorFor_append {A p} (who : Activation p) (xs ys : List (Label A p)) :
    cursorFor who (xs ++ ys) = cursorFor who xs ++ cursorFor who ys :=
  List.filterMap_append ..

private theorem cursorFor_snoc_other {A p} (who : Activation p) (xs : List (Label A p))
    (l : Label A p) (h : ∀ r, l.observation = .returnSite r → l.activation ≠ who) :
    cursorFor who (xs ++ [l]) = cursorFor who xs := by
  rw [cursorFor_append]
  have h1 : cursorFor who [l] = [] := by
    unfold cursorFor directReply
    simp only [List.filterMap_cons, List.filterMap_nil]
    by_cases ha : l.activation = who
    · simp only [ha, ↓reduceIte]
      cases ho : l.observation with
      | returnSite r => exact (h r ho ha).elim
      | _ => rfl
    · simp only [ha, ↓reduceIte]; cases l.observation <;> rfl
  rw [h1, List.append_nil]

private theorem cursorFor_snoc_return_self {A p} (owner : Activation p) (xs : List (Label A p))
    (r : ReplyAt Generated.signature) :
    cursorFor owner (xs ++ [⟨owner, .returnSite r⟩]) = cursorFor owner xs ++ [r] := by
  rw [cursorFor_append]
  simp [cursorFor, directReply]

private theorem cursorFor_of_fresh {A p} {code : CodeTable A} {history : List (Label A p)}
    {s : Activations code p} (hhist : ActivationHistory history s)
    {who : Activation p} (hf : s.nextTicket ≤ who.ticket.serial) :
    cursorFor who history = [] := by
  have hev := hhist.fresh who (.stagedDrop ⟨[]⟩) hf
  have hrep := bindEvents_replies who history
  simp only [Entry.events, Entry.resourceLeaf, Bool.false_eq_true, ↓reduceIte] at hev
  rw [hev] at hrep
  exact hrep.symm

private theorem heapMsgs_createLane {p : Nat} {tags : PageTags} {h : WorkerHeap p}
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch → ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.createLane.2.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  intro kind cid ch hread
  unfold WorkerHeap.createLane Heap.allocate Heap.read at hread
  rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (by intro h; cases h))] at hread
  exact hm kind cid ch hread

private theorem heapMsgs_replace_flag {p : Nat} {tags : PageTags} {h h' : WorkerHeap p}
    {id : ResourceId p .flag} {bit : Bool}
    (hrep : h.replace ⟨.flag, id, .externalFlag⟩ bit = some h')
    (hm : ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h.read ⟨.channel, cid, .fifo kind⟩ = some ch → ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value) :
    ∀ (kind : MessageKind) (cid : ResourceId p .channel) (ch : Channel p kind.Msg),
      h'.read ⟨.channel, cid, .fifo kind⟩ = some ch →
      ∀ m ∈ ch.queue, MsgOK (PagesValid tags) kind m.value := by
  intro kind cid ch hread
  unfold Heap.replace at hrep
  cases h0 : h.read ⟨.flag, id, .externalFlag⟩ with
  | none => simp [h0] at hrep
  | some _ =>
    simp [h0] at hrep
    subst hrep
    unfold Heap.read at hread
    rw [Heap.setEntry_away _ _ _ _ _ _ (.inl (by intro h; cases h))] at hread
    exact hm kind cid ch hread

private theorem pageCellsInv_stdMutex_set_other {p : Nat} {tags : PageTags} {s t : CellState p}
    {m : MutexKind} {id : Nat} {v : Option (Mutex p m.Value)}
    (hm : ∀ k, m ≠ .residents k)
    (hs : PageCellsInv tags s)
    (ht_m : t.stdMutexes = s.stdMutexes.set m id v)
    (ht_o : t.onceLocks = s.onceLocks)
    (ht_h : t.heap = s.heap) : PageCellsInv tags t where
  resFresh := (by rw [ht_m]; rfl : t.stdMutexes.nextId = s.stdMutexes.nextId) ▸ hs.resFresh
  superFresh := ht_o ▸ hs.superFresh
  pageFresh := ht_o ▸ hs.pageFresh
  resEntryFresh k id' hid := by
    rw [ht_m] at hid ⊢
    rw [StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))]
    exact hs.resEntryFresh k id' hid
  olEntryFresh := ht_o ▸ hs.olEntryFresh
  resAlloc k id' c h' := by
    rw [ht_m, StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))] at h'
    exact hs.resAlloc k id' c h'
  resInv k id' c img h' hpois htag := by
    rw [ht_m, StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))] at h'
    exact hs.resInv k id' c img h' hpois htag
  superAlloc := ht_o ▸ hs.superAlloc
  superInv := ht_o ▸ hs.superInv
  pageAlloc := ht_o ▸ hs.pageAlloc
  pageInv := ht_o ▸ hs.pageInv
  heapMsgs := ht_h ▸ hs.heapMsgs

private theorem pageCellsInv_stdMutex_alloc_other {p : Nat} {tags : PageTags} {s t : CellState p}
    {m : MutexKind} {init : m.Value}
    (hm : ∀ k, m ≠ .residents k)
    (hs : PageCellsInv tags s)
    (ht_m : t.stdMutexes = s.stdMutexes.alloc m init)
    (ht_o : t.onceLocks = s.onceLocks)
    (ht_h : t.heap = s.heap) : PageCellsInv tags t where
  resFresh id hid := by
    rw [ht_m] at hid
    exact hs.resFresh id (Nat.le_trans (Nat.le_succ _) hid)
  superFresh := ht_o ▸ hs.superFresh
  pageFresh := ht_o ▸ hs.pageFresh
  resEntryFresh k id hid := by
    rw [ht_m] at hid ⊢
    dsimp only [StdMutexState.alloc] at hid ⊢
    rw [StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))]
    exact hs.resEntryFresh k id (Nat.le_trans (Nat.le_succ _) hid)
  olEntryFresh := ht_o ▸ hs.olEntryFresh
  resAlloc k id c h' := by
    rw [ht_m] at h'
    dsimp only [StdMutexState.alloc] at h'
    rw [StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))] at h'
    exact hs.resAlloc k id c h'
  resInv k id c img h' hpois htag := by
    rw [ht_m] at h'
    dsimp only [StdMutexState.alloc] at h'
    rw [StdMutexState.set_entries_ne (.inl (Ne.symm (hm k)))] at h'
    exact hs.resInv k id c img h' hpois htag
  superAlloc := ht_o ▸ hs.superAlloc
  superInv := ht_o ▸ hs.superInv
  pageAlloc := ht_o ▸ hs.pageAlloc
  pageInv := ht_o ▸ hs.pageInv
  heapMsgs := ht_h ▸ hs.heapMsgs

private theorem bodyPrefix_waiting_leave_read {α : Type} {b : Body Generated.signature α}
    {f : b.Frame} {t : Nat} {r : ReplyAt Generated.signature} {g : CursorState b.Frame}
    (h : BodyPrefix b (.waiting f t) [.leave r] g) :
    ∃ res, b.next f = .read r.site r.arg res := by
  cases h with
  | leave atBind _ => exact ⟨_, atBind⟩

theorem parent_beginSite_read {A p} {code : CodeTable A} {history : List (Label A p)}
    {owner : Activation p} {ancestor : Option (Activation p)} {e : Entry A}
    {f : CursorState (code e).body.Frame} {g : (code e).body.Frame}
    {t : ResourceId p .invocation} {site : Generated.Site} {arg : Generated.Arg site}
    {drops : List DropItem}
    (hsusp : SuspendedAt ⟨owner, ancestor, e, f, false, drops⟩ history)
    (hatBind : BodyPrefix (code e).body f [.enter t.serial site arg] (.waiting g t.serial)) :
    ∃ res, BodyPrefix (code e).body (.running (code e).body.entry) (e.events owner history) (.running g) ∧
      (code e).body.next g = .read site arg res := by
  have happ := hsusp.append hatBind
  rcases happ.waiting_split g t.serial rfl with ⟨he, _⟩ | ⟨evs0, k', a', res', hevs, hp0, hnr⟩
  · cases he
  · have hpair := List.append_inj_left' hevs rfl
    have hev := List.append_inj_right' hevs rfl
    cases List.cons.inj hev |>.1
    subst hpair
    exact ⟨res', hp0, hnr⟩

/-- Read the suspended thread and its request from the same step of the process log. -/
theorem thread_beginSite {A : ABI} {p : Nat} {code : CodeTable A} {history : List (Label A p)}
    {s s' : Activations code p} {owner : Activation p} {t : ResourceId p .invocation}
    {site : Generated.Site} {arg : Generated.Arg site} {start : ThreadStart}
    (hist : ActivationHistory history s) (step : ActivationStep s ⟨owner, .beginSite t site arg⟩ s')
    (parent : (s.stack owner.lane).head?.map Saved.entry = some (.thread start)) :
    ∃ (ancestor : Option (Activation p)) (f : CursorState (code (.thread start)).body.Frame)
      (g : (code (.thread start)).body.Frame) (drops : List DropItem),
      SuspendedAt (⟨owner, ancestor, .thread start, f, false, drops⟩ : Saved code p) history ∧
      BodyPrefix (code (.thread start)).body f [.enter t.serial site arg] (.waiting g t.serial) := by
  have cur := step.current
  change BracketStep code owner _ (s.stack owner.lane) (some (.beginSite t site arg)) _ (s'.stack owner.lane) at cur
  have frames := hist.frames owner.lane
  generalize hs : s.stack owner.lane = stack at cur frames parent
  generalize s'.stack owner.lane = next at cur
  generalize s'.nextTicket = ticket at cur
  cases cur with
  | beginSite _ _ call =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at parent
    subst_vars
    cases frames with
    | cons _ _ suspended _ => exact ⟨_, _, _, _, suspended, call⟩

/-- A worker entering a catch has received a task sent by an earlier call. Recover the
actual work and the job slice from the suspended thread, before the catch replies. -/
theorem thread_catch_origin {A : ABI} (pool : PoolCellTrace A) {code : CodeTable A} {entry}
    {j : Nat} {owner : Activation pool.p} {ancestor : Option (Activation pool.p)}
    {start : ThreadStart} {f : CursorState (code (.thread start)).body.Frame}
    {g : (code (.thread start)).body.Frame} {t : ResourceId pool.p .invocation}
    {site : Generated.Site} {arg : Generated.Arg site} {drops : List DropItem}
    (pinned : CodePinned code entry)
    (suspended : SuspendedAt ⟨owner, ancestor, .thread start, f, false, drops⟩ (pool.log.take j))
    (enter : BodyPrefix (code (.thread start)).body f [.enter t.serial site arg] (.waiting g t.serial))
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest t.serial kind a = .enter t.serial site arg) :
    ∃ (work : parse.Work) (i : Nat) (hi : i < pool.log.length) (act : Activation pool.p)
      (th : std.sync.mpsc.Sender parse.checkers.Task) (tx : std.sync.mpsc.Sender WorkerValue) (tk : Nat),
      i < j ∧ pool.log[i] = ⟨act, .returnSite ⟨.send .task, (th, .Check work tx), .Ok (), tk⟩⟩ ∧
      catchJobs kind a = work.jobs.val ∧
      (OrdinaryDispatch (Leap.Host.Generated.Body.Kernel.parse.Work.run work) →
        (catchFineBody kind a).ReadsWithin OutsideTransport) := by
  obtain ⟨res, pref, read⟩ := parent_beginSite_read suspended enter
  obtain ⟨fr, resume, hp, hn⟩ := stepsTo_of_eq_entry (pinned.thread start) pref read
  have steps := BodyPrefix.to_stepsTo hp []
  have ev : (Entry.thread (A := A) start).events owner (pool.log.take j) = bindEvents owner (pool.log.take j) := rfl
  rw [ev, bindEvents_replies, List.append_nil] at steps
  have sites : site ≠ .recv .task ∧ isDeliverTailSite site = false := by
    cases kind <;> cases req <;> exact ⟨(fun h => nomatch h), rfl⟩
  obtain ⟨queue, work, tx, received, _, q, frame, reply, mem, _, path, next⟩ :=
    serveLoop_stepsTo_workRun steps sites.1 sites.2 hn
  obtain ⟨label, hl, hr⟩ := List.mem_filterMap.mp mem
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hl
  simp only [List.length_take, Nat.lt_min] at hn
  rw [List.getElem_take] at hr
  have recv : pool.log[n]'hn.2 = ⟨owner, .returnSite ⟨.recv .task, queue, .Ok (.Check work tx), received⟩⟩ := by
    generalize h : pool.log[n]'hn.2 = lab at hr
    obtain ⟨who, obs⟩ := lab
    cases obs <;> simp only [directReply, reduceCtorEq] at hr
    case returnSite r =>
      split at hr
      · rename_i eq
        cases Option.some.inj hr
        subst eq
        rfl
      · cases hr
  obtain ⟨i, lt, act, th, tk, sent⟩ := pool.taskChannel_origin hn.2 recv
  refine ⟨work, i, lt.trans hn.2, act, th, tx, tk, lt.trans hn.1, sent, ?_⟩
  obtain ⟨events, _, workPath⟩ := StepsTo.to_bodyPrefix path
  have waiting := workPath.append (BodyPrefix.enter (t := t.serial) next (.stop _))
  have request : catchRequest t.serial kind a ∈ events ++ [.enter t.serial site arg] := by
    rw [req]; exact List.mem_append_right _ List.mem_cons_self
  exact ⟨catchJobs_eq (work_catch_from work) waiting kind a request,
    fun dispatch => dispatch waiting kind a request⟩

/-- Recover the caller's checkersRun operation from a live thread at catch entry,
including work whose handle is subsequently lost. -/
theorem session_thread_catch_dispatch {b : BuildIdentity} {H : Host sessionABI}
    (host : WellBehavedHost H) (r : Run b H)
    {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {start : ThreadStart}
    {t : ResourceId r.p .invocation} {site : Generated.Site} {arg : Generated.Arg site}
    (label : r.log[j] = ⟨owner, .beginSite t site arg⟩)
    (parent : ((r.states j).activations.stack owner.lane).head?.map Saved.entry = some (.thread start))
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest t.serial kind a = .enter t.serial site arg) :
    ∃ (work : parse.Work) (i : Nat) (hi : i < r.log.length) (act : Activation r.p) (tx : std.sync.mpsc.Sender WorkerValue),
      i < j ∧ catchJobs kind a = work.jobs.val ∧
      (OrdinaryDispatch (Leap.Host.Generated.Body.Kernel.parse.Work.run work) →
        (catchFineBody kind a).ReadsWithin OutsideTransport) ∧
    ∃ (c1 : Call) (a1 : SessionArgs c1) (anc1 : Option (Activation r.p))
      (f1 : CursorState (r.code (.abi c1 a1)).body.Frame)
      (p_ch' : Nat) (_ : p_ch' < i)
      (rx' : std.sync.mpsc.Receiver WorkerValue) (t_ch' : Nat)
      (c' : parse.checkers.Checkers) (res' : PureSite.Reply .checkersRun → (coarseEntry c1 a1).body.Frame),
      ∃ u1 drops1, ⟨act, anc1, .abi c1 a1, f1, u1, drops1⟩ ∈ (r.states i).activations.stack act.lane ∧
      r.log[p_ch']'(by omega) = ⟨act, .returnSite ⟨.channelNew .result, (), (tx, rx'), t_ch'⟩⟩ ∧
      StepsTo ((coarseEntry c1 a1).body.expand Twin.fineOp).step
        (.caller (coarseEntry c1 a1).body.entry)
        (cursorFor act (r.log.take p_ch'))
        (.inOp .checkersRun (c', work) res' (Twin.fineOp .checkersRun (c', work)).entry) [] := by
  have step := (r.step j hj).stack
  rw [label] at step
  obtain ⟨_, _, _, _, suspended, enter⟩ :=
    Leap.Host.PageCacheReplies.thread_beginSite (r.history j hj.le) step parent
  obtain ⟨work, i, hi, act, _, tx, _, lt, sent, same, safe⟩ :=
    Leap.Host.PageCacheReplies.thread_catch_origin (r.toPoolCellTrace host) r.pinned suspended enter kind a req
  exact ⟨work, i, hi, act, tx, lt, same, safe, abi_sendTask_origin host r hi sent⟩

/-- Sites tracked by the page-cache replay invariant (excluded from `stagedDrop`, `nonBodySite`,
and `atomicUpdate`). -/
def isTrackedSite : Generated.Site → Bool
  | .mutexNew (.residents _) | .mutexUnlock (.residents _)
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMutBack _
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1
  | .catchWorker_parse_Input_recheck_0
  | .send .task | .send .result => true
  | _ => false

private theorem isTrackedSite_imp_pageSite {s : Generated.Site} (h : isTrackedSite s = true) :
    isTrackedPageSite s = true := by
  cases s with
  | mutexNew m => cases m <;> simp [isTrackedSite] at h; rfl
  | mutexUnlock m => cases m <;> simp [isTrackedSite] at h; rfl
  | onceLockNew _ _ | onceLockGetOrInit _ _ | onceLockGetMutBack _
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 | send _ => rfl
  | _ => cases h

private theorem isTrackedSite_not_deliverTail {s : Generated.Site}
    (h : isTrackedSite s = true) (hns : s ≠ .send .result) : isDeliverTailSite s = false := by
  cases s with
  | mutexNew m => cases m <;> simp [isTrackedSite] at h; rfl
  | mutexUnlock m => cases m <;> simp [isTrackedSite] at h; rfl
  | onceLockNew _ _ | onceLockGetOrInit _ _ | onceLockGetMutBack _
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 => rfl
  | send k => cases k with
    | task => rfl
    | result => exact (hns rfl).elim
  | _ => cases h

private theorem isTrackedSite_ne_recvTask {s : Generated.Site} (h : isTrackedSite s = true) :
    s ≠ .recv .task := by
  intro heq; subst heq; cases h

/-- Origin of a tracked site read emitted by a live parent frame `sf`: either inside a `Twin.fineOp`
of a coarse body (`abi`, `thread`/`Work.run`, or `catchWorker`), or inside a `OnceLock` initializer
closure (`onceLockInitCode`), or a `.send .result` in `threadEntryCode`'s `deliver` tail. -/
inductive ReadOrigin {A : ABI} {p : Nat} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry) (tags : PageTags)
    (q : Cursor Generated.signature) (site : Generated.Site) (arg : Generated.Arg site) :
    Entry A → Prop where
  | fineOp {e : Entry A} {α : Type} (b : Body pureSignature α) (q_b : Cursor Generated.signature)
      (key : PureSite) (arg_c : PureSite.Arg key) (cs : Cursor pureSignature)
      (f' : b.Frame) (resume : PureSite.Reply key → b.Frame)
      (used : Cursor Generated.signature) (g : (Twin.fineOp key arg_c).Frame) (res_op)
      (hq_sub : ∀ r ∈ q_b, r ∈ q)
      (hused_sub : used <:+ q_b)
      (hst_b : StepsTo b.step b.entry cs f' [])
      (hn_b : b.next f' = .read key arg_c resume)
      (hreal : RealizedBy Twin.fineOp q_b cs used)
      (hA : A_coarse (PagesValid tags) key arg_c)
      (hop : StepsTo (Twin.fineOp key arg_c).step (Twin.fineOp key arg_c).entry used g [])
      (hn_op : (Twin.fineOp key arg_c).next g = .read site arg res_op)
      (hctx : match e with
        | .abi c a => (⟨α, b⟩ : Σ β, Body pureSignature β) = ⟨_, abi.coarseBody c a⟩ ∧ q_b = q
        | .thread _ => ∃ u0 queue work tx t_rv,
            q = u0 ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: q_b ∧
            noRecvTask q_b ∧ (⟨α, b⟩ : Σ β, Body pureSignature β) = ⟨_, Leap.Host.Twin.Body.Kernel.parse.Work.run work⟩
        | .site .catchWorker_parse_worker_entry_0 a =>
            (⟨α, b⟩ : Σ β, Body pureSignature β) = ⟨_, catchTwinBody .workerCursor a⟩ ∧ q_b = q
        | .site .catchWorker_parse_worker_entry_1 a =>
            (⟨α, b⟩ : Σ β, Body pureSignature β) = ⟨_, catchTwinBody .workerShared a⟩ ∧ q_b = q
        | .site .catchWorker_parse_Input_recheck_0 a =>
            (⟨α, b⟩ : Σ β, Body pureSignature β) = ⟨_, catchTwinBody .recheck a⟩ ∧ q_b = q
        | _ => False) :
      ReadOrigin abi tags q site arg e
  | superInit {k : PageRecordKind} {ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
      {si : Usize} {c : storage.page_cache.Cache k.Elem}
      (hc : CacheTagged tags c)
      (htag : ∃ k', tags.superTag ol.cell = some (k', c.image, si.val))
      (hsite : site = .onceLockNew k .page) :
      ReadOrigin abi tags q site arg (.site (.onceLockGetOrInit k .super) (ol, (si, c)))
  | pageInit {k : PageRecordKind} {ol1 : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)}
      {c : storage.page_cache.Cache k.Elem} {pg : Usize}
      {fr : (onceLockInitCode k .page (c, pg)).Frame} {res_i}
      (hc : CacheTagged tags c)
      (htag : tags.pageTag ol1.cell = some (k, c.image, pg.val))
      (hst : StepsTo (onceLockInitCode k .page (c, pg)).step
        (onceLockInitCode k .page (c, pg)).entry q fr [])
      (hn : (onceLockInitCode k .page (c, pg)).next fr = .read site arg res_i) :
      ReadOrigin abi tags q site arg (.site (.onceLockGetOrInit k .page) (ol1, (c, pg)))
  | sendResult {start : ThreadStart} {tx : std.sync.mpsc.Sender WorkerValue} {val : WorkerValue}
      (hs : site = .send .result) (ha : HEq arg (tx, val))
      (hval : WorkerValueOK (PagesValid tags) val) :
      ReadOrigin abi tags q site arg (.thread start)

private theorem catchSite_stepsTo_read {ck : CatchKind} {a : ck.Arg}
    {q : Cursor Generated.signature} {site : Generated.Site} {arg : Generated.Arg site} {res}
    {fr : ((catchFineBody ck a).bind fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).Frame}
    (hst : StepsTo ((catchFineBody ck a).bind fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).step
      ((catchFineBody ck a).bind fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).entry q fr [])
    (hn : ((catchFineBody ck a).bind fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).next fr =
      .read site arg res) :
    ∃ fr' res', StepsTo (catchFineBody ck a).step
      (catchFineBody ck a).entry q fr' [] ∧
      (catchFineBody ck a).next fr' = .read site arg res' := by
  rcases StepsTo.of_bind hst with ⟨f1, rfl, h1⟩ | ⟨_, _, _, rfl, _, h2⟩
  · dsimp only [Body.bind] at hn
    cases h1n : (catchFineBody ck a).next f1 with
    | read s' a' r' => rw [h1n] at hn; cases hn; exact ⟨f1, r', h1, h1n⟩
    | _ => rw [h1n] at hn; cases hn
  · simp only [Body.bind, Body.lift, Next.translate] at hn
    cases hn

/-- Unified decomposition of any tracked site read emitted by a live parent frame `sf`. -/
private theorem parent_read_origin {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {history : List (Label A p)}
    {sf : Saved code p} {evs0 : List BindEvent} {fp : (code sf.entry).body.Frame}
    {site : Generated.Site} {arg : Generated.Arg site} {res}
    (hpinned : CodePinned code entry)
    (htracked : isTrackedSite site = true)
    (hnl : sf.entry.resourceLeaf = false)
    (hcur : CursorPageOK tags (cursorFor sf.activation history))
    (hentry : SavedEntryOK abi tags sf.entry)
    (halloc : SavedAllocOK abi tags history sf)
    (hevs_cur : evs0.filterMap BindEvent.reply = cursorFor sf.activation history)
    (hpref : BodyPrefix (code sf.entry).body (.running (code sf.entry).body.entry) evs0 (.running fp))
    (hnext : (code sf.entry).body.next fp = .read site arg res) :
    ReadOrigin abi tags (cursorFor sf.activation history) site arg sf.entry := by
  rcases sf with ⟨owner, ancestor, e, frame, unw, drops⟩
  dsimp only [SavedAllocOK] at halloc
  dsimp only at hnl hentry hcur hevs_cur hpref hnext ⊢
  cases e with
  | abi c a =>
    have hcode := hpinned.abi c a
    revert fp res hpref hnext; rw [hcode]; intro fp res hpref hnext
    obtain ⟨fr, res', hst, hnr⟩ := Body.SameHistories.stepsTo_read (abi.sameHistories c a) hpref hnext
    rw [hevs_cur] at hst
    obtain ⟨key, arg_c, cs, f', resume, used, g, res_op, hst_b, hn_b, hreal, hsuf, hA, hop, hn_op⟩ :=
      expand_prefix_relOK (abi.relOK (PagesValid tags) c a hentry) hcur halloc hst hnr
    exact .fineOp (abi.coarseBody c a) (cursorFor owner history) key arg_c cs f' resume used g res_op
      (fun _ h => h) hsuf hst_b hn_b hreal hA hop hn_op ⟨rfl, rfl⟩
  | thread start =>
    have hcode := hpinned.thread start
    revert fp res hpref hnext; rw [hcode]; intro fp res hpref hnext
    have hst0 := BodyPrefix.to_stepsTo hpref []
    rw [List.append_nil, hevs_cur] at hst0
    by_cases hsr : site = .send .result
    · subst hsr
      obtain ⟨tx, val⟩ := arg
      obtain ⟨queue, work, t_rv, reusable, u0, pre_work, v, hq_eq, hno_pv, hpre_eval⟩ :=
        serveLoop_stepsTo_sendResult_split hst0 hnext
      have hwork_ok : WorkOK (PagesValid tags) work := by
        have hm : ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ ∈ cursorFor owner history := by
          rw [hq_eq]; exact List.mem_append_right _ List.mem_cons_self
        exact hcur _ hm
      have hcur_pre : CursorPageOK tags pre_work :=
        hcur.subset (fun r hr => by rw [hq_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
      have halloc_pv := halloc u0 queue work tx t_rv (pre_work ++ v) hq_eq hno_pv
      have halloc_pre : ExpandAllocOK tags (Leap.Host.Twin.Body.Kernel.parse.Work.run work) pre_work :=
        halloc_pv.of_prefix
      have htwin_eval := Body.SameHistories.eval_eq (workRun_sameHistories work) hpre_eval
      have hval_ok : WorkerValueOK (PagesValid tags) val :=
        expand_eval_relOK (workRun_relOK (PagesValid tags) work hwork_ok) hcur_pre halloc_pre htwin_eval
      exact .sendResult rfl HEq.rfl hval_ok
    · obtain ⟨queue, work, tx, t_rv, u0, q_work, bfw, res_w, hmem_rv, hq_eq, hstw, hnw⟩ :=
        serveLoop_stepsTo_workRun hst0 (isTrackedSite_ne_recvTask htracked)
          (isTrackedSite_not_deliverTail htracked hsr) hnext
      have hno_qw : noRecvTask q_work :=
        stepsTo_cursor_readsWithin (workRun_noRecvTask work) .entry hstw
      have hwork_ok : WorkOK (PagesValid tags) work := hcur _ hmem_rv
      have hcur_qw : CursorPageOK tags q_work :=
        hcur.subset (fun r hr => by rw [hq_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr))
      have halloc_qw := halloc u0 queue work tx t_rv q_work hq_eq hno_qw
      obtain ⟨fr, res', hst_exp, hnr_exp⟩ := Body.SameHistories.stepsTo_read_cursor (workRun_sameHistories work) hstw hnw
      obtain ⟨key, arg_c, cs, f', resume, used, g, res_op, hst_b, hn_b, hreal, hsuf, hA, hop, hn_op⟩ :=
        expand_prefix_relOK (workRun_relOK (PagesValid tags) work hwork_ok) hcur_qw halloc_qw hst_exp hnr_exp
      exact .fineOp (Leap.Host.Twin.Body.Kernel.parse.Work.run work) q_work key arg_c cs f' resume used g res_op
        (fun r hr => by rw [hq_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr))
        hsuf hst_b hn_b hreal hA hop hn_op ⟨u0, queue, work, tx, t_rv, hq_eq, hno_qw, rfl⟩
  | stagedDrop path =>
    have hcode := hpinned.stagedDrop path
    revert fp res hpref hnext; rw [hcode]; intro fp res hpref hnext
    have hst0 := BodyPrefix.to_stepsTo hpref []
    rw [List.append_nil, hevs_cur] at hst0
    have hr := hst0.readsWithin (stagedDrop_noTrackedPageSite path) hnext
    exact absurd (isTrackedSite_imp_pageSite htracked) (by rw [hr]; decide)
  | site k a =>
    have hcode := hpinned.site k a
    revert fp res hpref hnext; rw [hcode]; intro fp res hpref hnext
    have hst0 := BodyPrefix.to_stepsTo hpref []
    rw [List.append_nil, hevs_cur] at hst0
    cases k with
    | catchWorker_parse_worker_entry_0 =>
      obtain ⟨st, o, f⟩ := a
      obtain ⟨fr1, res1, hst1, hnr1⟩ := catchSite_stepsTo_read (ck := .workerCursor) (a := (st, o, f)) hst0 hnext
      obtain ⟨fr, res', hst_exp, hnr_exp⟩ := Body.SameHistories.stepsTo_read_cursor (catch_sameHistories .workerCursor (st, o, f)) hst1 hnr1
      obtain ⟨key, arg_c, cs, f', resume, used, g, res_op, hst_b, hn_b, hreal, hsuf, hA, hop, hn_op⟩ :=
        expand_prefix_relOK (catchWorkerCursor_relOK (PagesValid tags) st o hentry) hcur halloc hst_exp hnr_exp
      exact .fineOp (catchTwinBody .workerCursor (st, o, f)) (cursorFor owner history)
        key arg_c cs f' resume used g res_op (fun _ h => h) hsuf hst_b hn_b hreal hA hop hn_op ⟨rfl, rfl⟩
    | catchWorker_parse_worker_entry_1 =>
      obtain ⟨st, o, f⟩ := a
      obtain ⟨fr1, res1, hst1, hnr1⟩ := catchSite_stepsTo_read (ck := .workerShared) (a := (st, o, f)) hst0 hnext
      obtain ⟨fr, res', hst_exp, hnr_exp⟩ := Body.SameHistories.stepsTo_read_cursor (catch_sameHistories .workerShared (st, o, f)) hst1 hnr1
      obtain ⟨key, arg_c, cs, f', resume, used, g, res_op, hst_b, hn_b, hreal, hsuf, hA, hop, hn_op⟩ :=
        expand_prefix_relOK (catchWorkerShared_relOK (PagesValid tags) st o hentry) hcur halloc hst_exp hnr_exp
      exact .fineOp (catchTwinBody .workerShared (st, o, f)) (cursorFor owner history)
        key arg_c cs f' resume used g res_op (fun _ h => h) hsuf hst_b hn_b hreal hA hop hn_op ⟨rfl, rfl⟩
    | catchWorker_parse_Input_recheck_0 =>
      obtain ⟨st, o, f⟩ := a
      obtain ⟨fr1, res1, hst1, hnr1⟩ := catchSite_stepsTo_read (ck := .recheck) (a := (st, o, f)) hst0 hnext
      obtain ⟨fr, res', hst_exp, hnr_exp⟩ := Body.SameHistories.stepsTo_read_cursor (catch_sameHistories .recheck (st, o, f)) hst1 hnr1
      obtain ⟨key, arg_c, cs, f', resume, used, g, res_op, hst_b, hn_b, hreal, hsuf, hA, hop, hn_op⟩ :=
        expand_prefix_relOK (catchRecheck_relOK (PagesValid tags) st o hentry) hcur halloc hst_exp hnr_exp
      exact .fineOp (catchTwinBody .recheck (st, o, f)) (cursorFor owner history)
        key arg_c cs f' resume used g res_op (fun _ h => h) hsuf hst_b hn_b hreal hA hop hn_op ⟨rfl, rfl⟩
    | onceLockGetOrInit pk lv =>
      cases lv with
      | super =>
        obtain ⟨ol, si, c⟩ := a
        have hs := hst0.readsWithin (onceLockInitSuper_readsOnly pk (si, c)) hnext
        exact .superInit hentry.1 hentry.2 hs
      | page =>
        obtain ⟨ol1, c, pg⟩ := a
        exact .pageInit hentry.1 hentry.2 hst0 hnext
    | atomicUpdate =>
      have hbad := hst0.readsWithin (atomicUpdate_noTrackedPageSite (A := A) a) hnext
      exact absurd (isTrackedSite_imp_pageSite htracked) (by rw [hbad]; decide)
    | localKeyGet => cases hnl
    | _ => simp [siteEntryCode, primitiveEntryCode] at hnext

/-! #### Per-step preservation lemmas -/

theorem fineOp_catchWorker_stepsTo_read (ck : CatchKind) (a : ck.Arg)
    {q : Cursor Generated.signature} {g : (Twin.fineOp (.catchWorker ck) a).Frame}
    {site : Generated.Site} {arg : Generated.Arg site} {res}
    (hst : StepsTo (Twin.fineOp (.catchWorker ck) a).step
      (Twin.fineOp (.catchWorker ck) a).entry q g [])
    (hn : (Twin.fineOp (.catchWorker ck) a).next g = .read site arg res) :
    match ck with
    | .workerCursor => site = .catchWorker_parse_worker_entry_0 ∧ HEq arg a
    | .workerShared => site = .catchWorker_parse_worker_entry_1 ∧ HEq arg a
    | .recheck => site = .catchWorker_parse_Input_recheck_0 ∧ HEq arg a := by
  cases ck with
  | workerCursor =>
    obtain ⟨s, o, f⟩ := a
    rcases StepsTo.of_read hst with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩
    · cases hn; exact ⟨rfl, HEq.rfl⟩
    · simp [Twin.fineOp, Leap.Host.Generated.Body.TwinLower.catchWorker_workerCursor, Body.read] at hn
  | workerShared =>
    obtain ⟨s, o, f⟩ := a
    rcases StepsTo.of_read hst with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩
    · cases hn; exact ⟨rfl, HEq.rfl⟩
    · simp [Twin.fineOp, Leap.Host.Generated.Body.TwinLower.catchWorker_workerShared, Body.read] at hn
  | recheck =>
    obtain ⟨s, o, f⟩ := a
    rcases StepsTo.of_read hst with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩
    · cases hn; exact ⟨rfl, HEq.rfl⟩
    · simp [Twin.fineOp, Leap.Host.Generated.Body.TwinLower.catchWorker_recheck, Body.read] at hn

private theorem not_resourceLeaf_of_tracked_read {A : ABI} {code : CodeTable A}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (hpinned : CodePinned code entry) {e : Entry A} {evs : List BindEvent}
    {g : (code e).body.Frame} {site : Generated.Site} {arg : Generated.Arg site} {res}
    (htracked : isTrackedSite site = true)
    (hpref : BodyPrefix (code e).body (.running (code e).body.entry) evs (.running g))
    (hnr : (code e).body.next g = .read site arg res) :
    e.resourceLeaf = false := by
  cases e with
  | abi _ _ | thread _ | stagedDrop _ => rfl
  | site k a =>
    cases k with
    | localKeyGet =>
      have hcode := hpinned.site .localKeyGet a
      revert g res hpref hnr; rw [hcode]; intro g res hpref hnr
      cases g <;> simp [siteEntryCode, leafEntryCode] at hnr
      cases hnr; cases htracked
    | atomicUpdate =>
      have hcode := hpinned.site .atomicUpdate a
      revert g res hpref hnr; rw [hcode]; intro g res hpref hnr
      have hst := BodyPrefix.to_stepsTo hpref []
      have hbad := hst.readsWithin (atomicUpdate_noTrackedPageSite (A := A) a) hnr
      exact absurd (isTrackedSite_imp_pageSite htracked) (by rw [hbad]; decide)
    | _ => rfl

private theorem step_beginSite_entryOK {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {history : List (Label A p)}
    {s : Resources code p} {owner : Activation p} {ancestor : Option (Activation p)}
    {e : Entry A} {f : CursorState (code e).body.Frame} {g : (code e).body.Frame}
    {t : ResourceId p .invocation} {site : Generated.Site} {arg : Generated.Arg site}
    {drops : List DropItem}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (htop : ⟨owner, ancestor, e, f, false, drops⟩ ∈ s.activations.stack owner.lane)
    (hsusp : SuspendedAt ⟨owner, ancestor, e, f, false, drops⟩ history)
    (hatBind : BodyPrefix (code e).body f [.enter t.serial site arg] (.waiting g t.serial)) :
    SavedEntryOK abi tags (.site site arg) := by
  have hsf := inv.stackOK owner.lane _ htop
  have hcur := inv.cursorPageOK owner
  obtain ⟨res, hp0, hnr⟩ := parent_beginSite_read hsusp hatBind
  have getOrigin : isTrackedSite site = true →
      ReadOrigin abi tags (cursorFor owner history) site arg e := by
    intro htr
    have hnl := not_resourceLeaf_of_tracked_read hpinned htr hp0 hnr
    have hev : (e.events owner history).filterMap BindEvent.reply = cursorFor owner history := by
      simp [Entry.events, hnl, bindEvents_replies]
    exact parent_read_origin hpinned htr hnl hcur hsf.1 hsf.2 hev hp0 hnr
  cases site with
  | catchWorker_parse_worker_entry_0 =>
    rcases getOrigin rfl with
      ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, _, _, _, _, _, hA, hop, hn_op, _⟩
      | ⟨_, _, hne⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hne, _, _⟩
    · have hkey : key = .catchWorker .workerCursor := by
        by_contra hne
        exact (hop.readsWithin (fineOp_noCatchWorker .workerCursor key arg_c hne) hn_op) rfl
      subst hkey
      obtain ⟨_, harg⟩ := fineOp_catchWorker_stepsTo_read .workerCursor arg_c hop hn_op
      cases eq_of_heq harg
      exact hA
    · cases hne
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hne
  | catchWorker_parse_worker_entry_1 =>
    rcases getOrigin rfl with
      ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, _, _, _, _, _, hA, hop, hn_op, _⟩
      | ⟨_, _, hne⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hne, _, _⟩
    · have hkey : key = .catchWorker .workerShared := by
        by_contra hne
        exact (hop.readsWithin (fineOp_noCatchWorker .workerShared key arg_c hne) hn_op) rfl
      subst hkey
      obtain ⟨_, harg⟩ := fineOp_catchWorker_stepsTo_read .workerShared arg_c hop hn_op
      cases eq_of_heq harg
      exact hA
    · cases hne
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hne
  | catchWorker_parse_Input_recheck_0 =>
    rcases getOrigin rfl with
      ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, _, _, _, _, _, hA, hop, hn_op, _⟩
      | ⟨_, _, hne⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hne, _, _⟩
    · have hkey : key = .catchWorker .recheck := by
        by_contra hne
        exact (hop.readsWithin (fineOp_noCatchWorker .recheck key arg_c hne) hn_op) rfl
      subst hkey
      obtain ⟨_, harg⟩ := fineOp_catchWorker_stepsTo_read .recheck arg_c hop hn_op
      cases eq_of_heq harg
      exact hA
    · cases hne
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hne
  | onceLockGetOrInit pk lv =>
    rcases getOrigin rfl with
      ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, hq_sub, hused_sub, _, _, _, hA, hop, hn_op, _⟩
      | ⟨_, _, hne⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hne, _, _⟩
    · have hkey : key = .pagesGet pk := by
        by_contra hne
        exact (hop.readsWithin (fineOp_noOnceLockGetOrInit pk lv key arg_c hne) hn_op) rfl
      subst hkey
      obtain ⟨pg_p, idx⟩ := arg_c
      cases lv with
      | super =>
        obtain ⟨ol, si, c⟩ := arg
        obtain ⟨rfl, h1, hg1⟩ := pagesGet_stepsTo_super pk hop hn_op
        refine ⟨hA, ?_⟩
        rw [← hg1]
        exact hA.2 si.val h1
      | page =>
        obtain ⟨ol1, c, pg⟩ := arg
        obtain ⟨rfl, ol, si, sub_idx, sub, t₁, hused_eq, hsi_v, hsub_v, ⟨h1, hg1⟩, ⟨h2, hg2⟩⟩ :=
          pagesGet_stepsTo_page pk hop hn_op
        have hmem_sup : ⟨.onceLockGetOrInit pk .super, (ol, (si, pg_p.cache)), sub, t₁⟩ ∈
            cursorFor owner history :=
          hq_sub _ (hused_sub.subset (by rw [hused_eq]; exact List.mem_cons_self))
        obtain ⟨img', si', hsup_tag, hsub_tags⟩ := hcur _ hmem_sup
        obtain ⟨k', hsup_c⟩ := hA.2 si.val h1
        rw [hg1, hsup_tag] at hsup_c
        obtain ⟨_, hpair⟩ := Prod.mk.inj (Option.some.inj hsup_c)
        obtain ⟨rfl, hsi_eq⟩ := Prod.mk.inj hpair
        have hpg_eq : si' * 64 + sub_idx.val = pg.val := by
          rw [hsi_eq, hsi_v, hsub_v]
          exact Nat.div_add_mod' pg.val 64
        refine ⟨hA, ?_⟩
        rw [← hg2, ← hpg_eq]
        exact hsub_tags sub_idx.val h2
    · cases hne
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hne
  | _ => trivial

private theorem step_onceLockInit_cells {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {owner : Activation p} {tk : ResourceId p .invocation}
    {k : PageRecordKind} {lv : OnceLockLevel}
    {ol : std.sync.once_lock.OnceLock (lv.Value k)} {val : lv.Value k}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s ⟨owner, .onceLockInit tk k lv ol val⟩ t) :
    PageCellsInv tags t.cells := by
  obtain ⟨_, ⟨_, _, hent, ht_cells, -⟩, _⟩ := hstep.cells.heapAndAtomic
  have hact := hstep.stack.current
  change BracketStep code owner _ _ (some (.onceLockInit tk k lv ol val)) _ _ at hact
  generalize hs_eq : s.activations.stack owner.lane = stack at hact
  generalize t.activations.nextTicket = nt at hact
  generalize t.activations.stack owner.lane = after at hact
  match hact with
  | @BracketStep.onceLockInit _ _ _ _ _ _ _ _ _ fn _ child drops _ done_ =>
    have htop : ⟨⟨owner.lane, tk⟩, some owner, .site (.onceLockGetOrInit k lv) (ol, fn), child, false, drops⟩ ∈
        s.activations.stack owner.lane := by rw [hs_eq]; exact List.mem_cons_self
    have hsf := inv.stackOK owner.lane _ htop
    have hframes := inv.actHist.frames owner.lane
    rw [hs_eq] at hframes
    cases hframes with
    | cons _ _ hsusp _ =>
      obtain ⟨last, tail, result⟩ := done_
      have hfin : FinishedAt code ⟨owner.lane, tk⟩ (.site (.onceLockGetOrInit k lv) (ol, fn)) val history :=
        ⟨last, by simpa using hsusp.append tail, result⟩
      have hcode := hpinned.site (.onceLockGetOrInit k lv) (ol, fn)
      have hev : (onceLockInitCode k lv fn).eval (onceLockInitCode k lv fn).entry
          (cursorFor ⟨owner.lane, tk⟩ history) = ok (val, []) := by
        have hcur_eq : (Entry.site (A := A) (.onceLockGetOrInit k lv) (ol, fn)).cursor ⟨owner.lane, tk⟩ history =
            cursorFor ⟨owner.lane, tk⟩ history := by
          simp [Entry.cursor, Entry.resourceLeaf, isResourceSite]
        have h1 := hfin.eval []
        rw [hcode, hcur_eq, List.append_nil] at h1
        simpa [siteEntryCode, id] using h1
      cases lv with
      | super =>
        obtain ⟨si, c⟩ := fn
        obtain ⟨_, k', hsup_c⟩ := hsf.1
        have hsuper_alloc : SuperInitAllocOK tags k si c (cursorFor ⟨owner.lane, tk⟩ history) := hsf.2
        have hsub := onceLockInitSuper_eval k hev hsuper_alloc
        refine inv.cells.step_onceLockInit_super hent ht_cells (fun img' si' htag => ?_)
        rw [htag] at hsup_c
        obtain ⟨_, hpair⟩ := Prod.mk.inj (Option.some.inj hsup_c)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hsub
      | page =>
        obtain ⟨c, pg⟩ := fn
        obtain ⟨hc, hpg_tag⟩ := hsf.1
        have hcur := inv.cursorPageOK ⟨owner.lane, tk⟩
        have hdec := onceLockInitPage_eval k hev (fun g₀ t hm => (hcur.mutexLock_of_cache hc g₀ t hm).2)
        refine inv.cells.step_onceLockInit_page hent ht_cells (fun img' pg' htag => ?_)
        rw [htag] at hpg_tag
        obtain ⟨_, hpair⟩ := Prod.mk.inj (Option.some.inj hpg_tag)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hdec

/-- Preservation of `SavedAllocOK` on the emitting parent frame `owner` when `r` is returned,
given the `ExpandAllocAt` proof for any coarse body and the `SuperInitAllocOK` proof for any
`.super` initializer. -/
private theorem savedAllocOK_snoc {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags tags' : PageTags} {history : List (Label A p)}
    {owner : Activation p} {ancestor : Option (Activation p)} {e : Entry A}
    {f g : CursorState (code e).body.Frame} {u : Bool} {d₁ d₂ : List DropItem}
    {r : ReplyAt Generated.signature}
    (hle : tags.Le tags')
    (hold : SavedAllocOK abi tags history ⟨owner, ancestor, e, f, u, d₁⟩)
    (hcoarse : match e with
      | .abi c a => ExpandAllocAt tags' (abi.coarseBody c a) (cursorFor owner history) r
      | .thread _ => r.site = .recv .task ∨
          ∀ u0 queue work tx t_rv q_w,
            cursorFor owner history = u0 ++ ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ :: q_w →
            noRecvTask q_w →
            ExpandAllocAt tags' (Leap.Host.Twin.Body.Kernel.parse.Work.run work) q_w r
      | .site .catchWorker_parse_worker_entry_0 a =>
          ExpandAllocAt tags' (catchTwinBody .workerCursor a) (cursorFor owner history) r
      | .site .catchWorker_parse_worker_entry_1 a =>
          ExpandAllocAt tags' (catchTwinBody .workerShared a) (cursorFor owner history) r
      | .site .catchWorker_parse_Input_recheck_0 a =>
          ExpandAllocAt tags' (catchTwinBody .recheck a) (cursorFor owner history) r
      | .site (.onceLockGetOrInit k .super) (_, (si, c)) =>
          r.site ≠ .onceLockNew k .page ∨
          ∀ ol1 t, r = ⟨.onceLockNew k .page, (), ol1, t⟩ →
            tags'.pageTag ol1.cell = some (k, c.image, si.val * 64 + countOnceLockNew k .page (cursorFor owner history))
      | _ => True) :
    SavedAllocOK abi tags' (history ++ [⟨owner, .returnSite r⟩]) ⟨owner, ancestor, e, g, u, d₂⟩ := by
  have hold' := hold.mono hle
  unfold SavedAllocOK at hold' ⊢
  dsimp only at hold' ⊢
  rw [cursorFor_snoc_return_self]
  cases e with
  | abi c a => exact hold'.snoc hcoarse
  | thread _ =>
    rcases hcoarse with hrv | hother
    · exact ThreadAllocOK.snoc_recvTask hrv
    · by_cases hrv : r.site = .recv .task
      · exact ThreadAllocOK.snoc_recvTask hrv
      · exact hold'.snoc_other hrv hother
  | stagedDrop _ => trivial
  | site k a =>
    cases k with
    | catchWorker_parse_worker_entry_0 => exact hold'.snoc hcoarse
    | catchWorker_parse_worker_entry_1 => exact hold'.snoc hcoarse
    | catchWorker_parse_Input_recheck_0 => exact hold'.snoc hcoarse
    | onceLockGetOrInit pk lv =>
      cases lv with
      | super =>
        obtain ⟨ol, si, c⟩ := a
        rcases hcoarse with hne | hpg
        · exact hold'.snoc_other hne
        · cases r with
          | mk s' a' v' t' =>
            by_cases hs : s' = .onceLockNew pk .page
            · subst hs
              cases a'
              exact hold'.snoc_page (hpg v' t' rfl)
            · exact hold'.snoc_other hs
      | page => trivial
    | _ => trivial

/-- Helper: `ExpandAllocAt` is vacuously `True` whenever `r.site` is neither
`.mutexNew (.residents _)` nor `.onceLockNew _ .super`. -/
private theorem expandAllocAt_nonAlloc {tags : PageTags} {α : Type} {b : Body pureSignature α}
    {q_pre : Cursor Generated.signature} {r : ReplyAt Generated.signature}
    (h1 : ∀ k, r.site ≠ .mutexNew (.residents k))
    (h2 : ∀ k, r.site ≠ .onceLockNew k .super) :
    ExpandAllocAt tags b q_pre r := by
  intro key arg cs f' resume used g res _ _ _ _ _
  cases key with
  | pagesNew k =>
    obtain ⟨img, len⟩ := arg
    cases r with
    | mk s a v t =>
      cases s with
      | mutexNew m => cases m with
        | residents k' => exact (h1 k' rfl).elim
        | _ => trivial
      | onceLockNew k' lv => cases lv with
        | super => exact (h2 k' rfl).elim
        | page => trivial
      | _ => trivial
  | pagesRenewed k =>
    cases r with
    | mk s a v t =>
      cases s with
      | mutexNew m => cases m with
        | residents k' => exact (h1 k' rfl).elim
        | _ => trivial
      | onceLockNew k' lv => cases lv with
        | super => exact (h2 k' rfl).elim
        | page => trivial
      | _ => trivial
  | _ => trivial

/-- Preservation of `ExpandAllocAt` for `.mutexNew (.residents k)` or `.onceLockNew k .super`
using `RealizedBy.det_prefix` to equate any decomposition with the unique active `.pagesNew`/`.pagesRenewed`. -/
private theorem expandAllocAt_of_det {tags' : PageTags} {α : Type} {b : Body pureSignature α}
    {q_b : Cursor Generated.signature} {r : ReplyAt Generated.signature}
    {key₀ : PureSite} {arg₀ : PureSite.Arg key₀} {cs₀ : Cursor pureSignature}
    {f₀ : b.Frame} {res₀ : PureSite.Reply key₀ → b.Frame}
    {used₀ : Cursor Generated.signature} {g₀ : (Twin.fineOp key₀ arg₀).Frame} {rop₀}
    (hst₀ : StepsTo b.step b.entry cs₀ f₀ [])
    (hn₀ : b.next f₀ = .read key₀ arg₀ res₀)
    (hreal₀ : RealizedBy Twin.fineOp q_b cs₀ used₀)
    (hop₀ : StepsTo (Twin.fineOp key₀ arg₀).step (Twin.fineOp key₀ arg₀).entry used₀ g₀ [])
    (hnop₀ : (Twin.fineOp key₀ arg₀).next g₀ = .read r.site r.arg rop₀)
    (htag : ExpandAllocTag tags' key₀ arg₀ used₀ r) :
    ExpandAllocAt tags' b q_b r := by
  intro key arg cs f' resume used g res hst hn hreal hop hnop
  obtain ⟨_, hused, hk, harg⟩ :=
    RealizedBy.det_prefix hst hn hreal hop hnop hst₀ hn₀ hreal₀ hop₀ hnop₀
  clear hst hn hreal hop hnop hst₀ hn₀ hreal₀ hop₀ hnop₀ res₀ g₀ rop₀
  cases hk
  cases eq_of_heq harg
  cases hused
  exact htag

/-- Helper for `.returnSite` of the three tag-allocating sites (`.mutexNew (.residents k)`,
`.onceLockNew k .super`, `.onceLockNew k .page`): extends `tags` to `tags'` with `tags.Le tags'`,
preserves `PageCellsInv`, proves `ReplyPageOK`, and proves `SavedAllocOK` on the parent frame. -/
private theorem step_returnSite_alloc {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {history : List (Label A p)}
    {s t : Resources code p} {owner : Activation p} {ancestor : Option (Activation p)}
    {e : Entry A} {fp : (code e).body.Frame} {g : CursorState (code e).body.Frame}
    {pdrops pdrops' : List DropItem} {r : ReplyAt Generated.signature}
    {tls : ThreadLocal p} {pos : Nat} {preds : List Nat}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hpar : ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ ∈ s.activations.stack owner.lane)
    (hsusp : SuspendedAt ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ history)
    (hresume : BodyPrefix (code e).body (.waiting fp r.ticket) [.leave r] g)
    (heff : SiteEffect owner tls pos s.cells r t.cells preds)
    (hsite : (∃ k, r.site = .mutexNew (.residents k)) ∨ (∃ k lv, r.site = .onceLockNew k lv)) :
    ∃ tags', tags.Le tags' ∧ PageCellsInv tags' t.cells ∧ ReplyPageOK tags' r ∧
      SavedAllocOK abi tags' (history ++ [⟨owner, .returnSite r⟩])
        ⟨owner, ancestor, e, g, false, pdrops'⟩ := by
  have htracked : isTrackedSite r.site = true := by
    rcases hsite with ⟨k, hs⟩ | ⟨k, lv, hs⟩ <;> rw [hs] <;> rfl
  have hsf := inv.stackOK owner.lane _ hpar
  have hcur := inv.cursorPageOK owner
  obtain ⟨res_r, hnr_r⟩ := bodyPrefix_waiting_leave_read hresume
  rcases hsusp.waiting_split fp r.ticket rfl with ⟨he, _⟩ | ⟨evs0, k', a', _, hevs, hp0, _⟩
  · cases he
  have hnl := not_resourceLeaf_of_tracked_read hpinned htracked hp0 hnr_r
  have hevs_cur : evs0.filterMap BindEvent.reply = cursorFor owner history := by
    have h1 := bindEvents_replies owner history
    have h2 : e.events owner history = bindEvents owner history := by simp [Entry.events, hnl]
    rw [← h2, hevs, List.filterMap_append] at h1
    simpa [List.filterMap, BindEvent.reply] using h1
  have horig := parent_read_origin hpinned htracked hnl hcur hsf.1 hsf.2 hevs_cur hp0 hnr_r
  rcases r with ⟨site, sarg, sval, stk⟩
  dsimp only at hsite heff horig
  rcases hsite with ⟨k, rfl⟩ | ⟨k, lv, rfl⟩
  · -- `.mutexNew (.residents k)`
    rcases horig with
      ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, _, _, hst_b, hn_b, hreal, _, hop, hn_op, hctx⟩
      | ⟨_, _, hbad⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hbad, _, _⟩
    · have hkey : key = .pagesNew k ∨ key = .pagesRenewed k := by
        by_contra hneither
        push Not at hneither
        exact (hop.readsWithin (fineOp_noMutexNew_residents k key arg_c hneither.1 hneither.2) hn_op) rfl
      rcases hkey with rfl | rfl
      · obtain ⟨img, len⟩ := arg_c
        have hparked := pagesNew_stepsTo_mutexNew k hop hn_op
        obtain ⟨hle, _, htag', hcells'⟩ := inv.cells.step_mutexNew_residents img heff hparked
        refine ⟨_, hle, hcells', trivial, savedAllocOK_snoc hle hsf.2 ?_⟩
        cases e with
        | abi c a =>
          obtain ⟨hb, hqb⟩ := hctx; cases hb; subst hqb
          exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
        | thread _ =>
          right
          obtain ⟨u0, queue, work, tx, t_rv, hq_eq, hno_qb, hb⟩ := hctx
          intro u1 queue1 work1 tx1 t_rv1 q_w1 hq1 hno1
          obtain ⟨_, heq_e, hqw_eq⟩ := split_last_recvTask_unique rfl rfl hno_qb hno1 (hq_eq.symm.trans hq1)
          have hwk : work = work1 := by cases heq_e; rfl
          subst hwk; subst hqw_eq; cases hb
          exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
        | site sk sa =>
          cases sk with
          | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
          | catchWorker_parse_Input_recheck_0 =>
            obtain ⟨hb, rfl⟩ := hctx; cases hb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | _ => cases hctx
        | stagedDrop _ => cases hctx
      · have hparked := pagesRenewed_stepsTo_mutexNew k hop hn_op
        obtain ⟨hle, _, htag', hcells'⟩ := inv.cells.step_mutexNew_residents arg_c.cache.image heff hparked
        refine ⟨_, hle, hcells', trivial, savedAllocOK_snoc hle hsf.2 ?_⟩
        cases e with
        | abi c a =>
          obtain ⟨hb, hqb⟩ := hctx; cases hb; subst hqb
          exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
        | thread _ =>
          right
          obtain ⟨u0, queue, work, tx, t_rv, hq_eq, hno_qb, hb⟩ := hctx
          intro u1 queue1 work1 tx1 t_rv1 q_w1 hq1 hno1
          obtain ⟨_, heq_e, hqw_eq⟩ := split_last_recvTask_unique rfl rfl hno_qb hno1 (hq_eq.symm.trans hq1)
          have hwk : work = work1 := by cases heq_e; rfl
          subst hwk; subst hqw_eq; cases hb
          exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
        | site sk sa =>
          cases sk with
          | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
          | catchWorker_parse_Input_recheck_0 =>
            obtain ⟨hb, rfl⟩ := hctx; cases hb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | _ => cases hctx
        | stagedDrop _ => cases hctx
    · cases hbad
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hbad
  · -- `.onceLockNew k lv`
    cases lv with
    | super =>
      rcases horig with
        ⟨b, q_b, key, arg_c, cs, f', resume, used, gop, res_op, _, _, hst_b, hn_b, hreal, _, hop, hn_op, hctx⟩
        | ⟨_, _, hbad⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hbad, _, _⟩
      · have hkey : key = .pagesNew k ∨ key = .pagesRenewed k := by
          by_contra hneither
          push Not at hneither
          exact (hop.readsWithin (fineOp_noOnceLockNew_super k key arg_c hneither.1 hneither.2) hn_op) rfl
        rcases hkey with rfl | rfl
        · obtain ⟨img, len⟩ := arg_c
          obtain ⟨hle, _, htag', hcells'⟩ :=
            inv.cells.step_onceLockNew_super img (countOnceLockNew k .super used) heff
          refine ⟨_, hle, hcells', trivial, savedAllocOK_snoc hle hsf.2 ?_⟩
          cases e with
          | abi c a =>
            obtain ⟨hb, hqb⟩ := hctx; cases hb; subst hqb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | thread _ =>
            right
            obtain ⟨u0, queue, work, tx, t_rv, hq_eq, hno_qb, hb⟩ := hctx
            intro u1 queue1 work1 tx1 t_rv1 q_w1 hq1 hno1
            obtain ⟨_, heq_e, hqw_eq⟩ := split_last_recvTask_unique rfl rfl hno_qb hno1 (hq_eq.symm.trans hq1)
            have hwk : work = work1 := by cases heq_e; rfl
            subst hwk; subst hqw_eq; cases hb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | site sk sa =>
            cases sk with
            | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
            | catchWorker_parse_Input_recheck_0 =>
              obtain ⟨hb, rfl⟩ := hctx; cases hb
              exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
            | _ => cases hctx
          | stagedDrop _ => cases hctx
        · obtain ⟨hle, _, htag', hcells'⟩ :=
            inv.cells.step_onceLockNew_super arg_c.cache.image (countOnceLockNew k .super used) heff
          refine ⟨_, hle, hcells', trivial, savedAllocOK_snoc hle hsf.2 ?_⟩
          cases e with
          | abi c a =>
            obtain ⟨hb, hqb⟩ := hctx; cases hb; subst hqb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | thread _ =>
            right
            obtain ⟨u0, queue, work, tx, t_rv, hq_eq, hno_qb, hb⟩ := hctx
            intro u1 queue1 work1 tx1 t_rv1 q_w1 hq1 hno1
            obtain ⟨_, heq_e, hqw_eq⟩ := split_last_recvTask_unique rfl rfl hno_qb hno1 (hq_eq.symm.trans hq1)
            have hwk : work = work1 := by cases heq_e; rfl
            subst hwk; subst hqw_eq; cases hb
            exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
          | site sk sa =>
            cases sk with
            | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
            | catchWorker_parse_Input_recheck_0 =>
              obtain ⟨hb, rfl⟩ := hctx; cases hb
              exact expandAllocAt_of_det hst_b hn_b hreal hop hn_op (fun _ => htag')
            | _ => cases hctx
          | stagedDrop _ => cases hctx
      · cases hbad
      · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
      · cases hbad
    | page =>
      cases horig with
      | fineOp _ _ key arg_c _ _ _ _ _ _ _ _ _ _ _ _ hop hn_op _ =>
        exact ((hop.readsWithin (fineOp_noOnceLockNew_page k key arg_c) hn_op) rfl).elim
      | @superInit _ _ si c hc _ hs_eq =>
        cases hs_eq
        obtain ⟨hle, _, htag', hcells'⟩ :=
          inv.cells.step_onceLockNew_page c.image (si.val * 64 + countOnceLockNew k .page (cursorFor owner history)) heff
        refine ⟨_, hle, hcells', trivial, savedAllocOK_snoc hle hsf.2 (.inr fun ol1 t hreq => ?_)⟩
        cases hreq
        exact htag'
      | pageInit _ _ hst_p hn_p =>
        have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
      | sendResult hbad _ _ => cases hbad

private theorem workerHeap_send_err_eq {p : Nat} {h h' : WorkerHeap p}
    {k : MessageKind} {tx : ResourceId p .endpoint} {pos : Nat} {v back : k.Msg}
    (hsnd : h.send k tx pos v = some (.error back, h')) : back = v := by
  unfold WorkerHeap.send at hsnd
  obtain ⟨ch, -, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨c, -, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨⟨rep, c'⟩, hcs, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨h'', -, hsnd⟩ := Option.bind_eq_some_iff.mp hsnd
  obtain ⟨hrep, _⟩ := Prod.mk.inj (Option.some.inj hsnd)
  subst hrep
  unfold Channel.send at hcs
  split at hcs
  · simp [Option.bind_eq_some_iff] at hcs
  · simp [Option.bind_eq_some_iff] at hcs
    exact (Except.error.inj (Prod.mk.inj hcs.2).1).symm

private theorem catchWorker_return_ok {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {owner : Activation p} {ck : CatchKind}
    {site : Generated.Site} {sarg : Generated.Arg site} {sval : Generated.Reply site} {stk : Nat}
    {a_ck : ck.Arg} {v : ck.OkVal} {prog : parse.Progress}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s ⟨owner, .returnSite ⟨site, sarg, sval, stk⟩⟩ t)
    (hs_eq : site = match ck with
      | .workerCursor => .catchWorker_parse_worker_entry_0
      | .workerShared => .catchWorker_parse_worker_entry_1
      | .recheck => .catchWorker_parse_Input_recheck_0)
    (ha_eq : HEq sarg a_ck)
    (hv_eq : HEq sval ((.Ok v, prog) : core.result.Result ck.OkVal Unit × parse.Progress)) :
    CatchOkValOK (PagesValid tags) ck v := by
  have hnotInit : isOnceLockGetOrInit site = false := by cases ck <;> subst hs_eq <;> rfl
  have hnotErr : isCatchErr ⟨site, sarg, sval, stk⟩ = false := by
    cases ck <;> subst hs_eq <;> cases eq_of_heq ha_eq <;> cases eq_of_heq hv_eq <;> rfl
  have hfin := hstep.stack.finished_site inv.actHist hnotInit hnotErr
  have hact := hstep.stack.current
  change BracketStep code owner _ _ (some (.returnSite ⟨site, sarg, sval, stk⟩)) _ _ at hact
  generalize hstk : s.activations.stack owner.lane = stack at hact
  generalize t.activations.nextTicket = nt at hact
  generalize t.activations.stack owner.lane = after at hact
  match hact with
  | .returnOnceLockGetOrInit _ _ => simp [isOnceLockGetOrInit] at hnotInit
  | .returnCatchErr hce _ => rw [hce] at hnotErr; cases hnotErr
  | .returnSite (t := tk_rs) (child := child_rs) _ _ _ _ _ =>
    have hchild : ⟨⟨owner.lane, tk_rs⟩, some owner, .site site sarg, child_rs, false, []⟩ ∈
        s.activations.stack owner.lane := by rw [hstk]; exact List.mem_cons_self
    have hsf_c := inv.stackOK owner.lane _ hchild
    have hcur_c := inv.cursorPageOK ⟨owner.lane, tk_rs⟩
    have hcur_snoc : cursorFor ⟨owner.lane, tk_rs⟩ (history ++ [⟨owner, .returnSite ⟨site, sarg, sval, tk_rs.serial⟩⟩]) =
        cursorFor ⟨owner.lane, tk_rs⟩ history := by
      apply cursorFor_snoc_other
      intro _ _ heq
      have hframes := inv.actHist.frames owner.lane
      rw [hstk] at hframes
      cases hframes with
      | cons _ _ _ hpar_f =>
        cases hpar_f with
        | cons _ hlt _ _ =>
          have hser := congrArg (fun (a : Activation p) => a.ticket.serial) heq
          exact Nat.ne_of_lt hlt hser
    have hcode := hpinned.site site sarg
    cases ck with
    | workerCursor =>
      subst hs_eq; cases eq_of_heq ha_eq; cases eq_of_heq hv_eq
      obtain ⟨st, o, f⟩ := a_ck
      have hev_full : ((catchFineBody .workerCursor (st, o, f)).bind
          fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).eval
          ((catchFineBody .workerCursor (st, o, f)).bind
            fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).entry
          (cursorFor ⟨owner.lane, tk_rs⟩ history) =
          ok ((core.result.Result.Ok v, prog), []) := by
        have h1 := hfin.eval []
        have hcur_eq : (Entry.site (A := A) .catchWorker_parse_worker_entry_0 (st, o, f)).cursor
            ⟨owner.lane, tk_rs⟩ (history ++ [⟨owner, .returnSite ⟨.catchWorker_parse_worker_entry_0, (st, o, f), (core.result.Result.Ok v, prog), tk_rs.serial⟩⟩]) =
            cursorFor ⟨owner.lane, tk_rs⟩ history := by
          simp [Entry.cursor, Entry.resourceLeaf, isResourceSite, hcur_snoc]
        rw [hcode, hcur_eq, List.append_nil] at h1
        simpa [siteEntryCode, catchFineBody, id] using h1
      obtain ⟨r, mid, hr_ev, hlift⟩ := gbind_ok hev_full
      obtain ⟨hok, hmid⟩ := glift_ok hlift
      subst hmid
      obtain ⟨hv1, _⟩ := Prod.mk.inj (Result.ok_injective hok)
      have hv_eq' : r.1 = v := core.result.Result.Ok.inj hv1
      have htwin := Body.SameHistories.eval_eq (catch_sameHistories .workerCursor (st, o, f)) hr_ev
      have hrel := expand_eval_relOK (catchWorkerCursor_relOK (PagesValid tags) st o hsf_c.1) hcur_c hsf_c.2 htwin
      rwa [← hv_eq']
    | workerShared =>
      subst hs_eq; cases eq_of_heq ha_eq; cases eq_of_heq hv_eq
      obtain ⟨st, o, f⟩ := a_ck
      have hev_full : ((catchFineBody .workerShared (st, o, f)).bind
          fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).eval
          ((catchFineBody .workerShared (st, o, f)).bind
            fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).entry
          (cursorFor ⟨owner.lane, tk_rs⟩ history) =
          ok ((core.result.Result.Ok v, prog), []) := by
        have h1 := hfin.eval []
        have hcur_eq : (Entry.site (A := A) .catchWorker_parse_worker_entry_1 (st, o, f)).cursor
            ⟨owner.lane, tk_rs⟩ (history ++ [⟨owner, .returnSite ⟨.catchWorker_parse_worker_entry_1, (st, o, f), (core.result.Result.Ok v, prog), tk_rs.serial⟩⟩]) =
            cursorFor ⟨owner.lane, tk_rs⟩ history := by
          simp [Entry.cursor, Entry.resourceLeaf, isResourceSite, hcur_snoc]
        rw [hcode, hcur_eq, List.append_nil] at h1
        simpa [siteEntryCode, catchFineBody, id] using h1
      obtain ⟨r, mid, hr_ev, hlift⟩ := gbind_ok hev_full
      obtain ⟨hok, hmid⟩ := glift_ok hlift
      subst hmid
      obtain ⟨hv1, _⟩ := Prod.mk.inj (Result.ok_injective hok)
      have hv_eq' : r.1 = v := core.result.Result.Ok.inj hv1
      have htwin := Body.SameHistories.eval_eq (catch_sameHistories .workerShared (st, o, f)) hr_ev
      have hrel := expand_eval_relOK (catchWorkerShared_relOK (PagesValid tags) st o hsf_c.1) hcur_c hsf_c.2 htwin
      rwa [← hv_eq']
    | recheck =>
      subst hs_eq; cases eq_of_heq ha_eq; cases eq_of_heq hv_eq
      obtain ⟨st, o, f⟩ := a_ck
      have hev_full : ((catchFineBody .recheck (st, o, f)).bind
          fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).eval
          ((catchFineBody .recheck (st, o, f)).bind
            fun r => Body.lift (ok (core.result.Result.Ok (E := Unit) r.1, r.2))).entry
          (cursorFor ⟨owner.lane, tk_rs⟩ history) =
          ok ((core.result.Result.Ok v, prog), []) := by
        have h1 := hfin.eval []
        have hcur_eq : (Entry.site (A := A) .catchWorker_parse_Input_recheck_0 (st, o, f)).cursor
            ⟨owner.lane, tk_rs⟩ (history ++ [⟨owner, .returnSite ⟨.catchWorker_parse_Input_recheck_0, (st, o, f), (core.result.Result.Ok v, prog), tk_rs.serial⟩⟩]) =
            cursorFor ⟨owner.lane, tk_rs⟩ history := by
          simp [Entry.cursor, Entry.resourceLeaf, isResourceSite, hcur_snoc]
        rw [hcode, hcur_eq, List.append_nil] at h1
        simpa [siteEntryCode, catchFineBody, id] using h1
      obtain ⟨r, mid, hr_ev, hlift⟩ := gbind_ok hev_full
      obtain ⟨hok, hmid⟩ := glift_ok hlift
      subst hmid
      obtain ⟨hv1, _⟩ := Prod.mk.inj (Result.ok_injective hok)
      have hv_eq' : r.1 = v := core.result.Result.Ok.inj hv1
      have htwin := Body.SameHistories.eval_eq (catch_sameHistories .recheck (st, o, f)) hr_ev
      have hrel := expand_eval_relOK (catchRecheck_relOK (PagesValid tags) st o hsf_c.1) hcur_c hsf_c.2 htwin
      rwa [← hv_eq']

/-- Preservation of `PageCellsInv` and proof of `ReplyPageOK` for every `.returnSite` other than
the three tag-allocating sites. -/
private theorem step_returnSite_sameTags {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {owner : Activation p} {ancestor : Option (Activation p)}
    {e : Entry A} {fp : (code e).body.Frame} {g : CursorState (code e).body.Frame}
    {pdrops : List DropItem} {r : ReplyAt Generated.signature}
    {tls : ThreadLocal p} {pos : Nat} {preds : List Nat}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s ⟨owner, .returnSite r⟩ t)
    (hpar : ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ ∈ s.activations.stack owner.lane)
    (hsusp : SuspendedAt ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ history)
    (hresume : BodyPrefix (code e).body (.waiting fp r.ticket) [.leave r] g)
    (heff : SiteEffect owner tls pos s.cells r t.cells preds)
    (hnotRes : ∀ k, r.site ≠ .mutexNew (.residents k))
    (hnotOl : ∀ k lv, r.site ≠ .onceLockNew k lv) :
    PageCellsInv tags t.cells ∧ ReplyPageOK tags r := by
  have hsf := inv.stackOK owner.lane _ hpar
  have hcur := inv.cursorPageOK owner
  have getOrigin : isTrackedSite r.site = true →
      ReadOrigin abi tags (cursorFor owner history) r.site r.arg e := by
    intro htr
    obtain ⟨res_r, hnr_r⟩ := bodyPrefix_waiting_leave_read hresume
    rcases hsusp.waiting_split fp r.ticket rfl with ⟨he, _⟩ | ⟨evs0, _, _, _, hevs, hp0, _⟩
    · cases he
    have hnl := not_resourceLeaf_of_tracked_read hpinned htr hp0 hnr_r
    have hevs_cur : evs0.filterMap BindEvent.reply = cursorFor owner history := by
      have h1 := bindEvents_replies owner history
      have h2 : e.events owner history = bindEvents owner history := by simp [Entry.events, hnl]
      rw [← h2, hevs, List.filterMap_append] at h1
      simpa [List.filterMap, BindEvent.reply] using h1
    exact parent_read_origin hpinned htr hnl hcur hsf.1 hsf.2 hevs_cur hp0 hnr_r
  rcases r with ⟨site, sarg, sval, stk⟩
  dsimp only at hnotRes hnotOl heff getOrigin
  cases site with
  | mutexNew m =>
    cases m with
    | residents k => exact (hnotRes k rfl).elim
    | idle =>
      refine ⟨?_, trivial⟩
      rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩
      · split at ht
        · exact inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
        · exact pageCellsInv_stdMutex_set_other (m := .idle) (fun _ h => by cases h) inv.cells
            (by rw [ht]) (by rw [ht]) (by rw [ht])
      · have hm : t.cells.stdMutexes = s.cells.stdMutexes.allocPrivateIdle sarg := by rw [ht]
        have ho : t.cells.onceLocks = s.cells.onceLocks := by rw [ht]
        have hh : t.cells.heap = s.cells.heap := by rw [ht]
        exact {
          resFresh := fun id hid => by
            rw [hm] at hid; dsimp only [StdMutexState.allocPrivateIdle] at hid
            exact inv.cells.resFresh id (by omega)
          superFresh := ho ▸ inv.cells.superFresh
          pageFresh := ho ▸ inv.cells.pageFresh
          resEntryFresh := fun k id hid => by
            rw [hm] at hid ⊢; dsimp only [StdMutexState.allocPrivateIdle] at hid ⊢
            rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))]
            exact inv.cells.resEntryFresh k id (by omega)
          olEntryFresh := ho ▸ inv.cells.olEntryFresh
          resAlloc := fun k id c h' => by
            rw [hm] at h'; dsimp only [StdMutexState.allocPrivateIdle] at h'
            rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at h'
            exact inv.cells.resAlloc k id c h'
          resInv := fun k id c img h' hpois htag => by
            rw [hm] at h'; dsimp only [StdMutexState.allocPrivateIdle] at h'
            rw [StdMutexState.set_entries_ne (.inl (by intro h; cases h))] at h'
            exact inv.cells.resInv k id c img h' hpois htag
          superAlloc := ho ▸ inv.cells.superAlloc
          superInv := ho ▸ inv.cells.superInv
          pageAlloc := ho ▸ inv.cells.pageAlloc
          pageInv := ho ▸ inv.cells.pageInv
          heapMsgs := hh ▸ inv.cells.heapMsgs
        }
    | staging =>
      obtain ⟨_, ht, _⟩ := heff
      refine ⟨?_, trivial⟩
      split at ht
      · exact inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
      · exact pageCellsInv_stdMutex_set_other (m := .staging) (fun _ h => by cases h) inv.cells
          (by rw [ht]) (by rw [ht]) (by rw [ht])
    | claimQueue =>
      obtain ⟨_, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_alloc_other (m := .claimQueue) (init := sarg) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | handle =>
      obtain ⟨_, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_alloc_other (m := .handle) (init := sarg) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | onceLockNew k lv => exact (hnotOl k lv rfl).elim
  | mutexLock m =>
    cases m with
    | residents k =>
      obtain ⟨hguard, ⟨img, htag⟩, hcells'⟩ := inv.cells.step_mutexLock_residents heff
      refine ⟨hcells', ?_⟩
      cases sval with
      | Err _ => trivial
      | Ok gd =>
        obtain ⟨hc, hok⟩ := hguard gd img rfl htag
        exact ⟨hc, img, htag, hok⟩
    | idle =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .idle) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | claimQueue =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .claimQueue) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | handle =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .handle) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | staging =>
      obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .staging) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | mutexUnlock m =>
    cases m with
    | residents k =>
      rcases getOrigin rfl with
        ⟨_, _, key, arg_c, _, _, _, used, _, _, hq_sub, hused_sub, _, _, _, hA, hop, hn_op, _⟩
        | ⟨_, _, hbad⟩ | ⟨hc, _, hst_p, hn_p⟩ | ⟨hbad, _, _⟩
      · have hkey : key = .pagesBytes k ∨ key = .pagesTrim k := by
          by_contra hneither; push Not at hneither
          exact (hop.readsWithin (fineOp_noMutexUnlock_residents k key arg_c hneither.1 hneither.2) hn_op) rfl
        have hcur_u : CursorPageOK tags used := hcur.subset (fun r hr => hq_sub r (hused_sub.subset hr))
        rcases hkey with rfl | rfl
        · obtain ⟨t_lk, hmem⟩ := pagesBytes_stepsTo_unlock k hop hn_op
          obtain ⟨hcell, hok⟩ := hcur_u.mutexLock_of_cache hA sarg t_lk hmem
          refine ⟨inv.cells.step_mutexUnlock_residents heff (fun img htag => ?_), trivial⟩
          obtain ⟨k', hk'⟩ := hA.1
          rw [hcell, hk'] at htag
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj htag)
          exact hok
        · obtain ⟨p_t, lim⟩ := arg_c
          obtain ⟨hcell, hok⟩ := pagesTrim_stepsTo_unlock tags k hA (hcur_u.exclusive_ok (k := .pageCache k))
            (hcur_u.mutexLock_of_cache hA) hcur_u.toTrimCursorOK hop hn_op
          refine ⟨inv.cells.step_mutexUnlock_residents heff (fun img htag => ?_), trivial⟩
          obtain ⟨k', hk'⟩ := hA.1
          rw [hcell, hk'] at htag
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj htag)
          exact hok
      · cases hbad
      · have hro := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p
        rcases hro with h1 | h2 | h3
        · cases h1
        · cases h2
          obtain ⟨hcell, hok⟩ := onceLockInitPage_stepsTo_unlock k hst_p hn_p (hcur.mutexLock_of_cache hc)
          refine ⟨inv.cells.step_mutexUnlock_residents heff (fun img htag => ?_), trivial⟩
          obtain ⟨k', hk'⟩ := hc.1
          rw [hcell, hk'] at htag
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj htag)
          exact hok
        · cases h3
      · cases hbad
    | idle =>
      obtain ⟨_, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .idle) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | claimQueue =>
      obtain ⟨_, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .claimQueue) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | handle =>
      obtain ⟨_, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .handle) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
    | staging =>
      obtain ⟨_, _, _, _, ht, _⟩ := heff
      exact ⟨pageCellsInv_stdMutex_set_other (m := .staging) (fun _ h => by cases h) inv.cells
        (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | mutexIntoInner =>
    obtain ⟨_, _, _, _, ht, _⟩ := heff
    exact ⟨pageCellsInv_stdMutex_set_other (m := .handle) (fun _ h => by cases h) inv.cells
      (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | onceLockGetOrInit k lv =>
    obtain ⟨hent, ht, _⟩ := heff
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    cases lv with
    | super =>
      obtain ⟨img, si, htag⟩ := inv.cells.superAlloc k sarg.1.cell _ hent
      exact ⟨hcells', img, si, htag, inv.cells.superInv k sarg.1.cell _ img si sval hent htag rfl⟩
    | page =>
      obtain ⟨ol1, c, pg⟩ := sarg
      -- Match the returning child frame's tag to the occupied cell via `SiteEffect` (even on hit/lost race).
      have hact := hstep.stack.current
      change BracketStep code owner _ _ (some (.returnSite ⟨.onceLockGetOrInit k .page, (ol1, (c, pg)), sval, stk⟩)) _ _ at hact
      generalize hs_eq : s.activations.stack owner.lane = stack at hact
      generalize t.activations.nextTicket = nt at hact
      generalize t.activations.stack owner.lane = after at hact
      match hact with
      | .returnSite notInit _ _ _ _ => simp [isOnceLockGetOrInit] at notInit
      | .returnCatchErr catchErr _ => simp [isCatchErr] at catchErr
      | .returnOnceLockGetOrInit (t := tk_o) (child := child_o) _ _ =>
        have hchild : ⟨⟨owner.lane, tk_o⟩, some owner, .site (.onceLockGetOrInit k .page) (ol1, (c, pg)), child_o, false, []⟩ ∈
            s.activations.stack owner.lane := by rw [hs_eq]; exact List.mem_cons_self
        have hpg_tag := (inv.stackOK owner.lane _ hchild).1.2
        have hdec_c := inv.cells.pageInv k ol1.cell _ c.image pg.val sval hent hpg_tag rfl
        exact ⟨hcells', hdec_c⟩
  | onceLockGetMut k =>
    obtain ⟨hback, ⟨img, si, htag⟩, hsub, hcells'⟩ := inv.cells.step_onceLockGetMut heff
    exact ⟨hcells', hback, img, si, htag, fun sub hopt => hsub sub img si hopt htag⟩
  | onceLockGetMutBack k =>
    have ⟨hrep, _, _, _⟩ := heff
    rcases getOrigin rfl with
      ⟨_, _, key, arg_c, _, _, _, used, _, _, hq_sub, hused_sub, _, _, _, hA, hop, hn_op, _⟩
      | ⟨_, _, hbad⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hbad, _, _⟩
    · have hkey : key = .pagesTrim k := by
        by_contra hne
        exact (hop.readsWithin (fineOp_noOnceLockGetMutBack k key arg_c hne) hn_op) rfl
      subst hkey
      obtain ⟨p_t, lim⟩ := arg_c
      have hcur_u : CursorPageOK tags used := hcur.subset (fun r hr => hq_sub r (hused_sub.subset hr))
      have hsub := pagesTrim_stepsTo_getMutBack tags k hA (hcur_u.exclusive_ok (k := .pageCache k))
        (fun g₀ t hm => (hcur_u.mutexLock_of_cache hA g₀ t hm).2) hcur_u.toTrimCursorOK hop hn_op
      exact ⟨inv.cells.step_onceLockGetMutBack heff (fun sub img si hopt htag => hsub sub img si hopt (hrep ▸ htag)), hrep⟩
    · cases hbad
    · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
    · cases hbad
  | onceLockTake k =>
    obtain ⟨hol, ⟨img, pg, htag⟩, hdec, hcells'⟩ := inv.cells.step_onceLockTake heff
    exact ⟨hcells', hol, img, pg, htag, fun vals hopt => hdec vals img pg hopt htag⟩
  | exclusive _ =>
    obtain ⟨harc, ht, _⟩ := heff
    exact ⟨inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]), harc⟩
  | channelNew kind =>
    obtain ⟨-, ht, -⟩ := heff
    exact ⟨inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
      (by rw [ht]; exact heapMsgs_createChannel inv.cells.heapMsgs kind), trivial⟩
  | senderClone kind =>
    obtain ⟨_, heap', hcl, _, ht, _⟩ := heff
    exact ⟨inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
      (by rw [ht]; exact heapMsgs_cloneSender inv.cells.heapMsgs hcl), trivial⟩
  | send kind =>
    obtain ⟨tx, msg⟩ := sarg
    obtain ⟨out, heap', hsnd, hmatch, ht, _⟩ := heff
    cases kind with
    | task =>
      rcases getOrigin rfl with
        ⟨_, _, key, arg_c, _, _, _, used, _, _, hq_sub, hused_sub, _, _, _, hA, hop, hn_op, _⟩
        | ⟨_, _, hbad⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨hbad, _, _⟩
      · have hkey : key = .checkersRun := by
          by_contra hne
          exact (hop.readsWithin (fineOp_noSendTask key arg_c hne) hn_op) rfl
        subst hkey
        obtain ⟨c_ck, work⟩ := arg_c
        have hcur_u : CursorPageOK tags used := hcur.subset (fun r hr => hq_sub r (hused_sub.subset hr))
        obtain ⟨tx0, _, _, _, _, rfl⟩ := checkersRun_stepsTo_sendTask hcur_u.toSendTaskReplyOK hop hn_op
        have hcells' : PageCellsInv tags t.cells :=
          inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
            (by rw [ht]; exact heapMsgs_send (k := .task) inv.cells.heapMsgs (show MsgOK (PagesValid tags) .task (.Check work tx0) from hA) hsnd)
        cases sval with
        | Ok _ => exact ⟨hcells', trivial⟩
        | Err back =>
          cases out with
          | ok _ => cases hmatch
          | error b0 =>
            rw [hmatch]
            exact ⟨hcells', workerHeap_send_err_eq hsnd⟩
      · cases hbad
      · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
      · cases hbad
    | result =>
      rcases getOrigin rfl with
        ⟨_, _, key, arg_c, _, _, _, _, _, _, _, _, _, _, _, _, hop, hn_op, _⟩
        | ⟨_, _, hbad⟩ | ⟨_, _, hst_p, hn_p⟩ | ⟨_, harg, hval⟩
      · exact ((hop.readsWithin (fineOp_noSendResult key arg_c) hn_op) rfl).elim
      · cases hbad
      · have hbad := hst_p.readsWithin (onceLockInitPage_readsOnly _ _) hn_p; simp at hbad
      · cases eq_of_heq harg
        exact ⟨inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
          (by rw [ht]; exact heapMsgs_send (k := .result) inv.cells.heapMsgs hval hsnd), trivial⟩
  | recv kind =>
    obtain ⟨got, heap', hrcv, hmatch, ht⟩ := heff
    obtain ⟨hgot, hmsgs'⟩ := heapMsgs_receive inv.cells.heapMsgs hrcv
    have hcells' := inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]; exact hmsgs')
    cases sval with
    | Err _ => exact ⟨hcells', trivial⟩
    | Ok v =>
      cases got with
      | none => cases hmatch
      | some sent => exact ⟨hcells', hmatch.1 ▸ hgot sent rfl⟩
  | spawn =>
    cases sval with
    | Ok _ =>
      obtain ⟨_, ht, _⟩ := heff
      exact ⟨inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
        (by rw [ht]; exact heapMsgs_createLane inv.cells.heapMsgs), trivial⟩
    | Err _ =>
      obtain ⟨ht, _⟩ := heff
      exact ⟨inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | catchWorker_parse_worker_entry_0 =>
    obtain ⟨ht, _⟩ := heff
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    obtain ⟨res_c, prog⟩ := sval
    cases res_c with
    | Err _ => exact ⟨hcells', trivial⟩
    | Ok v =>
      exact ⟨hcells', catchWorker_return_ok (ck := .workerCursor) hpinned inv hstep rfl HEq.rfl HEq.rfl⟩
  | catchWorker_parse_worker_entry_1 =>
    obtain ⟨ht, _⟩ := heff
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    obtain ⟨res_c, prog⟩ := sval
    cases res_c with
    | Err _ => exact ⟨hcells', trivial⟩
    | Ok v =>
      exact ⟨hcells', catchWorker_return_ok (ck := .workerShared) hpinned inv hstep rfl HEq.rfl HEq.rfl⟩
  | catchWorker_parse_Input_recheck_0 =>
    obtain ⟨ht, _⟩ := heff
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    obtain ⟨res_c, prog⟩ := sval
    cases res_c with
    | Err _ => exact ⟨hcells', trivial⟩
    | Ok v =>
      exact ⟨hcells', catchWorker_return_ok (ck := .recheck) hpinned inv hstep rfl HEq.rfl HEq.rfl⟩
  | localKeyGet | atomicBoolLoad | vecCapacity _ | hintTailCapacity | cacheCapacity =>
    obtain ⟨_, ht, _⟩ := heff
    exact ⟨inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | verifierAcquire | verifierExchange | verifierFinish
  | atomicUpdate | mappedAligned | arcStrongCount _ | arcPtrEqImage | storeSize | decodedBytes _ =>
    obtain ⟨ht, _⟩ := heff
    exact ⟨inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩
  | processId | fileOpen | fileSyncAll | fsRename | removeFile | bufNew | bufWriteAll | bufFlush
  | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, _, ht, _⟩ := heff
    exact ⟨inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht]), trivial⟩

/-- Helper preserving `stackOK` on every lane when a step does not emit `.returnSite` on any
remaining frame (except possibly replacing the top of `owner.lane` on `.returnSite`). -/
private theorem stackOK_of_other_lane {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags tags' : PageTags} {history : List (Label A p)}
    {s t : Resources code p} {l : Label A p}
    (hle : tags.Le tags')
    (inv : PageReplayInv abi tags history s)
    (hstep : ActivationStep s.activations l t.activations)
    {lane : ResourceId p .lane} (hne : lane ≠ l.activation.lane)
    {sf : Saved code p} (hm : sf ∈ t.activations.stack lane) :
    SavedEntryOK abi tags' sf.entry ∧ SavedAllocOK abi tags' (history ++ [l]) sf := by
  rw [hstep.otherLanes lane hne] at hm
  obtain ⟨he, ha⟩ := inv.stackOK lane sf hm
  have hcur : cursorFor sf.activation (history ++ [l]) = cursorFor sf.activation history := by
    apply cursorFor_snoc_other
    intro _ _ heq
    have hframes := inv.actHist.frames lane
    have hsf_lane : sf.activation.lane = lane := by
      clear he ha hstep hne
      generalize s.activations.nextTicket = nt at hframes
      generalize s.activations.stack lane = stk at hframes hm
      induction hframes with
      | nil => cases hm
      | cons onLane _ _ _ ih =>
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact onLane
        · exact ih hm'
    rw [← heq] at hsf_lane
    exact hne hsf_lane.symm
  exact ⟨he.mono hle, (ha.mono hle).of_cursor_eq rfl hcur.symm⟩

private theorem stackOK_tail_of_stackHistory {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags tags' : PageTags} {history : List (Label A p)}
    {s : Resources code p} {l : Label A p} {lane : ResourceId p .lane} {bound : Nat}
    {top : Saved code p} {tail : List (Saved code p)}
    (hle : tags.Le tags')
    (inv : PageReplayInv abi tags history s)
    (hsh : StackHistory history lane bound (top :: tail))
    (htop_act : top.activation = l.activation)
    (hsub : ∀ sf ∈ tail, sf ∈ s.activations.stack lane) :
    ∀ sf ∈ tail, SavedEntryOK abi tags' sf.entry ∧ SavedAllocOK abi tags' (history ++ [l]) sf := by
  intro sf hm
  obtain ⟨he, ha⟩ := inv.stackOK lane sf (hsub sf hm)
  have hlt : sf.activation.ticket.serial < l.activation.ticket.serial := by
    cases hsh with
    | cons _ _ _ holder =>
      rw [← htop_act]
      clear he ha hsub htop_act
      generalize top.activation.ticket.serial = bound at holder ⊢
      induction holder with
      | nil => cases hm
      | cons _ issued _ _ ih =>
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact issued
        · exact Nat.lt_trans (ih hm') issued
  have hcur : cursorFor sf.activation (history ++ [l]) = cursorFor sf.activation history := by
    apply cursorFor_snoc_other
    intro _ _ heq
    exact Nat.ne_of_lt hlt (congrArg (fun (a : Activation p) => a.ticket.serial) heq.symm)
  exact ⟨he.mono hle, (ha.mono hle).of_cursor_eq rfl hcur.symm⟩

/-- Full step preservation for `l = ⟨owner, .returnSite r⟩`. -/
private theorem PageReplayInv.step_returnSite {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {owner : Activation p} {r : ReplyAt Generated.signature}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s ⟨owner, .returnSite r⟩ t) :
    ∃ tags', tags.Le tags' ∧ PageReplayInv abi tags' (history ++ [⟨owner, .returnSite r⟩]) t := by
  have hpub : t.public = s.public := hstep.publicEffect
  obtain ⟨preds, ⟨tls, _, heff⟩, _⟩ := hstep.cells.heapAndAtomic
  have hact := hstep.stack.current
  change BracketStep code owner _ _ (some (.returnSite r)) _ _ at hact
  generalize hs_eq : s.activations.stack owner.lane = stack at hact
  generalize ht_eq : t.activations.stack owner.lane = after at hact
  generalize hnt : t.activations.nextTicket = nt at hact
  have hframes := inv.actHist.frames owner.lane
  rw [hs_eq] at hframes
  have finish : ∀ (ancestor : Option (Activation p)) (e : Entry A)
      (fp : (code e).body.Frame) (g : CursorState (code e).body.Frame)
      (pdrops pdrops' : List DropItem) (tail : List (Saved code p))
      (childFrame : Saved code p),
      stack = childFrame :: ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ :: tail →
      after = ⟨owner, ancestor, e, g, false, pdrops'⟩ :: tail →
      BodyPrefix (code e).body (.waiting fp r.ticket) [.leave r] g →
      ∃ tags', tags.Le tags' ∧ PageReplayInv abi tags' (history ++ [⟨owner, .returnSite r⟩]) t := by
    intro ancestor e fp g pdrops pdrops' tail childFrame hstack hafter hresume
    subst hstack
    have hpar : ⟨owner, ancestor, e, .waiting fp r.ticket, false, pdrops⟩ ∈ s.activations.stack owner.lane := by
      rw [hs_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hsf_par := inv.stackOK owner.lane _ hpar
    cases hframes with
    | cons _ _ _ hpar_hist =>
      have hpar_hist_keep := hpar_hist
      cases hpar_hist with
      | cons _ _ hsusp_par _ =>
        have hcore : ∃ tags', tags.Le tags' ∧ PageCellsInv tags' t.cells ∧ ReplyPageOK tags' r ∧
            SavedAllocOK abi tags' (history ++ [⟨owner, .returnSite r⟩])
              ⟨owner, ancestor, e, g, false, pdrops'⟩ := by
          by_cases halloc_site : (∃ k, r.site = .mutexNew (.residents k)) ∨ (∃ k lv, r.site = .onceLockNew k lv)
          · exact step_returnSite_alloc hpinned inv hpar hsusp_par hresume heff halloc_site
          · push Not at halloc_site
            obtain ⟨hcells', hrep'⟩ :=
              step_returnSite_sameTags hpinned inv hstep hpar hsusp_par hresume heff halloc_site.1 halloc_site.2
            refine ⟨tags, .refl tags, hcells', hrep', savedAllocOK_snoc (.refl tags) hsf_par.2 ?_⟩
            cases e with
            | abi c a => exact expandAllocAt_nonAlloc halloc_site.1 (fun k => halloc_site.2 k .super)
            | thread _ => exact .inr fun _ _ _ _ _ _ _ _ =>
                expandAllocAt_nonAlloc halloc_site.1 (fun k => halloc_site.2 k .super)
            | stagedDrop _ => trivial
            | site sk sa =>
              cases sk with
              | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
              | catchWorker_parse_Input_recheck_0 =>
                exact expandAllocAt_nonAlloc halloc_site.1 (fun k => halloc_site.2 k .super)
              | onceLockGetOrInit pk lv =>
                cases lv with
                | super => exact .inl (halloc_site.2 pk .page)
                | page => trivial
              | _ => trivial
        obtain ⟨tags', hle, hcells', hrep', halloc_par'⟩ := hcore
        refine ⟨tags', hle, ?_⟩
        refine
          { actHist := inv.actHist.step hstep.stack
            cells := hcells'
            holders := ResidentsHolderNormal.of_cellEffect hstep.cells.heapAndAtomic.choose_spec.1 inv.holders
            pubOK := hpub ▸ abi.stateOK_mono (PagesValid.mono hle) inv.pubOK
            logOK := fun l hl => by
              rcases List.mem_append.mp hl with hl' | hl'
              · have h0 := inv.logOK l hl'
                cases ho : l.observation with
                | returnSite r0 => rw [ho] at h0; exact h0.mono hle
                | _ => trivial
              · cases List.mem_singleton.mp hl'
                exact hrep'
            stackOK := fun lane sf hm => ?_ }
        by_cases hlane : lane = owner.lane
        · subst hlane
          rw [ht_eq, hafter] at hm
          rcases List.mem_cons.mp hm with rfl | hm_tail
          · exact ⟨hsf_par.1.mono hle, halloc_par'⟩
          · exact stackOK_tail_of_stackHistory (l := ⟨owner, .returnSite r⟩) hle inv
              hpar_hist_keep rfl
              (fun sf' hm' => by rw [hs_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
              sf hm_tail
        · exact stackOK_of_other_lane hle inv hstep.stack hlane hm
  cases hact with
  | returnSite _ _ _ hresume _ =>
    exact finish _ _ _ _ _ _ _ _ rfl rfl hresume
  | returnCatchErr _ hresume =>
    exact finish _ _ _ _ _ _ _ _ rfl rfl hresume
  | returnOnceLockGetOrInit _ hresume =>
    exact finish _ _ _ _ _ _ _ _ rfl rfl hresume

/-- Helper for all non-`.returnSite` steps: `tags` is unchanged, `logOK` and `holders` update
uniformly, and each observation checks its own cell, public, and stack effect. -/
private theorem PageReplayInv.step_other {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {l : Label A p}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s l t)
    (hnotRet : ∀ r, l.observation ≠ .returnSite r) :
    PageReplayInv abi tags (history ++ [l]) t := by
  have hcur_eq : ∀ who : Activation p, cursorFor who (history ++ [l]) = cursorFor who history :=
    fun who => cursorFor_snoc_other who history l (fun r ho _ => hnotRet r ho)
  have hholders : ResidentsHolderNormal t.cells :=
    ResidentsHolderNormal.of_cellEffect hstep.cells.heapAndAtomic.choose_spec.1 inv.holders
  have hlog : ∀ l' ∈ history ++ [l], match l'.observation with
      | .returnSite r => ReplyPageOK tags r
      | _ => True := by
    intro l' hl'
    rcases List.mem_append.mp hl' with hl0 | hl0
    · exact inv.logOK l' hl0
    · cases List.mem_singleton.mp hl0
      cases ho : l.observation with
      | returnSite r => exact (hnotRet r ho).elim
      | _ => trivial
  -- Helper for `stackOK` when every frame on `l.activation.lane` either existed on `s` with the
  -- same `(activation, entry)` or is a fresh entry pushed with `entryOK`.
  have mkInv : PageCellsInv tags t.cells → abi.StateOK (PagesValid tags) t.public →
      (∀ sf ∈ t.activations.stack l.activation.lane,
        SavedEntryOK abi tags sf.entry ∧ SavedAllocOK abi tags (history ++ [l]) sf) →
      PageReplayInv abi tags (history ++ [l]) t := fun hc hpub hlane =>
    { actHist := inv.actHist.step hstep.stack
      cells := hc
      holders := hholders
      pubOK := hpub
      logOK := hlog
      stackOK := fun lane sf hm => by
        by_cases heq : lane = l.activation.lane
        · subst heq; exact hlane sf hm
        · exact stackOK_of_other_lane (.refl tags) inv hstep.stack heq hm }
  have hlane_unchanged : t.activations.stack l.activation.lane = s.activations.stack l.activation.lane →
      ∀ sf ∈ t.activations.stack l.activation.lane,
        SavedEntryOK abi tags sf.entry ∧ SavedAllocOK abi tags (history ++ [l]) sf := by
    intro heq sf hm
    rw [heq] at hm
    obtain ⟨he, ha⟩ := inv.stackOK l.activation.lane sf hm
    exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  obtain ⟨owner, obs⟩ := l
  dsimp only at hnotRet hcur_eq hholders hlog mkInv hlane_unchanged hstep
  have hact := hstep.stack.current
  generalize hs_stk : s.activations.stack owner.lane = stack at hact
  generalize hnt : t.activations.nextTicket = nt at hact
  generalize ht_stk : t.activations.stack owner.lane = after at hact
  cases obs with
  | returnSite r => exact (hnotRet r rfl).elim
  | envFile e =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ none _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | worker op ans =>
    obtain ⟨_, ⟨_, _, eff, heff_w, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    cases op with
    | dropEnd kind role eid =>
      unfold WorkerOp.step at heff_w
      obtain ⟨⟨drops, h'⟩, hdrop, hret⟩ := Option.bind_eq_some_iff.mp heff_w
      cases Option.some.inj hret
      have hcells' := inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
        (by rw [ht]; exact heapMsgs_dropEnd inv.cells.heapMsgs hdrop)
      have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
      change BracketStep code owner _ _ none _ _ at hact
      cases hact
      exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | pushScope heart depth flag gid =>
    obtain ⟨_, ⟨_, _, _, updated, hpush, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
      (by rw [ht]; exact heapMsgs_scopePush inv.cells.heapMsgs hpush)
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some .pushScope) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | popScope gid =>
    obtain ⟨_, ⟨_, _, updated, hpop, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
      (by rw [ht]; exact heapMsgs_scopePop inv.cells.heapMsgs hpop)
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ none _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | flagWrite id bit =>
    obtain ⟨_, ⟨_, _, updated, hrep, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_heap (t := t.cells) (by rw [ht]) (by rw [ht])
      (by rw [ht]; exact heapMsgs_replace_flag hrep inv.cells.heapMsgs)
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ none _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | poll loc src bit =>
    obtain ⟨_, ⟨_, _, hcell_p⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' : PageCellsInv tags t.cells := by
      cases loc with
      | allocated _ => obtain ⟨_, ht, _⟩ := hcell_p; exact inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
      | never => obtain ⟨ht, _⟩ := hcell_p; exact inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ none _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | dropPublic what =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' := abi.drop_ok (PagesValid tags) history owner what s.public t.public inv.pubOK hstep.publicEffect
    change BracketStep code owner _ _ (some .callerDrop) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | enterABI c args =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    obtain ⟨limits, _, hop_ent⟩ := hstep.publicEffect
    obtain ⟨hpub', hargs⟩ := abi.enter_ok (PagesValid tags) history owner limits c args s.public t.public (fun _ => trivial) inv.pubOK hop_ent
    change BracketStep code owner _ _ (some (.enter c args)) _ _ at hact
    cases hact with
    | enter fresh =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      cases List.mem_singleton.mp hm
      refine ⟨hargs, SavedAllocOK.of_nil abi tags ?_⟩
      rw [hcur_eq]
      exact cursorFor_of_fresh inv.actHist (Nat.le_of_eq fresh.symm)
  | leaveABI c args ret out =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hfin := hstep.stack.finished_abi inv.actHist
    change BracketStep code owner _ _ (some (.leave c args ret out)) _ _ at hact
    match hact with
    | .leave (f := f_lv) _ =>
      have htop : ⟨owner, none, .abi c args, f_lv, false, []⟩ ∈ s.activations.stack owner.lane := by
        rw [hs_stk]; exact List.mem_cons_self
      have hsf := inv.stackOK owner.lane _ htop
      have hcode := hpinned.abi c args
      have h1 := hfin.eval []
      have hcur_abi : (Entry.abi c args).cursor owner history = cursorFor owner history := rfl
      rw [hcode, hcur_abi, List.append_nil] at h1
      have hev_exp := Body.SameHistories.eval_eq (abi.sameHistories c args) h1
      have hret_ok := expand_eval_relOK (abi.relOK (PagesValid tags) c args hsf.1)
        (inv.cursorPageOK owner) hsf.2 hev_exp
      have hpub' := abi.leave_ok (PagesValid tags) history owner c args ret out s.public t.public
        inv.pubOK hret_ok hstep.publicEffect
      exact mkInv hcells' hpub' (fun sf hm => by rw [ht_stk] at hm; cases hm)
  | beginSite tk site arg =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.beginSite tk site arg)) _ _ at hact
    have hframes := inv.actHist.frames owner.lane
    rw [hs_stk] at hframes
    match hact with
    | .beginSite (ancestor := anc_b) (e := e_b) (f := f_b) (drops := drops_b) _ fresh hatBind =>
      cases hframes with
      | cons _ _ hsusp _ =>
        have htop : ⟨owner, anc_b, e_b, f_b, false, drops_b⟩ ∈ s.activations.stack owner.lane := by
          rw [hs_stk]; exact List.mem_cons_self
        have hent_new := step_beginSite_entryOK hpinned inv htop hsusp hatBind
        refine mkInv hcells' hpub' (fun sf hm => ?_)
        rw [ht_stk] at hm
        rcases List.mem_cons.mp hm with rfl | hm1
        · refine ⟨hent_new, SavedAllocOK.of_nil abi tags ?_⟩
          rw [hcur_eq]
          exact cursorFor_of_fresh inv.actHist (Nat.le_of_eq fresh.symm)
        · rcases List.mem_cons.mp hm1 with rfl | hm_tail
          · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ htop
            exact ⟨he, ha.of_cursor_eq rfl (hcur_eq owner).symm⟩
          · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ hm_tail)
            exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | draw tk a ans =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.draw tk a ans)) _ _ at hact
    cases hact with
    | draw _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm_tail
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_self)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ hm_tail)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | enterThread start =>
    obtain ⟨_, ⟨_, _, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.enterThread start)) _ _ at hact
    cases hact with
    | enterThread fresh =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      cases List.mem_singleton.mp hm
      refine ⟨trivial, SavedAllocOK.of_nil abi tags ?_⟩
      rw [hcur_eq]
      exact cursorFor_of_fresh inv.actHist (Nat.le_of_eq fresh.symm)
  | leaveThread start =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.leaveThread start)) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (fun sf hm => by rw [ht_stk] at hm; cases hm)
  | onceLockInit tk k lv ol val =>
    have hcells' := step_onceLockInit_cells hpinned inv hstep
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.onceLockInit tk k lv ol val)) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (hlane_unchanged (ht_stk.trans hs_stk.symm))
  | unwindMutex m cellId val =>
    obtain ⟨_, ⟨_, _, cell, cell', hent, hrel, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' : PageCellsInv tags t.cells := by
      cases m with
      | residents k =>
        exact inv.cells.step_unwindMutex_residents inv.holders ⟨cell, cell', hent, hrel, ht⟩
      | idle =>
        exact pageCellsInv_stdMutex_set_other (m := .idle) (fun _ h => by cases h) inv.cells
          (by rw [ht]) (by rw [ht]) (by rw [ht])
      | claimQueue =>
        exact pageCellsInv_stdMutex_set_other (m := .claimQueue) (fun _ h => by cases h) inv.cells
          (by rw [ht]) (by rw [ht]) (by rw [ht])
      | handle =>
        exact pageCellsInv_stdMutex_set_other (m := .handle) (fun _ h => by cases h) inv.cells
          (by rw [ht]) (by rw [ht]) (by rw [ht])
      | staging =>
        exact pageCellsInv_stdMutex_set_other (m := .staging) (fun _ h => by cases h) inv.cells
          (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.unwindMutex m cellId)) _ _ at hact
    cases hact with
    | unwindMutex _ _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm_tail
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_self)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ hm_tail)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | dropBuffer buf h =>
    obtain ⟨_, ⟨_, _, _, _, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.dropBuffer buf h)) _ _ at hact
    cases hact with
    | dropBuffer _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm_tail
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_self)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ hm_tail)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | beginStagedDrop tk path =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.beginStagedDrop tk path)) _ _ at hact
    cases hact with
    | beginStagedDrop _ fresh _ _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm1
      · refine ⟨trivial, SavedAllocOK.of_nil abi tags ?_⟩
        rw [hcur_eq]
        exact cursorFor_of_fresh inv.actHist (Nat.le_of_eq fresh.symm)
      · rcases List.mem_cons.mp hm1 with rfl | hm_tail
        · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_self)
          exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
        · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ hm_tail)
          exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | endStagedDrop tk path =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.endStagedDrop tk path)) _ _ at hact
    cases hact with
    | endStagedDrop _ _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm_tail
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_tail))
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | leaveUnwoundSite tk k a =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.leaveUnwoundSite tk k a)) _ _ at hact
    cases hact with
    | leaveUnwoundSite _ =>
      refine mkInv hcells' hpub' (fun sf hm => ?_)
      rw [ht_stk] at hm
      rcases List.mem_cons.mp hm with rfl | hm_tail
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane _ (by rw [hs_stk]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq _).symm⟩
      · obtain ⟨he, ha⟩ := inv.stackOK owner.lane sf (by rw [hs_stk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_tail))
        exact ⟨he, ha.of_cursor_eq rfl (hcur_eq sf.activation).symm⟩
  | leaveUnwoundABI c a =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.leaveUnwoundABI c a)) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (fun sf hm => by rw [ht_stk] at hm; cases hm)
  | leaveUnwoundThread start =>
    obtain ⟨_, ⟨_, _, ht, _⟩, _⟩ := hstep.cells.heapAndAtomic
    have hcells' := inv.cells.of_eq (t := t.cells) (by rw [ht]) (by rw [ht]) (by rw [ht])
    have hpub' : abi.StateOK (PagesValid tags) t.public := hstep.publicEffect ▸ inv.pubOK
    change BracketStep code owner _ _ (some (.leaveUnwoundThread start)) _ _ at hact
    cases hact
    exact mkInv hcells' hpub' (fun sf hm => by rw [ht_stk] at hm; cases hm)

/-- Single-step preservation of `PageReplayInv` along `BoundaryStep`. -/
theorem PageReplayInv.step {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {tags : PageTags} {atom : AtomicExecution p} {history : List (Label A p)}
    {s t : Resources code p} {l : Label A p}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hstep : BoundaryStep ops atom history s l t) :
    ∃ tags', tags.Le tags' ∧ PageReplayInv abi tags' (history ++ [l]) t := by
  rcases l with ⟨owner, obs⟩
  cases obs with
  | returnSite r => exact inv.step_returnSite hpinned hstep
  | _ => exact ⟨tags, .refl tags, inv.step_other hpinned hstep (fun _ h => by cases h)⟩

/-- Inductive preservation of `PageReplayInv` along any `BoundaryReplay`. -/
theorem PageReplayInv.of_replay {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    {abi : PagesABI A p ops entry} {atom : AtomicExecution p}
    {history labels : List (Label A p)} {s t : Resources code p} {tags : PageTags}
    (hpinned : CodePinned code entry)
    (inv : PageReplayInv abi tags history s)
    (hrun : BoundaryReplay ops atom history s labels t) :
    ∃ tags', tags.Le tags' ∧ PageReplayInv abi tags' (history ++ labels) t := by
  induction hrun generalizing tags with
  | nil history s => exact ⟨tags, .refl tags, by simpa using inv⟩
  | cons head tail ih =>
    obtain ⟨tags₁, hle₁, inv₁⟩ := inv.step hpinned head
    obtain ⟨tags₂, hle₂, inv₂⟩ := ih inv₁
    exact ⟨tags₂, hle₁.trans hle₂, by simpa [List.append_assoc] using inv₂⟩

/-! ### 4. Final ABI-polymorphic page-cache reply theorem (`pagesGet_replyOK_of_replay`) -/

/-- Any realized `.pagesGet k` fine run along any activation of a `BoundaryReplay` starting from
`ProcessStart` with `CodePinned` and `PagesABI` obeys `ReplyOK pureClosures`. -/
theorem pagesGet_replyOK_of_replay {A : ABI} {p : Nat} {code : CodeTable A}
    {ops : PublicOps A p} {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (abi : PagesABI A p ops entry)
    {atom : AtomicExecution p} {base now : Resources code p} {pub0 : A.State}
    {log : List (Label A p)}
    (hstart : ProcessStart base pub0)
    (hpub0 : abi.StateOK (PagesValid PageTags.empty) pub0)
    (hpinned : CodePinned code entry)
    (hreplay : BoundaryReplay ops atom [] base log now)
    {p_start p_end : Nat}
    {owner : Activation p} {k : PageRecordKind}
    {arg : PureSite.Arg (.pagesGet k)} {reply : PureSite.Reply (.pagesGet k)} {tk : Nat}
    {pre_op : Cursor Generated.signature}
    (hcur : cursorFor owner (log.take p_end) = cursorFor owner (log.take p_start) ++ pre_op)
    (hrun : (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op =
      .ok (reply, List.nil))
    (own : Option InputId) (rs : ReplyState) :
    ReplyOK pureClosures own rs ⟨.pagesGet k, arg, reply, tk⟩ rs := by
  obtain ⟨pg_p, idx⟩ := arg
  obtain ⟨ol, si, sub, ol1, page, values, rem, t₁, t₂, hpre, hpg_v, hrem_v, hidx_ok⟩ :=
    pagesGet_eval k hrun
  obtain ⟨tags, -, inv⟩ := (PageReplayInv.of_start abi hstart hpub0).of_replay hpinned hreplay
  have hmem_cur : ⟨.onceLockGetOrInit k .page, (ol1, (pg_p.cache, page)), values, t₂⟩ ∈
      cursorFor owner (log.take p_end) := by
    rw [hcur, hpre]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  unfold cursorFor at hmem_cur
  obtain ⟨l, hl_take, hdir⟩ := List.mem_filterMap.mp hmem_cur
  have hmem_log : ⟨.onceLockGetOrInit k .page, (ol1, (pg_p.cache, page)), values, t₂⟩ ∈
      cursorFor owner log :=
    List.mem_filterMap.mpr ⟨l, List.mem_of_mem_take hl_take, hdir⟩
  have hdec : DecodedPageOK k pg_p.cache.image page.val values :=
    inv.cursorPageOK owner _ hmem_log
  exact decodedPageOK_replyOK (decodedPageOK_get (hpg_v ▸ hdec) hrem_v hidx_ok) own rs tk

end Leap.Host.PageCacheReplies
