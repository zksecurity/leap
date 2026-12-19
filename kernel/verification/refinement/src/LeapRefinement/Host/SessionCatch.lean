module

public import LeapRefinement.Host.SessionPages
public import LeapRefinement.Host.SessionDraws
public import LeapRefinement.Host.EntrySameHistories

/-! (B) at `catchWorker` in a session run: all three `catch_worker` arms (`workerCursor`, `workerShared`, `recheck`),
linking a returning `Ok` site return to the child site activation's caught closure via `catch*_sameHistories` and
proving `ReplyOK` unconditionally (leaving the reply state unchanged) via `EntryReadsWithin` (`twinCatch*_sites`) and
`Run.realized_noPagesGet`. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- The fine reply corresponding to a `catch_worker` arm. -/
def catchReply : (k : CatchKind) → k.Arg → PureSite.Reply (.catchWorker k) → Nat → ReplyAt Generated.signature
  | .workerCursor, a, v, t => ⟨.catchWorker_parse_worker_entry_0, a, v, t⟩
  | .workerShared, a, v, t => ⟨.catchWorker_parse_worker_entry_1, a, v, t⟩
  | .recheck, a, v, t => ⟨.catchWorker_parse_Input_recheck_0, a, v, t⟩

/-- The fine caught closure body for each `catch_worker` arm. -/
noncomputable def catchFineBody : (k : CatchKind) → k.Arg → Body Generated.signature (k.OkVal × parse.Progress)
  | .workerCursor, (s, o, f) => Leap.Host.Generated.Body.SiteSource.catchWorkerCursor s o f
  | .workerShared, (s, o, f) => Leap.Host.Generated.Body.SiteSource.catchWorkerShared s o f
  | .recheck, (s, o, f) =>
      Leap.Host.Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once f (s, o)

/-- The twin caught closure body for each `catch_worker` arm. -/
noncomputable def catchTwinBody : (k : CatchKind) → k.Arg → Body pureSignature (k.OkVal × parse.Progress)
  | .workerCursor, (s, o, _) => Leap.Host.Twin.Body.PureSource.workerRunCursor s o
  | .workerShared, (s, o, _) => Leap.Host.Twin.Body.PureSource.workerRunShared s o
  | .recheck, (s, o, _) => Leap.Host.Twin.Body.Kernel.parse.recheck_run s o

theorem catch_sameHistories (k : CatchKind) (a : k.Arg) :
    Body.SameHistories (catchFineBody k a) ((catchTwinBody k a).expand Twin.fineOp) := by
  cases k with
  | workerCursor => obtain ⟨s, o, f⟩ := a; exact catchCursor_sameHistories s o f
  | workerShared => obtain ⟨s, o, f⟩ := a; exact catchShared_sameHistories s o f
  | recheck => obtain ⟨s, o, f⟩ := a; exact catchRecheck_sameHistories s o f

theorem catchTwinBody_eq_catchRun (k : CatchKind) (a : k.Arg) (cs : Cursor pureSignature) :
    (catchTwinBody k a).eval (catchTwinBody k a).entry cs = pureSessionProgram.closures.catchRun k a cs := by
  cases k <;> rfl

/-- Per-key fine fact for `catchWorker`: a returning fine `catch_worker` consumes exactly one `catchReply k` reply. -/
theorem catchWorker_fine (k : CatchKind) {a : k.Arg} {q mid : Cursor Generated.signature}
    {v : PureSite.Reply (.catchWorker k)}
    (h : (Twin.fineOp (.catchWorker k) a).eval (Twin.fineOp (.catchWorker k) a).entry q = ok (v, mid)) :
    ∃ t : Nat, q = catchReply k a v t :: mid := by
  cases k with
  | workerCursor => obtain ⟨s, o, f⟩ := a; exact gread_ok h
  | workerShared => obtain ⟨s, o, f⟩ := a; exact gread_ok h
  | recheck => obtain ⟨s, o, f⟩ := a; exact gread_ok h

/-- `Twin.fineOp (.catchWorker k)` preserves `fineDraws` (it only reads the catch site, never `.atomicUpdate`). -/
theorem catchWorker_preserves_fineDraws (k : CatchKind) {a : k.Arg} {q mid : Cursor Generated.signature}
    {v : PureSite.Reply (.catchWorker k)}
    (h : (Twin.fineOp (.catchWorker k) a).eval (Twin.fineOp (.catchWorker k) a).entry q = ok (v, mid))
    (iid : InputId) : fineDraws iid q = fineDraws iid mid := by
  obtain ⟨t, rfl⟩ := catchWorker_fine k h
  cases k <;> rfl

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Generic site-return finish helper for a non-leaf `catch_worker` site returning `Ok`. -/
private theorem Run.finished_catchSite (r : Run b H) {p : Nat} (hp : p < r.log.length)
    {owner : Activation r.p} {site : Generated.Site} {a : Generated.Arg site} {v : Generated.Reply site} {t : Nat}
    (hl : r.log[p] = ⟨owner, .returnSite ⟨site, a, v, t⟩⟩)
    (hnotInit : isOnceLockGetOrInit site = false)
    (hnotErr : isCatchErr ⟨site, a, v, t⟩ = false)
    (hri : returnInputs ⟨site, a, v, t⟩ = [])
    (hleaf : (Entry.site (A := sessionABI) site a).resourceLeaf = false) :
    (siteEntryCode (A := sessionABI) site a).body.eval (siteEntryCode (A := sessionABI) site a).body.entry
      (cursorFor ⟨owner.lane, ⟨t⟩⟩ (r.log.take p)) =
      ok ((siteEntryCode (A := sessionABI) site a).pack v, []) := by
  have hist := r.history p (Nat.le_of_lt hp)
  have step := (r.step p hp).stack
  rw [hl] at step
  have one := step.current
  change BracketStep r.code owner _ _ (some (.returnSite ⟨site, a, v, t⟩)) _ _ at one
  generalize hs : (r.states p).activations.stack owner.lane = stack at one
  generalize (r.states p).activations.nextTicket = n at one
  generalize (r.states (p + 1)).activations.nextTicket = n' at one
  generalize (r.states (p + 1)).activations.stack owner.lane = after at one
  cases one with
  | returnCatchErr hce _ =>
    rw [hnotErr] at hce; cases hce
  | returnOnceLockGetOrInit _ _ =>
    simp [isOnceLockGetOrInit] at hnotInit
  | returnSite _ _ done_ _ _ =>
    have frames := hist.frames owner.lane
    rw [hs] at frames
    cases frames with
    | cons _ _ pref _ =>
      unfold SuspendedAt at pref
      obtain ⟨f, hpre, hdone⟩ := done_
      have hfin : FinishedAt r.code _ (.site site a) v (r.log.take p) :=
        ⟨f, by rw [hri] at hpre; simpa using pref.append hpre, hdone⟩
      unfold FinishedAt at hfin
      simp only [Entry.events, hleaf, Bool.false_eq_true, ↓reduceIte] at hfin
      rw [r.pinned.site site a] at hfin
      have hev := Body.finished_eval hfin []
      rw [List.append_nil, bindEvents_replies] at hev
      exact hev

/-- When a `catch_worker` site returns `(.Ok val, out')` at log position `p`, the child site activation's caught
closure finished with `(val, out')` on its own cursor before `p`. -/
theorem Run.finished_catchOk (r : Run b H) {p : Nat} (hp : p < r.log.length)
    {owner : Activation r.p} {k : CatchKind} {a : k.Arg} {val : k.OkVal} {out' : parse.Progress} {t : Nat}
    (hl : r.log[p] = ⟨owner, .returnSite (catchReply k a (.Ok val, out') t)⟩) :
    (catchFineBody k a).eval (catchFineBody k a).entry (cursorFor ⟨owner.lane, ⟨t⟩⟩ (r.log.take p)) =
      ok ((val, out'), []) := by
  cases k with
  | workerCursor =>
    obtain ⟨s, o, f⟩ := a
    have hev := r.finished_catchSite hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .workerCursor (s, o, f))
        (fun res => Body.lift (ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1
  | workerShared =>
    obtain ⟨s, o, f⟩ := a
    have hev := r.finished_catchSite hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .workerShared (s, o, f))
        (fun res => Body.lift (ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1
  | recheck =>
    obtain ⟨s, o, f⟩ := a
    have hev := r.finished_catchSite hp hl rfl rfl rfl rfl
    change (Body.bind (catchFineBody .recheck (s, o, f))
        (fun res => Body.lift (ok (core.result.Result.Ok res.1, res.2)))).eval _ _ =
      ok ((core.result.Result.Ok val, out'), []) at hev
    obtain ⟨⟨⟨val', out''⟩, mid⟩, h1, h2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hev)
    simp only [Body.lift_eval, liftCore, bind_ok] at h2
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨hok, rfl⟩ := Prod.mk.inj hpair
    cases hok
    exact h1

theorem cursorEvents_replies (q : Cursor Generated.signature) :
    (cursorEvents q).filterMap BindEvent.reply = q := by
  induction q with
  | nil => rfl
  | cons r q ih =>
    simp only [cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, List.filterMap_cons, BindEvent.reply]
    exact congrArg (r :: ·) ih

/-- Coarse realization of a returning `catch_worker` (`Ok`): produces a coarse cursor `cs` on which
`pureSessionProgram.closures.catchRun k a` returns `(val, out')` and which is realized by `Twin.fineOp` on the child
site activation's fine cursor before `p`. -/
theorem Run.catchOk_realized (r : Run b H) {p : Nat} (hp : p < r.log.length)
    {owner : Activation r.p} {k : CatchKind} {a : k.Arg} {val : k.OkVal} {out' : parse.Progress} {t : Nat}
    (hl : r.log[p] = ⟨owner, .returnSite (catchReply k a (.Ok val, out') t)⟩) :
    ∃ cs : Cursor pureSignature,
      pureSessionProgram.closures.catchRun k a cs = ok ((val, out'), []) ∧
      RealizedBy Twin.fineOp (cursorFor ⟨owner.lane, ⟨t⟩⟩ (r.log.take p)) cs [] := by
  have hfine := r.finished_catchOk hp hl
  have hfin := (catch_sameHistories k a).finished_iff.1 (Body.finished_of_eval hfine)
  have hev := Body.finished_eval hfin []
  rw [List.append_nil, cursorEvents_replies] at hev
  obtain ⟨cs, hcs, hreal⟩ := Body.expand_split hev
  rw [catchTwinBody_eq_catchRun] at hcs
  exact ⟨cs, hcs, hreal⟩

/-- Every reply consumed by a returning `pureSessionProgram.closures.catchRun` is in `catchCoarseSite`. -/
theorem catchClosures_sites (k : CatchKind) (a : k.Arg) (cs : Cursor pureSignature)
    (val : k.OkVal) (out' : parse.Progress)
    (hcs : pureSessionProgram.closures.catchRun k a cs = ok ((val, out'), [])) :
    AllReplies (fun x : ReplyAt pureSignature => catchCoarseSite x.site = true) cs := by
  rw [← catchTwinBody_eq_catchRun] at hcs
  have hrb : (catchTwinBody k a).ReadsWithin (fun s => catchCoarseSite s = true) := by
    cases k with
    | workerCursor => obtain ⟨s, o, _⟩ := a; exact twinCatchCursor_sites s o
    | workerShared => obtain ⟨s, o, _⟩ := a; exact twinCatchShared_sites s o
    | recheck => obtain ⟨s, o, _⟩ := a; exact twinCatchRecheck_sites s o
  obtain ⟨pre, hpre_eq, hpre⟩ := hrb.eval_consumed hcs
  rw [List.append_nil] at hpre_eq
  subst hpre_eq
  exact hpre

private theorem keepsReplyState_of_catchCoarseSite {s : PureSite} (h : catchCoarseSite s = true)
    (hnpg : ∀ k', s ≠ .pagesGet k') : keepsReplyState s = true := by
  cases s with
  | pagesGet k' => exact absurd rfl (hnpg k')
  | _ => simp [catchCoarseSite, keepsReplyState] at h ⊢

/-- Unconditional `(B)` at `catchWorker`: a returning fine `catch_worker` on a suffix of any activation's cursor obeys
`ReplyOK` in every reply state `σ`, leaving `σ` unchanged (both `catchOk` and `catchErr`). -/
theorem Run.catchWorker_replyOK (hH : WellBehavedHost H) (r : Run b H)
    {j : Nat} (hj : j ≤ r.log.length) (owner : Activation r.p)
    {k : CatchKind} {a : k.Arg} {q mid : Cursor Generated.signature} {v : PureSite.Reply (.catchWorker k)}
    (hrun : (Twin.fineOp (.catchWorker k) a).eval (Twin.fineOp (.catchWorker k) a).entry q = ok (v, mid))
    (hsuf : q <:+ cursorFor owner (r.log.take j))
    (ownerInput : Option InputId) (σ : ReplyState) (t : Nat) :
    ReplyOK pureSessionProgram.closures ownerInput σ ⟨.catchWorker k, a, v, t⟩ σ := by
  obtain ⟨t', rfl⟩ := catchWorker_fine k hrun
  obtain ⟨res, out'⟩ := v
  cases res with
  | Err u =>
    cases u
    exact .catchErr
  | Ok val =>
    have hmem : catchReply k a (.Ok val, out') t' ∈ cursorFor owner (r.log.take j) := by
      obtain ⟨u, hu⟩ := hsuf
      exact hu ▸ List.mem_append_right u List.mem_cons_self
    obtain ⟨lab, hlab_mem, hlab_eq⟩ := List.mem_filterMap.mp hmem
    obtain ⟨p, hp_take, rfl⟩ := List.getElem_of_mem hlab_mem
    have hp_lt_j : p < j := by simp only [List.length_take] at hp_take; omega
    have hp : p < r.log.length := by omega
    have hlab_p : (r.log.take j)[p] = r.log[p] := List.getElem_take
    rw [hlab_p] at hlab_eq
    have hl : r.log[p] = ⟨owner, .returnSite (catchReply k a (.Ok val, out') t')⟩ := by
      cases hlp : r.log[p] with
      | mk act obs =>
        rw [hlp] at hlab_eq
        cases obs <;> simp only [directReply] at hlab_eq <;> try cases hlab_eq
        case returnSite rep =>
          split at hlab_eq
          · rename_i heq
            have hrep : rep = catchReply k a (.Ok val, out') t' := Option.some.inj hlab_eq
            rw [heq, hrep]
          · cases hlab_eq
    obtain ⟨cs, hcs, hreal⟩ := r.catchOk_realized hp hl
    have hnoPG := r.realized_noPagesGet hH (Nat.le_of_lt hp) ⟨owner.lane, ⟨t'⟩⟩ hreal
    have hst := catchClosures_sites k a cs val out' hcs
    have hrow := r.cursor_fineRowOK hH (Nat.le_of_lt hp) ⟨owner.lane, ⟨t'⟩⟩
    have hrok := RealizedBy.allReplies
      (P := fun x : ReplyAt pureSignature => keepsReplyState x.site = true → ∀ σ',
        ReplyOK pureSessionProgram.closures ownerInput σ' x σ')
      (fun k' a' q' v' mid' run' hq' t'' hk' σ' =>
        fineOp_replyOK_stateless pureSessionProgram.closures ownerInput hk' run' hq' σ' t'') hreal hrow
    have hsr : SimpleReplies pureSessionProgram.closures ownerInput σ cs σ :=
      simpleReplies_of_stateless
        (fun x hx σ' => hrok x hx (keepsReplyState_of_catchCoarseSite (hst x hx) (hnoPG x hx)) σ') σ
    exact .catchOk hsr hcs

end Leap.EndStatement
