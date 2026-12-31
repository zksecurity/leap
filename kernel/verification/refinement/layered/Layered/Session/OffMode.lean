import Layered.Session.OrdinaryPath
import LeapRefinement.Host.SessionPagesABI
import LeapRefinement.Host.SessionRefinement
import LeapRefinement.Host.PureRun

/-! The page relation tracks the mode of inputs and frozen values independently of page validity.
Here the page predicate is unrestricted and every creation must choose OFF. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence Leap.Statement Leap.EndStatement
open Leap.Host.PagesRel Leap.Host.SessionPagesABI Leap.Host.PureRun

namespace Layered.Session

def offMode : PagesPred := ⟨fun _ => True, fun enabled => enabled = false⟩

private theorem base {T} (x : storage.Base T) : BaseOK offMode x := by
  unfold BaseOK
  cases x.flat with
  | none => trivial
  | some flat =>
    change OptionOK offMode.cache flat.pages
    cases flat.pages <;> trivial

private theorem mapOK {K V} (x : storage.Map K V) : MapOK offMode x := by
  unfold MapOK
  cases x.flat with
  | none => trivial
  | some flat => exact base flat.entries

private theorem universes (u : term.Universes) : UniversesOK offMode u :=
  ⟨base _, mapOK _⟩

private theorem terms (t : term.Terms) : TermsOK offMode t :=
  ⟨⟨base _, base _, base _, base _, base _, base _, base _, mapOK _, mapOK _⟩, universes _⟩

private theorem details (d : error.Diagnostic) : ErrorDetailsOK offMode d := by
  change OptionOK (ErrorStorageOK offMode) d.storage
  cases d.storage with
  | none => trivial
  | some s => exact terms s.terms

private theorem diagnostic (e : error_ast.Error error.Diagnostic) :
    ErrorAstOK (ErrorDetailsOK offMode) e := by
  cases e <;> exact details _

private theorem worker (v : WorkerValue) : WorkerValueOK offMode v := by
  refine ⟨?_, universes _⟩
  cases v.1 with
  | Ok _ => trivial
  | Err err => exact diagnostic err.2

private theorem caught (k : CatchKind) (v : k.OkVal) : CatchOkValOK offMode k v := by
  cases k with
  | workerCursor | workerShared =>
    refine ⟨?_, universes _⟩
    cases v.1 with
    | Ok _ => trivial
    | Err err => exact diagnostic err.2
  | recheck =>
    refine ⟨?_, universes _⟩
    cases v.1 with
    | none => trivial
    | some err => exact diagnostic err.2

/-- Neither a catch reply nor a worker result supplies an input or a frozen handle.
For a mutable borrow use the existing aliasing rule of the simple host. -/
theorem offMode_replies {c : PureClosures} {owner : Option InputId} {s s' : ReplyState}
    {q : Cursor pureSignature} (h : SimpleReplies c owner s q s') :
    AllReplies (fun r : ReplyAt pureSignature => R_coarse offMode r.site r.arg r.val) q := by
  intro r hr
  obtain ⟨before, after, valid⟩ := SimpleReplies.allLegal h r hr
  obtain ⟨site, arg, val, ticket⟩ := r
  cases site with
  | handleWait =>
    cases val with
    | Ok v => exact worker v
    | Err _ => trivial
  | catchWorker k =>
    rcases val with ⟨ret, store⟩
    cases ret with
    | Ok v => exact caught k v
    | Err _ => trivial
  | arcGetMut k =>
    cases valid with
    | arcGetMut someCase noneCase => exact ⟨someCase, noneCase⟩
  | _ => trivial

def OffState (st : SimpleState) : Prop :=
  ∀ i input, st.inputs i = some input → InputOK offMode input

theorem OffState.drops {st pre : SimpleState} (h : OffState st) (d : st.AfterDrops pre) : OffState pre :=
  fun i inp present => h i inp (d.2.2.1 i inp present)

private theorem offArgs {st : HostState} {c : Call} {args : SessionArgs c}
    (hs : OffState st.toSimple) (mode : c.offAtCreation) (hat : sessionArgsAt st c = some args) :
    sessionArgsOK offMode c args := by
  cases c with
  | newInput _ _ => exact mode
  | mkStrName iid _ _ | whnfUnder iid _ _ _ | inferUnder iid _ _ _ | defEqUnder iid _ _ _ _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs iid x hx
    · cases hsub
  | commitCheckpoint iid _ | rollbackCheckpoint iid _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, _, _, hpair⟩ := hat
    cases Option.some.inj hpair
    exact hs iid x hx
  | mkNumName iid _ _ | level iid _ | node iid _ | appendNode iid _ | declare iid _ | flush iid
  | checkpoint iid | inspect iid _ | viewOp iid _ | releaseCheckingMemory iid | takeRelease iid =>
    exact hs iid args hat

private theorem OffState.update {st : SimpleState} (hs : OffState st) (iid : InputId)
    {input : parse.Input} (good : InputOK offMode input) : OffState (st.updateInput iid input) := by
  intro j x present
  by_cases eq : j = iid
  · simp only [SimpleState.updateInput, eq, ↓reduceIte, Option.some.injEq] at present
    exact present ▸ good
  · exact hs j x (by simpa only [SimpleState.updateInput, eq, ↓reduceIte] using present)

private theorem offLeave {st post : SimpleState} {c : Call} {a : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c a ret} (hs : OffState st)
    (good : sessionRetOK offMode c a ((sessionEntryCode c a).pack ⟨ret, out⟩))
    (leave : simpleLeaveState st c (SessionArgs.toSimple c a) ret
      (SessionWriteback.toSimple c a ret out) = some post) : OffState post := by
  cases c with
  | newInput _ _ =>
    dsimp only [simpleLeaveState] at leave
    split at leave
    · cases Option.some.inj leave
      exact hs.update st.nextInputId (input := out) good
    · cases leave
  | inspect _ _ =>
    cases out
    cases Option.some.inj leave
    exact hs
  | checkpoint iid =>
    obtain ⟨input, raw⟩ := out
    cases raw <;> cases ret <;> dsimp only [SessionWriteback.toSimple, simpleLeaveState] at leave
    all_goals first
      | cases leave
      | (split at leave
         · cases Option.some.inj leave
           exact hs.update iid (input := input) good
         · cases leave)
  | mkStrName iid _ _ | mkNumName iid _ _ | level iid _ | node iid _ | appendNode iid _
  | declare iid _ | flush iid | commitCheckpoint iid _ | rollbackCheckpoint iid _
  | whnfUnder iid _ _ _ | inferUnder iid _ _ _ | defEqUnder iid _ _ _ _
  | releaseCheckingMemory iid | takeRelease iid =>
    cases Option.some.inj leave
    exact hs.update iid (input := out) good
  | viewOp iid op =>
    cases Option.some.inj leave
    cases op <;> exact hs.update iid (input := out) good

end Layered.Session

namespace Leap.EndStatement

open Layered.Session

variable {b : BuildIdentity} {H : Host sessionABI} {r : Run b H}

private theorem Run.AllOff.after_leave (off : r.AllOff) (host : WellBehavedHost H)
    (caller : r.WellBehavedCaller) {k : Nat} (hk : k < r.transcript.length)
    (before : OffState (r.states (r.leavePos k)).public.toSimple) :
    OffState (r.states (r.leavePos k + 1)).public.toSimple := by
  have hj := r.leavePos_lt hk
  obtain ⟨owner, c, a, ret, out, hl⟩ := r.leavePos_isLeave hk
  obtain ⟨q, eval, replies⟩ := r.coarseStep host caller hk hl
  have mode := off owner c a (List.mem_of_getElem? (r.enterPos_matches caller hj hl).2.1)
  have args := offArgs before mode (r.argsAtLeave caller hj hl)
  have good := PageCacheReplies.eval_relOK (sessionEntry_relOK offMode c a args)
    eval (offMode_replies replies)
  exact offLeave before good (r.simpleLeave hj hl)

theorem Run.AllOff.at_leave (off : r.AllOff) (host : WellBehavedHost H)
    (caller : r.WellBehavedCaller) {k : Nat} (hk : k < r.transcript.length) :
    OffState (r.states (r.leavePos k)).public.toSimple := by
  induction k with
  | zero =>
    apply OffState.drops _ (r.afterDrops hk)
    simp only [↓reduceIte, r.start.public, HostState.empty_toSimple]
    intro i x present
    cases present
  | succ k ih =>
    apply OffState.drops _ (r.afterDrops hk)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have lt := Nat.lt_of_succ_lt hk
    exact off.after_leave host caller lt (ih lt)

theorem Run.ordinaryAtLeave (host : WellBehavedHost H) (caller : r.WellBehavedCaller)
    (covered : r.AllOff ∨ r.NoRawSound) {k : Nat} (hk : k < r.transcript.length) :
    OrdinaryCall (r.states (r.leavePos k)).public.toSimple r.transcript[k].call := by
  rcases covered with off | absent
  · intro i _ _ inp present
    exact .inl (off.at_leave host caller hk i inp present).2.2.2.2
  · exact absent.at_leave hk

/-- Both cases of the public guard supply the same declaration-receiver fact on the
actual returned calls. The simulation requires no certificate or verifier premise. -/
theorem Run.ordinarySteps (host : WellBehavedHost H) (caller : r.WellBehavedCaller)
    (covered : r.AllOff ∨ r.NoRawSound) :
    OrdinarySteps SimpleState.empty [] r.transcript := by
  refine ordinarySteps_of_run r ?_ (fun _ hk => r.simpleStep host caller hk)
  exact fun _ hk => Run.ordinaryAtLeave host caller covered hk

end Leap.EndStatement
