module

public import LeapRefinement.Host.PageCacheReplies
meta import LeapRefinement.Host.ReadsCores

/-! Follow a live catch back to the operation that submitted its work. A worker
thread can already be running while the submitting call is still open. -/

@[expose] public section

namespace Leap.Host.Occurrence
open Leap.Statement Leap.EndStatement

def frameKey {A : ABI} {p : Nat} {code : CodeTable A} (f : Saved code p) : Activation p × Entry A :=
  (f.activation, f.entry)

def opened {A : ABI} {p : Nat} (owner : Activation p) : Option (Bracket A p) → Option (Activation p × Entry A)
  | some (.enter c a) => some (owner, .abi c a)
  | some (.beginSite t k a) => some (⟨owner.lane, t⟩, .site k a)
  | some (.enterThread start) => some (owner, .thread start)
  | some (.beginStagedDrop t path) => some (⟨owner.lane, t⟩, .stagedDrop path)
  | _ => none

private theorem opening_step {A : ABI} {p : Nat} {code : CodeTable A} {owner : Activation p}
    {n stack op next after} (step : BracketStep code owner n stack op next after)
    {e : Activation p × Entry A} (live : e ∈ after.map frameKey) :
    e ∈ stack.map frameKey ∨ opened owner op = some e := by
  cases step <;> try exact .inl live
  all_goals simp only [frameKey, Saved.start, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, false_or, or_false, opened, Option.some.injEq, reduceCtorEq] at live ⊢
  all_goals first | exact live.symm | exact .inr live | exact live.elim (fun h => .inr h.symm) .inl

theorem entry_origin {A : ABI} {p : Nat} {code : CodeTable A}
    {log : List (Label A p)} (states : Nat → Activations code p)
    (start : states 0 = Activations.empty code)
    (step : ∀ i (hi : i < log.length), ActivationStep (states i) log[i] (states (i+1)))
    {j : Nat} (hj : j ≤ log.length) {lane : ResourceId p .lane} {e : Activation p × Entry A}
    (live : e ∈ ((states j).stack lane).map frameKey) :
    ∃ (i : Nat) (lt : i < j), opened (log[i]'(lt.trans_le hj)).activation (log[i]'(lt.trans_le hj)).bracket = some e := by
  induction j with
  | zero => simp [start, Activations.empty] at live
  | succ j ih =>
    have lt : j < log.length := hj
    have old : e ∈ ((states j).stack lane).map frameKey ∨
        opened log[j].activation log[j].bracket = some e := by
      by_cases eq : lane = log[j].activation.lane
      · subst lane; exact opening_step (step j lt).current live
      · rw [(step j lt).otherLanes _ eq] at live; exact .inl live
    rcases old with old | entered
    · obtain ⟨i, hi, found⟩ := ih lt.le old
      exact ⟨i, Nat.lt_succ_of_lt hi, found⟩
    exact ⟨j, Nat.lt_succ_self j, entered⟩

theorem opened_abi {A : ABI} {p : Nat} {l : Label A p} {who : Activation p} {c : A.Call} {a : A.Args c}
    (h : opened l.activation l.bracket = some (who, .abi c a)) : l = ⟨who, .enterABI c a⟩ := by
  obtain ⟨who, obs⟩ := l
  cases obs <;> cases h
  rfl

theorem opened_site {A : ABI} {p : Nat} {l : Label A p} {who : Activation p} {site : Generated.Site} {arg : Generated.Arg site}
    (h : opened l.activation l.bracket = some (who, .site site arg)) : l = ⟨l.activation, .beginSite who.ticket site arg⟩ := by
  obtain ⟨who, obs⟩ := l
  cases obs <;> cases h
  rfl

end Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Host.Transfer Leap.Host.FinePages
open Leap.Host.PagesRel Leap.EndStatement Leap.Statement

namespace Leap.Host.PageCacheReplies

theorem abi_catch_safe {α : Type} {b : Body pureSignature α} {actual : Body Generated.signature α}
    {events : List BindEvent} {f : actual.Frame} {site : Generated.Site} {arg : Generated.Arg site}
    {res} {ticket : Nat}
    (same : Body.SameHistories actual (b.expand Twin.fineOp))
    (safe : OrdinaryRequests b)
    (pref : BodyPrefix actual (.running actual.entry) events (.running f))
    (read : actual.next f = .read site arg res)
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest ticket kind a = .enter ticket site arg) :
    (catchFineBody kind a).ReadsWithin OutsideTransport := by
  obtain ⟨fr, _, path, read'⟩ := Body.SameHistories.stepsTo_read same pref read
  cases fr with
  | caller cur =>
    simp only [Body.expand] at read'
    cases hn : b.next cur <;> simp [hn] at read'
  | inOp key x cont op =>
    obtain ⟨_, _, inside⟩ := StepsTo.of_expand_inOp path
    have hn : ∃ r, (Twin.fineOp key x).next op = .read site arg r := by
      simp only [Body.expand] at read'
      cases h : (Twin.fineOp key x).next op with
      | read k' a' r' => rw [h] at read'; cases read'; exact ⟨r', rfl⟩
      | _ => rw [h] at read'; simp at read'
    obtain ⟨_, hn⟩ := hn
    have eq : key = .catchWorker kind := by
      by_contra ne
      apply inside.readsWithin (fineOp_noCatchWorker kind key x ne) hn
      cases kind <;> cases req <;> rfl
    subst key
    have jobs := safe.inOp path
    have actualArg := fineOp_catchWorker_stepsTo_read kind x inside hn
    cases kind with
    | workerCursor | workerShared => exact False.elim jobs
    | recheck =>
      cases req
      cases eq_of_heq actualArg.2
      obtain ⟨s, p, f⟩ := a
      exact recheck_uncertified s p f jobs

private def outsideCatches : Generated.Site → Prop
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1
  | .catchWorker_parse_Input_recheck_0 => False
  | _ => True

private theorem site_no_catch {A : ABI} (k : Generated.Site) (a : Generated.Arg k) :
    (siteEntryCode (A := A) k a).body.ReadsWithin outsideCatches := by
  cases k with
  | onceLockGetOrInit rk lv => cases rk <;> cases lv <;> reads_within
  | _ => reads_within

theorem begin_catch_bound {A : ABI} {p : Nat} {code : CodeTable A} {history : List (Label A p)}
    {s s' : Activations code p} {owner : Activation p} {t : ResourceId p .invocation}
    {site : Generated.Site} {arg : Generated.Arg site}
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (pinned : CodePinned code entry)
    (hist : ActivationHistory history s) (step : ActivationStep s ⟨owner, .beginSite t site arg⟩ s')
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest t.serial kind a = .enter t.serial site arg)
    (caller : ∀ c x, (owner, Entry.abi c x) ∈ (s.stack owner.lane).map frameKey →
      ∃ b : Body pureSignature (entry c x).Output,
        Body.SameHistories (entry c x).body (b.expand Twin.fineOp) ∧ OrdinaryRequests b)
    (thread : ∀ start, (s.stack owner.lane).head?.map Saved.entry = some (.thread start) →
      (catchFineBody kind a).ReadsWithin OutsideTransport) :
    (catchFineBody kind a).ReadsWithin OutsideTransport := by
  have cur := step.current
  change BracketStep code owner _ (s.stack owner.lane) (some (.beginSite t site arg)) _ (s'.stack owner.lane) at cur
  have frames := hist.frames owner.lane
  generalize hs : s.stack owner.lane = stack at cur frames caller thread
  generalize s'.stack owner.lane = next at cur
  generalize s'.nextTicket = ticket at cur
  cases cur with
  | @beginSite _ e _ _ _ _ _ _ _ _ _ call =>
    cases frames with
    | cons _ _ suspended _ =>
      obtain ⟨res, pref, read⟩ := parent_beginSite_read suspended call
      have impossible : ¬ outsideCatches site := by
        cases kind <;> cases req <;> exact fun h => h
      cases e with
      | thread start => exact thread start rfl
      | abi c x =>
        obtain ⟨b, same, safe⟩ := caller c x List.mem_cons_self
        obtain ⟨_, _, run, hn⟩ := stepsTo_of_eq_entry (pinned.abi c x) pref read
        exact abi_catch_safe same safe run hn kind a req
      | site k x =>
        obtain ⟨_, _, run, hn⟩ := stepsTo_of_eq_entry (pinned.site k x) pref read
        exact (impossible ((BodyPrefix.to_stepsTo run []).readsWithin (site_no_catch k x) hn)).elim
      | stagedDrop path =>
        obtain ⟨_, _, run, hn⟩ := stepsTo_of_eq_entry (pinned.stagedDrop path) pref read
        have no : (stagedDropEntryCode (A := A) path).body.ReadsWithin outsideCatches := by reads_within
        exact (impossible ((BodyPrefix.to_stepsTo run []).readsWithin no hn)).elim



/-- Find the actual request that pushed a live catch, matching both ticket and argument.
The child need not have replied and may already be unwinding. -/
theorem live_catch_bound {A : ABI} {p : Nat} {code : CodeTable A} {log : List (Label A p)}
    (states : Nat → Activations code p)
    (start : states 0 = Activations.empty code)
    (step : ∀ i (hi : i < log.length), ActivationStep (states i) log[i] (states (i+1)))
    {entry : (c : A.Call) → (a : A.Args c) → EntryCode (.abi c a)}
    (pinned : CodePinned code entry)
    (hist : ∀ i, i ≤ log.length → ActivationHistory (log.take i) (states i))
    (caller : ∀ i (_hi : i < log.length) who c args, log[i]? = some ⟨who, .enterABI c args⟩ →
      ∃ b : Body pureSignature (entry c args).Output,
        Body.SameHistories (entry c args).body (b.expand Twin.fineOp) ∧ OrdinaryRequests b)
    (thread : ∀ j (hj : j < log.length) who t k x start, log[j] = ⟨who, .beginSite t k x⟩ →
      ((states j).stack who.lane).head?.map Saved.entry = some (.thread start) →
      ∀ kind a, catchRequest t.serial kind a = .enter t.serial k x →
        (catchFineBody kind a).ReadsWithin OutsideTransport)
    {j : Nat} (hj : j ≤ log.length) {lane : ResourceId p .lane} {saved : Saved code p}
    (live : saved ∈ (states j).stack lane) (kind : CatchKind) (a : kind.Arg)
    (atCatch : saved.entry = catchEntry kind a) :
    ∀ ticket site arg, .enter ticket site arg ∈ bindEvents saved.activation (log.take j) →
      OutsideTransport site := by
  apply catch_activation_prefix pinned (hist j hj) live kind a atCatch
  obtain ⟨i, hi, entered⟩ := entry_origin states start step hj (e := (saved.activation, saved.entry))
    (lane := lane) (List.mem_map.mpr ⟨_, live, rfl⟩)
  rw [atCatch] at entered
  have lt := hi.trans_le hj
  have found : ∃ k x, log[i] = ⟨log[i].activation, .beginSite saved.activation.ticket k x⟩ ∧
      catchRequest saved.activation.ticket.serial kind a = .enter saved.activation.ticket.serial k x := by
    cases kind <;> exact ⟨_, _, opened_site entered, rfl⟩
  obtain ⟨k, x, label, request⟩ := found
  have thisStep := step i lt
  rw [label] at thisStep
  refine begin_catch_bound pinned (hist i lt.le) thisStep kind a request ?_ ?_
  · intro c args mem
    obtain ⟨pos, earlier, root⟩ := entry_origin states start step lt.le mem
    have old := earlier.trans lt
    exact caller pos old _ c args ((List.getElem?_eq_getElem old).trans (congrArg some (opened_abi root)))
  · intro worker top
    exact thread i lt _ _ k x worker label top kind a request

end Leap.Host.PageCacheReplies

namespace Leap.EndStatement

open Kernel Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.PagesRel

theorem Run.worker_bound {b : BuildIdentity} {H : Host sessionABI}
    (host : WellBehavedHost H) (r : Run b H)
    (queues : ∀ i, i < r.log.length → ∀ id s,
      (r.states i).public.inputs id = some s → OrdinaryQueue s)
    {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {start : ThreadStart}
    {t : ResourceId r.p .invocation} {site : Generated.Site} {arg : Generated.Arg site}
    (label : r.log[j] = ⟨owner, .beginSite t site arg⟩)
    (parent : ((r.states j).activations.stack owner.lane).head?.map Saved.entry = some (.thread start))
    (kind : CatchKind) (a : kind.Arg) (req : catchRequest t.serial kind a = .enter t.serial site arg) :
    (catchFineBody kind a).ReadsWithin OutsideTransport := by
  obtain ⟨w, i, hi, act, tx, _, _, bound, c, args, anc, f, pos, _, rx, tk, checks, res,
      u, drops, live, _, path⟩ :=
    PageCacheReplies.session_thread_catch_dispatch host r hj label parent kind a req
  obtain ⟨e, he, root⟩ := entry_origin (log := r.log) (fun n => (r.states n).activations)
    r.start.act (fun n hn => (r.step n hn).stack) hi.le (e := (act, .abi c args)) (lane := act.lane)
    (List.mem_map.mpr ⟨_, live, rfl⟩)
  have lt := he.trans hi
  have ha := ordinaryArgs_of_state (queues e lt) (r.enter_resolves lt ((List.getElem?_eq_getElem lt).trans (congrArg some (opened_abi root))))
  have jobs := OrdinaryRequests.inOp (session_requests c args ha) path
  exact bound (ordinaryDispatch_of_jobs (work_catch_from w) jobs)

end Leap.EndStatement
