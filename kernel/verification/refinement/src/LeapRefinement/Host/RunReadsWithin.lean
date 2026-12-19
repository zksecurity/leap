module

public import LeapRefinement.Host.SimpleBridge
public import LeapRefinement.Host.EntryReadsWithin

/-! Run-level bridges from `Body.ReadsWithin` / `EntryReadsWithin` to `Run`:
* `Run.stack_tail_not_resourceLeaf`: no frame below the top of a lane's stack is a resource leaf.
* `Run.returnSite_prefix`: every `returnSite` label is reached by a finite `BodyPrefix` of a live non-leaf frame on its
  lane's stack.
* `Run.returnSite_readsWithin`: a uniform `ReadsWithin P` bound over session, thread, and site entries bounds every
  `returnSite` label in the run.
* `Run.stack_abi_span`: throughout a returned public call's span `(enterPos j, j]`, the calling lane's stack has that
  public call at the bottom and only `.site` frames above it. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

variable {b : BuildIdentity} {H : Host sessionABI}

theorem bracketStep_tail_not_resourceLeaf {A p} {code : CodeTable A} {owner : Activation p}
    {n next : Nat} {stack after : List (Saved code p)} {op : Option (Bracket A p)}
    (step : BracketStep code owner n stack op next after)
    (hprev : ∀ top rest, stack = top :: rest → ∀ fr ∈ rest, fr.entry.resourceLeaf = false) :
    ∀ top rest, after = top :: rest → ∀ fr ∈ rest, fr.entry.resourceLeaf = false := by
  cases step with
  | other | pushScope | dropBuffer _ | unwindMutex _ _ | draw _ | onceLockInit _ =>
    intro top rest h fr hfr
    cases h
    exact hprev _ _ rfl fr hfr
  | callerDrop | leave _ | leaveUnwoundABI | leaveThread _ | leaveUnwoundThread =>
    intro top rest h
    cases h
  | enter _ | enterThread _ =>
    intro top rest h fr hfr
    cases h
    cases hfr
  | beginSite hgen _ _ | beginStagedDrop hgen _ _ _ =>
    intro top rest h fr hfr
    cases h
    rcases List.mem_cons.mp hfr with rfl | hmem
    · exact hgen
    · exact hprev _ _ rfl fr hmem
  | returnSite _ _ _ _ _ | returnCatchErr _ _ | returnOnceLockGetOrInit _ _ | endStagedDrop _ _ | leaveUnwoundSite _ =>
    intro top rest h fr hfr
    cases h
    exact hprev _ _ rfl fr (List.mem_cons_of_mem _ hfr)

/-- Every frame below the top of a lane's stack has `resourceLeaf = false`. -/
theorem Run.stack_tail_not_resourceLeaf (r : Run b H) :
    ∀ (i : Nat), i ≤ r.log.length → ∀ lane top rest,
      (r.states i).activations.stack lane = top :: rest →
      ∀ fr ∈ rest, fr.entry.resourceLeaf = false := by
  intro i
  induction i with
  | zero =>
    intro _ lane top rest h
    rw [r.start.act] at h
    cases h
  | succ i ih =>
    intro hi lane top rest h fr hfr
    have hstep := (r.step i (by omega)).stack
    by_cases hlane : lane = r.log[i].activation.lane
    · subst hlane
      exact bracketStep_tail_not_resourceLeaf hstep.current (ih (by omega) _) top rest h fr hfr
    · rw [hstep.otherLanes lane hlane] at h
      exact ih (by omega) lane top rest h fr hfr

theorem stackHistory_second {A p} {code : CodeTable A} {history : List (Label A p)}
    {lane : ResourceId p .lane} {n : Nat} {top second : Saved code p} {rest : List (Saved code p)}
    (sh : StackHistory history lane n (top :: second :: rest)) :
    SuspendedAt second history := by
  cases sh with
  | cons _ _ _ parents =>
    cases parents with
    | cons _ _ hpref _ => exact hpref

/-- At any `returnSite` label in a run, the returning activation has a live non-leaf frame on its lane's stack
whose body reaches `.leave rep` in a finite prefix of `e.events owner (r.log.take j) ++ [.leave rep]`. -/
theorem Run.returnSite_prefix (r : Run b H) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[j] = ⟨owner, .returnSite rep⟩) :
    ∃ (ancestor : Option (Activation r.p)) (e : Entry sessionABI) (f : (r.code e).body.Frame)
      (g : CursorState (r.code e).body.Frame) (u : Bool) (drops : List DropItem),
      e.resourceLeaf = false ∧
      ⟨owner, ancestor, e, .waiting f rep.ticket, u, drops⟩ ∈ (r.states j).activations.stack owner.lane ∧
      BodyPrefix (r.code e).body (.running (r.code e).body.entry)
        (e.events owner (r.log.take j) ++ [.leave rep]) g := by
  have hstep := (r.step j hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  have hhist := (r.history j (Nat.le_of_lt hj)).frames owner.lane
  have htail := r.stack_tail_not_resourceLeaf j (Nat.le_of_lt hj) owner.lane
  obtain ⟨k, a, v, t⟩ := rep
  change BracketStep r.code owner _ _ (some (.returnSite ⟨k, a, v, t⟩)) _ _ at hcur
  generalize hst : (r.states j).activations.stack owner.lane = stack at hcur hhist htail
  generalize (r.states (j + 1)).activations.nextTicket = next at hcur
  generalize (r.states (j + 1)).activations.stack owner.lane = after at hcur
  cases hcur with
  | returnSite _ _ _ resume _ =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩
  | returnCatchErr _ resume =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩
  | returnOnceLockGetOrInit _ resume =>
    have hleaf := htail _ _ rfl _ List.mem_cons_self
    have hsusp := stackHistory_second hhist
    exact ⟨_, _, _, _, _, _, hleaf, List.mem_cons_of_mem _ List.mem_cons_self, hsusp.append resume⟩

theorem readsWithin_of_eq_entry {A : ABI} {e : Entry A} {c₁ c₂ : EntryCode e}
    {P : Generated.Site → Prop} {evs : List BindEvent} {g : CursorState c₁.body.Frame}
    (heq : c₁ = c₂) (hpref : BodyPrefix c₁.body (.running c₁.body.entry) evs g)
    (hreads : c₂.body.ReadsWithin P) {rep : ReplyAt Generated.signature} (hmem : .leave rep ∈ evs) :
    P rep.site := by
  subst heq
  exact (hreads.prefix hpref).2 rep hmem

/-- If every pinned session, thread and site entry body reads only sites satisfying `P`, then every `returnSite`
label in the run satisfies `P`. -/
theorem Run.returnSite_readsWithin (r : Run b H) {P : Generated.Site → Prop}
    (habi : ∀ c a, (sessionEntryCode c a).body.ReadsWithin P)
    (hthr : ∀ start, (threadEntryCode (A := sessionABI) start).body.ReadsWithin P)
    (hsite : ∀ k a, (siteEntryCode (A := sessionABI) k a).body.ReadsWithin P)
    (hstaged : ∀ path, (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin P)
    {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[j] = ⟨owner, .returnSite rep⟩) : P rep.site := by
  obtain ⟨_, e, _, _, _, _, _, _, hpref⟩ := r.returnSite_prefix hj hl
  have hmem : .leave rep ∈ e.events owner (r.log.take j) ++ [.leave rep] :=
    List.mem_append_right _ List.mem_cons_self
  cases e with
  | abi c a => exact readsWithin_of_eq_entry (r.pinned.abi c a) hpref (habi c a) hmem
  | thread start => exact readsWithin_of_eq_entry (r.pinned.thread start) hpref (hthr start) hmem
  | site k a => exact readsWithin_of_eq_entry (r.pinned.site k a) hpref (hsite k a) hmem
  | stagedDrop path => exact readsWithin_of_eq_entry (r.pinned.stagedDrop path) hpref (hstaged path) hmem

theorem bracketStep_abi_span {A : ABI} {p : Nat} {code : CodeTable A} {owner act : Activation p}
    {c : A.Call} {a : A.Args c} {n next : Nat} {stack after : List (Saved code p)}
    {op : Option (Bracket A p)}
    (step : BracketStep code act n stack op next after)
    (hnoLeave : (∀ c' a' ret' out', op = some (.leave c' a' ret' out') → act ≠ owner) ∧
      (∀ c' a', op = some (.leaveUnwoundABI c' a') → act ≠ owner))
    {sites : List (Saved code p)} {f : CursorState (code (.abi c a)).body.Frame}
    {u : Bool} {drops : List DropItem}
    (hstack : stack = sites ++ [⟨owner, none, .abi c a, f, u, drops⟩])
    (hsites : ∀ fr ∈ sites, (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path)) :
    ∃ (sites' : List (Saved code p)) (f' : CursorState (code (.abi c a)).body.Frame)
      (u' : Bool) (drops' : List DropItem),
      after = sites' ++ [⟨owner, none, .abi c a, f', u', drops'⟩] ∧
      ∀ fr ∈ sites', (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path) := by
  cases step with
  | other | pushScope _ | onceLockInit _ => exact ⟨sites, f, u, drops, hstack, hsites⟩
  | callerDrop | enter _ | enterThread _ =>
    cases sites <;> simp at hstack
  | leave _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hstack
      have hact : act = owner := congrArg Saved.activation hstack
      exact absurd hact (hnoLeave.1 _ _ _ _ rfl)
    | cons _ _ => simp at hstack
  | leaveUnwoundABI =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hstack
      have hact : act = owner := congrArg Saved.activation hstack
      exact absurd hact (hnoLeave.2 _ _ rfl)
    | cons _ _ => simp at hstack
  | leaveThread _ | leaveUnwoundThread =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hstack
      have hent := congrArg Saved.entry hstack
      cases hent
    | cons _ _ => simp at hstack
  | @dropBuffer ancestor e f0 u0 b0 h0 d0 d0' rest _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      cases hfr
      exact ⟨[], f, u, d0', rfl, fun _ h => nomatch h⟩
    | cons s ss =>
      simp only [List.cons_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      refine ⟨⟨act, ancestor, e, f0, u0, d0'⟩ :: ss, f, u, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have : e = s.entry := congrArg Saved.entry hfr
        rcases hsites s List.mem_cons_self with ⟨k', arg', hse⟩ | ⟨path, hse⟩
        · exact .inl ⟨k', arg', this.trans hse⟩
        · exact .inr ⟨path, this.trans hse⟩
      · exact hsites fr (List.mem_cons_of_mem _ hmem)
  | @unwindMutex ancestor e f0 u0 m0 cid0 d0 d0' rest _ _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      cases hfr
      exact ⟨[], f, true, d0', rfl, fun _ h => nomatch h⟩
    | cons s ss =>
      simp only [List.cons_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      refine ⟨⟨act, ancestor, e, f0, true, d0'⟩ :: ss, f, u, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have : e = s.entry := congrArg Saved.entry hfr
        rcases hsites s List.mem_cons_self with ⟨k', arg', hse⟩ | ⟨path, hse⟩
        · exact .inl ⟨k', arg', this.trans hse⟩
        · exact .inr ⟨path, this.trans hse⟩
      · exact hsites fr (List.mem_cons_of_mem _ hmem)
  | @beginSite ancestor e f0 g t k arg d0 rest _ _ _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      cases hfr
      refine ⟨[Saved.start code ⟨owner.lane, t⟩ (some owner) (.site k arg)], .waiting g t.serial, false, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_singleton.mp hmem with rfl
      exact .inl ⟨k, arg, rfl⟩
    | cons s ss =>
      simp only [List.cons_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      refine ⟨Saved.start code ⟨act.lane, t⟩ (some act) (.site k arg) ::
        ⟨act, ancestor, e, .waiting g t.serial, false, d0⟩ :: ss, f, u, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inl ⟨k, arg, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s.entry := congrArg Saved.entry hfr
          rcases hsites s List.mem_cons_self with ⟨k', arg', hse⟩ | ⟨path, hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path, this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ hmem)
  | @beginStagedDrop ancestor e f0 u0 t path d0 rest _ _ _ _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      cases hfr
      refine ⟨[Saved.start code ⟨owner.lane, t⟩ (some owner) (.stagedDrop path)], f, true, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_singleton.mp hmem with rfl
      exact .inr ⟨path, rfl⟩
    | cons s ss =>
      simp only [List.cons_append, List.cons.injEq] at hstack
      obtain ⟨hfr, rfl⟩ := hstack
      refine ⟨Saved.start code ⟨act.lane, t⟩ (some act) (.stagedDrop path) ::
        ⟨act, ancestor, e, f0, true, d0⟩ :: ss, f, u, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inr ⟨path, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s.entry := congrArg Saved.entry hfr
          rcases hsites s List.mem_cons_self with ⟨k', arg', hse⟩ | ⟨path', hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path', this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ hmem)
  | @returnSite ancestor e f0 g t k arg v child pd pd' rest _ _ _ _ _ =>
    cases sites with
    | nil => simp at hstack
    | cons s1 ss =>
      cases ss with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        cases hfr
        exact ⟨[], g, false, pd', rfl, fun _ h => nomatch h⟩
      | cons s2 ss' =>
        simp only [List.cons_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        refine ⟨⟨act, ancestor, e, g, false, pd'⟩ :: ss', f, u, drops, rfl, ?_⟩
        intro fr hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s2.entry := congrArg Saved.entry hfr
          rcases hsites s2 (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨k', arg', hse⟩ | ⟨path, hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path, this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
  | @returnCatchErr ancestor e f0 g t k arg v child cu pd rest _ _
  | @returnOnceLockGetOrInit ancestor e f0 g t k l c0 fn v child pd rest _ _ =>
    cases sites with
    | nil => simp at hstack
    | cons s1 ss =>
      cases ss with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        cases hfr
        exact ⟨[], g, false, drops, rfl, fun _ h => nomatch h⟩
      | cons s2 ss' =>
        simp only [List.cons_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        refine ⟨⟨act, ancestor, e, g, false, pd⟩ :: ss', f, u, drops, rfl, ?_⟩
        intro fr hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s2.entry := congrArg Saved.entry hfr
          rcases hsites s2 (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨k', arg', hse⟩ | ⟨path, hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path, this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
  | @endStagedDrop ancestor e f0 t path child pd pd' rest _ _ =>
    cases sites with
    | nil => simp at hstack
    | cons s1 ss =>
      cases ss with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        cases hfr
        exact ⟨[], f, true, pd', rfl, fun _ h => nomatch h⟩
      | cons s2 ss' =>
        simp only [List.cons_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        refine ⟨⟨act, ancestor, e, f0, true, pd'⟩ :: ss', f, u, drops, rfl, ?_⟩
        intro fr hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s2.entry := congrArg Saved.entry hfr
          rcases hsites s2 (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨k', arg', hse⟩ | ⟨path', hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path', this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
  | @leaveUnwoundSite ancestor e f0 t k arg child uChild pd rest _ =>
    cases sites with
    | nil => simp at hstack
    | cons s1 ss =>
      cases ss with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        cases hfr
        exact ⟨[], .waiting f0 t.serial, true, drops, rfl, fun _ h => nomatch h⟩
      | cons s2 ss' =>
        simp only [List.cons_append, List.cons.injEq] at hstack
        obtain ⟨_, hfr, rfl⟩ := hstack
        refine ⟨⟨act, ancestor, e, .waiting f0 t.serial, true, pd⟩ :: ss', f, u, drops, rfl, ?_⟩
        intro fr hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have : e = s2.entry := congrArg Saved.entry hfr
          rcases hsites s2 (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨k', arg', hse⟩ | ⟨path', hse⟩
          · exact .inl ⟨k', arg', this.trans hse⟩
          · exact .inr ⟨path', this.trans hse⟩
        · exact hsites fr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
  | @draw t arg ans f0 g d0 rest _ =>
    cases sites with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hstack
      have hent := congrArg Saved.entry hstack.1
      cases hent
    | cons s ss =>
      simp only [List.cons_append, List.cons.injEq] at hstack
      obtain ⟨_, rfl⟩ := hstack
      refine ⟨⟨⟨act.lane, t⟩, some act, .site DrawSite arg, g, false, d0⟩ :: ss, f, u, drops, rfl, ?_⟩
      intro fr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inl ⟨DrawSite, arg, rfl⟩
      · exact hsites fr (List.mem_cons_of_mem _ hmem)

/-- Throughout a returned public call's span `(enterPos j, j]`, the calling lane's stack has the public entry
`⟨owner, none, .abi c a, f, u, drops⟩` at its bottom and only `.site` or `.stagedDrop` frames above it. -/
theorem Run.stack_abi_span (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∀ d, r.enterPos j < d → d ≤ j →
      ∃ (sites : List (Saved r.code r.p)) (f : CursorState (r.code (.abi c a)).body.Frame)
        (u : Bool) (drops : List DropItem),
        (r.states d).activations.stack owner.lane = sites ++ [⟨owner, none, .abi c a, f, u, drops⟩] ∧
        ∀ fr ∈ sites, (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path) := by
  obtain ⟨hej, hen, hbet⟩ := r.enterPos_matches hc hj hl
  have he : r.enterPos j < r.log.length := by omega
  have hle : r.log[r.enterPos j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  have hbase : ∃ (sites : List (Saved r.code r.p)) (f : CursorState (r.code (.abi c a)).body.Frame)
      (u : Bool) (drops : List DropItem),
      (r.states (r.enterPos j + 1)).activations.stack owner.lane = sites ++ [⟨owner, none, .abi c a, f, u, drops⟩] ∧
      ∀ fr ∈ sites, (∃ k arg, fr.entry = .site k arg) ∨ (∃ path, fr.entry = .stagedDrop path) := by
    have hstep := (r.step (r.enterPos j) he).stack
    rw [hle] at hstep
    have hcur := hstep.current
    change BracketStep r.code owner _ _ (some (.enter c a)) _ _ at hcur
    generalize (r.states (r.enterPos j)).activations.stack owner.lane = st at hcur
    generalize (r.states (r.enterPos j + 1)).activations.nextTicket = nx at hcur
    generalize hst : (r.states (r.enterPos j + 1)).activations.stack owner.lane = af at hcur
    cases hcur with
    | enter _ =>
      exact ⟨[], .running (r.code (.abi c a)).body.entry, false, [], rfl, fun _ h => nomatch h⟩
  intro d hed hdj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show r.enterPos j + 1 ≤ d by omega)
  induction m with
  | zero => exact hbase
  | succ m ih =>
    obtain ⟨sites, f, u, drops, hstack, hsites⟩ := ih (by omega) (by omega)
    set t := r.enterPos j + 1 + m
    have ht_lt : t < r.log.length := by omega
    have hstep := (r.step t ht_lt).stack
    by_cases hlane : owner.lane = r.log[t].activation.lane
    · have hnoLeave : (∀ c' a' ret' out', r.log[t].bracket = some (.leave c' a' ret' out') →
          r.log[t].activation ≠ owner) ∧
        (∀ c' a', r.log[t].bracket = some (.leaveUnwoundABI c' a') →
          r.log[t].activation ≠ owner) := by
        constructor
        · intro c' a' ret' out' hbr hact
          have habi := hbet t (by omega) (by omega) r.log[t] (List.getElem?_eq_getElem ht_lt) hact
          generalize r.log[t] = lab at hbr habi
          cases lab with
          | mk act' obs' => cases obs' <;> simp [Label.bracket, Label.isABI] at hbr habi
        · intro c' a' hbr hact
          have habi := hbet t (by omega) (by omega) r.log[t] (List.getElem?_eq_getElem ht_lt) hact
          generalize r.log[t] = lab at hbr habi
          cases lab with
          | mk act' obs' => cases obs' <;> simp [Label.bracket, Label.isABI] at hbr habi
      rw [show r.enterPos j + 1 + (m + 1) = t + 1 by omega, hlane]
      exact bracketStep_abi_span hstep.current hnoLeave (hlane ▸ hstack) hsites
    · rw [show r.enterPos j + 1 + (m + 1) = t + 1 by omega, hstep.otherLanes owner.lane hlane]
      exact ⟨sites, f, u, drops, hstack, hsites⟩

end Leap.EndStatement
