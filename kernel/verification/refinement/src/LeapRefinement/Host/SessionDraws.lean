module

public import LeapRefinement.Host.FineReplies
public import LeapRefinement.Host.RunReadsWithin

/-! (B) at `nextCheckpoint` in a session run: draw ordering within an activation, caller-discipline span disjointness,
unconditional draw attribution (`Run.drawsByCaller` from `EntryReadsWithin` and `Run.stack_abi_span`), freshness of
drawn checkpoint owners (`Run.callDraws_fresh`), fine-to-coarse cursor equality (`Run.fineDraws_cursorFor`),
and `Body.ReadsWithin`-based `fineDraws` preservation (`body_eval_preserves_fineDraws`,
`fineOp_preserves_fineDraws`). -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- While a draw leaf is the top frame of its lane, a step on that lane keeps it on top, unless the step is the
leaf's return to its parent. -/
theorem ActivationStep.drawLeaf_top {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {l : Label A p} (step : ActivationStep s l t) {lane : ResourceId p .lane} {tk : ResourceId p .invocation}
    {P : Activation p} {a : Generated.Arg DrawSite} {f : CursorState (code (.site DrawSite a)).body.Frame}
    {rest : List (Saved code p)}
    (htop : s.stack lane = ⟨⟨lane, tk⟩, some P, .site DrawSite a, f, false, []⟩ :: rest) :
    (∃ g, t.stack lane = ⟨⟨lane, tk⟩, some P, .site DrawSite a, g, false, []⟩ :: rest) ∨
      (l.activation = P ∧ ∃ v, l.observation = .returnSite ⟨DrawSite, a, v, tk.serial⟩) := by
  obtain ⟨⟨L, T⟩, obs⟩ := l
  by_cases hl : L = lane
  · subst hl
    have one := step.current
    change BracketStep code ⟨L, T⟩ s.nextTicket (s.stack L) (Label.bracket ⟨⟨L, T⟩, obs⟩) t.nextTicket
      (t.stack L) at one
    rw [htop] at one
    generalize s.nextTicket = n at one
    generalize t.nextTicket = n' at one
    generalize hb : Label.bracket ⟨⟨L, T⟩, obs⟩ = br at one
    generalize t.stack L = after at one ⊢
    cases one with
    | other | pushScope => exact .inl ⟨f, rfl⟩
    | beginSite generated _ _ =>
      simp [Entry.resourceLeaf, isResourceSite] at generated
    | dropBuffer hrem => obtain ⟨pre, post, h, -⟩ := hrem; cases pre <;> simp at h
    | unwindMutex hrem _ => obtain ⟨pre, post, h, -⟩ := hrem; cases pre <;> simp at h
    | beginStagedDrop generated _ _ _ => simp [Entry.resourceLeaf, isResourceSite] at generated
    | returnSite _ _ _ _ _ =>
      refine .inr ⟨rfl, ?_⟩
      cases obs <;> simp [Label.bracket] at hb
      subst hb; exact ⟨_, rfl⟩
    | returnCatchErr catchErr _ =>
      simp [isCatchErr] at catchErr
    | draw _ => exact .inl ⟨_, rfl⟩
    | leaveUnwoundSite notLeaf => simp [isResourceSite] at notLeaf
  · exact .inl ⟨f, by rw [step.otherLanes lane (Ne.symm hl), htop]⟩

/-- No draw state entry exists for a ticket not yet issued. -/
theorem DrawTrace.unissued {A : ABI} (r : DrawTrace A)
    (hhist : ∀ i, i ≤ r.log.length → ActivationHistory (r.log.take i) (r.activations i)) : ∀ x, x ≤ r.log.length →
    ∀ t : ResourceId r.p .invocation, (r.activations x).nextTicket ≤ t.serial →
      (r.draws x).issued t = none := by
  intro x
  induction x with
  | zero =>
    intro _ t _
    rw [r.startDraws]
    rfl
  | succ x ih =>
    intro hx t ht
    have hxl : x < r.log.length := by omega
    have prev := hhist x (Nat.le_of_lt hxl)
    have hact := r.stepAct x hxl
    have mono : (r.activations x).nextTicket ≤ (r.activations (x + 1)).nextTicket :=
      hact.current.monotone
    have absent := ih (Nat.le_of_lt hxl) t (mono.trans ht)
    have changeDraw := r.stepDraw x hxl
    cases ev : r.log[x].drawEvent with
    | none =>
      have same : r.draws (x + 1) = r.draws x := by
        simpa [DrawAt, ev] using changeDraw
      rw [same]; exact absent
    | some e =>
      have change : DrawStep (r.draws x) e (r.draws (x + 1)) := by
        simpa [DrawAt, ev] using changeDraw
      generalize r.draws x = old at change absent
      generalize r.draws (x + 1) = new at change ⊢
      cases change with
      | @linearize rec _ _ _ _ =>
        obtain ⟨ticket, arg, answer, hobs, hrec⟩ := drawEvent_linearize ev
        generalize hlx : r.log[x] = l at hact hobs hrec
        obtain ⟨act, obs⟩ := l
        simp only at hobs
        subst hobs
        obtain ⟨_, _, _, head⟩ := hact.draw_is_live
        have frames := prev.frames act.lane
        rw [head] at frames
        have issued : ticket.serial < (r.activations x).nextTicket := by
          cases frames with
          | cons _ issued _ _ => exact issued
        have hne : t ≠ rec.call.ticket := by
          intro same
          rw [hrec] at same
          subst same
          omega
        simpa [DrawState.mark, hne] using absent
      | @returned rec pending =>
        have hne : t ≠ rec.call.ticket := by
          intro same
          subst same
          rw [absent] at pending
          cases pending
        simpa [DrawState.mark, hne] using absent

/-- A `beginSite` takes the next fresh ticket. -/
theorem ActivationStep.begin_fresh {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {tk : ResourceId p .invocation} {k : Generated.Site} {a : Generated.Arg k}
    (step : ActivationStep s ⟨owner, .beginSite tk k a⟩ t) : tk.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.beginSite tk k a)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | beginSite _ fresh _ => exact fresh

/-- A draw begun at `b'` and returned at `d` was linearized strictly between the two. -/
theorem DrawTrace.linearize_between {A : ABI} (r : DrawTrace A)
    (hhist : ∀ i, i ≤ r.log.length → ActivationHistory (r.log.take i) (r.activations i)) {b' d : Nat} (hbd : b' < d)
    (hd : d < r.log.length) {P : Activation r.p} {tk : ResourceId r.p .invocation} {a : Generated.Arg DrawSite}
    (hb : r.log[b']? = some ⟨P, .beginSite tk DrawSite a⟩) {rec : DrawRecord r.p}
    (hret : (r.log.map Label.drawEvent)[d]? = some (some (.returned rec))) (htk : rec.call.ticket = tk) :
    ∃ L, b' < L ∧ L < d ∧ (r.log.map Label.drawEvent)[L]? = some (some (.linearize rec)) := by
  have hbl : b' < r.log.length := by omega
  have hlb : r.log[b'] = ⟨P, .beginSite tk DrawSite a⟩ := by
    rw [List.getElem?_eq_getElem hbl] at hb; exact Option.some.inj hb
  have fresh : tk.serial = (r.activations b').nextTicket := by
    have hs := r.stepAct b' hbl
    rw [hlb] at hs
    exact ActivationStep.begin_fresh hs
  have absent := r.unissued hhist b' (Nat.le_of_lt hbl) tk (Nat.le_of_eq fresh.symm)
  have same : r.draws (b' + 1) = r.draws b' := by
    have d0 := r.stepDraw b' hbl
    rw [hlb] at d0
    simpa [DrawAt, Label.drawEvent] using d0
  have run := r.drawReplayFrom (b' + 1) (by omega)
  have hidx : ((r.log.drop (b' + 1)).map Label.drawEvent)[d - (b' + 1)]? = some (some (.returned rec)) := by
    rw [List.map_drop, List.getElem?_drop, show b' + 1 + (d - (b' + 1)) = d by omega]
    exact hret
  rcases run.returned_pending_or_earlier hidx with pending | ⟨e, he, hlin⟩
  · rw [same, htk, absent] at pending
    cases pending
  · refine ⟨b' + 1 + e, by omega, by omega, ?_⟩
    rw [List.map_drop, List.getElem?_drop] at hlin
    exact hlin

/-- A saved frame's identity: its activation, parent and entry. -/
def savedIdent {A : ABI} {p : Nat} {code : CodeTable A} (sv : Saved code p) :
    Activation p × Option (Activation p) × Entry A :=
  (sv.activation, sv.parent, sv.entry)

/-- One step on a lane: every frame after it is a frame before it, up to its cursor state, or the site frame a
`beginSite` label of its parent pushed. -/
theorem ActivationStep.frame_origin {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {l : Label A p} (step : ActivationStep s l t) (lane : ResourceId p .lane) (sv : Saved code p)
    (hsv : sv ∈ t.stack lane) :
    sv.parent = none ∨ (∃ sv' ∈ s.stack lane, savedIdent sv' = savedIdent sv) ∨
      (∃ k a, sv.parent = some l.activation ∧ sv.entry = .site k a ∧
        l.observation = .beginSite sv.activation.ticket k a ∧ sv.activation.lane = l.activation.lane) ∨
      (∃ path, sv.parent = some l.activation ∧ sv.entry = .stagedDrop path ∧
        l.observation = .beginStagedDrop sv.activation.ticket path ∧ sv.activation.lane = l.activation.lane) := by
  by_cases hl : l.activation.lane = lane
  · subst hl
    obtain ⟨⟨L, T⟩, obs⟩ := l
    have one := step.current
    change BracketStep code ⟨L, T⟩ s.nextTicket (s.stack L) (Label.bracket ⟨⟨L, T⟩, obs⟩) t.nextTicket
      (t.stack L) at one
    generalize s.nextTicket = n at one
    generalize t.nextTicket = n' at one
    generalize hb : Label.bracket ⟨⟨L, T⟩, obs⟩ = br at one
    generalize hold : s.stack L = old at one ⊢
    generalize hnew : t.stack L = new at one
    rw [hnew] at hsv
    cases one with
    | other | pushScope | onceLockInit _ => exact .inr (.inl ⟨sv, hsv, rfl⟩)
    | callerDrop | leave _ | leaveUnwoundABI | leaveThread _ | leaveUnwoundThread => cases hsv
    | enter _ | enterThread _ =>
      rcases List.mem_singleton.1 hsv with rfl
      exact .inl rfl
    | dropBuffer _ | unwindMutex _ _ | draw _ =>
      rcases List.mem_cons.1 hsv with rfl | hsv
      · exact .inr (.inl ⟨_, List.mem_cons_self, rfl⟩)
      · exact .inr (.inl ⟨sv, List.mem_cons_of_mem _ hsv, rfl⟩)
    | beginSite _ _ _ =>
      cases obs <;> simp [Label.bracket] at hb
      rcases hb with ⟨rfl, rfl, h⟩
      cases h
      rcases List.mem_cons.1 hsv with rfl | hsv
      · exact .inr (.inr (.inl ⟨_, _, rfl, rfl, rfl, rfl⟩))
      · rcases List.mem_cons.1 hsv with rfl | hsv
        · exact .inr (.inl ⟨_, List.mem_cons_self, rfl⟩)
        · exact .inr (.inl ⟨sv, List.mem_cons_of_mem _ hsv, rfl⟩)
    | beginStagedDrop _ _ _ _ =>
      cases obs <;> simp [Label.bracket] at hb
      rcases hb with ⟨rfl, rfl⟩
      rcases List.mem_cons.1 hsv with rfl | hsv
      · exact .inr (.inr (.inr ⟨_, rfl, rfl, rfl, rfl⟩))
      · rcases List.mem_cons.1 hsv with rfl | hsv
        · exact .inr (.inl ⟨_, List.mem_cons_self, rfl⟩)
        · exact .inr (.inl ⟨sv, List.mem_cons_of_mem _ hsv, rfl⟩)
    | returnSite _ _ _ _ _ | returnCatchErr _ _ | returnOnceLockGetOrInit _ _ | endStagedDrop _ | leaveUnwoundSite _ =>
      rcases List.mem_cons.1 hsv with rfl | hsv
      · exact .inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      · exact .inr (.inl ⟨sv, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv), rfl⟩)
  · exact .inr (.inl ⟨sv, by rw [← step.otherLanes lane (Ne.symm hl)]; exact hsv, rfl⟩)

/-- Every frame with a parent on a trace's stacks was pushed by a `beginSite` or `beginStagedDrop` of that parent at an
earlier position. -/
theorem siteFrame_begun_of_steps {A : ABI} {p : Nat} {code : CodeTable A} {log : List (Label A p)}
    {activations : Nat → Activations code p}
    (hstart : activations 0 = Activations.empty code)
    (hstep : ∀ i (hi : i < log.length), ActivationStep (activations i) log[i] (activations (i + 1))) :
    ∀ x, x ≤ log.length → ∀ lane (sv : Saved code p),
      sv ∈ (activations x).stack lane → ∀ par, sv.parent = some par →
        ∃ b' < x,
          (∃ k a, sv.entry = .site k a ∧ log[b']? = some ⟨par, .beginSite sv.activation.ticket k a⟩) ∨
          (∃ path, sv.entry = .stagedDrop path ∧ log[b']? = some ⟨par, .beginStagedDrop sv.activation.ticket path⟩) := by
  intro x
  induction x with
  | zero =>
    intro _ lane sv hsv
    rw [hstart] at hsv
    cases hsv
  | succ x ih =>
    intro hx lane sv hsv par hpar
    have hxl : x < log.length := by omega
    rcases ActivationStep.frame_origin (hstep x hxl) lane sv hsv with hnone | ⟨sv', hmem, hid⟩ |
      ⟨k, a, hp, he, hobs, -⟩ | ⟨path, hp, he, hobs, -⟩
    · rw [hnone] at hpar; cases hpar
    · simp only [savedIdent, Prod.mk.injEq] at hid
      obtain ⟨hact, hp', he'⟩ := hid
      obtain ⟨b', hb', hcase⟩ := ih (Nat.le_of_lt hxl) lane sv' hmem par (hp'.trans hpar)
      rcases hcase with ⟨k, a, hent, hlog⟩ | ⟨path, hent, hlog⟩
      · exact ⟨b', by omega, .inl ⟨k, a, he' ▸ hent, by rw [← hact]; exact hlog⟩⟩
      · exact ⟨b', by omega, .inr ⟨path, he' ▸ hent, by rw [← hact]; exact hlog⟩⟩
    · rw [hp] at hpar
      cases hpar
      refine ⟨x, by omega, .inl ⟨k, a, he, ?_⟩⟩
      rw [List.getElem?_eq_getElem hxl]
      congr 1
      generalize log[x] = l at hobs ⊢
      obtain ⟨act, obs⟩ := l
      simp only at hobs ⊢
      rw [hobs]
    · rw [hp] at hpar
      cases hpar
      refine ⟨x, by omega, .inr ⟨path, he, ?_⟩⟩
      rw [List.getElem?_eq_getElem hxl]
      congr 1
      generalize log[x] = l at hobs ⊢
      obtain ⟨act, obs⟩ := l
      simp only at hobs ⊢
      rw [hobs]

/-- While a draw leaf is the top frame of its lane, no label on that lane begins a site. -/
theorem ActivationStep.no_begin_under_drawLeaf {A : ABI} {p : Nat} {code : CodeTable A}
    {s t : Activations code p} {l : Label A p} (step : ActivationStep s l t) {lane : ResourceId p .lane}
    {tk : ResourceId p .invocation} {P : Activation p} {a : Generated.Arg DrawSite}
    {f : CursorState (code (.site DrawSite a)).body.Frame} {rest : List (Saved code p)}
    (htop : s.stack lane = ⟨⟨lane, tk⟩, some P, .site DrawSite a, f, false, []⟩ :: rest) (hl : l.activation.lane = lane)
    (t' : ResourceId p .invocation) (k : Generated.Site) (a' : Generated.Arg k) :
    l.observation ≠ .beginSite t' k a' := by
  intro hobs
  obtain ⟨⟨L, T⟩, obs⟩ := l
  simp only at hl hobs
  subst hl hobs
  have one := step.current
  change BracketStep code ⟨L, T⟩ s.nextTicket (s.stack L) (some (.beginSite t' k a')) t.nextTicket
    (t.stack L) at one
  rw [htop] at one
  generalize s.nextTicket = n at one
  generalize t.nextTicket = n' at one
  generalize t.stack L = after at one
  cases one with
  | beginSite generated _ _ => simp [Entry.resourceLeaf, isResourceSite] at generated

/-- A draw begun at `b'` stays the top frame of its lane until its return. -/
theorem DrawTrace.drawLeaf_top {A : ABI} (r : DrawTrace A) {b' : Nat} (hbl : b' < r.log.length)
    {P : Activation r.p} {tk : ResourceId r.p .invocation} {a : Generated.Arg DrawSite}
    (hlb : r.log[b'] = ⟨P, .beginSite tk DrawSite a⟩) :
    ∀ x, b' < x → x ≤ r.log.length →
      (∀ y, b' < y → y < x → ∀ (hy : y < r.log.length) v, r.log[y] ≠ ⟨P, .returnSite ⟨DrawSite, a, v, tk.serial⟩⟩) →
      ∃ f rest, (r.activations x).stack P.lane = ⟨⟨P.lane, tk⟩, some P, .site DrawSite a, f, false, []⟩ :: rest := by
  intro x hbx
  induction x with
  | zero => omega
  | succ x ih =>
    intro hx hnoret
    have hxl : x < r.log.length := by omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hbx) with hlt | heq
    · obtain ⟨f, rest, htop⟩ := ih hlt (Nat.le_of_lt hxl) (fun y h1 h2 => hnoret y h1 (by omega))
      rcases ActivationStep.drawLeaf_top (r.stepAct x hxl) htop with ⟨g, hg⟩ | ⟨hact, v, hobs⟩
      · exact ⟨g, rest, hg⟩
      · exfalso
        apply hnoret x hlt (by omega) hxl v
        generalize r.log[x] = l at hact hobs ⊢
        obtain ⟨act, obs⟩ := l
        simp only at hact hobs
        rw [hact, hobs]
    · subst heq
      have one := (r.stepAct b' hbl).current
      rw [hlb] at one
      change BracketStep r.code P _ (_) (some (.beginSite tk DrawSite a)) _ _ at one
      generalize (r.activations b').nextTicket = n at one
      generalize (r.activations (b' + 1)).nextTicket = n' at one
      generalize (r.activations b').stack P.lane = old at one
      generalize hnew : (r.activations (b' + 1)).stack P.lane = new at one ⊢
      cases one with
      | beginSite _ _ _ => exact ⟨_, _, rfl⟩

/-- A label whose draw event is a return is the draw's return to its parent. -/
theorem drawEvent_returned {A : ABI} {p : Nat} {l : Label A p} {rec : DrawRecord p}
    (h : l.drawEvent = some (.returned rec)) :
    ∃ v, l = ⟨⟨rec.call.lane, rec.call.parent⟩, .returnSite ⟨DrawSite, rec.call.arg, v, rec.call.ticket.serial⟩⟩ ∧
      replyDraw v = rec.answer := by
  obtain ⟨act, obs⟩ := l
  cases obs <;> simp only [Label.drawEvent, reduceCtorEq, Option.some.injEq] at h
  case returnSite r =>
    obtain ⟨site, arg, val, t⟩ := r
    cases site <;> simp only [Option.some.injEq, DrawEvent.returned.injEq, reduceCtorEq] at h
    subst h
    exact ⟨val, rfl, rfl⟩

/-- Two returns of draws at different positions have different tickets: a draw's return is unique. -/
theorem DrawTrace.drawReturn_unique {A : ABI} (r : DrawTrace A) {d d' : Nat} (hne : d ≠ d')
    {rec rec' : DrawRecord r.p} (h : (r.log.map Label.drawEvent)[d]? = some (some (.returned rec)))
    (h' : (r.log.map Label.drawEvent)[d']? = some (some (.returned rec'))) : rec.call.ticket ≠ rec'.call.ticket := by
  have run := r.drawReplay
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact run.return_positions_distinct hlt h h'
  · exact (run.return_positions_distinct hgt h' h).symm

theorem resourceId_ext {p : Nat} {k : IdKind} {x y : ResourceId p k} (h : x.serial = y.serial) : x = y := by
  cases x; cases y; simp_all

/-- A returned draw was begun by its parent at an earlier position. -/
theorem DrawTrace.returnedDraw_begun {A : ABI} (r : DrawTrace A) {d : Nat} (hd : d < r.log.length)
    {rec : DrawRecord r.p} (hret : (r.log.map Label.drawEvent)[d]? = some (some (.returned rec))) :
    ∃ b' < d, r.log[b']? = some ⟨⟨rec.call.lane, rec.call.parent⟩, .beginSite rec.call.ticket DrawSite rec.call.arg⟩ := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hd] at hret
  obtain ⟨v, hl, -⟩ := drawEvent_returned (Option.some.inj hret)
  have one := (r.stepAct d hd).current
  rw [hl] at one
  change BracketStep r.code ⟨rec.call.lane, rec.call.parent⟩ _ _
    (some (.returnSite ⟨DrawSite, rec.call.arg, v, rec.call.ticket.serial⟩)) _ _ at one
  generalize hts : rec.call.ticket.serial = ts at one
  generalize (r.activations d).nextTicket = n at one
  generalize (r.activations (d + 1)).nextTicket = n' at one
  generalize hold : (r.activations d).stack rec.call.lane = old at one
  generalize (r.activations (d + 1)).stack rec.call.lane = new at one
  cases one with
  | returnSite _ _ _ _ _ =>
    obtain ⟨b', hb', hcase⟩ :=
      siteFrame_begun_of_steps r.startAct r.stepAct d (Nat.le_of_lt hd) rec.call.lane _
        (by rw [hold]; exact List.mem_cons_self) _ rfl
    rcases hcase with ⟨k', a', hent, hlog⟩ | ⟨path, hent, -⟩
    swap
    · cases hent
    simp only [Entry.site.injEq] at hent
    obtain ⟨rfl, hheq⟩ := hent
    cases hheq
    refine ⟨b', hb', ?_⟩
    rw [hlog]
    congr
    exact resourceId_ext hts.symm
  | returnCatchErr catchErr _ => simp [isCatchErr] at catchErr

/-- Between a draw's begin and its return no other return of that draw occurs. -/
theorem DrawTrace.noOtherReturn {A : ABI} (r : DrawTrace A) {d : Nat} {rec : DrawRecord r.p}
    (h : (r.log.map Label.drawEvent)[d]? = some (some (.returned rec))) :
    ∀ y, y ≠ d → ∀ (hy : y < r.log.length) v,
      r.log[y] ≠ ⟨⟨rec.call.lane, rec.call.parent⟩, .returnSite ⟨DrawSite, rec.call.arg, v, rec.call.ticket.serial⟩⟩ := by
  intro y hyd hy v hly
  have hy' : (r.log.map Label.drawEvent)[y]? = some (some (.returned
      ⟨⟨rec.call.lane, rec.call.parent, ⟨rec.call.ticket.serial⟩, rec.call.arg⟩, replyDraw v⟩)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hy, hly]
    rfl
  exact r.drawReturn_unique hyd hy' h (resourceId_ext rfl)

/-- Two draws returned to one activation: the one returned first was linearized first. -/
theorem DrawTrace.ownerDraws_ordered {A : ABI} (r : DrawTrace A)
    (hhist : ∀ i, i ≤ r.log.length → ActivationHistory (r.log.take i) (r.activations i)) {d₁ d₂ : Nat} (h12 : d₁ < d₂)
    (hd₂ : d₂ < r.log.length) {rec₁ rec₂ : DrawRecord r.p}
    (h₁ : (r.log.map Label.drawEvent)[d₁]? = some (some (.returned rec₁)))
    (h₂ : (r.log.map Label.drawEvent)[d₂]? = some (some (.returned rec₂)))
    (hlane : rec₁.call.lane = rec₂.call.lane) (hpar : rec₁.call.parent = rec₂.call.parent) :
    ∃ L₁ L₂ : Nat, L₁ < L₂ ∧ (r.log.map Label.drawEvent)[L₁]? = some (some (DrawEvent.linearize rec₁)) ∧
      (r.log.map Label.drawEvent)[L₂]? = some (some (DrawEvent.linearize rec₂)) := by
  have hd₁ : d₁ < r.log.length := by omega
  obtain ⟨L₁, hL₁lt, hL₁⟩ := r.drawReplay.returned_has_linearization h₁
  obtain ⟨b₁, hb₁, hlb₁⟩ := r.returnedDraw_begun hd₁ h₁
  obtain ⟨b₂, hb₂, hlb₂⟩ := r.returnedDraw_begun hd₂ h₂
  have hb₁l : b₁ < r.log.length := by omega
  have hb₂l : b₂ < r.log.length := by omega
  rw [List.getElem?_eq_getElem hb₁l] at hlb₁
  rw [List.getElem?_eq_getElem hb₂l] at hlb₂
  have hlb₁' := Option.some.inj hlb₁
  have hlb₂' := Option.some.inj hlb₂
  rw [hlane, hpar] at hlb₁'
  have htk : rec₁.call.ticket ≠ rec₂.call.ticket := r.drawReturn_unique (Nat.ne_of_lt h12) h₁ h₂
  have block : ∀ {dA bA x : Nat} {recA : DrawRecord r.p}, recA.call.lane = rec₂.call.lane →
      recA.call.parent = rec₂.call.parent →
      (r.log.map Label.drawEvent)[dA]? = some (some (.returned recA)) → (hbA : bA < r.log.length) →
      r.log[bA] = ⟨⟨rec₂.call.lane, rec₂.call.parent⟩, .beginSite recA.call.ticket DrawSite recA.call.arg⟩ →
      bA < x → x ≤ dA → (hx : x < r.log.length) →
      ∀ t k a, r.log[x] ≠ ⟨⟨rec₂.call.lane, rec₂.call.parent⟩, .beginSite t k a⟩ := by
    intro dA bA x recA hl hp hA hbA hlbA hbx hxd hx t k a hlx
    have noret := r.noOtherReturn hA
    rw [hl, hp] at noret
    obtain ⟨f, rest, htop⟩ := r.drawLeaf_top hbA hlbA x hbx (Nat.le_of_lt hx)
      (fun y h1 h2 hy v => noret y (by omega) hy v)
    have step := r.stepAct x hx
    rw [hlx] at step
    exact ActivationStep.no_begin_under_drawLeaf step htop rfl t k a rfl
  have hb₂d₁ : d₁ < b₂ := by
    by_contra hnot
    rcases Nat.lt_or_ge b₂ b₁ with hlt | hge
    · exact block rfl rfl h₂ hb₂l hlb₂' hlt (by omega) hb₁l _ _ _ hlb₁'
    · rcases Nat.lt_or_eq_of_le hge with hlt' | heq
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hlt'' | heq'
        · exact block hlane hpar h₁ hb₁l (by rw [hlb₁']) hlt' (Nat.le_of_lt hlt'') hb₂l _ _ _ hlb₂'
        · subst heq'
          rw [List.getElem?_map, List.getElem?_eq_getElem hd₁, hlb₂'] at h₁
          simp [Label.drawEvent] at h₁
      · subst heq
        rw [hlb₁'] at hlb₂'
        simp only [Label.mk.injEq, Observation.beginSite.injEq] at hlb₂'
        exact htk hlb₂'.2.1
  obtain ⟨L₂, hL₂b, -, hL₂⟩ := r.linearize_between hhist hb₂ hd₂ (by rw [List.getElem?_eq_getElem hb₂l, hlb₂']) h₂ rfl
  exact ⟨L₁, L₂, by omega, hL₁, hL₂⟩

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Every frame with a parent on a run's stacks was pushed by a `beginSite` of that parent at an earlier position. -/
theorem Run.siteFrame_begun (r : Run b H) : ∀ x, x ≤ r.log.length → ∀ lane (sv : Saved r.code r.p),
    sv ∈ (r.states x).activations.stack lane → ∀ par, sv.parent = some par →
      ∃ b' < x,
        (∃ k a, sv.entry = .site k a ∧ r.log[b']? = some ⟨par, .beginSite sv.activation.ticket k a⟩) ∨
        (∃ path, sv.entry = .stagedDrop path ∧ r.log[b']? = some ⟨par, .beginStagedDrop sv.activation.ticket path⟩) :=
  siteFrame_begun_of_steps r.start.act (fun i hi => (r.step i hi).stack)

/-- Two draws returned to one activation: the one returned first was linearized first. -/
theorem Run.ownerDraws_ordered (hH : WellBehavedHost H) (r : Run b H) {d₁ d₂ : Nat} (h12 : d₁ < d₂)
    (hd₂ : d₂ < r.log.length) {rec₁ rec₂ : DrawRecord r.p}
    (h₁ : (r.log.map Label.drawEvent)[d₁]? = some (some (.returned rec₁)))
    (h₂ : (r.log.map Label.drawEvent)[d₂]? = some (some (.returned rec₂)))
    (hlane : rec₁.call.lane = rec₂.call.lane) (hpar : rec₁.call.parent = rec₂.call.parent) :
    ∃ L₁ L₂ : Nat, L₁ < L₂ ∧ (r.log.map Label.drawEvent)[L₁]? = some (some (DrawEvent.linearize rec₁)) ∧
      (r.log.map Label.drawEvent)[L₂]? = some (some (DrawEvent.linearize rec₂)) :=
  (r.toDrawTrace hH).ownerDraws_ordered r.history h12 hd₂ h₁ h₂ hlane hpar

/-- The draw one label contributes to a call's draws. -/
def callDrawOf {A : ABI} {p : Nat} (owner : Activation p) (iid : InputId) (l : Label A p) :
    Option (InputId × U64) :=
  match l.drawEvent with
  | some (.returned rec) =>
      if rec.call.lane = owner.lane then rec.answer.map fun o => (iid, (⟨o.toBitVec⟩ : U64)) else none
  | _ => none

theorem callDrawOf_some {A : ABI} {p : Nat} {owner : Activation p} {iid : InputId} {l : Label A p}
    {x : InputId × U64} (h : callDrawOf owner iid l = some x) :
    ∃ rec o, l.drawEvent = some (.returned rec) ∧ rec.call.lane = owner.lane ∧ rec.answer = some o ∧
      x = (iid, ⟨o.toBitVec⟩) := by
  unfold callDrawOf at h
  split at h
  · rename_i rec hev
    split at h
    · rename_i hlane
      cases ho : rec.answer with
      | none => rw [ho] at h; cases h
      | some o =>
        rw [ho] at h
        exact ⟨rec, o, hev, hlane, ho, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- A returned call's draws, as the filtered labels of its span. -/
theorem Run.callDraws_eq (r : Run b H) {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) {iid : InputId} (hti : Leap.Statement.Call.targetInput c = some iid) :
    r.callDraws j = ((r.log.take j).drop (r.enterPos j + 1)).filterMap (callDrawOf owner iid) := by
  unfold Run.callDraws
  rw [List.getElem?_eq_getElem hj, hl]
  simp only [hti]
  congr 1
  funext l
  unfold callDrawOf
  cases hd : l.drawEvent with
  | none => rfl
  | some e => cases e <;> rfl

/-- A label of a returned call's span, by its position in the log. -/
theorem Run.span_getElem (r : Run b H) {j e i : Nat} (hj : j ≤ r.log.length)
    (hi : i < ((r.log.take j).drop (e + 1)).length) :
    ((r.log.take j).drop (e + 1))[i] = r.log[e + 1 + i]'(by simp at hi; omega) ∧ e + 1 + i < j := by
  simp only [List.length_drop, List.length_take] at hi
  refine ⟨?_, by omega⟩
  simp [List.getElem_drop, List.getElem_take]

/-- A draw of a returned call's draws, below a bound on the span: its position and its record. -/
theorem Run.callDraw_at (r : Run b H) {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {iid : InputId}
    {i : Nat} (hi : i < ((r.log.take j).drop (r.enterPos j + 1)).length)
    {x : InputId × U64} (hx : callDrawOf owner iid ((r.log.take j).drop (r.enterPos j + 1))[i] = some x) :
    ∃ rec o, r.enterPos j < r.enterPos j + 1 + i ∧ r.enterPos j + 1 + i < j ∧
      (r.log.map Label.drawEvent)[r.enterPos j + 1 + i]? = some (some (.returned rec)) ∧
      rec.call.lane = owner.lane ∧ rec.answer = some o ∧ x = (iid, ⟨o.toBitVec⟩) := by
  obtain ⟨heq, hlt⟩ := r.span_getElem (Nat.le_of_lt hj) hi
  rw [heq] at hx
  obtain ⟨rec, o, hev, hlane, ho, rfl⟩ := callDrawOf_some hx
  refine ⟨rec, o, by omega, hlt, ?_, hlane, ho, rfl⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, hev]

/-- The fine `next_checkpoint`: one counter update, whose reply the coarse value is the drawn owner of. -/
theorem nextCheckpoint_fine {a : PureSite.Arg .nextCheckpoint} {q mid : Cursor Generated.signature}
    {v : PureSite.Reply .nextCheckpoint}
    (h : (Twin.fineOp .nextCheckpoint a).eval (Twin.fineOp .nextCheckpoint a).entry q = ok (v, mid)) :
    ∃ ans t, q = ⟨.atomicUpdate, (a, .Relaxed, .Relaxed, ()), ans, t⟩ :: mid ∧
      v = (replyDraw ans).map (fun o => (⟨o.toBitVec⟩ : U64)) := by
  obtain ⟨x, q1, hr, hl⟩ := FinePages.gbind_ok h
  obtain ⟨t, rfl⟩ := gread_ok hr
  obtain ⟨hv, rfl⟩ := FinePages.glift_ok hl
  refine ⟨x, t, rfl, ?_⟩
  cases x <;> simp_all [core.result.Result.ok, core.option.Option.map, replyDraw,
    parse.transaction.next_checkpoint.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
  all_goals (obtain rfl := Result.ok_injective hv)
  all_goals rfl

/-! ### Splitting `filterMap` and leave-position helpers -/

theorem filterMap_split.{u, v} {α : Type u} {β : Type v} (f : α → Option β) :
    ∀ (xs : List α) (ys₁ : List β) (y : β) (ys₂ : List β),
      xs.filterMap f = ys₁ ++ y :: ys₂ →
      ∃ xs₁ a xs₂, xs = xs₁ ++ a :: xs₂ ∧ xs₁.filterMap f = ys₁ ∧ f a = some y ∧ xs₂.filterMap f = ys₂
  | [], ys₁, y, ys₂, h => by
    cases ys₁ <;> simp at h
  | x :: xs, ys₁, y, ys₂, h => by
    simp only [List.filterMap_cons] at h
    cases hfx : f x with
    | none =>
      rw [hfx] at h
      obtain ⟨xs₁, a, xs₂, rfl, h1, h2, h3⟩ := filterMap_split f xs ys₁ y ys₂ h
      exact ⟨x :: xs₁, a, xs₂, rfl, by simp [hfx, h1], h2, h3⟩
    | some z =>
      rw [hfx] at h
      cases ys₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], x, xs, rfl, rfl, hfx, rfl⟩
      | cons w ws =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, htail⟩ := h
        obtain ⟨xs₁, a, xs₂, rfl, h1, h2, h3⟩ := filterMap_split f xs ws y ys₂ htail
        exact ⟨x :: xs₁, a, xs₂, rfl, by simp [hfx, h1], h2, h3⟩

theorem Run.leavePos_eq_getElem (r : Run b H) {k : Nat} (hk : k < r.transcript.length) :
    r.leavePos k = r.leaves[k]'(r.transcript_length ▸ hk) := by
  rw [Run.leavePos_eq, List.getD_eq_getElem]

theorem Run.leavePos_lt (r : Run b H) {k : Nat} (hk : k < r.transcript.length) :
    r.leavePos k < r.log.length := by
  rw [r.leavePos_eq_getElem hk]
  exact (r.mem_leaves.mp (List.getElem_mem (r.transcript_length ▸ hk))).1

theorem Run.leavePos_lt_of_lt (r : Run b H) {k' k : Nat} (hlt : k' < k) (hk : k < r.transcript.length) :
    r.leavePos k' < r.leavePos k := by
  rw [r.leavePos_eq_getElem (by omega), r.leavePos_eq_getElem hk]
  exact List.pairwise_iff_getElem.mp r.leaves_sorted k' k (by rw [← r.transcript_length]; omega)
    (r.transcript_length ▸ hk) hlt

theorem Run.leavePos_isLeave (r : Run b H) {k : Nat} (hk : k < r.transcript.length) :
    ∃ (owner : Activation r.p) (c : Call) (a : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c a ret),
      r.log[r.leavePos k]'(r.leavePos_lt hk) = ⟨owner, .leaveABI c a ret out⟩ := by
  have hmem := (r.mem_leaves.mp (List.getElem_mem (r.transcript_length ▸ hk))).2
  rw [← r.leavePos_eq_getElem hk, List.getElem?_eq_getElem (r.leavePos_lt hk)] at hmem
  generalize hlv : r.log[r.leavePos k]'(r.leavePos_lt hk) = l at hmem
  obtain ⟨owner, obs⟩ := l
  cases obs <;> simp [isLeave] at hmem
  exact ⟨owner, _, _, _, _, rfl⟩

theorem Run.mem_drawsBefore (r : Run b H) {k : Nat} {p : InputId × U64} :
    p ∈ r.drawsBefore k ↔ ∃ k' < k, p ∈ r.callDraws (r.leavePos k') := by
  induction k with
  | zero => simp [Run.drawsBefore]
  | succ k ih =>
    simp only [Run.drawsBefore, List.mem_append, List.mem_reverse, ih]
    constructor
    · rintro (h | ⟨k', hk', h⟩)
      · exact ⟨k, Nat.lt_succ_self k, h⟩
      · exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · rintro ⟨k', hk', h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
      · exact .inr ⟨k', hlt, h⟩
      · exact .inl h

/-- Splitting `r.log` at a returned call's enter and leave positions. -/
theorem Run.log_split_call (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    r.log = r.log.take (r.enterPos j) ++ ⟨owner, .enterABI c a⟩ ::
      (((r.log.take j).drop (r.enterPos j + 1)) ++ ⟨owner, .leaveABI c a ret out⟩ :: r.log.drop (j + 1)) := by
  obtain ⟨hej, hen, -⟩ := r.enterPos_matches hc hj hl
  have he : r.enterPos j < r.log.length := by omega
  have hle : r.log[r.enterPos j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  have h1 : r.log = r.log.take j ++ ⟨owner, .leaveABI c a ret out⟩ :: r.log.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j r.log]
    rw [List.drop_eq_getElem_cons hj, hl]
  have h2 : r.log.take j = r.log.take (r.enterPos j) ++ ⟨owner, .enterABI c a⟩ ::
      (r.log.take j).drop (r.enterPos j + 1) := by
    conv_lhs => rw [← List.take_append_drop (r.enterPos j) (r.log.take j)]
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hej)]
    have hlt : r.enterPos j < (r.log.take j).length := by simp; omega
    rw [List.drop_eq_getElem_cons hlt]
    simp [List.getElem_take, hle]
  conv_lhs => rw [h1, h2, List.append_assoc, List.cons_append]

/-- While a public call is open on a lane, no other public call enters on that lane (`Borrowing`). -/
theorem Run.no_enter_same_lane (r : Run b H) (hc : r.WellBehavedCaller)
    {owner : Activation r.p} {prior inner later : List (Label sessionABI r.p)}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    (hlog : r.log = prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    {l : Label sessionABI r.p} {c' : Call} {args' : SessionArgs c'} (hl : l ∈ inner)
    (hobs : l.observation = .enterABI c' args') (hlane : l.activation.lane = owner.lane) : False := by
  obtain ⟨hdisj, hbr⟩ := wellBehavedCaller_session hc
  have hno := inner_no_owner_abi hbr r.activations hlog
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hl
  have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
    fun l' hl' => hno l' (List.mem_append_left _ hl')
  have hOwnerIn : (owner, receiverAccess c) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
      (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
    rw [OpenPublic_append]
    exact openPublic_mem_preserved openPublic_mem_of_enter hxsNo
  have hPref : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: r.log := by
    rw [hlog]
    exact ⟨ys ++ ⟨owner, .leaveABI c args ret out⟩ :: later, by simp [List.append_assoc]⟩
  have hd := (hdisj.1 _ l hPref c' args' hobs).1 owner.ticket (receiverAccess c)
  rw [hlane] at hd
  exact hd hOwnerIn

/-- Two returned calls on the same lane have disjoint spans: the earlier-returning call leaves before the later one
enters. -/
theorem Run.sameLane_disjoint (r : Run b H) (hc : r.WellBehavedCaller) {j' j : Nat}
    (hjj : j' < j) (hj : j < r.log.length)
    {owner' owner : Activation r.p} {c' c : Call} {a' : SessionArgs c'} {a : SessionArgs c}
    {ret' : CallReturn c'} {ret : CallReturn c} {out' : SessionWriteback c' a' ret'} {out : SessionWriteback c a ret}
    (hl' : r.log[j'] = ⟨owner', .leaveABI c' a' ret' out'⟩)
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hlane : owner'.lane = owner.lane) : j' < r.enterPos j := by
  have hj' : j' < r.log.length := by omega
  obtain ⟨he'j', hen', hbet'⟩ := r.enterPos_matches hc hj' hl'
  obtain ⟨hej, hen, hbet⟩ := r.enterPos_matches hc hj hl
  by_contra hnot
  have hge : r.enterPos j ≤ j' := Nat.le_of_not_lt hnot
  rcases Nat.lt_or_eq_of_le hge with hlt_ej' | heq_ej'
  · rcases Nat.lt_trichotomy (r.enterPos j') (r.enterPos j) with hlt | heq | hgt
    · -- `enterPos j' < enterPos j < j'`: `owner` enters while `owner'` is open on the same lane
      have hsplit := r.log_split_call hc hj' hl'
      have hmem : ⟨owner, .enterABI c a⟩ ∈ (r.log.take j').drop (r.enterPos j' + 1) := by
        have hidx : r.enterPos j - (r.enterPos j' + 1) < ((r.log.take j').drop (r.enterPos j' + 1)).length := by
          simp; omega
        have := List.getElem_mem hidx
        rw [List.getElem_drop, List.getElem_take] at this
        have hget : r.log[r.enterPos j]'(by omega) = ⟨owner, .enterABI c a⟩ := by
          rw [List.getElem?_eq_getElem (by omega)] at hen; exact Option.some.inj hen
        simpa [show r.enterPos j' + 1 + (r.enterPos j - (r.enterPos j' + 1)) = r.enterPos j by omega, hget] using this
      exact r.no_enter_same_lane hc hsplit hmem rfl hlane.symm
    · -- `enterPos j' = enterPos j`: same enter label, so `owner' = owner` and `j'` is a leave inside `(enterPos j, j)`
      rw [heq] at hen'
      rw [hen] at hen'
      have hact : owner' = owner := congrArg Label.activation (Option.some.inj hen').symm
      have habi := hbet j' hlt_ej' hjj _ (by rw [List.getElem?_eq_getElem hj', hl']) hact
      simp [Label.isABI] at habi
    · -- `enterPos j < enterPos j' < j' < j`: `owner'` enters while `owner` is open on the same lane
      have hsplit := r.log_split_call hc hj hl
      have hmem : ⟨owner', .enterABI c' a'⟩ ∈ (r.log.take j).drop (r.enterPos j + 1) := by
        have hidx : r.enterPos j' - (r.enterPos j + 1) < ((r.log.take j).drop (r.enterPos j + 1)).length := by
          simp; omega
        have := List.getElem_mem hidx
        rw [List.getElem_drop, List.getElem_take] at this
        have hget : r.log[r.enterPos j']'(by omega) = ⟨owner', .enterABI c' a'⟩ := by
          rw [List.getElem?_eq_getElem (by omega)] at hen'; exact Option.some.inj hen'
        simpa [show r.enterPos j + 1 + (r.enterPos j' - (r.enterPos j + 1)) = r.enterPos j' by omega, hget] using this
      exact r.no_enter_same_lane hc hsplit hmem rfl hlane
  · -- `enterPos j = j'`: enter label equals leave label
    rw [heq_ej', List.getElem?_eq_getElem hj', hl'] at hen
    simp at hen

/-- Two returned calls holding the same input exclusively: the earlier-returning call entered earlier. -/
theorem Run.exclusive_enter_lt (r : Run b H) (hc : r.WellBehavedCaller) {j' j : Nat}
    (hjj : j' < j) (hj : j < r.log.length)
    {owner' owner : Activation r.p} {c' c : Call} {a' : SessionArgs c'} {a : SessionArgs c}
    {ret' : CallReturn c'} {ret : CallReturn c} {out' : SessionWriteback c' a' ret'} {out : SessionWriteback c a ret}
    {iid : InputId}
    (hl' : r.log[j'] = ⟨owner', .leaveABI c' a' ret' out'⟩)
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hacc' : receiverAccess c' = .exclusive iid) (hacc : receiverAccess c = .exclusive iid) :
    r.enterPos j' < r.enterPos j := by
  have hj' : j' < r.log.length := by omega
  obtain ⟨he'j', hen', -⟩ := r.enterPos_matches hc hj' hl'
  obtain ⟨hej, hen, hbet⟩ := r.enterPos_matches hc hj hl
  by_contra hnot
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hlt | heq
  · have hsplit := r.log_split_call hc hj hl
    have hmem : ⟨owner', .enterABI c' a'⟩ ∈ (r.log.take j).drop (r.enterPos j + 1) := by
      have hidx : r.enterPos j' - (r.enterPos j + 1) < ((r.log.take j).drop (r.enterPos j + 1)).length := by
        simp; omega
      have := List.getElem_mem hidx
      rw [List.getElem_drop, List.getElem_take] at this
      have hget : r.log[r.enterPos j']'(by omega) = ⟨owner', .enterABI c' a'⟩ := by
        rw [List.getElem?_eq_getElem (by omega)] at hen'; exact Option.some.inj hen'
      simpa [show r.enterPos j + 1 + (r.enterPos j' - (r.enterPos j + 1)) = r.enterPos j' by omega, hget] using this
    exact r.no_enter_while_exclusive hc hsplit hacc hmem rfl (.inl hacc')
  · rw [← heq] at hen'
    rw [hen] at hen'
    have hact : owner' = owner := congrArg Label.activation (Option.some.inj hen').symm
    have habi := hbet j' (by omega) hjj _ (by rw [List.getElem?_eq_getElem hj', hl']) hact
    simp [Label.isABI] at habi

/-- A returned call whose `receiverAccess` is `.exclusive iid` has `targetInput = some iid`. -/
theorem targetInput_of_receiverAccess_exclusive {c : Call} {iid : InputId}
    (h : receiverAccess c = .exclusive iid) : Leap.Statement.Call.targetInput c = some iid := by
  cases c <;> simp [receiverAccess, Leap.Statement.Call.targetInput] at h ⊢ <;> exact h

/-- Every returned draw on a returned call's lane within its span has that call's ticket as parent, and that call
holds its target input exclusively. -/
def Run.DrawsByCaller (r : Run b H) : Prop :=
  ∀ {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret},
    r.log[j] = ⟨owner, .leaveABI c a ret out⟩ →
    ∀ {d : Nat} {rec : DrawRecord r.p},
      r.enterPos j < d → d < j →
      (r.log.map Label.drawEvent)[d]? = some (some (.returned rec)) →
      rec.call.lane = owner.lane →
      rec.call.parent = owner.ticket ∧ ∃ iid, receiverAccess c = .exclusive iid

private theorem drawEvent_returned_label {p : Nat} {l : Label sessionABI p} {rec : DrawRecord p}
    (h : l.drawEvent = some (.returned rec)) :
    ∃ v : Generated.Reply .atomicUpdate,
      l = ⟨⟨rec.call.lane, rec.call.parent⟩, .returnSite ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩⟩ := by
  obtain ⟨⟨lane, parent⟩, obs⟩ := l
  cases obs <;> simp [Label.drawEvent] at h
  case returnSite rep =>
    obtain ⟨site, arg, val, tk⟩ := rep
    cases site <;> simp at h
    case atomicUpdate =>
      cases h
      exact ⟨val, rfl⟩

private theorem readsWithin_of_eq_entry_draw {A : ABI} {e : Entry A} {c₁ c₂ : EntryCode e}
    {P : Generated.Site → Prop} {evs : List BindEvent} {g : CursorState c₁.body.Frame}
    (heq : c₁ = c₂) (hpref : BodyPrefix c₁.body (.running c₁.body.entry) evs g)
    (hreads : c₂.body.ReadsWithin P) {rep : ReplyAt Generated.signature} (hmem : .leave rep ∈ evs) :
    P rep.site := by
  subst heq
  exact (hreads.prefix hpref).2 rep hmem

/-- Unconditional draw attribution for a well-behaved caller: every returned draw on a returned call's lane within
its span has that call's ticket as parent and that call holds its target input exclusively. -/
theorem Run.drawsByCaller (r : Run b H) (hc : r.WellBehavedCaller) : r.DrawsByCaller := by
  intro j hj owner c a ret out hl d rec hed hdj hd_ret hlane
  have hd : d < r.log.length := by omega
  rw [List.getElem?_map, List.getElem?_eq_getElem hd, Option.map_some] at hd_ret
  obtain ⟨v, hld⟩ := drawEvent_returned_label (Option.some.inj hd_ret)
  obtain ⟨ancestor, e, f, g, u, drops, hleaf, hmem, hpref⟩ := r.returnSite_prefix hd hld
  have hleave_mem : .leave ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩ ∈
      e.events ⟨rec.call.lane, rec.call.parent⟩ (r.log.take d) ++
        [.leave ⟨.atomicUpdate, rec.call.arg, v, rec.call.ticket.serial⟩] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨sites, f0, u0, drops0, hstack, hsites⟩ := r.stack_abi_span hc hj hl d hed (Nat.le_of_lt hdj)
  rw [hlane, hstack] at hmem
  rcases List.mem_append.mp hmem with hsite_mem | hbot_mem
  · rcases hsites _ hsite_mem with ⟨k', arg', he_eq⟩ | ⟨path, he_eq⟩
    · subst he_eq
      have hne : k' ≠ .atomicUpdate := by
        intro hk
        subst hk
        simp [Entry.resourceLeaf, isResourceSite] at hleaf
      exact absurd rfl (readsWithin_of_eq_entry_draw (r.pinned.site k' arg') hpref
        (siteEntry_noAtomicUpdate k' arg' hne) hleave_mem)
    · subst he_eq
      exact absurd rfl (readsWithin_of_eq_entry_draw (r.pinned.stagedDrop path) hpref
        (stagedDropEntry_noAtomicUpdate path) hleave_mem)
  · have hfr := List.mem_singleton.mp hbot_mem
    have hact_eq : (⟨owner.lane, rec.call.parent⟩ : Activation r.p) = owner := congrArg Saved.activation hfr
    have hpar : rec.call.parent = owner.ticket := congrArg Activation.ticket hact_eq
    have he_eq : e = .abi c a := congrArg Saved.entry hfr
    subst he_eq
    refine ⟨hpar, ?_⟩
    by_contra hno
    have hno' : ∀ iid, receiverAccess c ≠ .exclusive iid := fun iid h => hno ⟨iid, h⟩
    exact absurd rfl (readsWithin_of_eq_entry_draw (r.pinned.abi c a) hpref
      (sessionEntry_noAtomicUpdate_of_nonExclusive c a hno') hleave_mem)

/-- Every draw of the `k`-th returned call is fresh against the call's earlier draws and the draws of all
earlier-returning calls (`FreshDraw`, F1). -/
theorem Run.callDraws_fresh (hH : WellBehavedHost H) (r : Run b H) (hc : r.WellBehavedCaller)
    {k : Nat} (hk : k < r.transcript.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[r.leavePos k]'(r.leavePos_lt hk) = ⟨owner, .leaveABI c a ret out⟩)
    {iid : InputId} (hti : Leap.Statement.Call.targetInput c = some iid)
    {m : Nat} {o : U64} (hm : (r.callDraws (r.leavePos k))[m]? = some (iid, o)) :
    FreshDraw (((r.callDraws (r.leavePos k)).take m).reverse ++ r.drawsBefore k) iid o := by
  have hdbc : r.DrawsByCaller := r.drawsByCaller hc
  set j := r.leavePos k
  have hj : j < r.log.length := r.leavePos_lt hk
  have hcd := r.callDraws_eq hj hl hti
  have hmlen : m < (r.callDraws j).length := by
    by_contra hnot
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hm
    cases hm
  have hsplit_cd : r.callDraws j = (r.callDraws j).take m ++ (iid, o) :: (r.callDraws j).drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m (r.callDraws j)]
    rw [List.drop_eq_getElem_cons hmlen]
    have hget : (r.callDraws j)[m] = (iid, o) := by
      rw [List.getElem?_eq_getElem hmlen] at hm; exact Option.some.inj hm
    rw [hget]
  rw [hcd] at hsplit_cd
  obtain ⟨xs₁, lab, xs₂, hspan, has, hlab, -⟩ :=
    filterMap_split (callDrawOf owner iid) _ _ _ _ hsplit_cd
  have hlen_as : xs₁.length < ((r.log.take j).drop (r.enterPos j + 1)).length := by
    rw [hspan]; simp
  have hlab_at : ((r.log.take j).drop (r.enterPos j + 1))[xs₁.length] = lab := by
    simp [hspan]
  rw [← hlab_at] at hlab
  obtain ⟨rec, o', hed, hdj, hd_ret, hlane, ho', hpair⟩ := r.callDraw_at hj hlen_as hlab
  obtain ⟨-, rfl⟩ := Prod.mk.inj hpair
  set d := r.enterPos j + 1 + xs₁.length
  obtain ⟨hpar, iid', hacc'⟩ := hdbc hj hl hed hdj hd_ret hlane
  have hiid_eq : iid' = iid := by
    have := targetInput_of_receiverAccess_exclusive hacc'
    rw [hti] at this
    exact (Option.some.inj this).symm
  subst hiid_eq
  refine ⟨?_, ?_, ?_⟩
  · -- (1) positive
    simpa [UScalar.val] using r.returned_owner_pos hH hd_ret ho'
  · -- (2) distinct
    intro p hp
    simp only [List.mem_append, List.mem_reverse] at hp
    rcases hp with hpre | hbef
    · rw [hcd, ← has] at hpre
      obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hpre
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
      have hi'_span : i' < ((r.log.take j).drop (r.enterPos j + 1)).length := by
        rw [hspan]; simp; omega
      have hlab'_at : ((r.log.take j).drop (r.enterPos j + 1))[i'] = xs₁[i'] := by
        simp [hspan, hi']
      rw [← hlab'_at] at hcd'
      obtain ⟨rec', o'', -, -, hd'_ret, -, ho'', rfl⟩ := r.callDraw_at hj hi'_span hcd'
      have hne := r.returned_owners_ne hH (show r.enterPos j + 1 + i' ≠ d by omega) hd'_ret hd_ret ho'' ho'
      intro heq
      apply hne
      cases o''; cases o'; cases heq; rfl
    · obtain ⟨k', hk', hp'⟩ := r.mem_drawsBefore.mp hbef
      have hk'_tr : k' < r.transcript.length := by omega
      set j' := r.leavePos k'
      have hj' : j' < r.log.length := r.leavePos_lt hk'_tr
      have hjj : j' < j := r.leavePos_lt_of_lt hk' hk
      obtain ⟨owner', c', a', ret', out', hl'⟩ := r.leavePos_isLeave hk'_tr
      cases hti' : Leap.Statement.Call.targetInput c' with
      | none =>
        unfold Run.callDraws at hp'
        rw [List.getElem?_eq_getElem hj', hl'] at hp'
        simp [hti'] at hp'
      | some iid₁ =>
        rw [r.callDraws_eq hj' hl' hti'] at hp'
        obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hp'
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
        obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := r.callDraw_at hj' hi' hcd'
        have hdne : r.enterPos j' + 1 + i' ≠ d := by
          intro hsame
          have hre : rec' = rec := by
            rw [hsame] at hd'_ret
            exact DrawEvent.returned.inj (Option.some.inj (Option.some.inj (hd'_ret.symm.trans hd_ret)))
          have hlane_eq : owner'.lane = owner.lane := by
            rw [← hlane', hre, hlane]
          have hdisj := r.sameLane_disjoint hc hjj hj hl' hl hlane_eq
          omega
        have hne := r.returned_owners_ne hH hdne hd'_ret hd_ret ho'' ho'
        intro heq
        apply hne
        cases o''; cases o'; cases heq; rfl
  · -- (3) same input: strictly increasing
    intro p hp hp1
    simp only [List.mem_append, List.mem_reverse] at hp
    rcases hp with hpre | hbef
    · rw [hcd, ← has] at hpre
      obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hpre
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
      have hi'_span : i' < ((r.log.take j).drop (r.enterPos j + 1)).length := by
        rw [hspan]; simp; omega
      have hlab'_at : ((r.log.take j).drop (r.enterPos j + 1))[i'] = xs₁[i'] := by
        simp [hspan, hi']
      rw [← hlab'_at] at hcd'
      obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := r.callDraw_at hj hi'_span hcd'
      obtain ⟨hpar', -⟩ := hdbc hj hl he'd' hd'j' hd'_ret hlane'
      obtain ⟨L₁, L₂, hL12, hL₁, hL₂⟩ :=
        r.ownerDraws_ordered hH (show r.enterPos j + 1 + i' < d by omega) (by omega) hd'_ret hd_ret
          (hlane'.trans hlane.symm) (hpar'.trans hpar.symm)
      have hlt := (r.drawReplay hH).linearize_owner_lt hL12 hL₁ hL₂ ho'' ho'
      exact hlt
    · obtain ⟨k', hk', hp'⟩ := r.mem_drawsBefore.mp hbef
      have hk'_tr : k' < r.transcript.length := by omega
      set j' := r.leavePos k'
      have hj' : j' < r.log.length := r.leavePos_lt hk'_tr
      have hjj : j' < j := r.leavePos_lt_of_lt hk' hk
      obtain ⟨owner', c', a', ret', out', hl'⟩ := r.leavePos_isLeave hk'_tr
      cases hti' : Leap.Statement.Call.targetInput c' with
      | none =>
        unfold Run.callDraws at hp'
        rw [List.getElem?_eq_getElem hj', hl'] at hp'
        simp [hti'] at hp'
      | some iid₁ =>
        rw [r.callDraws_eq hj' hl' hti'] at hp'
        obtain ⟨lab', hmem', hcd'⟩ := List.mem_filterMap.mp hp'
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hmem'
        obtain ⟨rec', o'', he'd', hd'j', hd'_ret, hlane', ho'', rfl⟩ := r.callDraw_at hj' hi' hcd'
        simp only at hp1
        subst hp1
        obtain ⟨-, iid₂, hacc₁⟩ := hdbc hj' hl' he'd' hd'j' hd'_ret hlane'
        have hiid2 : iid₂ = iid₁ := by
          have := targetInput_of_receiverAccess_exclusive hacc₁
          rw [hti'] at this
          exact (Option.some.inj this).symm
        subst hiid2
        have he_lt := r.exclusive_enter_lt hc hjj hj hl' hl hacc₁ hacc'
        obtain ⟨-, hen, -⟩ := r.enterPos_matches hc hj hl
        obtain ⟨he'j', -, -⟩ := r.enterPos_matches hc hj' hl'
        obtain ⟨L₂, -, hL₂⟩ := (r.drawReplay hH).returned_has_linearization hd_ret
        have hsplit' := r.log_split_call hc hj' hl'
        have hlen_prior : (r.log.take (r.enterPos j')).length = r.enterPos j' := by simp; omega
        have hlen_inner : ((r.log.take j').drop (r.enterPos j' + 1)).length = j' - (r.enterPos j' + 1) := by
          simp; omega
        have hlt := r.sameInput_owner_lt hH hc hsplit' hacc₁ hen hacc' (by omega) hd'_ret (by omega) hL₂ hpar ho'' ho'
        exact hlt

/-! ### Linking a returned call's fine cursor to `callDraws` and threading `SimpleReplies` -/

/-- The successful checkpoint draws contained in a fine reply cursor, paired with `iid`. -/
def fineDraws (iid : InputId) (q : Cursor Generated.signature) : Draws :=
  q.filterMap fun x =>
    match x with
    | ⟨.atomicUpdate, _, ans, _⟩ => (replyDraw ans).map fun o => (iid, (⟨o.toBitVec⟩ : U64))
    | _ => none

/-- An `enterABI` step takes the next fresh ticket. -/
theorem ActivationStep.enter_fresh {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {c : A.Call} {a : A.Args c}
    (step : ActivationStep s ⟨owner, .enterABI c a⟩ t) : owner.ticket.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.enter c a)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | enter fresh => exact fresh

/-- A `returnSite` label requires its activation's ticket to be strictly below `nextTicket`. -/
theorem Run.returnSite_ticket_lt (r : Run b H) {p : Nat} (hp : p < r.log.length)
    {owner : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[p] = ⟨owner, .returnSite rep⟩) :
    owner.ticket.serial < (r.states p).activations.nextTicket := by
  have prev := r.history p (Nat.le_of_lt hp)
  have one := (r.step p hp).stack.current
  rw [hl] at one
  change BracketStep r.code owner _ _ (some (.returnSite rep)) _ _ at one
  generalize hn : (r.states p).activations.nextTicket = n at one
  generalize (r.states (p + 1)).activations.nextTicket = n' at one
  generalize hold : (r.states p).activations.stack owner.lane = old at one
  generalize (r.states (p + 1)).activations.stack owner.lane = new at one
  have hframes := prev.frames owner.lane
  rw [hold, hn] at hframes
  cases one with
  | returnSite _ _ _ _ =>
    cases hframes with
    | cons _ issued1 _ rest =>
      cases rest with
      | cons _ issued2 _ _ => exact Nat.lt_trans issued2 issued1
  | returnCatchErr _ _ =>
    cases hframes with
    | cons _ issued1 _ rest =>
      cases rest with
      | cons _ issued2 _ _ => exact Nat.lt_trans issued2 issued1
  | returnOnceLockGetOrInit _ _ =>
    cases hframes with
    | cons _ issued1 _ rest =>
      cases rest with
      | cons _ issued2 _ _ => exact Nat.lt_trans issued2 issued1

/-- An activation has no `returnSite` labels at or before its `enterABI`, so its fine cursor before a leave equals
its cursor over its `(enterPos j, j)` span. -/
theorem Run.cursorFor_eq_span (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    cursorFor owner (r.log.take j) = cursorFor owner ((r.log.take j).drop (r.enterPos j + 1)) := by
  obtain ⟨hej, hen, -⟩ := r.enterPos_matches hc hj hl
  have he : r.enterPos j < r.log.length := by omega
  have hle : r.log[r.enterPos j] = ⟨owner, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem he] at hen; exact Option.some.inj hen
  have hfresh : owner.ticket.serial = (r.states (r.enterPos j)).activations.nextTicket := by
    have hs := (r.step (r.enterPos j) he).stack
    rw [hle] at hs
    exact ActivationStep.enter_fresh hs
  conv_lhs => rw [← List.take_append_drop (r.enterPos j + 1) (r.log.take j)]
  rw [cursorFor, List.filterMap_append]
  have hnil : ((r.log.take j).take (r.enterPos j + 1)).filterMap (directReply owner) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro l hlmem
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hlmem
    simp only [List.length_take] at hp
    have hpj : p < j := by omega
    have hpl : p < r.log.length := by omega
    rw [List.getElem_take, List.getElem_take]
    cases hobs : r.log[p] with
    | mk act obs =>
      cases obs with
      | returnSite rep =>
        simp only [directReply]
        split
        · rename_i hact
          subst hact
          rcases Nat.lt_or_eq_of_le (show p ≤ r.enterPos j by omega) with hlt | rfl
          · have hlt_tk := r.returnSite_ticket_lt hpl hobs
            have hmono := r.nextTicket_mono (Nat.le_of_lt hlt) (Nat.le_of_lt he)
            omega
          · rw [hle] at hobs; cases hobs
        · rfl
      | _ => rfl
  rw [hnil, List.nil_append]
  rfl

theorem filterMap_congr_of_mem.{u, v} {α : Type u} {β : Type v} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    cases g x <;> simp [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem fineDraw_nonAtomic {A : ABI} {p : Nat} (owner act : Activation p) (iid : InputId)
    (rep : ReplyAt Generated.signature) (hne : rep.site ≠ .atomicUpdate) :
    ((directReply owner (⟨act, .returnSite rep⟩ : Label A p)).bind fun x =>
      match x with
      | ⟨.atomicUpdate, _, ans, _⟩ => (replyDraw ans).map fun o => (iid, (⟨o.toBitVec⟩ : U64))
      | _ => none) = callDrawOf owner iid (⟨act, .returnSite rep⟩ : Label A p) := by
  obtain ⟨site, arg, ans, tk⟩ := rep
  cases site with
  | atomicUpdate => exact absurd rfl hne
  | _ =>
    dsimp only [directReply, callDrawOf, Label.drawEvent]
    split <;> rfl

private theorem fineDraw_nonReturnSite {A : ABI} {p : Nat} (owner act : Activation p) (iid : InputId)
    (obs : Observation A p) (hne : ∀ rep, obs ≠ .returnSite rep) :
    ((directReply owner (⟨act, obs⟩ : Label A p)).bind fun x =>
      match x with
      | ⟨.atomicUpdate, _, ans, _⟩ => (replyDraw ans).map fun o => (iid, (⟨o.toBitVec⟩ : U64))
      | _ => none) = callDrawOf owner iid (⟨act, obs⟩ : Label A p) := by
  cases obs with
  | returnSite rep => exact absurd rfl (hne rep)
  | _ => rfl

/-- The successful draws in a returned call's fine cursor are exactly `r.callDraws j`. -/
theorem Run.fineDraws_cursorFor (r : Run b H) (hc : r.WellBehavedCaller)
    {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) {iid : InputId}
    (hti : Leap.Statement.Call.targetInput c = some iid) :
    fineDraws iid (cursorFor owner (r.log.take j)) = r.callDraws j := by
  have hdbc : r.DrawsByCaller := r.drawsByCaller hc
  rw [r.cursorFor_eq_span hc hj hl, r.callDraws_eq hj hl hti]
  unfold fineDraws cursorFor
  rw [List.filterMap_filterMap]
  apply filterMap_congr_of_mem
  intro l hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  obtain ⟨hget, hlt⟩ := r.span_getElem (Nat.le_of_lt hj) hi
  rw [hget]
  set d := r.enterPos j + 1 + i
  have hdl : d < r.log.length := by omega
  generalize hld : r.log[d] = lab
  obtain ⟨act, obs⟩ := lab
  by_cases hobs : ∃ rep, obs = .returnSite rep
  · obtain ⟨rep, rfl⟩ := hobs
    by_cases hsite : rep.site = .atomicUpdate
    · obtain ⟨site, arg, ans, tk⟩ := rep
      cases hsite
      simp only [directReply, callDrawOf, Label.drawEvent]
      by_cases hact : act = owner
      · subst hact
        simp only [↓reduceIte, Option.bind_some]
      · simp only [hact, ↓reduceIte, Option.bind_none]
        by_cases hlane : act.lane = owner.lane
        · exfalso
          have hd_ret : (r.log.map Label.drawEvent)[d]? = some (some (.returned
              ⟨⟨act.lane, act.ticket, ⟨tk⟩, arg⟩, replyDraw ans⟩)) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hdl, hld]
            rfl
          obtain ⟨hpar, -⟩ := hdbc hj hl (by omega) hlt hd_ret hlane
          apply hact
          cases act; cases owner
          simp only at hlane hpar
          subst hlane; subst hpar; rfl
        · simp [hlane]
    · exact fineDraw_nonAtomic owner act iid rep hsite
  · exact fineDraw_nonReturnSite owner act iid obs (fun rep h => hobs ⟨rep, h⟩)

/-- A call with no target input has no successful `.atomicUpdate` replies in its fine cursor. -/
theorem Run.noDraws_of_noTarget (r : Run b H) (hc : r.WellBehavedCaller)
    {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (hti : Leap.Statement.Call.targetInput c = none) :
    ∀ x ∈ cursorFor owner (r.log.take j),
      ∀ arg ans t, x = ⟨.atomicUpdate, arg, ans, t⟩ → replyDraw ans = none := by
  have hdbc : r.DrawsByCaller := r.drawsByCaller hc
  rw [r.cursorFor_eq_span hc hj hl]
  intro x hx arg ans t hxe
  subst hxe
  obtain ⟨l, hmem, hdr⟩ := List.mem_filterMap.mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  obtain ⟨hget, hlt⟩ := r.span_getElem (Nat.le_of_lt hj) hi
  rw [hget] at hdr
  set d := r.enterPos j + 1 + i
  have hdl : d < r.log.length := by omega
  generalize hld : r.log[d] = lab at hdr
  obtain ⟨act, obs⟩ := lab
  cases obs <;> simp only [directReply, reduceCtorEq] at hdr
  case returnSite rep =>
    split at hdr
    · rename_i hact
      subst hact
      cases Option.some.inj hdr
      have hd_ret : (r.log.map Label.drawEvent)[d]? = some (some (.returned
          ⟨⟨act.lane, act.ticket, ⟨t⟩, arg⟩, replyDraw ans⟩)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hdl, hld]
        rfl
      obtain ⟨-, iid, hacc⟩ := hdbc hj hl (by omega) hlt hd_ret rfl
      have := targetInput_of_receiverAccess_exclusive hacc
      rw [hti] at this
      cases this
    · cases hdr

private theorem fineDraws_append (iid : InputId) (p q : Cursor Generated.signature) :
    fineDraws iid (p ++ q) = fineDraws iid p ++ fineDraws iid q :=
  List.filterMap_append ..

private theorem fineDraws_eq_nil_of_noAtomicUpdate (iid : InputId) {p : Cursor Generated.signature}
    (h : ∀ r ∈ p, r.site ≠ .atomicUpdate) : fineDraws iid p = [] := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    have hne : r.site ≠ .atomicUpdate := h r List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨site, arg, ans, tk⟩ := r
    cases site with
    | atomicUpdate => exact absurd rfl hne
    | _ => exact htl

/-- Any returning body that reads no `.atomicUpdate` preserves `fineDraws`. -/
theorem body_eval_preserves_fineDraws {α : Type} {b : Body Generated.signature α}
    (hb : b.ReadsWithin (fun (s : Generated.Site) => s ≠ .atomicUpdate)) {q mid : Cursor Generated.signature} {v : α}
    (hev : b.eval b.entry q = ok (v, mid)) (iid : InputId) :
    fineDraws iid q = fineDraws iid mid := by
  obtain ⟨pre, rfl, hpre⟩ := hb.eval_consumed hev
  rw [fineDraws_append, fineDraws_eq_nil_of_noAtomicUpdate iid hpre, List.nil_append]

/-- Every non-draw cut key preserves `fineDraws`. -/
theorem fineOp_preserves_fineDraws {key : PureSite} (hk : key ≠ .nextCheckpoint)
    {arg : PureSite.Arg key} {q mid : Cursor Generated.signature} {v : PureSite.Reply key}
    (hev : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q = ok (v, mid)) (iid : InputId) :
    fineDraws iid q = fineDraws iid mid :=
  body_eval_preserves_fineDraws (fineOp_noAtomicUpdate key arg hk) hev iid


end Leap.EndStatement
