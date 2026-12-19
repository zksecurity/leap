module

public import LeapRefinement.Host.PublicReplay

/-! Reconstruction of each live frame from the direct binds of its own activation. -/

@[expose] public section

namespace Leap.Host.Occurrence

theorem bindEvents_append {A p} (owner : Activation p) (xs ys : List (Label A p)) :
    bindEvents owner (xs ++ ys) = bindEvents owner xs ++ bindEvents owner ys :=
  List.filterMap_append ..

theorem Entry.events_append {A p} (e : Entry A) (who : Activation p) (xs ys : List (Label A p)) :
    e.events who (xs ++ ys) = e.events who xs ++ e.events who ys := by
  cases h : e.resourceLeaf <;> simp [Entry.events, h, bindEvents_append]

private theorem singletonEvents {A p} (e : Entry A) (who : Activation p) (l : Label A p) :
    e.events who [l] = bracketInputs e.resourceLeaf who l.activation l.bracket := by
  cases leaf : e.resourceLeaf
  · obtain ⟨emitter, obs⟩ := l
    simp only [Entry.events, leaf, Bool.false_eq_true, ↓reduceIte, bindEvents, List.filterMap_cons,
      List.filterMap_nil]
    by_cases same : emitter = who
    · simp only [same, ↓reduceIte]
      cases obs <;> try rfl
      all_goals simp [Label.bracket, bracketInputs]
    · simp only [same, ↓reduceIte]
      cases obs <;> try rfl
      all_goals simp [Label.bracket, bracketInputs, same]
  · simp [Entry.events, leaf]

private theorem skipLane {A p} (e : Entry A) (who : Activation p) (l : Label A p)
    (away : who.lane ≠ l.activation.lane) : e.events who [l] = [] := by
  have diff (t : ResourceId p .invocation) : (⟨l.activation.lane, t⟩ : Activation p) ≠ who :=
    fun eq => away (congrArg Activation.lane eq).symm
  have other : l.activation ≠ who := fun eq => away (congrArg Activation.lane eq).symm
  rw [singletonEvents]
  cases l.bracket with
  | none => rfl
  | some op => cases op <;> simp [bracketInputs, other, diff]

/-- Every saved frame is on its own lane, has a smaller serial than the frame above it,
and follows precisely the direct bind events recorded for it. -/
inductive StackHistory {A p} {code : CodeTable A} (history : List (Label A p)) (lane : ResourceId p .lane) :
    Nat → List (Saved code p) → Prop where
  | nil {n} : StackHistory history lane n []
  | cons {n frame tail} (onLane : frame.activation.lane = lane)
      (issued : frame.activation.ticket.serial < n) (prefixRun : SuspendedAt frame history)
      (older : StackHistory history lane frame.activation.ticket.serial tail) :
      StackHistory history lane n (frame :: tail)

namespace StackHistory

theorem widen {A p} {code : CodeTable A} {history lane n m} {stack : List (Saved code p)}
    (frames : StackHistory history lane n stack) (le : n ≤ m) : StackHistory history lane m stack := by
  cases frames with
  | nil => exact .nil
  | cons onLane issued prefixRun older => exact .cons onLane (Nat.lt_of_lt_of_le issued le) prefixRun older

theorem skip {A p} {code : CodeTable A} {history lane n} {stack : List (Saved code p)} {l : Label A p}
    (frames : StackHistory history lane n stack)
    (silent : ∀ (a : Activation p) (e : Entry A), a.lane = lane → a.ticket.serial < n → e.events a [l] = []) :
    StackHistory (history ++ [l]) lane n stack := by
  induction frames with
  | nil => exact .nil
  | @cons n frame tail onLane issued prefixRun older ih =>
    refine .cons onLane issued ?_ (ih (fun a e on lt => silent a e on (Nat.lt_trans lt issued)))
    simpa [SuspendedAt, Entry.events_append, silent _ _ onLane issued] using prefixRun

end StackHistory

/-- Fresh tickets have no earlier binds and every lane's saved stack replays the prefix. -/
structure ActivationHistory {A p} {code : CodeTable A} (history : List (Label A p))
    (s : Activations code p) : Prop where
  fresh : ∀ (a : Activation p) (e : Entry A), s.nextTicket ≤ a.ticket.serial → e.events a history = []
  frames : ∀ lane, StackHistory history lane s.nextTicket (s.stack lane)

theorem ActivationHistory.empty {A p} (code : CodeTable A) :
    ActivationHistory [] (Activations.empty (p := p) code) where
  fresh := by intro a e _; cases leaf : e.resourceLeaf <;> simp [Entry.events, leaf, bindEvents]
  frames := fun _ => .nil

private theorem shadowed {A p} {code : CodeTable A} {history stack} (l : Label A p)
    (frames : @StackHistory A p code history l.activation.lane l.activation.ticket.serial stack)
    (silent : ∀ (a : Activation p) (e : Entry A), l.activation ≠ a → e.events a [l] = []) :
    StackHistory (history ++ [l]) l.activation.lane l.activation.ticket.serial stack :=
  frames.skip fun a e _ lt => silent a e (fun eq => Nat.lt_irrefl _ (eq ▸ lt))

private theorem start_prefix {A p} (code : CodeTable A) (owner : Activation p) (parent)
    (entry : Entry A) {history : List (Label A p)} (empty : entry.events owner history = []) :
    SuspendedAt (Saved.start code owner parent entry) history := by
  simp only [SuspendedAt, Saved.start, empty]
  exact .stop _

private theorem return_current_history {A p} {code : CodeTable A} {history n t k a v child cu drops drops'}
    {ancestor : Option (Activation p)} {e : Entry A} {f : (code e).body.Frame}
    {g : CursorState (code e).body.Frame} {stack : List (Saved code p)}
    (l : Label A p) (br : l.bracket = some (.returnSite ⟨k, a, v, t.serial⟩))
    (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k, a, v, t.serial⟩] g)
    (frames : StackHistory history l.activation.lane n
      (⟨⟨l.activation.lane, t⟩, some l.activation, .site k a, child, cu, []⟩ ::
        ⟨l.activation, ancestor, e, .waiting f t.serial, false, drops⟩ :: stack)) :
    StackHistory (history ++ [l]) l.activation.lane n (⟨l.activation, ancestor, e, g, false, drops'⟩ :: stack) := by
  cases frames with
  | cons _ childIssued _ parents =>
    cases parents with
    | cons _ parentIssued previous older =>
      have untouched := older.skip (fun who e _ lt => by
        have parentNe : l.activation ≠ who := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
        have childNe : (⟨l.activation.lane, t⟩ : Activation p) ≠ who := by
          intro eq
          cases eq
          exact Nat.lt_asymm parentIssued lt
        rw [singletonEvents, br]
        simp [bracketInputs, parentNe, childNe])
      refine .cons rfl (Nat.lt_trans parentIssued childIssued) ?_ untouched
      unfold SuspendedAt at *
      rw [Entry.events_append, singletonEvents, br]
      simpa [bracketInputs] using previous.append resume

private theorem current_history {A p} {code : CodeTable A} {history n stack op next after}
    (l : Label A p) (br : l.bracket = op)
    (step : BracketStep code l.activation n stack op next after)
    (frames : StackHistory history l.activation.lane n stack)
    (fresh : ∀ (a : Activation p) (e : Entry A), n ≤ a.ticket.serial → e.events a history = []) :
    StackHistory (history ++ [l]) l.activation.lane next after := by
  cases step with
  | other | pushScope | onceLockInit =>
    exact frames.skip fun a e _ _ => by rw [singletonEvents, br]; simp [bracketInputs]
  | callerDrop | leave | leaveUnwoundABI | leaveThread | leaveUnwoundThread => exact .nil
  | dropBuffer | unwindMutex =>
    cases frames with
    | cons on issued prev older =>
      refine .cons on issued ?_ (older.skip fun a e _ _ => by rw [singletonEvents, br]; simp [bracketInputs])
      unfold SuspendedAt at *
      rw [Entry.events_append, singletonEvents, br]
      simpa [bracketInputs] using prev
  | @beginStagedDrop ancestor e f u t path drops stack _ ht =>
    cases frames with
    | cons _ issued previous older =>
      change l.activation.ticket.serial < n at issued
      let child : Activation p := ⟨l.activation.lane, t⟩
      have different : l.activation ≠ child := fun eq => by
        have := congrArg (fun (a : Activation p) => a.ticket.serial) eq
        change l.activation.ticket.serial = t.serial at this
        omega
      have untouched := shadowed l older (fun a e _ => by
        rw [singletonEvents, br]; simp [bracketInputs])
      refine .cons rfl (by simp [Saved.start, ht]) (start_prefix _ _ _ _ ?_)
        (.cons rfl (by simpa [Saved.start, ht] using issued) ?_ untouched)
      · rw [Entry.events_append, fresh child _ (by simp [child, ht]), singletonEvents, br]
        simp [bracketInputs]
      · unfold SuspendedAt at *
        rw [Entry.events_append, singletonEvents, br]
        simpa [bracketInputs] using previous
  | endStagedDrop _ | leaveUnwoundSite _ =>
    cases frames with
    | cons _ childIssued _ parents =>
      cases parents with
      | cons _ parentIssued previous older =>
        have untouched := older.skip (fun who e _ _ => by
          rw [singletonEvents, br]; simp [bracketInputs])
        refine .cons rfl (Nat.lt_trans parentIssued childIssued) ?_ untouched
        unfold SuspendedAt at *
        rw [Entry.events_append, singletonEvents, br]
        simpa [bracketInputs] using previous
  | enter h | enterThread h =>
    refine .cons rfl (by simp [Saved.start, h]) (start_prefix _ _ _ _ ?_) .nil
    rw [Entry.events_append, fresh _ _ (by omega), singletonEvents, br]
    simp [bracketInputs]
  | @beginSite ancestor e f g t k arg drops stack _ ht call =>
    cases frames with
    | cons _ issued previous older =>
      change l.activation.ticket.serial < n at issued
      let child : Activation p := ⟨l.activation.lane, t⟩
      have different : l.activation ≠ child := fun eq => by
        have := congrArg (fun (a : Activation p) => a.ticket.serial) eq
        change l.activation.ticket.serial = t.serial at this
        omega
      have untouched := shadowed l older (fun a e ne => by
        rw [singletonEvents, br]
        simp [bracketInputs, ne])
      refine .cons rfl (by simp [Saved.start, ht]) (start_prefix _ _ _ _ ?_)
        (.cons rfl (by simpa [Saved.start, ht] using issued) ?_ untouched)
      · rw [Entry.events_append, fresh child _ (by simp [child, ht]), singletonEvents, br]
        simp [bracketInputs, show l.activation ≠ (⟨l.activation.lane, t⟩ : Activation p) from different]
      · unfold SuspendedAt at *
        rw [Entry.events_append, singletonEvents, br]
        simpa [bracketInputs] using previous.append call
  | returnSite _ _ _ resume _ =>
    exact return_current_history l br resume frames
  | returnCatchErr _ resume =>
    exact return_current_history l br resume frames
  | returnOnceLockGetOrInit _ resume =>
    exact return_current_history l br resume frames
  | @draw t arg answer f g drops rest consume =>
    cases frames with
    | cons on issued prev older =>
      refine .cons on issued ?_ (older.skip ?_)
      · unfold SuspendedAt at *
        rw [Entry.events_append, singletonEvents, br]
        simpa [bracketInputs, Entry.resourceLeaf, isResourceSite, DrawSite] using prev.append consume
      · intro who e _ lt
        have different : (⟨l.activation.lane, t⟩ : Activation p) ≠ who := by
          intro same
          change who.ticket.serial < t.serial at lt
          cases same
          exact Nat.lt_irrefl _ lt
        rw [singletonEvents, br]
        simp [bracketInputs, different]

private theorem return_future_silent {A p} {code : CodeTable A} {history n t k a v child cu drops}
    {ancestor : Option (Activation p)} {e : Entry A} {f : (code e).body.Frame}
    {stack : List (Saved code p)}
    (l : Label A p) (_br : l.bracket = some (.returnSite ⟨k, a, v, t.serial⟩))
    (frames : StackHistory history l.activation.lane n
      (⟨⟨l.activation.lane, t⟩, some l.activation, .site k a, child, cu, []⟩ ::
        ⟨l.activation, ancestor, e, .waiting f t.serial, false, drops⟩ :: stack))
    (act : Activation p) (ent : Entry A) (future : n ≤ act.ticket.serial) :
    bracketInputs (A := A) ent.resourceLeaf act l.activation (some (.returnSite ⟨k, a, v, t.serial⟩)) = [] := by
  cases frames with
  | cons _ childIssued _ parents =>
    cases parents with
    | cons _ parentIssued _ _ =>
      have lt : l.activation.ticket.serial < n := Nat.lt_trans parentIssued childIssued
      have ne : l.activation ≠ act := by intro eq; subst act; omega
      have childNe : (⟨l.activation.lane, t⟩ : Activation p) ≠ act := by
        intro eq
        cases eq
        exact (Nat.not_lt_of_ge future) childIssued
      simp [bracketInputs, ne, childNe]

private theorem future_silent {A p} {code : CodeTable A} {history n stack op next after}
    (l : Label A p) (br : l.bracket = op)
    (step : BracketStep code l.activation n stack op next after)
    (frames : StackHistory history l.activation.lane n stack) (a : Activation p) (e : Entry A)
    (future : next ≤ a.ticket.serial) : e.events a [l] = [] := by
  rw [singletonEvents, br]
  cases step <;> try rfl
  case beginSite =>
    cases frames with
    | cons _ issued _ _ =>
      change l.activation.ticket.serial < n at issued
      have ne : l.activation ≠ a := by intro eq; subst a; omega
      simp [bracketInputs, ne]
  case returnSite =>
    exact return_future_silent l br frames a e future
  case returnCatchErr =>
    exact return_future_silent l br frames a e future
  case returnOnceLockGetOrInit =>
    exact return_future_silent l br frames a e future
  case draw t arg answer f g drops rest consume =>
    cases frames with
    | cons _ issued _ _ =>
      have ne : (⟨l.activation.lane, t⟩ : Activation p) ≠ a := by
        intro same
        cases same
        exact (Nat.not_lt_of_ge future) issued
      simp [bracketInputs, ne]

theorem ActivationHistory.step {A p} {code : CodeTable A} {history : List (Label A p)}
    {s t : Activations code p} {l : Label A p} (prev : ActivationHistory history s)
    (step : ActivationStep s l t) : ActivationHistory (history ++ [l]) t where
  fresh a e future := by
    rw [Entry.events_append, prev.fresh a e (step.current.monotone.trans future),
      future_silent l rfl step.current (prev.frames _) a e future]
    rfl
  frames lane := by
    by_cases same : lane = l.activation.lane
    · subst lane
      exact current_history l rfl step.current (prev.frames _) prev.fresh
    · rw [step.otherLanes lane same]
      apply StackHistory.widen _ step.current.monotone
      exact (prev.frames lane).skip fun a e on _ =>
        skipLane e a l (fun eq => same (on.symm.trans eq))

theorem ActivationReplay.history {A p} {code : CodeTable A} {history labels : List (Label A p)}
    {s t : Activations code p} (run : ActivationReplay s labels t) (prev : ActivationHistory history s) :
    ActivationHistory (history ++ labels) t := by
  induction run generalizing history with
  | nil => simpa using prev
  | cons step _ ih => simpa using ih (prev.step step)

private theorem finish_saved {A p} {code : CodeTable A} {owner : Activation p}
    {parent e f u drops history} {r : e.Return}
    (prev : SuspendedAt (Saved.mk (code := code) owner parent e f u drops) history)
    (done_ : FinishedFrom (code e).body f [] ((code e).pack r)) :
    FinishedAt code owner e r history := by
  obtain ⟨last, tail, result⟩ := done_
  exact ⟨last, by simpa using prev.append tail, result⟩

theorem ActivationStep.finished_abi {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p} {c args ret out}
    (step : ActivationStep s ⟨owner, .leaveABI c args ret out⟩ t)
    (prev : ActivationHistory history s) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ history := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.leave c args ret out)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | leave done_ =>
    cases frames with
    | cons _ _ suspended _ => exact finish_saved suspended done_

theorem ActivationStep.finished_thread {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p} {start}
    (step : ActivationStep s ⟨owner, .leaveThread start⟩ t)
    (prev : ActivationHistory history s) :
    FinishedAt code owner (.thread start) () history := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.leaveThread start)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | leaveThread done_ =>
    cases frames with
    | cons _ _ suspended _ => exact finish_saved suspended done_

theorem ActivationStep.finished_onceLockInit {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p}
    {ticket k l c val}
    (step : ActivationStep s ⟨owner, .onceLockInit ticket k l c val⟩ t)
    (prev : ActivationHistory history s) :
    ∃ fn, FinishedAt code ⟨owner.lane, ticket⟩ (.site (.onceLockGetOrInit k l) (c, fn)) val history := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.onceLockInit ticket k l c val)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | onceLockInit done_ =>
    cases frames with
    | cons _ _ suspended _ => exact ⟨_, finish_saved suspended done_⟩

private theorem finishReturnSite {A p} {code : CodeTable A} {history : List (Label A p)}
    {owner : Activation p} {t : ResourceId p .invocation} {k args value child u drops}
    (ordered : owner.ticket.serial < t.serial)
    (prev : SuspendedAt (Saved.mk (code := code) ⟨owner.lane, t⟩ (some owner) (.site k args) child u drops) history)
    (done_ : FinishedFrom (code (.site k args)).body child (returnInputs ⟨k, args, value, t.serial⟩)
      ((code (.site k args)).pack value)) :
    FinishedAt code ⟨owner.lane, t⟩ (.site k args) value
      (history ++ [⟨owner, .returnSite ⟨k, args, value, t.serial⟩⟩]) := by
  have different : owner ≠ ⟨owner.lane, t⟩ := by
    intro same
    have eq := congrArg (fun (who : Activation p) => who.ticket.serial) same
    exact (Nat.ne_of_lt ordered) eq
  obtain ⟨last, tail, result⟩ := done_
  refine ⟨last, ?_, result⟩
  rw [Entry.events_append, singletonEvents]
  have atReturn : bracketInputs (A := A) (Entry.resourceLeaf (Entry.site (A := A) k args))
      ⟨owner.lane, t⟩ owner (some (.returnSite ⟨k, args, value, t.serial⟩)) =
      returnInputs ⟨k, args, value, t.serial⟩ := by
    cases k <;> simp [bracketInputs, different, Entry.resourceLeaf, isResourceSite, returnInputs]
  change BodyPrefix _ _ (_ ++ bracketInputs (A := A) _ _ owner (some (.returnSite _))) _
  rw [atReturn]
  exact prev.append tail

theorem ActivationStep.finished_site {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p} {k args value ticket}
    (step : ActivationStep s ⟨owner, .returnSite ⟨k, args, value, ticket⟩⟩ t)
    (prev : ActivationHistory history s)
    (notInit : isOnceLockGetOrInit k = false)
    (notCatchErr : isCatchErr ⟨k, args, value, ticket⟩ = false) :
    FinishedAt code ⟨owner.lane, ⟨ticket⟩⟩ (.site k args) value
      (history ++ [⟨owner, .returnSite ⟨k, args, value, ticket⟩⟩]) := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.returnSite ⟨k, args, value, ticket⟩)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | returnSite _ _ done_ _ _ =>
    cases frames with
    | cons _ _ suspended parents =>
      cases parents with
      | cons _ parentIssued _ _ => exact finishReturnSite parentIssued suspended done_
  | returnCatchErr catchErr _ =>
    rw [catchErr] at notCatchErr; cases notCatchErr
  | returnOnceLockGetOrInit _ _ =>
    simp [isOnceLockGetOrInit] at notInit

/-- A public return in the replay recovers its completed body on this activation's
projection of the preceding process log, even when other lanes interleave. -/
theorem BoundaryReplay.finished_abi {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t before later} {owner : Activation p} {c args ret out}
    (run : BoundaryReplay ops atom [] s (before ++ ⟨owner, .leaveABI c args ret out⟩ :: later) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ before := by
  obtain ⟨_, _, front, step, _⟩ := run.stepAt
  have start : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  exact step.stack.finished_abi (by simpa using front.activations.history start)

/-- A thread's completion in the replay recovers its completed body on the thread
activation's projection of the preceding process log. -/
theorem BoundaryReplay.finished_thread {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t before later} {owner : Activation p} {start}
    (run : BoundaryReplay ops atom [] s (before ++ ⟨owner, .leaveThread start⟩ :: later) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.thread start) () before := by
  obtain ⟨_, _, front, step, _⟩ := run.stepAt
  have init : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  exact step.stack.finished_thread (by simpa using front.activations.history init)

private theorem ActivationStep.enter_fresh {A p} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {c args}
    (step : ActivationStep s ⟨owner, .enterABI c args⟩ t) : owner.ticket.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.enter c args)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | enter fresh => exact fresh

private theorem ActivationStep.enterThread_fresh {A p} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {start}
    (step : ActivationStep s ⟨owner, .enterThread start⟩ t) : owner.ticket.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.enterThread start)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | enterThread fresh => exact fresh

/-- The matching public entry starts a fresh ticket. The only binds needed at its exit
therefore come from the slice between the two labels. -/
theorem BoundaryReplay.finished_between {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t prior inner later} {owner : Activation p} {c args ret out}
    (run : BoundaryReplay ops atom [] s
      (prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ inner := by
  obtain ⟨_, _, front, enterStep, _⟩ := run.stepAt
  have start : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  have entered := front.activations.history start
  have empty : bindEvents owner prior = [] := by
    simpa [Entry.events, Entry.resourceLeaf] using entered.fresh owner (.abi c args) enterStep.stack.enter_fresh.ge
  have done_ := BoundaryReplay.finished_abi (before := prior ++ ⟨owner, .enterABI c args⟩ :: inner)
    (by simpa only [List.append_assoc, List.cons_append] using run) initial
  unfold FinishedAt at done_ ⊢
  simp only [Entry.events, Entry.resourceLeaf, Bool.false_eq_true, ite_false] at done_ ⊢
  rw [bindEvents_append, empty, List.nil_append] at done_
  simpa [bindEvents, List.filterMap_cons] using done_

/-- The matching thread entry starts a fresh ticket; its completed body therefore reads only
the binds in the slice between `enterThread` and `leaveThread`. -/
theorem BoundaryReplay.finished_thread_between {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t prior inner later} {owner : Activation p} {start}
    (run : BoundaryReplay ops atom [] s
      (prior ++ ⟨owner, .enterThread start⟩ :: (inner ++ ⟨owner, .leaveThread start⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.thread start) () inner := by
  obtain ⟨_, _, front, enterStep, _⟩ := run.stepAt
  have init : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  have entered := front.activations.history init
  have empty : bindEvents owner prior = [] := by
    simpa [Entry.events, Entry.resourceLeaf] using
      entered.fresh owner (.thread start) enterStep.stack.enterThread_fresh.ge
  have done_ := BoundaryReplay.finished_thread (before := prior ++ ⟨owner, .enterThread start⟩ :: inner)
    (by simpa only [List.append_assoc, List.cons_append] using run) initial
  unfold FinishedAt at done_ ⊢
  simp only [Entry.events, Entry.resourceLeaf, Bool.false_eq_true, ite_false] at done_ ⊢
  rw [bindEvents_append, empty, List.nil_append] at done_
  simpa [bindEvents, List.filterMap_cons] using done_

end Leap.Host.Occurrence
