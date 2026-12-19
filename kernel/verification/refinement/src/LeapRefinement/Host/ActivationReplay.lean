module

public import LeapRefinement.Host.Runtime

/-! The brackets of public calls, worker pool invocations, pinned `Staged::drop` unwinding
children, and their directly reached instruction sites. Each instruction return resumes the
exact parent continuation that opened it, tracks per-frame pending destructor tokens (`drops`)
and the `unwinding` flag, abandons the normal continuation once a frame begins unwinding, and
requires every departing frame to have cleared its `drops`. -/

@[expose] public section

namespace Leap.Host.Occurrence

def Saved.start {A p} (code : CodeTable A) (owner : Activation p) (parent : Option (Activation p))
    (e : Entry A) : Saved code p :=
  ⟨owner, parent, e, .running (code e).body.entry, false, []⟩

def FinishedFrom {α} (b : Body Generated.signature α) (frame : CursorState b.Frame) (events : List BindEvent) (value : α) : Prop :=
  ∃ f, BodyPrefix b frame events (.running f) ∧ b.next f = .done value

/-- Remove one occurrence of `x` from `xs`, yielding `ys` (requires `x ∈ xs`). -/
def RemoveOne {α : Type} (x : α) (xs ys : List α) : Prop :=
  ∃ pre post, xs = pre ++ x :: post ∧ ys = pre ++ post

/-- Remove one occurrence of `x` if present, otherwise leave `xs` unchanged. -/
def RemoveIfPresent {α : Type} (x : α) (xs ys : List α) : Prop :=
  (x ∉ xs ∧ ys = xs) ∨ RemoveOne x xs ys

/-- How a normal returning site updates the resuming parent frame's pending destructor list `drops`:
* `mutexLock` (both `Ok` and poisoned `Err`) pushes `.guard m cellId`.
* `mutexUnlock` removes `.guard m cellId` (and for `.staging` requires no `.staged` or `.bufWriter` remain).
* `fileOpen` with `createNewFlag = true` returning `Ok` pushes `.staged path`.
* `bufNew` (which returns the `BufWriter` directly) pushes `.bufWriter w.buffer f.handle`.
* `bufIntoInner` returning `Ok` removes `.bufWriter w.buffer w.inner.handle`; returning `Err` keeps it
  (`IntoInnerError` owns the `BufWriter` until `dropBuffer`).
* `fsRename` returning `Ok` and `removeFile` (on `Ok` or `Err`) require no `.bufWriter` remain when settling
  a `.staged path` in `drops`, and remove `.staged path` if present. -/
def UpdateDrops (drops : List DropItem) (r : ReplyAt Generated.signature) (drops' : List DropItem) : Prop :=
  match r with
  | ⟨.mutexLock m, arg, _, _⟩ =>
      drops' = .guard m arg.cell :: drops
  | ⟨.mutexUnlock m, arg, _, _⟩ =>
      RemoveOne (.guard m arg.cell) drops drops' ∧
      (m = .staging → ∀ d ∈ drops', d.isStagedOrBuf = false)
  | ⟨.fileOpen, (p, o), .Ok _, _⟩ =>
      drops' = (if o.createNewFlag then .staged p :: drops else drops)
  | ⟨.bufNew, (_, f), w, _⟩ =>
      drops' = .bufWriter w.buffer f.handle :: drops
  | ⟨.bufIntoInner, w, .Ok _, _⟩ =>
      RemoveOne (.bufWriter w.buffer w.inner.handle) drops drops'
  | ⟨.bufIntoInner, _, .Err _, _⟩ =>
      drops' = drops
  | ⟨.fsRename, (src, _), .Ok _, _⟩ =>
      (DropItem.staged src ∈ drops → ∀ d ∈ drops, d.isBufWriter = false) ∧
      RemoveIfPresent (.staged src) drops drops'
  | ⟨.removeFile, p, _, _⟩ =>
      (DropItem.staged p ∈ drops → ∀ d ∈ drops, d.isBufWriter = false) ∧
      RemoveIfPresent (.staged p) drops drops'
  | _ => drops' = drops

/-- This projection tracks the call stack, `unwinding` state, and pending destructor tokens of
the selected lane. Cell events with no bracket (`worker` `dropEnd`, `popScope`, `flagWrite`,
`poll`, `envFile`) leave the stack unchanged whether the top frame is normal or unwinding. -/
inductive BracketStep {A p} (code : CodeTable A) (owner : Activation p) :
    Nat → List (Saved code p) → Option (Bracket A p) → Nat → List (Saved code p) → Prop where
  | other {n stack} : BracketStep code owner n stack none n stack
  | callerDrop {n} : BracketStep code owner n [] (some .callerDrop) n []
  | pushScope {n stack} (notUnwinding : ∀ s ∈ stack.head?, s.unwinding = false) :
      BracketStep code owner n stack (some .pushScope) n stack
  | enter {n c a} (fresh : owner.ticket.serial = n) :
      BracketStep code owner n [] (some (.enter c a)) (n+1)
        [Saved.start code owner none (.abi c a)]
  | leave {n c a r out f}
      (done_ : FinishedFrom (code (.abi c a)).body f [] ((code (.abi c a)).pack ⟨r,out⟩)) :
      BracketStep code owner n [⟨owner, none, .abi c a, f, false, []⟩] (some (.leave c a r out)) n []
  | leaveUnwoundABI {n c a f u} :
      BracketStep code owner n [⟨owner, none, .abi c a, f, u, []⟩] (some (.leaveUnwoundABI c a)) n []
  | beginSite {n ancestor e f g t k a drops stack} (generated : e.resourceLeaf = false) (fresh : t.serial = n)
      (call : BodyPrefix (code e).body f [.enter t.serial k a] (.waiting g t.serial)) :
      BracketStep code owner n (⟨owner, ancestor, e, f, false, drops⟩ :: stack) (some (.beginSite t k a))
        (n+1) (Saved.start code ⟨owner.lane,t⟩ (some owner) (.site k a) ::
          ⟨owner, ancestor, e, .waiting g t.serial, false, drops⟩ :: stack)
  | returnSite {n ancestor e f g t k a v child pdrops pdrops' stack}
      (notInit : isOnceLockGetOrInit k = false)
      (notCatchErr : isCatchErr ⟨k, a, v, t.serial⟩ = false)
      (done_ : FinishedFrom (code (.site k a)).body child (returnInputs ⟨k,a,v,t.serial⟩) ((code (.site k a)).pack v))
      (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k,a,v,t.serial⟩] g)
      (hdrops : UpdateDrops pdrops ⟨k,a,v,t.serial⟩ pdrops') :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site k a, child, false, []⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
        (some (.returnSite ⟨k,a,v,t.serial⟩))
        n (⟨owner, ancestor, e, g, false, pdrops'⟩ :: stack)
  | returnCatchErr {n ancestor e f g t k a v child cu pdrops stack}
      (catchErr : isCatchErr ⟨k, a, v, t.serial⟩ = true)
      (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k,a,v,t.serial⟩] g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site k a, child, cu, []⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
        (some (.returnSite ⟨k,a,v,t.serial⟩))
        n (⟨owner, ancestor, e, g, false, pdrops⟩ :: stack)
  | returnOnceLockGetOrInit {n ancestor e f g t k l c fn v child pdrops stack}
      (settled : child = .running (code (.site (.onceLockGetOrInit k l) (c, fn))).body.entry ∨
        ∃ v₁, FinishedFrom (code (.site (.onceLockGetOrInit k l) (c, fn))).body child []
          ((code (.site (.onceLockGetOrInit k l) (c, fn))).pack v₁))
      (resume : BodyPrefix (code e).body (.waiting f t.serial)
        [.leave ⟨.onceLockGetOrInit k l, (c, fn), v, t.serial⟩] g) :
      BracketStep code owner n
        (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child, false, []⟩ ::
          ⟨owner, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
        (some (.returnSite ⟨.onceLockGetOrInit k l, (c, fn), v, t.serial⟩))
        n (⟨owner, ancestor, e, g, false, pdrops⟩ :: stack)
  | draw {n t a answer f g drops stack}
      (consume : BodyPrefix (code (.site DrawSite a)).body f (drawInputs t a answer) g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, f, false, drops⟩ :: stack)
        (some (.draw t a answer)) n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, g, false, drops⟩ :: stack)
  | onceLockInit {n t k l c fn val child drops stack}
      (done_ : FinishedFrom (code (.site (.onceLockGetOrInit k l) (c, fn))).body child []
        ((code (.site (.onceLockGetOrInit k l) (c, fn))).pack val)) :
      BracketStep code owner n
        (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child, false, drops⟩ :: stack)
        (some (.onceLockInit t k l c val))
        n (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child, false, drops⟩ :: stack)
  | dropBuffer {n ancestor e f u b h drops drops' stack}
      (hrem : RemoveOne (.bufWriter b h) drops drops') :
      BracketStep code owner n (⟨owner, ancestor, e, f, u, drops⟩ :: stack)
        (some (.dropBuffer b h)) n (⟨owner, ancestor, e, f, u, drops'⟩ :: stack)
  | beginStagedDrop {n ancestor e f u t path drops stack}
      (generated : e.resourceLeaf = false)
      (fresh : t.serial = n)
      (hmem : DropItem.staged path ∈ drops)
      (hnoBuf : ∀ d ∈ drops, d.isBufWriter = false) :
      BracketStep code owner n (⟨owner, ancestor, e, f, u, drops⟩ :: stack)
        (some (.beginStagedDrop t path))
        (n+1) (Saved.start code ⟨owner.lane, t⟩ (some owner) (.stagedDrop path) ::
          ⟨owner, ancestor, e, f, true, drops⟩ :: stack)
  | endStagedDrop {n ancestor e f t path child pdrops pdrops' stack}
      (done_ : FinishedFrom (code (.stagedDrop path)).body child [] ((code (.stagedDrop path)).pack ()))
      (hrem : RemoveOne (.staged path) pdrops pdrops') :
      BracketStep code owner n
        (⟨⟨owner.lane, t⟩, some owner, .stagedDrop path, child, false, []⟩ ::
          ⟨owner, ancestor, e, f, true, pdrops⟩ :: stack)
        (some (.endStagedDrop t path))
        n (⟨owner, ancestor, e, f, true, pdrops'⟩ :: stack)
  | unwindMutex {n ancestor e f u m cellId drops drops' stack}
      (hrem : RemoveOne (.guard m cellId) drops drops')
      (hstaging : m = .staging → ∀ d ∈ drops', d.isStagedOrBuf = false) :
      BracketStep code owner n (⟨owner, ancestor, e, f, u, drops⟩ :: stack)
        (some (.unwindMutex m cellId))
        n (⟨owner, ancestor, e, f, true, drops'⟩ :: stack)
  | leaveUnwoundSite {n ancestor e f t k a child uChild pdrops stack}
      (notLeaf : isResourceSite k = false) :
      BracketStep code owner n
        (⟨⟨owner.lane, t⟩, some owner, .site k a, child, uChild, []⟩ ::
          ⟨owner, ancestor, e, .waiting f t.serial, false, pdrops⟩ :: stack)
        (some (.leaveUnwoundSite t k a))
        n (⟨owner, ancestor, e, .waiting f t.serial, true, pdrops⟩ :: stack)
  | enterThread {n start} (fresh : owner.ticket.serial = n) :
      BracketStep code owner n [] (some (.enterThread start)) (n+1)
        [Saved.start code owner none (.thread start)]
  | leaveThread {n start f}
      (done_ : FinishedFrom (code (.thread start)).body f [] ((code (.thread start)).pack ())) :
      BracketStep code owner n [⟨owner, none, .thread start, f, false, []⟩]
        (some (.leaveThread start)) n []
  | leaveUnwoundThread {n start f u} :
      BracketStep code owner n [⟨owner, none, .thread start, f, u, []⟩]
        (some (.leaveUnwoundThread start)) n []

theorem BracketStep.monotone {A p} {code : CodeTable A} {owner : Activation p}
    {n stack op next after} (step : BracketStep code owner n stack op next after) : n ≤ next := by
  cases step <;> omega

structure Activations {A : ABI} (code : CodeTable A) (p : Nat) where
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

def Resources.activations {A p} {code : CodeTable A} (r : Resources code p) : Activations code p :=
  ⟨r.stack, r.nextTicket⟩

def Activations.empty {A p} (code : CodeTable A) : Activations code p := ⟨fun _ => [], 0⟩

structure ActivationStep {A p} {code : CodeTable A}
    (s : Activations code p) (l : Label A p) (t : Activations code p) : Prop where
  current : BracketStep code l.activation s.nextTicket (s.stack l.activation.lane)
    l.bracket t.nextTicket (t.stack l.activation.lane)
  otherLanes : ∀ lane, lane ≠ l.activation.lane → t.stack lane = s.stack lane

inductive ActivationReplay {A p} {code : CodeTable A} :
    Activations code p → List (Label A p) → Activations code p → Prop where
  | nil (s) : ActivationReplay s [] s
  | cons {s l t ls u} : ActivationStep s l t → ActivationReplay t ls u →
      ActivationReplay s (l :: ls) u

/-- A logged checkpoint linearization occurs inside its own live typed call.
The draw component separately checks the actual static, successor and later return. -/
theorem ActivationStep.draw_is_live {A p} {code : CodeTable A}
    {s t : Activations code p} {owner : Activation p} {ticket arg reply}
    (h : ActivationStep s ⟨owner, .draw ticket arg reply⟩ t) :
    ∃ f drops stack, s.stack owner.lane =
      ⟨⟨owner.lane,ticket⟩, some owner, .site DrawSite arg, f, false, drops⟩ :: stack := by
  have step := h.current
  change BracketStep code owner _ _ (some (.draw ticket arg reply)) _ _ at step
  generalize eq : s.stack owner.lane = stack at step
  generalize t.nextTicket = next at step
  generalize t.stack owner.lane = after at step
  cases step
  exact ⟨_, _, _, rfl⟩

end Leap.Host.Occurrence
