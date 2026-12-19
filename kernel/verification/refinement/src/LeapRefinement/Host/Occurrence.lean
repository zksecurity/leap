module

public import LeapRefinement.Host.CheckpointLog
public import LeapRefinement.Host.FileRows
public import LeapRefinement.Host.WorkerEvents
public import LeapRefinement.Host.ThreadEvents

/-! Typed entry, return, instruction and resource observations in a chronological process log. -/

@[expose] public section

namespace Leap.Host.Occurrence

universe u v

/-- The public alphabet supplies the Rust argument and result types at each entry. Arguments live in any universe (a
bootstrap load's `Arc<dyn …>` backing is in `Type 1`); returns and write-backs are what the extracted code produces,
in `Type`. -/
structure ABI where
  State : Type
  Drop : Type
  Call : Type u
  Args : Call → Type v
  Return : Call → Type
  Writeback : (c : Call) → Args c → Return c → Type

/-- The lane and the activation whose body directly consumes the instruction reply. -/
structure Activation (p : Nat) where
  lane : ResourceId p .lane
  ticket : ResourceId p .invocation
  deriving DecidableEq

inductive Observation (A : ABI) (p : Nat) where
  | dropPublic (what : A.Drop)
  | enterABI (call : A.Call) (args : A.Args call)
  | leaveABI (call : A.Call) (args : A.Args call) (ret : A.Return call)
      (outputs : A.Writeback call args ret)
  | beginSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | returnSite (reply : ReplyAt Generated.signature)
  | draw (ticket : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64)
  | worker (op : WorkerOp p) (answer : op.Reply)
  | pushScope (heartbeats : Aeneas.Std.U64) (depth : Aeneas.Std.U32)
      (flag : Flag p) (guardId : ResourceId p .scope)
  | popScope (guardId : ResourceId p .scope)
  | flagWrite (flag : ResourceId p .flag) (value : Bool)
  | poll (flag : Flag p) (source : WriteId) (value : Bool)
  | enterThread (start : ThreadStart)
  | leaveThread (start : ThreadStart)
  | onceLockInit (ticket : ResourceId p .invocation)
      (k : Generated.PageRecordKind) (l : Generated.OnceLockLevel)
      (cell : std.sync.once_lock.OnceLock (l.Value k)) (val : l.Value k)
  | unwindMutex (m : Generated.MutexKind) (cellId : Nat) (val : m.Value)
  /-- `BufWriter<File>::drop`: normal disposal (e.g. `IntoInnerError`) or unwind flush/close of buffer `buffer` on `handle`. -/
  | dropBuffer (buffer : Nat) (handle : Nat)
  /-- Start of the pinned `Staged::drop` unwinding child activation for unsettled staging `path`. -/
  | beginStagedDrop (ticket : ResourceId p .invocation) (path : std.path.PathBuf)
  /-- Return of the pinned `Staged::drop` unwinding child activation, resuming its still-unwinding parent. -/
  | endStagedDrop (ticket : ResourceId p .invocation) (path : std.path.PathBuf)
  /-- A nested site activation (such as a `OnceLock::get_or_init` initializer whose body panics
  inside `decode_page`) leaves by unwinding with an empty drop stack, leaving its target cell
  unupdated and propagating unwinding (`unwinding := true`) to its waiting parent frame. -/
  | leaveUnwoundSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  /-- A root public ABI activation leaves by unwinding (empty drop stack); no return or writeback is emitted.
  Note on build strategy: `Run b H` does not restrict on `b.panicAbort`; for `panic = "abort"` builds,
  every real execution has no unwinding labels, so `Run b H` is an intentional sound over-approximation
  of abort builds while also modeling `panic = "unwind"` library callers. -/
  | leaveUnwoundABI (call : A.Call) (args : A.Args call)
  /-- A root worker-thread activation leaves by unwinding (empty drop stack). -/
  | leaveUnwoundThread (start : ThreadStart)
  /-- Another program's file event (`FileEnvEvent`), between this process's file calls. -/
  | envFile (e : FileEnvEvent)

/-- Position is the index in the process-wide list. Atomics share this coordinate space. -/
structure Label (A : ABI) (p : Nat) where
  activation : Activation p
  observation : Observation A p

def directReply {A : ABI} {p : Nat} (owner : Activation p) (l : Label A p) :
    Option (ReplyAt Generated.signature) :=
  match l.observation with
  | .returnSite r => if l.activation = owner then some r else none
  | _ => none

def cursorFor {A p} (owner : Activation p) (ls : List (Label A p)) : Cursor Generated.signature :=
  ls.filterMap (directReply owner)

def Label.isABI {A p} (l : Label A p) : Bool :=
  match l.observation with
  | .enterABI .. | .leaveABI .. | .leaveUnwoundABI .. => true
  | _ => false

def BetweenOnly {A p} (ls : List (Label A p)) : Prop :=
  ∀ l ∈ ls, l.isABI = false

def InsideABI {A p} (lane : ResourceId p .lane) (ls : List (Label A p)) : Prop :=
  ∀ l ∈ ls, l.activation.lane = lane → l.isABI = false

/-- Both the instruction return and its earlier linearization denote the same Rust-width answer. -/
def Label.drawEvent {A p} (l : Label A p) : Option (DrawEvent p) :=
  match l.observation with
  | .draw ticket arg answer =>
    some (.linearize ⟨⟨l.activation.lane, l.activation.ticket, ticket, arg⟩, answer⟩)
  | .returnSite ⟨.atomicUpdate, arg, answer, ticket⟩ =>
    some (.returned ⟨⟨l.activation.lane, l.activation.ticket, ⟨ticket⟩, arg⟩, replyDraw answer⟩)
  | _ => none



private theorem filterMap_two_positions {α : Type u} {β : Type v} (f : α → Option β) (xs : List α)
    {i j : Nat} {left right : β} (order : i < j)
    (readLeft : (xs.filterMap f)[i]? = some left) (readRight : (xs.filterMap f)[j]? = some right) :
    ∃ (a b : Nat) (x y : α), a < b ∧ xs[a]? = some x ∧ xs[b]? = some y ∧
      f x = some left ∧ f y = some right := by
  induction xs generalizing i j with
  | nil => simp at readLeft
  | cons hd tail ih =>
    cases reply : f hd with
    | none =>
      simp only [List.filterMap_cons, reply] at readLeft readRight
      obtain ⟨a, b, x, y, lt, lx, ry, fx, fy⟩ := ih order readLeft readRight
      exact ⟨a + 1, b + 1, x, y, Nat.succ_lt_succ lt, lx, ry, fx, fy⟩
    | some value =>
      simp only [List.filterMap_cons, reply] at readLeft readRight
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at readLeft
          subst value
          have selected : (tail.filterMap f)[j]? = some right := readRight
          obtain ⟨y, mem, fy⟩ := List.mem_filterMap.mp (List.mem_of_getElem? selected)
          obtain ⟨b, hb, byRow⟩ := List.getElem_of_mem mem
          have read : tail[b]? = some y := by simpa [List.getElem?_eq_getElem hb] using congrArg some byRow
          exact ⟨0, b + 1, hd, y, Nat.zero_lt_succ _, rfl, read, reply, fy⟩
        | succ i =>
          obtain ⟨a, b, x, y, lt, lx, ry, fx, fy⟩ := ih (Nat.lt_of_succ_lt_succ order) readLeft readRight
          exact ⟨a + 1, b + 1, x, y, Nat.succ_lt_succ lt, lx, ry, fx, fy⟩

private theorem direct_draw_return {A : ABI} {p : Nat} {owner : Activation p} {l : Label A p}
    {arg : Generated.Arg DrawSite} {answer : Generated.Reply DrawSite} {ticket : Nat}
    (read : directReply owner l = some ⟨DrawSite, arg, answer, ticket⟩) :
    l.drawEvent =
      some (.returned ⟨⟨owner.lane, owner.ticket, ⟨ticket⟩, arg⟩, replyDraw answer⟩) := by
  obtain ⟨act, obs⟩ := l
  cases obs <;> simp only [directReply, reduceCtorEq] at read
  case returnSite reply =>
    split at read
    · rename_i same
      subst act
      cases Option.some.inj read
      rfl
    · cases read

theorem cursorFor_draw_positions {A : ABI} {p : Nat} (owner : Activation p) (labels : List (Label A p))
    {i j : Nat} (order : i < j)
    {argL argR : Generated.Arg DrawSite} {answerL answerR : Generated.Reply DrawSite}
    {ticketL ticketR : Nat}
    (left : (cursorFor owner labels)[i]? = some ⟨DrawSite, argL, answerL, ticketL⟩)
    (right : (cursorFor owner labels)[j]? = some ⟨DrawSite, argR, answerR, ticketR⟩) :
    ∃ a b : Nat, a < b ∧
      (labels.map Label.drawEvent)[a]? =
        some (some (.returned ⟨⟨owner.lane, owner.ticket, ⟨ticketL⟩, argL⟩, replyDraw answerL⟩)) ∧
      (labels.map Label.drawEvent)[b]? =
        some (some (.returned ⟨⟨owner.lane, owner.ticket, ⟨ticketR⟩, argR⟩, replyDraw answerR⟩)) := by
  obtain ⟨a, b, x, y, ordered, atX, atY, replyX, replyY⟩ :=
    filterMap_two_positions (directReply owner) labels order left right
  refine ⟨a, b, ordered, ?_, ?_⟩
  · rw [List.getElem?_map, atX, Option.map_some, direct_draw_return replyX]
  · rw [List.getElem?_map, atY, Option.map_some, direct_draw_return replyY]

end Leap.Host.Occurrence
