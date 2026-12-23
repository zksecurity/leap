module

public import LeapRefinement.Host.ArcCells

/-! Typed cells for the pool task and worker result channels in checkers.rs. -/

@[expose] public section

open Aeneas Aeneas.Std Kernel

namespace Leap.Host

abbrev WorkerValue := core.result.Result Unit (Usize × error_ast.Error error.Diagnostic) ×
  nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)

/-- The pool's two channels: tasks to a checking thread, and a work's result back to its handle. -/
inductive MessageKind where
  | task | result
  deriving DecidableEq

/-- The Rust value a channel of each kind carries. -/
abbrev MessageKind.Msg : MessageKind → Type
  | .task => Kernel.parse.checkers.Task
  | .result => WorkerValue

/-- What a checking thread runs: the start closure `spawn` moves to it, and the pool it serves. -/
abbrev ThreadStart := Kernel.parse.checkers.Checkers.start.closure × Kernel.parse.checkers.Checkers

inductive EndRole where
  | sender | receiver
  deriving DecidableEq

/-- The cancellation location is captured with the limits. Its stream is supplied at each checking attempt. -/
structure ScopedLimits (p : Nat) where
  heartbeats : U64
  depth : U32
  cancel : Flag p

def ScopedLimits.initial (p : Nat) : ScopedLimits p := ⟨core.num.U64.MAX, 0#u32, .never⟩

def ScopedLimits.withLimits {p : Nat} (heartbeats : U64) (depth : U32) (flag : Flag p) :
    ScopedLimits p :=
  ⟨if heartbeats = 0#u64 then core.num.U64.MAX else heartbeats, depth, flag⟩

structure ThreadLocal (p : Nat) where
  limits : ScopedLimits p
  guards : List (ResourceId p .scope)

/-- A guard owns the limits to restore on the lane that installed it. -/
structure LimitsGuard (p : Nat) where
  lane : ResourceId p .lane
  saved : ScopedLimits p

inductive ArenaVector where
  | level | name | nameKey | packed | pair | levelArgs | wideMasks | nats | strs | byteArrays

abbrev ArenaVector.Element : ArenaVector → Type
  | .level => level_ast.Univ
  | .name => alloc.sync.Arc Str
  | .nameKey => env.NameKey
  | .packed => scope_backend.PackedNode
  | .pair => Array U32 2#usize
  | .levelArgs => U32
  | .wideMasks => U64
  | .nats => alloc.sync.Arc num_bigint.biguint.BigUint
  | .strs => alloc.sync.Arc String
  | .byteArrays => alloc.sync.Arc (alloc.vec.Vec U8)

/-- The channel tag and endpoint role are checked on every use of its nominal ID. -/
inductive WorkerCell : IdKind → Type where
  | fifo (type : MessageKind) : WorkerCell .channel
  | endpoint (type : MessageKind) (role : EndRole) : WorkerCell .endpoint
  | progress : WorkerCell .slot
  | threadLocal : WorkerCell .lane
  | restoreLimits : WorkerCell .scope
  | externalFlag : WorkerCell .flag
  | arc (k : OpeningArc) : WorkerCell .allocation
  | vector (k : ArenaVector) : WorkerCell .allocation

def WorkerCell.Value (p : Nat) : {k : IdKind} → WorkerCell k → Type
  | _, .fifo kind => Channel p kind.Msg
  | _, .endpoint .. => ResourceId p .channel
  | _, .progress => ResourceId p .invocation × parse.Progress
  | _, .threadLocal => ThreadLocal p
  | _, .restoreLimits => LimitsGuard p
  | _, .externalFlag => Bool
  | _, .arc k => ArcCell p k.Value
  | _, .vector _ => Usize

abbrev workerCells (p : Nat) : CellSignature := ⟨WorkerCell, WorkerCell.Value p⟩
abbrev WorkerHeap (p : Nat) := Heap p (workerCells p)

namespace WorkerHeap

variable {p : Nat}

def createChannel (h : WorkerHeap p) (kind : MessageKind) :
    ResourceId p .channel × ResourceId p .endpoint × ResourceId p .endpoint × WorkerHeap p :=
  let tx : ResourceId p .endpoint := ⟨h.next .endpoint⟩
  let rx : ResourceId p .endpoint := ⟨h.next .endpoint + 1⟩
  let (channel, h) := h.allocate .channel (.fifo kind) ⟨some rx, [tx], []⟩
  let (sender, h) := h.allocate .endpoint (.endpoint kind .sender) channel
  let (receiver, h) := h.allocate .endpoint (.endpoint kind .receiver) channel
  (channel, sender, receiver, h)

def fifo (kind : MessageKind) (c : ResourceId p .channel) : CellKey p (workerCells p) :=
  ⟨.channel, c, .fifo kind⟩

def endpoint (kind : MessageKind) (role : EndRole) (e : ResourceId p .endpoint) :
    CellKey p (workerCells p) := ⟨.endpoint, e, .endpoint kind role⟩

noncomputable def cloneSender (h : WorkerHeap p) (kind : MessageKind) (sender : ResourceId p .endpoint) :
    Option (ResourceId p .endpoint × WorkerHeap p) := do
  let channel ← h.read (endpoint kind .sender sender)
  let c ← h.read (fifo kind channel)
  let (fresh, allocated) := h.allocate .endpoint (.endpoint kind .sender) channel
  let c' ← c.cloneSender sender fresh
  let updated ← allocated.replace (fifo kind channel) c'
  return (fresh, updated)

noncomputable def send (h : WorkerHeap p) (kind : MessageKind) (sender : ResourceId p .endpoint)
    (position : Nat) (value : kind.Msg) : Option (Except kind.Msg Unit × WorkerHeap p) := do
  let channel ← h.read (endpoint kind .sender sender)
  let c ← h.read (fifo kind channel)
  let (reply, c') ← c.send sender position value
  let h' ← h.replace (fifo kind channel) c'
  return (reply, h')

noncomputable def receive (h : WorkerHeap p) (kind : MessageKind) (receiver : ResourceId p .endpoint) :
    Option (Option (Sent kind.Msg) × WorkerHeap p) := do
  let channel ← h.read (endpoint kind .receiver receiver)
  let c ← h.read (fifo kind channel)
  let (reply, c') ← c.receive receiver
  let h' ← h.replace (fifo kind channel) c'
  return (reply, h')

noncomputable def dropEnd (h : WorkerHeap p) (kind : MessageKind) (role : EndRole)
    (id : ResourceId p .endpoint) : Option (List (Sent kind.Msg) × WorkerHeap p) := do
  let (channel, h') ← h.remove (endpoint kind role id)
  let c ← h'.read (fifo kind channel)
  let (toDrop, c') ← match role with
    | .sender => do let c' ← c.dropSender id; pure ([], c')
    | .receiver => c.dropReceiver id
  let out ← h'.replace (fifo kind channel) c'
  return (toDrop, out)

/-- A returning receive identifies the live endpoint, its concrete FIFO and the send being read. -/
theorem receive_cells {h rest : WorkerHeap p} {kind rx message}
    (recv : h.receive kind rx = some (message, rest)) :
    ∃ id c out, h.read (endpoint kind .receiver rx) = some id ∧
      h.read (fifo kind id) = some c ∧ c.receive rx = some (message, out) ∧
      rest.read (fifo kind id) = some out := by
  unfold receive at recv
  obtain ⟨id, endpointAt, recv⟩ := Option.bind_eq_some_iff.mp recv
  obtain ⟨c, channelAt, recv⟩ := Option.bind_eq_some_iff.mp recv
  obtain ⟨⟨msg, out⟩, received, recv⟩ := Option.bind_eq_some_iff.mp recv
  obtain ⟨h', wrote, recv⟩ := Option.bind_eq_some_iff.mp recv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj recv)
  exact ⟨id, c, out, endpointAt, channelAt, received, Heap.read_after_replace wrote⟩

theorem createChannel_fresh (h : WorkerHeap p) (kind : MessageKind) (fresh : h.Fresh) :
    (createChannel h kind).2.2.2.Fresh :=
  Heap.allocate_fresh (Heap.allocate_fresh (Heap.allocate_fresh fresh _ _ _) _ _ _) _ _ _

end WorkerHeap
end Leap.Host
