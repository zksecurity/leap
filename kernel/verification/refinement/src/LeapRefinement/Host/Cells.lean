module

public import LeapRefinement.Host.Atomic

/-! Local transitions of the channel and mutex cells in the process resource log. -/

@[expose] public section

namespace Leap.Host

/-- The send position identifies both the moved value and the synchronization edge. -/
structure Sent (α : Type) where
  position : Nat
  value : α

structure Channel (p : Nat) (α : Type) where
  receiver : Option (ResourceId p .endpoint)
  senders : List (ResourceId p .endpoint)
  queue : List (Sent α)

namespace Channel

variable {p : Nat} {α : Type}

def create (tx rx : ResourceId p .endpoint) : Option (Channel p α) :=
  if tx = rx then none else some ⟨some rx, [tx], []⟩

def cloneSender (c : Channel p α) (tx fresh : ResourceId p .endpoint) : Option (Channel p α) := do
  guard (tx ∈ c.senders ∧ fresh ∉ c.senders ∧ c.receiver ≠ some fresh)
  return { c with senders := fresh :: c.senders }

def dropSender (c : Channel p α) (tx : ResourceId p .endpoint) : Option (Channel p α) := do
  guard (tx ∈ c.senders)
  return { c with senders := c.senders.erase tx }

/-- Receiver destruction moves every buffered value to the dropping continuation in FIFO order. -/
def dropReceiver (c : Channel p α) (rx : ResourceId p .endpoint) :
    Option (List (Sent α) × Channel p α) := do
  guard (c.receiver = some rx)
  return (c.queue, { c with receiver := none, queue := [] })

/-- An invalid endpoint has no transition. A disconnected send returns the original capture. -/
def send (c : Channel p α) (tx : ResourceId p .endpoint) (atEvent : Nat) (value : α) :
    Option (Except α Unit × Channel p α) := do
  guard (tx ∈ c.senders)
  if c.receiver.isSome then
    return (.ok (), { c with queue := c.queue ++ [⟨atEvent, value⟩] })
  else
    return (.error value, c)

def receive (c : Channel p α) (rx : ResourceId p .endpoint) : Option (Option (Sent α) × Channel p α) :=
  if c.receiver = some rx then
    match c.queue with
    | message :: rest => some (some message, { c with queue := rest })
    | [] => if c.senders.isEmpty then some (none, c) else none
  else none

theorem receive_message {c out : Channel p α} {rx : ResourceId p .endpoint} {m : Sent α} :
    c.receive rx = some (some m, out) ↔
      c.receiver = some rx ∧ ∃ rest, c.queue = m :: rest ∧ out = { c with queue := rest } := by
  cases c with
  | mk receiver senders queue =>
    by_cases h : receiver = some rx
    · subst receiver
      cases queue with
      | nil => cases senders <;> simp [receive]
      | cons hd tl =>
        simp only [receive, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          true_and]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨tl, ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [receive, h]

theorem receive_disconnected {c out : Channel p α} {rx : ResourceId p .endpoint} :
    c.receive rx = some (none, out) ↔
      c.receiver = some rx ∧ c.queue = [] ∧ c.senders = [] ∧ out = c := by
  cases c with
  | mk receiver senders queue =>
    by_cases h : receiver = some rx
    · subst receiver
      cases queue <;> cases senders <;> simp [receive, eq_comm]
    · simp [receive, h]

end Channel

/-- A `std::sync::Mutex` cell. `holder` records the owning activation `(lane, ticket)` and whether it was
already unwinding on entry. Holder-by-activation is justified by `kernel/verification/aeneas/check-guard-drops.py:11-25`:
no aggregate, closure or generic callee may own a `MutexGuard`, so a guard cannot cross a site boundary. -/
structure Mutex (p : Nat) (α : Type) where
  value : α
  holder : Option ((ResourceId p .lane × ResourceId p .invocation) × Bool)
  poisoned : Bool
  lastRelease : Option Nat

namespace Mutex

variable {p : Nat} {α : Type}

def acquire (m : Mutex p α) (owner : ResourceId p .lane × ResourceId p .invocation) (panicking : Bool) :
    Option ((Bool × α) × Mutex p α) := do
  guard m.holder.isNone
  return ((m.poisoned, m.value), { m with holder := some (owner, panicking) })

def release (m : Mutex p α) (owner : ResourceId p .lane × ResourceId p .invocation) (atEvent : Nat) (panicking : Bool)
    (value : α) : Option (Mutex p α) := do
  let (holder, onEntry) ← m.holder
  guard (holder = owner)
  return ⟨value, none, m.poisoned || (!onEntry && panicking), some atEvent⟩

end Mutex

/-- The checked successor returned by the process's relaxed fetch-update. -/
def drawCheckpoint (counter : UInt64) : Option UInt64 × UInt64 :=
  if counter.toNat = UInt64.size - 1 then (none, counter)
  else (some (counter + 1), counter + 1)

theorem drawCheckpoint_exhausted (counter : UInt64) :
    (drawCheckpoint counter).1 = none ↔ counter.toNat = UInt64.size - 1 := by
  unfold drawCheckpoint
  split <;> simp_all

theorem drawCheckpoint_success {counter owner next : UInt64}
    (h : drawCheckpoint counter = (some owner, next)) :
    owner = next ∧ owner.toNat = counter.toNat + 1 := by
  unfold drawCheckpoint at h
  split at h
  · cases h
  · rename_i room
    cases h
    refine ⟨rfl, ?_⟩
    rw [UInt64.toNat_add]
    change (counter.toNat + 1) % UInt64.size = counter.toNat + 1
    have := counter.toNat_lt_size
    exact Nat.mod_eq_of_lt (by omega)

end Leap.Host
