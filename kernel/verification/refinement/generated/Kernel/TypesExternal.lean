-- Reviewed external type interface for `Kernel.Types`.
-- Pure foreign library types are linked from `KernelModel.*Types` before `Kernel.Types` elaborates.
-- Raw Aeneas template is preserved separately in `TypesExternal_Template.lean`.
module
public import Aeneas
public import KernelModel.BigUintTypes
public import KernelModel.StdTypes
public import KernelModel.CollectionsTypes
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error


/-! ### Remaining external types -/

/-- [core::mem::alignment::Alignment]
    Source: '/rustc/library/core/src/mem/alignment.rs', lines 17:0-17:20
    Name pattern: [core::mem::alignment::Alignment]
    Visibility: public -/
@[rust_type "core::mem::alignment::Alignment"]
axiom core.mem.alignment.Alignment : Type

/-- [core::cell::Cell]
    Source: '/rustc/library/core/src/cell.rs', lines 315:0-315:26
    Name pattern: [core::cell::Cell]
    Visibility: public -/
@[rust_type "core::cell::Cell"]
axiom core.cell.Cell (T : Type _) : Type


/-- [std::sync::once_lock::OnceLock]
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 109:0-109:22
    Name pattern: [std::sync::once_lock::OnceLock]
    Visibility: public
    A once-cell is named by its host cell; its content is not part of the value. -/
@[rust_type "std::sync::once_lock::OnceLock"]
structure std.sync.once_lock.OnceLock (T : Type) : Type where
  cell : Nat

/-- [std::sync::poison::mutex::Mutex]
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 227:0-227:27
    Name pattern: [std::sync::poison::mutex::Mutex]
    Visibility: public
    A mutex is named by its host cell and remembers the value it was created with. -/
@[rust_type "std::sync::poison::mutex::Mutex"]
structure std.sync.poison.mutex.Mutex (T : Type) : Type where
  cell : Nat
  init : T

/-- [std::sync::poison::mutex::MutexGuard]
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 277:0-277:41
    Name pattern: [std::sync::poison::mutex::MutexGuard]
    Visibility: public
    A guard is the holder's view: the cell it holds and the protected value as the holder has it. -/
@[rust_type "std::sync::poison::mutex::MutexGuard"]
structure std.sync.poison.mutex.MutexGuard (T : Type) : Type where
  cell : Nat
  val : T

/-- [std::sync::poison::PoisonError]
    Source: '/rustc/library/std/src/sync/poison.rs', lines 194:0-194:25
    Name pattern: [std::sync::poison::PoisonError]
    Visibility: public -/
@[rust_type "std::sync::poison::PoisonError"]
structure std.sync.poison.PoisonError (T : Type) : Type where
  inner : T

/-- [core::sync::atomic::private::Align1]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 261:4-261:24
    Name pattern: [core::sync::atomic::private::Align1]
    Visibility: public -/
@[rust_type "core::sync::atomic::private::Align1"]
axiom core.sync.atomic.private.Align1 (T : Type _) : Type

/-- [core::sync::atomic::private::Align8]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 270:4-270:24
    Name pattern: [core::sync::atomic::private::Align8]
    Visibility: public -/
@[rust_type "core::sync::atomic::private::Align8"]
axiom core.sync.atomic.private.Align8 (T : Type _) : Type

/-- [core::sync::atomic::Atomic]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 384:0-384:37
    Name pattern: [core::sync::atomic::Atomic]
    Visibility: public
    An atomic is named by its host cell and remembers the value it was created with. -/
@[rust_type "core::sync::atomic::Atomic"]
structure core.sync.atomic.Atomic (T : Type) (Clause0_Storage : Type) : Type where
  /-- The host cell the atomic is. -/
  cell : Nat
  /-- The value it was created with, which its cell holds until the first write. -/
  init : T

/-- [leap_kernel::limits::CancelToken]
    Source: 'src/limits.rs', lines 36:0-36:51
    A check's cancellation flag: the `&'static AtomicBool` it polls. -/
structure limits.CancelToken : Type where
  flag : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)

/-- [std::sync::mpsc::Sender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 340:0-340:20
    Name pattern: [std::sync::mpsc::Sender]
    Visibility: public
    A channel end is named by the host's endpoint (`WorkerHeap`); the values sent live in the channel's cell. -/
@[rust_type "std::sync::mpsc::Sender"]
structure std.sync.mpsc.Sender (T : Type _) : Type where
  endpoint : Nat

/-- [std::sync::mpsc::Receiver]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 181:0-181:22
    Name pattern: [std::sync::mpsc::Receiver]
    Visibility: public
    A channel end is named by the host's endpoint (`WorkerHeap`); the values sent live in the channel's cell. -/
@[rust_type "std::sync::mpsc::Receiver"]
structure std.sync.mpsc.Receiver (T : Type _) : Type where
  endpoint : Nat

/-- [std::sync::mpsc::SyncSender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 399:0-399:24
    Name pattern: [std::sync::mpsc::SyncSender]
    Visibility: public -/
@[rust_type "std::sync::mpsc::SyncSender"]
axiom std.sync.mpsc.SyncSender (T : Type _) : Type

/-- [std::thread::local::LocalKey]
    Source: '/rustc/library/std/src/thread/local.rs', lines 115:0-115:31
    Name pattern: [std::thread::local::LocalKey]
    Visibility: public
    A thread-local key is named by the host's key; each thread reads its own cell of it. -/
@[rust_type "std::thread::local::LocalKey"]
structure std.thread.local.LocalKey.{u} (T : Type u) : Type where
  key : Nat

/-- The handle of a caller's image backing (`flat::mapped::Mapped`, opaque): what the backing's `AsRef` gives, which
does not change while the handle lives. -/
structure flat.mapped.Mapped where
  bytes : Result (Slice Std.U8)

/-- [std::thread::builder::Builder]: a thread's name and stack size, if set. -/
@[rust_type "std::thread::builder::Builder"]
structure std.thread.builder.Builder where
  threadName : Option String
  stackSize : Option Std.Usize

/-- [std::thread::join_handle::JoinHandle]: the started thread, named by its host lane. -/
@[rust_type "std::thread::join_handle::JoinHandle"]
structure std.thread.join_handle.JoinHandle (T : Type _) where
  lane : Nat

/-- A Unix path is its bytes. -/
@[rust_type "std::path::Path"]
structure std.path.Path where
  bytes : List Std.U8

@[rust_type "std::path::PathBuf"]
structure std.path.PathBuf where
  bytes : List Std.U8

/-- An open file, named by the host's handle (`CellState.files`). -/
@[rust_type "std::fs::File"]
structure std.fs.File where
  handle : Nat

/-- A buffered writer over `inner`, whose pending bytes the host keeps under `buffer` (`CellState.files`). -/
@[rust_type "alloc::io::buffered::bufwriter::BufWriter"]
structure alloc.io.buffered.bufwriter.BufWriter (W : Type _) where
  inner : W
  buffer : Nat

@[rust_type "alloc::io::buffered::IntoInnerError"]
structure alloc.io.buffered.IntoInnerError (W : Type _) where
  writer : W
  error : core.io.error.Error

/-- The flags of `std::fs::OpenOptions`. -/
@[rust_type "std::fs::OpenOptions"]
structure std.fs.OpenOptions where
  readFlag : Bool
  writeFlag : Bool
  appendFlag : Bool
  truncateFlag : Bool
  createFlag : Bool
  createNewFlag : Bool

/-- A verifier session is a handle passed between host calls. Only the host supplies handles. -/
structure vlean.verifier.transport.Session where
  private mk ::
  private token : Nat
