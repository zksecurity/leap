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
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-! ### Remaining external types (16 of 41 template types) -/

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

/-- [leap_kernel::storage::packed::HashSlots]
    Source: 'src/storage/packed.rs', lines 119:0-119:34 -/
axiom storage.packed.HashSlots : Type

/-- [leap_kernel::storage::packed::Pages]
    Source: 'src/storage/packed.rs', lines 24:0-31:1 -/
axiom storage.packed.Pages (T : Type _) : Type

/-- [leap_kernel::flat::Image]
    Source: 'src/flat.rs', lines 60:0-63:1
    Visibility: public -/
axiom flat.Image : Type

/-- [leap_kernel::limits::CancelToken]
    Source: 'src/limits.rs', lines 36:0-36:51 -/
axiom limits.CancelToken : Type

/-- [leap_kernel::parse::checkers::Handle]
    Source: 'src/parse/checkers.rs', lines 10:0-10:41
    Visibility: public -/
axiom parse.checkers.Handle (T : Type _) : Type

/-- [leap_kernel::storage::packed::MappedArtifactRows]
    Source: 'src/storage/packed.rs', lines 132:0-141:1 -/
axiom storage.packed.MappedArtifactRows : Type

/-- [std::sync::once_lock::OnceLock]
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 109:0-109:22
    Name pattern: [std::sync::once_lock::OnceLock]
    Visibility: public -/
@[rust_type "std::sync::once_lock::OnceLock"]
axiom std.sync.once_lock.OnceLock (T : Type _) : Type

/-- [std::sync::poison::mutex::Mutex]
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 227:0-227:27
    Name pattern: [std::sync::poison::mutex::Mutex]
    Visibility: public -/
@[rust_type "std::sync::poison::mutex::Mutex"]
axiom std.sync.poison.mutex.Mutex (T : Type _) : Type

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
    Visibility: public -/
@[rust_type "core::sync::atomic::Atomic"]
axiom core.sync.atomic.Atomic (T : Type _) (Clause0_Storage : Type _) : Type

/-- [std::sync::mpsc::Receiver]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 181:0-181:22
    Name pattern: [std::sync::mpsc::Receiver]
    Visibility: public -/
@[rust_type "std::sync::mpsc::Receiver"]
axiom std.sync.mpsc.Receiver (T : Type _) : Type

/-- [std::sync::mpsc::SyncSender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 399:0-399:24
    Name pattern: [std::sync::mpsc::SyncSender]
    Visibility: public -/
@[rust_type "std::sync::mpsc::SyncSender"]
axiom std.sync.mpsc.SyncSender (T : Type _) : Type

/-- [std::thread::local::LocalKey]
    Source: '/rustc/library/std/src/thread/local.rs', lines 115:0-115:31
    Name pattern: [std::thread::local::LocalKey]
    Visibility: public -/
@[rust_type "std::thread::local::LocalKey"]
axiom std.thread.local.LocalKey (T : Type _) : Type
