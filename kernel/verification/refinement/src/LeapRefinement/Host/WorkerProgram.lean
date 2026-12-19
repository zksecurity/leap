module

public import LeapRefinement.Host.Generated.Bodies
public import LeapRefinement.Host.Runtime

/-! Entry code for a checking thread: the derived core of the start closure `spawn` moves to it, which serves the
thread's task queue. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Leap.Host.Generated

noncomputable def threadEntryCode {A : ABI} (start : ThreadStart) : EntryCode (Entry.thread (A := A) start) :=
  ⟨_, Body.Kernel.parse.checkers.Checkers.start.closure.Insts.CoreOpsFunctionFnOnceTupleCheckersTuple.call_once
    start.1 start.2, id⟩

/-- Entry code for the pinned `Staged::drop` unwinding child activation (`snapshot.rs:102-108`), invoked on an
unsettled staging path (`settled := false`). -/
noncomputable def stagedDropEntryCode {A : ABI} (path : std.path.PathBuf) :
    EntryCode (Entry.stagedDrop (A := A) path) :=
  ⟨_, Body.Kernel.snapshot.Staged.Insts.CoreOpsDropDrop.drop ⟨path, false⟩, fun _ => ⟨path, false⟩⟩

end Leap.Host.Occurrence
