module

public import LeapRefinement.Host.FileRows

/-!
# Controls of the file rows: a successful `rename` and `remove_file`

POSIX `rename`: when the two names already name the same file, the call succeeds and does nothing else; otherwise the
new name takes the old name's file, the old name goes, and open handles are untouched. POSIX `unlink`: the name goes,
and its file and the handles open on it stay; a name that is not bound is no success. Writing no bytes changes
nothing: not through a handle past the end of its file, nor through an appending handle.
-/

noncomputable section
open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated

namespace Leap.Host.FileRowsControls

def pa : std.path.PathBuf := ⟨[97#u8]⟩
def pb : std.path.Path := ⟨[98#u8, 98#u8]⟩

/-- One file, inode 0, under both names (`a` and `bb`). -/
def linked : FileState :=
  ⟨fun q => if q.length = 1 ∨ q.length = 2 then some 0 else none, fun i => if i = 0 then some [] else none,
    fun _ => none, fun _ => none, 1, 0, 0⟩

-- Two names of one file: success, nothing changed.
example : FileEffect .fsRename (pa, pb) (core.result.Result.Ok ()) linked linked := by
  unfold FileEffect
  exact ⟨0, by simp [linked, pa], by rw [ite_eq_left (by simp [linked, pb])]⟩

/-- `linked` with the source name dropped. -/
def dropped : FileState := { linked with paths := fun q => if q.length = 1 then none else linked.paths q }

-- From two names of one file, a success that drops the source name is not a row.
example : ¬ FileEffect .fsRename (pa, pb) (core.result.Result.Ok ()) linked dropped := by
  unfold FileEffect
  rintro ⟨i, hi, he⟩
  simp [linked, pa] at hi
  subst hi
  rw [ite_eq_left (by simp [linked, pb])] at he
  have := congrArg (fun fs => fs.paths pa.bytes) he
  simp [dropped, linked, pa] at this

/-- Two files under the two names, and a handle open on the second. -/
def apart : FileState :=
  ⟨fun q => if q.length = 1 then some 0 else if q.length = 2 then some 1 else none,
    fun i => if i < 2 then some [] else none, fun h => if h = 0 then some ⟨1, 0, false⟩ else none, fun _ => none,
    2, 1, 0⟩

/-- `apart` after the rename: the new name takes the old name's file, and the old name goes. -/
def replaced : FileState :=
  { apart with paths := fun q => if q = pb.bytes then some 0 else if q = pa.bytes then none else apart.paths q }

-- An ordinary replacement across two files.
example : FileEffect .fsRename (pa, pb) (core.result.Result.Ok ()) apart replaced := by
  unfold FileEffect
  exact ⟨0, by simp [apart, pa], by rw [ite_eq_right (by simp [apart, pb])]; rfl⟩

-- The handle open on the replaced file stays open.
example : replaced.handles 0 = some ⟨1, 0, false⟩ := rfl

/-- `apart` after unlinking `bb`: the name goes. -/
def unlinked : FileState := { apart with paths := fun q => if q = pb.bytes then none else apart.paths q }

def pbb : std.path.PathBuf := ⟨[98#u8, 98#u8]⟩

-- Removing the second name.
example : FileEffect .removeFile pbb (core.result.Result.Ok ()) apart unlinked := by
  unfold FileEffect
  exact ⟨by simp [apart, pbb], rfl⟩

-- Its file and the handle open on it stay.
example : unlinked.inodes 1 = some [] ∧ unlinked.handles 0 = some ⟨1, 0, false⟩ := ⟨rfl, rfl⟩

-- Removing a name that is not bound is no success.
example : ¬ FileEffect .removeFile ⟨[99#u8, 99#u8, 99#u8]⟩ (core.result.Result.Ok ()) apart apart := by
  unfold FileEffect
  rintro ⟨bound, -⟩
  simp [apart] at bound

/-- An empty file under one handle at offset 3, past its end, and another, appending, at offset 0. -/
def past : FileState :=
  ⟨fun _ => none, fun i => if i = 0 then some [] else none,
    fun h => if h = 0 then some ⟨0, 3, false⟩ else if h = 1 then some ⟨0, 0, true⟩ else none, fun _ => none, 1, 2, 0⟩

-- No bytes written past the end: nothing changes.
example : FileState.write past past 0 [] := ⟨_, _, rfl, rfl, by simp⟩

-- No bytes written past the end pads no zeros.
example : ¬ FileState.write past { past with inodes := fun i => if i = 0 then some [0#u8, 0#u8, 0#u8] else none } 0 [] := by
  rintro ⟨fh, content, hh, hc, e⟩
  rw [ite_eq_left rfl] at e
  have := congrArg (fun fs => fs.inodes 0) e
  simp [past] at this

-- No bytes written through the appending handle: its offset stays.
example : FileState.write past past 1 [] := ⟨_, _, rfl, rfl, by simp⟩

end Leap.Host.FileRowsControls
