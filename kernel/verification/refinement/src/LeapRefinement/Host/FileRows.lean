module

public import LeapRefinement.Host.Instructions

/-!
# Files: the general `std::fs` rows and `BufWriter`'s contract

A process sees the filesystem as path bindings to inodes, the inodes' contents, its open handles and the pending
buffers of its `BufWriter`s. A site's `Ok` reply moves this state as std documents the call. A failed `open` changes
nothing (POSIX `open`: on failure no file is created or modified; `create_new` is `O_CREAT | O_EXCL`, atomic). Another
`Err` reply may leave the handle, inode, path and buffer it was called on in any state and changes nothing else, nor
allocates an inode, handle or buffer.

Other programs change the same filesystem between this process's calls: they write into or replace an inode's bytes,
create a file at an unbound path, unlink a path or rebind it to an inode (`FileEnvEvent`, logged as
`Observation.envFile`). An environment event changes only what it names; a creation takes the next inode. A site's row
holds whatever events come between two calls. A write another process relies on additionally needs its staging file
untouched between its creation and its rename: `ExecToConcurrentM6`'s `RenamedContentM6` clause and the relied-write
clause of `SimpleStepM6`.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Kernel

namespace Leap.Host

/-- An open file: its inode, its position, and whether it writes at the end. -/
structure FileHandle where
  inode : Nat
  pos : Nat
  append : Bool

structure FileState where
  paths : List U8 → Option Nat
  inodes : Nat → Option (List U8)
  handles : Nat → Option FileHandle
  /-- A `BufWriter`'s pending bytes, with the handle they go to. -/
  buffers : Nat → Option (Nat × List U8)
  nextInode : Nat
  nextHandle : Nat
  nextBuffer : Nat

namespace FileState

/-- No path, inode, handle or buffer. -/
def empty : FileState := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, 0, 0, 0⟩

/-- The counters are fresh: no inode, handle or buffer at or above its counter exists, and every path, handle and
buffer refers to an inode or handle below its counter. So an allocation at a counter never meets a live number. -/
def Fresh (fs : FileState) : Prop :=
  (∀ i, fs.nextInode ≤ i → fs.inodes i = none) ∧ (∀ h, fs.nextHandle ≤ h → fs.handles h = none) ∧
  (∀ b, fs.nextBuffer ≤ b → fs.buffers b = none) ∧ (∀ p i, fs.paths p = some i → i < fs.nextInode) ∧
  (∀ h fh, fs.handles h = some fh → fh.inode < fs.nextInode) ∧
  (∀ b h pending, fs.buffers b = some (h, pending) → h < fs.nextHandle)

theorem empty_fresh : empty.Fresh := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩ <;> intros <;> simp_all [empty]

/-- `data` written at `pos` of `content`: the gap past the end is zeros, later bytes are overwritten or kept. -/
def writeAt (content : List U8) (pos : Nat) (data : List U8) : List U8 :=
  let padded := content ++ List.replicate (pos - content.length) 0#u8
  padded.take pos ++ data ++ padded.drop (pos + data.length)

/-- `data` written through handle `h`: at its position, or at the end of an appending handle. Writing no bytes changes
nothing, past the end or on an appending handle alike. -/
def write (fs fs' : FileState) (h : Nat) (data : List U8) : Prop :=
  ∃ fh content, fs.handles h = some fh ∧ fs.inodes fh.inode = some content ∧
    if data = [] then fs' = fs else
    let at_ := if fh.append then content.length else fh.pos
    fs' = { fs with
      inodes := fun i => if i = fh.inode then some (writeAt content at_ data) else fs.inodes i
      handles := fun j => if j = h then some { fh with pos := at_ + data.length } else fs.handles j }

/-- A buffer's first `k` pending bytes written to its handle. -/
def flushPrefix (fs fs' : FileState) (b k : Nat) : Prop :=
  ∃ h pending mid, fs.buffers b = some (h, pending) ∧ k ≤ pending.length ∧ write fs mid h (pending.take k) ∧
    fs' = { mid with buffers := fun c => if c = b then some (h, pending.drop k) else fs.buffers c }

/-- A buffer's pending bytes all written to its handle. -/
def flushAll (fs fs' : FileState) (b : Nat) : Prop :=
  ∃ h pending, fs.buffers b = some (h, pending) ∧ flushPrefix fs fs' b pending.length

theorem Fresh.inode_lt {fs : FileState} (hf : fs.Fresh) {i : Nat} {c : List U8} (e : fs.inodes i = some c) :
    i < fs.nextInode :=
  Nat.lt_of_not_le fun le => by simp [hf.1 i le] at e

theorem Fresh.handle_lt {fs : FileState} (hf : fs.Fresh) {h : Nat} {fh : FileHandle} (e : fs.handles h = some fh) :
    h < fs.nextHandle :=
  Nat.lt_of_not_le fun le => by simp [hf.2.1 h le] at e

theorem Fresh.buffer_lt {fs : FileState} (hf : fs.Fresh) {b : Nat} {x : Nat × List U8} (e : fs.buffers b = some x) :
    b < fs.nextBuffer :=
  Nat.lt_of_not_le fun le => by simp [hf.2.2.1 b le] at e

theorem write_fresh {fs fs' : FileState} {h : Nat} {data : List U8} (hf : fs.Fresh) (w : write fs fs' h data) :
    fs'.Fresh := by
  obtain ⟨fh, content, hh, hc, e⟩ := w
  split at e
  · subst e; exact hf
  subst e
  have hfi : fh.inode < fs.nextInode := hf.2.2.2.2.1 h fh hh
  have hlt := hf.handle_lt hh
  refine ⟨fun i le => ?_, fun j le => ?_, hf.2.2.1, hf.2.2.2.1, fun j fh' e => ?_, hf.2.2.2.2.2⟩
  · dsimp only at le ⊢
    split
    · omega
    · exact hf.1 i le
  · dsimp only at le ⊢
    split
    · omega
    · exact hf.2.1 j le
  · dsimp only at e ⊢
    split at e
    · cases e; exact hfi
    · exact hf.2.2.2.2.1 j fh' e

/-- A write moves no counter. -/
theorem write_counters {fs fs' : FileState} {h : Nat} {data : List U8} (w : write fs fs' h data) :
    fs'.nextHandle = fs.nextHandle ∧ fs'.nextBuffer = fs.nextBuffer := by
  obtain ⟨_, _, _, _, e⟩ := w
  split at e <;> subst e <;> exact ⟨rfl, rfl⟩

theorem flushPrefix_fresh {fs fs' : FileState} {b k : Nat} (hf : fs.Fresh) (f : flushPrefix fs fs' b k) :
    fs'.Fresh := by
  obtain ⟨h, pending, mid, hb, _, w, rfl⟩ := f
  have hm := write_fresh hf w
  obtain ⟨sameHandle, sameBuffer⟩ := write_counters w
  have hbl := hf.buffer_lt hb
  have hhl := hf.2.2.2.2.2 b h pending hb
  refine ⟨hm.1, hm.2.1, fun c le => ?_, hm.2.2.2.1, hm.2.2.2.2.1, fun c h' pending' e => ?_⟩
  · dsimp only at le ⊢
    rw [sameBuffer] at le
    split
    · omega
    · exact hf.2.2.1 c le
  · dsimp only at e ⊢
    rw [sameHandle]
    split at e
    · cases e; exact hhl
    · exact hf.2.2.2.2.2 c h' pending' e

theorem flushAll_fresh {fs fs' : FileState} {b : Nat} (hf : fs.Fresh) (f : flushAll fs fs' b) : fs'.Fresh :=
  let ⟨_, _, _, f⟩ := f
  flushPrefix_fresh hf f

/-- `fs'` differs from `fs` at most at the listed paths, inodes, handles and buffers, and allocates no inode, handle
or buffer: an error row reuses no live number. -/
def agreeExcept (fs fs' : FileState) (paths : List (List U8)) (inodes handles buffers : List Nat) : Prop :=
  (∀ p, p ∉ paths → fs'.paths p = fs.paths p) ∧ (∀ i, i ∉ inodes → fs'.inodes i = fs.inodes i) ∧
  (∀ h, h ∉ handles → fs'.handles h = fs.handles h) ∧ (∀ b, b ∉ buffers → fs'.buffers b = fs.buffers b) ∧
  fs'.nextInode = fs.nextInode ∧ fs'.nextHandle = fs.nextHandle ∧ fs'.nextBuffer = fs.nextBuffer

/-- The inode a handle names, if it is open. -/
def inodeOf (fs : FileState) (h : Nat) : List Nat := (fs.handles h).toList.map FileHandle.inode

/-- Preserves the inode bound to an open handle across a failing call (allowing cursor changes). -/
def sameHandleInode (fs fs' : FileState) (h : Nat) : Prop :=
  ∀ fh, fs.handles h = some fh → ∃ fh', fs'.handles h = some fh' ∧ fh'.inode = fh.inode

/-- Preserves the `(buffer → handle)` and `(handle → inode)` bindings across a failing `BufWriter` call
(allowing partial writes, cursor moves, and pending-byte changes). -/
def sameBufferBinding (fs fs' : FileState) (b h : Nat) : Prop :=
  (∀ h' p, fs.buffers b = some (h', p) → ∃ p', fs'.buffers b = some (h', p')) ∧
  sameHandleInode fs fs' h

/-- `BufWriter<File>::drop`: flushes pending bytes of buffer `b` (bound to handle `h`, whose inode is `fh.inode`)
or fails/partially flushes leaving `(h → fh.inode)` intact and touching no other path, inode, handle or buffer,
then removes buffer `b`. -/
def dropBuffer (fs fs' : FileState) (b h : Nat) : Prop :=
  ∃ pending fh mid,
    fs.buffers b = some (h, pending) ∧
    fs.handles h = some fh ∧
    (flushAll fs mid b ∨
      (agreeExcept fs mid [] [fh.inode] [h] [b] ∧ sameHandleInode fs mid h)) ∧
    fs' = { mid with buffers := fun c => if c = b then none else mid.buffers c }

theorem dropBuffer_preserves_paths {fs fs' : FileState} {b h : Nat} (hd : dropBuffer fs fs' b h) :
    fs'.paths = fs.paths := by
  obtain ⟨_, _, mid, _, _, hmid, rfl⟩ := hd
  rcases hmid with ⟨_, _, _, ⟨_, _, _, _, _, hw, rfl⟩⟩ | ⟨hagr, _⟩
  · obtain ⟨_, _, _, _, hw⟩ := hw
    split at hw <;> subst hw <;> rfl
  · funext p; exact hagr.1 p (by simp)

theorem dropBuffer_preserves_other_inodes {fs fs' : FileState} {b h i : Nat} {fh : FileHandle}
    (hh : fs.handles h = some fh) (hne : i ≠ fh.inode) (hd : dropBuffer fs fs' b h) :
    fs'.inodes i = fs.inodes i := by
  obtain ⟨pending, fh', mid, hbuf0, hh', hmid, rfl⟩ := hd
  rw [hh] at hh'; cases hh'
  rcases hmid with ⟨_, _, _, ⟨h2, _, _, hbuf, _, hw, rfl⟩⟩ | ⟨hagr, _⟩
  · rw [hbuf0] at hbuf; cases hbuf
    obtain ⟨fh2, content, hh2, _, heq⟩ := hw
    rw [hh] at hh2; cases hh2
    split at heq
    · subst heq; rfl
    · subst heq; dsimp only; rw [ite_eq_right hne]
  · exact hagr.2.1 i (by simp [hne])

/-- The position a seek moves a handle to, if it is a representable offset. -/
def seekTo (fh : FileHandle) (len : Nat) : core.io.seek.SeekFrom → Option Nat
  | .Start n => some n.val
  | .Current d => let p := (fh.pos : Int) + d.val; if 0 ≤ p ∧ p ≤ U64.max then some p.toNat else none
  | .End d => let p := (len : Int) + d.val; if 0 ≤ p ∧ p ≤ U64.max then some p.toNat else none

end FileState

open Generated FileState

/-- The effect of a file site: the reply, and the files before and after. -/
def FileEffect : (k : Site) → Arg k → Reply k → FileState → FileState → Prop
  | .processId, _, _, fs, fs' => fs' = fs
  | .fileOpen, (p, o), .Ok f, fs, fs' =>
      ∃ inode bound content,
        (if o.createNewFlag then fs.paths p.bytes = none ∧ inode = fs.nextInode ∧ bound = true ∧ content = []
         else match fs.paths p.bytes with
           | some i => inode = i ∧ bound = false ∧ ∃ c, fs.inodes i = some c ∧ content = (if o.truncateFlag then [] else c)
           | none => o.createFlag ∧ inode = fs.nextInode ∧ bound = true ∧ content = []) ∧
        f.handle = fs.nextHandle ∧
        fs' = { fs with
          paths := fun q => if q = p.bytes then some inode else fs.paths q
          inodes := fun i => if i = inode then some content else fs.inodes i
          handles := fun h => if h = fs.nextHandle then some ⟨inode, 0, o.appendFlag⟩ else fs.handles h
          nextInode := if bound then fs.nextInode + 1 else fs.nextInode
          nextHandle := fs.nextHandle + 1 }
  | .fileOpen, _, .Err _, fs, fs' => fs' = fs
  | .fileSyncAll, _, .Ok (), fs, fs' => fs' = fs
  | .fileSyncAll, f, .Err _, fs, fs' => agreeExcept fs fs' [] (fs.inodeOf f.handle) [f.handle] [] ∧ sameHandleInode fs fs' f.handle
  | .fsRename, (a, b), .Ok (), fs, fs' =>
      -- POSIX `rename`: two names of one file (the same name, or two links to the same inode) is a successful no-op.
      ∃ i, fs.paths a.bytes = some i ∧
        fs' = if fs.paths b.bytes = some i then fs else
          { fs with paths := fun q => if q = b.bytes then some i else if q = a.bytes then none else fs.paths q }
  | .fsRename, (a, b), .Err _, fs, fs' => agreeExcept fs fs' [a.bytes, b.bytes] [] [] []
  | .removeFile, p, .Ok (), fs, fs' =>
      -- POSIX `unlink`: the name goes; its file and the handles open on it stay.
      fs.paths p.bytes ≠ none ∧ fs' = { fs with paths := fun q => if q = p.bytes then none else fs.paths q }
  | .removeFile, _, .Err _, fs, fs' => fs' = fs
  | .bufNew, (_, f), w, fs, fs' =>
      w = ⟨f, fs.nextBuffer⟩ ∧ fs.handles f.handle ≠ none ∧
      fs' = { fs with
        buffers := fun c => if c = fs.nextBuffer then some (f.handle, []) else fs.buffers c
        nextBuffer := fs.nextBuffer + 1 }
  | .bufWriteAll, (w, data), (.Ok (), w'), fs, fs' =>
      w' = w ∧ ∃ h pending mid k, fs.buffers w.buffer = some (h, pending) ∧
        mid = { fs with buffers := fun c => if c = w.buffer then some (h, pending ++ data.val) else fs.buffers c } ∧
        flushPrefix mid fs' w.buffer k
  | .bufFlush, w, (.Ok (), w'), fs, fs' => w' = w ∧ flushAll fs fs' w.buffer
  | .bufSeek, (w, s), (.Ok pos, w'), fs, fs' =>
      w' = w ∧ ∃ mid h fh content, flushAll fs mid w.buffer ∧ mid.buffers w.buffer = some (h, []) ∧
        mid.handles h = some fh ∧ mid.inodes fh.inode = some content ∧
        seekTo fh content.length s = some pos.val ∧
        fs' = { mid with handles := fun j => if j = h then some { fh with pos := pos.val } else mid.handles j }
  | .bufStreamPosition, w, (.Ok pos, w'), fs, fs' =>
      w' = w ∧ fs' = fs ∧ ∃ h pending fh, fs.buffers w.buffer = some (h, pending) ∧ fs.handles h = some fh ∧
        pos.val = fh.pos + pending.length
  | .bufIntoInner, w, .Ok f, fs, fs' =>
      f = w.inner ∧ ∃ mid, flushAll fs mid w.buffer ∧
        fs' = { mid with buffers := fun c => if c = w.buffer then none else mid.buffers c }
  | .bufWriteAll, (w, _), (.Err _, _), fs, fs' | .bufFlush, w, (.Err _, _), fs, fs'
  | .bufSeek, (w, _), (.Err _, _), fs, fs' | .bufStreamPosition, w, (.Err _, _), fs, fs'
  | .bufIntoInner, w, .Err _, fs, fs' =>
      agreeExcept fs fs' [] (fs.inodeOf w.inner.handle) [w.inner.handle] [w.buffer] ∧
      sameBufferBinding fs fs' w.buffer w.inner.handle
  | _, _, _, _, _ => False

/-! An `Ok` effect from a fresh state ends in a fresh state, so on `Ok` replies the row's freshness conjunct excludes
nothing; it constrains only what an `Err` reply may leave. -/

theorem processId_fresh {fs fs' : FileState} {a : Arg .processId} {r : Reply .processId} (hf : fs.Fresh)
    (e : FileEffect .processId a r fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e; subst e; exact hf

theorem fileOpen_ok_fresh {fs fs' : FileState} {p : std.path.PathBuf} {o : std.fs.OpenOptions} {f : std.fs.File}
    (hf : fs.Fresh) (e : FileEffect .fileOpen (p, o) (core.result.Result.Ok f) fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨inode, bound, content, hsel, -, rfl⟩ := e
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hf
  have key : (bound = true ∧ inode = fs.nextInode) ∨ (bound = false ∧ inode < fs.nextInode) := by
    split at hsel
    · exact .inl ⟨hsel.2.2.1, hsel.2.1⟩
    · split at hsel
      · rename_i i hi
        exact .inr ⟨hsel.2.1, by rw [hsel.1]; exact hP _ _ hi⟩
      · exact .inl ⟨hsel.2.2.1, hsel.2.1⟩
  have lt : inode < (if bound = true then fs.nextInode + 1 else fs.nextInode) := by
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ <;> simp; exact h
  have le : fs.nextInode ≤ (if bound = true then fs.nextInode + 1 else fs.nextInode) := by
    split <;> omega
  refine ⟨fun i hi => ?_, fun j hj => ?_, hB, fun q i e => ?_, fun j fh e => ?_, fun b h pending e => ?_⟩
  · dsimp only at hi ⊢
    rw [ite_eq_right (by omega)]; exact hI i (by omega)
  · dsimp only at hj ⊢
    rw [ite_eq_right (by omega)]; exact hH j (by omega)
  · dsimp only at e ⊢
    split at e
    · cases e; exact lt
    · exact Nat.lt_of_lt_of_le (hP q i e) le
  · dsimp only at e ⊢
    split at e
    · cases e; exact lt
    · exact Nat.lt_of_lt_of_le (hHI j fh e) le
  · dsimp only at e ⊢
    exact Nat.lt_succ_of_lt (hBH b h pending e)

theorem fileSyncAll_ok_fresh {fs fs' : FileState} {f : std.fs.File} (hf : fs.Fresh)
    (e : FileEffect .fileSyncAll f (core.result.Result.Ok ()) fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e; subst e; exact hf

theorem fsRename_ok_fresh {fs fs' : FileState} {a : std.path.PathBuf} {b : std.path.Path} (hf : fs.Fresh)
    (e : FileEffect .fsRename (a, b) (core.result.Result.Ok ()) fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨i, hi, rfl⟩ := e
  split
  · exact hf
  · obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hf
    refine ⟨hI, hH, hB, fun q j e => ?_, hHI, hBH⟩
    dsimp only at e
    split at e
    · cases e; exact hP _ _ hi
    · split at e
      · cases e
      · exact hP q j e

theorem removeFile_ok_fresh {fs fs' : FileState} {p : std.path.PathBuf} (hf : fs.Fresh)
    (e : FileEffect .removeFile p (core.result.Result.Ok ()) fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, rfl⟩ := e
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hf
  refine ⟨hI, hH, hB, fun q j e => ?_, hHI, hBH⟩
  dsimp only at e
  split at e
  · cases e
  · exact hP q j e

theorem bufNew_fresh {fs fs' : FileState} {n : Std.Usize} {f : std.fs.File}
    {w : alloc.io.buffered.bufwriter.BufWriter std.fs.File} (hf : fs.Fresh)
    (e : FileEffect .bufNew (n, f) w fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, hopen, rfl⟩ := e
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hf
  have hlt : f.handle < fs.nextHandle := Nat.lt_of_not_le fun le => hopen (hH _ le)
  refine ⟨hI, hH, fun c hc => ?_, hP, hHI, fun c h pending e => ?_⟩
  · dsimp only at hc ⊢
    rw [ite_eq_right (by omega)]; exact hB c (by omega)
  · dsimp only at e
    split at e
    · cases e; exact hlt
    · exact hBH c h pending e

theorem bufWriteAll_ok_fresh {fs fs' : FileState} {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {data : Slice Std.U8} (hf : fs.Fresh)
    (e : FileEffect .bufWriteAll (w, data) (core.result.Result.Ok (), w') fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, h, pending, mid, k, hb, rfl, fl⟩ := e
  apply flushPrefix_fresh _ fl
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hf
  refine ⟨hI, hH, fun c hc => ?_, hP, hHI, fun c h' pending' e => ?_⟩
  · dsimp only at hc ⊢
    split
    · rename_i hc'; subst hc'; simp [hB _ hc] at hb
    · exact hB c hc
  · dsimp only at e
    split at e
    · cases e; exact hBH _ _ _ hb
    · exact hBH c h' pending' e

theorem bufFlush_ok_fresh {fs fs' : FileState} {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    (hf : fs.Fresh) (e : FileEffect .bufFlush w (core.result.Result.Ok (), w') fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  exact flushAll_fresh hf e.2

theorem bufSeek_ok_fresh {fs fs' : FileState} {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {s : core.io.seek.SeekFrom} {pos : Std.U64} (hf : fs.Fresh)
    (e : FileEffect .bufSeek (w, s) (core.result.Result.Ok pos, w') fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, mid, h, fh, content, fl, -, hh, -, -, rfl⟩ := e
  have hm := flushAll_fresh hf fl
  have hlt := hm.handle_lt hh
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hm
  refine ⟨hI, fun j hj => ?_, hB, hP, fun j fh' e => ?_, hBH⟩
  · dsimp only at hj ⊢
    rw [ite_eq_right (by omega)]; exact hH j hj
  · dsimp only at e
    split at e
    · cases e; change fh.inode < _; exact hHI _ _ hh
    · exact hHI j fh' e

theorem bufStreamPosition_ok_fresh {fs fs' : FileState} {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {pos : Std.U64} (hf : fs.Fresh)
    (e : FileEffect .bufStreamPosition w (core.result.Result.Ok pos, w') fs fs') : fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, rfl, -⟩ := e
  exact hf

theorem bufIntoInner_ok_fresh {fs fs' : FileState} {w : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {f : std.fs.File} (hf : fs.Fresh) (e : FileEffect .bufIntoInner w (core.result.Result.Ok f) fs fs') :
    fs'.Fresh := by
  simp only [FileEffect] at e
  obtain ⟨-, mid, fl, rfl⟩ := e
  have hm := flushAll_fresh hf fl
  obtain ⟨hI, hH, hB, hP, hHI, hBH⟩ := hm
  refine ⟨hI, hH, fun c hc => ?_, hP, hHI, fun c h pending e => ?_⟩
  · dsimp only at hc ⊢
    split
    · rfl
    · exact hB c hc
  · dsimp only at e
    split at e
    · cases e
    · exact hBH c h pending e

/-- A file event of another program, between this process's own calls. -/
inductive FileEnvEvent where
  /-- `data` written at `pos` of an existing inode. -/
  | write (inode pos : Nat) (data : List U8)
  /-- An existing inode's bytes replaced, truncation included. -/
  | replace (inode : Nat) (content : List U8)
  /-- A new inode with `content`, bound at the unbound `path`. -/
  | create (path : List U8) (content : List U8)
  /-- A bound path unbound; its inode and the handles on it stay. -/
  | unlink (path : List U8)
  /-- `path` bound to an existing inode. -/
  | rebind (path : List U8) (inode : Nat)

namespace FileState

/-- The effect of an environment event: it changes only what it names. A write of no bytes changes nothing; a creation
takes the inode at the counter and advances it. -/
def EnvEffect : FileEnvEvent → FileState → FileState → Prop
  | .write i pos data, fs, fs' => ∃ content, fs.inodes i = some content ∧
      fs' = if data = [] then fs else
        { fs with inodes := fun j => if j = i then some (writeAt content pos data) else fs.inodes j }
  | .replace i content, fs, fs' => (fs.inodes i).isSome ∧
      fs' = { fs with inodes := fun j => if j = i then some content else fs.inodes j }
  | .create path content, fs, fs' => fs.paths path = none ∧
      fs' = { fs with
        paths := fun q => if q = path then some fs.nextInode else fs.paths q
        inodes := fun j => if j = fs.nextInode then some content else fs.inodes j
        nextInode := fs.nextInode + 1 }
  | .unlink path, fs, fs' => (fs.paths path).isSome ∧
      fs' = { fs with paths := fun q => if q = path then none else fs.paths q }
  | .rebind path i, fs, fs' => (fs.inodes i).isSome ∧
      fs' = { fs with paths := fun q => if q = path then some i else fs.paths q }

end FileState

/-- The row of an environment file event: its effect, after which the counters are still fresh. -/
def FileEnvRow (e : FileEnvEvent) (fs fs' : FileState) : Prop :=
  FileState.EnvEffect e fs fs' ∧ fs'.Fresh

/-- The row of a file site: its effect, after which the counters are still fresh. -/
def FileRow (k : Site) (a : Arg k) (r : Reply k) (fs fs' : FileState) : Prop :=
  FileEffect k a r fs fs' ∧ fs'.Fresh

/-- The file sites. -/
def isFileSite : Site → Bool
  | .processId | .fileOpen | .fileSyncAll | .fsRename | .removeFile | .bufNew | .bufWriteAll | .bufFlush | .bufSeek
  | .bufStreamPosition | .bufIntoInner => true
  | _ => false

end Leap.Host
