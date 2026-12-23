import Layered.Check.VerifierRewind
import Layered.Check.MapFlat
import Layered.Stateful.CallFrames

/-! Exact packed bases through rewind of a scratch term store. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Stateful

namespace Layered.Check

private theorem mappedBase_eq {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    {f : storage.Flat T} (aOK : ArenaWF a) (bOK : ArenaWF b)
    (aFlat : a.base.flat = some f) (bFlat : b.base.flat = some f) :
    b.base = a.base := by
  obtain ⟨_, _, aLen, aEmpty, _, _, _⟩ := aOK.base.flatOK f aFlat
  obtain ⟨_, _, bLen, bEmpty, _, _, _⟩ := bOK.base.flatOK f bFlat
  have values : b.base.values = a.base.values := alloc.vec.Vec.ext _ _ (bEmpty.trans aEmpty.symm)
  have length : b.base.len = a.base.len := UScalar.eq_of_val_eq (bLen.symm.trans aLen)
  have flats := bFlat.trans aFlat.symm
  cases ha : a.base
  cases hb : b.base
  simp only [ha, hb] at values length flats
  simp [values, length, flats]

private theorem arenaCell_below_same_base {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (aOK : ArenaWF a) (bOK : ArenaWF b) (same : b.base = a.base)
    (i : Nat) (within : i < a.base.len.val) :
    arenaCell b i = arenaCell a i := by
  let baseOnly := { a with tail := alloc.vec.Vec.new T }
  have inside : i < arenaLen baseOnly := by simpa [baseOnly, arenaLen, alloc.vec.Vec.new] using within
  have entry := arena_tail_cut_cells aOK (a' := baseOnly) rfl
    (k := 0) (by simp [baseOnly, alloc.vec.Vec.new]) i inside
  have scratch := arena_tail_cut_cells bOK (a' := baseOnly) same.symm
    (k := 0) (by simp [baseOnly, alloc.vec.Vec.new]) i inside
  exact scratch.symm.trans entry

private theorem truncate_flat_at_checkpoint {T : Type} [ArenaRecord T]
    {entry built out : verified_arena.Arena T} {n : Usize}
    (aOK : ArenaWF entry) (bOK : ArenaWF built) (flat : built.base.flat = entry.base.flat)
    (bound : entry.base.len.val ≤ n.val)
    (run : verified_arena.Arena.truncate built n = .ok (true, out)) :
    out.base.flat = entry.base.flat := by
  cases h : entry.base.flat with
  | none =>
    have unchanged := (arena_truncate_backing run).2
    simpa [flat, h] using unchanged
  | some f =>
    have eq := mappedBase_eq aOK bOK h (flat.trans h)
    have kept := (truncate_keeps_base (by rwa [eq]) run).1
    exact (congrArg storage.Base.flat (kept.trans eq)).trans h

private theorem drain_flat_at_checkpoint {T : Type} [ArenaRecord T]
    {entry built out : verified_arena.Arena T} {rem : alloc.vec.Vec T} {n : Usize}
    (aOK : ArenaWF entry) (bOK : ArenaWF built) (flat : built.base.flat = entry.base.flat)
    (bound : entry.base.len.val ≤ n.val)
    (run : verified_arena.Arena.drain_from built n = .ok (some rem, out)) :
    out.base.flat = entry.base.flat := by
  cases h : entry.base.flat with
  | none =>
    have unchanged := (arena_drain_from_backing run).2
    simpa [flat, h] using unchanged
  | some f =>
    have eq := mappedBase_eq aOK bOK h (flat.trans h)
    have kept := (drain_keeps_base (by rwa [eq]) run).1
    exact (congrArg storage.Base.flat (kept.trans eq)).trans h

private theorem free_bounds_flat_at_checkpoint {entry built out : scope_backend.Storage}
    {cp : scope_backend.StorageCheckpoint} {n : Usize}
    (aOK : TermStoreWF entry) (bOK : TermStoreWF built) (free : FreeBoundsOK entry)
    (flat : built.free_bounds.base.flat = entry.free_bounds.base.flat)
    (packed : cp.packed.val = termLen entry)
    (suffix : ∀ i value, n.val ≤ i → arenaCell built.free_bounds i = some value →
      cp.packed.val ≤ boundId value)
    (run : verified_arena.Arena.truncate built.free_bounds n = .ok (true, out.free_bounds)) :
    out.free_bounds.base.flat = entry.free_bounds.base.flat := by
  cases h : entry.free_bounds.base.flat with
  | none =>
    have unchanged := (arena_truncate_backing run).2
    simpa [flat, h] using unchanged
  | some f =>
    have same := mappedBase_eq aOK.free_bounds bOK.free_bounds h (flat.trans h)
    have bound : entry.free_bounds.base.len.val ≤ n.val := by
      by_contra tooShort
      have within : n.val < entry.free_bounds.base.len.val := Nat.lt_of_not_ge tooShort
      have len : entry.free_bounds.base.len.val ≤ arenaLen entry.free_bounds := Nat.le_add_right _ _
      obtain ⟨value, read⟩ := aOK.free_bounds.cells n.val (within.trans_le len)
      have builtRead := (arenaCell_below_same_base aOK.free_bounds bOK.free_bounds same _ within).trans read
      have after := suffix n.val value le_rfl builtRead
      rw [packed] at after
      exact (Nat.not_lt_of_ge after) (free.inStore n.val value read)
    exact (truncate_flat_at_checkpoint aOK.free_bounds bOK.free_bounds flat bound run).trans h

/-- Rewinding a scratch store whose mapped bases agree with the checkpoint keeps those bases. -/
theorem terms_rewind_exact_bases {entry built out : term.Terms} {cp : term.TermsCheckpoint}
    (entryOK : TermsPhysOK entry) (builtOK : TermsPhysOK built)
    (bases : Layered.Session.TermsFlatBasesKept entry built)
    (checkpoint : term.Terms.checkpoint entry = .ok cp)
    (call : term.Terms.rewind built cp = .ok out) :
    Layered.Session.TermsFlatBasesKept entry out := by
  have levelMap := (Layered.Session.terms_rewind_map_flat call).trans bases.2.2.2.2.2.2.2.2.2
  obtain ⟨hp, he, ha, hw, hn, hs, hbytes, hl⟩ :=
    verifier_checkpoint_coords entryOK.store.terms.store entryOK.levels.mem checkpoint
  have old := entryOK.store.terms.store
  have fresh := builtOK.store.terms.store
  have bound {T : Type} [ArenaRecord T] (a : verified_arena.Arena T) {i : Usize}
      (size : i.val = arenaLen a) : a.base.len.val ≤ i.val := by
    rw [size]
    exact Nat.le_add_right _ _
  unfold term.Terms.rewind at call
  obtain ⟨nodesMid, nodeCall, call⟩ := bind_eq_ok call
  obtain ⟨universes, universeCall, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Terms.rewind_nodes at nodeCall
  iterate 3 obtain ⟨_, _, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨⟨flag, sc⟩, rewound, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨_, checked, nodeCall⟩ := bind_eq_ok nodeCall
  rw [massert_ok checked] at rewound
  cases Result.ok_injective nodeCall
  obtain ⟨cut, _, after, packedCall, extraCall, argsCall, masksCall, natsCall, strsCall, byteCall, fbCall, _⟩ :=
    storage_rewind_post fresh.free_bounds builtOK.store.terms.freeBounds.sorted rewound
  unfold term.Universes.rewind at universeCall
  obtain ⟨⟨b, a, im⟩, rewind, universeCall⟩ := bind_eq_ok universeCall
  obtain ⟨_, yes, universeCall⟩ := bind_eq_ok universeCall
  rw [massert_ok yes] at rewind
  cases Result.ok_injective universeCall
  unfold verified_level_store.rewind at rewind
  obtain ⟨⟨o, mid⟩, drain, rewind⟩ := bind_eq_ok rewind
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective rewind)).1
  | some removed =>
    obtain ⟨_, _, rewind⟩ := bind_eq_ok rewind
    obtain ⟨_, rfl, _⟩ := by simpa only [Prod.mk.injEq] using Result.ok_injective rewind
    obtain ⟨bp, be, ba, bw, bn, bs, bbytes, bf, bl, _⟩ := bases
    exact ⟨truncate_flat_at_checkpoint old.packed fresh.packed bp (bound _ hp) packedCall,
      truncate_flat_at_checkpoint old.extra fresh.extra be (bound _ he) extraCall,
      truncate_flat_at_checkpoint old.level_args fresh.level_args ba (bound _ ha) argsCall,
      truncate_flat_at_checkpoint old.wide_masks fresh.wide_masks bw (bound _ hw) masksCall,
      truncate_flat_at_checkpoint old.nats fresh.nats bn (bound _ hn) natsCall,
      truncate_flat_at_checkpoint old.strs fresh.strs bs (bound _ hs) strsCall,
      truncate_flat_at_checkpoint old.byte_arrays fresh.byte_arrays bbytes (bound _ hbytes) byteCall,
      free_bounds_flat_at_checkpoint old fresh entryOK.store.terms.freeBounds bf hp after fbCall,
      drain_flat_at_checkpoint entryOK.levels.mem builtOK.levels.mem bl (bound _ hl) drain,
      levelMap⟩

end Layered.Check
