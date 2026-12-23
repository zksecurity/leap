import Layered.Stateful.Phys
import Layered.Check.TermsPrivExt
import Layered.Check.Transaction

/-! A rewind to the verifier's checkpoint truncates the tails of the term arenas and the levels. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private def KeepsBase {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

theorem truncate_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.truncate a n = Result.ok (true, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.truncate at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

theorem drain_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize} {rem}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.drain_from a n = Result.ok (some rem, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.drain_from at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

theorem verifier_checkpoint_coords {t : term.Terms} {cp : term.TermsCheckpoint}
    (store : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (call : term.Terms.checkpoint t = .ok cp) :
    cp.storage.packed.val = termLen t.scope ∧ cp.storage.extra.val = arenaLen t.scope.extra ∧
      cp.storage.level_args.val = arenaLen t.scope.level_args ∧
      cp.storage.wide_masks.val = arenaLen t.scope.wide_masks ∧
      cp.storage.nats.val = arenaLen t.scope.nats ∧ cp.storage.strs.val = arenaLen t.scope.strs ∧
      cp.storage.byte_arrays.val = arenaLen t.scope.byte_arrays ∧
      cp.levels.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint at call
  obtain ⟨sc, storage, call⟩ := bind_eq_ok call
  obtain ⟨l, level, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold scope_backend.Storage.checkpoint at storage
  obtain ⟨_, hp, storage⟩ := bind_eq_ok storage
  obtain ⟨_, he, storage⟩ := bind_eq_ok storage
  obtain ⟨_, ha, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hw, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hn, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hs, storage⟩ := bind_eq_ok storage
  obtain ⟨_, hbytes, storage⟩ := bind_eq_ok storage
  cases Result.ok_injective storage
  exact ⟨arena_len_of_bounded store.packed.bounded hp,
    arena_len_of_bounded store.extra.bounded he,
    arena_len_of_bounded store.level_args.bounded ha,
    arena_len_of_bounded store.wide_masks.bounded hw,
    arena_len_of_bounded store.nats.bounded hn,
    arena_len_of_bounded store.strs.bounded hs,
    arena_len_of_bounded store.byte_arrays.bounded hbytes,
    arena_len_of_bounded levels.bounded level⟩

private theorem arenaTruncatePast {T : Type} [ArenaRecord T] {a out : verified_arena.Arena T} {n : Usize}
    (past : arenaLen a ≤ n.val) (call : verified_arena.Arena.truncate a n = .ok (true, out)) : out = a := by
  change a.base.len.val + a.tail.val.length ≤ n.val at past
  have above : a.base.len ≤ n := by
    change a.base.len.val ≤ n.val
    omega
  unfold verified_arena.Arena.truncate at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok, ge_iff_le, above,
    ↓reduceIte] at call
  obtain ⟨tail, truncated, call⟩ := bind_eq_ok call
  unfold alloc.vec.Vec.truncate at truncated
  have cut : (Usize.wrapping_sub n a.base.len).val = n.val - a.base.len.val :=
    Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len above
  have tailEq : tail = a.tail := by
    have vals := congrArg alloc.vec.Vec.val (Result.ok_injective truncated)
    apply alloc.vec.Vec.ext
    rw [← vals]
    rw [alloc.vec.Vec.from_val]
    rw [cut, List.take_of_length_le (by omega)]
  have outEq := (Prod.mk.inj (Result.ok_injective call)).2.symm
  rw [outEq, tailEq]

/-- Rewinding an extended verifier store to its entry checkpoint restores the entry's cells and keeps
every fork field. -/
theorem verifier_rewind_frame {entry built out : term.Terms} {cp : term.TermsCheckpoint}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (inst : InstOK entry) (checkpoint : term.Terms.checkpoint entry = Result.ok cp) (ext : TermsPrivExt entry built)
    (call : term.Terms.rewind built cp = Result.ok out) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    TermArenasEq out.scope entry.scope ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
    StorageForkKeep entry.scope out.scope ∧ ArenaForkKeep entry.u.levels out.u.levels := by
  obtain ⟨hp, he, ha, hw, hn, hs, hbytes, hl⟩ := verifier_checkpoint_coords store.terms.store levels.mem checkpoint
  have extNodes := ext.nodesExt
  have extLevels := ext.levelsExt
  obtain ⟨storeBuilt, levelBuilt, instBuilt, keeps, keepsLevels, _, _, baseLen⟩ := ext
  have prefixes : TermsPrefix entry built :=
    ⟨arenaVals_prefix_of_extends store.terms.store.packed storeBuilt.terms.store.packed extNodes.packed,
      arenaVals_prefix_of_extends store.terms.store.extra storeBuilt.terms.store.extra extNodes.extra,
      arenaVals_prefix_of_extends store.terms.store.level_args storeBuilt.terms.store.level_args extNodes.level_args,
      arenaVals_prefix_of_extends store.terms.store.wide_masks storeBuilt.terms.store.wide_masks extNodes.wide_masks,
      arenaVals_prefix_of_extends store.terms.store.nats storeBuilt.terms.store.nats extNodes.nats,
      arenaVals_prefix_of_extends store.terms.store.strs storeBuilt.terms.store.strs extNodes.strs,
      arenaVals_prefix_of_extends store.terms.store.byte_arrays storeBuilt.terms.store.byte_arrays extNodes.byte_arrays,
      arenaVals_prefix_of_extends levels.mem levelBuilt.mem extLevels⟩
  have inside : built.scope.base_len.val ≤ termLen entry.scope := by
    rw [baseLen]
    exact store.terms.freeBounds.baseLen
  obtain ⟨phys, nodes, levs⟩ := Layered.Stateful.terms_rewind_store_frame
    ⟨store, levels, inst⟩ ⟨storeBuilt, levelBuilt, instBuilt⟩ prefixes inside checkpoint call
  unfold term.Terms.rewind at call
  obtain ⟨nodesMid, nodeCall, call⟩ := bind_eq_ok call
  obtain ⟨universes, universeCall, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Terms.rewind_nodes at nodeCall
  iterate 3 obtain ⟨_, _, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨⟨flag, sc⟩, rewound, nodeCall⟩ := bind_eq_ok nodeCall
  obtain ⟨_, checked, nodeCall⟩ := bind_eq_ok nodeCall
  rw [Layered.Terms.massert_ok checked] at rewound
  cases Result.ok_injective nodeCall
  obtain ⟨cut, _, after, packedCall, extraCall, argsCall, masksCall, natsCall, strsCall, byteCall, fbCall, _⟩ :=
    storage_rewind_post storeBuilt.terms.store.free_bounds storeBuilt.terms.freeBounds.sorted rewound
  have aBound {T : Type} [ArenaRecord T] (a : verified_arena.Arena T) :
      a.base.len.val ≤ arenaLen a := Nat.le_add_right _ _
  have bound {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (rel : ArenaForkKeep a b) {i : Usize} (size : i.val = arenaLen a) :
      b.base.len.val ≤ i.val := by rw [rel.1, size]; exact aBound _
  have boundsCut : arenaLen built.scope.free_bounds ≤ cut.val := by
    by_contra tooSoon
    have oldLt : cut.val < arenaLen entry.scope.free_bounds := by
      rw [← keeps.freeBounds]
      omega
    obtain ⟨item, cell⟩ := store.terms.store.free_bounds.cells _ oldLt
    have cutoff := after cut.val item (Nat.le_refl _) (keeps.freeBounds.symm ▸ cell)
    have old := store.terms.freeBounds.inStore cut.val item cell
    omega
  refine ⟨phys.store, phys.levels, phys.inst, nodes, levs, ?_, ?_⟩
  · have done {T : Type} {a b c : verified_arena.Arena T} (p : ArenaForkKeep a b) {i : Usize}
        (le : b.base.len.val ≤ i.val) (call : verified_arena.Arena.truncate b i = .ok (true, c)) :
        ArenaForkKeep a c := by
      obtain ⟨base, priv⟩ := truncate_keeps_base le call
      exact ⟨base.trans p.1, priv.trans p.2⟩
    exact ⟨done keeps.packed (bound keeps.packed hp) packedCall,
      done keeps.extra (bound keeps.extra he) extraCall,
      done keeps.level_args (bound keeps.level_args ha) argsCall,
      done keeps.wide_masks (bound keeps.wide_masks hw) masksCall,
      done keeps.nats (bound keeps.nats hn) natsCall,
      done keeps.strs (bound keeps.strs hs) strsCall,
      done keeps.byte_arrays (bound keeps.byte_arrays hbytes) byteCall,
      (arenaTruncatePast boundsCut fbCall).trans keeps.freeBounds⟩
  · unfold term.Universes.rewind at universeCall
    obtain ⟨⟨b, a, im⟩, rewind, universeCall⟩ := bind_eq_ok universeCall
    obtain ⟨_, yes, universeCall⟩ := bind_eq_ok universeCall
    rw [Layered.Terms.massert_ok yes] at rewind
    cases Result.ok_injective universeCall
    unfold verified_level_store.rewind at rewind
    obtain ⟨⟨o, mid⟩, drain, rewind⟩ := bind_eq_ok rewind
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective rewind)).1
    | some removed =>
      obtain ⟨_, _, rewind⟩ := bind_eq_ok rewind
      have eq := Result.ok_injective rewind
      simp only [Prod.mk.injEq] at eq
      obtain ⟨_, rfl, _⟩ := eq
      obtain ⟨base, priv⟩ := drain_keeps_base (bound keepsLevels hl) drain
      exact ⟨base.trans keepsLevels.1, priv.trans keepsLevels.2⟩

end Layered.Check
