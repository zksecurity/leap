module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records
public import LeapRefinement.Reader.JsonNumber
public import LeapRefinement.Reader.Document

/-!
# Extracted Clique-Bounds Invariants and Interrupted-Clique Record Rejection

Proves the two interruption-diagnostic lookup bounds (`clique.defs.len < clique.all.len` and
`next = clique.all[clique.defs.len]` in bounds of `self.env.names`) from the inductive state
relation `ReachableCliqueState` directly against the extracted `Kernel.Funs` bodies, then
composes with `LeapRefinement.Reader.Records` and `LeapRefinement.Reader.Document` to establish
rejection with no name, expression, or declaration publication on unhandled `Other` records,
including interrupted mutual-definition cliques, taking `hreach : ReachableCliqueState self` as
the state premise (no axioms beyond the extraction boundary, and no raw document-invariant caller
premises):

- **Reachability (`ReachableCliqueState`)**: inductive reachability relation over the listed
  extracted constructors and transitions (`parse.Input.new`, `parse.Input.new_root`,
  `parse.Input.name_record`, `parse.Input.level_record`, `parse.Input.expr_record`,
  `parse.Input.clique_member` creation from `constant_names`, partial progress, error reset, and
  completion), plus `parse_input_constant_def_clique_reachable` lifting `parse.Input.constant`
  on `Constant.Definition` only when a clique is already open (`self.clique.isSome = true`).
  All intermediate invariants (`NamesArenaWF`, `CliqueBoundsInv`, `IndexMapValuesBounded`,
  `MapValuesBounded`, `CliqueStateWF`, `PreservesCliqueFields`) remain `private`.
- **Lookup safety on `ReachableCliqueState` (`reachable_clique_bounds`,
  `reachable_clique_complete_spec`)**: given `hreach : ReachableCliqueState self` and
  `self.clique = some clique`, `clique.defs.val.length < clique.all.val.length` holds and both
  `Vec.index clique.all (Vec.len clique.defs)` and
  `verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ... self.env.names (UScalar.cast .Usize next)`
  succeed without panicking (and without format premises). Also proves
  `parse_rollback_clears_clique` and `mutual_definition_block_preserves_no_clique`.
- **Composition with `Reader.Records` / `Reader.Document`
  (`parse_input_record_interrupted_clique_exact`, `NotHandledDeclarationTag`,
  `parse_input_record_unhandled_other_of_utf8`, `parse_input_commit_unhandled_other_of_utf8`)**:
  on any valid UTF-8 line decoded by `Kernel.ingest.decode` as `.Other v` satisfying
  `NotHandledDeclarationTag v`, given `hreach : ReachableCliqueState self` (deriving
  `NonObjectWF v ∨ ∃ ms, ObjectMembersWF v ms` directly from `Reader.Document` with no
  document-invariant caller premise), proves:
  - normal-return rejection (`∃ err, r = .Err err`) with zero name, expression,
    or declaration publication (`self'.env = self.env ∧ self'.names = self.names ∧
    self'.exprs = self.exprs ∧ self'.t = self.t`, and `self' = self` on `parse.Input.record`
    and `parse.Input.commit_inner`);
  - concrete `.ok (.Err err, _)` existence whenever `self.root = true`,
    `self.clique = none`, `v` is a non-object, or `v` has member count `≠ 1` (and for `commit`
    when `self.transaction_failed = false`);
  - in the non-root open-clique interruption branch (`self.root = false`, `self.clique = some _`,
    1-key unhandled object), lookup safety plus exact reduction to the
    `alloc.fmt.format` call (`generated/Kernel/FunsExternal.lean:442`, an extraction-boundary
    axiom `core.fmt.Arguments → Result String`), yielding concrete `.ok (.Err err, _)` whenever
    format-success evidence (`∃ msg, alloc.fmt.format a2 = .ok msg`) is supplied.
- **Parametric lifecycle lemma (`control_clique_lifecycle_and_interruption`)**: parametric over an
  arbitrary `hreach : ReachableCliqueState self` and explicit call/value hypotheses (not a
  concrete `toStr` byte control); shows clique creation (`0 → 1 < 3`), interruption at progress 1
  (resolving `n1`), two alternative transitions from `self1` — safety-mismatch reset (`Unsafe`
  against open `Partial` clique clearing `clique := none`) vs. partial progress (`1 → 2 < 3`) —
  interruption at progress 2 (resolving `n2`), and the completion postcondition (`2 → 3`) for any
  normal `.ok (r3, self3)` return (including inner `Err`, without constructing a returning third
  call, a successfully installed clique, or a full stream witness).

### Extraction-Boundary and Reachability Scope Notes
- `generated/Kernel/FunsExternal.lean:442` declares `axiom alloc.fmt.format : core.fmt.Arguments →
  Result String` without a totality/success axiom. Accordingly, on the two diagnostic-formatting
  paths (`parse.Input.clique_complete` at `generated/Kernel/Funs.lean:105025` and the non-root
  open-clique interruption branch of `parse.Input.record` at `generated/Kernel/Funs.lean:122605`),
  lookup safety, exact reduction to `alloc.fmt.format`, normal-return `.Err`, and zero publication
  are proved without format premises (given `hreach`), while concrete `.ok (.Err err, _)`
  existence requires an explicit format-success witness.
- `ReachableCliqueState` is an explicit caller premise scoped strictly to states reached by its
  seven constructors (`new`, `new_root`, `name_record`, `level_record`, `expr_record`, and
  `clique_member` creation/step). `parse_input_constant_def_clique_reachable` covers
  `parse.Input.constant` on `Constant.Definition` only when a clique is already open
  (`self.clique.isSome = true`); closed-clique creation dispatch through `constant` (retaining
  the `constant_names` witness, `safety ≠ Safe`, and `all.len > 1` alongside `&self` `base_decl`
  at `parse.rs:1653–1663` / `Funs.lean:112795–112798`) is not yet linked to `of_clique_create`.
- Full export-session preservation remains open for the session layer: non-clique `constant`
  kinds and safe definitions, `inductive.add`, `quotient.add`, outer `commit_inner` transitions
  through `written = some`, rewind, and transaction state, `views` mutation, post-rollback
  name-table re-establishment beyond `parse_rollback_clears_clique`, and `compact_name_intern =
  some _` (which `CliqueStateWF` excludes via `compact_name_intern = none`, whereas the fresh
  one-shot CLI enables compact interning on both size paths at `parse.rs:881–885` and
  `env.rs:405–419`).
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Internal Low-Level Helpers and Private State Invariants -/

private theorem u32_max_eq_cb : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_eq_cb (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem u32_cast_usize_val_cb (w64 : System.Platform.numBits = 64) (u : Std.U32) :
    (UScalar.cast .Usize u).val = u.val := by
  have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hu : u.val < 2 ^ 32 := by have := u.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [UScalar.cast_val_eq, hnum]
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_cast_u32_val_cb (_w64 : System.Platform.numBits = 64) (i : Std.Usize)
    (hi : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt hi

private theorem usize_wrapping_add_val_cb (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  change (BitVec.toNat (a.bv + b.bv)) = a.val + b.val
  rw [BitVec.toNat_add]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val + b.val) % 2 ^ UScalarTy.Usize.numBits = a.val + b.val
  rw [hnb]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_sub_val_cb (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have ha : a.val < 2 ^ 64 := by have := a.hBounds; rw [hnb] at this; exact this
  change (Std.Usize.wrapping_sub a b).val = a.val - b.val
  change (BitVec.toNat (a.bv - b.bv)) = a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.Usize.numBits - b.val + a.val) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
  rw [hnb]
  have heq : 2 ^ 64 - b.val + a.val = (a.val - b.val) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_sub_lt_val_cb (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val < b.val) :
    (core.num.Usize.wrapping_sub a b).val = 2 ^ 64 + a.val - b.val := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hb : b.val < 2 ^ 64 := by have := b.hBounds; rw [hnb] at this; exact this
  change (Std.Usize.wrapping_sub a b).val = 2 ^ 64 + a.val - b.val
  change (BitVec.toNat (a.bv - b.bv)) = 2 ^ 64 + a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.Usize.numBits - b.val + a.val) % 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 + a.val - b.val
  rw [hnb]
  have heq : 2 ^ 64 - b.val + a.val = 2 ^ 64 + a.val - b.val := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

private theorem bind_eq_of_ok_cb {α β : Type _} {e : Result α} {x : α}
    {f : α → Result β} {r : Result β} (he : e = .ok x) (hf : f x = r) :
    Std.bind e f = r := by
  rw [he, Std.bind_ok, hf]

private theorem vec_index_usize_ok {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (v.val[i.val]'hi) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  simp [hi]

private theorem vec_index_usize_eq_ok {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    ∃ (hi : i.val < v.val.length), x = v.val[i.val]'hi := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    Slice.index_usize at h
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some y => Result.ok y) = Result.ok x at h
  cases hget : v.val[i.val]? with
  | none => rw [hget] at h; simp at h
  | some y =>
    rw [hget] at h
    have hy := Result.ok_injective h
    subst hy
    obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hi, hval.symm⟩

private theorem vec_index_mut_set_mem {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize}
    {cur : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (cur, back))
    (x : T) :
    (back x).val = v.val.set i.val x := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  cases heq
  simp [alloc.vec.Vec.set]

private theorem spec_eq_ok_cb {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = Result.ok x ∧ p x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem vec_clone_u32 (v : alloc.vec.Vec Std.U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v = .ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', hs', heq⟩ := spec_eq_ok_cb (Slice.clone_spec (clone := core.clone.CloneU32.clone)
    (s := v.slice) (fun _ _ => rfl))
  rw [hs', ← heq]
  simp

private theorem vec_extend_from_slice_u32_ok {v v' : alloc.vec.Vec Std.U32} {s : Slice Std.U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s = .ok v') :
    v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    obtain ⟨s'', hs'', p⟩ := spec_eq_ok_cb (List.clone_spec (l := s.val) (clone := core.clone.CloneU32.clone)
      (fun _ _ => rfl))
    rw [hs'] at hs''
    cases Result.ok_injective hs''
    cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, p.1]
  · simp at h

/-- Logical length of a `Kernel.verified_arena.Arena`: base length plus unfrozen tail length. -/
private def arenaLen {T : Type _} (a : Kernel.verified_arena.Arena T) : Nat :=
  a.base.deref.len.val + a.tail.val.length

/-- Internal well-formedness of `env.names : verified_arena.Arena (Arc Str)`:
every index strictly below `arenaLen a` resolves via `Arena.index` without panicking, and
`arenaLen a < 2 ^ 64`. Works for both fresh tail-backed arenas and snapshot-loaded packed bases. -/
private def NamesArenaWF (a : Kernel.verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  arenaLen a < 2 ^ 64 ∧
  ∀ i : Std.Usize, i.val < arenaLen a →
    ∃ disp,
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i = .ok disp

private theorem arena_index_of_wf (w64 : System.Platform.numBits = 64)
    {a : Kernel.verified_arena.Arena (alloc.sync.Arc Str)} (hwf : NamesArenaWF a)
    {n : Std.U32} (hn : n.val < arenaLen a) :
    ∃ disp,
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        a (UScalar.cast .Usize n) = .ok disp :=
  hwf.2 (UScalar.cast .Usize n) (by rw [u32_cast_usize_val_cb w64 n]; exact hn)

private theorem arena_len_eq_ok (w64 : System.Platform.numBits = 64)
    {a : Kernel.verified_arena.Arena (alloc.sync.Arc Str)}
    (hlt : arenaLen a < 2 ^ 64) {n : Std.Usize}
    (hlen : Kernel.verified_arena.Arena.len a = .ok n) :
    n.val = arenaLen a := by
  unfold Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len at hlen
  dsimp only [lift] at hlen
  rw [Std.bind_ok, Std.bind_ok] at hlen
  have heq := Result.ok_injective hlen
  subst heq
  exact usize_wrapping_add_val_cb w64 a.base.deref.len (alloc.vec.Vec.len a.tail) hlt

private theorem arena_default_wf :
    NamesArenaWF
      { base := alloc.sync.Arc.new { values := alloc.vec.Vec.new _, len := 0#usize, flat := none },
        tail := alloc.vec.Vec.new _,
        «private» := false,
        leases := 0#usize } := by
  refine ⟨by simp [arenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref], fun i hi => ?_⟩
  simp [arenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref] at hi

private theorem arena_push_wf (w64 : System.Platform.numBits = 64)
    {a a' : Kernel.verified_arena.Arena (alloc.sync.Arc Str)}
    {x : alloc.sync.Arc Str}
    (hwf : NamesArenaWF a)
    (hlt : arenaLen a + 1 < 2 ^ 64)
    (hpush : Kernel.verified_arena.Arena.push a x = .ok a') :
    arenaLen a' = arenaLen a + 1 ∧
    a'.base = a.base ∧
    a'.tail.val = a.tail.val ++ [x] ∧
    NamesArenaWF a' := by
  unfold Kernel.verified_arena.Arena.push at hpush
  obtain ⟨v, hv, heq⟩ := bind_eq_ok hpush
  have hv_val := vec_push_ok_spec hv
  have ha' := Result.ok_injective heq
  subst ha'
  have hlen' : arenaLen { a with tail := v } = arenaLen a + 1 := by
    simp only [arenaLen, hv_val, List.length_append, List.length_singleton]
    omega
  refine ⟨hlen', rfl, hv_val, by omega, ?_⟩
  intro i hi
  rw [hlen'] at hi
  by_cases hilt : i.val < arenaLen a
  · obtain ⟨disp, hdisp⟩ := hwf.2 i hilt
    unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      Kernel.verified_arena.Arena.get Kernel.storage.Base.get_with_tail at hdisp ⊢
    dsimp only [lift] at hdisp ⊢
    rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok] at hdisp ⊢
    have hval_deref : a.base.deref.values.deref.val = a.base.deref.values.val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    rw [hval_deref] at hdisp ⊢
    cases hval : a.base.deref.values.val[i.val]? with
    | some y =>
      rw [hval] at hdisp
      exact ⟨disp, hdisp⟩
    | none =>
      rw [hval] at hdisp
      rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok] at hdisp ⊢
      have ht_deref : a.tail.deref.val = a.tail.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      have hv_deref : v.deref.val = v.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [ht_deref] at hdisp
      rw [hv_deref]
      have hsub_eq :
          (core.num.Usize.wrapping_sub i a.base.deref.len).val < a.tail.val.length →
          v.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? =
            a.tail.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? := by
        intro hlt_t
        rw [hv_val, List.getElem?_append_left hlt_t]
      cases htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? with
      | some y =>
        have hlt_t := (List.getElem?_eq_some_iff.mp htail).1
        rw [hsub_eq hlt_t, htail]
        rw [htail] at hdisp
        exact ⟨disp, hdisp⟩
      | none =>
        have hge_t := List.getElem?_eq_none_iff.mp htail
        have hi_lt_base : i.val < a.base.deref.len.val := by
          by_contra hge_b
          have hsub := usize_wrapping_sub_val_cb w64 i a.base.deref.len (by omega)
          have : i.val < a.base.deref.len.val + a.tail.val.length := hilt
          omega
        have hsub_wrap := usize_wrapping_sub_lt_val_cb w64 i a.base.deref.len hi_lt_base
        have hnone_v : v.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? = none := by
          apply List.getElem?_eq_none
          rw [hv_val, List.length_append, List.length_singleton, hsub_wrap]
          have : a.base.deref.len.val + a.tail.val.length + 1 < 2 ^ 64 := hlt
          omega
        rw [hnone_v]
        rw [htail] at hdisp
        exact ⟨disp, hdisp⟩
  · have hi_eq : i.val = arenaLen a := by omega
    unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      Kernel.verified_arena.Arena.get Kernel.storage.Base.get_with_tail
    dsimp only [lift]
    rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok]
    have hval_deref : a.base.deref.values.deref.val = a.base.deref.values.val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    rw [hval_deref]
    cases hval : a.base.deref.values.val[i.val]? with
    | some y =>
      rw [Std.bind_ok]
      exact ⟨y, rfl⟩
    | none =>
      rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok]
      have hv_deref : v.deref.val = v.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hv_deref]
      have hge_b : a.base.deref.len.val ≤ i.val := by unfold arenaLen at hi_eq; omega
      have hsub := usize_wrapping_sub_val_cb w64 i a.base.deref.len hge_b
      have hoff : (core.num.Usize.wrapping_sub i a.base.deref.len).val = a.tail.val.length := by
        rw [hsub]; unfold arenaLen at hi_eq; omega
      have hget_v : v.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? = some x := by
        rw [hoff, hv_val, List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [hget_v, Std.bind_ok]
      exact ⟨x, rfl⟩

/-- Internal bound on all `U32` values stored in a `Kernel.storage.Map K Std.U32`. -/
private def MapValuesBounded {K : Type _} (m : Kernel.storage.Map K Std.U32) (bound : Nat) : Prop :=
  (∀ p ∈ m.local.contents.entries, p.2.val < bound) ∧
  m.flat = none

private theorem mapValuesBounded_mono {K : Type _} {m : Kernel.storage.Map K Std.U32}
    {b1 b2 : Nat} (hb : b1 ≤ b2) (hm : MapValuesBounded m b1) : MapValuesBounded m b2 :=
  ⟨fun p hp => Nat.lt_of_lt_of_le (hm.1 p hp) hb, hm.2⟩

private theorem finiteMap_search_mem {K Q V : Type _}
    (hb : core.borrow.Borrow K Q) (heq : core.cmp.Eq Q)
    (q : Q) : ∀ (es : List (K × V)) (p : K × V),
    KernelModel.FiniteMap.search hb heq q es = .ok (some p) → p ∈ es := by
  intro es
  induction es with
  | nil =>
    intro p h; unfold KernelModel.FiniteMap.search at h; cases Result.ok_injective h
  | cons hd tl ih =>
    intro p h
    unfold KernelModel.FiniteMap.search at h
    obtain ⟨kq, _, h⟩ := bind_eq_ok h
    obtain ⟨eqb, _, h⟩ := bind_eq_ok h
    cases eqb with
    | true =>
      have hp := Option.some.inj (Result.ok_injective h)
      subst hp; exact List.mem_cons_self
    | false =>
      exact List.mem_cons_of_mem _ (ih p h)

private theorem finiteMap_put_mem {K V : Type} (fm : KernelModel.FiniteMap K V)
    (k : K) (v : V) (p : K × V) (hp : p ∈ (fm.put k v).entries) :
    p = (k, v) ∨ p ∈ fm.entries := by
  unfold KernelModel.FiniteMap.put KernelModel.FiniteMap.erase at hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hrest
  · exact Or.inl rfl
  · exact Or.inr (List.mem_filter.mp hrest).1

private theorem hashMap_get_mem {K V S A Q Clause2_Hasher : Type _}
    {i1 : core.cmp.Eq K} {i2 : core.hash.Hash K} {i3 : Kernel.core.hash.BuildHasher S Clause2_Hasher}
    {i4 : core.borrow.Borrow K Q} {i5 : core.hash.Hash Q} {i6 : core.cmp.Eq Q}
    {m : std.collections.hash.map.HashMap K V S A} {q : Q} {v : V}
    (h : std.collections.hash.map.HashMap.get i1 i2 i3 i4 i5 i6 m q = .ok (some v)) :
    ∃ k, (k, v) ∈ m.contents.entries := by
  unfold std.collections.hash.map.HashMap.get at h
  obtain ⟨found, hsearch, hres⟩ := bind_eq_ok h
  cases found with
  | none => cases Result.ok_injective hres
  | some p =>
    have hv := Option.some.inj (Result.ok_injective hres)
    have hmem := finiteMap_search_mem i4 i6 q m.contents.entries p hsearch
    exact ⟨p.1, hv ▸ hmem⟩

private theorem finiteMap_updateValue_mem {K V : Type} (fm : KernelModel.FiniteMap K V)
    (k : K) (v : V) (p : K × V) (hp : p ∈ (KernelModel.updateValue fm k v).entries) :
    p.2 = v ∨ p ∈ fm.entries := by
  unfold KernelModel.updateValue at hp
  simp only [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  by_cases hqk : q.1 = k
  · simp [hqk]
  · simp [hqk]; exact Or.inr hq

private theorem hashMap_insert_mem {K V S A Clause2_Hasher : Type _}
    {i1 : core.cmp.Eq K} {i2 : core.hash.Hash K} {i3 : Kernel.core.hash.BuildHasher S Clause2_Hasher}
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert i1 i2 i3 m k v = .ok (old, m'))
    {p : K × V} (hp : p ∈ m'.contents.entries) :
    p.2 = v ∨ p ∈ m.contents.entries := by
  unfold std.collections.hash.map.HashMap.insert at h
  obtain ⟨found, _, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, hres⟩ := bind_eq_ok h
  have heq := Result.ok_injective hres
  cases heq
  unfold KernelModel.withContents at hm1
  cases found <;> (
    dsimp only at hm1
    split at hm1
    · have hm1' := Result.ok_injective hm1
      subst hm1'
      rcases finiteMap_put_mem m.contents _ v p hp with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · simp at hm1)

private theorem hashMap_remove_mem {K V S A Q Clause2_Hasher : Type _}
    {i1 : core.cmp.Eq K} {i2 : core.hash.Hash K} {i3 : Kernel.core.hash.BuildHasher S Clause2_Hasher}
    {i4 : core.borrow.Borrow K Q} {i5 : core.hash.Hash Q} {i6 : core.cmp.Eq Q}
    {m m' : std.collections.hash.map.HashMap K V S A} {q : Q} {old : Option V}
    (h : std.collections.hash.map.HashMap.remove i1 i2 i3 i4 i5 i6 m q = .ok (old, m'))
    {p : K × V} (hp : p ∈ m'.contents.entries) :
    p ∈ m.contents.entries := by
  unfold std.collections.hash.map.HashMap.remove at h
  obtain ⟨found, _, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    have heq := Result.ok_injective h
    cases heq
    exact hp
  | some kv =>
    have heq := Result.ok_injective h
    cases heq
    unfold KernelModel.FiniteMap.erase at hp
    exact (List.mem_filter.mp hp).1

private theorem map_default_bounded {K : Type _} {m : Kernel.storage.Map K Std.U32}
    {bound : Nat}
    (h : Kernel.storage.Map.Insts.CoreDefaultDefault.default K Std.U32 = .ok m) :
    MapValuesBounded m bound := by
  unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, h1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  subst heq
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h1
  obtain ⟨_, _, h1⟩ := bind_eq_ok h1
  have h1' := Result.ok_injective h1
  subst h1'
  exact ⟨fun _ hp => (by cases hp), rfl⟩

private theorem map_insert_bounded {K : Type _}
    {h1 : core.hash.Hash K} {h2 : core.cmp.Eq K} {h3 : Kernel.storage.StableHash K}
    {h4 : core.clone.Clone K} {h5 : Kernel.storage.PageRecord (K × Std.U32)}
    {m m' : Kernel.storage.Map K Std.U32} {k : K} {v : Std.U32} {bound : Nat}
    (hm : MapValuesBounded m bound) (hv : v.val < bound)
    (hins : Kernel.storage.Map.insert h1 h2 h3 h4 h5 m k v = .ok m') :
    MapValuesBounded m' bound := by
  unfold Kernel.storage.Map.insert at hins
  rw [hm.2] at hins
  dsimp only [core.option.Option.is_none] at hins
  by_cases hundo : m.undo.isNone = true
  · simp only [Option.isNone_none, hundo, ↓reduceIte] at hins
    obtain ⟨s, hs, hins⟩ := bind_eq_ok hins
    obtain ⟨⟨_, hm1⟩, hhi, hs⟩ := bind_eq_ok hs
    have hs' := Result.ok_injective hs
    subst hs'
    have heq := Result.ok_injective hins
    subst heq
    refine ⟨fun p hp => ?_, rfl⟩
    rcases hashMap_insert_mem hhi hp with hval | hmem
    · rw [hval]; exact hv
    · exact hm.1 p hmem
  · simp only [Option.isNone_none, hundo, ↓reduceIte] at hins
    dsimp only [core.option.Option.is_some] at hins
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hins
    obtain ⟨_, _, hins⟩ := bind_eq_ok hins
    obtain ⟨undo_key, _, hins⟩ := bind_eq_ok hins
    obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
    obtain ⟨⟨_, hm1⟩, hhi, hins⟩ := bind_eq_ok hins
    cases undo_key with
    | none =>
      have heq := Result.ok_injective hins
      subst heq
      refine ⟨fun p hp => ?_, rfl⟩
      rcases hashMap_insert_mem hhi hp with hval | hmem
      · rw [hval]; exact hv
      · exact hm.1 p hmem
    | some key1 =>
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨_, _, hins⟩ := bind_eq_ok hins
      have heq := Result.ok_injective hins
      subst heq
      refine ⟨fun p hp => ?_, rfl⟩
      rcases hashMap_insert_mem hhi hp with hval | hmem
      · rw [hval]; exact hv
      · exact hm.1 p hmem

private theorem map_entry_spec {K : Type _}
    {h1 : core.hash.Hash K} {h2 : core.cmp.Eq K} {h3 : Kernel.storage.StableHash K}
    {h4 : core.clone.Clone K} {h5 : Kernel.storage.PageRecord (K × Std.U32)}
    {m : Kernel.storage.Map K Std.U32} {k : K} {bound : Nat}
    {e : Kernel.storage.Entry K Std.U32}
    {back : Kernel.storage.Entry K Std.U32 → Kernel.storage.Map K Std.U32}
    (hm : MapValuesBounded m bound)
    (hent : Kernel.storage.Map.entry h1 h2 h3 h4 core.clone.CloneU32 h5 m k = .ok (e, back)) :
    (match e with
    | .Occupied v => v.val < bound ∧ MapValuesBounded (back e) bound
    | .Vacant ve =>
      ∀ (k1 : K) (ve1 : Kernel.storage.VacantEntry K Std.U32)
        (wk_back : Kernel.storage.VacantEntry K Std.U32 → Kernel.storage.VacantEntry K Std.U32),
        Kernel.storage.VacantEntry.with_key h1 h2 h3 h4 ve = .ok ((k1, ve1), wk_back) →
        MapValuesBounded (back (.Vacant (wk_back ve1))) bound ∧
        ∀ (v : Std.U32) (ve2 : Kernel.storage.VacantEntry K Std.U32),
          v.val < bound →
          Kernel.storage.VacantEntry.insert h1 h2 h3 h4 h5 ve1 v = .ok ve2 →
          MapValuesBounded (back (.Vacant (wk_back ve2))) bound) := by
  unfold Kernel.storage.Map.entry at hent
  rw [hm.2] at hent
  dsimp only [core.option.Option.is_none] at hent
  simp only [Option.isNone_none, ↓reduceIte] at hent
  by_cases hundo : m.undo.isNone = true
  · simp only [hundo, ↓reduceIte] at hent
    unfold Kernel.storage.Map.local_entry at hent
    obtain ⟨⟨hm_e, hm_back⟩, hhm_e, hent⟩ := bind_eq_ok hent
    unfold std.collections.hash.map.HashMap.entry at hhm_e
    obtain ⟨found, hsearch, hhm_e⟩ := bind_eq_ok hhm_e
    cases found with
    | none =>
      dsimp only at hhm_e
      split at hhm_e
      · have heq := Result.ok_injective hhm_e
        cases heq
        have hent' := Result.ok_injective hent
        cases hent'
        intro k1 ve1 wk_back hwk
        unfold Kernel.storage.VacantEntry.with_key at hwk
        obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
        obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
        have hwk' := Result.ok_injective hwk
        cases hwk'
        refine ⟨?_, ?_⟩
        · exact ⟨hm.1, hm.2⟩
        · intro v ve2 hv hins
          unfold Kernel.storage.VacantEntry.insert at hins
          obtain ⟨⟨_, ins_back⟩, hins1, hins⟩ := bind_eq_ok hins
          have hins' := Result.ok_injective hins
          cases hins'
          unfold std.collections.hash.map.VacantEntry.insert at hins1
          have hins1' := Result.ok_injective hins1
          cases hins1'
          refine ⟨fun p hp => ?_, hm.2⟩
          rcases finiteMap_put_mem m.local.contents k v p hp with rfl | hmem
          · exact hv
          · exact hm.1 p hmem
      · simp at hhm_e
    | some kv =>
      have hmem := finiteMap_search_mem ⟨fun x => .ok x⟩ h2 k m.local.contents.entries kv hsearch
      have heq := Result.ok_injective hhm_e
      cases heq
      obtain ⟨t, ht, hent⟩ := bind_eq_ok hent
      obtain ⟨t1, ht1, hent⟩ := bind_eq_ok hent
      have hent' := Result.ok_injective hent
      cases hent'
      unfold std.collections.hash.map.OccupiedEntry.get at ht
      have ht' := Result.ok_injective ht
      subst ht'
      have ht1' := Result.ok_injective ht1
      subst ht1'
      refine ⟨hm.1 kv hmem, fun p hp => ?_, hm.2⟩
      rcases finiteMap_updateValue_mem m.local.contents kv.1 kv.2 p hp with hval | hmem'
      · rw [hval]; exact hm.1 kv hmem
      · exact hm.1 p hmem'
  · simp only [hundo] at hent
    unfold Kernel.storage.Map.overlay_entry at hent
    obtain ⟨o, ho, hent⟩ := bind_eq_ok hent
    unfold Kernel.storage.Map.get at ho
    obtain ⟨o_loc, ho_loc, ho⟩ := bind_eq_ok ho
    cases o_loc with
    | none =>
      rw [hm.2] at ho
      dsimp only [core.option.Option.is_none] at ho
      simp only [Option.isNone_none, ↓reduceIte] at ho
      have ho' := Result.ok_injective ho
      subst ho'
      have hent' := Result.ok_injective hent
      cases hent'
      intro k1 ve1 wk_back hwk
      unfold Kernel.storage.VacantEntry.with_key at hwk
      obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
      have hwk' := Result.ok_injective hwk
      cases hwk'
      refine ⟨hm, ?_⟩
      intro v ve2 hv hins
      unfold Kernel.storage.VacantEntry.insert at hins
      obtain ⟨m1, hm1, hins⟩ := bind_eq_ok hins
      have hins' := Result.ok_injective hins
      cases hins'
      exact map_insert_bounded hm hv hm1
    | some val =>
      have ⟨k', hmem⟩ := hashMap_get_mem ho_loc
      have ho' := Result.ok_injective ho
      subst ho'
      obtain ⟨t, ht, hent⟩ := bind_eq_ok hent
      have hent' := Result.ok_injective hent
      cases hent'
      have ht' := Result.ok_injective ht
      subst ht'
      exact ⟨hm.1 (k', val) hmem, hm⟩

/-- Internal bound on all `U32` name handles stored in `parse.IndexMap`. -/
private def IndexMapValuesBounded (im : Kernel.parse.IndexMap) (bound : Nat) : Prop :=
  im.identity.val ≤ bound ∧
  (∀ n ∈ im.dense.val, n.val < bound) ∧
  (∀ p ∈ im.sparse.contents.entries, p.2.val < bound)

private theorem indexMapValuesBounded_mono {im : Kernel.parse.IndexMap} {b1 b2 : Nat}
    (hb : b1 ≤ b2) (him : IndexMapValuesBounded im b1) : IndexMapValuesBounded im b2 :=
  ⟨Nat.le_trans him.1 hb,
   fun n hn => Nat.lt_of_lt_of_le (him.2.1 n hn) hb,
   fun p hp => Nat.lt_of_lt_of_le (him.2.2 p hp) hb⟩

private theorem indexMap_get_bounded (_w64 : System.Platform.numBits = 64)
    {im : Kernel.parse.IndexMap} {bound : Nat} (him : IndexMapValuesBounded im bound)
    {idx : Kernel.ingest.Index} {n : Std.U32}
    (hget : Kernel.parse.IndexMap.get im idx = .ok (some n)) :
    n.val < bound := by
  unfold Kernel.parse.IndexMap.get at hget
  cases idx with
  | Big _ =>
    obtain ⟨o, ho, hcop⟩ := bind_eq_ok hget
    cases o with
    | none => simp [core.option.OptionShared0T.copied] at hcop
    | some v =>
      simp only [core.option.OptionShared0T.copied] at hcop
      have hv := Option.some.inj (Result.ok_injective hcop)
      subst hv
      obtain ⟨k, hmem⟩ := hashMap_get_mem ho
      exact him.2.2 (k, v) hmem
  | Small u =>
    obtain ⟨r, _, hget⟩ := bind_eq_ok hget
    cases r with
    | Err _ =>
      obtain ⟨o, ho, hcop⟩ := bind_eq_ok hget
      cases o with
      | none => simp [core.option.OptionShared0T.copied] at hcop
      | some v =>
        simp only [core.option.OptionShared0T.copied] at hcop
        have hv := Option.some.inj (Result.ok_injective hcop)
        subst hv
        obtain ⟨k, hmem⟩ := hashMap_get_mem ho
        exact him.2.2 (k, v) hmem
    | Ok n1 =>
      dsimp only at hget
      by_cases hlt : n1 < im.identity
      · rw [ite_eq_left hlt] at hget
        dsimp only [lift] at hget
        rw [Std.bind_ok] at hget
        have hn := Option.some.inj (Result.ok_injective hget)
        subst hn
        have hlt_val : n1.val < im.identity.val := hlt
        have hcast : (UScalar.cast .U32 n1).val ≤ n1.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_le _ _
        have hid := him.1
        omega
      · rw [ite_eq_right hlt] at hget
        dsimp only [lift] at hget
        rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok] at hget
        have hdd : im.dense.deref.val = im.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
        rw [hdd] at hget
        cases hd : im.dense.val[(Std.Usize.wrapping_sub n1 im.identity).val]? with
        | some v =>
          rw [hd] at hget
          have hv := Option.some.inj (Result.ok_injective hget)
          subst hv
          exact him.2.1 v (List.mem_of_getElem? hd)
        | none =>
          rw [hd] at hget
          obtain ⟨o1, ho1, hcop⟩ := bind_eq_ok hget
          cases o1 with
          | none => simp [core.option.OptionShared0T.copied] at hcop
          | some v =>
            simp only [core.option.OptionShared0T.copied] at hcop
            have hv := Option.some.inj (Result.ok_injective hcop)
            subst hv
            obtain ⟨k, hmem⟩ := hashMap_get_mem ho1
            exact him.2.2 (k, v) hmem

private theorem indexMap_materialize_loop_bounded
    {im : Kernel.parse.IndexMap} {bound : Nat} (hid : im.identity.val ≤ bound) :
    ∀ dense i res,
      (∀ n ∈ dense.val, n.val < bound) →
      Kernel.parse.IndexMap.materialize_identity_loop im dense i = .ok res →
      ∀ n ∈ res.val, n.val < bound := by
  partial_induct Kernel.parse.IndexMap.materialize_identity_loop
  intro _ ih dense i res hdense hloop
  dsimp only at hloop
  by_cases hlt : i < im.identity
  · rw [ite_eq_left hlt] at hloop
    dsimp only [lift] at hloop
    rw [Std.bind_ok] at hloop
    obtain ⟨dense1, hpush, hloop⟩ := bind_eq_ok hloop
    rw [Std.bind_ok] at hloop
    have hpush_val := vec_push_ok_spec hpush
    refine ih dense1 _ res (fun n hn => ?_) hloop
    rw [hpush_val, List.mem_append, List.mem_singleton] at hn
    rcases hn with hm | rfl
    · exact hdense n hm
    · have hlt_val : i.val < im.identity.val := hlt
      have hcast : (UScalar.cast .U32 i).val ≤ i.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
        exact Nat.mod_le _ _
      omega
  · rw [ite_eq_right hlt] at hloop
    have heq := Result.ok_injective hloop
    subst heq
    exact hdense

private theorem indexMap_materialize_identity_bounded
    {im im' : Kernel.parse.IndexMap} {bound : Nat}
    (him : IndexMapValuesBounded im bound)
    (hmat : Kernel.parse.IndexMap.materialize_identity im = .ok im') :
    IndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.materialize_identity at hmat
  by_cases h0 : im.identity = 0#usize
  · rw [ite_eq_left h0] at hmat
    have heq := Result.ok_injective hmat
    subst heq; exact him
  · rw [ite_eq_right h0] at hmat
    dsimp only [lift] at hmat
    rw [Std.bind_ok] at hmat
    obtain ⟨dense1, hloop, hmat⟩ := bind_eq_ok hmat
    obtain ⟨dense2, hext, hmat⟩ := bind_eq_ok hmat
    have heq := Result.ok_injective hmat
    subst heq
    have hd1 := indexMap_materialize_loop_bounded him.1 _ _ _
      (fun _ hm => by simp [alloc.vec.Vec.with_capacity] at hm) hloop
    have hd2 := vec_extend_from_slice_u32_ok hext
    have hdd : im.dense.deref.val = im.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    refine ⟨Nat.zero_le _, fun n hn => ?_, him.2.2⟩
    rw [hd2, hdd, List.mem_append] at hn
    rcases hn with h1 | h2
    · exact hd1 n h1
    · exact him.2.1 n h2

private theorem indexMap_push_fresh_bounded (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {v : Std.U32} {bound : Nat}
    (him : IndexMapValuesBounded im bound) (hv : v.val < bound) (hb64 : bound < 2 ^ 64)
    (hpf : Kernel.parse.IndexMap.push_fresh im v = .ok im') :
    IndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.push_fresh at hpf
  obtain ⟨b, _, hpf⟩ := bind_eq_ok hpf
  cases b with
  | false =>
    obtain ⟨v1, hpush, hpf⟩ := bind_eq_ok hpf
    have heq := Result.ok_injective hpf
    subst heq
    have hval := vec_push_ok_spec hpush
    refine ⟨him.1, fun n hn => ?_, him.2.2⟩
    rw [hval, List.mem_append, List.mem_singleton] at hn
    rcases hn with hm | rfl
    · exact him.2.1 n hm
    · exact hv
  | true =>
    dsimp only [lift] at hpf
    rw [Std.bind_ok] at hpf
    by_cases hid : UScalar.cast .Usize v = im.identity
    · rw [ite_eq_left hid, Std.bind_ok] at hpf
      have heq := Result.ok_injective hpf
      subst heq
      have hv_eq : im.identity.val = v.val := by
        rw [← hid, u32_cast_usize_val_cb w64 v]
      have h1 : (1#usize).val = 1 := rfl
      have hadd := usize_wrapping_add_val_cb w64 im.identity 1#usize (by omega)
      refine ⟨?_, him.2.1, him.2.2⟩
      dsimp only
      omega
    · rw [ite_eq_right hid] at hpf
      obtain ⟨v1, hpush, hpf⟩ := bind_eq_ok hpf
      have heq := Result.ok_injective hpf
      subst heq
      have hval := vec_push_ok_spec hpush
      refine ⟨him.1, fun n hn => ?_, him.2.2⟩
      rw [hval, List.mem_append, List.mem_singleton] at hn
      rcases hn with hm | rfl
      · exact him.2.1 n hm
      · exact hv

private theorem mem_of_mem_set_cb {α : Type _} {l : List α} {i : Nat} {x y : α}
    (h : x ∈ l.set i y) : x ∈ l ∨ x = y := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ ht)
    | succ i =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases ih ht with h1 | rfl
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr rfl

private theorem indexMap_insert_bounded (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {idx : Kernel.ingest.Index} {v : Std.U32} {bound : Nat}
    (him : IndexMapValuesBounded im bound) (hv : v.val < bound) (hb64 : bound < 2 ^ 64)
    (hins : Kernel.parse.IndexMap.insert im idx v = .ok im') :
    IndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.insert at hins
  obtain ⟨s, hs, hins⟩ := bind_eq_ok hins
  cases s with
  | inr res =>
    have heq := Result.ok_injective hins
    subst heq
    cases idx with
    | Big _ => cases Result.ok_injective hs
    | Small u =>
      obtain ⟨r, _, hs⟩ := bind_eq_ok hs
      cases r with
      | Err _ => cases Result.ok_injective hs
      | Ok n1 =>
        obtain ⟨len, _, hs⟩ := bind_eq_ok hs
        by_cases hlt : n1 < len
        · rw [ite_eq_left hlt] at hs
          obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          have hs1_wf : match s1 with
              | .inl im1 => IndexMapValuesBounded im1 bound
              | .inr im1 => IndexMapValuesBounded im1 bound := by
            by_cases hlt_id : n1 < im.identity
            · rw [ite_eq_left hlt_id] at hs1
              dsimp only [lift] at hs1
              rw [Std.bind_ok] at hs1
              by_cases heqv : UScalar.cast .Usize v = n1
              · rw [ite_eq_left heqv] at hs1
                have h := Result.ok_injective hs1; subst h; exact him
              · rw [ite_eq_right heqv] at hs1
                obtain ⟨im1, hmat, hs1⟩ := bind_eq_ok hs1
                have h := Result.ok_injective hs1; subst h
                exact indexMap_materialize_identity_bounded him hmat
            · rw [ite_eq_right hlt_id] at hs1
              have h := Result.ok_injective hs1; subst h; exact him
          cases s1 with
          | inr im1 =>
            have h := Sum.inr.inj (Result.ok_injective hs); subst h; exact hs1_wf
          | inl im1 =>
            dsimp only [lift] at hs
            rw [Std.bind_ok] at hs
            cases hundo : im1.undo with
            | none =>
              rw [hundo] at hs
              dsimp only at hs
              obtain ⟨⟨cur, back⟩, hmut, hs⟩ := bind_eq_ok hs
              have h := Sum.inr.inj (Result.ok_injective hs); subst h
              have hset := vec_index_mut_set_mem hmut v
              refine ⟨hs1_wf.1, fun n hn => ?_, hs1_wf.2.2⟩
              rw [hset] at hn
              rcases mem_of_mem_set_cb hn with hm | rfl
              · exact hs1_wf.2.1 n hm
              · exact hv
            | some undo =>
              rw [hundo] at hs
              dsimp only at hs
              by_cases hlu : n1 < undo.dense
              · rw [ite_eq_left hlu] at hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨⟨cur, back⟩, hmut, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                have hset := vec_index_mut_set_mem hmut v
                refine ⟨hs1_wf.1, fun n hn => ?_, hs1_wf.2.2⟩
                rw [hset] at hn
                rcases mem_of_mem_set_cb hn with hm | rfl
                · exact hs1_wf.2.1 n hm
                · exact hv
              · rw [ite_eq_right hlu] at hs
                obtain ⟨⟨cur, back⟩, hmut, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                have hset := vec_index_mut_set_mem hmut v
                refine ⟨hs1_wf.1, fun n hn => ?_, hs1_wf.2.2⟩
                rw [hset] at hn
                rcases mem_of_mem_set_cb hn with hm | rfl
                · exact hs1_wf.2.1 n hm
                · exact hv
        · rw [ite_eq_right hlt] at hs
          by_cases heql : n1 = len
          · rw [ite_eq_left heql] at hs
            obtain ⟨⟨old, hm1⟩, hrem, hs⟩ := bind_eq_ok hs
            dsimp only at hs
            have hsp1 : ∀ p ∈ hm1.contents.entries, p.2.val < bound :=
              fun p hp => him.2.2 p (hashMap_remove_mem hrem hp)
            cases hundo : im.undo with
            | none =>
              rw [hundo] at hs
              dsimp only at hs
              obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
              have h := Sum.inr.inj (Result.ok_injective hs); subst h
              exact indexMap_push_fresh_bounded w64
                (im := { identity := im.identity, dense := im.dense, sparse := hm1, undo := none })
                ⟨him.1, him.2.1, hsp1⟩ hv hb64 hpf
            | some undo =>
              rw [hundo] at hs
              cases old with
              | some _ =>
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                exact indexMap_push_fresh_bounded w64
                  (im := { identity := im.identity, dense := im.dense, sparse := hm1, undo := _ })
                  ⟨him.1, him.2.1, hsp1⟩ hv hb64 hpf
              | none =>
                obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                exact indexMap_push_fresh_bounded w64
                  (im := { identity := im.identity, dense := im.dense, sparse := hm1, undo := some undo })
                  ⟨him.1, him.2.1, hsp1⟩ hv hb64 hpf
          · rw [ite_eq_right heql] at hs
            cases Result.ok_injective hs
  | inl index1 =>
    obtain ⟨_, _, hins⟩ := bind_eq_ok hins
    obtain ⟨undo_key, _, hins⟩ := bind_eq_ok hins
    obtain ⟨⟨_, hm1⟩, hhi, hins⟩ := bind_eq_ok hins
    have hsp : ∀ p ∈ hm1.contents.entries, p.2.val < bound := by
      intro p hp
      rcases hashMap_insert_mem hhi hp with hval | hmem
      · rw [hval]; exact hv
      · exact him.2.2 p hmem
    cases undo_key with
    | none =>
      have heq := Result.ok_injective hins; subst heq
      exact ⟨him.1, him.2.1, hsp⟩
    | some _ =>
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨_, _, hins⟩ := bind_eq_ok hins
      have heq := Result.ok_injective hins; subst heq
      exact ⟨him.1, him.2.1, hsp⟩

/-- Internal invariant on `self.clique`: whenever a clique is open, `defs.len < all.len` and
every name handle in `clique.all` is strictly below `arenaLen self.env.names`. -/
private def CliqueBoundsInv (self : Kernel.parse.Input) : Prop :=
  match self.clique with
  | none => True
  | some clique =>
    clique.defs.val.length < clique.all.val.length ∧
    ∀ n ∈ clique.all.val, n.val < arenaLen self.env.names

/-- Complete internal invariant propagated across states in `ReachableCliqueState`.
Kept `private` inside this module; public theorems take `hreach : ReachableCliqueState self`
as their caller premise. -/
private def CliqueStateWF (self : Kernel.parse.Input) : Prop :=
  NamesArenaWF self.env.names ∧
  0 < arenaLen self.env.names ∧
  CliqueBoundsInv self ∧
  IndexMapValuesBounded self.names (arenaLen self.env.names) ∧
  MapValuesBounded self.views.local (arenaLen self.env.names) ∧
  MapValuesBounded self.env.name_intern (arenaLen self.env.names) ∧
  self.env.compact_name_intern = none ∧
  self.env.written = none

private theorem visible_constant_bounded {self : Kernel.parse.Input} {bound : Nat}
    (hvis : MapValuesBounded self.views.local bound) {n m : Std.U32}
    (hn : n.val < bound)
    (hvc : Kernel.parse.views.Input.visible_constant self n = .ok m) :
    m.val < bound := by
  unfold Kernel.parse.views.Input.visible_constant at hvc
  obtain ⟨len0, _, hvc⟩ := bind_eq_ok hvc
  by_cases h0 : len0 = 0#usize
  · rw [ite_eq_left h0] at hvc
    have heq := Result.ok_injective hvc; subst heq; exact hn
  · rw [ite_eq_right h0] at hvc
    obtain ⟨o, ho, hvc⟩ := bind_eq_ok hvc
    obtain ⟨o1, ho1, hvc⟩ := bind_eq_ok hvc
    have heq := Result.ok_injective hvc; subst heq
    unfold Kernel.storage.Map.get at ho
    obtain ⟨oloc, holoc, ho⟩ := bind_eq_ok ho
    cases oloc with
    | none =>
      rw [hvis.2] at ho
      dsimp only [core.option.Option.is_none] at ho
      simp only [Option.isNone_none, ↓reduceIte] at ho
      have ho' := Result.ok_injective ho; subst ho'
      unfold core.option.OptionShared0T.copied at ho1
      have ho1' := Result.ok_injective ho1; subst ho1'
      exact hn
    | some v =>
      have ho' := Result.ok_injective ho; subst ho'
      simp only [core.option.OptionShared0T.copied] at ho1
      have ho1' := Result.ok_injective ho1; subst ho1'
      obtain ⟨k, hmem⟩ := hashMap_get_mem holoc
      exact hvis.1 (k, v) hmem

/-! ## Section 2: Preservation Across Constructors and Transitions -/

private theorem env_new_wf (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} (hnew : Kernel.env.Environment.new = .ok e) :
    NamesArenaWF e.names ∧
    arenaLen e.names = 1 ∧
    MapValuesBounded e.name_intern 1 ∧
    e.compact_name_intern = none ∧
    e.written = none := by
  unfold Kernel.env.Environment.new at hnew
  obtain ⟨e0, he0, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a0, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a1, ha1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a2, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨m, hm, hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨m1, back⟩, hmut, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a3, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨m2, _, hnew⟩ := bind_eq_ok hnew
  have heq := Result.ok_injective hnew
  subst heq
  unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨ar0, har0, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨ni0, hni0, he0⟩ := bind_eq_ok he0
  obtain ⟨cni0, hcni0, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨w0, hw0, he0⟩ := bind_eq_ok he0
  have he0' := Result.ok_injective he0
  subst he0'
  unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default
    Kernel.storage.Base.new at har0
  dsimp only [lift] at har0
  rw [Std.bind_ok, Std.bind_ok] at har0
  have har0' := Result.ok_injective har0
  subst har0'
  have hcni0' : cni0 = none := by
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hcni0
    exact (Result.ok_injective hcni0).symm
  have hw0' : w0 = none := by
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hw0
    exact (Result.ok_injective hw0).symm
  obtain ⟨hlen1, _, _, hwf1⟩ :=
    arena_push_wf w64 arena_default_wf
      (by simp [arenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref]) ha1
  have hni_wf : MapValuesBounded ni0 1 := map_default_bounded hni0
  have hm_wf : MapValuesBounded m 1 := map_insert_bounded hni_wf (by decide) hm
  -- `name_map_mut` only modifies `name_map`, `names_ledger`, `last_label`, `checking_cache`.
  have hmut_eq :
      (back m2).names = a1 ∧
      (back m2).name_intern = m ∧
      (back m2).compact_name_intern = cni0 ∧
      (back m2).written = w0 := by
    unfold Kernel.env.Environment.name_map_mut at hmut
    obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
    obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
    have := Result.ok_injective hmut; cases this
    exact ⟨rfl, rfl, rfl, rfl⟩
  rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2, hcni0', hw0']
  exact ⟨hwf1, by simpa [arenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref] using hlen1,
    hm_wf, rfl, rfl⟩

private theorem parse_input_new_wf (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok self) :
    CliqueStateWF self ∧ self.clique = none ∧ self.root = false := by
  unfold Kernel.parse.Input.new at hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, him, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  have heq := Result.ok_injective hnew
  subst heq
  obtain ⟨hnames_wf, hlen1, hni_wf, hcni, hwr⟩ := env_new_wf w64 he
  -- `im = IndexMap.from_iter [(Small 0, 0)]` has `IndexMapValuesBounded im 1`.
  have him_wf : IndexMapValuesBounded im 1 := by
    unfold Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at him
    obtain ⟨im0, him0, him⟩ := bind_eq_ok him
    obtain ⟨iter0, hiter0, him⟩ := bind_eq_ok him
    unfold Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default at him0
    obtain ⟨v0, hv0, him0⟩ := bind_eq_ok him0
    obtain ⟨hm0, hhm0, him0⟩ := bind_eq_ok him0
    obtain ⟨o0, _, him0⟩ := bind_eq_ok him0
    have him0' := Result.ok_injective him0
    subst him0'
    have hv0' : v0.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv0
      rw [← Result.ok_injective hv0]; rfl
    have hhm0' : hm0.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm0
      obtain ⟨_, _, hhm0⟩ := bind_eq_ok hhm0
      rw [← Result.ok_injective hhm0]; rfl
    have him0_wf : IndexMapValuesBounded
        { identity := core.default.DefaultUsize.default, dense := v0, sparse := hm0, undo := o0 } 1 :=
      ⟨by simp [core.default.DefaultUsize.default]; decide,
       (fun _ h => by rw [hv0'] at h; cases h),
       (fun _ h => by rw [hhm0'] at h; cases h)⟩
    have hiter0' : iter0 = ⟨[(Kernel.ingest.Index.Small 0#u64, 0#u32)]⟩ := by
      unfold Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
        Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at hiter0
      exact (Result.ok_injective hiter0).symm
    subst hiter0'
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at him
    simp only [Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
      Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok] at him
    obtain ⟨im1, hins1, him⟩ := bind_eq_ok him
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at him
    simp only [StdModel.arrayNext, Std.bind_ok] at him
    have him1_eq := Result.ok_injective him
    subst him1_eq
    exact indexMap_insert_bounded w64 him0_wf (by decide) (by decide) hins1
  have hmv_wf : MapValuesBounded mv.local 1 := by
    unfold Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨m7, hm7, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    have hmv' := Result.ok_injective hmv
    subst hmv'
    exact map_default_bounded hm7
  refine ⟨⟨hnames_wf, ?_, trivial, ?_, ?_, ?_, hcni, hwr⟩, rfl, rfl⟩
  · rw [hlen1]; exact Nat.zero_lt_one
  · rw [hlen1]; exact him_wf
  · rw [hlen1]; exact hmv_wf
  · rw [hlen1]; exact hni_wf

private theorem parse_input_new_root_wf (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input} (hnew : Kernel.parse.Input.new_root threads = .ok self) :
    CliqueStateWF self ∧ self.clique = none ∧ self.root = true := by
  unfold Kernel.parse.Input.new_root Kernel.parse.Input.into_root at hnew
  obtain ⟨i, hi, hnew⟩ := bind_eq_ok hnew
  have heq := Result.ok_injective hnew
  subst heq
  obtain ⟨hwf, hcl, _⟩ := parse_input_new_wf w64 hi
  exact ⟨hwf, hcl, rfl⟩

private theorem env_record_new_name_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {n n' : Std.U32} {key : Kernel.env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (hnames : NamesArenaWF env.names)
    (hlt : arenaLen env.names + 1 < 2 ^ 64)
    (hni : MapValuesBounded env.name_intern (arenaLen env.names + 1))
    (hcni : env.compact_name_intern = none)
    (hwr : env.written = none)
    (_hn : n.val = arenaLen env.names)
    (hrec : Kernel.env.Environment.record_new_name env n key display track = .ok (n', env')) :
    n' = n ∧
    arenaLen env'.names = arenaLen env.names + 1 ∧
    NamesArenaWF env'.names ∧
    MapValuesBounded env'.name_intern (arenaLen env'.names) ∧
    env'.compact_name_intern = none ∧
    env'.written = none := by
  unfold Kernel.env.Environment.record_new_name at hrec
  obtain ⟨a, _, hrec⟩ := bind_eq_ok hrec
  obtain ⟨s, hs, hrec⟩ := bind_eq_ok hrec
  cases s with
  | inr res =>
    have heq := Result.ok_injective hrec
    subst heq
    by_cases ht : track = true
    · rw [ite_eq_left ht] at hs; cases Result.ok_injective hs
    · rw [ite_eq_right ht] at hs
      dsimp only [lift] at hs; rw [Std.bind_ok] at hs
      obtain ⟨b, _, hs⟩ := bind_eq_ok hs
      cases b with
      | true => cases Result.ok_injective hs
      | false =>
        obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs
        have hres := Sum.inr.inj (Result.ok_injective hs)
        cases hres
        obtain ⟨hlen', _, _, hwf'⟩ := arena_push_wf w64 hnames hlt ha1
        exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
  | inl _ =>
    dsimp only [lift] at hrec; rw [Std.bind_ok] at hrec
    obtain ⟨a2, ha2, hrec⟩ := bind_eq_ok hrec
    obtain ⟨hlen', _, _, hwf'⟩ := arena_push_wf w64 hnames hlt ha2
    obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
    cases b with
    | true =>
      rw [Std.bind_ok] at hrec
      obtain ⟨b1, _, hrec⟩ := bind_eq_ok hrec
      cases b1 with
      | true =>
        have heq := Result.ok_injective hrec; cases heq
        exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
      | false =>
        obtain ⟨⟨m1, back⟩, hmut, hrec⟩ := bind_eq_ok hrec
        obtain ⟨m2, _, hrec⟩ := bind_eq_ok hrec
        have heq := Result.ok_injective hrec; cases heq
        have hmut_eq :
            (back m2).names = a2 ∧ (back m2).name_intern = env.name_intern ∧
            (back m2).compact_name_intern = env.compact_name_intern ∧
            (back m2).written = env.written := by
          unfold Kernel.env.Environment.name_map_mut at hmut
          obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
          obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
          have := Result.ok_injective hmut; cases this; exact ⟨rfl, rfl, rfl, rfl⟩
        rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2]
        exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
    | false =>
      obtain ⟨⟨o, get_mut_back⟩, _, hrec⟩ := bind_eq_ok hrec
      cases o with
      | none =>
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨b1, _, hrec⟩ := bind_eq_ok hrec
        cases b1 with
        | true =>
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
        | false =>
          obtain ⟨⟨m1, back⟩, hmut, hrec⟩ := bind_eq_ok hrec
          obtain ⟨m2, _, hrec⟩ := bind_eq_ok hrec
          have heq := Result.ok_injective hrec; cases heq
          have hmut_eq :
              (back m2).names = a2 ∧ (back m2).name_intern = env.name_intern ∧
              (back m2).compact_name_intern = env.compact_name_intern ∧
              (back m2).written = env.written := by
            unfold Kernel.env.Environment.name_map_mut at hmut
            obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
            obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
            have := Result.ok_injective hmut; cases this; exact ⟨rfl, rfl, rfl, rfl⟩
          rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2]
          exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
      | some map =>
        obtain ⟨⟨b1, map1⟩, _, hrec⟩ := bind_eq_ok hrec
        cases b1 with
        | true =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩
        | false =>
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, hlen', hwf', hlen' ▸ hni, hcni, hwr⟩

private theorem env_intern_name_in_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {key : Kernel.env.NameKey}
    {buf buf' : String} {track : Bool} {n : Std.U32}
    (hnames : NamesArenaWF env.names)
    (hni : MapValuesBounded env.name_intern (arenaLen env.names))
    (hcni : env.compact_name_intern = none)
    (hwr : env.written = none)
    (hpos : 0 < arenaLen env.names)
    (hint : Kernel.env.Environment.intern_name_in env key buf track = .ok (n, env', buf')) :
    arenaLen env.names ≤ arenaLen env'.names ∧
    n.val < arenaLen env'.names ∧
    NamesArenaWF env'.names ∧
    MapValuesBounded env'.name_intern (arenaLen env'.names) ∧
    env'.compact_name_intern = none ∧
    env'.written = none := by
  unfold Kernel.env.Environment.intern_name_in at hint
  obtain ⟨lenU, hlenU, hint⟩ := bind_eq_ok hint
  have hlenU_val := arena_len_eq_ok w64 hnames.1 hlenU
  obtain ⟨r, hr, hint⟩ := bind_eq_ok hint
  obtain ⟨nCand, hnCand, hint⟩ := bind_eq_ok hint
  have hnCand_val : nCand.val = arenaLen env.names := by
    cases r with
    | Err _ => unfold core.result.Result.expect at hnCand; simp at hnCand
    | Ok u =>
      unfold core.result.Result.expect at hnCand
      have hu := Result.ok_injective hnCand; subst hu
      unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
        core.num.tryFromUScalar at hr
      split at hr
      · rename_i hle
        have hu' := core.result.Result.Ok.inj (Result.ok_injective hr)
        subst hu'
        rw [← hlenU_val]
        simp only [UScalar.max, UScalarTy.U32_numBits_eq] at hle
        rw [UScalar.cast_val_eq]
        simp only [UScalarTy.U32_numBits_eq]
        exact Nat.mod_eq_of_lt (by omega)
      · cases Result.ok_injective hr
  obtain ⟨⟨e, entry_back⟩, hent, hint⟩ := bind_eq_ok hint
  have hent_spec := map_entry_spec hni hent
  cases e with
  | Occupied found =>
    have heq := Result.ok_injective hint; cases heq
    exact ⟨Nat.le_refl _, hent_spec.1, hnames, hent_spec.2, hcni, hwr⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wk_back⟩, hwk, hint⟩ := bind_eq_ok hint
    obtain ⟨hwk_vac, hwk_ins⟩ := hent_spec key1 entry1 wk_back hwk
    obtain ⟨s, hs, hint⟩ := bind_eq_ok hint
    cases s with
    | inr res =>
      have heq := Result.ok_injective hint; subst heq
      cases key1 with
      | Root =>
        have hres := Sum.inr.inj (Result.ok_injective hs); cases hres
        exact ⟨Nat.le_refl _, hpos, hnames, hwk_vac, hcni, hwr⟩
      | Str _ _ =>
        obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
      | Num _ _ =>
        obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
    | inl t =>
      rcases t with ⟨buf1, key2, display⟩
      obtain ⟨_, _, hint⟩ := bind_eq_ok hint
      obtain ⟨_, hassert, hint⟩ := bind_eq_ok hint
      have hlt64 : arenaLen env.names + 1 < 2 ^ 64 := by
        have hcand32 : nCand.val < 2 ^ 32 := by
          have := nCand.hBounds; simp [UScalarTy.U32_numBits_eq] at this; exact this
        omega
      obtain ⟨entry2, hins2, hint⟩ := bind_eq_ok hint
      obtain ⟨⟨found, self1⟩, hrec, hint⟩ := bind_eq_ok hint
      have heq := Result.ok_injective hint; cases heq
      have hni' : MapValuesBounded (entry_back (.Vacant (wk_back entry2))) (arenaLen env.names + 1) := by
        have hni_up := mapValuesBounded_mono (Nat.le_succ _) hni
        have hent_up := map_entry_spec hni_up hent
        exact (hent_up key1 entry1 wk_back hwk).2 nCand entry2 (by omega) hins2
      obtain ⟨rfl, hlen', hwf', hni'', hcni', hwr'⟩ :=
        env_record_new_name_wf w64
          (env := { env with name_intern := entry_back (.Vacant (wk_back entry2)) })
          hnames hlt64 hni' hcni hwr hnCand_val hrec
      dsimp only at hlen'
      exact ⟨by omega, by omega, hwf', hni'', hcni', hwr'⟩

private theorem parse_input_name_record_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {id pre : Kernel.ingest.Index}
    {part : Kernel.ingest.NamePart}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : CliqueStateWF self)
    (hrec : Kernel.parse.Input.name_record self id pre part = .ok (r, self')) :
    CliqueStateWF self' ∧
    self'.clique = self.clique ∧
    arenaLen self.env.names ≤ arenaLen self'.env.names := by
  obtain ⟨hnames, hpos, hcl, him, hvis, hni, hcni, hwr⟩ := hwf
  unfold Kernel.parse.Input.name_record at hrec
  obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
  cases b with
  | true =>
    obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
    have heq := Result.ok_injective hrec; cases heq
    exact ⟨⟨hnames, hpos, hcl, him, hvis, hni, hcni, hwr⟩, rfl, Nat.le_refl _⟩
  | false =>
    obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
    cases r1 with
    | Err _ =>
      have heq := Result.ok_injective hrec; cases heq
      exact ⟨⟨hnames, hpos, hcl, him, hvis, hni, hcni, hwr⟩, rfl, Nat.le_refl _⟩
    | Ok val =>
      cases part with
      | Str part1 =>
        obtain ⟨self1, hrnp, hrec⟩ := bind_eq_ok hrec
        have hrnp_eq :
            self1.env = self.env ∧ self1.names = self.names ∧
            self1.clique = self.clique ∧ self1.views.local = self.views.local := by
          unfold Kernel.parse.views.Input.read_name_part at hrnp
          obtain ⟨_, _, hrnp⟩ := bind_eq_ok hrnp
          obtain ⟨_, _, hrnp⟩ := bind_eq_ok hrnp
          split at hrnp
          · obtain ⟨b1, _, hrnp⟩ := bind_eq_ok hrnp
            cases b1 <;> (have := Result.ok_injective hrnp; subst this; exact ⟨rfl, rfl, rfl, rfl⟩)
          · have := Result.ok_injective hrnp; subst this; exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨n, e'⟩, hstr, hrec⟩ := bind_eq_ok hrec
        obtain ⟨im', him', hrec⟩ := bind_eq_ok hrec
        have heq := Result.ok_injective hrec; cases heq
        unfold Kernel.env.Environment.str_name at hstr
        obtain ⟨buf, _, hstr⟩ := bind_eq_ok hstr
        rw [hrnp_eq.1] at hstr
        obtain ⟨⟨n0, e0, _⟩, hstr_in, hstr⟩ := bind_eq_ok hstr
        have hstr' := Result.ok_injective hstr; cases hstr'
        unfold Kernel.env.Environment.str_name_in at hstr_in
        rw [hcni] at hstr_in
        unfold core.option.Option.as_mut at hstr_in
        simp only [Std.bind_ok] at hstr_in
        obtain ⟨_, _, hint⟩ := bind_eq_ok hstr_in
        dsimp only at hint
        obtain ⟨hle, hn_lt, hnames', hni', hcni', hwr'⟩ :=
          env_intern_name_in_wf w64
            (env := { self.env with compact_name_intern := none }) hnames hni rfl hwr hpos hint
        have him_mono := indexMapValuesBounded_mono hle (hrnp_eq.2.1 ▸ him)
        have him'_wf := indexMap_insert_bounded w64 him_mono hn_lt hnames'.1 him'
        have hcl' : CliqueBoundsInv { self1 with env := e', names := im' } := by
          unfold CliqueBoundsInv at hcl ⊢
          rw [hrnp_eq.2.2.1]
          cases hsc : self.clique with
          | none => trivial
          | some c =>
            rw [hsc] at hcl
            exact ⟨hcl.1, fun m hm => Nat.lt_of_lt_of_le (hcl.2 m hm) hle⟩
        have hvis' : MapValuesBounded
            ({ self1 with env := e', names := im' } : Kernel.parse.Input).views.local
            (arenaLen e'.names) := by
          change MapValuesBounded self1.views.local (arenaLen e'.names)
          rw [hrnp_eq.2.2.2]
          exact mapValuesBounded_mono hle hvis
        exact ⟨⟨hnames', Nat.lt_of_lt_of_le hpos hle, hcl', him'_wf, hvis', hni', hcni', hwr'⟩,
          hrnp_eq.2.2.1, hle⟩
      | Num i =>
        obtain ⟨⟨n, e'⟩, hnum, hrec⟩ := bind_eq_ok hrec
        obtain ⟨im', him', hrec⟩ := bind_eq_ok hrec
        have heq := Result.ok_injective hrec; cases heq
        unfold Kernel.env.Environment.num_name at hnum
        obtain ⟨buf, _, hnum⟩ := bind_eq_ok hnum
        obtain ⟨⟨n0, e0, _⟩, hnum_in, hnum⟩ := bind_eq_ok hnum
        have hnum' := Result.ok_injective hnum; cases hnum'
        unfold Kernel.env.Environment.num_name_in at hnum_in
        rw [hcni] at hnum_in
        unfold core.option.Option.as_mut at hnum_in
        simp only [Std.bind_ok] at hnum_in
        dsimp at hnum_in
        obtain ⟨hle, hn_lt, hnames', hni', hcni', hwr'⟩ :=
          env_intern_name_in_wf w64
            (env := { self.env with compact_name_intern := none }) hnames hni rfl hwr hpos hnum_in
        have him_mono := indexMapValuesBounded_mono hle him
        have him'_wf := indexMap_insert_bounded w64 him_mono hn_lt hnames'.1 him'
        have hcl' : CliqueBoundsInv { self with env := e', names := im' } := by
          unfold CliqueBoundsInv at hcl ⊢
          cases hsc : self.clique with
          | none => trivial
          | some c =>
            rw [hsc] at hcl
            exact ⟨hcl.1, fun m hm => Nat.lt_of_lt_of_le (hcl.2 m hm) hle⟩
        have hvis' := mapValuesBounded_mono hle hvis
        exact ⟨⟨hnames', Nat.lt_of_lt_of_le hpos hle, hcl', him'_wf, hvis', hni', hcni', hwr'⟩,
          rfl, hle⟩

private theorem parse_input_level_record_wf
    {self self' : Kernel.parse.Input} {id : Kernel.ingest.Index} {lvl : Kernel.ingest.LevelRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : CliqueStateWF self)
    (hrec : Kernel.parse.Input.level_record self id lvl = .ok (r, self')) :
    CliqueStateWF self' ∧
    self'.clique = self.clique ∧
    self'.env = self.env ∧
    self'.names = self.names ∧
    self'.views = self.views := by
  unfold Kernel.parse.Input.level_record at hrec
  obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
  cases b with
  | true =>
    obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
    have heq := Result.ok_injective hrec; cases heq
    exact ⟨hwf, rfl, rfl, rfl, rfl⟩
  | false =>
    cases lvl with
    | Succ a =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Param a =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Max a b1 =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
          have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | IMax a b1 =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
          have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩

private theorem parse_input_expr_record_loop_eq {i : Kernel.parse.Input} :
    ∀ iter levels s,
      Kernel.parse.Input.expr_record_loop iter i levels = .ok s →
      match s with
      | .inl (i', _) => i' = i
      | .inr (_, i') => i' = i := by
  partial_induct Kernel.parse.Input.expr_record_loop
  intro _ ih iter levels s hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; rfl
  | some l =>
    obtain ⟨r, _, hloop⟩ := bind_eq_ok hloop
    cases r with
    | Err e =>
      have := Result.ok_injective hloop; subst this; rfl
    | Ok val =>
      obtain ⟨levels1, _, hloop⟩ := bind_eq_ok hloop
      exact ih iter1 levels1 s hloop

private theorem parse_input_expr_record_wf
    {self self' : Kernel.parse.Input} {id : Kernel.ingest.Index} {expr : Kernel.ingest.ExprRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : CliqueStateWF self)
    (hrec : Kernel.parse.Input.expr_record self id expr = .ok (r, self')) :
    CliqueStateWF self' ∧
    self'.clique = self.clique ∧
    self'.env = self.env ∧
    self'.names = self.names ∧
    self'.views = self.views := by
  unfold Kernel.parse.Input.expr_record at hrec
  obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
  cases b with
  | true =>
    obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
    have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
  | false =>
    cases expr with
    | BVar _ =>
      obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
      obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
      have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | «Sort» _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Const _ _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨n1, _, hrec1⟩ := bind_eq_ok hrec
        obtain ⟨iter, _, hrec2⟩ := bind_eq_ok hrec1
        obtain ⟨s, hs, hrec3⟩ := bind_eq_ok hrec2
        have hloop := parse_input_expr_record_loop_eq _ _ _ hs
        cases s with
        | inr p =>
          have heq := Result.ok_injective hrec3
          cases heq
          dsimp only at hloop; subst hloop
          exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | inl p =>
          rcases p with ⟨i1, levels1⟩
          dsimp only at hloop; subst hloop
          obtain ⟨_, _, hrec4⟩ := bind_eq_ok hrec3
          obtain ⟨⟨_, _⟩, _, hrec5⟩ := bind_eq_ok hrec4
          obtain ⟨_, _, hrec6⟩ := bind_eq_ok hrec5
          have := Result.ok_injective hrec6; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | App _ _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
          have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Binder _ lambda _ _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨r3, _, hrec⟩ := bind_eq_ok hrec
          cases r3 with
          | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            cases lambda <;> (
              dsimp at hrec
              obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
              obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
              have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩)
    | Let _ _ _ _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨r3, _, hrec⟩ := bind_eq_ok hrec
          cases r3 with
          | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨r4, _, hrec⟩ := bind_eq_ok hrec
            cases r4 with
            | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
              obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
              have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Proj _ _ _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨r2, _, hrec⟩ := bind_eq_ok hrec
        cases r2 with
        | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
          have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Nat _ =>
      dsimp only [lift] at hrec; rw [Std.bind_ok] at hrec
      obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
      obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
      have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | Str _ =>
      obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
      dsimp only [lift] at hrec; rw [Std.bind_ok] at hrec
      obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
      obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
      have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
    | MData _ =>
      obtain ⟨r1, _, hrec⟩ := bind_eq_ok hrec
      cases r1 with
      | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        have := Result.ok_injective hrec; cases this; exact ⟨hwf, rfl, rfl, rfl, rfl⟩

private theorem parse_input_name_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : IndexMapValuesBounded self.names bound)
    {v : Kernel.json.Value} {n : Std.U32}
    (hname : Kernel.parse.Input.name self v = .ok (.Ok n)) :
    n.val < bound := by
  unfold Kernel.parse.Input.name at hname
  obtain ⟨r, _, hname⟩ := bind_eq_ok hname
  cases r with
  | Err _ => cases Result.ok_injective hname
  | Ok idx =>
    obtain ⟨o, ho, hname⟩ := bind_eq_ok hname
    cases o with
    | none =>
      unfold core.option.Option.ok_or_else at hname
      obtain ⟨_, _, hname⟩ := bind_eq_ok hname
      cases Result.ok_injective hname
    | some val =>
      unfold core.option.Option.ok_or_else at hname
      have heq := core.result.Result.Ok.inj (Result.ok_injective hname)
      subst heq
      exact indexMap_get_bounded w64 him ho

private theorem parse_input_names_loop_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : IndexMapValuesBounded self.names bound) :
    ∀ iter acc res,
      (∀ n ∈ acc.val, n.val < bound) →
      Kernel.parse.Input.impl.names_loop iter self acc = .ok (.inl res) →
      ∀ n ∈ res.1.val, n.val < bound := by
  partial_induct Kernel.parse.Input.impl.names_loop
  intro _ ih iter acc res hacc hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have heq := Sum.inl.inj (Result.ok_injective hloop)
    subst heq; exact hacc
  | some elem =>
    obtain ⟨r, hr, hloop⟩ := bind_eq_ok hloop
    cases r with
    | Err _ => cases Result.ok_injective hloop
    | Ok val =>
      have hval := parse_input_name_bounded w64 him hr
      obtain ⟨acc1, hpush, hloop⟩ := bind_eq_ok hloop
      have hpush_val := vec_push_ok_spec hpush
      refine ih iter1 acc1 res (fun n hn => ?_) hloop
      rw [hpush_val, List.mem_append, List.mem_singleton] at hn
      rcases hn with hm | rfl
      · exact hacc n hm
      · exact hval

private theorem parse_input_constant_names_loop_bounded
    {self : Kernel.parse.Input} {bound : Nat}
    (hvis : MapValuesBounded self.views.local bound) :
    ∀ names i res,
      (∀ n ∈ names.val, n.val < bound) →
      Kernel.parse.Input.constant_names_loop self names i = .ok res →
      ∀ n ∈ res.val, n.val < bound := by
  partial_induct Kernel.parse.Input.constant_names_loop
  intro _ ih names i res hnames hloop
  dsimp only at hloop
  by_cases hlt : i < alloc.vec.Vec.len names
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨i2, hi2, hloop⟩ := bind_eq_ok hloop
    obtain ⟨hi2_lt, hi2_eq⟩ := vec_index_usize_eq_ok hi2
    have hi2_b : i2.val < bound := by
      rw [hi2_eq]; exact hnames _ (List.getElem_mem hi2_lt)
    obtain ⟨i3, hi3, hloop⟩ := bind_eq_ok hloop
    have hi3_b := visible_constant_bounded hvis hi2_b hi3
    obtain ⟨⟨_, back⟩, hmut, hloop⟩ := bind_eq_ok hloop
    obtain ⟨i4, _, hloop⟩ := bind_eq_ok hloop
    have hset := vec_index_mut_set_mem hmut i3
    refine ih (back i3) i4 res (fun n hn => ?_) hloop
    rw [hset] at hn
    rcases mem_of_mem_set_cb hn with hm | rfl
    · exact hnames n hm
    · exact hi3_b
  · rw [ite_eq_right hlt] at hloop
    have heq := Result.ok_injective hloop; subst heq; exact hnames

private theorem parse_input_constant_names_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : IndexMapValuesBounded self.names bound)
    (hvis : MapValuesBounded self.views.local bound)
    {v : Kernel.json.Value} {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names self v = .ok (.Ok all)) :
    ∀ n ∈ all.val, n.val < bound := by
  unfold Kernel.parse.Input.constant_names at hcn
  obtain ⟨r, hr, hcn⟩ := bind_eq_ok hcn
  cases r with
  | Err _ => cases Result.ok_injective hcn
  | Ok rawNames =>
    obtain ⟨res, hloop, hcn⟩ := bind_eq_ok hcn
    have heq := core.result.Result.Ok.inj (Result.ok_injective hcn)
    subst heq
    unfold Kernel.parse.Input.impl.names at hr
    obtain ⟨re, _, hr⟩ := bind_eq_ok hr
    cases re with
    | Err _ => cases Result.ok_injective hr
    | Ok elems =>
      obtain ⟨s, hs, hr⟩ := bind_eq_ok hr
      cases s with
      | inr _ =>
        have hr' := Result.ok_injective hr
        subst hr'
        -- unreachable: `names_loop` only returns `.inr (.Err _)`
        have hne : ∀ iter acc errRes,
            Kernel.parse.Input.impl.names_loop iter self acc = .ok (.inr errRes) →
            ∀ v', errRes ≠ .Ok v' := by
          partial_induct Kernel.parse.Input.impl.names_loop
          intro _ ih iter acc errRes hnl v'
          obtain ⟨⟨o, iter1⟩, _, hnl⟩ := bind_eq_ok hnl
          cases o with
          | none => cases Result.ok_injective hnl
          | some elem =>
            obtain ⟨r1, _, hnl⟩ := bind_eq_ok hnl
            cases r1 with
            | Err _ =>
              have := Sum.inr.inj (Result.ok_injective hnl); subst this; intro h; cases h
            | Ok _ =>
              obtain ⟨acc1, _, hnl⟩ := bind_eq_ok hnl
              exact ih iter1 acc1 errRes hnl v'
        exact absurd rfl (hne elems _ _ hs rawNames)
      | inl p =>
        have hp := core.result.Result.Ok.inj (Result.ok_injective hr)
        subst hp
        have hraw := parse_input_names_loop_bounded w64 him elems _ p
          (fun _ hm => by simp [alloc.vec.Vec.new] at hm) hs
        exact parse_input_constant_names_loop_bounded hvis _ 0#usize res hraw hloop

/-- Internal field-preservation predicate for `mutual_definition_block` and its helpers. -/
private def PreservesCliqueFields (self self' : Kernel.parse.Input) : Prop :=
  self'.clique = self.clique ∧
  self'.env.names = self.env.names ∧
  self'.env.name_intern = self.env.name_intern ∧
  self'.env.compact_name_intern = self.env.compact_name_intern ∧
  self'.env.written = self.env.written ∧
  self'.names = self.names ∧
  self'.views.local = self.views.local

private theorem preservesCliqueFields_refl (self : Kernel.parse.Input) :
    PreservesCliqueFields self self :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesCliqueFields_trans {a b c : Kernel.parse.Input}
    (h1 : PreservesCliqueFields a b) (h2 : PreservesCliqueFields b c) :
    PreservesCliqueFields a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem cliqueStateWF_of_preserves {self self' : Kernel.parse.Input}
    (hwf : CliqueStateWF self) (hp : PreservesCliqueFields self self') :
    CliqueStateWF self' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hwf
  obtain ⟨hcl, hna, hni, hcni, hwr, hns, hloc⟩ := hp
  have hlen : arenaLen self'.env.names = arenaLen self.env.names := by
    unfold arenaLen; rw [hna]
  refine ⟨hna ▸ h1, hlen.symm ▸ h2, ?_, ?_, ?_, ?_, hcni.trans h7, hwr.trans h8⟩
  · unfold CliqueBoundsInv at h3 ⊢
    rw [hcl]
    cases hsc : self.clique with
    | none => trivial
    | some c =>
      rw [hsc] at h3
      exact ⟨h3.1, fun n hn => hlen.symm ▸ h3.2 n hn⟩
  · rw [hlen, hns]; exact h4
  · rw [hlen, hloc]; exact h5
  · rw [hlen, hni]; exact h6

private theorem string_literal_support_preserves {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.string_literal_support self = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.string_literal_support at h
  cases hsp : self.string_package with
  | true =>
    rw [hsp, ite_eq_left rfl] at h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  | false =>
    rw [hsp, ite_eq_right Bool.false_ne_true] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _

private theorem check_uninterpreted_expr_loop0_loop0_eq
    {params : Slice Std.U32} {i : Kernel.parse.Input} {root : Std.U32}
    {rejects_unsafe : Bool} {m : Kernel.scope_backend.Meta}
    {seen : std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec Std.U32} {expr expr1 nm : Std.U32} {empty : Bool}
    {s : Kernel.scope_backend.Storage} {nm1 : Std.U32} {empty1 : Bool}
    {arity : Std.Usize}
    {levels : smallvec.SmallVec (Array Std.U32 4#usize) Std.U32}
    {s1 : Slice Std.U32} :
    ∀ iter res,
      Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m
        seen todo expr expr1 nm empty s nm1 empty1 arity levels s1 = .ok res →
      match res with
      | .inl i' => i' = i
      | .inr (_, i') => i' = i := by
  partial_induct Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0
  intro _ ih iter res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none => have := Result.ok_injective hloop; subst this; rfl
  | some level =>
    obtain ⟨b, _, hloop⟩ := bind_eq_ok hloop
    cases b with
    | true => exact ih iter1 res hloop
    | false =>
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      have := Result.ok_injective hloop; subst this; rfl

private theorem check_uninterpreted_expr_loop0_preserves
    {params : Slice Std.U32} {scope : Slice (Std.U32 × Std.Usize)}
    {root : Std.U32} {rej : Bool} {m : Kernel.scope_backend.Meta} :
    ∀ ret self seen res,
      Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope ret self root rej m seen =
        .ok res →
      PreservesCliqueFields self (match res with | .inl s => s | .inr (_, s) => s) := by
  partial_induct Kernel.parse.Input.check_uninterpreted_expr_loop0
  intro _ ih ret self seen res hloop
  dsimp only at hloop
  obtain ⟨⟨o, ret1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
  | some expr =>
    obtain ⟨⟨ins, seen1⟩, _, hloop⟩ := bind_eq_ok hloop
    cases ins with
    | false => exact ih ret1 self seen1 res hloop
    | true =>
      obtain ⟨s, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨nv, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
      have hs1_pres :
          match s1 with
          | .inl _ => True
          | .inr (.inl (self1, _, _)) => PreservesCliqueFields self self1
          | .inr (.inr (_, self1)) => PreservesCliqueFields self self1 := by
        cases nv with
        | Bound _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Free _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | «Sort» _ =>
          obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
          cases b1 with
          | true =>
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | false =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Const nm empty =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases s3 with
            | inl p =>
              rcases p with ⟨r0, t0⟩
              have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
            | inr t =>
              have := Result.ok_injective hs1; subst this
              cases s2 with
              | inr _ => cases Result.ok_injective hs3
              | inl p2 =>
                rcases p2 with ⟨seen2, todo2, arity2⟩
                obtain ⟨levels, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨i2, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                cases s4 with
                | inl _ => cases Result.ok_injective hs3
                | inr t1 =>
                  have ht1 := Sum.inr.inj (Result.ok_injective hs3); subst ht1
                  by_cases hne : (arity2 != i2) = true
                  · rw [ite_eq_left hne] at hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    cases Result.ok_injective hs4
                  · rw [ite_eq_right hne] at hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
                    have heq6 := check_uninterpreted_expr_loop0_loop0_eq _ _ hs6
                    cases s6 with
                    | inr _ => cases Result.ok_injective hs4
                    | inl i3 =>
                      have h := Sum.inr.inj (Result.ok_injective hs4); cases h
                      dsimp only at heq6; subst heq6
                      exact preservesCliqueFields_refl _
        | App _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Let _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Proj _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ =>
              have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
            | inr t2 =>
              have := Result.ok_injective hs1; subst this
              cases r with
              | Err _ => cases Result.ok_injective hs2
              | Ok _ =>
                obtain ⟨s3, _, hs2⟩ := bind_eq_ok hs2
                cases s3 with
                | inr _ => cases Result.ok_injective hs2
                | inl p3 =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  have h := Sum.inr.inj (Result.ok_injective hs2); cases h
                  exact preservesCliqueFields_refl _
        | Nat =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Ok _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Str =>
          obtain ⟨⟨r1, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
          have hpr := string_literal_support_preserves hsup
          cases r1 with
          | Ok _ => have := Result.ok_injective hs1; subst this; exact hpr
          | Err _ => have := Result.ok_injective hs1; subst this; exact hpr
      obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
      have hs2_pres :
          match s2 with
          | .inl (self1, _, _) => PreservesCliqueFields self self1
          | .inr (_, self1) => PreservesCliqueFields self self1 := by
        cases s1 with
        | inl _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; exact preservesCliqueFields_refl _
        | inr s1' =>
          have := Result.ok_injective hs2; subst this
          cases s1' with
          | inl p => exact hs1_pres
          | inr p => exact hs1_pres
      cases s3 with
      | inl p =>
        have := Result.ok_injective hloop; subst this
        cases s2 with
        | inl _ => cases Result.ok_injective hs3
        | inr q =>
          have := Sum.inl.inj (Result.ok_injective hs3); subst this; exact hs2_pres
      | inr t =>
        cases s2 with
        | inr _ => cases Result.ok_injective hs3
        | inl q =>
          rcases q with ⟨self1', seen2', todo2'⟩
          have h := Sum.inr.inj (Result.ok_injective hs3); subst h
          exact preservesCliqueFields_trans hs2_pres (ih todo2' self1' seen2' res hloop)

private theorem check_uninterpreted_expr_preserves
    {self self' : Kernel.parse.Input} {root : Std.U32} {params : Slice Std.U32}
    {scope : Slice (Std.U32 × Std.Usize)} {rej : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_uninterpreted_expr self root params scope rej = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.check_uninterpreted_expr at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  by_cases hf : m.free ≠ 0#u32
  · rw [ite_eq_left (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  · rw [ite_eq_right (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hp := check_uninterpreted_expr_loop0_preserves _ self _ s1 hs1
    cases s1 with
    | inl s => have := Result.ok_injective h; cases this; exact hp
    | inr p => have := Result.ok_injective h; cases this; exact hp

private theorem refresh_context_preserves {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.views.Input.refresh_context at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases force with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _

private theorem env_insert_arc_preserves {env env' : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwr : env.written = none)
    (h : Kernel.env.Environment.insert_arc env d = .ok (r, env')) :
    env'.names = env.names ∧
    env'.name_intern = env.name_intern ∧
    env'.compact_name_intern = env.compact_name_intern ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.insert_arc at h
  obtain ⟨d1, _, h⟩ := bind_eq_ok h
  by_cases h0 : d1.name = 0#u32
  · rw [ite_eq_left h0] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h0] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hput_pres : ∀ (e1 e2 : Kernel.env.Environment),
        e1.written = none →
        e1.names = env.names → e1.name_intern = env.name_intern →
        e1.compact_name_intern = env.compact_name_intern →
        Kernel.env.Environment.put e1 d = .ok e2 →
        e2.names = env.names ∧ e2.name_intern = env.name_intern ∧
        e2.compact_name_intern = env.compact_name_intern ∧ e2.written = none := by
      intro e1 e2 hw1 hna hni hcni hput
      unfold Kernel.env.Environment.put at hput
      rw [hw1] at hput
      obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
      obtain ⟨_, _, hput⟩ := bind_eq_ok hput
      obtain ⟨m1, _, hput⟩ := bind_eq_ok hput
      have hdm_eq :
          (back m1).names = e1.names ∧ (back m1).name_intern = e1.name_intern ∧
          (back m1).compact_name_intern = e1.compact_name_intern ∧
          (back m1).written = e1.written := by
        unfold Kernel.env.Environment.decls_mut at hdm
        obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
        obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
        have := Result.ok_injective hdm; cases this; exact ⟨rfl, rfl, rfl, rfl⟩
      have := Result.ok_injective hput; subst this
      exact ⟨hdm_eq.1.trans hna, hdm_eq.2.1.trans hni, hdm_eq.2.2.1.trans hcni, hdm_eq.2.2.2.trans hw1⟩
    cases s with
    | inr p =>
      have heq := Result.ok_injective h; subst heq
      cases b with
      | true => cases Result.ok_injective hs
      | false =>
        rw [hwr] at hs
        dsimp only [core.option.Option.is_none] at hs
        simp only [Bool.false_eq_true, Option.isNone_none, ↓reduceIte] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp := Sum.inr.inj (Result.ok_injective hs); subst hp
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨o, back⟩, _, hs1⟩ := bind_eq_ok hs1
          cases o with
          | none => cases Result.ok_injective hs1
          | some _ =>
            obtain ⟨⟨b2, _⟩, _, hs1⟩ := bind_eq_ok hs1
            cases b2 with
            | true =>
              obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
              have := Sum.inr.inj (Result.ok_injective hs1); cases this
              exact ⟨rfl, rfl, rfl, hwr.symm⟩
            | false =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              have := Sum.inr.inj (Result.ok_injective hs1); cases this
              exact ⟨rfl, rfl, rfl, hwr.symm⟩
    | inl e1 =>
      have he1_eq :
          e1.names = env.names ∧ e1.name_intern = env.name_intern ∧
          e1.compact_name_intern = env.compact_name_intern ∧ e1.written = none := by
        cases b with
        | true => have := Sum.inl.inj (Result.ok_injective hs); subst this; exact ⟨rfl, rfl, rfl, hwr⟩
        | false =>
          rw [hwr] at hs
          dsimp only [core.option.Option.is_none] at hs
          simp only [Bool.false_eq_true, Option.isNone_none, ↓reduceIte] at hs
          obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          cases s1 with
          | inr _ => cases Result.ok_injective hs
          | inl a =>
            have ha := Sum.inl.inj (Result.ok_injective hs); subst ha
            exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      cases b2 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this
        exact ⟨he1_eq.1, he1_eq.2.1, he1_eq.2.2.1, he1_eq.2.2.2.trans hwr.symm⟩
      | false =>
        obtain ⟨e2, hput, h⟩ := bind_eq_ok h
        have hp := hput_pres e1 e2 he1_eq.2.2.2 he1_eq.1 he1_eq.2.1 he1_eq.2.2.1 hput
        have := Result.ok_injective h; cases this
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hwr.symm⟩

private theorem insert_decl_preserves {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwr : self.env.written = none)
    (h : Kernel.parse.Input.insert_decl self d = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.insert_decl Kernel.parse.Input.insert_decl_arc at h
  dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok] at h
  obtain ⟨⟨r1, e⟩, hins, h⟩ := bind_eq_ok h
  have he := env_insert_arc_preserves hwr hins
  have hmid : PreservesCliqueFields self { self with env := e } :=
    ⟨rfl, he.1, he.2.1, he.2.2.1, he.2.2.2, rfl, rfl⟩
  cases r1 with
  | Err _ => have := Result.ok_injective h; cases this; exact hmid
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | false => have := Result.ok_injective h; cases this; exact hmid
    | true =>
      obtain ⟨self1, href, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; cases this
      exact preservesCliqueFields_trans hmid (refresh_context_preserves href)

private theorem mutual_definitions_loop0_loop0_preserves
    {names : alloc.vec.Vec Std.U32} {scope : alloc.vec.Vec (Std.U32 × Std.Usize)} :
    ∀ iter self res,
      self.env.written = none →
      Kernel.parse.Input.mutual_definitions_loop0_loop0 iter self names scope = .ok res →
      PreservesCliqueFields self (match res with | .inl s => s | .inr (_, s) => s) := by
  partial_induct Kernel.parse.Input.mutual_definitions_loop0_loop0
  intro _ ih iter self res hwr hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none => have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
  | some p =>
    obtain ⟨⟨r, self1⟩, hins, hloop⟩ := bind_eq_ok hloop
    have hp1 := insert_decl_preserves hwr hins
    cases r with
    | Err _ => have := Result.ok_injective hloop; subst this; exact hp1
    | Ok _ =>
      obtain ⟨cnt1, _, hloop⟩ := bind_eq_ok hloop
      have hwr1 : ({ self1 with count := cnt1 } : Kernel.parse.Input).env.written = none :=
        hp1.2.2.2.2.1.trans hwr
      have hp2 := ih iter1 { self1 with count := cnt1 } res hwr1 hloop
      exact preservesCliqueFields_trans hp1 hp2

private theorem mutual_definitions_loop0_preserves :
    ∀ self decls names scope iter res,
      self.env.written = none →
      Kernel.parse.Input.mutual_definitions_loop0 self decls names scope iter = .ok res →
      PreservesCliqueFields self (match res with | .inl (_, s) => s | .inr s => s) := by
  partial_induct Kernel.parse.Input.mutual_definitions_loop0
  intro _ ih self decls names scope iter res hwr hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    obtain ⟨iter2, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hp1 := mutual_definitions_loop0_loop0_preserves iter2 self s1 hwr hs1
    cases s1 with
    | inl s' =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hp1
    | inr p =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hp1
  | some p =>
    rcases p with ⟨d, value⟩
    obtain ⟨r, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hs1_pres :
        match s1 with
        | .inl (_, self1) => PreservesCliqueFields self self1
        | .inr (self1, _, _, _, _) => PreservesCliqueFields self self1 := by
      cases r with
      | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
      | Ok _ =>
        obtain ⟨bt, _, hs1⟩ := bind_eq_ok hs1
        cases bt with
        | true =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | false =>
          obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
          cases r1 with
          | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | Ok _ =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨r3, self1⟩, hc1, hs1⟩ := bind_eq_ok hs1
              have hp1 := check_uninterpreted_expr_preserves hc1
              obtain ⟨r4, _, hs1⟩ := bind_eq_ok hs1
              cases r4 with
              | Err _ => have := Result.ok_injective hs1; subst this; exact hp1
              | Ok _ =>
                obtain ⟨⟨r5, self2⟩, hc2, hs1⟩ := bind_eq_ok hs1
                have hp2 := preservesCliqueFields_trans hp1 (check_uninterpreted_expr_preserves hc2)
                obtain ⟨r6, _, hs1⟩ := bind_eq_ok hs1
                cases r6 with
                | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
                | Ok _ =>
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨⟨r7, t'⟩, _, hs1⟩ := bind_eq_ok hs1
                  cases r7 with
                  | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
                  | Ok _ => have := Result.ok_injective hs1; subst this; exact hp2
    cases s1 with
    | inl p1 =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hs1_pres
    | inr t1 =>
      have := Result.ok_injective hs; subst this
      rcases t1 with ⟨self', decls', names', scope', iter'⟩
      have hwr' : self'.env.written = none := hs1_pres.2.2.2.2.1.trans hwr
      exact preservesCliqueFields_trans hs1_pres
        (ih self' decls' names' scope' iter' res hwr' hloop)

private theorem mutual_definition_block_loop_preserves :
    ∀ iter self safety u p decls res,
      self.env.written = none →
      Kernel.declaration.Input.mutual_definition_block_loop iter self safety u p decls = .ok res →
      PreservesCliqueFields self (match res with | .inl (_, s) => s | .inr _ => self) := by
  partial_induct Kernel.declaration.Input.mutual_definition_block_loop
  intro _ ih iter self safety u p decls res hwr hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    obtain ⟨⟨r, self1⟩, hmd, hloop⟩ := bind_eq_ok hloop
    have := Result.ok_injective hloop; subst this
    unfold Kernel.parse.Input.mutual_definitions at hmd
    obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
    obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
    obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
    obtain ⟨bdup, _, hmd⟩ := bind_eq_ok hmd
    cases bdup with
    | true =>
      obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
      have := Result.ok_injective hmd; cases this; exact preservesCliqueFields_refl _
    | false =>
      obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
      obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
      obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
      obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
      obtain ⟨s3, hs3, hmd⟩ := bind_eq_ok hmd
      have hp := mutual_definitions_loop0_preserves self decls _ _ _ s3 hwr hs3
      cases s3 with
      | inl p1 => have := Result.ok_injective hmd; cases this; exact hp
      | inr s' => have := Result.ok_injective hmd; cases this; exact hp
  | some d =>
    obtain ⟨r, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases s with
    | inl _ =>
      have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
    | inr t =>
      rcases t with ⟨self', safety', u', p', decls', iter'⟩
      have hself_eq : self' = self := by
        cases r with
        | Err _ => cases Result.ok_injective hs
        | Ok _ =>
          obtain ⟨r1, _, hs⟩ := bind_eq_ok hs
          cases r1 with
          | Err _ => cases Result.ok_injective hs
          | Ok _ =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            have := Sum.inr.inj (Result.ok_injective hs); cases this; rfl
      subst self'
      exact ih iter' self safety' u' p' decls' res hwr hloop

private theorem mutual_definition_block_preserves_fields
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwr : self.env.written = none)
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.declaration.Input.mutual_definition_block at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  | false =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have := Result.ok_injective h; subst this
      cases safety with
      | Safe =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        have := Sum.inr.inj (Result.ok_injective hs); cases this; exact preservesCliqueFields_refl _
      | Unsafe => cases Result.ok_injective hs
      | Partial => cases Result.ok_injective hs
    | inl t =>
      obtain ⟨iter, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hp := mutual_definition_block_loop_preserves iter self t.1 t.2.1 t.2.2 _ s1 hwr hs1
      cases s1 with
      | inl p => have := Result.ok_injective h; cases this; exact hp
      | inr _ => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _

/-- `declaration.Input.mutual_definition_block` preserves `self.clique = none` whenever
`self.env.written = none`. -/
theorem mutual_definition_block_preserves_no_clique
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hcl : self.clique = none) (hwr : self.env.written = none)
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    self'.clique = none :=
  (mutual_definition_block_preserves_fields hwr h).1.trans hcl

private theorem parse_input_clique_member_wf
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {all : alloc.vec.Vec Std.U32} {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : CliqueStateWF self)
    (hpre : self.clique = none →
      1 < all.val.length ∧ ∀ n ∈ all.val, n.val < arenaLen self.env.names)
    (hcm : Kernel.parse.Input.clique_member self d all safety = .ok (r, self')) :
    CliqueStateWF self' := by
  obtain ⟨hnames, hpos, hcl, him, hvis, hni, hcni, hwr⟩ := hwf
  unfold Kernel.parse.Input.clique_member at hcm
  dsimp only [core.option.Option.take] at hcm
  obtain ⟨clique, hcl_init, hcm⟩ := bind_eq_ok hcm
  -- Both branches (`self.clique = none` or `some c`) produce `clique` with
  -- `clique.defs.len < clique.all.len` and all `n ∈ clique.all` bounded by `arenaLen self.env.names`.
  have hcl_wf : clique.defs.val.length < clique.all.val.length ∧
      ∀ n ∈ clique.all.val, n.val < arenaLen self.env.names := by
    cases hsc : self.clique with
    | none =>
      rw [hsc] at hcl_init
      unfold core.option.Option.unwrap_or_else
        Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
        Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once at hcl_init
      obtain ⟨v2, hv2, hcl_init⟩ := bind_eq_ok hcl_init
      rw [vec_clone_u32] at hv2
      have hv2' := Result.ok_injective hv2; subst hv2'
      have hcl' := Result.ok_injective hcl_init; subst hcl'
      obtain ⟨hlt1, hall⟩ := hpre hsc
      exact ⟨by simp [alloc.vec.Vec.with_capacity]; omega, hall⟩
    | some c =>
      unfold CliqueBoundsInv at hcl
      rw [hsc] at hcl_init hcl
      unfold core.option.Option.unwrap_or_else at hcl_init
      have hcl' := Result.ok_injective hcl_init; subst hcl'
      exact hcl
  obtain ⟨next, _, hcm⟩ := bind_eq_ok hcm
  obtain ⟨bne, _, hcm⟩ := bind_eq_ok hcm
  have hwf_none : CliqueStateWF { self with clique := none } :=
    ⟨hnames, hpos, trivial, him, hvis, hni, hcni, hwr⟩
  cases bne with
  | true =>
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    have := Result.ok_injective hcm; cases this; exact hwf_none
  | false =>
    by_cases hdne : (d.name != next) = true
    · rw [ite_eq_left hdne] at hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      have := Result.ok_injective hcm; cases this; exact hwf_none
    · rw [ite_eq_right hdne] at hcm
      obtain ⟨s, hs, hcm⟩ := bind_eq_ok hcm
      have ho2_none : ∀ o2 same,
          (match s with | .inl o3 => Result.ok (o3, false) | .inr p => Result.ok p) =
            .ok (o2, same) →
          o2 = none := by
        intro o2 same hm
        cases safety with
        | Safe =>
          dsimp only at hs
          have := Result.ok_injective hs; subst this
          have := Result.ok_injective hm; cases this; rfl
        | Unsafe =>
          cases hcs : clique.safety <;>
            (rw [hcs] at hs; dsimp only at hs; have := Result.ok_injective hs; subst this; have := Result.ok_injective hm; cases this; rfl)
        | Partial =>
          cases hcs : clique.safety <;>
            (rw [hcs] at hs; dsimp only at hs; have := Result.ok_injective hs; subst this; have := Result.ok_injective hm; cases this; rfl)
      obtain ⟨⟨o2, same⟩, hm, hcm⟩ := bind_eq_ok hcm
      have ho2 := ho2_none o2 same hm
      subst ho2
      cases same with
      | false =>
        obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
        have := Result.ok_injective hcm; cases this; exact hwf_none
      | true =>
        cases hdk : d.kind with
        | Definition value hints =>
          rw [hdk] at hcm
          obtain ⟨v, hv, hcm⟩ := bind_eq_ok hcm
          by_cases hlt : alloc.vec.Vec.len v < alloc.vec.Vec.len clique.all
          · rw [ite_eq_left hlt] at hcm
            have := Result.ok_injective hcm; cases this
            exact ⟨hnames, hpos, ⟨hlt, hcl_wf.2⟩, him, hvis, hni, hcni, hwr⟩
          · rw [ite_eq_right hlt] at hcm
            have hp := mutual_definition_block_preserves_fields
              (self := { self with clique := none }) hwr hcm
            exact cliqueStateWF_of_preserves hwf_none hp
        | _ => rw [hdk] at hcm; simp at hcm

/-- `Kernel.parse.transaction.Input.rollback` always clears `self.clique := none` on `.Ok ()`
and leaves `self` unchanged on `.Err _`. -/
theorem parse_rollback_clears_clique
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    (r = .Ok () → self'.clique = none) ∧
    (∀ err, r = .Err err → self' = self) := by
  unfold Kernel.parse.transaction.Input.rollback at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    have := Result.ok_injective h; cases this
    exact ⟨fun hok => (by cases hok), fun _ _ => rfl⟩
  | Ok _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this
    exact ⟨fun _ => rfl, fun _ herr => by cases herr⟩

/-! ## Section 3: Public Reachability Relation and Lookup Safety -/

/-- Inductive reachability of a `Kernel.parse.Input` state through the listed extracted kernel
constructors and transitions (`new`, `new_root`, `name_record`, `level_record`, `expr_record`,
and `clique_member` creation/step). Public theorems in this module take
`hreach : ReachableCliqueState self` as their caller premise; transitions outside these
constructors (non-clique declarations, `inductive`/`quotient`, `written = some`, and
`compact_name_intern = some _`) remain open for the session layer. -/
inductive ReachableCliqueState : Kernel.parse.Input → Prop where
  | of_new (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
      {self : Kernel.parse.Input}
      (h : Kernel.parse.Input.new threads = .ok self) :
      ReachableCliqueState self
  | of_new_root (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
      {self : Kernel.parse.Input}
      (h : Kernel.parse.Input.new_root threads = .ok self) :
      ReachableCliqueState self
  | of_name_record {self self' : Kernel.parse.Input}
      {id pre : Kernel.ingest.Index} {part : Kernel.ingest.NamePart}
      {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
      (hreach : ReachableCliqueState self)
      (h : Kernel.parse.Input.name_record self id pre part = .ok (r, self')) :
      ReachableCliqueState self'
  | of_level_record {self self' : Kernel.parse.Input}
      {id : Kernel.ingest.Index} {lvl : Kernel.ingest.LevelRecord}
      {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
      (hreach : ReachableCliqueState self)
      (h : Kernel.parse.Input.level_record self id lvl = .ok (r, self')) :
      ReachableCliqueState self'
  | of_expr_record {self self' : Kernel.parse.Input}
      {id : Kernel.ingest.Index} {expr : Kernel.ingest.ExprRecord}
      {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
      (hreach : ReachableCliqueState self)
      (h : Kernel.parse.Input.expr_record self id expr = .ok (r, self')) :
      ReachableCliqueState self'
  | of_clique_create {self self' : Kernel.parse.Input}
      {vAll : Kernel.json.Value} {d : Kernel.env.Decl}
      {all : alloc.vec.Vec Std.U32} {safety : Kernel.declaration.Safety}
      {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
      (hreach : ReachableCliqueState self)
      (hcl : self.clique = none)
      (hcn : Kernel.parse.Input.constant_names self vAll = .ok (.Ok all))
      (hlen : 1 < all.val.length)
      (hunsafe : safety ≠ .Safe)
      (h : Kernel.parse.Input.clique_member self d all safety = .ok (r, self')) :
      ReachableCliqueState self'
  | of_clique_step {self self' : Kernel.parse.Input}
      {c : Kernel.parse.Clique} {d : Kernel.env.Decl}
      {all : alloc.vec.Vec Std.U32} {safety : Kernel.declaration.Safety}
      {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
      (hreach : ReachableCliqueState self)
      (hcl : self.clique = some c)
      (h : Kernel.parse.Input.clique_member self d all safety = .ok (r, self')) :
      ReachableCliqueState self'

private theorem reachableCliqueState_wf (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self) :
    CliqueStateWF self := by
  induction hreach with
  | of_new _ h => exact (parse_input_new_wf w64 h).1
  | of_new_root _ h => exact (parse_input_new_root_wf w64 h).1
  | of_name_record _ h ih => exact (parse_input_name_record_wf w64 ih h).1
  | of_level_record _ h ih => exact (parse_input_level_record_wf ih h).1
  | of_expr_record _ h ih => exact (parse_input_expr_record_wf ih h).1
  | of_clique_create _ hcl hcn hlen _ h ih =>
    refine parse_input_clique_member_wf ih (fun _ => ⟨hlen, ?_⟩) h
    exact parse_input_constant_names_bounded w64 ih.2.2.2.1 ih.2.2.2.2.1 hcn
  | of_clique_step _ hcl h ih =>
    exact parse_input_clique_member_wf ih (fun hnone => by rw [hcl] at hnone; cases hnone) h

/-- Any `Kernel.parse.Input.constant` call on `Constant.Definition` starting from a state in
`ReachableCliqueState` with an already-open clique (`self.clique.isSome = true`) lands in
`ReachableCliqueState` (either unchanged on pre-clique error, or via `of_clique_step`).
This lemma covers only the open-clique branch of `constant`; initial clique creation through
`constant` from `self.clique = none` (retaining `constant_names`, `safety ≠ Safe`, and
`all.len > 1` alongside `&self` `base_decl`) is not yet linked to `of_clique_create`. -/
theorem parse_input_constant_def_clique_reachable
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hreach : ReachableCliqueState self)
    (hcl : self.clique.isSome = true)
    (hconst : Kernel.parse.Input.constant self v .Definition = .ok (r, self')) :
    ReachableCliqueState self' := by
  cases hsc : self.clique with
  | none => simp [hsc] at hcl
  | some c =>
    unfold Kernel.parse.Input.constant at hconst
    obtain ⟨s, hs, hconst⟩ := bind_eq_ok hconst
    cases s with
    | inr p =>
      have := Result.ok_injective hconst; subst this
      dsimp only [lift] at hs; rw [Std.bind_ok] at hs
      obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
      cases r0 with
      | Ok _ => cases Result.ok_injective hs
      | Err _ => have := Sum.inr.inj (Result.ok_injective hs); cases this; exact hreach
    | inl c1 =>
      have hc1 : c1 = .Definition := by
        dsimp only [lift] at hs; rw [Std.bind_ok] at hs
        obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
        cases r0 with
        | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs)).symm
        | Err _ => cases Result.ok_injective hs
      subst hc1
      obtain ⟨s1, hs1, hconst⟩ := bind_eq_ok hconst
      cases s1 with
      | inr p =>
        have := Result.ok_injective hconst; subst this
        -- Every `.inr` from `s1` returns `(Err _, self)`.
        obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
        cases r0 with
        | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact hreach
        | Ok _ =>
          obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
          cases r1 with
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact hreach
          | Ok _ =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact hreach
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
              cases b with
              | true => cases Result.ok_injective hs1
              | false =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                cases s2 with
                | inl _ => cases Result.ok_injective hs1
                | inr p2 =>
                  have hp2 := Sum.inr.inj (Result.ok_injective hs1); subst hp2
                  cases b1 with
                  | true => cases Result.ok_injective hs2
                  | false =>
                    dsimp only [lift] at hs2; rw [Std.bind_ok] at hs2
                    obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                    cases r3 with
                    | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact hreach
                    | Ok _ =>
                      obtain ⟨r4, _, hs2⟩ := bind_eq_ok hs2
                      cases r4 with
                      | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact hreach
                      | Ok _ =>
                        obtain ⟨r5, _, hs2⟩ := bind_eq_ok hs2
                        obtain ⟨r6, _, hs2⟩ := bind_eq_ok hs2
                        cases r6 with
                        | Ok _ => cases Result.ok_injective hs2
                        | Err _ =>
                          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                          have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact hreach
      | inl p1 =>
        rcases p1 with ⟨c2, kind⟩
        have hc2 : c2 = .Definition := by
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
            obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1
            | Ok _ =>
              obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ => cases Result.ok_injective hs1
              | Ok _ =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
                cases b with
                | true => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
                | false =>
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
                  cases s2 with
                  | inr _ => cases Result.ok_injective hs1
                  | inl _ => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
        subst hc2
        obtain ⟨b0, hb0, hconst⟩ := bind_eq_ok hconst
        have hb0' : b0 = false := (Result.ok_injective hb0).symm
        subst hb0'
        obtain ⟨s2, hs2, hconst⟩ := bind_eq_ok hconst
        have hs2' : s2 = .inl () := (Result.ok_injective hs2).symm
        subst hs2'
        obtain ⟨b1, hb1, hconst⟩ := bind_eq_ok hconst
        have hb1' : b1 = false := by
          have : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Axiom = .ok false := by
            simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
              Kernel.parse.Constant.read_discriminant]
          rw [this] at hb1; exact (Result.ok_injective hb1).symm
        subst hb1'
        obtain ⟨s3, hs3, hconst⟩ := bind_eq_ok hconst
        cases s3 with
        | inr p =>
          have := Result.ok_injective hconst; subst this
          obtain ⟨r0, _, hs3⟩ := bind_eq_ok hs3
          cases r0 with
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact hreach
          | Ok _ =>
            obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
            cases r1 with
            | Ok _ => cases Result.ok_injective hs3
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact hreach
        | inl all =>
          obtain ⟨rdecl, _, hconst⟩ := bind_eq_ok hconst
          cases rdecl with
          | Err _ => have := Result.ok_injective hconst; cases this; exact hreach
          | Ok d =>
            obtain ⟨b2, hb2, hconst⟩ := bind_eq_ok hconst
            have hb2' : b2 = true := by
              have : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Definition = .ok true := by
                simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
                  Kernel.parse.Constant.read_discriminant]
              rw [this] at hb2; exact (Result.ok_injective hb2).symm
            subst hb2'
            obtain ⟨s4, hs4, hconst⟩ := bind_eq_ok hconst
            cases s4 with
            | inl _ =>
              -- Unreachable because `self.clique = some c` always branches to `clique_member` -> `.inr`.
              obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
              cases r1 with
              | Err _ => cases Result.ok_injective hs4
              | Ok _ =>
                obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                cases r2 with
                | Err _ => cases Result.ok_injective hs4
                | Ok _ =>
                  obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨s6, _, hs4⟩ := bind_eq_ok hs4
                  cases s6 with
                  | inr _ => cases Result.ok_injective hs4
                  | inl _ =>
                    rw [hsc] at hs4
                    dsimp only [core.option.Option.is_some] at hs4
                    simp only [Option.isSome_some, ↓reduceIte] at hs4
                    obtain ⟨⟨_, _⟩, _, hs4⟩ := bind_eq_ok hs4
                    cases Result.ok_injective hs4
            | inr p =>
              have := Result.ok_injective hconst; subst this
              obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
              cases r1 with
              | Err _ => have := Sum.inr.inj (Result.ok_injective hs4); cases this; exact hreach
              | Ok _ =>
                obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                cases r2 with
                | Err _ => have := Sum.inr.inj (Result.ok_injective hs4); cases this; exact hreach
                | Ok _ =>
                  obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨b3, _, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
                  cases s6 with
                  | inr p6 =>
                    have hp6 := Sum.inr.inj (Result.ok_injective hs4); subst hp6
                    cases b3 with
                    | true => cases Result.ok_injective hs6
                    | false =>
                      obtain ⟨b4, _, hs6⟩ := bind_eq_ok hs6
                      cases b4 with
                      | true => cases Result.ok_injective hs6
                      | false =>
                        obtain ⟨b5, _, hs6⟩ := bind_eq_ok hs6
                        cases b5 with
                        | true => cases Result.ok_injective hs6
                        | false =>
                          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                          have := Sum.inr.inj (Result.ok_injective hs6); cases this; exact hreach
                  | inl safety =>
                    rw [hsc] at hs4
                    dsimp only [core.option.Option.is_some] at hs4
                    simp only [Option.isSome_some, ↓reduceIte] at hs4
                    obtain ⟨⟨r3, self1⟩, hcm, hs4⟩ := bind_eq_ok hs4
                    have := Sum.inr.inj (Result.ok_injective hs4); cases this
                    exact .of_clique_step hreach hsc hcm

/-- Lookup safety for both interruption-diagnostic indices given `hreach : ReachableCliqueState self`
and `self.clique = some clique`: `clique.defs.len < clique.all.len`,
`clique.all[clique.defs.len] = .ok next`, and `self.env.names[next] = .ok disp`
(no panic, no format premise). -/
theorem reachable_clique_bounds (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self)
    {clique : Kernel.parse.Clique} (hcl : self.clique = some clique) :
    clique.defs.val.length < clique.all.val.length ∧
    ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
      Kernel.env.Environment.impl.names self.env = .ok self.env.names ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self.env.names (UScalar.cast .Usize next) = .ok disp := by
  have hwf := reachableCliqueState_wf w64 hreach
  have hcb := hwf.2.2.1
  unfold CliqueBoundsInv at hcb
  rw [hcl] at hcb
  obtain ⟨hlt, hall⟩ := hcb
  have hidx_ok := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hlt
  have hmem : clique.all.val[clique.defs.val.length]'hlt ∈ clique.all.val := List.getElem_mem hlt
  obtain ⟨disp, hdisp⟩ := arena_index_of_wf w64 hwf.1 (hall _ hmem)
  exact ⟨hlt, clique.all.val[clique.defs.val.length]'hlt, disp, hidx_ok, rfl, hdisp⟩

/-- Exact `core.fmt.Arguments` constructed by `Kernel.parse.Input.clique_complete` for a
resolved missing-member display string `disp`. -/
noncomputable def incompleteCliqueFmtArgs (disp : alloc.sync.Arc Str) :
    Result core.fmt.Arguments := do
  let a1 ←
    core.fmt.rt.Argument.new_display
      (Kernel.alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global
        Kernel.Str.Insts.CoreFmtDisplay) disp
  core.fmt.Arguments.new
    (Array.make 50#usize [
      45#u8, 105#u8, 110#u8, 99#u8, 111#u8, 109#u8, 112#u8, 108#u8, 101#u8,
      116#u8, 101#u8, 32#u8, 109#u8, 117#u8, 116#u8, 117#u8, 97#u8, 108#u8,
      32#u8, 100#u8, 101#u8, 102#u8, 105#u8, 110#u8, 105#u8, 116#u8, 105#u8,
      111#u8, 110#u8, 32#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 58#u8,
      32#u8, 109#u8, 105#u8, 115#u8, 115#u8, 105#u8, 110#u8, 103#u8, 32#u8,
      39#u8, 192#u8, 1#u8, 39#u8, 0#u8
    ]) (Array.make 1#usize [ a1 ])

/-- Exact `core.fmt.Arguments` constructed by `Kernel.parse.Input.record` in its open-clique
interruption branch for a resolved next-member display string `disp`. -/
noncomputable def interruptedCliqueFmtArgs (disp : alloc.sync.Arc Str) :
    Result core.fmt.Arguments := do
  let a1 ←
    core.fmt.rt.Argument.new_display
      (Kernel.alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global
        Kernel.Str.Insts.CoreFmtDisplay) disp
  core.fmt.Arguments.new
    (Array.make 49#usize [
      44#u8, 109#u8, 117#u8, 116#u8, 117#u8, 97#u8, 108#u8, 32#u8, 100#u8,
      101#u8, 102#u8, 105#u8, 110#u8, 105#u8, 116#u8, 105#u8, 111#u8, 110#u8,
      32#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 32#u8, 105#u8, 110#u8,
      116#u8, 101#u8, 114#u8, 114#u8, 117#u8, 112#u8, 116#u8, 101#u8, 100#u8,
      32#u8, 98#u8, 101#u8, 102#u8, 111#u8, 114#u8, 101#u8, 32#u8, 39#u8,
      192#u8, 1#u8, 39#u8, 0#u8
    ]) (Array.make 1#usize [ a1 ])

private theorem error_diagnostic_from_string_ok (msg : String) :
    ∃ e, core.convert.IntoFrom.into
      Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString msg = .ok e := by
  simp only [core.convert.IntoFrom.into,
    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from,
    Kernel.error.Diagnostic.Insts.CoreConvertFromString.from,
    Kernel.error.Diagnostic.new,
    alloc.string.String.Insts.CoreCloneClone.clone, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- Complete specification of `Kernel.parse.Input.clique_complete` on any reachable state:
- if `self.clique = none`, returns `.ok (.Ok ())`;
- if `self.clique = some clique`, both lookups succeed (`next`, `disp`), `clique_complete`
  reduces directly to `alloc.fmt.format` on `incompleteCliqueFmtArgs disp`, every `.ok r` return
  is an `.Err err`, and given format-success evidence (`∃ a2 msg, incompleteCliqueFmtArgs disp =
  .ok a2 ∧ alloc.fmt.format a2 = .ok msg`) it concretely returns `.ok (.Err err)`. -/
theorem reachable_clique_complete_spec (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self) :
    (self.clique = none → Kernel.parse.Input.clique_complete self = .ok (.Ok ())) ∧
    (∀ clique, self.clique = some clique →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        Kernel.parse.Input.clique_complete self = (do
          let a2 ← incompleteCliqueFmtArgs disp
          let s ← alloc.fmt.format a2
          let s1 ← core.hint.must_use s
          let e ← core.convert.IntoFrom.into
            Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s1
          Result.ok (core.result.Result.Err e)) ∧
        (∀ r, Kernel.parse.Input.clique_complete self = .ok r → ∃ err, r = .Err err) ∧
        (∀ a2 msg, incompleteCliqueFmtArgs disp = .ok a2 →
          alloc.fmt.format a2 = .ok msg →
          ∃ err, Kernel.parse.Input.clique_complete self = .ok (.Err err))) := by
  refine ⟨fun hnone => by unfold Kernel.parse.Input.clique_complete; rw [hnone], ?_⟩
  intro clique hcl
  obtain ⟨_, next, disp, hidx, hnames, hdisp⟩ := reachable_clique_bounds w64 hreach hcl
  have hred : Kernel.parse.Input.clique_complete self = (do
      let a2 ← incompleteCliqueFmtArgs disp
      let s ← alloc.fmt.format a2
      let s1 ← core.hint.must_use s
      let e ← core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s1
      Result.ok (core.result.Result.Err e)) := by
    unfold Kernel.parse.Input.clique_complete incompleteCliqueFmtArgs
    rw [hcl]
    dsimp only
    rw [hidx, Std.bind_ok, hnames, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, hdisp, Std.bind_ok]
    simp only [Std.bind_assoc]
  refine ⟨next, disp, hidx, hdisp, hred, ?_, ?_⟩
  · intro r hr
    rw [hred] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    exact ⟨e, (Result.ok_injective hr).symm⟩
  · intro a2 msg ha2 hfmt
    rw [hred, ha2, Std.bind_ok, hfmt, Std.bind_ok]
    unfold core.hint.must_use
    rw [Std.bind_ok]
    obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
    rw [he, Std.bind_ok]
    exact ⟨e, rfl⟩

/-! ## Section 4: Interrupted-Clique Reduction and Composition with `Records` / `Document` -/

/-- Exact reduction of `Kernel.parse.Input.record` in the non-root open-clique interruption
branch (`self.root = false`, `self.clique = some clique`, single-key object with key `≠ "def"`):
both interruption-diagnostic lookups succeed unconditionally (`next`, `disp`), `record` reduces
directly to `alloc.fmt.format` on `interruptedCliqueFmtArgs disp`, every normal `.ok (r, self')`
return is `(.Err err, self)` with zero name/expression/declaration publication, and format-success
evidence yields concrete `.ok (.Err err, self)`. -/
theorem parse_input_record_interrupted_clique_exact (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self)
    (hroot : self.root = false)
    {clique : Kernel.parse.Clique} (hcl : self.clique = some clique)
    {v : Kernel.json.Value} {k : String} {w : Kernel.json.Value}
    (hwf : ObjectMembersWF v [(k, w)]) (hk_ne : k ≠ "def") :
    ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self.env.names (UScalar.cast .Usize next) = .ok disp ∧
      Kernel.parse.Input.record self v = (do
        let a2 ← interruptedCliqueFmtArgs disp
        let s1 ← alloc.fmt.format a2
        let s2 ← core.hint.must_use s1
        let e ← core.convert.IntoFrom.into
          Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s2
        Result.ok (core.result.Result.Err e, self)) ∧
      (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
        (∃ err, r = .Err err) ∧ self' = self) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) := by
  obtain ⟨_, next, disp, hidx, hnames, hdisp⟩ := reachable_clique_bounds w64 hreach hcl
  have hisobj : Kernel.json.Value.is_object v = .ok true :=
    json_value_is_object_of_object w64 hwf
  have hlen1 : Kernel.json.Value.len v = .ok 1#usize := by
    obtain ⟨n, hn, hnv⟩ := json_value_len_of_object w64 hwf
    exact (UScalar.eq_of_val_eq (by simpa using hnv) : n = 1#usize) ▸ hn
  have hget_def : Kernel.json.Value.get v (toStr "def") = .ok none := by
    have h := json_value_get_object_toStr w64 hwf "def"
      (by rw [u32_max_eq_cb]; decide)
    simpa [hk_ne] using h
  have hred : Kernel.parse.Input.record self v = (do
      let a2 ← interruptedCliqueFmtArgs disp
      let s1 ← alloc.fmt.format a2
      let s2 ← core.hint.must_use s1
      let e ← core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s2
      Result.ok (core.result.Result.Err e, self)) := by
    unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads interruptedCliqueFmtArgs
    rw [hroot, ite_eq_right Bool.false_ne_true, Std.bind_ok]
    dsimp only
    rw [hisobj, Std.bind_ok, ite_eq_left rfl, hlen1, Std.bind_ok]
    have hne1 : ((1#usize != 1#usize) = true) → False := by decide
    rw [ite_eq_right hne1, hcl]
    dsimp only
    rw [hget_def, Std.bind_ok]
    dsimp only [core.option.Option.is_none]
    simp only [Option.isNone_none, ↓reduceIte]
    rw [hidx, Std.bind_ok, hnames, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, hdisp, Std.bind_ok]
    simp only [Std.bind_assoc, Std.bind_ok]
  refine ⟨next, disp, hidx, hdisp, hred, ?_, ?_⟩
  · intro r self' hr
    rw [hred] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    have heq := Result.ok_injective hr
    cases heq
    exact ⟨⟨e, rfl⟩, rfl⟩
  · intro a2 msg ha2 hfmt
    rw [hred, ha2, Std.bind_ok, hfmt, Std.bind_ok]
    unfold core.hint.must_use
    rw [Std.bind_ok]
    obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
    rw [he, Std.bind_ok]
    exact ⟨e, rfl⟩

/-- Inversion for `Kernel.ingest.decode` returning `.Ok (.Other v)`: the underlying
`Kernel.json.Document.parse` returned the exact same root value `v` and document `doc1`. -/
private theorem ingest_decode_other_parse_eq
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1)) :
    Kernel.json.Document.parse doc line = .ok (.Ok v, doc1) := by
  unfold Kernel.ingest.decode at hdec
  obtain ⟨⟨r, doc'⟩, hparse, hdec⟩ := bind_eq_ok hdec
  cases r with
  | Err _ => dsimp only at hdec; cases Result.ok_injective hdec
  | Ok v0 =>
    dsimp only at hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨o4, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨kind, _, hdec⟩ := bind_eq_ok hdec
    cases o4 with
    | none =>
      have heq := Result.ok_injective hdec; cases heq; exact hparse
    | some v1 =>
      dsimp only at hdec
      obtain ⟨vlen, _, hdec⟩ := bind_eq_ok hdec
      by_cases hne : (vlen != 2#usize) = true
      · rw [ite_eq_left hne] at hdec
        obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
        cases Result.ok_injective hdec
      · rw [ite_eq_right hne] at hdec
        obtain ⟨rIdx, _, hdec⟩ := bind_eq_ok hdec
        cases rIdx with
        | Err _ => cases Result.ok_injective hdec
        | Ok _ =>
          dsimp only at hdec
          split at hdec
          · -- kind = 0 (Name)
            obtain ⟨o6, _, hdec⟩ := bind_eq_ok hdec
            obtain ⟨s, hs, hdec⟩ := bind_eq_ok hdec
            cases s with
            | inl p =>
              rcases p with ⟨v2, part⟩
              dsimp only at hdec
              obtain ⟨r2, _, hdec⟩ := bind_eq_ok hdec
              cases r2 with
              | Ok _ => cases Result.ok_injective hdec
              | Err _ => cases Result.ok_injective hdec
            | inr p =>
              have hp := Result.ok_injective hdec; subst hp
              cases o6 with
              | none =>
                dsimp only at hs
                obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                cases o7 with
                | none =>
                  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                  cases Sum.inr.inj (Result.ok_injective hs)
                | some _ =>
                  dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | Ok _ =>
                    obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                    cases r3 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok _ =>
                      obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                      cases r4 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok _ =>
                        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                        obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                        cases r5 with
                        | Ok _ => cases Result.ok_injective hs
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
              | some _ =>
                dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                cases r2 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | Ok _ =>
                  obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                  cases r3 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | Ok _ =>
                    obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                    cases r4 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok _ =>
                      obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                      cases r5 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok _ =>
                        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                        cases Result.ok_injective hs
          · -- kind = 1 (Level)
            obtain ⟨o6, _, hdec⟩ := bind_eq_ok hdec
            obtain ⟨s, hs, hdec⟩ := bind_eq_ok hdec
            cases s with
            | inl _ => cases Result.ok_injective hdec
            | inr p =>
              have hp := Result.ok_injective hdec; subst hp
              cases o6 with
              | some _ =>
                obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                cases r2 with
                | Ok _ => cases Result.ok_injective hs
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
              | none =>
                dsimp only at hs
                obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                cases o7 with
                | some _ =>
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Ok _ => cases Result.ok_injective hs
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | none =>
                  obtain ⟨o8, _, hs⟩ := bind_eq_ok hs
                  cases o8 with
                  | some _ =>
                    obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                    cases r2 with
                    | Ok _ => cases Result.ok_injective hs
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | none =>
                    obtain ⟨o9, _, hs⟩ := bind_eq_ok hs
                    cases o9 with
                    | none =>
                      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                      cases Sum.inr.inj (Result.ok_injective hs)
                    | some _ =>
                      obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                      cases r2 with
                      | Ok _ => cases Result.ok_injective hs
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
          · -- kind = 2 (Expr)
            obtain ⟨r2, _, hdec⟩ := bind_eq_ok hdec
            cases r2 with
            | Ok _ => cases Result.ok_injective hdec
            | Err _ => cases Result.ok_injective hdec

/-- From a valid UTF-8 line decoded as `.Other v` by `Kernel.ingest.decode`, `Reader.Document`
automatically proves `line.val.length < U32.max`, `DocumentWF line doc1`, and the root-value
dichotomy (`NonObjectWF v` or `ObjectMembersWF v ms` with `Nodup` decoded keys). -/
private theorem ingest_decode_other_root_wf (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1)) :
    line.val.length < U32.max ∧
    DocumentWF line doc1 ∧
    (NonObjectWF v ∨
      ∃ ms : List (String × Kernel.json.Value),
        ObjectMembersWF v ms ∧ (ms.map Prod.fst).Nodup) := by
  have hparse := ingest_decode_other_parse_eq hdec
  obtain ⟨hlt, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  refine ⟨hlt, hwf, ?_⟩
  rcases documentWF_value_dichotomy hwf hv_text hv_doc hv_idx with
    ⟨ms, hms_wf, hnodup, _⟩ | hnonobj
  · exact Or.inr ⟨ms, hms_wf, hnodup⟩
  · exact Or.inl hnonobj

/-- A root JSON value `v` is not a single-key declaration record (`inductive`, `quot`, `axiom`,
`def`, `opaque`, `thm`). Automatically holds for every non-object, every object with member count
`≠ 1`, and every 1-key object whose decoded key is not one of the six declaration tags. -/
def NotHandledDeclarationTag (v : Kernel.json.Value) : Prop :=
  ∀ k w, ObjectMembersWF v [(k, w)] →
    k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]

private theorem unhandled_dichotomy_of_utf8 (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    NonObjectWF v ∨
    (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1) ∨
    (∃ k w, ObjectMembersWF v [(k, w)] ∧
      k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) := by
  obtain ⟨_, _, hroot⟩ := ingest_decode_other_root_wf w64 hutf8 hdec
  rcases hroot with hno | ⟨ms, hms, _⟩
  · exact Or.inl hno
  · cases ms with
    | nil => exact Or.inr (Or.inl ⟨[], hms, by decide⟩)
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨k, w⟩
        exact Or.inr (Or.inr ⟨k, w, hms, hunhandled k w hms⟩)
      | cons hd2 tl2 =>
        exact Or.inr (Or.inl ⟨hd :: hd2 :: tl2, hms, by simp⟩)

/-- Full composition of `Reader.Document`, `Reader.Records`, and `Reader.CliqueBounds` for
`Kernel.parse.Input.record` on any valid UTF-8 line decoded as `.Other v`, taking
`hreach : ReachableCliqueState self` as the state premise (and deriving root-value
well-formedness directly from `hutf8` and `hdec` via `Reader.Document` with no
document-invariant caller premise):
1. Every `.ok (r, self')` return is `(.Err err, self)` with zero name,
   expression, or declaration publication (`self' = self`).
2. Whenever `self.root = true`, `self.clique = none`, `v` is a non-object, or `v` has member
   count `≠ 1`, `record` concretely returns `∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)`.
3. In the remaining branch (`self.root = false`, `self.clique = some clique`, 1-key unhandled
   object), both interruption-diagnostic lookups (`clique.all[clique.defs.len]` and
   `self.env.names[next]`) succeed without format premises, and any format-success witness on
   `interruptedCliqueFmtArgs disp` yields `∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)`. -/
theorem parse_input_record_unhandled_other_of_utf8 (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self ∧
      self'.env = self.env ∧ self'.names = self.names ∧
      self'.exprs = self.exprs ∧ self'.t = self.t) ∧
    (self.root = true ∨ self.clique = none ∨ NonObjectWF v ∨
      (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1) →
      ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∀ clique, self.root = false → self.clique = some clique →
      (∃ k w, ObjectMembersWF v [(k, w)] ∧
        k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
          alloc.fmt.format a2 = .ok msg →
          ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self))) := by
  have hdich := unhandled_dichotomy_of_utf8 w64 hutf8 hdec hunhandled
  refine ⟨?_, ?_, ?_⟩
  · intro r self' hr
    rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hwf, hk⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_non_object w64 self hno
      rw [herr] at hr; have := Result.ok_injective hr; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_len_ne_one w64 self hms hne
      rw [herr] at hr; have := Result.ok_injective hr; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    · have ⟨⟨err, herr⟩, hself⟩ :=
        parse_input_record_rejects_unhandled_other w64 self hwf hk r self' hr
      subst hself
      exact ⟨⟨err, herr⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro hcase
    rcases hcase with hroot | hnone | hno | ⟨ms, hms, hne⟩
    · unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
      rw [hroot, ite_eq_left rfl]
      obtain ⟨e, he⟩ := error_diagnostic_from_toStr
        "an import root's kernel input reads no export" (by rw [u32_max_eq_cb]; decide)
      rw [he, Std.bind_ok, Std.bind_ok]
      exact ⟨e, rfl⟩
    · rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hwf, hk⟩
      · exact parse_input_record_rejects_non_object w64 self hno
      · exact parse_input_record_rejects_len_ne_one w64 self hms hne
      · exact parse_input_record_rejects_unhandled_other_no_clique w64 self hnone hwf hk
    · exact parse_input_record_rejects_non_object w64 self hno
    · exact parse_input_record_rejects_len_ne_one w64 self hms hne
  · intro clique hroot hcl ⟨k, w, hwf, hk⟩
    have hk_def : k ≠ "def" := fun heq => hk (by simp [heq])
    obtain ⟨next, disp, hidx, hdisp, _, _, hfmt⟩ :=
      parse_input_record_interrupted_clique_exact w64 hreach hroot hcl hwf hk_def
    exact ⟨next, disp, hidx, hdisp, hfmt⟩

private theorem terms_checkpoint_ok (t : Kernel.term.Terms) :
    ∃ cp, Kernel.term.Terms.checkpoint t = .ok cp := by
  unfold Kernel.term.Terms.checkpoint Kernel.scope_backend.Storage.checkpoint
    Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len
  dsimp only [lift]
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem log_writes_take_writes_roundtrip {e : Kernel.env.Environment}
    (hwr : e.written = none) :
    ∃ eLog,
      Kernel.env.Environment.log_writes e = .ok eLog ∧
      eLog = { e with written := some (alloc.vec.Vec.new Std.U32) } ∧
      Kernel.env.Environment.take_writes eLog = .ok (alloc.vec.Vec.new Std.U32, e) := by
  refine ⟨{ e with written := some (alloc.vec.Vec.new Std.U32) }, ?_, rfl, ?_⟩
  · unfold Kernel.env.Environment.log_writes
    rw [hwr]
    unfold core.option.Option.replace
    rw [Std.bind_ok]
    exact Std.bind_ok () _
  · unfold Kernel.env.Environment.take_writes
    dsimp only [core.option.Option.take]
    unfold core.option.Option.expect
    cases e; simp only at hwr; subst hwr
    exact Std.bind_ok (alloc.vec.Vec.new Std.U32) _

/-- Full composition through `Kernel.parse.Input.commit_inner` and `Kernel.parse.Input.commit` on
an unhandled `ingest.Record.Other v` decoded from valid UTF-8 `line` against any
`ReachableCliqueState self` (deriving root-value well-formedness directly from `Reader.Document`):
- On `commit_inner self (.Other v)`, every `.ok (r, self')` return is `(.Err err, self)` with
  exact state restoration (`self' = self`, zero name/expression/declaration publication);
- On `commit self (.Other v)`, every `.ok (r, self')` return is `(.Err err, self')` with zero
  name/expression/declaration publication (`self'.env = self.env ∧ self'.names = self.names ∧
  self'.exprs = self.exprs ∧ self'.t = self.t`);
- Whenever `self.root = true`, `self.clique = none`, `v` is non-object, or `v` has length `≠ 1`,
  `commit_inner` concretely returns `.ok (.Err err, self)` unconditionally (and `commit` returns
  `.ok (.Err err, { self with transaction_failed := true })` when `self.transaction_failed = false`);
- In the non-root open-clique interruption branch, both lookups succeed unconditionally and
  format-success evidence yields concrete `.ok (.Err err, _)` through `commit_inner` (and
  `commit` when `self.transaction_failed = false`). -/
theorem parse_input_commit_unhandled_other_of_utf8 (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    (∀ r self', Kernel.parse.Input.commit_inner self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (∀ r self', Kernel.parse.Input.commit self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧
      self'.env = self.env ∧ self'.names = self.names ∧
      self'.exprs = self.exprs ∧ self'.t = self.t) ∧
    (self.root = true ∨ self.clique = none ∨ NonObjectWF v ∨
      (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1) →
      ∃ err,
        Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) ∧
        (self.transaction_failed = false →
          Kernel.parse.Input.commit self (.Other v) =
            .ok (.Err err, { self with transaction_failed := true }))) ∧
    (∀ clique, self.root = false → self.clique = some clique →
      (∃ k w, ObjectMembersWF v [(k, w)] ∧
        k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
          alloc.fmt.format a2 = .ok msg →
          ∃ err,
            Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) ∧
            (self.transaction_failed = false →
              Kernel.parse.Input.commit self (.Other v) =
                .ok (.Err err, { self with transaction_failed := true })))) := by
  have hdich := unhandled_dichotomy_of_utf8 w64 hutf8 hdec hunhandled
  have hwf := reachableCliqueState_wf w64 hreach
  have hwr : self.env.written = none := hwf.2.2.2.2.2.2.2
  obtain ⟨cp, hcp⟩ := terms_checkpoint_ok self.t
  obtain ⟨eLog, hlog, heLog, htake⟩ := log_writes_take_writes_roundtrip hwr
  -- `selfLog` differs from `self` only in `env.written`, so `record` behaves identically on it.
  let selfLog : Kernel.parse.Input := { self with env := eLog }
  have hrec_eq : ∀ {r' self2},
      Kernel.parse.Input.record selfLog v = .ok (r', self2) →
      (∃ err, r' = .Err err) ∧ self2 = selfLog := by
    intro r' self2 hr
    rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hmwf, hk⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_non_object w64 selfLog hno
      rw [herr] at hr; have := Result.ok_injective hr; cases this; exact ⟨⟨err, rfl⟩, rfl⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_len_ne_one w64 selfLog hms hne
      rw [herr] at hr; have := Result.ok_injective hr; cases this; exact ⟨⟨err, rfl⟩, rfl⟩
    · exact parse_input_record_rejects_unhandled_other w64 selfLog hmwf hk r' self2 hr
  have hci_norm : ∀ r self', Kernel.parse.Input.commit_inner self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self := by
    intro r self' hci
    unfold Kernel.parse.Input.commit_inner Kernel.parse.Input.commit_term at hci
    obtain ⟨⟨r0, self0⟩, hr0, hci⟩ := bind_eq_ok hci
    have hr0' := Result.ok_injective hr0; cases hr0'
    obtain ⟨cp1, hcp1, hci⟩ := bind_eq_ok hci
    obtain ⟨eLog1, hlog1, hci⟩ := bind_eq_ok hci
    rw [hlog] at hlog1; have he1 := Result.ok_injective hlog1; subst he1
    obtain ⟨⟨r1, self2⟩, hr1, hci⟩ := bind_eq_ok hci
    obtain ⟨⟨err, rfl⟩, rfl⟩ := hrec_eq hr1
    obtain ⟨⟨w1, eRest⟩, htake1, hci⟩ := bind_eq_ok hci
    rw [htake] at htake1; have ht1 := Result.ok_injective htake1; cases ht1
    have heq := Result.ok_injective hci; cases heq
    exact ⟨⟨err, rfl⟩, by cases self; rfl⟩
  have hcommit_of_ci : ∀ {err},
      Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) →
      self.transaction_failed = false →
      Kernel.parse.Input.commit self (.Other v) =
        .ok (.Err err, { self with transaction_failed := true }) := by
    intro err hci htf
    unfold Kernel.parse.Input.commit Kernel.parse.transaction.Input.transaction_ready
      Kernel.parse.transaction.Input.transaction_result
    rw [htf, ite_eq_right Bool.false_ne_true, Std.bind_ok]
    dsimp only
    rw [hci, Std.bind_ok]
    exact Std.bind_ok true _
  have hci_of_rec : ∀ {err},
      Kernel.parse.Input.record selfLog v = .ok (.Err err, selfLog) →
      Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) := by
    intro err hrec
    unfold Kernel.parse.Input.commit_inner Kernel.parse.Input.commit_term
    refine (Std.bind_ok (core.result.Result.Ok (some v), self) _).trans ?_
    refine (congrArg (fun m => Std.bind m _) hcp).trans ((Std.bind_ok cp _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hlog).trans ((Std.bind_ok eLog _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hrec).trans
      ((Std.bind_ok (core.result.Result.Err err, selfLog) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) htake).trans
      ((Std.bind_ok (alloc.vec.Vec.new Std.U32, self.env) _).trans ?_)
    cases self; rfl
  refine ⟨hci_norm, ?_, ?_, ?_⟩
  · intro r self' hcom
    unfold Kernel.parse.Input.commit Kernel.parse.transaction.Input.transaction_ready at hcom
    cases htf : self.transaction_failed with
    | true =>
      rw [htf, ite_eq_left rfl] at hcom
      obtain ⟨r0, hr0, hcom⟩ := bind_eq_ok hcom
      obtain ⟨e, _, hr0⟩ := bind_eq_ok hr0
      have hr0' := Result.ok_injective hr0; subst hr0'
      have := Result.ok_injective hcom; cases this
      exact ⟨⟨e, rfl⟩, rfl, rfl, rfl, rfl⟩
    | false =>
      rw [htf, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hcom
      dsimp only at hcom
      obtain ⟨⟨r1, self1⟩, hci, hcom1⟩ := bind_eq_ok hcom
      obtain ⟨⟨err, rfl⟩, rfl⟩ := hci_norm r1 self1 hci
      unfold Kernel.parse.transaction.Input.transaction_result core.result.Result.is_err at hcom1
      obtain ⟨b, hb, hcom2⟩ := bind_eq_ok hcom1
      have hb' : b = true := (Result.ok_injective hb).symm
      subst hb'
      have := Result.ok_injective hcom2; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl⟩
  · intro hcase
    have hrec_err : ∃ err, Kernel.parse.Input.record selfLog v = .ok (.Err err, selfLog) := by
      rcases hcase with hroot | hnone | hno | ⟨ms, hms, hne⟩
      · unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
        have hrl : selfLog.root = true := hroot
        rw [hrl, ite_eq_left rfl]
        obtain ⟨e, he⟩ := error_diagnostic_from_toStr
          "an import root's kernel input reads no export" (by rw [u32_max_eq_cb]; decide)
        rw [he, Std.bind_ok, Std.bind_ok]
        exact ⟨e, rfl⟩
      · rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hmwf, hk⟩
        · exact parse_input_record_rejects_non_object w64 selfLog hno
        · exact parse_input_record_rejects_len_ne_one w64 selfLog hms hne
        · exact parse_input_record_rejects_unhandled_other_no_clique w64 selfLog hnone hmwf hk
      · exact parse_input_record_rejects_non_object w64 selfLog hno
      · exact parse_input_record_rejects_len_ne_one w64 selfLog hms hne
    obtain ⟨err, herr⟩ := hrec_err
    have hci := hci_of_rec herr
    exact ⟨err, hci, hcommit_of_ci hci⟩
  · intro clique hroot hcl ⟨k, w, hmwf, hk⟩
    have hk_def : k ≠ "def" := fun heq => hk (by simp [heq])
    obtain ⟨next, disp, hidx, hdisp, _, _, _⟩ :=
      parse_input_record_interrupted_clique_exact w64 hreach hroot hcl hmwf hk_def
    refine ⟨next, disp, hidx, hdisp, ?_⟩
    intro a2 msg ha2 hfmt
    -- Note `selfLog.env.names = self.env.names`, `selfLog.root = self.root`, `selfLog.clique = self.clique`.
    have hdispLog :
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          selfLog.env.names (UScalar.cast .Usize next) = .ok disp := by
      change Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        eLog.names (UScalar.cast .Usize next) = .ok disp
      rw [heLog]; exact hdisp
    have hisobj := json_value_is_object_of_object w64 hmwf
    have hlen1 : Kernel.json.Value.len v = .ok 1#usize := by
      obtain ⟨n, hn, hnv⟩ := json_value_len_of_object w64 hmwf
      exact (UScalar.eq_of_val_eq (by simpa using hnv) : n = 1#usize) ▸ hn
    have hget_def : Kernel.json.Value.get v (toStr "def") = .ok none := by
      have h := json_value_get_object_toStr w64 hmwf "def"
        (by rw [u32_max_eq_cb]; decide)
      simpa [hk_def] using h
    have hrec_log : ∃ err, Kernel.parse.Input.record selfLog v = .ok (.Err err, selfLog) := by
      unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
      have hrl : selfLog.root = false := hroot
      have hcll : selfLog.clique = some clique := hcl
      rw [hrl, ite_eq_right Bool.false_ne_true, Std.bind_ok]
      dsimp only
      rw [hisobj, Std.bind_ok, ite_eq_left rfl, hlen1, Std.bind_ok]
      have hne1 : ((1#usize != 1#usize) = true) → False := by decide
      rw [ite_eq_right hne1, hcll]
      dsimp only
      rw [hget_def, Std.bind_ok]
      dsimp only [core.option.Option.is_none]
      simp only [Option.isNone_none, ↓reduceIte]
      rw [hidx, Std.bind_ok]
      have hnames_log : Kernel.env.Environment.impl.names selfLog.env = .ok selfLog.env.names := rfl
      rw [hnames_log, Std.bind_ok]
      dsimp only [lift]
      rw [Std.bind_ok, hdispLog, Std.bind_ok]
      unfold interruptedCliqueFmtArgs at ha2
      obtain ⟨a1, ha1, ha2'⟩ := bind_eq_ok ha2
      rw [ha1, Std.bind_ok, ha2', Std.bind_ok, hfmt, Std.bind_ok]
      unfold core.hint.must_use
      rw [Std.bind_ok]
      obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
      rw [he, Std.bind_ok, Std.bind_ok]
      exact ⟨e, rfl⟩
    obtain ⟨err, herr⟩ := hrec_log
    have hci := hci_of_rec herr
    exact ⟨err, hci, hcommit_of_ci hci⟩

/-! ## Section 5: Parametric Lifecycle Lemma (Creation, Partial Progress, Completion, and Interruption) -/

private theorem list_anyM_ne_zip_self (xs : List Std.U32) :
    List.anyM (fun p : Std.U32 × Std.U32 => core.cmp.PartialEqU32.ne p.1 p.2) (xs.zip xs) =
      .ok false := by
  induction xs with
  | nil => simp [List.zip, List.anyM_nil]; rfl
  | cons x rest ih =>
    rw [List.zip_cons_cons, List.anyM_cons]
    have hne : core.cmp.PartialEqU32.ne x x = .ok false := by
      simp
    rw [hne]
    exact (Std.bind_ok false _).trans ih

private theorem vec_partialEq_u32_ne_self (v : alloc.vec.Vec Std.U32) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v v = .ok false := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  simp only [↓reduceIte]
  exact list_anyM_ne_zip_self v.val

private theorem vec_push_ok_of_lt_cb {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (hlt : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [show v.val.length + 1 ≤ Usize.max by omega]
  simp only [hcond]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩

private theorem clique_member_create_step (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hcl : self.clique = none)
    {all : alloc.vec.Vec Std.U32} (hlen : 1 < all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = all.val[0]'(by omega))
    {safety : Kernel.declaration.Safety} (hsafe : safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs1 : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs1.val = [md] ∧
      Kernel.parse.Input.clique_member self d all safety =
        .ok (.Ok (), { self with clique := some { all, safety, defs := defs1 } }) := by
  have h0_lt : (0#usize).val < all.val.length := by change 0 < all.val.length; omega
  have hidx0 := vec_index_usize_ok all 0#usize h0_lt
  have hne_all := vec_partialEq_u32_ne_self all
  have hd_eq : (d.name != all.val[(0#usize).val]'h0_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition
      (alloc.vec.Vec.len all)).val.length < Usize.max := by
    rw [usize_max_eq_cb w64]; simp [alloc.vec.Vec.with_capacity]
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs1, hpush, hdefs1⟩ :=
    vec_push_ok_of_lt_cb
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all))
      md hlt_max
  have hdefs1_sing : defs1.val = [md] := by
    simpa [alloc.vec.Vec.with_capacity] using hdefs1
  have hlen_lt : alloc.vec.Vec.len defs1 < alloc.vec.Vec.len all := by
    change defs1.val.length < all.val.length
    rw [hdefs1_sing]; simpa using hlen
  refine ⟨md, defs1, hdefs1_sing, ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once
  have hcl_ok :
      (do
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 all
        Result.ok ({ all := v2, safety, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } : Kernel.parse.Clique)) =
      Result.ok { all, safety, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } := by
    rw [vec_clone_u32, Std.bind_ok]
  refine (congrArg (fun m => Std.bind m _) hcl_ok).trans ((Std.bind_ok _ _).trans ?_)
  have hlen0 : alloc.vec.Vec.len
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all)) =
      0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.with_capacity])
  rw [hlen0, hidx0, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases safety with
  | Safe => exact absurd rfl hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs1 _).trans ?_)
    rw [ite_eq_left hlen_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs1 _).trans ?_)
    rw [ite_eq_left hlen_lt]

private theorem clique_member_progress_step (_w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hlen : clique.defs.val.length + 1 < clique.all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = clique.all.val[clique.defs.val.length]'(by omega))
    (hsafe : clique.safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs' : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs'.val = clique.defs.val ++ [md] ∧
      Kernel.parse.Input.clique_member self d clique.all clique.safety =
        .ok (.Ok (), { self with clique := some { clique with defs := defs' } }) := by
  have hcur_lt : clique.defs.val.length < clique.all.val.length := by omega
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : clique.defs.val.length < Usize.max := by
    have := clique.all.property; omega
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs', hpush, hdefs'⟩ := vec_push_ok_of_lt_cb clique.defs md hlt_max
  have hlen_lt : alloc.vec.Vec.len defs' < alloc.vec.Vec.len clique.all := by
    change defs'.val.length < clique.all.val.length
    rw [hdefs', List.length_append, List.length_singleton]; exact hlen
  refine ⟨md, defs', hdefs', ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases hcs : clique.safety with
  | Safe => exact absurd hcs hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_left hlen_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_left hlen_lt]

private theorem clique_member_safety_mismatch_resets
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hcur_lt : clique.defs.val.length < clique.all.val.length)
    {d : Kernel.env.Decl}
    (hname : d.name = clique.all.val[clique.defs.val.length]'hcur_lt)
    {safety : Kernel.declaration.Safety}
    (hmismatch : (safety = .Safe) ∨ (safety = .Unsafe ∧ clique.safety ≠ .Unsafe) ∨
      (safety = .Partial ∧ clique.safety ≠ .Partial)) :
    ∃ err,
      Kernel.parse.Input.clique_member self d clique.all safety =
        .ok (.Err err, { self with clique := none }) := by
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  obtain ⟨e, he⟩ := error_diagnostic_from_toStr
    "invalid mutual definition, declarations must have the same safety annotation"
    (by rw [u32_max_eq_cb]; decide)
  refine ⟨e, ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  have hs_inl :
      (match safety with
        | .Safe => Result.ok (Sum.inl (none : Option Kernel.parse.Clique) :
            _root_.Sum (Option Kernel.parse.Clique) (Option Kernel.parse.Clique × Bool))
        | .Unsafe =>
          match clique.safety with
          | .Unsafe => Result.ok (Sum.inr (none, true))
          | _ => Result.ok (Sum.inl none)
        | .Partial =>
          match clique.safety with
          | .Partial => Result.ok (Sum.inr (none, true))
          | _ => Result.ok (Sum.inl none)) =
      Result.ok (Sum.inl none) := by
    rcases hmismatch with rfl | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · rfl
    · cases hcs : clique.safety with
      | Unsafe => exact absurd hcs hne
      | Safe => rfl
      | Partial => rfl
    · cases hcs : clique.safety with
      | Partial => exact absurd hcs hne
      | Safe => rfl
      | Unsafe => rfl
  refine (congrArg (fun m => Std.bind m _) hs_inl).trans
    ((Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), false) _).trans ?_))
  refine (congrArg (fun m => Std.bind m (fun err =>
    Result.ok (core.result.Result.Err err, { self with clique := none }))) he).trans
    (Std.bind_ok e _)

private theorem clique_member_complete_delegates (_w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hlen : clique.defs.val.length + 1 = clique.all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = clique.all.val[clique.defs.val.length]'(by omega))
    (hsafe : clique.safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs' : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs'.val = clique.defs.val ++ [md] ∧
      Kernel.parse.Input.clique_member self d clique.all clique.safety =
        Kernel.declaration.Input.mutual_definition_block
          { self with clique := none } defs' clique.safety := by
  have hcur_lt : clique.defs.val.length < clique.all.val.length := by omega
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : clique.defs.val.length < Usize.max := by
    have := clique.all.property; omega
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs', hpush, hdefs'⟩ := vec_push_ok_of_lt_cb clique.defs md hlt_max
  have hnot_lt : ¬ (alloc.vec.Vec.len defs' < alloc.vec.Vec.len clique.all) := by
    change ¬ (defs'.val.length < clique.all.val.length)
    rw [hdefs', List.length_append, List.length_singleton]; omega
  refine ⟨md, defs', hdefs', ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases hcs : clique.safety with
  | Safe => exact absurd hcs hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_right hnot_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_right hnot_lt]

/-- Parametric lifecycle lemma over an arbitrary `hreach : ReachableCliqueState self` and
explicit call/value hypotheses (not a concrete `toStr` byte control): shows clique creation
(`defs.len = 0 → 1 < 3`), interruption at progress 1, two alternative transitions from `self1` —
safety-mismatch reset (`Unsafe` against open `Partial` clique clearing `clique := none`) vs.
partial progress (`defs.len = 1 → 2 < 3`) — interruption at progress 2, and the completion
postcondition (`defs.len = 2 → 3`) for any normal `.ok (r3, self3)` return (including inner
`Err`, without constructing a returning third call, a successfully installed clique, or a full
stream witness). -/
theorem control_clique_lifecycle_and_interruption (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hreach : ReachableCliqueState self)
    (hroot : self.root = false) (hcl0 : self.clique = none)
    {vAll : Kernel.json.Value} {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names self vAll = .ok (.Ok all))
    {n0 n1 n2 : Std.U32} (hall : all.val = [n0, n1, n2])
    {d0 d1 d2 : Kernel.env.Decl} {val0 val1 val2 : Std.U32}
    {h0 h1 h2 : Kernel.env.Hints}
    (hk0 : d0.kind = .Definition val0 h0) (hn0 : d0.name = n0)
    (hk1 : d1.kind = .Definition val1 h1) (hn1 : d1.name = n1)
    (hk2 : d2.kind = .Definition val2 h2) (hn2 : d2.name = n2)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {vOther wOther : Kernel.json.Value} {kOther : String}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other vOther), doc1))
    (hobj : ObjectMembersWF vOther [(kOther, wOther)])
    (hk_unhandled : kOther ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) :
    ∃ (self1 self2 : Kernel.parse.Input) (c1 c2 : Kernel.parse.Clique)
      (disp1 disp2 : alloc.sync.Arc Str) (errMis : Kernel.error_ast.Error Kernel.error.Diagnostic),
      -- 1. Creation (`0 → 1 < 3`)
      Kernel.parse.Input.clique_member self d0 all .Partial = .ok (.Ok (), self1) ∧
      self1.clique = some c1 ∧ c1.defs.val.length = 1 ∧ c1.all.val.length = 3 ∧
      ReachableCliqueState self1 ∧
      -- 2. Interruption at progress 1: lookup safety (`next = n1`), zero publication, `.Err` under `hfmt`
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        c1.all (alloc.vec.Vec.len c1.defs) = .ok n1 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self1.env.names (UScalar.cast .Usize n1) = .ok disp1 ∧
      (∀ r s', Kernel.parse.Input.record self1 vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = self1) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp1 = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self1 vOther = .ok (.Err err, self1)) ∧
      -- 3. Safety-mismatch reset (`Unsafe` against open `Partial` clique → concrete `.Err` + `clique = none`)
      Kernel.parse.Input.clique_member self1 d1 all .Unsafe =
        .ok (.Err errMis, { self1 with clique := none }) ∧
      -- 4. Partial progress (`1 → 2 < 3`)
      Kernel.parse.Input.clique_member self1 d1 all .Partial = .ok (.Ok (), self2) ∧
      self2.clique = some c2 ∧ c2.defs.val.length = 2 ∧ c2.all.val.length = 3 ∧
      ReachableCliqueState self2 ∧
      -- 5. Interruption at progress 2: lookup safety (`next = n2`), zero publication, `.Err` under `hfmt`
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        c2.all (alloc.vec.Vec.len c2.defs) = .ok n2 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self2.env.names (UScalar.cast .Usize n2) = .ok disp2 ∧
      (∀ r s', Kernel.parse.Input.record self2 vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = self2) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp2 = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self2 vOther = .ok (.Err err, self2)) ∧
      -- 6. Completion postcondition (`2 → 3`) for any normal `.ok (r3, self3)` return (including
      --    inner `Err`): clears `clique := none`, `clique_complete = .ok (.Ok ())`, and `record` /
      --    `commit_inner` concretely reject `vOther` (no `hfmt`). Does not construct a returning
      --    third call, a successfully installed clique, or a full stream witness.
      (∀ r3 self3, Kernel.parse.Input.clique_member self2 d2 all .Partial = .ok (r3, self3) →
        self3.clique = none ∧
        ReachableCliqueState self3 ∧
        Kernel.parse.Input.clique_complete self3 = .ok (.Ok ()) ∧
        (∃ err, Kernel.parse.Input.record self3 vOther = .ok (.Err err, self3)) ∧
        (∃ err, Kernel.parse.Input.commit_inner self3 (.Other vOther) = .ok (.Err err, self3))) := by
  have hall_len : all.val.length = 3 := by rw [hall]; rfl
  obtain ⟨md0, defs1, hdefs1, hstep1⟩ :=
    clique_member_create_step w64 (all := all) (safety := .Partial)
      hcl0 (by omega) hk0 (by simp [hall, hn0]) (fun h => by cases h)
  let c1 : Kernel.parse.Clique := { all, safety := .Partial, defs := defs1 }
  let self1 : Kernel.parse.Input := { self with clique := some c1 }
  have hreach1 : ReachableCliqueState self1 :=
    .of_clique_create hreach hcl0 hcn (by omega) (fun h => by cases h) hstep1
  have hk_def : kOther ≠ "def" := fun h => hk_unhandled (by simp [h])
  obtain ⟨next1, disp1, hidx1, hdisp1, _, hnorm1, hfmt1⟩ :=
    parse_input_record_interrupted_clique_exact w64 hreach1 hroot (self := self1) rfl hobj hk_def
  have hnext1_eq : next1 = n1 := by
    have h1 := vec_index_usize_ok c1.all (alloc.vec.Vec.len c1.defs) (by simp [c1, hdefs1, hall_len])
    rw [h1] at hidx1
    have := Result.ok_injective hidx1
    subst this
    simp [c1, hdefs1, hall]
  rw [hnext1_eq] at hidx1 hdisp1
  obtain ⟨errMis, herrMis⟩ :=
    clique_member_safety_mismatch_resets (self := self1) (clique := c1) (d := d1) (safety := .Unsafe)
      rfl (by simp [c1, hdefs1, hall_len]) (by simp [c1, hdefs1, hall, hn1])
      (Or.inr (Or.inl ⟨rfl, fun h => by cases h⟩))
  obtain ⟨md1, defs2, hdefs2, hstep2⟩ :=
    clique_member_progress_step w64 (self := self1) (clique := c1) rfl
      (by simp [c1, hdefs1, hall_len]) hk1 (by simp [c1, hdefs1, hall, hn1]) (fun h => by cases h)
  let c2 : Kernel.parse.Clique := { c1 with defs := defs2 }
  let self2 : Kernel.parse.Input := { self1 with clique := some c2 }
  have hreach2 : ReachableCliqueState self2 :=
    .of_clique_step hreach1 rfl hstep2
  obtain ⟨next2, disp2, hidx2, hdisp2, _, hnorm2, hfmt2⟩ :=
    parse_input_record_interrupted_clique_exact w64 hreach2 hroot (self := self2) rfl hobj hk_def
  have hnext2_eq : next2 = n2 := by
    have h2 := vec_index_usize_ok c2.all (alloc.vec.Vec.len c2.defs)
      (by simp [c2, c1, hdefs2, hdefs1, hall_len])
    rw [h2] at hidx2
    have := Result.ok_injective hidx2
    subst this
    simp [c2, c1, hdefs2, hdefs1, hall]
  rw [hnext2_eq] at hidx2 hdisp2
  refine ⟨self1, self2, c1, c2, disp1, disp2, errMis,
    hstep1, rfl, by change defs1.val.length = 1; rw [hdefs1]; rfl, hall_len, hreach1,
    hidx1, hdisp1, hnorm1, hfmt1, herrMis,
    hstep2, rfl, by change defs2.val.length = 2; rw [hdefs2, hdefs1]; rfl, hall_len, hreach2,
    hidx2, hdisp2, hnorm2, hfmt2, ?_⟩
  intro r3 self3 hstep3
  have hreach3 : ReachableCliqueState self3 := .of_clique_step hreach2 rfl hstep3
  obtain ⟨md2, defs3, _, hdel⟩ :=
    clique_member_complete_delegates w64 (self := self2) (clique := c2) rfl
      (by simp [c2, c1, hdefs2, hdefs1, hall_len]) hk2 (by simp [c2, c1, hdefs2, hdefs1, hall, hn2])
      (fun h => by cases h)
  rw [hdel] at hstep3
  have hwf2 := reachableCliqueState_wf w64 hreach2
  have hcl3 : self3.clique = none :=
    mutual_definition_block_preserves_no_clique
      (self := { self2 with clique := none }) rfl hwf2.2.2.2.2.2.2.2 hstep3
  have hcc3 := (reachable_clique_complete_spec w64 hreach3).1 hcl3
  have hnot_handled : NotHandledDeclarationTag vOther := by
    intro k' w' hobj' hmem
    have hget1 := json_value_get_object_toStr w64 hobj k'
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [u32_max_eq_cb]; decide))
    have hget2 := json_value_get_object_toStr w64 hobj' k'
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [u32_max_eq_cb]; decide))
    have hk_ne : kOther ≠ k' := fun h => hk_unhandled (h ▸ hmem)
    simp [hk_ne] at hget1
    simp at hget2
    rw [hget1] at hget2
    cases Result.ok_injective hget2
  have hrec3 :=
    (parse_input_record_unhandled_other_of_utf8 w64 hreach3 hutf8 hdec hnot_handled).2.1
      (Or.inr (Or.inl hcl3))
  have hci3 : ∃ err, Kernel.parse.Input.commit_inner self3 (.Other vOther) = .ok (.Err err, self3) := by
    obtain ⟨err, hci, _⟩ :=
      (parse_input_commit_unhandled_other_of_utf8 w64 hreach3 hutf8 hdec hnot_handled).2.2.1
        (Or.inr (Or.inl hcl3))
    exact ⟨err, hci⟩
  exact ⟨hcl3, hreach3, hcc3, hrec3, hci3⟩

end LeapRefinement.Reader
