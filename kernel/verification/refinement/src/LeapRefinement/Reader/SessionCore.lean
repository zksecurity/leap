module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records
public import LeapRefinement.Reader.JsonNumber
public import LeapRefinement.Reader.Document
import all Aeneas.Std.Core.Core
import all Init.Data.Nat.Power2.Basic

/-!
# Whole-Session Core Invariant, Compact Name Interning, and CLI Initiation

Establishes the compact-aware whole-session core invariant `SessionCoreWF` directly against the
extracted `Kernel.Funs` bodies, covering both compact-off and compact-on session states (including
one-shot CLI runs and inner `commit_inner` execution):

1. **Compact name interning (`OptionCompactNameInternWF`)**: covers both `compact_name_intern =
   none` and `compact_name_intern = some cni` via separate slot-shape and value-bound predicates
   (`CompactNameInternSlotWF` for power-of-two slot-table indexing, and
   `CompactNameInternValueBounded` for stored handle bounds), paired with
   `SessionArenaWF self.env.name_keys` and lockstep length
   `sessionArenaLen self.env.name_keys = sessionArenaLen self.env.names`.
2. **Separated write logging (`env.written`)**: `SessionCoreWF` does not fix `self.env.written`;
   `env.Environment.log_writes` (`none → some []`) and `env.Environment.take_writes`
   (`some w → none`) preserve `SessionCoreWF` while carrying `written` separately across
   `commit_inner`.

### Proved in This Module
- **Compact interner primitives and probe-step safety**:
  - Normal-return preservation of `CompactNameInternSlotWF` and `CompactNameInternValueBounded`
    across `env.CompactNameIntern.grow`, `env.CompactNameIntern.insert_raw`, and
    `env.CompactNameIntern.with_capacity`.
  - Per-step probe safety (`compact_name_intern_probe_step_safe`), separating slot-table indexing
    (`i &&& (slots.len - 1) < slots.len`), `name_keys` arena lookup (`np1 - 1 < sessionArenaLen name_keys`
    via lockstep length with `names`), and `names` handle bounds (`np1 - 1 < sessionArenaLen names`).
    This establishes per-step probe safety and normal-return preservation without claiming
    probe-loop termination on arbitrary tables.
- **Both real one-shot CLI compact-on initializations**:
  - Unsized CLI path (`parse.Input.begin_read` with `size = none`, `drop_ingest = true`,
    `transaction = none`): `env.Environment.enable_compact_name_intern` preserves `SessionCoreWF`,
    leaves `written` unchanged, and activates `compact_name_intern = some cni` on fresh inputs.
  - Sized CLI path (`parse.Input.begin_read` with `size = some _`, `drop_ingest = true`):
    `term.Terms.reserve` and `env.Environment.reserve_for_export` preserve `SessionCoreWF`, leave
    `written` unchanged, and activate `compact_name_intern = some cni` when `track_all_displays =
    false` on fresh inputs (concrete existence on the sized path carries an explicit
    `core.mem.size_of` layout bound for the `decls` entry type because `KernelModel.Std` declares
    `core.mem.size_of` as an axiom).
- **Compact-aware name interning and commit-layer primitives**:
  - Normal-return preservation across `env.Environment.str_name_in`, `str_name`, `num_name_in`,
    `num_name`, and `env.Environment.name` under both `compact_name_intern = none` and
    `compact_name_intern = some cni` (covering probe hit, direct slot write, and
    `insert_raw` / `grow`), preserving `sessionArenaLen name_keys = sessionArenaLen names` and leaving
    `env.written` untouched.
  - Normal-return preservation across `env.Environment.new`, `parse.Input.new`, `new_root`,
    `name_record`, `level_record`, `expr_record`, `env.Environment.drop_intern_for_checking`,
    `parse.Input.release_ingest_tables`, `env.Environment.log_writes`,
    `env.Environment.take_writes`, `parse.transaction.Input.transaction_ready`, and
    `parse.transaction.Input.transaction_result`, frame invariance under `self.t` updates
    (`session_core_wf_with_terms`), and clique lookup safety
    (`session_core_wf_clique_lookup_safe`).
- **Concrete compact-on witnesses**:
  - `control_cli_unsized_compact_init_and_nonempty_name_insert`: from `parse.Input.new` and any
    `CompactNameIntern.hash_str` success witness (parametric in the returned hash `h`, since
    primitive `Hash::hash` methods are boundary axioms in `KernelModel.HashExternal`), executes
    `enable_compact_name_intern 256`, witnesses `compact_name_intern = some cni` (512 slots),
    inserts the nonempty name `"compact_name_sample"` via the direct slot write branch of
    `str_name_in`, proves safe handle-`1` lookup in `names`, and witnesses a subsequent probe-hit
    lookup.
  - `control_cli_sized_compact_init_and_nonempty_name_insert`: from `parse.Input.new`, an
    explicit `core.mem.size_of` layout bound for `U32 × Arc Decl`, and any
    `CompactNameIntern.hash_str` success witness, executes `reserve_for_export` with
    `track_all_displays = false`, witnesses `compact_name_intern = some cni` (256 slots), inserts
    `"compact_name_sample"` via direct slot write, proves safe handle-`1` lookup in `names`, and
    witnesses a subsequent probe-hit lookup.

### Scope Outside This Module
- Snapshot-backed inputs (`flat = some _` on `views.local` or `env.name_intern`):
  `SessionMapValuesBounded` requires empty flat backing (`m.flat = none`), so inputs built over a
  snapshot base are outside `SessionCoreWF`.
- Declaration installation (`parse.Input.declaration`, `parse.Input.constant` including closed-clique
  creation, `inductive.add`, `quotient.add`, `parse.Input.record`, `parse.Input.check_kept_handles`,
  `commit_inner`, `commit`), transaction undo-stack rollback (`checkpoint`, `commit_checkpoint`,
  `rollback`), `parse.views` copy/refresh transitions, `flush`, and the block loop and fast paths
  (`parse.Input.read_inner`, `parse.Input.consume_block`, `parse.Input.fast_lines_block` and
  `parse.Input.fast_line_other`) are outside this module.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Public Core Predicates and Low-Level Arithmetic Helpers -/

/-- Logical length of a `Kernel.verified_arena.Arena`: base length plus unfrozen tail length. -/
def sessionArenaLen {T : Type _} (a : Kernel.verified_arena.Arena T) : Nat :=
  a.base.deref.len.val + a.tail.val.length

/-- Well-formedness of a `Kernel.verified_arena.Arena T` with respect to `PageRecord`:
every index strictly below `sessionArenaLen a` resolves via `Arena.index` without panicking, and
`sessionArenaLen a < 2 ^ 64`. -/
def SessionArenaWF {T : Type _} (inst : Kernel.storage.PageRecord T)
    (a : Kernel.verified_arena.Arena T) : Prop :=
  sessionArenaLen a < 2 ^ 64 ∧
  ∀ i : Std.Usize, i.val < sessionArenaLen a →
    ∃ v, Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inst a i = .ok v

/-- Slot-table shape invariant for `Kernel.env.CompactNameIntern`: the slot vector has positive
power-of-two length (guaranteeing `x &&& (slots.len - 1) < slots.len` for every probe index). -/
def CompactNameInternSlotWF (cni : Kernel.env.CompactNameIntern) : Prop :=
  0 < cni.slots.val.length ∧ ∃ k : Nat, cni.slots.val.length = 2 ^ k

/-- Stored handle bound for `Kernel.env.CompactNameIntern`: every occupied slot `(h, np1)` with
`np1 ≠ 0` stores `np1 - 1 < bound`. Separated from slot-table shape and `name_keys` length. -/
def CompactNameInternValueBounded (cni : Kernel.env.CompactNameIntern) (bound : Nat) : Prop :=
  ∀ p ∈ cni.slots.val, p.2 ≠ 0#u32 → p.2.val - 1 < bound

/-- Combined optional compact-interner invariant (trivially satisfied when `none`). -/
def OptionCompactNameInternWF (c : Option Kernel.env.CompactNameIntern) (bound : Nat) : Prop :=
  match c with
  | none => True
  | some cni => CompactNameInternSlotWF cni ∧ CompactNameInternValueBounded cni bound

/-- Open-clique bounds invariant on `self.clique`: whenever a clique is open, `defs.len < all.len`
and every name handle in `clique.all` is strictly below `sessionArenaLen self.env.names`. -/
def SessionCliqueBoundsInv (self : Kernel.parse.Input) : Prop :=
  match self.clique with
  | none => True
  | some clique =>
    clique.defs.val.length < clique.all.val.length ∧
    ∀ n ∈ clique.all.val, n.val < sessionArenaLen self.env.names

/-- Bound on all values stored in a `Kernel.parse.IndexMap`: identity prefix, dense vector, and
sparse fallback map all hold handles `< bound`. -/
def SessionIndexMapValuesBounded (im : Kernel.parse.IndexMap) (bound : Nat) : Prop :=
  im.identity.val ≤ bound ∧
  (∀ x ∈ im.dense.val, x.val < bound) ∧
  (∀ p ∈ im.sparse.contents.entries, p.2.val < bound)

/-- Bound on all values stored in a `Kernel.storage.Map K Std.U32` with empty flat backing. -/
def SessionMapValuesBounded {K : Type _} (m : Kernel.storage.Map K Std.U32) (bound : Nat) : Prop :=
  (∀ p ∈ m.local.contents.entries, p.2.val < bound) ∧
  m.flat = none

/-- Compact-aware whole-session core invariant on `Kernel.parse.Input`.
Distinguishes `env.names` WF, `env.name_keys` WF, their length equality, compact slot-table shape,
and compact handle bounds, and leaves `env.written` unconstrained so `commit_inner` can carry
`written` separately across `log_writes` / `record` / `take_writes`. -/
def SessionCoreWF (self : Kernel.parse.Input) : Prop :=
  SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names ∧
  SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys ∧
  sessionArenaLen self.env.name_keys = sessionArenaLen self.env.names ∧
  0 < sessionArenaLen self.env.names ∧
  SessionCliqueBoundsInv self ∧
  SessionIndexMapValuesBounded self.names (sessionArenaLen self.env.names) ∧
  SessionMapValuesBounded self.views.local (sessionArenaLen self.env.names) ∧
  SessionMapValuesBounded self.env.name_intern (sessionArenaLen self.env.names) ∧
  OptionCompactNameInternWF self.env.compact_name_intern (sessionArenaLen self.env.names)

private theorem u32_max_eq_sc : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_eq_sc (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem u32_cast_usize_val_sc (w64 : System.Platform.numBits = 64) (u : Std.U32) :
    (UScalar.cast .Usize u).val = u.val := by
  have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hu : u.val < 2 ^ 32 := by have := u.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [UScalar.cast_val_eq, hnum]
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_cast_u32_val_sc (_w64 : System.Platform.numBits = 64) (i : Std.Usize)
    (hi : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt hi

private theorem u32_wrapping_add_val_sc (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    (Std.U32.wrapping_add a b).val = a.val + b.val := by
  change (BitVec.toNat (a.bv + b.bv)) = a.val + b.val
  rw [BitVec.toNat_add]
  change (a.val + b.val) % 2 ^ UScalarTy.U32.numBits = a.val + b.val
  rw [UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

private theorem u32_wrapping_add_one_val (u : Std.U32) (hu : u.val < U32.max) :
    (Std.U32.wrapping_add u 1#u32).val = u.val + 1 := by
  have hm := u32_max_eq_sc
  have h1 : (1#u32 : Std.U32).val = 1 := rfl
  simpa [h1] using u32_wrapping_add_val_sc u 1#u32 (by omega)

private theorem u32_wrapping_sub_val_sc (a b : Std.U32) (h : b.val ≤ a.val) :
    (Std.U32.wrapping_sub a b).val = a.val - b.val := by
  have hbound : a.val < 2 ^ 32 := by have := a.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  change (BitVec.toNat (a.bv - b.bv)) = a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.U32.numBits - b.val + a.val) % 2 ^ UScalarTy.U32.numBits = a.val - b.val
  rw [UScalarTy.U32_numBits_eq]
  have heq : 2 ^ 32 - b.val + a.val = (a.val - b.val) + 2 ^ 32 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u32_wrapping_sub_one_val (u : Std.U32) (hu : u ≠ 0#u32) :
    (Std.U32.wrapping_sub u 1#u32).val = u.val - 1 := by
  have hpos : 0 < u.val := by
    by_contra h0
    have hval : u.val = 0 := by omega
    exact hu (UScalar.eq_of_val_eq hval)
  have h1 : (1#u32 : Std.U32).val = 1 := rfl
  simpa [h1] using u32_wrapping_sub_val_sc u 1#u32 (by omega)

private theorem usize_wrapping_mul_mod_sc (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) :
    (Std.Usize.wrapping_mul a b).val = (a.val * b.val) % 2 ^ 64 := by
  change (BitVec.toNat (a.bv * b.bv)) = (a.val * b.val) % 2 ^ 64
  rw [BitVec.toNat_mul]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val * b.val) % 2 ^ UScalarTy.Usize.numBits = (a.val * b.val) % 2 ^ 64
  rw [hnb]

private theorem usize_wrapping_add_val_sc (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  change (BitVec.toNat (a.bv + b.bv)) = a.val + b.val
  rw [BitVec.toNat_add]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val + b.val) % 2 ^ UScalarTy.Usize.numBits = a.val + b.val
  rw [hnb]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_sub_val_sc (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have ha : a.val < 2 ^ 64 := by have := a.hBounds; rw [hnb] at this; exact this
  change (BitVec.toNat (a.bv - b.bv)) = a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.Usize.numBits - b.val + a.val) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
  rw [hnb]
  have heq : 2 ^ 64 - b.val + a.val = (a.val - b.val) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_sub_lt_val_sc (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val < b.val) :
    (Std.Usize.wrapping_sub a b).val = 2 ^ 64 + a.val - b.val := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hb : b.val < 2 ^ 64 := by have := b.hBounds; rw [hnb] at this; exact this
  change (BitVec.toNat (a.bv - b.bv)) = 2 ^ 64 + a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.Usize.numBits - b.val + a.val) % 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 + a.val - b.val
  rw [hnb]
  have heq : 2 ^ 64 - b.val + a.val = 2 ^ 64 + a.val - b.val := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_mul_val_sc (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val * b.val < 2 ^ 64) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  change (BitVec.toNat (a.bv * b.bv)) = a.val * b.val
  rw [BitVec.toNat_mul]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val * b.val) % 2 ^ UScalarTy.Usize.numBits = a.val * b.val
  rw [hnb]
  exact Nat.mod_eq_of_lt h

private theorem usize_and_le_right (a b : Std.Usize) : (a &&& b).val ≤ b.val := by
  change (a.bv &&& b.bv).toNat ≤ b.bv.toNat
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

private theorem usize_and_mask_lt (w64 : System.Platform.numBits = 64)
    (x len : Std.Usize) (hlen : 0 < len.val) :
    (x &&& Std.Usize.wrapping_sub len 1#usize).val < len.val := by
  have hle := usize_and_le_right x (Std.Usize.wrapping_sub len 1#usize)
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hsub := usize_wrapping_sub_val_sc w64 len 1#usize (by omega)
  omega

private theorem mem_of_mem_set_sc {α : Type _} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hmem)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hmem with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hmem')

private theorem spec_eq_ok_sc {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = Result.ok x ∧ p x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem vec_index_usize_ok_sc {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (v.val[i.val]'hi) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  simp [hi]

private theorem vec_index_usize_eq_ok_sc {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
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

private theorem vec_index_mut_set_sc {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize}
    {cur : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (cur, back))
    (x : T) :
    (back x).val = v.val.set i.val x := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  cases heq
  simp [alloc.vec.Vec.set]

private theorem vec_index_mut_ok_sc {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ back : T → alloc.vec.Vec T,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        .ok (v.val[i.val]'hi, back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize]
  have hget : alloc.vec.Vec.index_usize v i = .ok (v.val[i.val]'hi) := by
    simp [alloc.vec.Vec.index_usize, hi]
  refine ⟨fun x => v.set i x, by simp [hget], fun x => by simp [alloc.vec.Vec.set]⟩

private theorem vec_from_elem_builtin_ok {T : Type} (x : T) (n : Std.Usize) :
    ∃ v : alloc.vec.Vec T,
      alloc.vec.from_elem (BuiltinClone T) x n = .ok v ∧
      v.val = List.replicate n.val x := by
  obtain ⟨v, hv, hval, _⟩ :=
    spec_eq_ok_sc (alloc.vec.from_elem_spec (BuiltinClone T) x n rfl)
  exact ⟨v, hv, hval⟩

private theorem vec_from_elem_builtin_eq {T : Type} {x : T} {n : Std.Usize} {v : alloc.vec.Vec T}
    (h : alloc.vec.from_elem (BuiltinClone T) x n = .ok v) :
    v.val = List.replicate n.val x := by
  obtain ⟨v', hv', hval⟩ := vec_from_elem_builtin_ok x n
  rw [hv'] at h
  have heq := Result.ok_injective h
  subst heq
  exact hval

private theorem isPowerOfTwo_nextPowerOfTwo (n : Nat) :
    ∃ k : Nat, n.nextPowerOfTwo = 2 ^ k :=
  Nat.isPowerOfTwo_nextPowerOfTwo n

private theorem max_256_power_of_two (n : Nat) (h : n = 0 ∨ ∃ k : Nat, n = 2 ^ k) :
    256 ≤ max n 256 ∧ ∃ k : Nat, max n 256 = 2 ^ k := by
  refine ⟨Nat.le_max_right _ _, ?_⟩
  rcases h with rfl | ⟨k, rfl⟩
  · exact ⟨8, by decide⟩
  · by_cases hle : 2 ^ k ≤ 256
    · rw [Nat.max_eq_right hle]; exact ⟨8, by decide⟩
    · rw [Nat.max_eq_left (by omega)]; exact ⟨k, rfl⟩

/-! ## Section 1b: CompactNameIntern Preservation and Probe-Step Safety -/

private theorem compactNameInternValueBounded_mono {cni : Kernel.env.CompactNameIntern}
    {b1 b2 : Nat} (h : CompactNameInternValueBounded cni b1) (hle : b1 ≤ b2) :
    CompactNameInternValueBounded cni b2 :=
  fun p hp hne => Nat.lt_of_lt_of_le (h p hp hne) hle

private theorem optionCompactNameInternWF_mono {c : Option Kernel.env.CompactNameIntern}
    {b1 b2 : Nat} (h : OptionCompactNameInternWF c b1) (hle : b1 ≤ b2) :
    OptionCompactNameInternWF c b2 := by
  cases c with
  | none => trivial
  | some cni => exact ⟨h.1, compactNameInternValueBounded_mono h.2 hle⟩

private theorem compact_grow_loop0_wf {bound : Nat} (mask : Std.Usize) :
    ∀ (iter : core.slice.iter.Iter (Std.U32 × Std.U32))
      (new_slots : alloc.vec.Vec (Std.U32 × Std.U32))
      (out : alloc.vec.Vec (Std.U32 × Std.U32)),
      (∀ p ∈ iter.slice.val.drop iter.i, p.2 ≠ 0#u32 → p.2.val - 1 < bound) →
      (∀ p ∈ new_slots.val, p.2 ≠ 0#u32 → p.2.val - 1 < bound) →
      Kernel.env.CompactNameIntern.grow_loop0 iter new_slots mask = .ok out →
      out.val.length = new_slots.val.length ∧
      ∀ p ∈ out.val, p.2 ≠ 0#u32 → p.2.val - 1 < bound := by
  partial_induct Kernel.env.CompactNameIntern.grow_loop0
  intro grow_loop0 ih iter new_slots out hiter hns hstep
  dsimp only at hstep
  obtain ⟨⟨o, iter1⟩, hnext, hstep⟩ := bind_eq_ok hstep
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · next hlt =>
    have hh := Result.ok_injective hnext
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hlt_len : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt_len
    have hiter1 : ∀ q ∈ iter.slice.val.drop (iter.i + 1), q.2 ≠ 0#u32 → q.2.val - 1 < bound :=
      fun q hq => hiter q (by rw [hdrop]; exact List.mem_cons_of_mem _ hq)
    rcases hp : (iter.slice[iter.i]'hlt) with ⟨h, np1⟩
    rw [hp] at hstep
    by_cases hnp : np1 = 0#u32
    · have hstep' :
          grow_loop0
            { slice := iter.slice, i := iter.i + 1 } new_slots = Result.ok out := by
        simpa [hnp] using hstep
      exact ih ⟨iter.slice, iter.i + 1⟩ new_slots out hiter1 hns hstep'
    · have hstep' :
          (do
            let i ← lift (UScalar.cast UScalarTy.Usize h)
            let i1 ← lift (i &&& mask)
            let i2 ← Kernel.env.CompactNameIntern.grow_loop0_loop0 new_slots mask i1
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (U32 × U32)) new_slots i2
            grow_loop0
              { slice := iter.slice, i := iter.i + 1 }
              (index_mut_back (h, np1))) = Result.ok out := by
        have hnz : np1.val ≠ 0 := fun hz => hnp (UScalar.eq_of_val_eq hz)
        simpa [hnz] using hstep
      have hp_eq : iter.slice.val[iter.i]'hlt_len = (h, np1) := hp
      have hp_ok : np1.val - 1 < bound := by
        have hmem : (h, np1) ∈ iter.slice.val.drop iter.i := by
          rw [hdrop, hp_eq]; exact List.mem_cons_self ..
        exact hiter (h, np1) hmem hnp
      dsimp only [lift] at hstep'
      rw [Std.bind_ok, Std.bind_ok] at hstep'
      obtain ⟨i2, _, hstep'⟩ := bind_eq_ok hstep'
      obtain ⟨⟨_, back⟩, hmut, hstep'⟩ := bind_eq_ok hstep'
      have hset : (back (h, np1)).val = new_slots.val.set i2.val (h, np1) :=
        vec_index_mut_set_sc hmut (h, np1)
      have hns1 : ∀ q ∈ (back (h, np1)).val, q.2 ≠ 0#u32 → q.2.val - 1 < bound := by
        intro q hq hqne
        rw [hset] at hq
        rcases mem_of_mem_set_sc hq with rfl | hmem
        · exact hp_ok
        · exact hns q hmem hqne
      have ⟨hlen_out, hout⟩ := ih ⟨iter.slice, iter.i + 1⟩ (back _) out hiter1 hns1 hstep'
      refine ⟨?_, hout⟩
      rw [hlen_out, hset, List.length_set]
  · have hh := Result.ok_injective hnext
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hout := Result.ok_injective hstep; subst hout
    exact ⟨rfl, hns⟩

/-- Normal-return preservation of slot-table shape and handle bounds across
`Kernel.env.CompactNameIntern.grow`. -/
theorem compact_name_intern_grow_wf (w64 : System.Platform.numBits = 64)
    {cni cni' : Kernel.env.CompactNameIntern} {bound : Nat}
    (hslot : CompactNameInternSlotWF cni)
    (hval : CompactNameInternValueBounded cni bound)
    (h : Kernel.env.CompactNameIntern.grow cni = .ok cni') :
    CompactNameInternSlotWF cni' ∧
    CompactNameInternValueBounded cni' bound ∧
    256 ≤ cni'.slots.val.length := by
  unfold Kernel.env.CompactNameIntern.grow at h
  dsimp only [lift] at h
  rw [Std.bind_ok, Std.bind_ok] at h
  obtain ⟨new_slots, hfe, h⟩ := bind_eq_ok h
  rw [Std.bind_ok] at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  obtain ⟨new_slots1, hloop, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  subst heq
  have hfe_val : new_slots.val = List.replicate
      (core.cmp.impls.OrdUsize.max (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize) 256#usize).val
      (0#u32, 0#u32) := vec_from_elem_builtin_eq hfe
  have hiter_eq : iter = ⟨cni.slots.slice, 0⟩ := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    exact (Result.ok_injective hiter).symm
  subst hiter_eq
  have hns0 : ∀ p ∈ new_slots.val, p.2 ≠ 0#u32 → p.2.val - 1 < bound := by
    intro p hp hne
    rw [hfe_val, List.mem_replicate] at hp
    exact absurd (congrArg Prod.snd hp.2) hne
  have ⟨hlen1, hbound1⟩ := compact_grow_loop0_wf (bound := bound) _ ⟨cni.slots.slice, 0⟩ new_slots _
    (fun p hp => hval p (by have : p ∈ cni.slots.val := hp; exact this)) hns0 hloop
  -- `new_cap = max (wrapping_mul len 2) 256` is a power of two ≥ 256.
  obtain ⟨_, k, hk⟩ := hslot
  have hpow_mul : (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize).val = 0 ∨
      ∃ m : Nat, (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize).val = 2 ^ m := by
    have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    have hlen_lt : cni.slots.val.length < 2 ^ 64 := by
      have := (alloc.vec.Vec.len cni.slots).hBounds; rw [hnb] at this; exact this
    have h2val : (2#usize : Std.Usize).val = 2 := rfl
    by_cases hlt64 : cni.slots.val.length * 2 < 2 ^ 64
    · right
      refine ⟨k + 1, ?_⟩
      have hlt64' : (alloc.vec.Vec.len cni.slots).val * (2#usize : Std.Usize).val < 2 ^ 64 := by
        rw [h2val]; exact hlt64
      rw [usize_wrapping_mul_val_sc w64 (alloc.vec.Vec.len cni.slots) 2#usize hlt64', h2val]
      change cni.slots.val.length * 2 = 2 ^ (k + 1)
      rw [hk, Nat.pow_succ]
    · left
      have hk63 : k = 63 := by
        have h1 : 2 ^ k < 2 ^ 64 := hk ▸ hlen_lt
        have h2 : 2 ^ 64 ≤ 2 ^ k * 2 := by omega
        have hklt : k < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
        have hkge : 64 ≤ k + 1 :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [Nat.pow_succ]; exact h2)
        omega
      rw [usize_wrapping_mul_mod_sc w64 (alloc.vec.Vec.len cni.slots) 2#usize, h2val]
      change (cni.slots.val.length * 2) % 2 ^ 64 = 0
      rw [hk, hk63]
      decide
  have hmax_eq :
      (core.cmp.impls.OrdUsize.max (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize) 256#usize).val =
      max (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize).val 256 := by
    rw [core.cmp.impls.OrdUsize.max_val]; rfl
  have ⟨hge256, hpow_cap⟩ := max_256_power_of_two _ hpow_mul
  rw [← hmax_eq] at hge256 hpow_cap
  have hlen_ns : new_slots1.val.length =
      (core.cmp.impls.OrdUsize.max (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 2#usize) 256#usize).val := by
    rw [hlen1, hfe_val, List.length_replicate]
  refine ⟨⟨by rw [hlen_ns]; omega, hlen_ns ▸ hpow_cap⟩, hbound1, by rw [hlen_ns]; exact hge256⟩

/-- Normal-return preservation of slot-table shape and handle bounds across
`Kernel.env.CompactNameIntern.insert_raw`. -/
theorem compact_name_intern_insert_raw_wf (w64 : System.Platform.numBits = 64)
    {cni cni' : Kernel.env.CompactNameIntern} {hval_u32 nm : Std.U32} {bound bound' : Nat}
    (hslot : CompactNameInternSlotWF cni)
    (hval : CompactNameInternValueBounded cni bound)
    (hble : bound ≤ bound')
    (hname_max : nm.val < U32.max)
    (hname_lt : nm.val < bound')
    (h : Kernel.env.CompactNameIntern.insert_raw cni hval_u32 nm = .ok cni') :
    CompactNameInternSlotWF cni' ∧
    CompactNameInternValueBounded cni' bound' := by
  unfold Kernel.env.CompactNameIntern.insert_raw at h
  dsimp only [lift] at h
  rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at h
  obtain ⟨self1, hself1, h⟩ := bind_eq_ok h
  have ⟨hslot1, hval1⟩ : CompactNameInternSlotWF self1 ∧ CompactNameInternValueBounded self1 bound := by
    split at hself1
    · obtain ⟨hs, hv, _⟩ := compact_name_intern_grow_wf w64 hslot hval hself1
      exact ⟨hs, hv⟩
    · have heq := Result.ok_injective hself1; subst heq; exact ⟨hslot, hval⟩
  rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at h
  obtain ⟨i7, _, h⟩ := bind_eq_ok h
  rw [Std.bind_ok] at h
  obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
  simp only [Std.bind_ok] at h
  have heq := Result.ok_injective h
  subst heq
  have hset : (back (hval_u32, Std.U32.wrapping_add nm 1#u32)).val =
      self1.slots.val.set i7.val (hval_u32, Std.U32.wrapping_add nm 1#u32) :=
    vec_index_mut_set_sc hmut _
  refine ⟨?_, ?_⟩
  · refine ⟨by rw [hset, List.length_set]; exact hslot1.1, ?_⟩
    obtain ⟨k, hk⟩ := hslot1.2
    exact ⟨k, by rw [hset, List.length_set]; exact hk⟩
  · intro p hp hne
    rw [hset] at hp
    rcases mem_of_mem_set_sc hp with rfl | hmem
    · have hadd := u32_wrapping_add_one_val nm hname_max
      change (Std.U32.wrapping_add nm 1#u32).val - 1 < bound'
      rw [hadd]; omega
    · exact Nat.lt_of_lt_of_le (hval1 p hmem hne) hble

/-- Normal-return preservation of slot-table shape and handle bounds across
`Kernel.env.CompactNameIntern.with_capacity`: produces a positive power-of-two slot table with
every occupied slot storing `np1 - 1 < 1` (the root handle `0`). -/
theorem compact_name_intern_with_capacity_wf (w64 : System.Platform.numBits = 64)
    {est : Std.Usize} {cni : Kernel.env.CompactNameIntern}
    (h : Kernel.env.CompactNameIntern.with_capacity est = .ok cni) :
    CompactNameInternSlotWF cni ∧
    CompactNameInternValueBounded cni 1 := by
  unfold Kernel.env.CompactNameIntern.with_capacity at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  dsimp only [lift] at h
  rw [Std.bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hv_val := vec_from_elem_builtin_eq hv
  have hi1_pow : i1.val = 0 ∨ ∃ k : Nat, i1.val = 2 ^ k := by
    unfold core.num.Usize.next_power_of_two at hi1
    dsimp only at hi1
    split at hi1
    · have heq := Result.ok_injective hi1; subst heq
      right; exact isPowerOfTwo_nextPowerOfTwo i.val
    · have heq := Result.ok_injective hi1; subst heq; left; rfl
  have hmax_eq : (core.cmp.impls.OrdUsize.max i1 256#usize).val = max i1.val 256 := by
    rw [core.cmp.impls.OrdUsize.max_val]; rfl
  have ⟨hge256, hpow⟩ := max_256_power_of_two i1.val hi1_pow
  rw [← hmax_eq] at hge256 hpow
  have hslot0 : CompactNameInternSlotWF { slots := v, len := 0#usize } :=
    ⟨by rw [hv_val, List.length_replicate]; omega,
     by obtain ⟨k, hk⟩ := hpow; exact ⟨k, by rw [hv_val, List.length_replicate, hk]⟩⟩
  have hval0 : CompactNameInternValueBounded { slots := v, len := 0#usize } 1 := by
    intro p hp hne
    simp only [hv_val, List.mem_replicate] at hp
    exact absurd (congrArg Prod.snd hp.2) hne
  exact compact_name_intern_insert_raw_wf w64 hslot0 hval0 (Nat.le_refl 1)
    (by rw [u32_max_eq_sc]; decide) (by decide) h

/-- Per-step probe safety for compact name interning, explicitly separating:
1. Slot-table indexing safety (`idx = x &&& (slots.len - 1) < slots.len`, from `CompactNameInternSlotWF`);
2. `name_keys` arena lookup safety on any occupied slot (`np1 ≠ 0` gives `np1 - 1 < sessionArenaLen e.name_keys`,
   combining `CompactNameInternValueBounded` with `sessionArenaLen e.name_keys = sessionArenaLen e.names` and
   `SessionArenaWF ... e.name_keys`);
3. `names` handle lookup safety (`np1 - 1 < sessionArenaLen e.names`, from `SessionArenaWF ... e.names`).

This proves per-step probe safety and normal-return bounds without claiming probe-loop termination
on arbitrary full tables. -/
theorem compact_name_intern_probe_step_safe (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} {cni : Kernel.env.CompactNameIntern}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (heqLen : sessionArenaLen e.name_keys = sessionArenaLen e.names)
    (hslot : CompactNameInternSlotWF cni)
    (hval : CompactNameInternValueBounded cni (sessionArenaLen e.names))
    (x : Std.Usize) :
    let mask := Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize
    let slotIdx := x &&& mask
    ∃ slot : Std.U32 × Std.U32,
      slotIdx.val < cni.slots.val.length ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32))
        cni.slots slotIdx = .ok slot ∧
      (slot.2 ≠ 0#u32 →
        let handle := Std.U32.wrapping_sub slot.2 1#u32
        let kIdx := UScalar.cast .Usize handle
        handle.val < sessionArenaLen e.names ∧
        kIdx.val < sessionArenaLen e.name_keys ∧
        (∃ nk, Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys kIdx = .ok nk) ∧
        (∃ disp, Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names kIdx = .ok disp)) := by
  dsimp only
  have hlt : (x &&& Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize).val <
      cni.slots.val.length := usize_and_mask_lt w64 x (alloc.vec.Vec.len cni.slots) hslot.1
  let slot := cni.slots.val[(x &&& Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize).val]'hlt
  refine ⟨slot, hlt, vec_index_usize_ok_sc cni.slots _ hlt, ?_⟩
  intro hne
  have hmem : slot ∈ cni.slots.val := List.getElem_mem hlt
  have hsub := u32_wrapping_sub_one_val slot.2 hne
  have hlt_names : (Std.U32.wrapping_sub slot.2 1#u32).val < sessionArenaLen e.names := by
    rw [hsub]; exact hval slot hmem hne
  have hcast := u32_cast_usize_val_sc w64 (Std.U32.wrapping_sub slot.2 1#u32)
  have hlt_keys : (UScalar.cast .Usize (Std.U32.wrapping_sub slot.2 1#u32)).val < sessionArenaLen e.name_keys := by
    rw [hcast, heqLen]; exact hlt_names
  exact ⟨hlt_names, hlt_keys, hkeys.2 _ hlt_keys, hnames.2 _ (by rw [hcast]; exact hlt_names)⟩

/-! ## Section 2: Arena/Map/IndexMap Primitives and Both Real CLI Compact-On Initializations -/

private theorem arena_len_eq_ok_sc (w64 : System.Platform.numBits = 64)
    {T : Type _} {a : Kernel.verified_arena.Arena T}
    (hlt : sessionArenaLen a < 2 ^ 64) {n : Std.Usize}
    (h : Kernel.verified_arena.Arena.len a = .ok n) :
    n.val = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len at h
  dsimp only [lift] at h
  simp only [Std.bind_ok] at h
  have hlen := Result.ok_injective h
  subst hlen
  exact usize_wrapping_add_val_sc w64 a.base.deref.len (alloc.vec.Vec.len a.tail) hlt

private theorem arena_len_ok_sc (w64 : System.Platform.numBits = 64)
    {T : Type _} {a : Kernel.verified_arena.Arena T}
    (hlt : sessionArenaLen a < 2 ^ 64) :
    ∃ n : Std.Usize, Kernel.verified_arena.Arena.len a = .ok n ∧ n.val = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len
  dsimp only [lift]
  simp only [Std.bind_ok]
  exact ⟨_, rfl, usize_wrapping_add_val_sc w64 a.base.deref.len (alloc.vec.Vec.len a.tail) hlt⟩

private theorem arena_default_wf_sc {T : Type _} (inst : Kernel.storage.PageRecord T)
    {a : Kernel.verified_arena.Arena T}
    (h : Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a) :
    SessionArenaWF inst a ∧ sessionArenaLen a = 0 ∧
    a.base.deref.flat = none ∧ a.base.deref.values.val = [] ∧
    a.base.deref.len = 0#usize ∧ a.tail.val = [] ∧
    a.private = false ∧ a.leases = 0#usize := by
  unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default
    Kernel.storage.Base.new at h
  dsimp only [lift] at h
  rw [Std.bind_ok, Std.bind_ok] at h
  have heq := Result.ok_injective h
  subst heq
  refine ⟨⟨by simp [sessionArenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref],
    fun i hi => by
      simp [sessionArenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref] at hi⟩,
    by simp [sessionArenaLen, alloc.vec.Vec.new, alloc.sync.Arc.new, alloc.sync.Arc.deref],
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem arena_push_wf_sc (w64 : System.Platform.numBits = 64)
    {T : Type} {inst : Kernel.storage.PageRecord T}
    {a a' : Kernel.verified_arena.Arena T} {x : T}
    (hwf : SessionArenaWF inst a)
    (hlt_next : sessionArenaLen a + 1 < 2 ^ 64)
    (hpush : Kernel.verified_arena.Arena.push a x = .ok a') :
    SessionArenaWF inst a' ∧
    sessionArenaLen a' = sessionArenaLen a + 1 ∧
    a'.base = a.base ∧
    a'.tail.val = a.tail.val ++ [x] ∧
    a'.private = a.private ∧
    a'.leases = a.leases := by
  unfold Kernel.verified_arena.Arena.push at hpush
  obtain ⟨t1, ht1, hpush⟩ := bind_eq_ok hpush
  have hEq := Result.ok_injective hpush
  subst hEq
  have ht1_val : t1.val = a.tail.val ++ [x] := vec_push_ok_spec ht1
  have hlen_a' : sessionArenaLen { a with tail := t1 } = sessionArenaLen a + 1 := by
    simp only [sessionArenaLen, ht1_val, List.length_append, List.length_singleton]
    omega
  refine ⟨⟨by rw [hlen_a']; exact hlt_next, ?_⟩, hlen_a', rfl, ht1_val, rfl, rfl⟩
  intro i hi
  rw [hlen_a'] at hi
  by_cases hilt : i.val < sessionArenaLen a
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
      have hv_deref : t1.deref.val = t1.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [ht_deref] at hdisp
      rw [hv_deref]
      have hsub_eq :
          (core.num.Usize.wrapping_sub i a.base.deref.len).val < a.tail.val.length →
          t1.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? =
            a.tail.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? := by
        intro hlt_t
        rw [ht1_val, List.getElem?_append_left hlt_t]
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
          have hsub : (core.num.Usize.wrapping_sub i a.base.deref.len).val = i.val - a.base.deref.len.val :=
            usize_wrapping_sub_val_sc w64 i a.base.deref.len (by omega)
          have : i.val < a.base.deref.len.val + a.tail.val.length := hilt
          omega
        have hsub_wrap : (core.num.Usize.wrapping_sub i a.base.deref.len).val = 2 ^ 64 + i.val - a.base.deref.len.val :=
          usize_wrapping_sub_lt_val_sc w64 i a.base.deref.len hi_lt_base
        have hnone_v : t1.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? = none := by
          apply List.getElem?_eq_none
          rw [ht1_val, List.length_append, List.length_singleton, hsub_wrap]
          have : a.base.deref.len.val + a.tail.val.length + 1 < 2 ^ 64 := hlt_next
          omega
        rw [hnone_v]
        rw [htail] at hdisp
        exact ⟨disp, hdisp⟩
  · have hi_eq : i.val = sessionArenaLen a := by omega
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
      have hv_deref : t1.deref.val = t1.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hv_deref]
      have hge_b : a.base.deref.len.val ≤ i.val := by unfold sessionArenaLen at hi_eq; omega
      have hsub : (core.num.Usize.wrapping_sub i a.base.deref.len).val = i.val - a.base.deref.len.val :=
        usize_wrapping_sub_val_sc w64 i a.base.deref.len hge_b
      have hoff : (core.num.Usize.wrapping_sub i a.base.deref.len).val = a.tail.val.length := by
        rw [hsub]; unfold sessionArenaLen at hi_eq; omega
      have hget_v : t1.val[(core.num.Usize.wrapping_sub i a.base.deref.len).val]? = some x := by
        rw [hoff, ht1_val, List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [hget_v, Std.bind_ok]
      exact ⟨x, rfl⟩

private theorem vec_reserve_eq_sc {T : Type} {A : Type} {v v' : alloc.vec.Vec T} {n : Std.Usize}
    (h : alloc.vec.Vec.reserve A v n = .ok v') : v' = v := by
  unfold alloc.vec.Vec.reserve at h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  by_cases hc : v.val.length + n.val ≤ Usize.max ∧ (sz.val = 0 ∨ (v.val.length + n.val) * sz.val ≤ Usize.max / 2)
  · rw [ite_eq_left hc] at h; exact (Result.ok_injective h).symm
  · rw [ite_eq_right hc] at h; simp at h

private theorem hashMap_reserve_eq_sc {K V S A : Type} {H : Type}
    {eqI : core.cmp.Eq K} {hashI : core.hash.Hash K} {bhI : Kernel.core.hash.BuildHasher S H}
    {m m' : std.collections.hash.map.HashMap K V S A} {n : Std.Usize}
    (h : std.collections.hash.map.HashMap.reserve eqI hashI bhI m n = .ok m') : m' = m := by
  unfold std.collections.hash.map.HashMap.reserve at h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · exact (Result.ok_injective h).symm
  · simp at h

/-- `verified_arena.Arena.reserve` leaves the arena unchanged on normal return. -/
theorem arena_reserve_eq {T : Type} {a a' : Kernel.verified_arena.Arena T} {n : Std.Usize}
    (h : Kernel.verified_arena.Arena.reserve a n = .ok a') : a' = a := by
  unfold Kernel.verified_arena.Arena.reserve at h
  by_cases hp : a.private = true
  · rw [ite_eq_left hp] at h; exact (Result.ok_injective h).symm
  · rw [ite_eq_right hp] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    by_cases hbT : b = true
    · rw [ite_eq_left hbT] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      by_cases hb2T : b2 = true
      · rw [ite_eq_left hb2T] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        have hv' := vec_reserve_eq_sc hv; subst hv'
        have heq := Result.ok_injective h; subst heq; rfl
      · rw [ite_eq_right hb2T] at h
        by_cases hl : a.leases = 0#usize
        · rw [ite_eq_left hl] at h
          obtain ⟨⟨b3, back⟩, hex, h⟩ := bind_eq_ok h
          have hex_val : b3 = a.base.deref ∧ back b3 = a.base := by
            unfold Kernel.verified_exclusive.arc_exclusive_mut at hex
            rw [alloc.sync.Arc.get_mut.eq_source] at hex
            obtain ⟨⟨o, gm_back⟩, hgm, hex⟩ := bind_eq_ok hex
            unfold alloc.sync.Arc.get_mut.source at hgm
            have hgm' := Result.ok_injective hgm
            simp only [Prod.mk.injEq] at hgm'
            obtain ⟨rfl, rfl⟩ := hgm'
            obtain ⟨⟨t, exp_back⟩, hexp, hex⟩ := bind_eq_ok hex
            unfold core.option.Option.expect0Mut1T0 at hexp
            have hexp' := Result.ok_injective hexp
            simp only [Prod.mk.injEq] at hexp'
            obtain ⟨rfl, rfl⟩ := hexp'
            have hex' := Result.ok_injective hex
            simp only [Prod.mk.injEq] at hex'
            obtain ⟨rfl, rfl⟩ := hex'
            exact ⟨rfl, rfl⟩
          obtain ⟨b4, hbr, h⟩ := bind_eq_ok h
          have hb4 : b4 = b3 := by
            unfold Kernel.storage.Base.reserve at hbr
            cases hfl : b3.flat with
            | none =>
              rw [hfl] at hbr
              obtain ⟨v, hv, hbr⟩ := bind_eq_ok hbr
              have hv' := vec_reserve_eq_sc hv; subst hv'
              have heq := Result.ok_injective hbr; subst heq
              cases b3; simp at hfl; subst hfl; rfl
            | some fl =>
              rw [hfl] at hbr
              obtain ⟨v, hv, hbr⟩ := bind_eq_ok hbr
              have hv' := vec_reserve_eq_sc hv; subst hv'
              have heq := Result.ok_injective hbr; subst heq
              cases b3; simp at hfl; subst hfl; rfl
          subst hb4
          have h' : Result.ok { base := back b4, tail := a.tail, «private» := a.private, leases := a.leases } = Result.ok a' := by
            simpa [hbr, Std.bind_ok] using h
          have heq := Result.ok_injective h'; subst heq
          simp only [hex_val.2]
        · rw [ite_eq_right hl] at h; exact (Result.ok_injective h).symm
    · rw [ite_eq_right hbT] at h; exact (Result.ok_injective h).symm

private theorem storage_map_reserve_eq_sc {K V : Type}
    {hI : core.hash.Hash K} {eI : core.cmp.Eq K} {sI : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V} {n : Std.Usize}
    (h : Kernel.storage.Map.reserve hI eI sI m n = .ok m') : m' = m := by
  unfold Kernel.storage.Map.reserve at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  have hhm' := hashMap_reserve_eq_sc hhm; subst hhm'
  have heq := Result.ok_injective h; subst heq; rfl

private theorem sessionMapValuesBounded_mono {K : Type _} {m : Kernel.storage.Map K Std.U32}
    {b1 b2 : Nat} (h : SessionMapValuesBounded m b1) (hle : b1 ≤ b2) :
    SessionMapValuesBounded m b2 :=
  ⟨fun p hp => Nat.lt_of_lt_of_le (h.1 p hp) hle, h.2⟩

private theorem sessionIndexMapValuesBounded_mono {im : Kernel.parse.IndexMap} {b1 b2 : Nat}
    (h : SessionIndexMapValuesBounded im b1) (hle : b1 ≤ b2) :
    SessionIndexMapValuesBounded im b2 :=
  ⟨Nat.le_trans h.1 hle, fun x hx => Nat.lt_of_lt_of_le (h.2.1 x hx) hle,
   fun p hp => Nat.lt_of_lt_of_le (h.2.2 p hp) hle⟩

private theorem sessionCliqueBoundsInv_mono {self self' : Kernel.parse.Input}
    (h : SessionCliqueBoundsInv self) (hcl : self'.clique = self.clique)
    (hle : sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names) :
    SessionCliqueBoundsInv self' := by
  unfold SessionCliqueBoundsInv at h ⊢
  rw [hcl]
  cases hc : self.clique with
  | none => trivial
  | some cl =>
    rw [hc] at h
    exact ⟨h.1, fun n hn => Nat.lt_of_lt_of_le (h.2 n hn) hle⟩

private theorem finiteMap_search_mem_sc {K Q V : Type _}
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

private theorem finiteMap_put_mem_sc {K V : Type} (fm : KernelModel.FiniteMap K V)
    (k : K) (v : V) (p : K × V) (hp : p ∈ (fm.put k v).entries) :
    p = (k, v) ∨ p ∈ fm.entries := by
  unfold KernelModel.FiniteMap.put KernelModel.FiniteMap.erase at hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hrest
  · exact Or.inl rfl
  · exact Or.inr (List.mem_filter.mp hrest).1

private theorem hashMap_get_mem_sc {K V S A Q Clause2_Hasher : Type _}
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
    have hmem := finiteMap_search_mem_sc i4 i6 q m.contents.entries p hsearch
    exact ⟨p.1, hv ▸ hmem⟩

private theorem finiteMap_updateValue_mem_sc {K V : Type} (fm : KernelModel.FiniteMap K V)
    (k : K) (v : V) (p : K × V) (hp : p ∈ (KernelModel.updateValue fm k v).entries) :
    p.2 = v ∨ p ∈ fm.entries := by
  unfold KernelModel.updateValue at hp
  simp only [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  by_cases hqk : q.1 = k
  · simp [hqk]
  · simp [hqk]; exact Or.inr hq

private theorem hashMap_insert_mem_sc {K V S A Clause2_Hasher : Type _}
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
      rcases finiteMap_put_mem_sc m.contents _ v p hp with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · simp at hm1)

private theorem hashMap_remove_mem_sc {K V S A Q Clause2_Hasher : Type _}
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

private theorem map_default_bounded_sc {K : Type _} {m : Kernel.storage.Map K Std.U32} {bound : Nat}
    (h : Kernel.storage.Map.Insts.CoreDefaultDefault.default K Std.U32 = .ok m) :
    SessionMapValuesBounded m bound := by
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

private theorem map_insert_bounded_sc {K : Type _}
    {h1 : core.hash.Hash K} {h2 : core.cmp.Eq K} {h3 : Kernel.storage.StableHash K}
    {h4 : core.clone.Clone K} {h5 : Kernel.storage.PageRecord (K × Std.U32)}
    {m m' : Kernel.storage.Map K Std.U32} {k : K} {v : Std.U32} {bound : Nat}
    (hm : SessionMapValuesBounded m bound) (hv : v.val < bound)
    (hins : Kernel.storage.Map.insert h1 h2 h3 h4 h5 m k v = .ok m') :
    SessionMapValuesBounded m' bound := by
  unfold Kernel.storage.Map.insert at hins
  rw [hm.2] at hins
  dsimp only [core.option.Option.is_none] at hins
  by_cases hundo : m.undo.isNone = true
  · simp only [Option.isNone_none, hundo, ↓reduceIte] at hins
    obtain ⟨s, hs, hins⟩ := bind_eq_ok hins
    obtain ⟨⟨_, hm1⟩, hhi, hs⟩ := bind_eq_ok hs
    have hs' := Result.ok_injective hs; subst hs'
    have heq := Result.ok_injective hins; subst heq
    refine ⟨fun p hp => ?_, rfl⟩
    rcases hashMap_insert_mem_sc hhi hp with hval | hmem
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
      have heq := Result.ok_injective hins; subst heq
      refine ⟨fun p hp => ?_, rfl⟩
      rcases hashMap_insert_mem_sc hhi hp with hval | hmem
      · rw [hval]; exact hv
      · exact hm.1 p hmem
    | some _ =>
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨⟨_, _⟩, _, hins⟩ := bind_eq_ok hins
      obtain ⟨_, _, hins⟩ := bind_eq_ok hins
      have heq := Result.ok_injective hins; subst heq
      refine ⟨fun p hp => ?_, rfl⟩
      rcases hashMap_insert_mem_sc hhi hp with hval | hmem
      · rw [hval]; exact hv
      · exact hm.1 p hmem

private theorem map_entry_spec_sc {K : Type _}
    {h1 : core.hash.Hash K} {h2 : core.cmp.Eq K} {h3 : Kernel.storage.StableHash K}
    {h4 : core.clone.Clone K} {h5 : Kernel.storage.PageRecord (K × Std.U32)}
    {m : Kernel.storage.Map K Std.U32} {k : K} {bound : Nat}
    {e : Kernel.storage.Entry K Std.U32}
    {back : Kernel.storage.Entry K Std.U32 → Kernel.storage.Map K Std.U32}
    (hm : SessionMapValuesBounded m bound)
    (hent : Kernel.storage.Map.entry h1 h2 h3 h4 core.clone.CloneU32 h5 m k = .ok (e, back)) :
    (match e with
    | .Occupied v => v.val < bound ∧ SessionMapValuesBounded (back e) bound
    | .Vacant ve =>
      ∀ (k1 : K) (ve1 : Kernel.storage.VacantEntry K Std.U32)
        (wk_back : Kernel.storage.VacantEntry K Std.U32 → Kernel.storage.VacantEntry K Std.U32),
        Kernel.storage.VacantEntry.with_key h1 h2 h3 h4 ve = .ok ((k1, ve1), wk_back) →
        SessionMapValuesBounded (back (.Vacant (wk_back ve1))) bound ∧
        ∀ (v : Std.U32) (bound' : Nat) (ve2 : Kernel.storage.VacantEntry K Std.U32),
          bound ≤ bound' → v.val < bound' →
          Kernel.storage.VacantEntry.insert h1 h2 h3 h4 h5 ve1 v = .ok ve2 →
          SessionMapValuesBounded (back (.Vacant (wk_back ve2))) bound') := by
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
      · have heq := Result.ok_injective hhm_e; cases heq
        have hent' := Result.ok_injective hent; cases hent'
        intro k1 ve1 wk_back hwk
        unfold Kernel.storage.VacantEntry.with_key at hwk
        obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
        obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
        have hwk' := Result.ok_injective hwk; cases hwk'
        refine ⟨⟨hm.1, hm.2⟩, fun v bound' ve2 hble hv hins => ?_⟩
        unfold Kernel.storage.VacantEntry.insert at hins
        obtain ⟨⟨_, ins_back⟩, hins1, hins⟩ := bind_eq_ok hins
        have hins' := Result.ok_injective hins; cases hins'
        unfold std.collections.hash.map.VacantEntry.insert at hins1
        have hins1' := Result.ok_injective hins1; cases hins1'
        refine ⟨fun p hp => ?_, hm.2⟩
        rcases finiteMap_put_mem_sc m.local.contents k v p hp with rfl | hmem
        · exact hv
        · exact Nat.lt_of_lt_of_le (hm.1 p hmem) hble
      · simp at hhm_e
    | some kv =>
      have hmem := finiteMap_search_mem_sc ⟨fun x => .ok x⟩ h2 k m.local.contents.entries kv hsearch
      have heq := Result.ok_injective hhm_e; cases heq
      obtain ⟨t, ht, hent⟩ := bind_eq_ok hent
      obtain ⟨t1, ht1, hent⟩ := bind_eq_ok hent
      have hent' := Result.ok_injective hent; cases hent'
      unfold std.collections.hash.map.OccupiedEntry.get at ht
      have ht' := Result.ok_injective ht; subst ht'
      have ht1' := Result.ok_injective ht1; subst ht1'
      refine ⟨hm.1 kv hmem, fun p hp => ?_, hm.2⟩
      rcases finiteMap_updateValue_mem_sc m.local.contents kv.1 kv.2 p hp with hval | hmem'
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
      have ho' := Result.ok_injective ho; subst ho'
      have hent' := Result.ok_injective hent; cases hent'
      intro k1 ve1 wk_back hwk
      unfold Kernel.storage.VacantEntry.with_key at hwk
      obtain ⟨_, _, hwk⟩ := bind_eq_ok hwk
      have hwk' := Result.ok_injective hwk; cases hwk'
      refine ⟨hm, fun v bound' ve2 hble hv hins => ?_⟩
      unfold Kernel.storage.VacantEntry.insert at hins
      obtain ⟨m1, hm1, hins⟩ := bind_eq_ok hins
      have hins' := Result.ok_injective hins; cases hins'
      exact map_insert_bounded_sc (sessionMapValuesBounded_mono hm hble) hv hm1
    | some val =>
      have ⟨k', hmem⟩ := hashMap_get_mem_sc ho_loc
      have ho' := Result.ok_injective ho; subst ho'
      obtain ⟨t, ht, hent⟩ := bind_eq_ok hent
      have hent' := Result.ok_injective hent; cases hent'
      have ht' := Result.ok_injective ht; subst ht'
      exact ⟨hm.1 (k', val) hmem, hm⟩

/-- Any handle retrieved by `Kernel.parse.IndexMap.get` from a `SessionIndexMapValuesBounded`
table is strictly below `bound`. -/
theorem session_index_map_get_bounded (_w64 : System.Platform.numBits = 64)
    {im : Kernel.parse.IndexMap} {idx : Kernel.ingest.Index} {bound : Nat} {v : Std.U32}
    (him : SessionIndexMapValuesBounded im bound)
    (hget : Kernel.parse.IndexMap.get im idx = .ok (some v)) :
    v.val < bound := by
  unfold Kernel.parse.IndexMap.get at hget
  cases idx with
  | Big _ =>
    obtain ⟨o, ho, hcop⟩ := bind_eq_ok hget
    cases o with
    | none => simp [core.option.OptionShared0T.copied] at hcop
    | some v0 =>
      simp only [core.option.OptionShared0T.copied] at hcop
      have hv := Option.some.inj (Result.ok_injective hcop); subst hv
      obtain ⟨k, hmem⟩ := hashMap_get_mem_sc ho
      exact him.2.2 (k, v0) hmem
  | Small n =>
    obtain ⟨r, _, hget⟩ := bind_eq_ok hget
    cases r with
    | Err _ =>
      obtain ⟨o, ho, hcop⟩ := bind_eq_ok hget
      cases o with
      | none => simp [core.option.OptionShared0T.copied] at hcop
      | some v0 =>
        simp only [core.option.OptionShared0T.copied] at hcop
        have hv := Option.some.inj (Result.ok_injective hcop); subst hv
        obtain ⟨k, hmem⟩ := hashMap_get_mem_sc ho
        exact him.2.2 (k, v0) hmem
    | Ok n1 =>
      dsimp only at hget
      by_cases hlt : n1 < im.identity
      · rw [ite_eq_left hlt] at hget
        dsimp only [lift] at hget; rw [Std.bind_ok] at hget
        have hv := Option.some.inj (Result.ok_injective hget); subst hv
        have hn1_lt : n1.val < bound := Nat.lt_of_lt_of_le hlt him.1
        have hmod : (UScalar.cast .U32 n1).val ≤ n1.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_le _ _
        omega
      · rw [ite_eq_right hlt] at hget
        dsimp only [lift] at hget
        rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok] at hget
        have hdd : im.dense.deref.val = im.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
        rw [hdd] at hget
        cases hd : im.dense.val[(Std.Usize.wrapping_sub n1 im.identity).val]? with
        | some v0 =>
          rw [hd] at hget
          have hv := Option.some.inj (Result.ok_injective hget); subst hv
          exact him.2.1 v0 (List.mem_of_getElem? hd)
        | none =>
          rw [hd] at hget
          obtain ⟨o1, ho1, hcop⟩ := bind_eq_ok hget
          cases o1 with
          | none => simp [core.option.OptionShared0T.copied] at hcop
          | some v0 =>
            simp only [core.option.OptionShared0T.copied] at hcop
            have hv := Option.some.inj (Result.ok_injective hcop); subst hv
            obtain ⟨k, hmem⟩ := hashMap_get_mem_sc ho1
            exact him.2.2 (k, v0) hmem

/-- `Kernel.parse.views.Input.visible_constant` maps handles `< bound` to handles `< bound`
whenever `self.views.local` satisfies `SessionMapValuesBounded _ bound`. -/
theorem session_views_visible_constant_bounded {self : Kernel.parse.Input} {bound : Nat}
    (hvis : SessionMapValuesBounded self.views.local bound) {n m : Std.U32}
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
      obtain ⟨k, hmem⟩ := hashMap_get_mem_sc holoc
      exact hvis.1 (k, v) hmem

private theorem indexMap_materialize_loop_bounded_sc {im : Kernel.parse.IndexMap}
    {bound : Nat} (hid : im.identity.val ≤ bound) :
    ∀ dense i dense',
      (∀ x ∈ dense.val, x.val < bound) →
      Kernel.parse.IndexMap.materialize_identity_loop im dense i = .ok dense' →
      ∀ x ∈ dense'.val, x.val < bound := by
  partial_induct Kernel.parse.IndexMap.materialize_identity_loop
  intro _ ih dense i dense' hd hstep
  dsimp only at hstep
  by_cases hlt : i < im.identity
  · rw [ite_eq_left hlt] at hstep
    dsimp only [lift] at hstep; rw [Std.bind_ok] at hstep
    obtain ⟨d1, hd1, hstep⟩ := bind_eq_ok hstep
    rw [Std.bind_ok] at hstep
    have hd1_ok : ∀ x ∈ d1.val, x.val < bound := by
      intro x hx
      rw [vec_push_ok_spec hd1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hd x hx
      · have hmod : (UScalar.cast .U32 i).val ≤ i.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_le _ _
        have hi_lt : i.val < im.identity.val := hlt
        omega
    exact ih d1 (Std.Usize.wrapping_add i 1#usize) dense' hd1_ok hstep
  · rw [ite_eq_right hlt] at hstep
    have heq := Result.ok_injective hstep; subst heq; exact hd

private theorem indexMap_materialize_identity_bounded_sc
    {im im' : Kernel.parse.IndexMap} {bound : Nat}
    (him : SessionIndexMapValuesBounded im bound)
    (h : Kernel.parse.IndexMap.materialize_identity im = .ok im') :
    SessionIndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.materialize_identity at h
  by_cases h0 : im.identity = 0#usize
  · rw [ite_eq_left h0] at h
    have heq := Result.ok_injective h; subst heq; exact him
  · rw [ite_eq_right h0] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; subst heq
    have hd1_ok : ∀ x ∈ d1.val, x.val < bound :=
      indexMap_materialize_loop_bounded_sc him.1 _ _ _
        (fun x hx => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hx) hd1
    have hd2_val : d2.val = d1.val ++ im.dense.val := by
      unfold alloc.vec.Vec.extend_from_slice at hd2
      split at hd2
      · obtain ⟨s', hs', hd2⟩ := bind_eq_ok hd2
        obtain ⟨s'', hs'', p⟩ := spec_eq_ok_sc (List.clone_spec (l := im.dense.deref.val)
          (clone := core.clone.CloneU32.clone) (fun _ _ => rfl))
        rw [hs'] at hs''; cases Result.ok_injective hs''; cases Result.ok_injective hd2
        have hdd : im.dense.deref.val = im.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
        simp [alloc.vec.Vec.from_val, p.1, hdd]
      · simp at hd2
    refine ⟨Nat.zero_le _, ?_, him.2.2⟩
    intro x hx
    rw [hd2_val] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hd1_ok x h1
    · exact him.2.1 x h2

private theorem indexMap_push_fresh_bounded_sc (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {v : Std.U32} {bound : Nat}
    (him : SessionIndexMapValuesBounded im bound)
    (hv : v.val < bound) (hb64 : bound < 2 ^ 64)
    (h : Kernel.parse.IndexMap.push_fresh im v = .ok im') :
    SessionIndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.push_fresh at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    by_cases heq : UScalar.cast .Usize v = im.identity
    · rw [ite_eq_left heq] at h
      rw [Std.bind_ok] at h
      have him' := Result.ok_injective h; subst him'
      have hid_eq : im.identity.val = v.val := by
        rw [← heq, u32_cast_usize_val_sc w64 v]
      have h1 : (1#usize : Std.Usize).val = 1 := rfl
      have hadd := usize_wrapping_add_val_sc w64 im.identity 1#usize (by omega)
      exact ⟨by change (Std.Usize.wrapping_add im.identity 1#usize).val ≤ bound; omega, him.2.1, him.2.2⟩
    · rw [ite_eq_right heq] at h
      obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
      have him' := Result.ok_injective h; subst him'
      refine ⟨him.1, ?_, him.2.2⟩
      intro x hx
      rw [vec_push_ok_spec hd1] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact him.2.1 x hx
      · exact hv
  | false =>
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have him' := Result.ok_injective h; subst him'
    refine ⟨him.1, ?_, him.2.2⟩
    intro x hx
    rw [vec_push_ok_spec hd1] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact him.2.1 x hx
    · exact hv

private theorem indexMap_insert_bounded_sc (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {idx : Kernel.ingest.Index} {v : Std.U32} {bound : Nat}
    (him : SessionIndexMapValuesBounded im bound)
    (hv : v.val < bound) (hb64 : bound < 2 ^ 64)
    (hins : Kernel.parse.IndexMap.insert im idx v = .ok im') :
    SessionIndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.insert at hins
  obtain ⟨s, hs, hins⟩ := bind_eq_ok hins
  cases s with
  | inr res =>
    have heq := Result.ok_injective hins; subst heq
    cases idx with
    | Big _ => cases Result.ok_injective hs
    | Small n =>
      obtain ⟨r, _, hs⟩ := bind_eq_ok hs
      cases r with
      | Err _ => cases Result.ok_injective hs
      | Ok n1 =>
        obtain ⟨len, _, hs⟩ := bind_eq_ok hs
        by_cases hlt : n1 < len
        · rw [ite_eq_left hlt] at hs
          obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          cases s1 with
          | inr res1 =>
            have h := Sum.inr.inj (Result.ok_injective hs); subst h
            by_cases hlt2 : n1 < im.identity
            · rw [ite_eq_left hlt2] at hs1
              dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
              by_cases heqv : UScalar.cast .Usize v = n1
              · rw [ite_eq_left heqv] at hs1
                have h := Sum.inr.inj (Result.ok_injective hs1); subst h; exact him
              · rw [ite_eq_right heqv] at hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                cases Result.ok_injective hs1
            · rw [ite_eq_right hlt2] at hs1
              cases Result.ok_injective hs1
          | inl self1 =>
            have hself1 : SessionIndexMapValuesBounded self1 bound := by
              by_cases hlt2 : n1 < im.identity
              · rw [ite_eq_left hlt2] at hs1
                dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
                by_cases heqv : UScalar.cast .Usize v = n1
                · rw [ite_eq_left heqv] at hs1; cases Result.ok_injective hs1
                · rw [ite_eq_right heqv] at hs1
                  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                  have h := Sum.inl.inj (Result.ok_injective hs1); subst h
                  exact indexMap_materialize_identity_bounded_sc him hs2
              · rw [ite_eq_right hlt2] at hs1
                have h := Sum.inl.inj (Result.ok_injective hs1); subst h; exact him
            dsimp only [lift] at hs; rw [Std.bind_ok] at hs
            cases hundo : self1.undo with
            | none =>
              rw [hundo] at hs
              obtain ⟨⟨_, back⟩, hmut, hs⟩ := bind_eq_ok hs
              have h := Sum.inr.inj (Result.ok_injective hs); subst h
              have hset := vec_index_mut_set_sc hmut v
              refine ⟨hself1.1, fun x hx => ?_, hself1.2.2⟩
              rw [hset] at hx
              rcases mem_of_mem_set_sc hx with rfl | hmem
              · exact hv
              · exact hself1.2.1 x hmem
            | some undo =>
              rw [hundo] at hs
              simp only at hs
              by_cases hud : n1 < undo.dense
              · rw [ite_eq_left hud] at hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨⟨_, back⟩, hmut, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                have hset := vec_index_mut_set_sc hmut v
                refine ⟨hself1.1, fun x hx => ?_, hself1.2.2⟩
                rw [hset] at hx
                rcases mem_of_mem_set_sc hx with rfl | hmem
                · exact hv
                · exact hself1.2.1 x hmem
              · rw [ite_eq_right hud] at hs
                obtain ⟨⟨_, back⟩, hmut, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                have hset := vec_index_mut_set_sc hmut v
                refine ⟨hself1.1, fun x hx => ?_, hself1.2.2⟩
                rw [hset] at hx
                rcases mem_of_mem_set_sc hx with rfl | hmem
                · exact hv
                · exact hself1.2.1 x hmem
        · rw [ite_eq_right hlt] at hs
          by_cases heql : n1 = len
          · rw [ite_eq_left heql] at hs
            split at hs <;> [skip; cases Result.ok_injective hs]
            obtain ⟨⟨old, hm1⟩, hrem, hs⟩ := bind_eq_ok hs
            have hsp1 : ∀ p ∈ hm1.contents.entries, p.2.val < bound :=
              fun p hp => him.2.2 p (hashMap_remove_mem_sc hrem hp)
            cases hundo : im.undo with
            | none =>
              rw [hundo] at hs
              obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
              have h := Sum.inr.inj (Result.ok_injective hs); subst h
              exact indexMap_push_fresh_bounded_sc w64
                (im := { identity := im.identity, dense := im.dense, sparse := hm1, undo := none })
                ⟨him.1, him.2.1, hsp1⟩ hv hb64 hpf
            | some undo =>
              rw [hundo] at hs
              cases old with
              | some _ =>
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                exact indexMap_push_fresh_bounded_sc w64
                  (im := { identity := im.identity, dense := im.dense, sparse := hm1, undo := _ })
                  ⟨him.1, him.2.1, hsp1⟩ hv hb64 hpf
              | none =>
                obtain ⟨im2, hpf, hs⟩ := bind_eq_ok hs
                have h := Sum.inr.inj (Result.ok_injective hs); subst h
                exact indexMap_push_fresh_bounded_sc w64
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
      rcases hashMap_insert_mem_sc hhi hp with hval | hmem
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

/-- Normal-return initialization specification for `Kernel.env.Environment.new`: both `names` and
`name_keys` are well-formed arenas of length `1`, `decls` is empty, `name_intern` is bounded by
`1`, `compact_name_intern = none`, and `written = none`. -/
theorem env_new_session_wf (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} (hnew : Kernel.env.Environment.new = .ok e) :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys ∧
    sessionArenaLen e.names = 1 ∧
    sessionArenaLen e.name_keys = 1 ∧
    SessionMapValuesBounded e.name_intern 1 ∧
    e.compact_name_intern = none ∧
    e.written = none ∧
    e.decls.deref.local.contents.entries = [] ∧
    e.decls.deref.flat = none ∧
    e.names.base.deref.len = 0#usize ∧
    e.names.base.deref.flat = none ∧
    e.names.base.deref.values.val = [] ∧
    e.names.private = false ∧
    e.names.leases = 0#usize ∧
    e.name_keys.base.deref.len = 0#usize ∧
    e.name_keys.base.deref.flat = none ∧
    e.name_keys.base.deref.values.val = [] ∧
    e.name_keys.tail.val = [.Root] ∧
    e.name_keys.private = false ∧
    e.name_keys.leases = 0#usize ∧
    e.last_label = 1#u64 := by
  unfold Kernel.env.Environment.new at hnew
  obtain ⟨e0, he0, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a0, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a1, ha1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a2, ha2, hnew⟩ := bind_eq_ok hnew
  obtain ⟨m, hm, hnew⟩ := bind_eq_ok hnew
  obtain ⟨⟨m1, back⟩, hmut, hnew⟩ := bind_eq_ok hnew
  obtain ⟨a3, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨m2, _, hnew⟩ := bind_eq_ok hnew
  have heq := Result.ok_injective hnew
  subst heq
  unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨d0, hd0, he0⟩ := bind_eq_ok he0
  obtain ⟨ar0, har0, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨nk0, hnk0, he0⟩ := bind_eq_ok he0
  obtain ⟨ni0, hni0, he0⟩ := bind_eq_ok he0
  obtain ⟨cni0, hcni0, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨_, _, he0⟩ := bind_eq_ok he0
  obtain ⟨w0, hw0, he0⟩ := bind_eq_ok he0
  have he0' := Result.ok_injective he0; subst he0'
  obtain ⟨har0_wf, har0_len, har0_fl, har0_vals, har0_blen, har0_tail, har0_priv, har0_le⟩ :=
    arena_default_wf_sc Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord har0
  obtain ⟨hnk0_wf, hnk0_len, hnk0_fl, hnk0_vals, hnk0_blen, hnk0_tail, hnk0_priv, hnk0_le⟩ :=
    arena_default_wf_sc Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord hnk0
  obtain ⟨ha1_wf, ha1_len, ha1_base, _, ha1_priv, ha1_le⟩ :=
    arena_push_wf_sc w64 har0_wf (by rw [har0_len]; decide) ha1
  obtain ⟨ha2_wf, ha2_len, ha2_base, ha2_tail, ha2_priv, ha2_le⟩ :=
    arena_push_wf_sc w64 hnk0_wf (by rw [hnk0_len]; decide) ha2
  have hcni0' : cni0 = none := by
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hcni0
    exact (Result.ok_injective hcni0).symm
  have hw0' : w0 = none := by
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hw0
    exact (Result.ok_injective hw0).symm
  have hd0_props : d0.deref.local.contents.entries = [] ∧ d0.deref.flat = none := by
    unfold alloc.sync.Arc.default Kernel.storage.Map.Insts.CoreDefaultDefault
      Kernel.storage.Map.Insts.CoreDefaultDefault.default at hd0
    obtain ⟨dm, hdm, hd0⟩ := bind_eq_ok hd0
    obtain ⟨_, _, hd0⟩ := bind_eq_ok hd0
    have hd0' := Result.ok_injective hd0; subst hd0'
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdm
    obtain ⟨_, _, hdm⟩ := bind_eq_ok hdm
    have hdm' := Result.ok_injective hdm; subst hdm'
    exact ⟨rfl, rfl⟩
  have hni_wf : SessionMapValuesBounded ni0 1 := map_default_bounded_sc hni0
  have hm_wf : SessionMapValuesBounded m 1 := map_insert_bounded_sc hni_wf (by decide) hm
  have hmut_eq :
      (back m2).names = a1 ∧ (back m2).name_keys = a2 ∧ (back m2).name_intern = m ∧
      (back m2).compact_name_intern = cni0 ∧ (back m2).written = w0 ∧ (back m2).decls = d0 ∧
      (back m2).last_label = 1#u64 := by
    unfold Kernel.env.Environment.name_map_mut at hmut
    obtain ⟨⟨_, i1⟩, hflab, hmut⟩ := bind_eq_ok hmut
    obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
    have := Result.ok_injective hmut; cases this
    have hi1 : i1 = 1#u64 := by
      unfold Kernel.env.fresh_label at hflab
      have h0 : core.default.DefaultU64.default = 0#u64 := by apply UScalar.eq_of_val_eq; rfl
      have hadd : Std.U64.checked_add 0#u64 1#u64 = some 1#u64 := by
        have hspec := U64.checked_add_bv_spec 0#u64 1#u64
        cases hc : Std.U64.checked_add 0#u64 1#u64 with
        | none =>
          rw [hc] at hspec
          have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
          have h0v : (0#u64 : Std.U64).val = 0 := rfl
          have h1v : (1#u64 : Std.U64).val = 1 := rfl
          omega
        | some z =>
          rw [hc] at hspec; congr 1; apply UScalar.eq_of_val_eq; exact hspec.2.1
      dsimp only [lift] at hflab
      rw [h0, hadd, Std.bind_ok] at hflab
      unfold core.option.Option.expect at hflab
      simp only [Result.ofOption, Std.bind_ok] at hflab
      have := Result.ok_injective hflab; cases this; rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hi1⟩
  rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2.1, hmut_eq.2.2.2.2.1,
    hmut_eq.2.2.2.2.2.1, hmut_eq.2.2.2.2.2.2, hcni0', hw0']
  refine ⟨ha1_wf, ha2_wf, by rw [ha1_len, har0_len], by rw [ha2_len, hnk0_len], hm_wf, rfl, rfl,
    hd0_props.1, hd0_props.2, by rw [ha1_base]; exact har0_blen, by rw [ha1_base]; exact har0_fl,
    by rw [ha1_base]; exact har0_vals, by rw [ha1_priv]; exact har0_priv,
    by rw [ha1_le]; exact har0_le, by rw [ha2_base]; exact hnk0_blen,
    by rw [ha2_base]; exact hnk0_fl, by rw [ha2_base]; exact hnk0_vals,
    by rw [ha2_tail, hnk0_tail]; rfl, by rw [ha2_priv]; exact hnk0_priv,
    by rw [ha2_le]; exact hnk0_le, rfl⟩

/-- Fresh `Kernel.parse.Input.new` satisfies `SessionCoreWF` with `sessionArenaLen = 1`,
`clique = none`, `compact_name_intern = none`, `written = none`, `transaction = none`,
`transaction_failed = false`, and `root = false`. -/
theorem parse_input_new_session_wf (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok self) :
    SessionCoreWF self ∧
    sessionArenaLen self.env.names = 1 ∧
    self.clique = none ∧
    self.root = false ∧
    self.env.compact_name_intern = none ∧
    self.env.written = none ∧
    self.transaction = none ∧
    self.transaction_failed = false ∧
    self.env.decls.deref.local.contents.entries = [] ∧
    self.env.decls.deref.flat = none ∧
    self.env.names.base.deref.len = 0#usize ∧
    self.env.names.base.deref.flat = none ∧
    self.env.names.base.deref.values.val = [] ∧
    self.env.names.private = false ∧
    self.env.names.leases = 0#usize ∧
    self.env.name_keys.base.deref.len = 0#usize ∧
    self.env.name_keys.base.deref.flat = none ∧
    self.env.name_keys.base.deref.values.val = [] ∧
    self.env.name_keys.tail.val = [.Root] ∧
    self.env.name_keys.private = false ∧
    self.env.name_keys.leases = 0#usize ∧
    self.env.last_label = 1#u64 := by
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
  have heq := Result.ok_injective hnew; subst heq
  obtain ⟨hnames_wf, hkeys_wf, hlen1, hklen1, hni_wf, hcni, hwr,
    hd_ent, hd_fl, hn_bl, hn_fl, hn_vl, hn_pr, hn_le,
    hk_bl, hk_fl, hk_vl, hk_tl, hk_pr, hk_le, hll⟩ := env_new_session_wf w64 he
  have him_wf : SessionIndexMapValuesBounded im 1 := by
    unfold Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at him
    obtain ⟨im0, him0, him⟩ := bind_eq_ok him
    obtain ⟨iter0, hiter0, him⟩ := bind_eq_ok him
    unfold Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default at him0
    obtain ⟨v0, hv0, him0⟩ := bind_eq_ok him0
    obtain ⟨hm0, hhm0, him0⟩ := bind_eq_ok him0
    obtain ⟨o0, _, him0⟩ := bind_eq_ok him0
    have him0' := Result.ok_injective him0; subst him0'
    have hv0' : v0.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv0
      have := Result.ok_injective hv0; subst this; rfl
    have hhm0' : hm0.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm0
      obtain ⟨_, _, hhm0⟩ := bind_eq_ok hhm0
      have := Result.ok_injective hhm0; subst this; rfl
    have him0_wf : SessionIndexMapValuesBounded
        { identity := core.default.DefaultUsize.default, dense := v0, sparse := hm0, undo := o0 } 1 :=
      ⟨by simp [core.default.DefaultUsize.default]; decide,
       (fun x hx => by rw [hv0'] at hx; cases hx),
       (fun p hp => by rw [hhm0'] at hp; cases hp)⟩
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
    have him' := Result.ok_injective him; subst him'
    exact indexMap_insert_bounded_sc w64 him0_wf (by decide) (by decide) hins1
  have hmv_wf : SessionMapValuesBounded mv.local 1 := by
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
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    have hmv' := Result.ok_injective hmv; subst hmv'
    exact map_default_bounded_sc hm7
  refine ⟨⟨hnames_wf, hkeys_wf, by rw [hklen1, hlen1], by rw [hlen1]; exact Nat.zero_lt_one,
    trivial, by rw [hlen1]; exact him_wf, by rw [hlen1]; exact hmv_wf,
    by rw [hlen1]; exact hni_wf, by rw [hcni]; trivial⟩,
    hlen1, rfl, rfl, hcni, hwr, rfl, rfl, hd_ent, hd_fl,
    hn_bl, hn_fl, hn_vl, hn_pr, hn_le, hk_bl, hk_fl, hk_vl, hk_tl, hk_pr, hk_le, hll⟩

/-- Fresh `Kernel.parse.Input.new_root` satisfies `SessionCoreWF` with `clique = none`,
`root = true`, `compact_name_intern = none`, `written = none`, and `transaction_failed = false`. -/
theorem parse_input_new_root_session_wf (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input} (hnew : Kernel.parse.Input.new_root threads = .ok self) :
    SessionCoreWF self ∧
    sessionArenaLen self.env.names = 1 ∧
    self.clique = none ∧
    self.root = true ∧
    self.env.compact_name_intern = none ∧
    self.env.written = none ∧
    self.transaction = none ∧
    self.transaction_failed = false := by
  unfold Kernel.parse.Input.new_root Kernel.parse.Input.into_root at hnew
  obtain ⟨i, hi, hnew⟩ := bind_eq_ok hnew
  have heq := Result.ok_injective hnew; subst heq
  obtain ⟨hwf, hlen, hcl, _, hcni, hwr, htx, htf, _⟩ := parse_input_new_session_wf w64 hi
  exact ⟨hwf, hlen, hcl, rfl, hcni, hwr, htx, htf⟩

/-- Normal-return preservation for `Kernel.env.Environment.enable_compact_name_intern` (the unsized
one-shot CLI compact-interning entry): preserves `names`, `name_keys`, `written`, `name_intern`
bounds, and `OptionCompactNameInternWF`; when invoked on a fresh environment (`sessionArenaLen names = 1`,
empty `decls`, `compact_name_intern = none`), activates `compact_name_intern = some cni` with
`CompactNameInternSlotWF cni` and `CompactNameInternValueBounded cni 1`. -/
theorem env_enable_compact_name_intern_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {names_est : Std.Usize}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hni : SessionMapValuesBounded e.name_intern (sessionArenaLen e.names))
    (hcni : OptionCompactNameInternWF e.compact_name_intern (sessionArenaLen e.names))
    (h : Kernel.env.Environment.enable_compact_name_intern e names_est = .ok e') :
    e'.names = e.names ∧
    e'.name_keys = e.name_keys ∧
    e'.written = e.written ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names) ∧
    (sessionArenaLen e.names = 1 →
      e.decls.deref.local.contents.entries = [] → e.decls.deref.flat = none →
      e.compact_name_intern = none →
      ∃ cni, e'.compact_name_intern = some cni ∧
        CompactNameInternSlotWF cni ∧ CompactNameInternValueBounded cni 1) := by
  unfold Kernel.env.Environment.enable_compact_name_intern at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi_val := arena_len_eq_ok_sc w64 hnames.1 hi
  by_cases hi1 : i = 1#usize
  · rw [ite_eq_left hi1] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨i1, hi1_len, h⟩ := bind_eq_ok h
    by_cases hdecls0 : i1 = 0#usize
    · rw [ite_eq_left hdecls0] at h
      cases hc : e.compact_name_intern with
      | some c0 =>
        rw [hc] at h
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
        have heq := Result.ok_injective h; subst heq
        exact ⟨rfl, rfl, rfl, hni, hcni, fun _ _ _ hnone => by cases hnone⟩
      | none =>
        rw [hc] at h
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
        obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
        obtain ⟨cni, hcni_ok, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; subst heq
        have ⟨hslot, hval⟩ := compact_name_intern_with_capacity_wf w64 hcni_ok
        have hlen1 : sessionArenaLen e.names = 1 := by
          rw [← hi_val, hi1]; rfl
        refine ⟨rfl, rfl, rfl, map_default_bounded_sc hm1, ?_, fun _ _ _ _ => ⟨cni, rfl, hslot, hval⟩⟩
        change CompactNameInternSlotWF cni ∧ CompactNameInternValueBounded cni (sessionArenaLen e.names)
        rw [hlen1]; exact ⟨hslot, hval⟩
    · rw [ite_eq_right hdecls0] at h
      have heq := Result.ok_injective h; subst heq
      refine ⟨rfl, rfl, rfl, hni, hcni, fun _ hloc hfl _ => ?_⟩
      exfalso; apply hdecls0
      unfold Kernel.storage.Map.impl.len at hi1_len
      rw [hfl] at hi1_len
      simp only [std.collections.hash.map.HashMap.len, hloc, List.length_nil] at hi1_len
      have := Result.ok_injective hi1_len; subst this; rfl
  · rw [ite_eq_right hi1] at h
    have heq := Result.ok_injective h; subst heq
    refine ⟨rfl, rfl, rfl, hni, hcni, fun hlen1 _ _ _ => ?_⟩
    exfalso; apply hi1
    exact UScalar.eq_of_val_eq (by rw [hi_val, hlen1]; rfl)

/-- Normal-return preservation for `Kernel.env.Environment.reserve_for_export` (the sized one-shot
CLI entry when `track_all_displays = false`, and the non-compact sized entry when `true`):
preserves `names`, `name_keys`, `written`, `name_intern` bounds, and `OptionCompactNameInternWF`;
when invoked on a fresh environment with `track_all_displays = false`, activates
`compact_name_intern = some cni` with `CompactNameInternSlotWF cni` and
`CompactNameInternValueBounded cni 1`. -/
theorem env_reserve_for_export_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {nodes : Std.Usize} {track_all_displays : Bool}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hni : SessionMapValuesBounded e.name_intern (sessionArenaLen e.names))
    (hcni : OptionCompactNameInternWF e.compact_name_intern (sessionArenaLen e.names))
    (h : Kernel.env.Environment.reserve_for_export e nodes track_all_displays = .ok e') :
    e'.names = e.names ∧
    e'.name_keys = e.name_keys ∧
    e'.written = e.written ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names) ∧
    (track_all_displays = false →
      sessionArenaLen e.names = 1 →
      e.decls.deref.local.contents.entries = [] → e.decls.deref.flat = none →
      e.compact_name_intern = none →
      ∃ cni, e'.compact_name_intern = some cni ∧
        CompactNameInternSlotWF cni ∧ CompactNameInternValueBounded cni 1) := by
  unfold Kernel.env.Environment.reserve_for_export at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi_val := arena_len_eq_ok_sc w64 hnames.1 hi
  by_cases hgt : i > 1#usize
  · rw [ite_eq_left hgt] at h
    have heq := Result.ok_injective h; subst heq
    refine ⟨rfl, rfl, rfl, hni, hcni, fun _ hlen1 _ _ _ => ?_⟩
    exfalso
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    have : (1#usize : Std.Usize).val < i.val := hgt
    omega
  · rw [ite_eq_right hgt] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨i1, hi1_len, h⟩ := bind_eq_ok h
    by_cases hdgt : i1 > 0#usize
    · rw [ite_eq_left hdgt] at h
      have heq := Result.ok_injective h; subst heq
      refine ⟨rfl, rfl, rfl, hni, hcni, fun _ _ hloc hfl _ => ?_⟩
      exfalso
      unfold Kernel.storage.Map.impl.len at hi1_len
      rw [hfl] at hi1_len
      simp only [std.collections.hash.map.HashMap.len, hloc, List.length_nil] at hi1_len
      have hi1_0 := Result.ok_injective hi1_len; subst hi1_0
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have : (0#usize : Std.Usize).val < (0#usize : Std.Usize).val := hdgt
      omega
    · rw [ite_eq_right hdgt] at h
      obtain ⟨i2, _, h⟩ := bind_eq_ok h
      rw [Std.bind_ok] at h
      obtain ⟨i3, _, h⟩ := bind_eq_ok h
      rw [Std.bind_ok] at h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      have ha_eq := arena_reserve_eq ha; subst ha_eq
      have ha1_eq := arena_reserve_eq ha1; subst ha1_eq
      cases track_all_displays with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
        have hm1_eq := storage_map_reserve_eq_sc hm1; subst hm1_eq
        obtain ⟨⟨m2, nm_back⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
        obtain ⟨⟨m4, dm_back⟩, hdm, h⟩ := bind_eq_ok h
        obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; subst heq
        have hnm_eq :
            (nm_back m3).names = e.names ∧ (nm_back m3).name_keys = e.name_keys ∧
            (nm_back m3).name_intern = e.name_intern ∧
            (nm_back m3).compact_name_intern = e.compact_name_intern ∧
            (nm_back m3).written = e.written := by
          unfold Kernel.env.Environment.name_map_mut at hnm
          obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
          obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
          have := Result.ok_injective hnm; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hdm_eq :
            (dm_back m5).names = (nm_back m3).names ∧
            (dm_back m5).name_keys = (nm_back m3).name_keys ∧
            (dm_back m5).name_intern = (nm_back m3).name_intern ∧
            (dm_back m5).compact_name_intern = (nm_back m3).compact_name_intern ∧
            (dm_back m5).written = (nm_back m3).written := by
          unfold Kernel.env.Environment.decls_mut at hdm
          obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
          obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
          have := Result.ok_injective hdm; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [hdm_eq.1, hdm_eq.2.1, hdm_eq.2.2.1, hdm_eq.2.2.2.1, hdm_eq.2.2.2.2,
          hnm_eq.1, hnm_eq.2.1, hnm_eq.2.2.1, hnm_eq.2.2.2.1, hnm_eq.2.2.2.2]
        exact ⟨rfl, rfl, rfl, hni, hcni, fun hfalse => by cases hfalse⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨self1, hself1, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, dm_back⟩, hdm, h⟩ := bind_eq_ok h
        obtain ⟨m2, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; subst heq
        have hdm_eq :
            (dm_back m2).names = self1.names ∧
            (dm_back m2).name_keys = self1.name_keys ∧
            (dm_back m2).name_intern = self1.name_intern ∧
            (dm_back m2).compact_name_intern = self1.compact_name_intern ∧
            (dm_back m2).written = self1.written := by
          unfold Kernel.env.Environment.decls_mut at hdm
          obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
          obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
          have := Result.ok_injective hdm; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hn1, hk1, hw1, hni1, hcni1, hact⟩ :=
          env_enable_compact_name_intern_wf w64 hnames hni hcni hself1
        rw [hdm_eq.1, hdm_eq.2.1, hdm_eq.2.2.1, hdm_eq.2.2.2.1, hdm_eq.2.2.2.2]
        exact ⟨hn1, hk1, hw1, hni1, hcni1, fun _ hlen1 hloc hfl hnone => hact hlen1 hloc hfl hnone⟩

/-- Lift of the unsized one-shot CLI compact-interning initialization step from
`Kernel.parse.Input.begin_read` (`size = none`, `drop_ingest = true`, `self.transaction = none`)
to `SessionCoreWF`. -/
theorem parse_input_cli_init_unsized_wf (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {e' : Kernel.env.Environment} {names_est : Std.Usize}
    (hwf : SessionCoreWF self)
    (h : Kernel.env.Environment.enable_compact_name_intern self.env names_est = .ok e') :
    SessionCoreWF { self with env := e' } ∧
    sessionArenaLen e'.names = sessionArenaLen self.env.names ∧
    e'.written = self.env.written := by
  obtain ⟨hn, hk, heq, hpos, hcl, him, hv, hni, hcni⟩ := hwf
  obtain ⟨hn', hk', hw', hni', hcni', _⟩ :=
    env_enable_compact_name_intern_wf w64 hn hni hcni h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hn'], hw'⟩
  · simpa [hn'] using hn
  · simpa [hk'] using hk
  · simp [hn', hk', heq]
  · simpa [hn'] using hpos
  · exact sessionCliqueBoundsInv_mono hcl rfl (by simp [hn'])
  · simpa [hn'] using him
  · simpa [hn'] using hv
  · exact hni'
  · exact hcni'

/-- Lift of the sized one-shot CLI initialization step from `Kernel.parse.Input.begin_read`
(`size = some _`: `term.Terms.reserve` followed by `env.Environment.reserve_for_export`) to
`SessionCoreWF`. -/
theorem parse_input_cli_init_sized_wf (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {t' : Kernel.term.Terms} {e' : Kernel.env.Environment}
    {nodes : Std.Usize} {track_all_displays : Bool}
    (hwf : SessionCoreWF self)
    (_ht : Kernel.term.Terms.reserve self.t nodes = .ok t')
    (he : Kernel.env.Environment.reserve_for_export self.env nodes track_all_displays = .ok e') :
    SessionCoreWF { self with t := t', env := e' } ∧
    sessionArenaLen e'.names = sessionArenaLen self.env.names ∧
    e'.written = self.env.written := by
  obtain ⟨hn, hk, heq, hpos, hcl, him, hv, hni, hcni⟩ := hwf
  obtain ⟨hn', hk', hw', hni', hcni', _⟩ :=
    env_reserve_for_export_wf w64 hn hni hcni he
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hn'], hw'⟩
  · simpa [hn'] using hn
  · simpa [hk'] using hk
  · simp [hn', hk', heq]
  · simpa [hn'] using hpos
  · exact sessionCliqueBoundsInv_mono hcl rfl (by simp [hn'])
  · simpa [hn'] using him
  · simpa [hn'] using hv
  · exact hni'
  · exact hcni'

/-- Normal-return preservation for `Kernel.env.Environment.drop_intern_for_checking`: preserves
`names`, `name_keys`, `written`, and clears both `name_intern` and `compact_name_intern := none`. -/
theorem env_drop_intern_for_checking_wf
    {e e' : Kernel.env.Environment}
    (h : Kernel.env.Environment.drop_intern_for_checking e = .ok e') :
    e'.names = e.names ∧
    e'.name_keys = e.name_keys ∧
    e'.written = e.written ∧
    e'.compact_name_intern = none ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) := by
  unfold Kernel.env.Environment.drop_intern_for_checking at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h; subst heq
  exact ⟨rfl, rfl, rfl, rfl, map_default_bounded_sc hm⟩

/-- Normal-return preservation for `Kernel.parse.Input.release_ingest_tables`: preserves
`SessionCoreWF`, leaves `sessionArenaLen`, `clique`, `env.written`, and `transaction_failed`
unchanged, and clears `compact_name_intern := none`. -/
theorem parse_input_release_ingest_tables_session_wf
    {self self' : Kernel.parse.Input}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.release_ingest_tables self = .ok self') :
    SessionCoreWF self' ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = none ∧
    self'.transaction_failed = self.transaction_failed := by
  unfold Kernel.parse.Input.release_ingest_tables at h
  obtain ⟨im, him, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨e', he', h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h; subst heq
  obtain ⟨hn, hk, heqLen, hpos, hcl, _, hv, _, _⟩ := hwf
  obtain ⟨hn', hk', hw', hcni', hni'⟩ := env_drop_intern_for_checking_wf he'
  have him_wf : SessionIndexMapValuesBounded im (sessionArenaLen e'.names) := by
    unfold Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default at him
    obtain ⟨v0, hv0, him⟩ := bind_eq_ok him
    obtain ⟨hm0, hhm0, him⟩ := bind_eq_ok him
    obtain ⟨_, _, him⟩ := bind_eq_ok him
    have him' := Result.ok_injective him; subst him'
    have hv0' : v0.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv0
      have := Result.ok_injective hv0; subst this; rfl
    have hhm0' : hm0.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm0
      obtain ⟨_, _, hhm0⟩ := bind_eq_ok hhm0
      have := Result.ok_injective hhm0; subst this; rfl
    exact ⟨Nat.zero_le _, (fun x hx => by rw [hv0'] at hx; cases hx),
      (fun p hp => by rw [hhm0'] at hp; cases hp)⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, him_wf, ?_, hni', ?_⟩, by rw [hn'], rfl, hw', hcni', rfl⟩
  · simpa [hn'] using hn
  · simpa [hk'] using hk
  · simp [hn', hk', heqLen]
  · simpa [hn'] using hpos
  · exact sessionCliqueBoundsInv_mono hcl rfl (by simp [hn'])
  · simpa [hn'] using hv
  · simp [hcni', OptionCompactNameInternWF]

/-! ## Section 3: Compact-Aware Name Interning and Commit-Layer Primitives -/

private theorem env_record_new_name_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {n n' : Std.U32} {key : Kernel.env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hlt : sessionArenaLen env.names + 1 < 2 ^ 64)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names + 1))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names + 1))
    (hrec : Kernel.env.Environment.record_new_name env n key display track = .ok (n', env')) :
    n' = n ∧
    sessionArenaLen env'.names = sessionArenaLen env.names + 1 ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.record_new_name at hrec
  obtain ⟨a, ha, hrec⟩ := bind_eq_ok hrec
  obtain ⟨ha_wf, ha_len, _, _, _, _⟩ := arena_push_wf_sc w64 hkeys (by rw [heqLen]; exact hlt) ha
  obtain ⟨s, hs, hrec⟩ := bind_eq_ok hrec
  cases s with
  | inr res =>
    have heq := Result.ok_injective hrec; subst heq
    by_cases ht : track = true
    · rw [ite_eq_left ht] at hs; cases Result.ok_injective hs
    · rw [ite_eq_right ht] at hs
      dsimp only [lift] at hs; rw [Std.bind_ok] at hs
      obtain ⟨b, _, hs⟩ := bind_eq_ok hs
      cases b with
      | true => cases Result.ok_injective hs
      | false =>
        obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs
        have hres := Sum.inr.inj (Result.ok_injective hs); cases hres
        obtain ⟨ha1_wf, ha1_len, _, _, _, _⟩ := arena_push_wf_sc w64 hnames hlt ha1
        exact ⟨rfl, ha1_len, by rw [ha_len, heqLen, ha1_len], ha1_wf, ha_wf,
          ha1_len ▸ hni, ha1_len ▸ hcni, rfl⟩
  | inl _ =>
    dsimp only [lift] at hrec; rw [Std.bind_ok] at hrec
    obtain ⟨a2, ha2, hrec⟩ := bind_eq_ok hrec
    obtain ⟨ha2_wf, ha2_len, _, _, _, _⟩ := arena_push_wf_sc w64 hnames hlt ha2
    obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
    cases b with
    | true =>
      rw [Std.bind_ok] at hrec
      obtain ⟨b1, _, hrec⟩ := bind_eq_ok hrec
      cases b1 with
      | true =>
        have heq := Result.ok_injective hrec; cases heq
        exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
          ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩
      | false =>
        obtain ⟨⟨m1, back⟩, hmut, hrec⟩ := bind_eq_ok hrec
        obtain ⟨m2, _, hrec⟩ := bind_eq_ok hrec
        have heq := Result.ok_injective hrec; cases heq
        have hmut_eq :
            (back m2).names = a2 ∧ (back m2).name_keys = a ∧
            (back m2).name_intern = env.name_intern ∧
            (back m2).compact_name_intern = env.compact_name_intern ∧
            (back m2).written = env.written := by
          unfold Kernel.env.Environment.name_map_mut at hmut
          obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
          obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
          have := Result.ok_injective hmut; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2.1, hmut_eq.2.2.2.2]
        exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
          ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩
    | false =>
      obtain ⟨⟨o, get_mut_back⟩, _, hrec⟩ := bind_eq_ok hrec
      cases o with
      | none =>
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        obtain ⟨b1, _, hrec⟩ := bind_eq_ok hrec
        cases b1 with
        | true =>
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
            ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩
        | false =>
          obtain ⟨⟨m1, back⟩, hmut, hrec⟩ := bind_eq_ok hrec
          obtain ⟨m2, _, hrec⟩ := bind_eq_ok hrec
          have heq := Result.ok_injective hrec; cases heq
          have hmut_eq :
              (back m2).names = a2 ∧ (back m2).name_keys = a ∧
              (back m2).name_intern = env.name_intern ∧
              (back m2).compact_name_intern = env.compact_name_intern ∧
              (back m2).written = env.written := by
            unfold Kernel.env.Environment.name_map_mut at hmut
            obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
            obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
            have := Result.ok_injective hmut; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          rw [hmut_eq.1, hmut_eq.2.1, hmut_eq.2.2.1, hmut_eq.2.2.2.1, hmut_eq.2.2.2.2]
          exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
            ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩
      | some m1 =>
        obtain ⟨⟨b1, _⟩, _, hrec⟩ := bind_eq_ok hrec
        cases b1 with
        | true =>
          obtain ⟨⟨_, _⟩, _, hrec⟩ := bind_eq_ok hrec
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
            ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩
        | false =>
          have heq := Result.ok_injective hrec; cases heq
          exact ⟨rfl, ha2_len, by rw [ha_len, heqLen, ha2_len], ha2_wf, ha_wf,
            ha2_len ▸ hni, ha2_len ▸ hcni, rfl⟩

private theorem env_intern_name_in_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {key : Kernel.env.NameKey} {buf buf' : String}
    {track : Bool} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (hint : Kernel.env.Environment.intern_name_in env key buf track = .ok (n, env', buf')) :
    n.val < sessionArenaLen env'.names ∧
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.intern_name_in at hint
  obtain ⟨i, hi, hint⟩ := bind_eq_ok hint
  have hi_val := arena_len_eq_ok_sc w64 hnames.1 hi
  obtain ⟨r, hr, hint⟩ := bind_eq_ok hint
  obtain ⟨n0, hn0, hint⟩ := bind_eq_ok hint
  have hn0_val : n0.val = sessionArenaLen env.names ∧ sessionArenaLen env.names < 2 ^ 32 := by
    cases r with
    | Err _ => unfold core.result.Result.expect at hn0; simp at hn0
    | Ok u =>
      unfold core.result.Result.expect at hn0
      have hu := Result.ok_injective hn0; subst hu
      unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
        core.num.tryFromUScalar at hr
      split at hr
      · rename_i hle
        have hu' := core.result.Result.Ok.inj (Result.ok_injective hr)
        subst hu'
        simp only [UScalar.max, UScalarTy.U32_numBits_eq] at hle
        have hcast : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val_sc w64 i (by omega)
        exact ⟨by rw [hcast, hi_val], by omega⟩
      · cases Result.ok_injective hr
  obtain ⟨⟨ent, back⟩, hent, hint⟩ := bind_eq_ok hint
  have hspec := map_entry_spec_sc hni hent
  cases ent with
  | Occupied found =>
    have heq := Result.ok_injective hint; cases heq
    exact ⟨hspec.1, Nat.le_refl _, heqLen, hnames, hkeys, hspec.2, hcni, rfl⟩
  | Vacant ve =>
    obtain ⟨⟨⟨key1, ve1⟩, wkBack⟩, hwk, hint⟩ := bind_eq_ok hint
    obtain ⟨hback_vac, hins_vac⟩ := hspec key1 ve1 wkBack hwk
    obtain ⟨s, hs, hint⟩ := bind_eq_ok hint
    cases s with
    | inr res =>
      have heq := Result.ok_injective hint; subst heq
      cases key1 with
      | Root =>
        have hres := Sum.inr.inj (Result.ok_injective hs); cases hres
        exact ⟨hpos, Nat.le_refl _, heqLen, hnames, hkeys, hback_vac, hcni, rfl⟩
      | Str _ _ =>
        obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
      | Num _ _ =>
        obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
    | inl t =>
      rcases t with ⟨buf1, key2, display⟩
      simp only [lift, Std.bind_ok] at hint
      obtain ⟨_, _, hint⟩ := bind_eq_ok hint
      obtain ⟨ve2, hve2, hint⟩ := bind_eq_ok hint
      obtain ⟨⟨n1, env1⟩, hrec, hint⟩ := bind_eq_ok hint
      have heq := Result.ok_injective hint; cases heq
      have hlt64 : sessionArenaLen env.names + 1 < 2 ^ 64 := by omega
      have hni1 := hins_vac n0 (sessionArenaLen env.names + 1) ve2
        (Nat.le_succ _) (by omega) hve2
      have hcni1 := optionCompactNameInternWF_mono hcni (Nat.le_succ _)
      obtain ⟨hn1_eq, hlen1, heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩ :=
        @env_record_new_name_session_wf w64 { env with name_intern := back (.Vacant (wkBack ve2)) }
          _ _ _ _ _ _ hnames hkeys heqLen hlt64 hni1 hcni1 hrec
      subst hn1_eq
      dsimp only at hlen1
      exact ⟨by rw [hlen1, hn0_val.1]; omega, by rw [hlen1]; exact Nat.le_succ _,
        heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩

private theorem str_name_in_loop_session_wf (w64 : System.Platform.numBits = 64)
    (part : Str)
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern)
    (hback : ∀ c, as_mut_back (some c) = some c) :
    ∀ a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni hval_u32 mask i2 tail res,
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a1 →
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord a3 →
      sessionArenaLen a3 = sessionArenaLen a1 →
      SessionMapValuesBounded m (sessionArenaLen a1) →
      CompactNameInternSlotWF cni →
      CompactNameInternValueBounded cni (sessionArenaLen a1) →
      Kernel.env.Environment.str_name_in_loop part as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre buf track cni hval_u32 mask i2 tail = .ok res →
      res.1.val < sessionArenaLen res.2.1.names ∧
      sessionArenaLen a1 ≤ sessionArenaLen res.2.1.names ∧
      sessionArenaLen res.2.1.name_keys = sessionArenaLen res.2.1.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord res.2.1.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord res.2.1.name_keys ∧
      SessionMapValuesBounded res.2.1.name_intern (sessionArenaLen res.2.1.names) ∧
      OptionCompactNameInternWF res.2.1.compact_name_intern (sessionArenaLen res.2.1.names) ∧
      res.2.1.written = o1 := by
  partial_induct Kernel.env.Environment.str_name_in_loop
  intro _ ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni hval_u32 mask i2 tail res
    hnames hkeys heqLen hni hslot hcval hstep
  dsimp only at hstep
  obtain ⟨⟨sh, np1⟩, hidx_slot, hstep⟩ := bind_eq_ok hstep
  obtain ⟨s, hs, hstep⟩ := bind_eq_ok hstep
  cases s with
  | inr t =>
    rcases t with ⟨a4, a5, a6, a7, m1, o2, ml2, ml3, i3, i4, o3, i5, s1, b, cni1, i6, i7, i8, s2⟩
    by_cases hnp0 : np1 = 0#u32
    · rw [ite_eq_left hnp0] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
    · rw [ite_eq_right hnp0] at hs
      obtain ⟨s1', hs1', hs⟩ := bind_eq_ok hs
      cases s1' with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok] at hs
        have ht := Sum.inr.inj (Result.ok_injective hs); cases ht
        exact ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni
          hval_u32 mask _ tail res hnames hkeys heqLen hni hslot hcval hstep
  | inl ret =>
    have hret := Result.ok_injective hstep; subst hret
    by_cases hnp0 : np1 = 0#u32
    · -- Empty slot: either `insert_raw` (which may `grow`) OR direct slot write via `index_mut`.
      rw [ite_eq_left hnp0] at hs
      obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
      have hi3_val := arena_len_eq_ok_sc w64 hnames.1 hi3
      obtain ⟨r, hr, hs⟩ := bind_eq_ok hs
      obtain ⟨n0, hn0, hs⟩ := bind_eq_ok hs
      have hn0_val : n0.val = sessionArenaLen a1 ∧ sessionArenaLen a1 < 2 ^ 32 := by
        cases r with
        | Err _ => unfold core.result.Result.expect at hn0; simp at hn0
        | Ok u =>
          unfold core.result.Result.expect at hn0
          have hu := Result.ok_injective hn0; subst hu
          unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
            core.num.tryFromUScalar at hr
          split at hr
          · rename_i hle
            have hu' := core.result.Result.Ok.inj (Result.ok_injective hr)
            subst hu'
            simp only [UScalar.max, UScalarTy.U32_numBits_eq] at hle
            have hcast : (UScalar.cast .U32 i3).val = i3.val := usize_cast_u32_val_sc w64 i3 (by omega)
            exact ⟨by rw [hcast, hi3_val], by omega⟩
          · cases Result.ok_injective hr
      obtain ⟨_, hassert, hs⟩ := bind_eq_ok hs
      have hn0_lt_max : n0.val < U32.max := by
        unfold massert at hassert
        by_cases hlt : n0 < core.num.U32.MAX
        · have hmax : (core.num.U32.MAX : Std.U32).val = U32.max := by
            rw [u32_max_eq_sc]; decide
          have : n0.val < (core.num.U32.MAX : Std.U32).val := hlt
          omega
        · rw [ite_eq_right hlt] at hassert; simp at hassert
      dsimp only [lift] at hs
      rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at hs
      obtain ⟨compact, hcomp, hs⟩ := bind_eq_ok hs
      have hcomp_wf : CompactNameInternSlotWF compact ∧
          CompactNameInternValueBounded compact (sessionArenaLen a1 + 1) := by
        split at hcomp
        · exact compact_name_intern_insert_raw_wf w64 hslot hcval (Nat.le_succ _)
            hn0_lt_max (by omega) hcomp
        · rw [Std.bind_ok] at hcomp
          obtain ⟨⟨_, back⟩, hmut, hcomp⟩ := bind_eq_ok hcomp
          obtain ⟨_, _, hcomp⟩ := bind_eq_ok hcomp
          have hce := Result.ok_injective hcomp; subst hce
          have hset := vec_index_mut_set_sc hmut (hval_u32, Std.U32.wrapping_add n0 1#u32)
          refine ⟨⟨by rw [hset, List.length_set]; exact hslot.1, ?_⟩, ?_⟩
          · obtain ⟨k, hk⟩ := hslot.2
            exact ⟨k, by rw [hset, List.length_set]; exact hk⟩
          · intro p hp hne
            rw [hset] at hp
            rcases mem_of_mem_set_sc hp with rfl | hmem
            · have hadd := u32_wrapping_add_one_val n0 hn0_lt_max
              change (Std.U32.wrapping_add n0 1#u32).val - 1 < sessionArenaLen a1 + 1
              rw [hadd]; omega
            · exact Nat.lt_of_lt_of_le (hcval p hmem hne) (Nat.le_succ _)
      obtain ⟨part_arc, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨display, buf1⟩, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨i8, env1⟩, hrec, hs⟩ := bind_eq_ok hs
      have hres := Sum.inl.inj (Result.ok_injective hs); subst hres
      have hcni1 : OptionCompactNameInternWF (as_mut_back (some compact)) (sessionArenaLen a1 + 1) := by
        rw [hback]; exact hcomp_wf
      obtain ⟨hi8_eq, hlen1, heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩ :=
        env_record_new_name_session_wf w64 hnames hkeys heqLen
          (show sessionArenaLen a1 + 1 < 2 ^ 64 by have := hn0_val.2; omega)
          (sessionMapValuesBounded_mono hni (Nat.le_succ _)) hcni1 hrec
      subst hi8_eq
      dsimp only at hlen1
      exact ⟨by rw [hlen1, hn0_val.1]; omega, by rw [hlen1]; exact Nat.le_succ _,
        heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩
    · -- Occupied slot: hit returns `(np1 - 1, env_unchanged, buf)` without modifying `names`/`cni`.
      rw [ite_eq_right hnp0] at hs
      obtain ⟨s1', hs1', hs⟩ := bind_eq_ok hs
      cases s1' with
      | inl _ =>
        dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok] at hs
        cases Result.ok_injective hs
      | inr ret1 =>
        have hres := Sum.inl.inj (Result.ok_injective hs); subst hres
        obtain ⟨hi2_lt, hslot_eq⟩ := vec_index_usize_eq_ok_sc hidx_slot
        have hmem_slot : (sh, np1) ∈ cni.slots.val := hslot_eq ▸ List.getElem_mem hi2_lt
        have hsub := u32_wrapping_sub_one_val np1 hnp0
        have hlt_np : (Std.U32.wrapping_sub np1 1#u32).val < sessionArenaLen a1 := by
          rw [hsub]; exact hcval (sh, np1) hmem_slot hnp0
        by_cases hsh : sh = hval_u32
        · rw [ite_eq_left hsh] at hs1'
          dsimp only [lift] at hs1'; rw [Std.bind_ok, Std.bind_ok] at hs1'
          obtain ⟨k, _, hs1'⟩ := bind_eq_ok hs1'
          obtain ⟨s2', hs2', hs1'⟩ := bind_eq_ok hs1'
          cases s2' with
          | inl _ => cases Result.ok_injective hs1'
          | inr ret2 =>
            have hret2 := Sum.inr.inj (Result.ok_injective hs1'); subst hret2
            cases k with
            | Root => cases Result.ok_injective hs2'
            | Num _ _ => cases Result.ok_injective hs2'
            | Str kpre kstr =>
              obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
              cases s3' with
              | inl _ => cases Result.ok_injective hs2'
              | inr ret3 =>
                have hret3 := Sum.inr.inj (Result.ok_injective hs2'); subst hret3
                by_cases hkp : kpre = pre
                · rw [ite_eq_left hkp] at hs3'
                  rw [Std.bind_ok] at hs3'
                  obtain ⟨b, _, hs3'⟩ := bind_eq_ok hs3'
                  cases b with
                  | false => cases Result.ok_injective hs3'
                  | true =>
                    rw [Std.bind_ok] at hs3'
                    have hret4 := Sum.inr.inj (Result.ok_injective hs3'); subst hret4
                    refine ⟨hlt_np, Nat.le_refl _, heqLen, hnames, hkeys, hni, ?_, rfl⟩
                    rw [hback]; exact ⟨hslot, hcval⟩
                · rw [ite_eq_right hkp] at hs3'; cases Result.ok_injective hs3'
        · rw [ite_eq_right hsh] at hs1'; cases Result.ok_injective hs1'

/-- Normal-return preservation for `Kernel.env.Environment.str_name_in` across BOTH
`compact_name_intern = none` and `compact_name_intern = some cni` (covering probe hit, direct
slot write, and `insert_raw`/`grow`), preserving `sessionArenaLen name_keys = sessionArenaLen names`
and leaving `written` untouched. -/
theorem env_str_name_in_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {pre : Std.U32} {part : Str} {buf buf' : String}
    {track : Bool} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.str_name_in env pre part buf track = .ok (n, env', buf')) :
    n.val < sessionArenaLen env'.names ∧
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.str_name_in at h
  obtain ⟨⟨o, back⟩, ham, h⟩ := bind_eq_ok h
  unfold core.option.Option.as_mut at ham
  cases hc : env.compact_name_intern with
  | none =>
    rw [hc] at ham hcni
    have ham' := Result.ok_injective ham; cases ham'
    dsimp only at h
    obtain ⟨part_arc, _, h⟩ := bind_eq_ok h
    exact @env_intern_name_in_session_wf w64 { env with compact_name_intern := none }
      _ _ _ _ _ _ hnames hkeys heqLen hpos hni (by trivial) h
  | some compact =>
    rw [hc] at ham hcni
    have ham' := Result.ok_injective ham; cases ham'
    dsimp only at h
    obtain ⟨hv, _, h⟩ := bind_eq_ok h
    dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at h
    obtain ⟨tail, _, h⟩ := bind_eq_ok h
    exact str_name_in_loop_session_wf w64 part
      (fun replacement => some (replacement.getD compact)) (fun _ => rfl)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnames hkeys heqLen hni hcni.1 hcni.2 h

/-- Normal-return preservation for `Kernel.env.Environment.str_name` across both compact-on and
compact-off environments. -/
theorem env_str_name_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {pre : Std.U32} {part : Str} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.str_name env pre part = .ok (n, env')) :
    n.val < sessionArenaLen env'.names ∧
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.str_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨n1, e1, b1⟩, h1, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h; cases heq
  exact env_str_name_in_session_wf w64 hnames hkeys heqLen hpos hni hcni h1

private theorem num_name_in_loop_session_wf (w64 : System.Platform.numBits = 64)
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern)
    (hback : ∀ c, as_mut_back (some c) = some c) :
    ∀ a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni hval_u32 mask i2 tail res,
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a1 →
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord a3 →
      sessionArenaLen a3 = sessionArenaLen a1 →
      SessionMapValuesBounded m (sessionArenaLen a1) →
      CompactNameInternSlotWF cni →
      CompactNameInternValueBounded cni (sessionArenaLen a1) →
      Kernel.env.Environment.num_name_in_loop as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre num buf track cni hval_u32 mask i2 tail = .ok res →
      res.1.val < sessionArenaLen res.2.1.names ∧
      sessionArenaLen a1 ≤ sessionArenaLen res.2.1.names ∧
      sessionArenaLen res.2.1.name_keys = sessionArenaLen res.2.1.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord res.2.1.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord res.2.1.name_keys ∧
      SessionMapValuesBounded res.2.1.name_intern (sessionArenaLen res.2.1.names) ∧
      OptionCompactNameInternWF res.2.1.compact_name_intern (sessionArenaLen res.2.1.names) ∧
      res.2.1.written = o1 := by
  partial_induct Kernel.env.Environment.num_name_in_loop
  intro _ ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni hval_u32 mask i2 tail res
    hnames hkeys heqLen hni hslot hcval hstep
  dsimp only at hstep
  obtain ⟨⟨sh, np1⟩, hidx_slot, hstep⟩ := bind_eq_ok hstep
  obtain ⟨s, hs, hstep⟩ := bind_eq_ok hstep
  cases s with
  | inr t =>
    rcases t with ⟨a4, a5, a6, a7, m1, o2, ml2, ml3, i3, i4, o3, i5, bu, s1, b, cni1, i6, i7, i8, s2⟩
    by_cases hnp0 : np1 = 0#u32
    · rw [ite_eq_left hnp0] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
    · rw [ite_eq_right hnp0] at hs
      obtain ⟨s1', hs1', hs⟩ := bind_eq_ok hs
      cases s1' with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok] at hs
        have ht := Sum.inr.inj (Result.ok_injective hs); cases ht
        exact ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni
          hval_u32 mask _ tail res hnames hkeys heqLen hni hslot hcval hstep
  | inl ret =>
    have hret := Result.ok_injective hstep; subst hret
    by_cases hnp0 : np1 = 0#u32
    · rw [ite_eq_left hnp0] at hs
      obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
      have hi3_val := arena_len_eq_ok_sc w64 hnames.1 hi3
      obtain ⟨r, hr, hs⟩ := bind_eq_ok hs
      obtain ⟨n0, hn0, hs⟩ := bind_eq_ok hs
      have hn0_val : n0.val = sessionArenaLen a1 ∧ sessionArenaLen a1 < 2 ^ 32 := by
        cases r with
        | Err _ => unfold core.result.Result.expect at hn0; simp at hn0
        | Ok u =>
          unfold core.result.Result.expect at hn0
          have hu := Result.ok_injective hn0; subst hu
          unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
            core.num.tryFromUScalar at hr
          split at hr
          · rename_i hle
            have hu' := core.result.Result.Ok.inj (Result.ok_injective hr)
            subst hu'
            simp only [UScalar.max, UScalarTy.U32_numBits_eq] at hle
            have hcast : (UScalar.cast .U32 i3).val = i3.val := usize_cast_u32_val_sc w64 i3 (by omega)
            exact ⟨by rw [hcast, hi3_val], by omega⟩
          · cases Result.ok_injective hr
      obtain ⟨_, hassert, hs⟩ := bind_eq_ok hs
      have hn0_lt_max : n0.val < U32.max := by
        unfold massert at hassert
        by_cases hlt : n0 < core.num.U32.MAX
        · have hmax : (core.num.U32.MAX : Std.U32).val = U32.max := by
            rw [u32_max_eq_sc]; decide
          have : n0.val < (core.num.U32.MAX : Std.U32).val := hlt
          omega
        · rw [ite_eq_right hlt] at hassert; simp at hassert
      dsimp only [lift] at hs
      rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at hs
      obtain ⟨compact, hcomp, hs⟩ := bind_eq_ok hs
      have hcomp_wf : CompactNameInternSlotWF compact ∧
          CompactNameInternValueBounded compact (sessionArenaLen a1 + 1) := by
        split at hcomp
        · exact compact_name_intern_insert_raw_wf w64 hslot hcval (Nat.le_succ _)
            hn0_lt_max (by omega) hcomp
        · rw [Std.bind_ok] at hcomp
          obtain ⟨⟨_, back⟩, hmut, hcomp⟩ := bind_eq_ok hcomp
          obtain ⟨_, _, hcomp⟩ := bind_eq_ok hcomp
          have hce := Result.ok_injective hcomp; subst hce
          have hset := vec_index_mut_set_sc hmut (hval_u32, Std.U32.wrapping_add n0 1#u32)
          refine ⟨⟨by rw [hset, List.length_set]; exact hslot.1, ?_⟩, ?_⟩
          · obtain ⟨k, hk⟩ := hslot.2
            exact ⟨k, by rw [hset, List.length_set]; exact hk⟩
          · intro p hp hne
            rw [hset] at hp
            rcases mem_of_mem_set_sc hp with rfl | hmem
            · have hadd := u32_wrapping_add_one_val n0 hn0_lt_max
              change (Std.U32.wrapping_add n0 1#u32).val - 1 < sessionArenaLen a1 + 1
              rw [hadd]; omega
            · exact Nat.lt_of_lt_of_le (hcval p hmem hne) (Nat.le_succ _)
      obtain ⟨⟨display, buf1⟩, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨i8, env1⟩, hrec, hs⟩ := bind_eq_ok hs
      have hres := Sum.inl.inj (Result.ok_injective hs); subst hres
      have hcni1 : OptionCompactNameInternWF (as_mut_back (some compact)) (sessionArenaLen a1 + 1) := by
        rw [hback]; exact hcomp_wf
      obtain ⟨hi8_eq, hlen1, heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩ :=
        env_record_new_name_session_wf w64 hnames hkeys heqLen
          (show sessionArenaLen a1 + 1 < 2 ^ 64 by have := hn0_val.2; omega)
          (sessionMapValuesBounded_mono hni (Nat.le_succ _)) hcni1 hrec
      subst hi8_eq
      dsimp only at hlen1
      exact ⟨by rw [hlen1, hn0_val.1]; omega, by rw [hlen1]; exact Nat.le_succ _,
        heq1, hnames1, hkeys1, hni1', hcni1', hwr1⟩
    · rw [ite_eq_right hnp0] at hs
      obtain ⟨s1', hs1', hs⟩ := bind_eq_ok hs
      cases s1' with
      | inl _ =>
        dsimp only [lift] at hs; rw [Std.bind_ok, Std.bind_ok] at hs
        cases Result.ok_injective hs
      | inr ret1 =>
        have hres := Sum.inl.inj (Result.ok_injective hs); subst hres
        obtain ⟨hi2_lt, hslot_eq⟩ := vec_index_usize_eq_ok_sc hidx_slot
        have hmem_slot : (sh, np1) ∈ cni.slots.val := hslot_eq ▸ List.getElem_mem hi2_lt
        have hsub := u32_wrapping_sub_one_val np1 hnp0
        have hlt_np : (Std.U32.wrapping_sub np1 1#u32).val < sessionArenaLen a1 := by
          rw [hsub]; exact hcval (sh, np1) hmem_slot hnp0
        by_cases hsh : sh = hval_u32
        · rw [ite_eq_left hsh] at hs1'
          dsimp only [lift] at hs1'; rw [Std.bind_ok, Std.bind_ok] at hs1'
          obtain ⟨k, _, hs1'⟩ := bind_eq_ok hs1'
          obtain ⟨s2', hs2', hs1'⟩ := bind_eq_ok hs1'
          cases s2' with
          | inl _ => cases Result.ok_injective hs1'
          | inr ret2 =>
            have hret2 := Sum.inr.inj (Result.ok_injective hs1'); subst hret2
            cases k with
            | Root => cases Result.ok_injective hs2'
            | Str _ _ => cases Result.ok_injective hs2'
            | Num kpre knum =>
              obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
              cases s3' with
              | inl _ => cases Result.ok_injective hs2'
              | inr ret3 =>
                have hret3 := Sum.inr.inj (Result.ok_injective hs2'); subst hret3
                by_cases hkp : kpre = pre
                · rw [ite_eq_left hkp] at hs3'
                  obtain ⟨b, _, hs3'⟩ := bind_eq_ok hs3'
                  cases b with
                  | false => cases Result.ok_injective hs3'
                  | true =>
                    rw [Std.bind_ok] at hs3'
                    have hret4 := Sum.inr.inj (Result.ok_injective hs3'); subst hret4
                    refine ⟨hlt_np, Nat.le_refl _, heqLen, hnames, hkeys, hni, ?_, rfl⟩
                    rw [hback]; exact ⟨hslot, hcval⟩
                · rw [ite_eq_right hkp] at hs3'; cases Result.ok_injective hs3'
        · rw [ite_eq_right hsh] at hs1'; cases Result.ok_injective hs1'

/-- Normal-return preservation for `Kernel.env.Environment.num_name_in` across BOTH
`compact_name_intern = none` and `compact_name_intern = some cni` (probe hit, direct slot write,
and `insert_raw`/`grow`). -/
theorem env_num_name_in_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {pre : Std.U32}
    {num : num_bigint.biguint.BigUint} {buf buf' : String}
    {track : Bool} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.num_name_in env pre num buf track = .ok (n, env', buf')) :
    n.val < sessionArenaLen env'.names ∧
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.num_name_in at h
  obtain ⟨⟨o, back⟩, ham, h⟩ := bind_eq_ok h
  unfold core.option.Option.as_mut at ham
  cases hc : env.compact_name_intern with
  | none =>
    rw [hc] at ham hcni
    have ham' := Result.ok_injective ham; cases ham'
    dsimp only at h
    exact @env_intern_name_in_session_wf w64 { env with compact_name_intern := none }
      _ _ _ _ _ _ hnames hkeys heqLen hpos hni (by trivial) h
  | some compact =>
    rw [hc] at ham hcni
    have ham' := Result.ok_injective ham; cases ham'
    dsimp only at h
    obtain ⟨hv, _, h⟩ := bind_eq_ok h
    dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok, Std.bind_ok] at h
    obtain ⟨tail, _, h⟩ := bind_eq_ok h
    exact num_name_in_loop_session_wf w64
      (fun replacement => some (replacement.getD compact)) (fun _ => rfl)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnames hkeys heqLen hni hcni.1 hcni.2 h

/-- Normal-return preservation for `Kernel.env.Environment.num_name` across both compact-on and
compact-off environments. -/
theorem env_num_name_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {pre : Std.U32}
    {num : num_bigint.biguint.BigUint} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.num_name env pre num = .ok (n, env')) :
    n.val < sessionArenaLen env'.names ∧
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.num_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨n1, e1, b1⟩, h1, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h; cases heq
  exact env_num_name_in_session_wf w64 hnames hkeys heqLen hpos hni hcni h1

private theorem env_name_loop_session_wf (w64 : System.Platform.numBits = 64)
    (s : Str) (bytes : Slice Std.U8) :
    ∀ env n start i res,
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names →
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys →
      sessionArenaLen env.name_keys = sessionArenaLen env.names →
      0 < sessionArenaLen env.names →
      SessionMapValuesBounded env.name_intern (sessionArenaLen env.names) →
      OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names) →
      Kernel.env.Environment.name_loop s env bytes n start i = .ok res →
      sessionArenaLen env.names ≤ sessionArenaLen res.2.names ∧
      sessionArenaLen res.2.name_keys = sessionArenaLen res.2.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord res.2.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord res.2.name_keys ∧
      SessionMapValuesBounded res.2.name_intern (sessionArenaLen res.2.names) ∧
      OptionCompactNameInternWF res.2.compact_name_intern (sessionArenaLen res.2.names) ∧
      res.2.written = env.written := by
  partial_induct Kernel.env.Environment.name_loop
  intro _ ih env n start i res hnames hkeys heqLen hpos hni hcni hstep
  dsimp only at hstep
  by_cases hle : i <= Slice.len bytes
  · rw [ite_eq_left hle] at hstep
    obtain ⟨s1, hs1, hstep⟩ := bind_eq_ok hstep
    obtain ⟨⟨env1, n1, start1⟩, hmid, hstep⟩ := bind_eq_ok hstep
    have hmid_wf :
        sessionArenaLen env.names ≤ sessionArenaLen env1.names ∧
        sessionArenaLen env1.name_keys = sessionArenaLen env1.names ∧
        SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names ∧
        SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env1.name_keys ∧
        SessionMapValuesBounded env1.name_intern (sessionArenaLen env1.names) ∧
        OptionCompactNameInternWF env1.compact_name_intern (sessionArenaLen env1.names) ∧
        env1.written = env.written := by
      cases s1 with
      | inr t =>
        have ht := Result.ok_injective hmid; subst ht
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨i3, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · have hteq := Sum.inr.inj (Result.ok_injective hs1); cases hteq
            exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩
      | inl _ =>
        obtain ⟨⟨env2, n2⟩, hgt, hmid⟩ := bind_eq_ok hmid
        obtain ⟨_, _, hmid⟩ := bind_eq_ok hmid
        have ht := Result.ok_injective hmid; cases ht
        by_cases hi : i > start
        · rw [ite_eq_left hi] at hgt
          obtain ⟨seg, _, hgt⟩ := bind_eq_ok hgt
          obtain ⟨⟨n3, env3⟩, hstr, hgt⟩ := bind_eq_ok hgt
          have ht2 := Result.ok_injective hgt; cases ht2
          obtain ⟨_, hle3, heq3, hn3, hk3, hni3, hcni3, hwr3⟩ :=
            env_str_name_session_wf w64 hnames hkeys heqLen hpos hni hcni hstr
          exact ⟨hle3, heq3, hn3, hk3, hni3, hcni3, hwr3⟩
        · rw [ite_eq_right hi] at hgt
          have ht2 := Result.ok_injective hgt; cases ht2
          exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩
    obtain ⟨i3, _, hstep⟩ := bind_eq_ok hstep
    obtain ⟨hle1, heq1, hn1, hk1, hni1, hcni1, hwr1⟩ := hmid_wf
    obtain ⟨hle2, heq2, hn2, hk2, hni2, hcni2, hwr2⟩ :=
      ih env1 n1 start1 i3 res
        hn1 hk1 heq1 (Nat.lt_of_lt_of_le hpos hle1) hni1 hcni1 hstep
    exact ⟨Nat.le_trans hle1 hle2, heq2, hn2, hk2, hni2, hcni2, hwr2.trans hwr1⟩
  · rw [ite_eq_right hle] at hstep
    have heq := Result.ok_injective hstep; subst heq
    exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩

/-- Normal-return preservation of the `SessionCoreWF` environment components and `env.written`
for `Kernel.env.Environment.name` across both compact-on and compact-off environments.
Preservation is kept distinct from a bound on the returned handle `n`: a direct `name_map` hit
returns a handle outside `SessionCoreWF`, so bounding `n` requires separate `name_map` evidence. -/
theorem env_name_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {s : Str} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.name env s = .ok (n, env')) :
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.name at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    have heq := Result.ok_injective h; cases heq
    exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact env_name_loop_session_wf w64 s bytes env 0#u32 0#usize 0#usize (n, env')
      hnames hkeys heqLen hpos hni hcni h

private theorem parse_views_read_name_part_eq_sc
    {self self' : Kernel.parse.Input} {part : Str}
    (h : Kernel.parse.views.Input.read_name_part self part = .ok self') :
    self'.env = self.env ∧ self'.names = self.names ∧
    self'.views.local = self.views.local ∧ self'.clique = self.clique ∧
    self'.transaction_failed = self.transaction_failed := by
  unfold Kernel.parse.views.Input.read_name_part at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · have heq := Result.ok_injective h; subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have heq := Result.ok_injective h; subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have heq := Result.ok_injective h; subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Normal-return preservation for `Kernel.parse.Input.name_record` under `SessionCoreWF` (both
compact-on and compact-off), leaving `clique`, `env.written`, and `transaction_failed` unchanged. -/
theorem parse_input_name_record_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {id pre : Kernel.ingest.Index}
    {part : Kernel.ingest.NamePart}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.name_record self id pre part = .ok (r, self')) :
    SessionCoreWF self' ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    self'.transaction_failed = self.transaction_failed := by
  unfold Kernel.parse.Input.name_record at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; cases heq
    exact ⟨hwf, Nat.le_refl _, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have heq := Result.ok_injective h; cases heq
      exact ⟨hwf, Nat.le_refl _, rfl, rfl, rfl⟩
    | Ok val =>
      obtain ⟨hn, hk, heqLen, hpos, hcl, him, hv, hni, hcni⟩ := hwf
      cases part with
      | Str part1 =>
        obtain ⟨self1, hrnp, h⟩ := bind_eq_ok h
        obtain ⟨he1, hnm1, hvl1, hcl1, htf1⟩ := parse_views_read_name_part_eq_sc hrnp
        obtain ⟨⟨n, e'⟩, hstr, h⟩ := bind_eq_ok h
        obtain ⟨im', him', h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq
        rw [he1] at hstr
        obtain ⟨hn_lt, hle, heq', hn', hk', hni', hcni', hwr'⟩ :=
          env_str_name_session_wf w64 hn hk heqLen hpos hni hcni hstr
        have him1 : SessionIndexMapValuesBounded im' (sessionArenaLen e'.names) :=
          indexMap_insert_bounded_sc w64
            (sessionIndexMapValuesBounded_mono (hnm1 ▸ him) hle) hn_lt hn'.1 him'
        refine ⟨⟨hn', hk', heq', Nat.lt_of_lt_of_le hpos hle,
          sessionCliqueBoundsInv_mono hcl hcl1 hle,
          him1, sessionMapValuesBounded_mono (hvl1 ▸ hv) hle, hni', hcni'⟩,
          hle, hcl1, hwr', htf1⟩
      | Num num =>
        obtain ⟨⟨n, e'⟩, hnum, h⟩ := bind_eq_ok h
        obtain ⟨im', him', h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq
        obtain ⟨hn_lt, hle, heq', hn', hk', hni', hcni', hwr'⟩ :=
          env_num_name_session_wf w64 hn hk heqLen hpos hni hcni hnum
        have him1 : SessionIndexMapValuesBounded im' (sessionArenaLen e'.names) :=
          indexMap_insert_bounded_sc w64
            (sessionIndexMapValuesBounded_mono him hle) hn_lt hn'.1 him'
        refine ⟨⟨hn', hk', heq', Nat.lt_of_lt_of_le hpos hle,
          sessionCliqueBoundsInv_mono hcl rfl hle,
          him1, sessionMapValuesBounded_mono hv hle, hni', hcni'⟩,
          hle, rfl, hwr', rfl⟩

/-- Normal-return preservation for `Kernel.parse.Input.level_record` under `SessionCoreWF`. -/
theorem parse_input_level_record_session_wf
    {self self' : Kernel.parse.Input} {id : Kernel.ingest.Index}
    {lvl : Kernel.ingest.LevelRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.level_record self id lvl = .ok (r, self')) :
    SessionCoreWF self' ∧
    self'.env = self.env ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.transaction_failed = self.transaction_failed := by
  unfold Kernel.parse.Input.level_record at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; cases heq
    exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    cases lvl with
    | Succ a =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq
        exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Param a =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq
        exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Max a b1 =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h; cases heq
          exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | IMax a b1 =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h; cases heq
          exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩

private theorem parse_input_expr_record_loop_eq_self (self : Kernel.parse.Input) :
    ∀ iter levels res,
      Kernel.parse.Input.expr_record_loop iter self levels = .ok res →
      match res with
      | .inl (self', _) => self' = self
      | .inr (_, self') => self' = self := by
  partial_induct Kernel.parse.Input.expr_record_loop
  intro _ ih iter levels res hstep
  dsimp only at hstep
  obtain ⟨⟨o, iter1⟩, _, hstep⟩ := bind_eq_ok hstep
  cases o with
  | none =>
    have heq := Result.ok_injective hstep; subst heq; rfl
  | some l =>
    obtain ⟨r, _, hstep⟩ := bind_eq_ok hstep
    cases r with
    | Err e =>
      have heq := Result.ok_injective hstep; subst heq; rfl
    | Ok val =>
      obtain ⟨levels1, _, hstep⟩ := bind_eq_ok hstep
      exact ih iter1 levels1 res hstep

/-- Normal-return preservation for `Kernel.parse.Input.expr_record` under `SessionCoreWF`. -/
theorem parse_input_expr_record_session_wf
    {self self' : Kernel.parse.Input} {id : Kernel.ingest.Index}
    {expr : Kernel.ingest.ExprRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.expr_record self id expr = .ok (r, self')) :
    SessionCoreWF self' ∧
    self'.env = self.env ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.transaction_failed = self.transaction_failed := by
  unfold Kernel.parse.Input.expr_record at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    cases expr with
    | BVar _ =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | «Sort» _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Const _ _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hs_eq := parse_input_expr_record_loop_eq_self self _ _ _ hs
        cases s with
        | inr p =>
          rcases p with ⟨r0, i0⟩
          dsimp only at h hs_eq
          have heq := Result.ok_injective h; cases heq
          rw [hs_eq]
          exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | inl p =>
          rcases p with ⟨i1, levels1⟩
          dsimp only at h hs_eq; subst i1
          obtain ⟨_, _, h1⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h2⟩ := bind_eq_ok h1
          obtain ⟨_, _, h3⟩ := bind_eq_ok h2
          have heq := Result.ok_injective h3; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | App _ _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Binder _ lambda _ _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨r3, _, h⟩ := bind_eq_ok h
          cases r3 with
          | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            cases lambda with
            | true =>
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
            | false =>
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Let _ _ _ _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨r3, _, h⟩ := bind_eq_ok h
          cases r3 with
          | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨r4, _, h⟩ := bind_eq_ok h
            cases r4 with
            | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Proj _ _ _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨r2, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Nat _ =>
      dsimp only [lift] at h; rw [Std.bind_ok] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | Str _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      dsimp only [lift] at h; rw [Std.bind_ok] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
    | MData _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; cases heq; exact ⟨hwf, rfl, rfl, rfl, rfl, rfl⟩

/-- `Kernel.env.Environment.log_writes` carries `env.written` from `none` to `some []` while
leaving every field tracked by `SessionCoreWF` identical. -/
theorem env_log_writes_session_wf {self : Kernel.parse.Input} {eLog : Kernel.env.Environment}
    (hwf : SessionCoreWF self)
    (h : Kernel.env.Environment.log_writes self.env = .ok eLog) :
    SessionCoreWF { self with env := eLog } ∧
    eLog = { self.env with written := some (alloc.vec.Vec.new Std.U32) } ∧
    self.env.written = none := by
  unfold Kernel.env.Environment.log_writes at h
  obtain ⟨⟨prev, o⟩, hrep, h⟩ := bind_eq_ok h
  unfold core.option.Option.replace at hrep
  have hrep' := Result.ok_injective hrep; cases hrep'
  obtain ⟨_, hassert, h⟩ := bind_eq_ok h
  have hnone : self.env.written = none := by
    unfold massert at hassert
    cases hw : self.env.written with
    | none => rfl
    | some _ =>
      rw [hw] at hassert
      dsimp only [core.option.Option.is_none] at hassert
      simp at hassert
  have heq := Result.ok_injective h; subst heq
  exact ⟨hwf, rfl, hnone⟩

/-- `Kernel.env.Environment.take_writes` carries `env.written` from `some w` back to `none` while
leaving every field tracked by `SessionCoreWF` identical. -/
theorem env_take_writes_session_wf {self : Kernel.parse.Input}
    {written : alloc.vec.Vec Std.U32} {eRest : Kernel.env.Environment}
    (hwf : SessionCoreWF self)
    (h : Kernel.env.Environment.take_writes self.env = .ok (written, eRest)) :
    SessionCoreWF { self with env := eRest } ∧
    eRest = { self.env with written := none } ∧
    self.env.written = some written := by
  unfold Kernel.env.Environment.take_writes at h
  dsimp only [core.option.Option.take] at h
  cases hw : self.env.written with
  | none =>
    rw [hw] at h
    unfold core.option.Option.expect at h
    simp at h
  | some w =>
    rw [hw] at h
    unfold core.option.Option.expect at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' := Result.ok_injective hv; subst hv'
    have heq := Result.ok_injective h; cases heq
    exact ⟨hwf, rfl, rfl⟩

/-- `Kernel.parse.transaction.Input.transaction_ready` is read-only: returns `.Ok ()` when
`transaction_failed = false` and `.Err _` when `transaction_failed = true`. -/
theorem parse_input_transaction_ready_session_wf (self : Kernel.parse.Input) :
    (self.transaction_failed = false →
      Kernel.parse.transaction.Input.transaction_ready self = .ok (.Ok ())) ∧
    (self.transaction_failed = true →
      ∃ err, Kernel.parse.transaction.Input.transaction_ready self = .ok (.Err err)) := by
  refine ⟨fun hf => ?_, fun ht => ?_⟩
  · unfold Kernel.parse.transaction.Input.transaction_ready
    rw [hf]; simp
  · unfold Kernel.parse.transaction.Input.transaction_ready
    rw [ht]; simp only [↓reduceIte]
    obtain ⟨e, he⟩ := error_diagnostic_from_toStr
      "input transaction has failed; rollback required" (by rw [u32_max_eq_sc]; decide)
    rw [he, Std.bind_ok]
    exact ⟨e, rfl⟩

/-- `Kernel.parse.transaction.Input.transaction_result` preserves `SessionCoreWF` and `env.written`
identically, setting `transaction_failed := true` on `.Err _` and leaving `self` unchanged on
`.Ok _`. -/
theorem parse_input_transaction_result_session_wf {T : Type _}
    {self : Kernel.parse.Input}
    (result : core.result.Result T (Kernel.error_ast.Error Kernel.error.Diagnostic))
    (hwf : SessionCoreWF self) :
    (∀ x, result = .Ok x →
      Kernel.parse.transaction.Input.transaction_result self result = .ok (.Ok x, self) ∧
      SessionCoreWF self) ∧
    (∀ err, result = .Err err →
      Kernel.parse.transaction.Input.transaction_result self result =
        .ok (.Err err, { self with transaction_failed := true }) ∧
      SessionCoreWF { self with transaction_failed := true }) := by
  refine ⟨fun x hx => ?_, fun err herr => ?_⟩
  · subst hx
    exact ⟨by unfold Kernel.parse.transaction.Input.transaction_result core.result.Result.is_err; simp, hwf⟩
  · subst herr
    exact ⟨by unfold Kernel.parse.transaction.Input.transaction_result core.result.Result.is_err; simp, hwf⟩

/-- Replacing `self.t` (for example after `Kernel.term.Terms.rewind_nodes`) preserves
`SessionCoreWF` and `env.written` identically. -/
theorem session_core_wf_with_terms {self : Kernel.parse.Input} (t' : Kernel.term.Terms)
    (hwf : SessionCoreWF self) :
    SessionCoreWF { self with t := t' } :=
  hwf

/-- Lookup safety for both interruption-diagnostic indices derived directly from `SessionCoreWF`
(works identically with `compact_name_intern = none` or `some cni`, and for any `env.written`):
`clique.defs.len < clique.all.len`, `clique.all[clique.defs.len] = .ok next`, and
`self.env.names[next] = .ok disp`. -/
theorem session_core_wf_clique_lookup_safe (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self)
    {clique : Kernel.parse.Clique} (hcl : self.clique = some clique) :
    clique.defs.val.length < clique.all.val.length ∧
    ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self.env.names (UScalar.cast .Usize next) = .ok disp := by
  obtain ⟨hnames, _, _, _, hcl_inv, _, _, _, _⟩ := hwf
  unfold SessionCliqueBoundsInv at hcl_inv
  rw [hcl] at hcl_inv
  obtain ⟨hlt_len, hall_bnd⟩ := hcl_inv
  have hidx_ok := vec_index_usize_ok_sc clique.all (alloc.vec.Vec.len clique.defs) hlt_len
  let next := clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hlt_len
  have hnext_lt : next.val < sessionArenaLen self.env.names :=
    hall_bnd next (List.getElem_mem hlt_len)
  obtain ⟨disp, hdisp⟩ :=
    hnames.2 (UScalar.cast .Usize next) (by rw [u32_cast_usize_val_sc w64 next]; exact hnext_lt)
  exact ⟨hlt_len, next, disp, hidx_ok, hdisp⟩

/-! ## Section 4: Concrete Compact-On Witnesses (Both CLI Size Paths and Nonempty Name Insertion) -/

private theorem bind_pair_eq_sc {α β γ : Type _} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = .ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, Std.bind_ok]; rfl

private theorem str_name_in_compact_eq_sc {e : Kernel.env.Environment}
    {cni : Kernel.env.CompactNameIntern} {pre : Std.U32} {part : Str} {buf : String}
    {track : Bool} {h : Std.U32} {tail : Slice Kernel.env.NameKey}
    (hcni : e.compact_name_intern = some cni)
    (hh : Kernel.env.CompactNameIntern.hash_str pre part = .ok h)
    (htail : Kernel.verified_arena.Arena.unfrozen_tail e.name_keys = .ok tail) :
    Kernel.env.Environment.str_name_in e pre part buf track =
    Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      pre buf track cni h (Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize)
      (UScalar.cast .Usize h &&& Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize)
      tail := by
  unfold Kernel.env.Environment.str_name_in
  rw [hcni]; unfold core.option.Option.as_mut; rw [Std.bind_ok]
  change (do
    let h' ← Kernel.env.CompactNameIntern.hash_str pre part
    let mask ← lift (Std.Usize.wrapping_sub (alloc.vec.Vec.len cni.slots) 1#usize)
    let i1 ← lift (UScalar.cast .Usize h')
    let i2 ← lift (i1 &&& mask)
    let tail' ← Kernel.verified_arena.Arena.unfrozen_tail e.name_keys
    Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      pre buf track cni h' mask i2 tail') = _
  rw [hh, Std.bind_tc_ok]; dsimp only [lift]
  rw [Std.bind_tc_ok, Std.bind_tc_ok, Std.bind_tc_ok, htail, Std.bind_tc_ok]

private theorem compact_with_capacity_concrete_ok (w64 : System.Platform.numBits = 64)
    (est cap : Std.Usize)
    (hmul : est.val * 2 ≤ Usize.max)
    (hpow_lt : (est.val * 2).nextPowerOfTwo < 2 ^ UScalarTy.Usize.numBits)
    (hcap_eq : max (est.val * 2).nextPowerOfTwo 256 = cap.val)
    (hcap_ge : 256 ≤ cap.val)
    (hcap_mul : cap.val * 3 < 2 ^ 64) :
    ∃ cni : Kernel.env.CompactNameIntern,
      Kernel.env.CompactNameIntern.with_capacity est = .ok cni ∧
      cni.len = 1#usize ∧
      cni.slots.val = (List.replicate cap.val (0#u32, 0#u32)).set 0 (0#u32, 1#u32) := by
  unfold Kernel.env.CompactNameIntern.with_capacity
  have hmul_lt : est.val * 2 < 2 ^ UScalarTy.Usize.numBits := by
    have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    have hm := usize_max_eq_sc w64
    rw [hnb]; omega
  have hsat : core.num.Usize.saturating_mul est 2#usize =
      .ok (Usize.ofNatCore (est.val * 2) hmul_lt) := by
    unfold core.num.Usize.saturating_mul
    dsimp only
    congr 1; apply UScalar.eq_of_val_eq
    simp [Nat.min_eq_left hmul]
  rw [hsat, Std.bind_ok]
  have hnp : core.num.Usize.next_power_of_two (Usize.ofNatCore (est.val * 2) hmul_lt) =
      .ok (Usize.ofNatCore (est.val * 2).nextPowerOfTwo hpow_lt) := by
    unfold core.num.Usize.next_power_of_two
    change (if h : (est.val * 2).nextPowerOfTwo < 2 ^ UScalarTy.Usize.numBits then
        Result.ok (Usize.ofNatCore (est.val * 2).nextPowerOfTwo h)
      else Result.ok 0#usize) = Result.ok (Usize.ofNatCore (est.val * 2).nextPowerOfTwo hpow_lt)
    rw [dite_eq_left hpow_lt]
  rw [hnp, Std.bind_ok]
  dsimp only [lift]
  have hmax : core.cmp.impls.OrdUsize.max (Usize.ofNatCore (est.val * 2).nextPowerOfTwo hpow_lt) 256#usize = cap := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdUsize.max_val]
    exact hcap_eq
  rw [hmax, Std.bind_ok]
  obtain ⟨v, hv, hv_val⟩ := vec_from_elem_builtin_ok (0#u32, 0#u32) cap
  rw [hv, Std.bind_ok]
  unfold Kernel.env.CompactNameIntern.insert_raw
  dsimp only [lift]
  rw [Std.bind_ok, Std.bind_ok, Std.bind_ok]
  have hlen_v : (alloc.vec.Vec.len v).val = cap.val := by
    change v.val.length = cap.val; rw [hv_val, List.length_replicate]
  have hadd01 : (Std.Usize.wrapping_add 0#usize 1#usize).val = 1 :=
    usize_wrapping_add_val_sc w64 0#usize 1#usize (by decide)
  have hmul14 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize).val = 4 := by
    rw [usize_wrapping_mul_val_sc w64 _ 4#usize (by rw [hadd01]; decide), hadd01]; rfl
  have hmulc3 : (Std.Usize.wrapping_mul (alloc.vec.Vec.len v) 3#usize).val = cap.val * 3 := by
    rw [usize_wrapping_mul_val_sc w64 _ 3#usize (by rw [hlen_v]; exact hcap_mul), hlen_v]; rfl
  have hnogrow : ¬ (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize >=
      Std.Usize.wrapping_mul (alloc.vec.Vec.len v) 3#usize) := by
    change ¬ (Std.Usize.wrapping_mul (alloc.vec.Vec.len v) 3#usize ≤
      Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize)
    have : ¬ (cap.val * 3 ≤ 4) := by omega
    intro hle; apply this
    have hle' : (Std.Usize.wrapping_mul (alloc.vec.Vec.len v) 3#usize).val ≤
        (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize).val := hle
    omega
  rw [ite_eq_right hnogrow, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok]
  have hzero_and : (UScalar.cast .Usize 0#u32) &&&
      Std.Usize.wrapping_sub (alloc.vec.Vec.len v) 1#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    have h0 : (UScalar.cast .Usize 0#u32).val = 0 := u32_cast_usize_val_sc w64 0#u32
    change ((UScalar.cast .Usize 0#u32).bv &&& _).toNat = 0
    rw [BitVec.toNat_and]
    change (UScalar.cast .Usize 0#u32).val &&& _ = 0
    rw [h0]; simp
  rw [hzero_and]
  have h0_lt : (0#usize).val < v.val.length := by
    have h0v : (0#usize).val = 0 := rfl
    rw [hv_val, List.length_replicate, h0v]; omega
  have hv0 : v.val[(0#usize).val]'h0_lt = (0#u32, 0#u32) := by
    simp [hv_val]
  have hloop0 : Kernel.env.CompactNameIntern.insert_raw_loop { slots := v, len := 0#usize }
      (Std.Usize.wrapping_sub (alloc.vec.Vec.len v) 1#usize) 0#usize = .ok 0#usize := by
    rw [Kernel.env.CompactNameIntern.insert_raw_loop.eq_def]
    rw [vec_index_usize_ok_sc v 0#usize h0_lt, hv0, Std.bind_ok]
    simp
  rw [hloop0, Std.bind_ok, Std.bind_ok]
  obtain ⟨back, hmut, hback⟩ := vec_index_mut_ok_sc v 0#usize h0_lt
  rw [hmut]; simp only [Std.bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · apply UScalar.eq_of_val_eq; exact hadd01
  · rw [hback, hv_val]
    have h01 : Std.U32.wrapping_add 0#u32 1#u32 = 1#u32 := by
      apply UScalar.eq_of_val_eq
      exact u32_wrapping_add_one_val 0#u32 (by rw [u32_max_eq_sc]; decide)
    rw [h01]; rfl

private theorem needs_escape_loop_plain_any (w64 : System.Platform.numBits = 64)
    (b : Slice Std.U8) (hb64 : b.val.length < 2 ^ 64) (firstByte : Std.U8)
    (hplain : ∀ x ∈ b.val, x ≠ 46#u8 ∧ x ≠ 194#u8) :
    ∀ k (i : Std.Usize), b.val.length - i.val = k →
      Kernel.env.needs_escape_loop b i firstByte = .ok (Sum.inr ()) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Kernel.env.needs_escape_loop.eq_def]
    have hnot : ¬ (i < Slice.len b) := by
      change ¬ (i.val < b.val.length); omega
    rw [ite_eq_right hnot]
  | succ k ih =>
    intro i hi
    rw [Kernel.env.needs_escape_loop.eq_def]
    have hlt : i < Slice.len b := by change i.val < b.val.length; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < b.val.length := hlt
    have hget : Slice.index_usize b i = .ok (b.val[i.val]'hlt') := by
      unfold Slice.index_usize
      simp [hlt']
    rw [hget, Std.bind_ok]
    have hmem := List.getElem_mem hlt'
    have ⟨h46, h194⟩ := hplain _ hmem
    rw [ite_eq_right h46, Std.bind_ok, ite_eq_right h194]
    dsimp only [lift]
    simp only [Std.bind_ok]
    have h1v : (1#usize).val = 1 := rfl
    have hadd : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val_sc w64 i 1#usize (by omega)
    exact ih (Std.Usize.wrapping_add i 1#usize) (by rw [hadd]; omega)

private theorem compact_sample_part_props (w64 : System.Platform.numBits = 64) :
    let part := toStr "compact_name_sample"
    part.val.length = 19 ∧
    Kernel.env.needs_escape part = .ok false ∧
    Kernel.synthetic.is_tracked_display part = .ok false := by
  let bs : Slice Std.U8 := toStr "compact_name_sample"
  have hutf8 : bs.val = bytesOfChars "compact_name_sample".toList :=
    toStr_val "compact_name_sample" (by rw [u32_max_eq_sc]; decide)
  have hval : bs.val =
      [99#u8, 111#u8, 109#u8, 112#u8, 97#u8, 99#u8, 116#u8, 95#u8, 110#u8, 97#u8,
       109#u8, 101#u8, 95#u8, 115#u8, 97#u8, 109#u8, 112#u8, 108#u8, 101#u8] := by
    rw [hutf8]; decide
  have hlen19 : bs.val.length = 19 := by rw [hval]; rfl
  refine ⟨hlen19, ?_, ?_⟩
  · unfold Kernel.env.needs_escape
    have hasb : core.str.Str.as_bytes (toStr "compact_name_sample") = .ok bs := rfl
    have hempty : core.slice.Slice.is_empty bs = .ok false := by
      unfold core.slice.Slice.is_empty
      simp [hlen19]
    have hget0 : Slice.index_usize bs 0#usize = .ok 99#u8 := by
      unfold Slice.index_usize; simp [hval]
    rw [hasb, Std.bind_ok, hempty, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hget0, Std.bind_ok]
    have h99ne : (99#u8 : Std.U8) ≠ 35#u8 := by decide
    rw [ite_eq_right h99ne]
    have hplain : ∀ x ∈ bs.val, x ≠ 46#u8 ∧ x ≠ 194#u8 := by
      rw [hval]; decide
    have h0v : (0#usize).val = 0 := rfl
    rw [needs_escape_loop_plain_any w64 bs (by omega) 99#u8 hplain 19 0#usize (by omega), Std.bind_ok]
  · unfold Kernel.synthetic.is_tracked_display
    have hlen_s : core.str.Str.len (toStr "compact_name_sample") = .ok 19#usize := by
      unfold core.str.Str.len
      congr 1; apply UScalar.eq_of_val_eq; exact hlen19
    rw [hlen_s, Std.bind_ok]
    have hgt18 : ¬ ((19#usize : Std.Usize) <= 18#usize) := by decide
    rw [ite_eq_right hgt18]

private theorem slice_index_usize_ok_sc {T : Type} (s : Slice T) (i : Std.Usize)
    (hlt : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val[i.val]'hlt) := by
  obtain ⟨x, hx, hxv⟩ := spec_eq_ok_sc (Slice.index_usize_spec s i hlt)
  rw [hx, hxv]

private theorem compact_direct_slot_write_step (w64 : System.Platform.numBits = 64)
    {e1 : Kernel.env.Environment} {cni1 : Kernel.env.CompactNameIntern} {cap mask slotIdx : Std.Usize}
    {h : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e1.names)
    (hlen_n : sessionArenaLen e1.names = 1)
    (hk_blen : e1.name_keys.base.deref.len = 0#usize)
    (hk_tail : e1.name_keys.tail.val = [.Root])
    (hclen : cni1.len = 1#usize)
    (hlen_slots : alloc.vec.Vec.len cni1.slots = cap)
    (hcap_ge : 256 ≤ cap.val)
    (hcap_mul : cap.val * 3 < 2 ^ 64)
    (hidx_lt : slotIdx.val < cni1.slots.val.length)
    (hzero_slot : cni1.slots.val[slotIdx.val]'hidx_lt = (0#u32, 0#u32)) :
    let part := toStr "compact_name_sample"
    ∃ (e2 : Kernel.env.Environment) (cni2 : Kernel.env.CompactNameIntern),
      Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni1))
        e1.decls e1.names e1.name_map e1.name_keys e1.name_intern e1.checking_cache
        e1.decls_ledger e1.names_ledger e1.last_label e1.saved_decls_undo e1.written
        0#u32 "" false cni1 h mask slotIdx e1.name_keys.tail.slice = .ok (1#u32, e2, "") ∧
      e2.compact_name_intern = some cni2 ∧
      cni2.len = 2#usize ∧
      cni2.slots.val = cni1.slots.val.set slotIdx.val (h, 2#u32) ∧
      e2.name_keys.base = e1.name_keys.base ∧
      e2.name_keys.tail.val = [.Root, .Str 0#u32 part] ∧
      sessionArenaLen e2.names = 2 ∧
      sessionArenaLen e2.name_keys = 2 ∧
      e2.written = e1.written := by
  dsimp only
  let part := toStr "compact_name_sample"
  obtain ⟨_, hnesc, hnotrk⟩ := compact_sample_part_props w64
  rw [Kernel.env.Environment.str_name_in_loop.eq_def]
  rw [bind_pair_eq_sc (by rw [vec_index_usize_ok_sc cni1.slots slotIdx hidx_lt, hzero_slot])]
  rw [ite_eq_left rfl]
  obtain ⟨nlen, hnlen, hnlen_val⟩ := arena_len_ok_sc w64 hnames.1
  rw [hnlen, Std.bind_ok]
  have hnlen1 : nlen = 1#usize := UScalar.eq_of_val_eq (by rw [hnlen_val, hlen_n]; rfl)
  rw [hnlen1]
  have htry1 : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 1#usize = .ok (.Ok 1#u32) := by
    unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
    have h1le : (1#usize).val ≤ UScalar.max .U32 := by
      simp only [UScalar.max, UScalarTy.U32_numBits_eq]; decide
    rw [ite_eq_left h1le]
    congr 2; apply UScalar.eq_of_val_eq
    exact usize_cast_u32_val_sc w64 1#usize (by decide)
  rw [htry1]
  have h1lt_max : (1#u32 : Std.U32) < core.num.U32.MAX := by decide
  simp only [Std.bind_ok, core.result.Result.expect, massert, ite_eq_left h1lt_max, lift]
  rw [hclen, hlen_slots]
  have hadd12 : (Std.Usize.wrapping_add 1#usize 1#usize).val = 2 :=
    usize_wrapping_add_val_sc w64 1#usize 1#usize (by decide)
  have hmul24 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 1#usize 1#usize) 4#usize).val = 8 := by
    rw [usize_wrapping_mul_val_sc w64 _ 4#usize (by rw [hadd12]; decide), hadd12]; rfl
  have hmulc3 : (Std.Usize.wrapping_mul cap 3#usize).val = cap.val * 3 :=
    usize_wrapping_mul_val_sc w64 cap 3#usize hcap_mul
  have hnodirect_grow : ¬ (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 1#usize 1#usize) 4#usize >=
      Std.Usize.wrapping_mul cap 3#usize) := by
    change ¬ (Std.Usize.wrapping_mul cap 3#usize ≤
      Std.Usize.wrapping_mul (Std.Usize.wrapping_add 1#usize 1#usize) 4#usize)
    intro hle
    have hle' : (Std.Usize.wrapping_mul cap 3#usize).val ≤
        (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 1#usize 1#usize) 4#usize).val := hle
    omega
  rw [ite_eq_right hnodirect_grow]
  obtain ⟨back, hmut, hback⟩ := vec_index_mut_ok_sc cni1.slots slotIdx hidx_lt
  rw [bind_pair_eq_sc hmut, Std.bind_ok]
  have h12_u32 : Std.U32.wrapping_add 1#u32 1#u32 = 2#u32 := by
    apply UScalar.eq_of_val_eq
    exact u32_wrapping_add_one_val 1#u32 (by rw [u32_max_eq_sc]; decide)
  have h12_usize : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; exact hadd12
  rw [h12_u32, h12_usize]
  have harc_from : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from part = .ok part := rfl
  rw [harc_from, Std.bind_ok]
  have hfmt_disp : Kernel.env.format_str_display e1.names 0#u32 part "" = .ok (part, "") := by
    unfold Kernel.env.format_str_display
    dsimp only [lift]
    simp only [↓reduceIte, alloc.sync.Arc.deref, alloc.sync.Arc.clone, Std.bind_ok]
    rw [hnesc, Std.bind_ok]; rfl
  rw [bind_pair_eq_sc hfmt_disp]
  have hpush_nk : ∃ a_nk, Kernel.verified_arena.Arena.push e1.name_keys (.Str 0#u32 part) = .ok a_nk ∧
      a_nk.base = e1.name_keys.base ∧ a_nk.tail.val = [.Root, .Str 0#u32 part] ∧
      sessionArenaLen a_nk = 2 := by
    unfold Kernel.verified_arena.Arena.push
    have hlen_ok : e1.name_keys.tail.val.length < Usize.max := by
      rw [hk_tail, usize_max_eq_sc w64]; decide
    obtain ⟨t1, ht1, ht1_val⟩ := spec_eq_ok_sc (alloc.vec.Vec.push_spec e1.name_keys.tail (.Str 0#u32 part) hlen_ok)
    refine ⟨{ e1.name_keys with tail := t1 }, by rw [ht1, Std.bind_ok], rfl,
      by rw [ht1_val, hk_tail]; rfl, ?_⟩
    simp only [sessionArenaLen, ht1_val, hk_blen, hk_tail]; rfl
  obtain ⟨a_nk, ha_nk, hank_base, hank_tail, hank_len⟩ := hpush_nk
  have hpush_nm : ∃ a_nm, Kernel.verified_arena.Arena.push e1.names part = .ok a_nm ∧
      sessionArenaLen a_nm = 2 := by
    unfold Kernel.verified_arena.Arena.push
    have hlen_ok : e1.names.tail.val.length < Usize.max := by
      have : e1.names.tail.val.length ≤ sessionArenaLen e1.names := Nat.le_add_left _ _
      rw [usize_max_eq_sc w64]; omega
    obtain ⟨t1, ht1, ht1_val⟩ := spec_eq_ok_sc (alloc.vec.Vec.push_spec e1.names.tail part hlen_ok)
    refine ⟨{ e1.names with tail := t1 }, by rw [ht1, Std.bind_ok], ?_⟩
    simp only [sessionArenaLen, ht1_val, List.length_append, List.length_singleton]
    have : e1.names.base.deref.len.val + e1.names.tail.val.length = 1 := hlen_n
    omega
  obtain ⟨a_nm, ha_nm, hanm_len⟩ := hpush_nm
  have hrec_ok : Kernel.env.Environment.record_new_name
      { decls := e1.decls, names := e1.names, name_map := e1.name_map,
        name_keys := e1.name_keys, name_intern := e1.name_intern,
        compact_name_intern := some { slots := back (h, 2#u32), len := 2#usize },
        checking_cache := e1.checking_cache, decls_ledger := e1.decls_ledger,
        names_ledger := e1.names_ledger, last_label := e1.last_label,
        saved_decls_undo := e1.saved_decls_undo, written := e1.written }
      1#u32 (.Str 0#u32 part) part false =
      .ok (1#u32,
        { decls := e1.decls, names := a_nm, name_map := e1.name_map,
          name_keys := a_nk, name_intern := e1.name_intern,
          compact_name_intern := some { slots := back (h, 2#u32), len := 2#usize },
          checking_cache := none, decls_ledger := e1.decls_ledger,
          names_ledger := e1.names_ledger, last_label := e1.last_label,
          saved_decls_undo := e1.saved_decls_undo, written := e1.written }) := by
    unfold Kernel.env.Environment.record_new_name
    rw [ha_nk, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, lift, alloc.sync.Arc.as_ref]
    rw [Std.bind_ok, hnotrk, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha_nm, Std.bind_ok, Std.bind_ok]
  rw [Option.getD_some, bind_pair_eq_sc hrec_ok, Std.bind_ok]
  exact ⟨_, _, rfl, rfl, rfl, hback (h, 2#u32), hank_base, hank_tail, hanm_len, hank_len, rfl⟩

private theorem compact_occupied_slot_hit_step (w64 : System.Platform.numBits = 64)
    {e2 : Kernel.env.Environment} {cni2 : Kernel.env.CompactNameIntern} {mask hitIdx : Std.Usize}
    {h : Std.U32}
    (hhit_lt : hitIdx.val < cni2.slots.val.length)
    (hhit_slot : cni2.slots.val[hitIdx.val]'hhit_lt = (h, 2#u32))
    (hcni2_eq : e2.compact_name_intern = some cni2)
    (htail2 : e2.name_keys.tail.val = [.Root, .Str 0#u32 (toStr "compact_name_sample")]) :
    let part := toStr "compact_name_sample"
    Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni2))
      e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
      e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
      0#u32 "" false cni2 h mask hitIdx e2.name_keys.tail.slice = .ok (1#u32, e2, "") := by
  dsimp only
  let part := toStr "compact_name_sample"
  rw [Kernel.env.Environment.str_name_in_loop.eq_def]
  rw [bind_pair_eq_sc (by rw [vec_index_usize_ok_sc cni2.slots hitIdx hhit_lt, hhit_slot])]
  have h2ne0 : (2#u32 : Std.U32) ≠ 0#u32 := by decide
  rw [ite_eq_right h2ne0, ite_eq_left rfl]
  dsimp only [lift]
  rw [Std.bind_ok, Std.bind_ok]
  have h2sub1 : Std.U32.wrapping_sub 2#u32 1#u32 = 1#u32 := by
    apply UScalar.eq_of_val_eq; exact u32_wrapping_sub_one_val 2#u32 h2ne0
  have hcast1 : UScalar.cast .Usize 1#u32 = 1#usize := by
    apply UScalar.eq_of_val_eq; exact u32_cast_usize_val_sc w64 1#u32
  rw [h2sub1, hcast1]
  have h1lt_tail : (1#usize : Std.Usize) < Slice.len e2.name_keys.tail.slice := by
    change 1 < e2.name_keys.tail.val.length; rw [htail2]; decide
  rw [ite_eq_left h1lt_tail]
  have h1lt_val : (1#usize).val < e2.name_keys.tail.slice.val.length := h1lt_tail
  have hget1 : Slice.index_usize e2.name_keys.tail.slice 1#usize = .ok (.Str 0#u32 part) := by
    rw [slice_index_usize_ok_sc e2.name_keys.tail.slice 1#usize h1lt_val]
    congr 1
    have hval_eq : e2.name_keys.tail.slice.val = [.Root, .Str 0#u32 part] := htail2
    have h1v : (1#usize).val = 1 := rfl
    simp only [hval_eq, h1v]; rfl
  rw [hget1]
  simp only [Std.bind_ok, ↓reduceIte, alloc.sync.Arc.as_ref]
  have heq_str : Str.Insts.CoreCmpPartialEqStr.eq part part = .ok true := by
    simp [Str.Insts.CoreCmpPartialEqStr.eq]
  rw [heq_str]
  simp only [Std.bind_ok, ↓reduceIte]
  cases e2; simp at hcni2_eq; subst hcni2_eq; rfl

private theorem compact_skip_root_slot_step (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} {cni : Kernel.env.CompactNameIntern} {mask : Std.Usize}
    {h : Std.U32} {res : Std.U32 × Kernel.env.Environment × String}
    (h0_lt : (0#usize).val < cni.slots.val.length)
    (hc0 : cni.slots.val[(0#usize).val]'h0_lt = (0#u32, 1#u32))
    (h0_tail : 0 < e.name_keys.tail.val.length)
    (ht0 : e.name_keys.tail.val[0]'h0_tail = .Root)
    (hnext0 : Std.Usize.wrapping_add 0#usize 1#usize &&& mask = 1#usize)
    (hcont : Kernel.env.Environment.str_name_in_loop (toStr "compact_name_sample")
      (fun replacement => some (replacement.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      0#u32 "" false cni h mask 1#usize e.name_keys.tail.slice = .ok res) :
    Kernel.env.Environment.str_name_in_loop (toStr "compact_name_sample")
      (fun replacement => some (replacement.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      0#u32 "" false cni h mask 0#usize e.name_keys.tail.slice = .ok res := by
  rw [Kernel.env.Environment.str_name_in_loop.eq_def]
  rw [bind_pair_eq_sc (by rw [vec_index_usize_ok_sc cni.slots 0#usize h0_lt, hc0])]
  have h1ne0 : (1#u32 : Std.U32) ≠ 0#u32 := by decide
  rw [ite_eq_right h1ne0]
  by_cases h0h : (0#u32 : Std.U32) = h
  · rw [ite_eq_left h0h]
    dsimp only [lift]; rw [Std.bind_ok, Std.bind_ok]
    have h1sub1 : Std.U32.wrapping_sub 1#u32 1#u32 = 0#u32 := by
      apply UScalar.eq_of_val_eq; exact u32_wrapping_sub_one_val 1#u32 h1ne0
    have hcast0 : UScalar.cast .Usize 0#u32 = 0#usize := by
      apply UScalar.eq_of_val_eq; exact u32_cast_usize_val_sc w64 0#u32
    rw [h1sub1, hcast0]
    have h0lt_t : (0#usize : Std.Usize) < Slice.len e.name_keys.tail.slice := h0_tail
    rw [ite_eq_left h0lt_t]
    have hget0 : Slice.index_usize e.name_keys.tail.slice 0#usize = .ok .Root := by
      rw [slice_index_usize_ok_sc e.name_keys.tail.slice 0#usize h0_tail]
      exact congrArg Result.ok ht0
    rw [hget0, Std.bind_ok, Std.bind_ok, Std.bind_ok]
    dsimp only [lift]; rw [Std.bind_ok, Std.bind_ok, hnext0, Std.bind_ok]
    exact hcont
  · rw [ite_eq_right h0h, Std.bind_ok]
    dsimp only [lift]; rw [Std.bind_ok, Std.bind_ok, hnext0, Std.bind_ok]
    exact hcont

private theorem compact_nonempty_str_name_insert_and_hit (w64 : System.Platform.numBits = 64)
    {e1 : Kernel.env.Environment} {cni1 : Kernel.env.CompactNameIntern} {cap : Std.Usize}
    {h : Std.U32}
    (hh : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "compact_name_sample") = .ok h)
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e1.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e1.name_keys)
    (hlen_n : sessionArenaLen e1.names = 1)
    (hlen_k : sessionArenaLen e1.name_keys = 1)
    (hni : SessionMapValuesBounded e1.name_intern 1)
    (hk_blen : e1.name_keys.base.deref.len = 0#usize)
    (hk_tail : e1.name_keys.tail.val = [.Root])
    (hcni_eq : e1.compact_name_intern = some cni1)
    (hclen : cni1.len = 1#usize)
    (hcslots : cni1.slots.val = (List.replicate cap.val (0#u32, 0#u32)).set 0 (0#u32, 1#u32))
    (hcap_ge : 256 ≤ cap.val)
    (hcap_pow : ∃ k, cap.val = 2 ^ k)
    (hcap_mul : cap.val * 3 < 2 ^ 64) :
    let part := toStr "compact_name_sample"
    ∃ (e2 : Kernel.env.Environment) (cni2 : Kernel.env.CompactNameIntern),
      Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      Kernel.env.Environment.str_name_in e2 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      e2.compact_name_intern = some cni2 ∧
      cni2.len = 2#usize ∧
      cni2.slots.val.length = cap.val ∧
      sessionArenaLen e2.names = 2 ∧
      sessionArenaLen e2.name_keys = 2 ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e2.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e2.name_keys ∧
      SessionMapValuesBounded e2.name_intern 2 ∧
      OptionCompactNameInternWF e2.compact_name_intern 2 ∧
      e2.written = e1.written := by
  dsimp only
  let part := toStr "compact_name_sample"
  have hslot_wf1 : CompactNameInternSlotWF cni1 :=
    ⟨by rw [hcslots, List.length_set, List.length_replicate]; omega,
     by obtain ⟨k, hk⟩ := hcap_pow; exact ⟨k, by rw [hcslots, List.length_set, List.length_replicate, hk]⟩⟩
  have hval_wf1 : CompactNameInternValueBounded cni1 1 := by
    intro p hp hne
    rw [hcslots] at hp
    rcases mem_of_mem_set_sc hp with rfl | hmem
    · decide
    · rw [List.mem_replicate] at hmem
      exact absurd (congrArg Prod.snd hmem.2) hne
  have hlen_slots : alloc.vec.Vec.len cni1.slots = cap := by
    apply UScalar.eq_of_val_eq
    change cni1.slots.val.length = cap.val
    rw [hcslots, List.length_set, List.length_replicate]
  let mask : Std.Usize := Std.Usize.wrapping_sub cap 1#usize
  let slot0 : Std.Usize := (UScalar.cast .Usize h) &&& mask
  have hslot0_lt : slot0.val < cap.val := usize_and_mask_lt w64 (UScalar.cast .Usize h) cap (by omega)
  have htail_nk : Kernel.verified_arena.Arena.unfrozen_tail e1.name_keys = .ok e1.name_keys.tail.slice := by
    unfold Kernel.verified_arena.Arena.unfrozen_tail Kernel.storage.Base.is_empty
    dsimp only [lift]
    simp only [Std.bind_ok, hk_blen, decide_true, ↓reduceIte, alloc.vec.Vec.as_slice]
  have hwf_from_ins : ∀ {e2 : Kernel.env.Environment},
      Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") →
      sessionArenaLen e2.names = 2 →
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e2.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e2.name_keys ∧
      SessionMapValuesBounded e2.name_intern 2 ∧
      OptionCompactNameInternWF e2.compact_name_intern 2 ∧
      e2.written = e1.written := by
    intro e2 hins hlen2
    obtain ⟨_, _, _, hn2, hk2, hni2, hcni2, hwr2⟩ :=
      env_str_name_in_session_wf w64 hnames hkeys (by rw [hlen_k, hlen_n]) (by omega)
        (by rw [hlen_n]; exact hni) (by rw [hcni_eq, hlen_n]; exact ⟨hslot_wf1, hval_wf1⟩) hins
    rw [hlen2] at hni2 hcni2
    exact ⟨hn2, hk2, hni2, hcni2, hwr2⟩
  by_cases hs0 : slot0 = 0#usize
  · have h1_lt : (1#usize).val < cni1.slots.val.length := by
      change 1 < cni1.slots.val.length
      rw [hcslots, List.length_set, List.length_replicate]; omega
    have hc1_zero : cni1.slots.val[(1#usize).val]'h1_lt = (0#u32, 0#u32) := by simp [hcslots]
    obtain ⟨e2, cni2, hloop1, hcni2_eq, hclen2, hcslots2, hnk2_b, hnk2_t, hlen_n2, hlen_k2, hwr2⟩ :=
      compact_direct_slot_write_step w64 (mask := mask) (slotIdx := 1#usize) (h := h)
        hnames hlen_n hk_blen hk_tail hclen hlen_slots hcap_ge hcap_mul h1_lt hc1_zero
    have h0_lt : (0#usize).val < cni1.slots.val.length := by
      change 0 < cni1.slots.val.length
      rw [hcslots, List.length_set, List.length_replicate]; omega
    have hc0_root : cni1.slots.val[(0#usize).val]'h0_lt = (0#u32, 1#u32) := by simp [hcslots]
    have hnext0 : Std.Usize.wrapping_add 0#usize 1#usize &&& mask = 1#usize := by
      apply UScalar.eq_of_val_eq
      have hadd01 : (Std.Usize.wrapping_add 0#usize 1#usize).val = 1 :=
        usize_wrapping_add_val_sc w64 0#usize 1#usize (by decide)
      have h1v : (1#usize).val = 1 := rfl
      have hmask_val : mask.val = cap.val - 1 := usize_wrapping_sub_val_sc w64 cap 1#usize (by omega)
      have hmask_odd : mask.val % 2 = 1 := by
        obtain ⟨k, hk⟩ := hcap_pow
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          rw [hk'] at hk; omega
        have heven : cap.val % 2 = 0 := by
          rw [hk, show k = (k - 1) + 1 by omega, Nat.pow_succ]; omega
        omega
      change ((Std.Usize.wrapping_add 0#usize 1#usize).bv &&& mask.bv).toNat = 1
      rw [BitVec.toNat_and]
      change (Std.Usize.wrapping_add 0#usize 1#usize).val &&& mask.val = 1
      rw [hadd01, show 1 &&& mask.val = mask.val % 2 by rw [Nat.and_comm, Nat.and_one_is_mod]]
      omega
    have hins : Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") := by
      rw [str_name_in_compact_eq_sc hcni_eq hh htail_nk, hlen_slots]
      change Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni1))
        e1.decls e1.names e1.name_map e1.name_keys e1.name_intern e1.checking_cache
        e1.decls_ledger e1.names_ledger e1.last_label e1.saved_decls_undo e1.written
        0#u32 "" false cni1 h mask slot0 e1.name_keys.tail.slice = .ok (1#u32, e2, "")
      rw [hs0]
      exact compact_skip_root_slot_step w64 h0_lt hc0_root (by rw [hk_tail]; decide)
        (by simp [hk_tail]) hnext0 hloop1
    have hhit : Kernel.env.Environment.str_name_in e2 0#u32 part "" false = .ok (1#u32, e2, "") := by
      have hlen_slots2 : alloc.vec.Vec.len cni2.slots = cap := by
        apply UScalar.eq_of_val_eq
        change cni2.slots.val.length = cap.val
        rw [hcslots2, List.length_set, hcslots, List.length_set, List.length_replicate]
      have htail_nk2 : Kernel.verified_arena.Arena.unfrozen_tail e2.name_keys = .ok e2.name_keys.tail.slice := by
        unfold Kernel.verified_arena.Arena.unfrozen_tail Kernel.storage.Base.is_empty
        dsimp only [lift]
        simp only [Std.bind_ok, hnk2_b, hk_blen, decide_true, ↓reduceIte, alloc.vec.Vec.as_slice]
      rw [str_name_in_compact_eq_sc hcni2_eq hh htail_nk2, hlen_slots2]
      change Kernel.env.Environment.str_name_in_loop part (fun replacement => some (replacement.getD cni2))
        e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
        e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
        0#u32 "" false cni2 h mask slot0 e2.name_keys.tail.slice = .ok (1#u32, e2, "")
      have h0_lt2 : (0#usize).val < cni2.slots.val.length := by rw [hcslots2, List.length_set]; exact h0_lt
      have h1_lt2 : (1#usize).val < cni2.slots.val.length := by rw [hcslots2, List.length_set]; exact h1_lt
      have hc2_0 : cni2.slots.val[(0#usize).val]'h0_lt2 = (0#u32, 1#u32) := by
        simp only [hcslots2]; rw [List.getElem_set_ne (by decide)]; exact hc0_root
      have hc2_1 : cni2.slots.val[(1#usize).val]'h1_lt2 = (h, 2#u32) := by
        simp only [hcslots2]; rw [List.getElem_set_self]
      rw [hs0]
      exact compact_skip_root_slot_step w64 h0_lt2 hc2_0 (by rw [hnk2_t]; decide)
        (by simp [hnk2_t]) hnext0 (compact_occupied_slot_hit_step w64 h1_lt2 hc2_1 hcni2_eq hnk2_t)
    obtain ⟨hn2, hk2, hni2, hcni2_wf, _⟩ := hwf_from_ins hins hlen_n2
    exact ⟨e2, cni2, hins, hhit, hcni2_eq, hclen2,
      by rw [hcslots2, List.length_set, hcslots, List.length_set, List.length_replicate],
      hlen_n2, hlen_k2, hn2, hk2, hni2, hcni2_wf, hwr2⟩
  · have hs0_ne0 : 0 ≠ slot0.val := fun heq => hs0 (UScalar.eq_of_val_eq heq.symm)
    have hs0_lt_cni : slot0.val < cni1.slots.val.length := by
      rw [hcslots, List.length_set, List.length_replicate]; exact hslot0_lt
    have hcs0_zero : cni1.slots.val[slot0.val]'hs0_lt_cni = (0#u32, 0#u32) := by
      simp [hcslots]; rw [List.getElem_set_ne hs0_ne0]; simp
    obtain ⟨e2, cni2, hloop0, hcni2_eq, hclen2, hcslots2, hnk2_b, hnk2_t, hlen_n2, hlen_k2, hwr2⟩ :=
      compact_direct_slot_write_step w64 (mask := mask) (slotIdx := slot0) (h := h)
        hnames hlen_n hk_blen hk_tail hclen hlen_slots hcap_ge hcap_mul hs0_lt_cni hcs0_zero
    have hins : Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") := by
      rw [str_name_in_compact_eq_sc hcni_eq hh htail_nk, hlen_slots]
      exact hloop0
    have hhit : Kernel.env.Environment.str_name_in e2 0#u32 part "" false = .ok (1#u32, e2, "") := by
      have hlen_slots2 : alloc.vec.Vec.len cni2.slots = cap := by
        apply UScalar.eq_of_val_eq
        change cni2.slots.val.length = cap.val
        rw [hcslots2, List.length_set, hcslots, List.length_set, List.length_replicate]
      have htail_nk2 : Kernel.verified_arena.Arena.unfrozen_tail e2.name_keys = .ok e2.name_keys.tail.slice := by
        unfold Kernel.verified_arena.Arena.unfrozen_tail Kernel.storage.Base.is_empty
        dsimp only [lift]
        simp only [Std.bind_ok, hnk2_b, hk_blen, decide_true, ↓reduceIte, alloc.vec.Vec.as_slice]
      rw [str_name_in_compact_eq_sc hcni2_eq hh htail_nk2, hlen_slots2]
      have hs0_lt2 : slot0.val < cni2.slots.val.length := by rw [hcslots2, List.length_set]; exact hs0_lt_cni
      have hc2_s0 : cni2.slots.val[slot0.val]'hs0_lt2 = (h, 2#u32) := by
        simp only [hcslots2]; rw [List.getElem_set_self]
      exact compact_occupied_slot_hit_step w64 hs0_lt2 hc2_s0 hcni2_eq hnk2_t
    obtain ⟨hn2, hk2, hni2, hcni2_wf, _⟩ := hwf_from_ins hins hlen_n2
    exact ⟨e2, cni2, hins, hhit, hcni2_eq, hclen2,
      by rw [hcslots2, List.length_set, hcslots, List.length_set, List.length_replicate],
      hlen_n2, hlen_k2, hn2, hk2, hni2, hcni2_wf, hwr2⟩

/-- Concrete compact-on witness for the **unsized** one-shot CLI path (`parse.Input.begin_read`
with `size = none`, `drop_ingest = true`, `self.transaction = none`):
starting from any fresh `Kernel.parse.Input.new threads = .ok s0` and any explicit
`CompactNameIntern.hash_str` success witness `hhash` (parametric in the returned hash value `h`,
since primitive `Hash::hash` methods are boundary axioms in `KernelModel.HashExternal`; no new
axioms), proves that:
1. `Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize` concretely returns
   `.ok e1` with `e1.compact_name_intern = some cni1` (512 slots, `cni1.len = 1`) and
   `SessionCoreWF { s0 with env := e1 }`;
2. Inserting the nonempty name `"compact_name_sample"` under root `0` via `str_name_in` (the
   one-shot CLI `track_all_displays = false` path) concretely returns `.ok (1#u32, e2, "")` via
   the direct slot write branch, with `e2.compact_name_intern = some cni2`, `cni2.len = 2`,
   `sessionArenaLen e2.names = 2`, `sessionArenaLen e2.name_keys = 2`,
   `SessionCoreWF { s0 with env := e2 }`, and safe lookup of handle `1#u32` in `e2.names`;
3. A subsequent `str_name_in` lookup of `"compact_name_sample"` against `e2` concretely hits the
   occupied compact slot and returns `.ok (1#u32, e2, "")`. -/
theorem control_cli_unsized_compact_init_and_nonempty_name_insert
    (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok s0)
    {h : Std.U32}
    (hhash : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "compact_name_sample") = .ok h) :
    let part := toStr "compact_name_sample"
    ∃ (e1 e2 : Kernel.env.Environment)
      (cni1 cni2 : Kernel.env.CompactNameIntern) (disp : alloc.sync.Arc Str),
      Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize = .ok e1 ∧
      e1.compact_name_intern = some cni1 ∧
      cni1.len = 1#usize ∧
      cni1.slots.val.length = 512 ∧
      SessionCoreWF { s0 with env := e1 } ∧
      Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      Kernel.env.Environment.str_name_in e2 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      e2.compact_name_intern = some cni2 ∧
      cni2.len = 2#usize ∧
      sessionArenaLen e2.names = 2 ∧
      sessionArenaLen e2.name_keys = 2 ∧
      SessionCoreWF { s0 with env := e2 } ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e2.names 1#usize = .ok disp := by
  dsimp only
  obtain ⟨hwf0, hlen0, hcl0, _, hcni0, hwr0, _, _, hd_ent, hd_fl,
    _, _, _, _, _, hk_bl, hk_fl, hk_vl, hk_tl, _, _, _⟩ := parse_input_new_session_wf w64 hnew
  obtain ⟨hn0, hk0, heq0, hpos0, hcliq0, him0, hv0, hni0, _⟩ := hwf0
  have h256v : (256#usize).val = 256 := rfl
  have h512v : (512#usize).val = 512 := rfl
  have h512_np : (256 * 2 : Nat).nextPowerOfTwo = 512 :=
    Nat.nextPowerOfTwo_eq_self ⟨9, by decide⟩
  obtain ⟨cni1, hcni1_ok, hclen1, hcslots1⟩ := compact_with_capacity_concrete_ok w64 256#usize 512#usize
    (by rw [h256v, usize_max_eq_sc w64]; decide)
    (by
      have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
      rw [h256v, h512_np, hnb]; decide)
    (by rw [h256v, h512_np, h512v]; decide) (by rw [h512v]; decide) (by rw [h512v]; decide)
  obtain ⟨n1, hn1, hn1_val⟩ := arena_len_ok_sc w64 hn0.1
  have hn1_eq : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [hn1_val, hlen0]; rfl)
  have hdecls_len : Kernel.storage.Map.impl.len Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash s0.env.decls.deref = .ok 0#usize := by
    unfold Kernel.storage.Map.impl.len
    rw [hd_fl]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len, hd_ent, List.length_nil]
    exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)
  have hm_def : ∃ m1, Kernel.storage.Map.Insts.CoreDefaultDefault.default Kernel.env.NameKey Std.U32 = .ok m1 := by
    unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ := hm_def
  let e1 : Kernel.env.Environment := { s0.env with name_intern := m1, compact_name_intern := some cni1 }
  have hen : Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize = .ok e1 := by
    unfold Kernel.env.Environment.enable_compact_name_intern
    rw [hn1, hn1_eq, Std.bind_ok, ite_eq_left rfl]
    dsimp only [lift]; rw [Std.bind_ok, hdecls_len, Std.bind_ok, ite_eq_left rfl, hcni0]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hm1, Std.bind_ok, hcni1_ok]
    rfl
  obtain ⟨hwf1, _, _⟩ := parse_input_cli_init_unsized_wf w64
    ⟨hn0, hk0, heq0, hpos0, hcliq0, him0, hv0, hni0, by rw [hcni0]; trivial⟩ hen
  obtain ⟨e2, cni2, hins, hhit, hcni2_eq, hclen2, _, hlen_n2, hlen_k2, hn2, hk2, hni2, hcni2_wf, _⟩ :=
    compact_nonempty_str_name_insert_and_hit w64 (e1 := e1) (cni1 := cni1) (cap := 512#usize) hhash
      hn0 hk0 hlen0 (by rw [heq0, hlen0]) (map_default_bounded_sc hm1)
      hk_bl hk_tl rfl hclen1 hcslots1 (by decide) ⟨9, by decide⟩ (by decide)
  have hwf2 : SessionCoreWF { s0 with env := e2 } := by
    refine ⟨hn2, hk2, by rw [hlen_k2, hlen_n2], by rw [hlen_n2]; decide,
      sessionCliqueBoundsInv_mono hcliq0 rfl (by rw [hlen0, hlen_n2]; decide),
      sessionIndexMapValuesBounded_mono (by rw [hlen0] at him0; exact him0) (by rw [hlen_n2]; decide),
      sessionMapValuesBounded_mono (by rw [hlen0] at hv0; exact hv0) (by rw [hlen_n2]; decide),
      by rw [hlen_n2]; exact hni2, by rw [hlen_n2]; exact hcni2_wf⟩
  obtain ⟨disp, hdisp⟩ := hn2.2 1#usize (by rw [hlen_n2]; decide)
  exact ⟨e1, e2, cni1, cni2, disp, hen, rfl, hclen1,
    by rw [hcslots1, List.length_set, List.length_replicate, h512v],
    hwf1, hins, hhit, hcni2_eq, hclen2, hlen_n2, hlen_k2, hwf2, hdisp⟩

/-- Concrete compact-on witness for the **sized** one-shot CLI path (`parse.Input.begin_read`
with `size = some _`, `drop_ingest = true`, calling `reserve_for_export self.env nodes false`):
starting from any fresh `Kernel.parse.Input.new threads = .ok s0` and `nodes = 100#usize`
(`names_est = 64#usize`, `decls_est = 64#usize`), under an explicit `core.mem.size_of` layout-bound
witness for the `decls` entry type (`U32 × Arc Decl`) and an explicit `CompactNameIntern.hash_str`
success witness (no new axioms; `names.tail` and `name_keys.tail` are already nonempty on fresh
`Input.new`, so `Arena.reserve` returns immediately without calling `Vec.reserve`), proves that:
1. `Kernel.env.Environment.reserve_for_export s0.env 100#usize false` concretely returns `.ok e1`
   with `e1.compact_name_intern = some cni1` (256 slots, `cni1.len = 1`) and
   `SessionCoreWF { s0 with env := e1 }`;
2. Inserting `"compact_name_sample"` via `str_name_in` concretely returns `.ok (1#u32, e2, "")`
   via the direct slot write branch, preserving `SessionCoreWF` and safe handle-`1` lookup;
3. A subsequent `str_name_in` lookup against `e2` concretely hits the occupied compact slot and
   returns `.ok (1#u32, e2, "")`. -/
theorem control_cli_sized_compact_init_and_nonempty_name_insert
    (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok s0)
    {szDeclEntry : Std.Usize}
    (hszDecl : core.mem.size_of (Std.U32 × alloc.sync.Arc Kernel.env.Decl) = .ok szDeclEntry)
    (hszDecl_ok : 128 * (szDeclEntry.val + 1) + 16 ≤ Usize.max / 2)
    {h : Std.U32}
    (hhash : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "compact_name_sample") = .ok h) :
    let part := toStr "compact_name_sample"
    ∃ (e1 e2 : Kernel.env.Environment)
      (cni1 cni2 : Kernel.env.CompactNameIntern) (disp : alloc.sync.Arc Str),
      Kernel.env.Environment.reserve_for_export s0.env 100#usize false = .ok e1 ∧
      e1.compact_name_intern = some cni1 ∧
      cni1.len = 1#usize ∧
      cni1.slots.val.length = 256 ∧
      SessionCoreWF { s0 with env := e1 } ∧
      Kernel.env.Environment.str_name_in e1 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      Kernel.env.Environment.str_name_in e2 0#u32 part "" false = .ok (1#u32, e2, "") ∧
      e2.compact_name_intern = some cni2 ∧
      cni2.len = 2#usize ∧
      sessionArenaLen e2.names = 2 ∧
      sessionArenaLen e2.name_keys = 2 ∧
      SessionCoreWF { s0 with env := e2 } ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e2.names 1#usize = .ok disp := by
  dsimp only
  obtain ⟨hwf0, hlen0, hcl0, _, hcni0, hwr0, _, _, hd_ent, hd_fl,
    hn_bl, hn_fl, hn_vl, hn_pr, hn_le, hk_bl, hk_fl, hk_vl, hk_tl, hk_pr, hk_le, hll0⟩ :=
    parse_input_new_session_wf w64 hnew
  obtain ⟨hn0, hk0, heq0, hpos0, hcliq0, him0, hv0, hni0, _⟩ := hwf0
  have h64v : (64#usize).val = 64 := rfl
  have h256v : (256#usize).val = 256 := rfl
  have h128_np : (64 * 2 : Nat).nextPowerOfTwo = 128 :=
    Nat.nextPowerOfTwo_eq_self ⟨7, by decide⟩
  obtain ⟨cni1, hcni1_ok, hclen1, hcslots1⟩ := compact_with_capacity_concrete_ok w64 64#usize 256#usize
    (by rw [h64v, usize_max_eq_sc w64]; decide)
    (by
      have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
      rw [h64v, h128_np, hnb]; decide)
    (by rw [h64v, h128_np, h256v]; decide) (by rw [h256v]) (by rw [h256v]; decide)
  obtain ⟨n1, hn1, hn1_val⟩ := arena_len_ok_sc w64 hn0.1
  have hn1_eq : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [hn1_val, hlen0]; rfl)
  have hdecls_len : Kernel.storage.Map.impl.len Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash s0.env.decls.deref = .ok 0#usize := by
    unfold Kernel.storage.Map.impl.len
    rw [hd_fl]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len, hd_ent, List.length_nil]
    exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)
  have hres_nm : Kernel.verified_arena.Arena.reserve s0.env.names 64#usize = .ok s0.env.names := by
    unfold Kernel.verified_arena.Arena.reserve
    rw [hn_pr]; simp only [Bool.false_eq_true, ↓reduceIte]
    have htail_len : s0.env.names.tail.val.length = 1 := by
      have : s0.env.names.base.deref.len.val + s0.env.names.tail.val.length = 1 := hlen0
      rw [hn_bl] at this; simpa using this
    have hne : alloc.vec.Vec.is_empty alloc.alloc.Global s0.env.names.tail = .ok false := by
      unfold alloc.vec.Vec.is_empty
      have hnnil : s0.env.names.tail.val ≠ [] := by
        intro hnil; rw [hnil] at htail_len; simp at htail_len
      simp [hnnil]
    rw [hne, Std.bind_ok]; rfl
  have hres_nk : Kernel.verified_arena.Arena.reserve s0.env.name_keys 64#usize = .ok s0.env.name_keys := by
    unfold Kernel.verified_arena.Arena.reserve
    rw [hk_pr]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : alloc.vec.Vec.is_empty alloc.alloc.Global s0.env.name_keys.tail = .ok false := by
      unfold alloc.vec.Vec.is_empty; simp [hk_tl]
    rw [hne, Std.bind_ok]; rfl
  have hm_def : ∃ m1, Kernel.storage.Map.Insts.CoreDefaultDefault.default Kernel.env.NameKey Std.U32 = .ok m1 := by
    unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ := hm_def
  let eMid : Kernel.env.Environment := { s0.env with name_intern := m1, compact_name_intern := some cni1 }
  have hen64 : Kernel.env.Environment.enable_compact_name_intern s0.env 64#usize = .ok eMid := by
    unfold Kernel.env.Environment.enable_compact_name_intern
    rw [hn1, hn1_eq, Std.bind_ok, ite_eq_left rfl]
    dsimp only [lift]; rw [Std.bind_ok, hdecls_len, Std.bind_ok, ite_eq_left rfl, hcni0]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hm1, Std.bind_ok, hcni1_ok]
    rfl
  have hdm_ok : ∃ dm_back,
      Kernel.env.Environment.decls_mut eMid = .ok (s0.env.decls.deref, dm_back) ∧
      (dm_back s0.env.decls.deref).names = eMid.names ∧
      (dm_back s0.env.decls.deref).name_keys = eMid.name_keys ∧
      (dm_back s0.env.decls.deref).name_intern = eMid.name_intern ∧
      (dm_back s0.env.decls.deref).compact_name_intern = eMid.compact_name_intern ∧
      (dm_back s0.env.decls.deref).written = eMid.written := by
    unfold Kernel.env.Environment.decls_mut
    have hfl_mid : Kernel.env.fresh_label eMid.last_label = .ok (2#u64, 2#u64) := by
      unfold Kernel.env.fresh_label
      have hll_mid : eMid.last_label = 1#u64 := hll0
      have hchk : Std.U64.checked_add 1#u64 1#u64 = some 2#u64 := by
        have hspec := U64.checked_add_bv_spec 1#u64 1#u64
        cases hc : Std.U64.checked_add 1#u64 1#u64 with
        | none =>
          rw [hc] at hspec
          have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
          have h1v : (1#u64 : Std.U64).val = 1 := rfl
          omega
        | some z =>
          rw [hc] at hspec; congr 1; apply UScalar.eq_of_val_eq; exact hspec.2.1
      dsimp only [lift]
      rw [hll_mid, hchk, Std.bind_ok]
      unfold core.option.Option.expect
      simp only [Result.ofOption, Std.bind_ok]
    rw [bind_pair_eq_sc hfl_mid]
    have hmk : alloc.sync.Arc.make_mut
        (Kernel.core.clone.CloneToUninit.Blanket
          (Kernel.storage.Map.Insts.CoreCloneClone core.clone.CloneU32 (core.clone.CloneArc Kernel.env.Decl)))
        Kernel.alloc.alloc'.Global.Insts.CoreAllocAllocatorClone eMid.decls =
        .ok (s0.env.decls.deref, fun y => y) := rfl
    rw [bind_pair_eq_sc hmk]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨dm_back, hdm, hdm_n, hdm_k, hdm_ni, hdm_cni, hdm_w⟩ := hdm_ok
  have hres_decls : Kernel.storage.Map.reserve Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash s0.env.decls.deref 64#usize = .ok s0.env.decls.deref := by
    unfold Kernel.storage.Map.reserve std.collections.hash.map.HashMap.reserve
    rw [hszDecl, Std.bind_ok]
    have hneeded : s0.env.decls.deref.local.contents.entries.length + (64#usize).val = 64 := by
      rw [hd_ent, h64v]; rfl
    have hle64 : 64 ≤ Usize.max / 2 := by rw [usize_max_eq_sc w64]; decide
    have hmul64 : 64 * (szDeclEntry.val + 1) ≤ Usize.max / 2 := by omega
    dsimp only
    rw [hneeded]
    simp only [hle64, hmul64, and_self, ↓reduceIte, Std.bind_ok]
  let e1 := dm_back s0.env.decls.deref
  have hres_exp : Kernel.env.Environment.reserve_for_export s0.env 100#usize false = .ok e1 := by
    unfold Kernel.env.Environment.reserve_for_export
    rw [hn1, hn1_eq, Std.bind_ok]
    have hng1 : ¬ ((1#usize : Std.Usize) > 1#usize) := by decide
    rw [ite_eq_right hng1]
    dsimp only [lift]; rw [Std.bind_ok, hdecls_len, Std.bind_ok]
    have hng0 : ¬ ((0#usize : Std.Usize) > 0#usize) := by decide
    rw [ite_eq_right hng0]
    have h100v : (100#usize).val = 100 := rfl
    have h24v : (24#usize).val = 24 := rfl
    have h128v : (128#usize).val = 128 := rfl
    have hdiv1 : (100#usize / 24#usize : Result Std.Usize) = .ok 4#usize := by
      have hne : (24#usize : Std.Usize).val ≠ 0 := by rw [h24v]; decide
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 100#usize) (y := 24#usize) hne
      rw [hq]; congr 1; apply UScalar.eq_of_val_eq; rw [hqv, h100v, h24v]; rfl
    have hdiv2 : (100#usize / 128#usize : Result Std.Usize) = .ok 0#usize := by
      have hne : (128#usize : Std.Usize).val ≠ 0 := by rw [h128v]; decide
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 100#usize) (y := 128#usize) hne
      rw [hq]; congr 1; apply UScalar.eq_of_val_eq; rw [hqv, h100v, h128v]; rfl
    rw [hdiv1, Std.bind_ok, Std.bind_ok, hdiv2, Std.bind_ok, Std.bind_ok]
    have hmax1 : core.cmp.impls.OrdUsize.max 4#usize 64#usize = 64#usize := by
      apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdUsize.max_val]; rfl
    have hmax2 : core.cmp.impls.OrdUsize.max 0#usize 64#usize = 64#usize := by
      apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdUsize.max_val]; rfl
    rw [hmax1, hmax2, hres_nm, Std.bind_ok, hres_nk, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hen64, Std.bind_ok, bind_pair_eq_sc hdm, hres_decls, Std.bind_ok]
  have hwf1 : SessionCoreWF { s0 with env := e1 } := by
    obtain ⟨hn1', hk1', hw1', hni1', hcni1', _⟩ :=
      env_reserve_for_export_wf w64 hn0 hni0 (by rw [hcni0]; trivial) hres_exp
    refine ⟨hn1' ▸ hn0, hk1' ▸ hk0, by rw [hn1', hk1', heq0], by rw [hn1']; exact hpos0,
      sessionCliqueBoundsInv_mono hcliq0 rfl (by rw [hn1']),
      by rw [hn1']; exact him0, by rw [hn1']; exact hv0, hni1', hcni1'⟩
  have he1_nk_eq : e1.name_keys = s0.env.name_keys := hdm_k
  have he1_nm_eq : e1.names = s0.env.names := hdm_n
  obtain ⟨e2, cni2, hins, hhit, hcni2_eq, hclen2, _, hlen_n2, hlen_k2, hn2, hk2, hni2, hcni2_wf, _⟩ :=
    compact_nonempty_str_name_insert_and_hit w64 (e1 := e1) (cni1 := cni1) (cap := 256#usize) hhash
      (he1_nm_eq ▸ hn0) (he1_nk_eq ▸ hk0) (by rw [he1_nm_eq, hlen0]) (by rw [he1_nk_eq, heq0, hlen0])
      (by rw [hdm_ni]; exact map_default_bounded_sc hm1)
      (by rw [he1_nk_eq]; exact hk_bl) (by rw [he1_nk_eq]; exact hk_tl)
      hdm_cni hclen1 hcslots1 (by decide) ⟨8, by decide⟩ (by decide)
  have hwf2 : SessionCoreWF { s0 with env := e2 } := by
    refine ⟨hn2, hk2, by rw [hlen_k2, hlen_n2], by rw [hlen_n2]; decide,
      sessionCliqueBoundsInv_mono hcliq0 rfl (by rw [hlen0, hlen_n2]; decide),
      sessionIndexMapValuesBounded_mono (by rw [hlen0] at him0; exact him0) (by rw [hlen_n2]; decide),
      sessionMapValuesBounded_mono (by rw [hlen0] at hv0; exact hv0) (by rw [hlen_n2]; decide),
      by rw [hlen_n2]; exact hni2, by rw [hlen_n2]; exact hcni2_wf⟩
  obtain ⟨disp, hdisp⟩ := hn2.2 1#usize (by rw [hlen_n2]; decide)
  exact ⟨e1, e2, cni1, cni2, disp, hres_exp, hdm_cni, hclen1,
    by rw [hcslots1, List.length_set, List.length_replicate, h256v],
    hwf1, hins, hhit, hcni2_eq, hclen2, hlen_n2, hlen_k2, hwf2, hdisp⟩

end LeapRefinement.Reader
