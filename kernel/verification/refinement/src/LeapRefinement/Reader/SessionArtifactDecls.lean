module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.CliqueBounds
public import LeapRefinement.Reader.SessionDecl
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionInputBacking
public import LeapRefinement.Reader.SessionDeclareComp
public import LeapRefinement.Reader.SessionDeclareBackends
public import LeapRefinement.Reader.SessionIndexRollback
import all Aeneas.Std.Alloc.Vec.IntoIter

/-!
# Artifact Declaration Composition (`artifact::decls`)

Proves session handle-bound, row/directory alignment, and `SessionDeclareInv` preservation
across the artifact declaration directory and block-replay routines:

- Row/directory length-alignment and handle-bound predicates `ArtifactDeclsRowsBounded` and
  `ArtifactDirectoryAligned`, with monotonicity under arena growth.
- Directory phase (`parse.views.Input.artifact_has_copy_component`,
  `parse.artifact.decls.Directory.read_block`, `parse.artifact.decls.read_directory`): derives
  display-name bounds from `SessionArenaBackingWF input.env.name_keys`, derives internal-name
  bounds across both `generated` (`env.str_name`) and non-`generated`
  (`replay_declaration_name`) paths, establishes row-length alignment and block-size sum
  completeness on `Ok`, and characterizes all `Err` exits.
- Declaration lookup and quotient replay (`parse.artifact.decls.BlockReader.declaration`,
  `quotient.check_replayed`): exact lookup of `decl.name` in `rows.declarations` and
  `SessionDeclareInv` with `views` preservation across `Ok` and all 7 inner `Err` exits.
- Block replay (`parse.artifact.decls.BlockReader.read_block`,
  `parse.artifact.decls.read_blocks`): membership-based bound transport from `rows.declarations`
  and `directory.display` into `register_artifact_declaration` across both the partial-recheck
  (`mutual_definitions` + `enumerate`) and normal (`reverse` + `pop` + `insert_decl`) loops,
  covering every `Ok` and partial `Err` exit in `SessionDeclareInv`.

Caller premises owed by broader replay (`parse.artifact.arena.read_tables`,
`parse.artifact.arena.read_terms`, `parse.artifact.replay`, `import_hashed_artifact`, and
frozen/image loading):
- `parse_artifact_decls_read_directory_inv` requires `rows.declarations.val = []`.
- `parse_artifact_decls_block_reader_read_block_inv` and `parse_artifact_decls_read_blocks_inv`
  require `ArtifactDeclsRowsBounded rows directory (sessionArenaLen input.env.names)`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Alignment and Boundedness Predicates -/

/-- Row-level length alignment and name-arena boundedness between `rows.declarations` and
`directory.display` against logical name-arena length `envLen`. Preserved across every
normal return (`Ok` and `Err`) of `Directory.read_block` and sufficient for `read_blocks`. -/
def ArtifactDeclsRowsBounded
    (rows : Kernel.parse.artifact.arena.Rows)
    (dir : Kernel.parse.artifact.decls.Directory)
    (envLen : Nat) : Prop :=
  rows.declarations.val.length = dir.display.val.length ∧
  (∀ n ∈ rows.declarations.val, n.val < envLen) ∧
  (∀ d ∈ dir.display.val, d.val < envLen)

/-- Complete directory alignment: row-level length alignment and boundedness plus block-table
length agreement and block-size sum equality with `rows.declarations.val.length`. Established
on every `Ok` return of `Directory.read_block` and `read_directory`. -/
def ArtifactDirectoryAligned
    (rows : Kernel.parse.artifact.arena.Rows)
    (dir : Kernel.parse.artifact.decls.Directory)
    (envLen : Nat) : Prop :=
  ArtifactDeclsRowsBounded rows dir envLen ∧
  dir.groups.val.length = dir.sizes.val.length ∧
  (dir.sizes.val.map UScalar.val).sum = rows.declarations.val.length

/-- `ArtifactDeclsRowsBounded` is monotonic in the logical name-arena length. -/
theorem artifactDeclsRowsBounded_mono
    {rows : Kernel.parse.artifact.arena.Rows}
    {dir : Kernel.parse.artifact.decls.Directory}
    {len1 len2 : Nat}
    (hle : len1 ≤ len2)
    (h : ArtifactDeclsRowsBounded rows dir len1) :
    ArtifactDeclsRowsBounded rows dir len2 :=
  ⟨h.1, fun n hn => Nat.lt_of_lt_of_le (h.2.1 n hn) hle,
    fun d hd => Nat.lt_of_lt_of_le (h.2.2 d hd) hle⟩

/-- `ArtifactDirectoryAligned` is monotonic in the logical name-arena length. -/
theorem artifactDirectoryAligned_mono
    {rows : Kernel.parse.artifact.arena.Rows}
    {dir : Kernel.parse.artifact.decls.Directory}
    {len1 len2 : Nat}
    (hle : len1 ≤ len2)
    (h : ArtifactDirectoryAligned rows dir len1) :
    ArtifactDirectoryAligned rows dir len2 :=
  ⟨artifactDeclsRowsBounded_mono hle h.1, h.2.1, h.2.2⟩

/-! ## Section 2: Private Vector, Iterator, and Invariant Lifting Helpers -/

private theorem vec_push_val_sad {T : Type _} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem vec_index_getElem_sad {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    ∃ hlt : i.val < v.val.length, x = v.val[i.val]'hlt := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Slice.index_usize at h
  cases hget : v.slice.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h
    obtain ⟨hlt, hy⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hlt, hy.symm⟩

private theorem vec_index_ok_sad {T : Type _} [Inhabited T] {v : alloc.vec.Vec T}
    {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    i.val < v.val.length ∧ x = v.val[i.val]! := by
  obtain ⟨hlt, hx⟩ := vec_index_getElem_sad h
  exact ⟨hlt, hx.trans (getElem!_pos v.val i.val hlt).symm⟩

private theorem vec_index_mem_sad {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    x ∈ v.val := by
  obtain ⟨hlt, rfl⟩ := vec_index_getElem_sad h
  exact List.getElem_mem hlt

private theorem vec_pop_some_sad {T : Type _} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some x, v')) :
    x ∈ v.val ∧ ∀ y ∈ v'.val, y ∈ v.val := by
  unfold alloc.vec.Vec.pop at h
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨hlast, rfl⟩
  refine ⟨List.mem_of_getLast? hlast, fun y hy => ?_⟩
  simp only [alloc.vec.Vec.from_val] at hy
  exact List.mem_of_mem_take hy

private theorem vec_deref_mut_reverse_val_sad {T : Type _} (v : alloc.vec.Vec T) :
    ((alloc.vec.Vec.deref_mut v).2
      (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut v).1)).val = v.val.reverse := by
  simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse, Slice.from_val]

private def sliceRest_sad {T : Type _} (it : core.slice.iter.Iter T) : List T :=
  it.slice.val.drop it.i

private theorem slice_iter_next_rest_sad {T : Type _} {it it' : core.slice.iter.Iter T}
    {o : Option T} (h : core.slice.iter.IteratorSliceIter.next it = .ok (o, it')) :
    o = (sliceRest_sad it).head? ∧ sliceRest_sad it' = (sliceRest_sad it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hlt
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hlt' : it.i < it.slice.val.length := hlt
    have hdrop : sliceRest_sad it = it.slice.val[it.i]'hlt' :: it.slice.val.drop (it.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop]
    exact ⟨rfl, rfl⟩
  · rename_i hge
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hnil : sliceRest_sad it = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
    rw [hnil]
    exact ⟨rfl, rfl⟩

private theorem map_next_vals_sad {T F B : Type} {inst : core.ops.function.FnMut F T B}
    {g : T → B} (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = .ok (g x, c'))
    {m m' : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {o : Option B}
    (h : core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) inst m = .ok (o, m')) :
    o = ((sliceRest_sad m.iter).map g).head? ∧
    sliceRest_sad m'.iter = (sliceRest_sad m.iter).tail := by
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.mapIterator, StdModel.mapNext] at h
  obtain ⟨⟨item, it1⟩, hit, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_iter_next_rest_sad hit
  rcases hs : sliceRest_sad m.iter with _ | ⟨x, xs⟩
  · rw [hs] at ho hrest; subst ho
    cases Result.ok_injective h
    exact ⟨rfl, hrest⟩
  · rw [hs] at ho hrest; subst ho
    obtain ⟨⟨y, f1⟩, hy, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨c', hc'⟩ := hg m.f x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy.symm.trans hc'))
    exact ⟨rfl, hrest⟩

private theorem iterToList_map_sad {T F B : Type} {inst : core.ops.function.FnMut F T B}
    {g : T → B} (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = .ok (g x, c')) :
    ∀ (xs : List T) (m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F) (acc out : List B),
      sliceRest_sad m.iter = xs →
      alloc.vec.FromIteratorVec.iterToList
        (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter T) inst) m acc = .ok out →
      out = acc.reverse ++ xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro m acc out hxs h
    rw [alloc.vec.FromIteratorVec.iterToList] at h
    obtain ⟨⟨o, m'⟩, hn, h1⟩ := bind_eq_ok h
    obtain ⟨ho, _⟩ := map_next_vals_sad hg hn
    rw [hxs] at ho
    subst ho
    cases Result.ok_injective h1
    simp
  | cons x xs ih =>
    intro m acc out hxs h
    rw [alloc.vec.FromIteratorVec.iterToList] at h
    obtain ⟨⟨o, m'⟩, hn, h1⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := map_next_vals_sad hg hn
    rw [hxs] at ho hrest
    subst ho
    have hrec := ih m' (g x :: acc) out hrest h1
    simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem collect_map_slice_sad {T F B : Type} {inst : core.ops.function.FnMut F T B}
    {g : T → B} (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = .ok (g x, c'))
    {m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {out : alloc.vec.Vec B}
    (h : core.iter.traits.iterator.Iterator.collect.default
      (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter T) inst)
      (core.iter.traits.collect.FromIteratorVec B) m = .ok out) :
    out.val = (sliceRest_sad m.iter).map g := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, Std.bind_ok] at h
  obtain ⟨list, hl, h1⟩ := bind_eq_ok h
  have hlist := iterToList_map_sad hg (sliceRest_sad m.iter) m [] list rfl hl
  split at h1
  · cases Result.ok_injective h1
    simpa [alloc.vec.Vec.from_val] using hlist
  · simp at h1

private theorem enumerate_into_iter_next_some_sad {T : Type}
    {it it' : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter T)}
    {i : Std.Usize} {x : T}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorVecIntoIter T) it = .ok (some (i, x), it')) :
    it.iter.val = x :: it'.iter.val := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨opt, inner'⟩, hinner, h⟩ := bind_eq_ok h
  cases opt with
  | none => cases (Prod.mk.inj (Result.ok_injective h)).1
  | some a =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨hopt, rfl⟩
    rcases Option.some.inj hopt with ⟨rfl, rfl⟩
    unfold core.iter.traits.iterator.IteratorVecIntoIter
      alloc.vec.into_iter.IteratorIntoIter.next at hinner
    dsimp only at hinner
    split at hinner
    · cases (Prod.mk.inj (Result.ok_injective hinner)).1
    · rename_i hd tl hval
      rcases Prod.mk.inj (Result.ok_injective hinner) with ⟨ha, rfl⟩
      cases ha
      simpa [alloc.vec.Vec.from_val] using hval

private theorem usize_wrapping_add_one_lt_sad {i n : Std.Usize} (hlt : i < n) :
    (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have hlt_val : i.val < n.val := hlt
  have hmax : n.val < 2 ^ System.Platform.numBits := n.hBounds
  change (i.val + 1) % 2 ^ System.Platform.numBits = i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Lift `Kernel.env.Environment.str_name` on `self.env` to `SessionDeclareInv`, exact
`env.written` preservation, and strict output-handle bound `< sessionArenaLen e.names`. -/
theorem env_str_name_declare_inv (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {e : Kernel.env.Environment} {pre out : Std.U32} {part : Str}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.env.Environment.str_name self.env pre part = .ok (out, e)) :
    SessionDeclareInv self { self with env := e } bounds niBounds ∧
    e.written = self.env.written ∧
    out.val < sessionArenaLen e.names := by
  have ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ := hcore
  obtain ⟨hout, hle, heqLen, hnames', hkeys', hni', hcni', hwr⟩ :=
    env_str_name_session_wf w64 h1 h2 h3 h4 h8 h9 h
  obtain ⟨hnb, hnkb⟩ := env_str_name_arena_base_eq h
  obtain ⟨hf', hcni_none, _⟩ := env_str_name_name_intern_frames hf h
  have hcore' := sessionCoreWF_of_env_step hcore hle heqLen hnames' hkeys' hni' hcni'
  have hinv' : SessionViewsCopiesInv { self with env := e } bounds :=
    session_views_copies_inv_mono (self := self) (self' := { self with env := e })
      rfl rfl rfl hle hinv
  exact ⟨⟨hcore', hnb, hnkb, hinv', hf', hcni_none, rfl, fun hw => hwr.trans hw, hle⟩, hwr, hout⟩

private theorem env_name_declare_inv_sad (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {e : Kernel.env.Environment} {s : Str} {out : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.env.Environment.name self.env s = .ok (out, e)) :
    SessionDeclareInv self { self with env := e } bounds niBounds ∧
    e.written = self.env.written := by
  have ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ := hcore
  obtain ⟨hle, heqLen, hnames', hkeys', hni', hcni', hwr⟩ :=
    env_name_session_wf w64 h1 h2 h3 h4 h8 h9 h
  obtain ⟨hnb, hnkb⟩ := env_name_arena_base_eq h
  obtain ⟨hf', hcni_none, _⟩ := env_name_name_intern_frames hf h
  have hcore' := sessionCoreWF_of_env_step hcore hle heqLen hnames' hkeys' hni' hcni'
  have hinv' : SessionViewsCopiesInv { self with env := e } bounds :=
    session_views_copies_inv_mono (self := self) (self' := { self with env := e })
      rfl rfl rfl hle hinv
  exact ⟨⟨hcore', hnb, hnkb, hinv', hf', hcni_none, rfl, fun hw => hwr.trans hw, hle⟩, hwr⟩

private theorem register_artifact_declaration_declare_inv_sad
    {self self' : Kernel.parse.Input} {declName display : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hname : declName.val < sessionArenaLen self.env.names)
    (hdisp : display.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.register_artifact_declaration self declName display = .ok self') :
    SessionDeclareInv self self' bounds niBounds := by
  obtain ⟨hcore', hinv', henv, hcl⟩ :=
    parse_views_register_artifact_declaration_inv hcore hinv hname hdisp h
  refine ⟨hcore', ?_, ?_, hinv', ?_, ?_, hcl, ?_, ?_⟩
  · rw [henv]
  · rw [henv]
  · rw [henv]; exact hf
  · intro hc; rw [henv]; exact hc
  · intro hw; rw [henv]; exact hw
  · rw [henv]

/-! ## Section 3: Directory Phase (`artifact_has_copy_component`, `Directory.read_block`, `read_directory`) -/

/-- `parse.views.Input.artifact_has_copy_component` derives `n.val < sessionArenaLen self.env.names`
from equal arena lengths and `SessionArenaBackingWF self.env.name_keys`. -/
theorem parse_views_artifact_has_copy_component_ok_lt
    {self : Kernel.parse.Input} {n : Std.U32} {b : Bool}
    (heqLen : sessionArenaLen self.env.name_keys = sessionArenaLen self.env.names)
    (hb : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.views.Input.artifact_has_copy_component self n = .ok b) :
    n.val < sessionArenaLen self.env.names := by
  unfold Kernel.parse.views.Input.artifact_has_copy_component at h
  exact parse_views_has_copy_component_ok_lt heqLen hb h

private theorem directory_read_block_rows_push_sad
    {r : Kernel.parse.artifact.arena.Rows} {d : Kernel.parse.artifact.decls.Directory}
    {v v1 : alloc.vec.Vec Std.U32} {nm disp : Std.U32} {envLen : Nat}
    (hrb : ArtifactDeclsRowsBounded r d envLen)
    (hnm : nm.val < envLen) (hdisp : disp.val < envLen)
    (hv : alloc.vec.Vec.push r.declarations nm = .ok v)
    (hv1 : alloc.vec.Vec.push d.display disp = .ok v1) :
    ArtifactDeclsRowsBounded { r with declarations := v } { d with display := v1 } envLen ∧
    v.val.length = r.declarations.val.length + 1 := by
  have hv_val := vec_push_val_sad hv
  have hv1_val := vec_push_val_sad hv1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hv_val, hv1_val, hrb.1]
  · intro n hn
    simp only [hv_val, List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact hrb.2.1 n hn
    · exact hnm
  · intro x hx
    simp only [hv1_val, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hrb.2.2 x hx
    · exact hdisp
  · simp [hv_val]

private theorem directory_read_block_s5_sad (w64 : System.Platform.numBits = 64)
    {d : Kernel.parse.artifact.decls.Directory}
    {input : Kernel.parse.Input}
    {reader2 : Kernel.parse.artifact.wire.Reader}
    {r : Kernel.parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {start index : Std.Usize} {val4 : Std.U32} {val5 : Bool}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrb : ArtifactDeclsRowsBounded r d (sessionArenaLen input.env.names))
    (hdisp_lt : val4.val < sessionArenaLen input.env.names)
    {s5 : _root_.Sum (Kernel.parse.Input × Kernel.parse.artifact.wire.Reader × Std.U32)
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
        (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
        (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
          Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global))}
    (hs5 :
      (if val5 then
        Kernel.parse.artifact.wire.Reader.u32 reader2 >>= fun (r5, reader3) =>
          (match r5 with
          | core.result.Result.Ok val6 =>
            lift (UScalar.cast .Usize val6) >>= fun parent =>
              if parent >= index then
                core.convert.IntoFrom.into
                  Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "kernel artifact name parent must precede its child") >>= fun e =>
                Result.ok (Sum.inl (core.result.Result.Err e, reader3))
              else
                lift (Std.Usize.wrapping_add start parent) >>= fun i1 =>
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  r.declarations i1 >>= fun actual_parent =>
                lift (Std.Usize.wrapping_add start parent) >>= fun i2 =>
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  d.display i2 >>= fun display_parent =>
                Kernel.env.Environment.name_key input.env val4 >>= fun nk =>
                Kernel.env.NameKey.Insts.CoreCloneClone.clone nk >>= fun nk1 =>
                (match nk1 with
                | Kernel.env.NameKey.Str «prefix» suffix =>
                  if «prefix» = display_parent then
                    lift (alloc.sync.Arc.deref suffix) >>= fun s8 =>
                    Kernel.env.Environment.str_name input.env actual_parent s8 >>= fun («name», e) =>
                    Result.ok (Sum.inr ({ input with env := e }, reader3, «name»))
                  else Result.ok (Sum.inl reader3)
                | _ => Result.ok (Sum.inl reader3)) >>= fun s7 =>
                match s7 with
                | Sum.inl reader4 =>
                  core.convert.IntoFrom.into
                    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                    (toStr "kernel artifact generated name does not extend its parent") >>= fun e =>
                  Result.ok (Sum.inl (core.result.Result.Err e, reader4))
                | Sum.inr t => Result.ok (Sum.inr t)
          | core.result.Result.Err e =>
            Result.ok (Sum.inl (core.result.Result.Err e, reader3))) >>= fun s6 =>
          match s6 with
          | Sum.inl p =>
            let (r6, reader4) := p
            Result.ok (Sum.inr (r6, d.blocks, d.arities, d.display, d.generated,
              input, reader4, r.declarations, reserved))
          | Sum.inr t => Result.ok (Sum.inl t)
      else
        Kernel.parse.views.Input.replay_declaration_name input val4 >>= fun («name», input1) =>
        Result.ok (Sum.inl (input1, reader2, «name»))) = .ok s5) :
    match s5 with
    | .inl (input1, _, nm) =>
      SessionDeclareInv input input1 bounds niBounds ∧
      input1.views.copies = input.views.copies ∧
      input1.views.copy_of = input.views.copy_of ∧
      input1.env.written = input.env.written ∧
      nm.val < sessionArenaLen input1.env.names
    | .inr (rr, _, _, v2, _, input1, _, v4, _) =>
      rr ≠ .Ok () ∧
      SessionDeclareInv input input1 bounds niBounds ∧
      input1.views.copies = input.views.copies ∧
      input1.views.copy_of = input.views.copy_of ∧
      input1.env.written = input.env.written ∧
      ArtifactDeclsRowsBounded { r with declarations := v4 }
        { d with display := v2 } (sessionArenaLen input1.env.names) := by
  cases val5 with
  | true =>
    obtain ⟨⟨r5, reader3⟩, _, hs5⟩ := bind_eq_ok hs5
    obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
    cases s6 with
    | inl p =>
      cases Result.ok_injective hs5
      have hp_err : p.1 ≠ .Ok () := by
        cases r5 with
        | Err _ =>
          cases Sum.inl.inj (Result.ok_injective hs6)
          intro hok; cases hok
        | Ok val6 =>
          obtain ⟨parent, _, hs6⟩ := bind_eq_ok hs6
          dsimp only at hs6
          by_cases hge : parent ≥ index
          · rw [ite_eq_left hge] at hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            cases Sum.inl.inj (Result.ok_injective hs6)
            intro hok; cases hok
          · rw [ite_eq_right hge] at hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            obtain ⟨s7, _, hs6⟩ := bind_eq_ok hs6
            cases s7 with
            | inl _ =>
              obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
              cases Sum.inl.inj (Result.ok_injective hs6)
              intro hok; cases hok
            | inr _ => cases Result.ok_injective hs6
      exact ⟨hp_err, sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, hrb⟩
    | inr t =>
      cases Result.ok_injective hs5
      cases r5 with
      | Err _ => cases Result.ok_injective hs6
      | Ok val6 =>
        obtain ⟨parent, _, hs6⟩ := bind_eq_ok hs6
        dsimp only at hs6
        by_cases hge : parent ≥ index
        · rw [ite_eq_left hge] at hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          cases Result.ok_injective hs6
        · rw [ite_eq_right hge] at hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨actual_parent, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨display_parent, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨nk, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨nk1, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
          cases s7 with
          | inl _ =>
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            cases Result.ok_injective hs6
          | inr t' =>
            have hteq := Sum.inr.inj (Result.ok_injective hs6)
            subst hteq
            cases nk1 with
            | Root => cases Result.ok_injective hs7
            | Num _ _ => cases Result.ok_injective hs7
            | Str pre suf =>
              dsimp only at hs7
              by_cases hpre : pre = display_parent
              · rw [ite_eq_left hpre] at hs7
                obtain ⟨s8, _, hs7⟩ := bind_eq_ok hs7
                obtain ⟨⟨nm, e⟩, hstr, hs7⟩ := bind_eq_ok hs7
                cases Sum.inr.inj (Result.ok_injective hs7)
                obtain ⟨hdi, hwr, hname_lt⟩ :=
                  env_str_name_declare_inv w64 hcore hinv hf hstr
                exact ⟨hdi, rfl, rfl, hwr, hname_lt⟩
              · rw [ite_eq_right hpre] at hs7
                cases Result.ok_injective hs7
  | false =>
    obtain ⟨⟨nm, input1⟩, hrep, hs5⟩ := bind_eq_ok hs5
    cases Result.ok_injective hs5
    obtain ⟨hc1, hnb1, hnkb1, hi1, hf1, hcni1, hcop1, hcof1, hcl1, hwr1, hle1, hname_lt⟩ :=
      parse_views_replay_declaration_name_bounded w64 hcore hinv hf hdisp_lt hrep
    exact ⟨⟨hc1, hnb1, hnkb1, hi1, hf1, hcni1, hcl1, fun hw => hwr1.trans hw, hle1⟩,
      hcop1, hcof1, hwr1, hname_lt⟩

private theorem directory_read_block_s6_sad
    {d : Kernel.parse.artifact.decls.Directory}
    {input input1 : Kernel.parse.Input}
    {reader3 : Kernel.parse.artifact.wire.Reader}
    {r : Kernel.parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : Std.U32} {provenance : Kernel.parse.artifact.manifest.Provenance}
    {val g : Kernel.parse.artifact.decls.Group}
    {val1 start index : Std.Usize} {val2 : Array Std.U8 32#usize}
    {s s1 : Slice Std.U8} {val4 nm : Std.U32} {val5 : Bool}
    {bounds niBounds : List Nat}
    (hlt : index < val1)
    (hdi1 : SessionDeclareInv input input1 bounds niBounds)
    (hcop1 : input1.views.copies = input.views.copies)
    (hcof1 : input1.views.copy_of = input.views.copy_of)
    (hwr1 : input1.env.written = input.env.written)
    (hrb1 : ArtifactDeclsRowsBounded r d (sessionArenaLen input1.env.names))
    (hgs : d.groups.val.length = d.sizes.val.length)
    (hsum : (d.sizes.val.map UScalar.val).sum = start.val + val1.val)
    (hlen_decl : r.declarations.val.length = start.val + index.val)
    (hname_lt : nm.val < sessionArenaLen input1.env.names)
    (hdisp_lt1 : val4.val < sessionArenaLen input1.env.names)
    {s6 : _root_.Sum
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
        (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
        (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
          Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global))
      (Kernel.parse.artifact.decls.Directory × Kernel.parse.Input ×
        Kernel.parse.artifact.wire.Reader × Kernel.parse.artifact.arena.Rows ×
        (std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher
          alloc.alloc.Global) × Std.U32 × Kernel.parse.artifact.manifest.Provenance ×
        Kernel.parse.artifact.decls.Group × Std.Usize × (Array Std.U8 32#usize) ×
        Std.Usize × Std.Usize × Kernel.parse.artifact.decls.Group × (Slice Std.U8) ×
        (Slice Std.U8))}
    (hs6 :
      (Kernel.parse.artifact.decls.check_relocation input1 val4 nm >>= fun r5 =>
        match r5 with
        | core.result.Result.Ok _ =>
          Kernel.env.Environment.impl.decls input1.env >>= fun m =>
          Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash
            core.cmp.EqU32
            Kernel.U32.Insts.Leap_kernelStorageStableHash
            Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
            Kernel.U32.Insts.Leap_kernelStorageStableHash
            (Kernel.core.borrow.Borrow.Blanket Std.U32)
            Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
            m nm >>= fun b1 =>
          (if b1 then
            Result.ok (Sum.inl reserved)
          else
            std.collections.hash.set.HashSet.insert
              core.cmp.EqU32 Kernel.U32.Insts.CoreHashHash
              Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              reserved nm >>= fun (b2, reserved1) =>
            if b2 then
              alloc.vec.Vec.push r.declarations nm >>= fun v =>
              alloc.vec.Vec.push d.display val4 >>= fun v1 =>
              alloc.vec.Vec.push d.generated val5 >>= fun v2 =>
              alloc.vec.Vec.push d.blocks block >>= fun v3 =>
              Kernel.parse.artifact.wire.Reader.u32 reader3 >>= fun (r6, reader4) =>
              match r6 with
              | core.result.Result.Ok val6 =>
                lift (UScalar.cast .Usize val6) >>= fun i1 =>
                alloc.vec.Vec.push d.arities i1 >>= fun v4 =>
                Kernel.parse.artifact.wire.index32 index >>= fun r7 =>
                match r7 with
                | core.result.Result.Ok val7 =>
                  alloc.vec.Vec.push d.addresses (val2, val7) >>= fun v5 =>
                  lift (Std.Usize.wrapping_add index 1#usize) >>= fun index1 =>
                  Result.ok (Sum.inr (Sum.inl
                    ({ groups := d.groups, sizes := d.sizes, blocks := v3, arities := v4,
                       addresses := v5, display := v1, generated := v2 },
                      input1, reader4, { r with declarations := v },
                      reserved1, block, provenance, val, val1, val2, start, index1, g, s, s1)))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e, v3, v4, v1, v2,
                    input1, reader4, v, reserved1)))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e, v3, d.arities, v1, v2,
                  input1, reader4, v, reserved1)))
            else
              Result.ok (Sum.inl reserved1)) >>= fun s7 =>
          match s7 with
          | Sum.inl reserved1 =>
            core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "duplicate kernel artifact declaration") >>= fun e =>
            Result.ok (Sum.inl (core.result.Result.Err e, d.blocks, d.arities, d.display,
              d.generated, input1, reader3, r.declarations, reserved1))
          | Sum.inr s8 =>
            match s8 with
            | Sum.inl t1 => Result.ok (Sum.inr t1)
            | Sum.inr t1 => Result.ok (Sum.inl t1)
        | core.result.Result.Err _ =>
          Result.ok (Sum.inl (r5, d.blocks, d.arities, d.display, d.generated,
            input1, reader3, r.declarations, reserved))) = .ok s6) :
    match s6 with
    | .inl (rr, _, _, v2, _, input', _, v4, _) =>
      rr ≠ core.result.Result.Ok () ∧
      SessionDeclareInv input input' bounds niBounds ∧
      input'.views.copies = input.views.copies ∧
      input'.views.copy_of = input.views.copy_of ∧
      input'.env.written = input.env.written ∧
      ArtifactDeclsRowsBounded { r with declarations := v4 }
        { d with display := v2 } (sessionArenaLen input'.env.names)
    | .inr (d1, input', _, r1', _, b', p', v', v1', v2', st', index1, g', s', s1') =>
      SessionDeclareInv input input' bounds niBounds ∧
      input'.views.copies = input.views.copies ∧
      input'.views.copy_of = input.views.copy_of ∧
      input'.env.written = input.env.written ∧
      r1'.names = r.names ∧
      ArtifactDeclsRowsBounded r1' d1 (sessionArenaLen input'.env.names) ∧
      d1.groups.val.length = d1.sizes.val.length ∧
      (d1.sizes.val.map UScalar.val).sum = start.val + val1.val ∧
      index1.val ≤ val1.val ∧
      r1'.declarations.val.length = start.val + index1.val ∧
      b' = block ∧ p' = provenance ∧ v' = val ∧ v1' = val1 ∧ v2' = val2 ∧
      st' = start ∧ g' = g ∧ s' = s ∧ s1' = s1 := by
  obtain ⟨r5, _, hs6⟩ := bind_eq_ok hs6
  cases r5 with
  | Err _ =>
    cases Result.ok_injective hs6
    exact ⟨(fun hok => by cases hok), hdi1, hcop1, hcof1, hwr1, hrb1⟩
  | Ok _ =>
    obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
    obtain ⟨b1, _, hs6⟩ := bind_eq_ok hs6
    obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
    cases s7 with
    | inl _ =>
      obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
      cases Result.ok_injective hs6
      exact ⟨(fun hok => by cases hok), hdi1, hcop1, hcof1, hwr1, hrb1⟩
    | inr s8 =>
      cases b1 with
      | true => cases Result.ok_injective hs7
      | false =>
        obtain ⟨⟨b2, reserved1⟩, _, hs7⟩ := bind_eq_ok hs7
        cases b2 with
        | false => cases Result.ok_injective hs7
        | true =>
          obtain ⟨v, hv, hs7⟩ := bind_eq_ok hs7
          obtain ⟨v1, hv1, hs7⟩ := bind_eq_ok hs7
          obtain ⟨v2, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨v3, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨hrb_pushed, hv_len⟩ :=
            directory_read_block_rows_push_sad hrb1 hname_lt hdisp_lt1 hv hv1
          obtain ⟨⟨r6, reader4⟩, _, hs7⟩ := bind_eq_ok hs7
          cases r6 with
          | Err _ =>
            cases Sum.inr.inj (Result.ok_injective hs7)
            cases Result.ok_injective hs6
            exact ⟨(fun hok => by cases hok), hdi1, hcop1, hcof1, hwr1, hrb_pushed⟩
          | Ok val6 =>
            obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
            obtain ⟨v4, _, hs7⟩ := bind_eq_ok hs7
            obtain ⟨r7, _, hs7⟩ := bind_eq_ok hs7
            cases r7 with
            | Err _ =>
              cases Sum.inr.inj (Result.ok_injective hs7)
              cases Result.ok_injective hs6
              exact ⟨(fun hok => by cases hok), hdi1, hcop1, hcof1, hwr1, hrb_pushed⟩
            | Ok val7 =>
              obtain ⟨v5, _, hs7⟩ := bind_eq_ok hs7
              obtain ⟨index1, hidx1, hs7⟩ := bind_eq_ok hs7
              cases Sum.inr.inj (Result.ok_injective hs7)
              cases Result.ok_injective hs6
              have hidx1_eq : index1 = Std.Usize.wrapping_add index 1#usize :=
                (Result.ok_injective hidx1).symm
              subst hidx1_eq
              have hadd := usize_wrapping_add_one_lt_sad hlt
              have hlt_nat : index.val < val1.val := hlt
              refine ⟨hdi1, hcop1, hcof1, hwr1, rfl, hrb_pushed, hgs, hsum, ?_, ?_,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · omega
              · dsimp only; omega

private def DirReadBlockS2Inv
    (d : Kernel.parse.artifact.decls.Directory) (input : Kernel.parse.Input)
    (r : Kernel.parse.artifact.arena.Rows)
    (block : Std.U32) (provenance : Kernel.parse.artifact.manifest.Provenance)
    (val : Kernel.parse.artifact.decls.Group) (val1 : Std.Usize)
    (val2 : Array Std.U8 32#usize) (start : Std.Usize)
    (g : Kernel.parse.artifact.decls.Group) (s s1 : Slice Std.U8)
    (bounds niBounds : List Nat)
    (s2 : _root_.Sum
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        Kernel.parse.artifact.wire.Reader)
      (_root_.Sum
        (Kernel.parse.artifact.decls.Directory × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Kernel.parse.artifact.arena.Rows ×
          (std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher
            alloc.alloc.Global) × Std.U32 × Kernel.parse.artifact.manifest.Provenance ×
          Kernel.parse.artifact.decls.Group × Std.Usize × (Array Std.U8 32#usize) ×
          Std.Usize × Std.Usize × Kernel.parse.artifact.decls.Group × (Slice Std.U8) ×
          (Slice Std.U8))
        ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
          (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
          (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
          (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
            Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global)))) : Prop :=
  match s2 with
  | .inl (rr, _) => rr ≠ .Ok ()
  | .inr (.inl (d1, input1, _, r1', _, b', p', v', v1', v2', st', index1, g', s', s1')) =>
    SessionDeclareInv input input1 bounds niBounds ∧
    input1.views.copies = input.views.copies ∧
    input1.views.copy_of = input.views.copy_of ∧
    input1.env.written = input.env.written ∧
    r1'.names = r.names ∧
    ArtifactDeclsRowsBounded r1' d1 (sessionArenaLen input1.env.names) ∧
    d1.groups.val.length = d1.sizes.val.length ∧
    (d1.sizes.val.map UScalar.val).sum = start.val + val1.val ∧
    index1.val ≤ val1.val ∧
    r1'.declarations.val.length = start.val + index1.val ∧
    b' = block ∧ p' = provenance ∧ v' = val ∧ v1' = val1 ∧ v2' = val2 ∧
    st' = start ∧ g' = g ∧ s' = s ∧ s1' = s1
  | .inr (.inr (rr, _, _, v2, _, input1, _, v4, _)) =>
    rr ≠ .Ok () ∧
    SessionDeclareInv input input1 bounds niBounds ∧
    input1.views.copies = input.views.copies ∧
    input1.views.copy_of = input.views.copy_of ∧
    input1.env.written = input.env.written ∧
    ArtifactDeclsRowsBounded { r with declarations := v4 } { d with display := v2 }
      (sessionArenaLen input1.env.names)

private theorem directory_read_block_loop_inv_sad (w64 : System.Platform.numBits = 64)
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {block : Std.U32} {provenance : Kernel.parse.artifact.manifest.Provenance}
    {val : Kernel.parse.artifact.decls.Group} {val1 : Std.Usize}
    {val2 : Array Std.U8 32#usize} {start : Std.Usize}
    {g : Kernel.parse.artifact.decls.Group} {s s1 : Slice Std.U8}
    {bounds niBounds : List Nat} :
    ∀ d input reader r reserved index res,
      SessionCoreWF input →
      SessionArenaBackingWF input.env.name_keys →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      ArtifactDeclsRowsBounded r d (sessionArenaLen input.env.names) →
      d.groups.val.length = d.sizes.val.length →
      (d.sizes.val.map UScalar.val).sum = start.val + val1.val →
      index.val ≤ val1.val →
      r.declarations.val.length = start.val + index.val →
      Kernel.parse.artifact.decls.Directory.read_block_loop imported d input reader r reserved
        block provenance val val1 val2 start index g s s1 = .ok res →
      match res with
      | .inl (rr, d', input', _, r', _) =>
        rr ≠ .Ok () ∧
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views.copies = input.views.copies ∧
        input'.views.copy_of = input.views.copy_of ∧
        input'.env.written = input.env.written ∧
        r'.names = r.names ∧
        ArtifactDeclsRowsBounded r' d' (sessionArenaLen input'.env.names) ∧
        d'.groups.val.length = d'.sizes.val.length
      | .inr (d', input', _, r', _) =>
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views.copies = input.views.copies ∧
        input'.views.copy_of = input.views.copy_of ∧
        input'.env.written = input.env.written ∧
        r'.names = r.names ∧
        ArtifactDirectoryAligned r' d' (sessionArenaLen input'.env.names) := by
  partial_induct Kernel.parse.artifact.decls.Directory.read_block_loop
  intro _ ih d input reader r reserved index res
    hcore hb hinv hf hrb hgs hsum hle_idx hlen_decl hloop
  dsimp only at hloop
  by_cases hlt : index < val1
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r1, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
    have hstep : DirReadBlockS2Inv d input r block provenance val val1 val2 start g s s1
        bounds niBounds s2 := by
      clear hloop hs3 ih
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; intro hok; cases hok
      | Ok val3 =>
        obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
        cases r2 with
        | Err _ => cases Result.ok_injective hs2; intro hok; cases hok
        | Ok val4 =>
          obtain ⟨s3a, hs3a, hs2⟩ := bind_eq_ok hs2
          cases s3a with
          | inl _ =>
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            exact ⟨(fun hok => by cases hok), sessionDeclareInv_refl hcore hinv hf,
              rfl, rfl, rfl, hrb⟩
          | inr _ =>
            cases Result.ok_injective hs2
            by_cases hz : val4 = 0#u32
            · rw [ite_eq_left hz] at hs3a; cases Result.ok_injective hs3a
            · rw [ite_eq_right hz] at hs3a
              obtain ⟨b, hb_copy, hs3a⟩ := bind_eq_ok hs3a
              have hdisp_lt : val4.val < sessionArenaLen input.env.names :=
                parse_views_artifact_has_copy_component_ok_lt hcore.2.2.1 hb hb_copy
              cases b with
              | true => cases Result.ok_injective hs3a
              | false =>
                obtain ⟨_, _, hs3a⟩ := bind_eq_ok hs3a
                obtain ⟨_, _, hs3a⟩ := bind_eq_ok hs3a
                obtain ⟨r3, _, hs3a⟩ := bind_eq_ok hs3a
                cases r3 with
                | Err _ =>
                  cases Result.ok_injective hs3a
                  exact ⟨(fun hok => by cases hok), sessionDeclareInv_refl hcore hinv hf,
                    rfl, rfl, rfl, hrb⟩
                | Ok _ =>
                  obtain ⟨⟨r4, reader2⟩, _, hs3a⟩ := bind_eq_ok hs3a
                  obtain ⟨s4', hs4', hs3a⟩ := bind_eq_ok hs3a
                  cases r4 with
                  | Err _ =>
                    cases Result.ok_injective hs4'
                    cases Result.ok_injective hs3a
                    exact ⟨(fun hok => by cases hok), sessionDeclareInv_refl hcore hinv hf,
                      rfl, rfl, rfl, hrb⟩
                  | Ok val5 =>
                    obtain ⟨s5, hs5, hs4'⟩ := bind_eq_ok hs4'
                    have hs5_inv :=
                      directory_read_block_s5_sad w64 hcore hinv hf hrb hdisp_lt hs5
                    obtain ⟨s6, hs6, hs4'⟩ := bind_eq_ok hs4'
                    cases s5 with
                    | inr _ =>
                      cases Result.ok_injective hs6
                      cases Result.ok_injective hs4'
                      cases Result.ok_injective hs3a
                      exact hs5_inv
                    | inl t =>
                      rcases t with ⟨input1, reader3, nm⟩
                      obtain ⟨hdi1, hcop1, hcof1, hwr1, hname_lt⟩ := hs5_inv
                      have hrb1 := artifactDeclsRowsBounded_mono hdi1.2.2.2.2.2.2.2.2 hrb
                      have hdisp_lt1 := Nat.lt_of_lt_of_le hdisp_lt hdi1.2.2.2.2.2.2.2.2
                      have hres := directory_read_block_s6_sad hlt hdi1 hcop1 hcof1 hwr1 hrb1
                        hgs hsum hlen_decl hname_lt hdisp_lt1 hs6
                      cases s6 with
                      | inl _ =>
                        cases Result.ok_injective hs4'
                        cases Result.ok_injective hs3a
                        exact hres
                      | inr _ =>
                        cases Result.ok_injective hs4'
                        cases Result.ok_injective hs3a
                        exact hres
    cases s2 with
    | inl _ =>
      cases Result.ok_injective hs3
      cases Result.ok_injective hloop
      exact ⟨hstep, sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, hrb, hgs⟩
    | inr s4 =>
      cases s4 with
      | inl t =>
        cases Result.ok_injective hs3
        clear hs2
        rcases t with ⟨d1, input1, reader4, r1', reserved1, b', p', v', v1', v2', st', index1, g', s', s1'⟩
        obtain ⟨hdi1, hcop1, hcof1, hwr1, hrn1, hrb1, hgs1, hsum1, hle1, hlen1,
          hb', hp', hv', hv1', hv2', hst', hg', hs', hs1'⟩ := hstep
        rw [hb', hp', hv', hv1', hv2', hst', hg', hs', hs1'] at hloop
        have hb1 : SessionArenaBackingWF input1.env.name_keys :=
          sessionArenaBackingWF_of_base_eq hb hdi1.2.2.1
        have hrec := ih d1 input1 reader4 r1' reserved1 index1 res
          hdi1.1 hb1 hdi1.2.2.2.1 hdi1.2.2.2.2.1 hrb1 hgs1 hsum1 hle1 hlen1 hloop
        cases res with
        | inl _ =>
          obtain ⟨herr, hdi2, hcop2, hcof2, hwr2, hrn2, hrb2, hgs2⟩ := hrec
          exact ⟨herr, sessionDeclareInv_trans hdi1 hdi2, hcop2.trans hcop1, hcof2.trans hcof1,
            hwr2.trans hwr1, hrn2.trans hrn1, hrb2, hgs2⟩
        | inr _ =>
          obtain ⟨hdi2, hcop2, hcof2, hwr2, hrn2, hal2⟩ := hrec
          exact ⟨sessionDeclareInv_trans hdi1 hdi2, hcop2.trans hcop1, hcof2.trans hcof1,
            hwr2.trans hwr1, hrn2.trans hrn1, hal2⟩
      | inr _ =>
        cases Result.ok_injective hs3
        cases Result.ok_injective hloop
        exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, rfl,
          hstep.2.2.2.2.2, hgs⟩
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    have heq_idx : index.val = val1.val := by
      have hge : ¬ index.val < val1.val := hlt
      omega
    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl,
      ⟨hrb, hgs, by rw [hsum, hlen_decl, heq_idx]⟩⟩

/-- Session invariant, row/display alignment, and `rows.names` preservation across
`Kernel.parse.artifact.decls.Directory.read_block`: row bounds, `groups`/`sizes` length agreement,
and `rows'.names = rows.names` hold on both `Ok` and `Err`, and full directory alignment (including
the block-size sum equality) holds on `Ok`. -/
theorem parse_artifact_decls_directory_read_block_inv (w64 : System.Platform.numBits = 64)
    {dir dir' : Kernel.parse.artifact.decls.Directory}
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {reserved reserved' : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : Std.U32}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hb : SessionArenaBackingWF input.env.name_keys)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (halign : ArtifactDirectoryAligned rows dir (sessionArenaLen input.env.names))
    (h : Kernel.parse.artifact.decls.Directory.read_block dir input reader imported rows
      reserved block provenance = .ok (r, dir', input', reader', rows', reserved')) :
    SessionDeclareInv input input' bounds niBounds ∧
    input'.views.copies = input.views.copies ∧
    input'.views.copy_of = input.views.copy_of ∧
    input'.env.written = input.env.written ∧
    rows'.names = rows.names ∧
    ArtifactDeclsRowsBounded rows' dir' (sessionArenaLen input'.env.names) ∧
    dir'.groups.val.length = dir'.sizes.val.length ∧
    (r = .Ok () → ArtifactDirectoryAligned rows' dir' (sessionArenaLen input'.env.names)) := by
  unfold Kernel.parse.artifact.decls.Directory.read_block at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
      fun hok => by cases hok⟩
  | Ok val =>
    obtain ⟨⟨r1, reader2⟩, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
        fun hok => by cases hok⟩
    | Ok val1 =>
      change (if val1 = 0#usize then _ else _) = _ at h
      by_cases hz : val1 = 0#usize
      · rw [ite_eq_left hz] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
          fun hok => by cases hok⟩
      · rw [ite_eq_right hz] at h
        obtain ⟨b, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        cases s with
        | inr _ =>
          cases Result.ok_injective h
          cases b with
          | false => cases Result.ok_injective hs
          | true =>
            by_cases hne1 : (val1 != 1#usize) = true
            · rw [ite_eq_left hne1] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Sum.inr.inj (Result.ok_injective hs)
              exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
                fun hok => by cases hok⟩
            · rw [ite_eq_right hne1] at hs; cases Result.ok_injective hs
        | inl reader3 =>
          obtain ⟨⟨r2, reader4⟩, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
              fun hok => by cases hok⟩
          | Ok val2 =>
            obtain ⟨r3, _, h⟩ := bind_eq_ok h
            obtain ⟨r4, _, h⟩ := bind_eq_ok h
            cases r4 with
            | Err _ =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, halign.1, halign.2.1,
                fun hok => by cases hok⟩
            | Ok val3 =>
              obtain ⟨v, hv, h⟩ := bind_eq_ok h
              obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
              have hv_val := vec_push_val_sad hv
              have hv1_val := vec_push_val_sad hv1
              have hgs' : v.val.length = v1.val.length := by
                simp [hv_val, hv1_val, halign.2.1]
              have hsum' : (v1.val.map UScalar.val).sum =
                  (alloc.vec.Vec.len rows.declarations).val + val1.val := by
                simp only [hv1_val, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                  List.sum_cons, List.sum_nil, Nat.add_zero, halign.2.2]
                rfl
              obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
              have hloop := directory_read_block_loop_inv_sad w64
                { dir with groups := v, sizes := v1 } input reader4 rows reserved 0#usize s1
                hcore hb hinv hf halign.1 hgs' hsum' (Nat.zero_le _) (by simp [alloc.vec.Vec.len])
                hs1
              cases s1 with
              | inl _ =>
                cases Result.ok_injective h
                obtain ⟨herr, hdi, hcop, hcof, hwr, hrn, hrb, hgs⟩ := hloop
                exact ⟨hdi, hcop, hcof, hwr, hrn, hrb, hgs, fun hok => absurd hok herr⟩
              | inr _ =>
                cases Result.ok_injective h
                obtain ⟨hdi, hcop, hcof, hwr, hrn, hal⟩ := hloop
                exact ⟨hdi, hcop, hcof, hwr, hrn, hal.1, hal.2.1, fun _ => hal⟩

private theorem read_directory_loop_inv_sad (w64 : System.Platform.numBits = 64)
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {count : Std.Usize} {bounds niBounds : List Nat} :
    ∀ input reader rows directory reserved block res,
      SessionCoreWF input →
      SessionArenaBackingWF input.env.name_keys →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      ArtifactDirectoryAligned rows directory (sessionArenaLen input.env.names) →
      Kernel.parse.artifact.decls.read_directory_loop imported input reader rows provenance count
        directory reserved block = .ok res →
      match res with
      | .inl (rr, input', _, rows') =>
        (∀ dir, rr ≠ .Ok dir) ∧
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views.copies = input.views.copies ∧
        input'.views.copy_of = input.views.copy_of ∧
        input'.env.written = input.env.written ∧
        rows'.names = rows.names ∧
        (∀ n ∈ rows'.declarations.val, n.val < sessionArenaLen input'.env.names)
      | .inr (dir', input', _, rows') =>
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views.copies = input.views.copies ∧
        input'.views.copy_of = input.views.copy_of ∧
        input'.env.written = input.env.written ∧
        rows'.names = rows.names ∧
        ArtifactDirectoryAligned rows' dir' (sessionArenaLen input'.env.names) := by
  partial_induct Kernel.parse.artifact.decls.read_directory_loop
  intro _ ih input reader rows directory reserved block res hcore hb hinv hf hal hloop
  dsimp only at hloop
  by_cases hlt : block < count
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨block1, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨r0, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs
      cases Result.ok_injective hloop
      exact ⟨(fun _ hok => by cases hok), sessionDeclareInv_refl hcore hinv hf,
        rfl, rfl, rfl, rfl, hal.1.2.1⟩
    | Ok _ =>
      obtain ⟨⟨r1, directory1, input1, reader1, rows1, reserved1⟩, hblk, hs⟩ := bind_eq_ok hs
      obtain ⟨hdi1, hcop1, hcof1, hwr1, hrn1, hrb1, _, hok1⟩ :=
        parse_artifact_decls_directory_read_block_inv w64 hcore hb hinv hf hal hblk
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases Result.ok_injective hloop
        exact ⟨(fun _ hok => by cases hok), hdi1, hcop1, hcof1, hwr1, hrn1, hrb1.2.1⟩
      | Ok _ =>
        cases Result.ok_injective hs
        have hb1 : SessionArenaBackingWF input1.env.name_keys :=
          sessionArenaBackingWF_of_base_eq hb hdi1.2.2.1
        have hrec := ih input1 reader1 rows1 directory1 reserved1 block1 res
          hdi1.1 hb1 hdi1.2.2.2.1 hdi1.2.2.2.2.1 (hok1 rfl) hloop
        cases res with
        | inl _ =>
          obtain ⟨herr, hdi2, hcop2, hcof2, hwr2, hrn2, hrows2⟩ := hrec
          exact ⟨herr, sessionDeclareInv_trans hdi1 hdi2, hcop2.trans hcop1,
            hcof2.trans hcof1, hwr2.trans hwr1, hrn2.trans hrn1, hrows2⟩
        | inr _ =>
          obtain ⟨hdi2, hcop2, hcof2, hwr2, hrn2, hal2⟩ := hrec
          exact ⟨sessionDeclareInv_trans hdi1 hdi2, hcop2.trans hcop1,
            hcof2.trans hcof1, hwr2.trans hwr1, hrn2.trans hrn1, hal2⟩
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, hal⟩

/-- Session invariant, row-name bounds, `rows.names` preservation, and directory alignment across
`Kernel.parse.artifact.decls.read_directory`: declaration-handle bounds and `rows'.names =
rows.names` hold on both `Ok` and `Err`, and full directory alignment holds on `Ok`. -/
theorem parse_artifact_decls_read_directory_inv (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Kernel.parse.artifact.decls.Directory
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hb : SessionArenaBackingWF input.env.name_keys)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrows_empty : rows.declarations.val = [])
    (h : Kernel.parse.artifact.decls.read_directory input reader imported rows provenance =
      .ok (r, input', reader', rows')) :
    SessionDeclareInv input input' bounds niBounds ∧
    input'.views.copies = input.views.copies ∧
    input'.views.copy_of = input.views.copy_of ∧
    input'.env.written = input.env.written ∧
    rows'.names = rows.names ∧
    (∀ n ∈ rows'.declarations.val, n.val < sessionArenaLen input'.env.names) ∧
    (∀ dir, r = .Ok dir → ArtifactDirectoryAligned rows' dir (sessionArenaLen input'.env.names)) := by
  unfold Kernel.parse.artifact.decls.read_directory at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl,
      fun n hn => by simp [hrows_empty] at hn, fun _ hok => by cases hok⟩
  | Ok count =>
    obtain ⟨reserved, _, h⟩ := bind_eq_ok h
    let emptyDir : Kernel.parse.artifact.decls.Directory := {
      groups := alloc.vec.Vec.new Kernel.parse.artifact.decls.Group,
      sizes := alloc.vec.Vec.new Std.Usize,
      blocks := alloc.vec.Vec.new Std.U32,
      arities := alloc.vec.Vec.new Std.Usize,
      addresses := alloc.vec.Vec.new ((Array Std.U8 32#usize) × Std.U32),
      display := alloc.vec.Vec.new Std.U32,
      generated := alloc.vec.Vec.new Bool
    }
    have hal0 : ArtifactDirectoryAligned rows emptyDir (sessionArenaLen input.env.names) := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [emptyDir, alloc.vec.Vec.new, hrows_empty]
      · intro n hn; simp [hrows_empty] at hn
      · intro d hd; simp [emptyDir, alloc.vec.Vec.new] at hd
      · simp [emptyDir, alloc.vec.Vec.new]
      · simp [emptyDir, alloc.vec.Vec.new, hrows_empty]
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hloop := read_directory_loop_inv_sad w64 input reader1 rows emptyDir reserved 0#usize s
      hcore hb hinv hf hal0 hs
    cases s with
    | inl _ =>
      cases Result.ok_injective h
      obtain ⟨herr, hdi, hcop, hcof, hwr, hrn, hrows_b⟩ := hloop
      exact ⟨hdi, hcop, hcof, hwr, hrn, hrows_b, fun dir hok => absurd hok (herr dir)⟩
    | inr _ =>
      cases Result.ok_injective h
      obtain ⟨hdi, hcop, hcof, hwr, hrn, hal'⟩ := hloop
      refine ⟨hdi, hcop, hcof, hwr, hrn, hal'.1.2.1, fun dir hok => ?_⟩
      cases core.result.Result.Ok.inj hok
      exact hal'

/-! ## Section 4: Declaration Lookup and Quotient Replay (`BlockReader.declaration`, `quotient.check_replayed`) -/

private theorem declaration_loop_inl_err_sad {decl : Kernel.env.Decl}
    {self : Kernel.parse.artifact.decls.BlockReader} :
    ∀ (i : Std.U32) (input : Kernel.parse.Input) (reader : Kernel.parse.artifact.wire.Reader)
      (group : Kernel.parse.artifact.decls.Group) (index : Std.Usize) (unsafe_ part : Bool)
      (params : alloc.vec.Vec Std.U32) (ty_ref : Kernel.parse.artifact.wire.Row)
      (tag : Std.U8) (ty : Std.U32) (params1 indices motives minors : Std.Usize)
      (k : Bool) (induct : Std.U32) (count : Std.Usize)
      (rules : alloc.vec.Vec Kernel.env.Rule) (i1 : Std.Usize)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Slice Std.U8) res',
      Kernel.parse.artifact.decls.BlockReader.declaration_loop self i input reader group index
        unsafe_ part params ty_ref tag ty params1 indices motives minors k induct count rules i1
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 = .ok res' →
      ∀ q, res' = .inl q → q.1 ≠ .Ok decl := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.declaration_loop
  intro _ ih i input reader group index unsafe_ part params ty_ref tag ty params1 indices
    motives minors k induct count rules i1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 res' hdl q hq
  dsimp only at hdl
  by_cases hlt : i1 < count
  · rw [ite_eq_left hlt] at hdl
    obtain ⟨⟨ra, _⟩, _, hdl⟩ := bind_eq_ok hdl
    obtain ⟨sa, hsa, hdl⟩ := bind_eq_ok hdl
    obtain ⟨sb, hsb, hdl⟩ := bind_eq_ok hdl
    cases sb with
    | inl _ =>
      have hqe := Sum.inl.inj ((Result.ok_injective hdl).trans hq)
      subst hqe
      clear hdl ih
      cases sa with
      | inl _ =>
        cases Sum.inl.inj (Result.ok_injective hsb)
        cases ra with
        | Err _ => cases Sum.inl.inj (Result.ok_injective hsa); intro hok; cases hok
        | Ok _ =>
          obtain ⟨rb, _, hsa⟩ := bind_eq_ok hsa
          cases rb with
          | Err _ => cases Sum.inl.inj (Result.ok_injective hsa); intro hok; cases hok
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, hsa⟩ := bind_eq_ok hsa
            obtain ⟨s12, _, hsa⟩ := bind_eq_ok hsa
            cases s12 <;> cases Result.ok_injective hsa
      | inr sc =>
        cases sc with
        | inl _ => cases Result.ok_injective hsb
        | inr _ =>
          cases Sum.inl.inj (Result.ok_injective hsb)
          cases ra with
          | Err _ => cases Result.ok_injective hsa
          | Ok _ =>
            obtain ⟨rb, _, hsa⟩ := bind_eq_ok hsa
            cases rb with
            | Err _ => cases Result.ok_injective hsa
            | Ok _ =>
              obtain ⟨⟨rc, _⟩, _, hsa⟩ := bind_eq_ok hsa
              obtain ⟨s12, hs12, hsa⟩ := bind_eq_ok hsa
              cases s12 with
              | inr _ => cases Result.ok_injective hsa
              | inl _ =>
                cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective hsa))
                cases rc with
                | Err _ => cases Sum.inl.inj (Result.ok_injective hs12); intro hok; cases hok
                | Ok _ =>
                  obtain ⟨_, _, hs12⟩ := bind_eq_ok hs12
                  obtain ⟨⟨rd, _⟩, _, hs12⟩ := bind_eq_ok hs12
                  obtain ⟨s13, hs13, hs12⟩ := bind_eq_ok hs12
                  rcases s13 with p13 | t13
                  · have hp13 := Sum.inl.inj (Result.ok_injective hs12)
                    subst hp13
                    cases rd with
                    | Err _ => cases Sum.inl.inj (Result.ok_injective hs13); intro hok; cases hok
                    | Ok _ =>
                      obtain ⟨re, _, hs13⟩ := bind_eq_ok hs13
                      cases re with
                      | Err _ => cases Sum.inl.inj (Result.ok_injective hs13); intro hok; cases hok
                      | Ok _ =>
                        obtain ⟨_, _, hs13⟩ := bind_eq_ok hs13
                        obtain ⟨_, _, hs13⟩ := bind_eq_ok hs13
                        cases Result.ok_injective hs13
                  · cases Result.ok_injective hs12
    | inr _ =>
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl q hq
  · rw [ite_eq_right hlt] at hdl
    cases (Result.ok_injective hdl).trans hq

private theorem declaration_s3_inr_err_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {input : Kernel.parse.Input}
    {reader1 reader3 reader4 reader5 reader6 : Kernel.parse.artifact.wire.Reader}
    {group : Kernel.parse.artifact.decls.Group}
    {index : Std.Usize} {val val1 : Bool} {val2 : alloc.vec.Vec Std.U32}
    {val3 : Kernel.parse.artifact.wire.Row} {val4 : Std.U8} {val5 : Std.U32}
    {decl : Kernel.env.Decl}
    {p : core.result.Result Kernel.env.Decl (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.parse.artifact.wire.Reader}
    (hs3 :
      (match val4 with
      | 0#uscalar => Result.ok (Sum.inl (reader6, Kernel.env.Kind.Axiom))
      | 1#uscalar =>
        Kernel.parse.artifact.wire.Reader.row reader6 >>= fun (r6, reader7) =>
        match r6 with
        | core.result.Result.Ok val6 =>
          (if val then Result.ok true else Result.ok val1) >>= fun val7 =>
          Kernel.parse.artifact.decls.BlockReader.term self input val6 val7 >>= fun r7 =>
          match r7 with
          | core.result.Result.Ok val8 =>
            Kernel.parse.artifact.wire.Reader.byte reader7 >>= fun (r8, reader8) =>
            match r8 with
            | core.result.Result.Ok val9 =>
              match val9 with
              | 0#uscalar => Result.ok (Sum.inl (reader8, Kernel.env.Kind.Definition val8 Kernel.env.Hints.Opaque))
              | 1#uscalar => Result.ok (Sum.inl (reader8, Kernel.env.Kind.Definition val8 Kernel.env.Hints.Abbrev))
              | 2#uscalar =>
                Kernel.parse.artifact.wire.Reader.u32 reader8 >>= fun (r9, reader9) =>
                match r9 with
                | core.result.Result.Ok val10 =>
                  Result.ok (Sum.inl (reader9, Kernel.env.Kind.Definition val8 (Kernel.env.Hints.Regular val10)))
                | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
              | _ =>
                core.convert.IntoFrom.into Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "invalid kernel artifact reducibility hint") >>= fun e =>
                Result.ok (Sum.inr (core.result.Result.Err e, reader8))
            | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader8))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
      | 2#uscalar => Result.ok (Sum.inl (reader6, Kernel.env.Kind.Opaque))
      | 3#uscalar =>
        Kernel.parse.artifact.wire.Reader.u32 reader6 >>= fun (r6, reader7) =>
        match r6 with
        | core.result.Result.Ok val6 =>
          lift (UScalar.cast .Usize val6) >>= fun i2 =>
          Kernel.parse.artifact.wire.Reader.u32 reader7 >>= fun (r7, reader8) =>
          match r7 with
          | core.result.Result.Ok val7 =>
            lift (UScalar.cast .Usize val7) >>= fun i3 =>
            Kernel.parse.artifact.decls.BlockReader.names self reader8 true >>= fun (r8, reader9) =>
            match r8 with
            | core.result.Result.Ok val8 =>
              Kernel.parse.artifact.wire.Reader.flag reader9 >>= fun (r9, reader10) =>
              match r9 with
              | core.result.Result.Ok val9 =>
                Kernel.parse.artifact.wire.Reader.flag reader10 >>= fun (r10, reader11) =>
                match r10 with
                | core.result.Result.Ok val10 =>
                  Kernel.parse.artifact.wire.Reader.u32 reader11 >>= fun (r11, reader12) =>
                  match r11 with
                  | core.result.Result.Ok val11 =>
                    lift (UScalar.cast .Usize val11) >>= fun i4 =>
                    Kernel.parse.artifact.decls.BlockReader.names self reader12 true >>= fun (r12, reader13) =>
                    match r12 with
                    | core.result.Result.Ok val12 =>
                      Kernel.parse.artifact.wire.Reader.row reader13 >>= fun (r13, reader14) =>
                      match r13 with
                      | core.result.Result.Ok val13 =>
                        Kernel.parse.artifact.arena.resolve val13 self.rows self.imported
                          Kernel.parse.artifact.arena.Table.Levels >>= fun r14 =>
                        match r14 with
                        | core.result.Result.Ok val14 =>
                          Kernel.parse.artifact.wire.Reader.row reader14 >>= fun (r15, reader15) =>
                          match r15 with
                          | core.result.Result.Ok val15 =>
                            Kernel.parse.artifact.arena.resolve val15 self.rows self.imported
                              Kernel.parse.artifact.arena.Table.Levels >>= fun r16 =>
                            match r16 with
                            | core.result.Result.Ok val16 =>
                              Result.ok (Sum.inl (reader15,
                                Kernel.env.Kind.Inductive i2 i3 val8 val9 val10 i4 val12 val14 val16))
                            | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader15))
                          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader15))
                        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader14))
                      | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader14))
                    | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader13))
                  | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader12))
                | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader11))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader10))
            | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader8))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
      | 4#uscalar =>
        Kernel.parse.artifact.wire.Reader.row reader6 >>= fun (r6, reader7) =>
        match r6 with
        | core.result.Result.Ok val6 =>
          Kernel.parse.artifact.decls.BlockReader.decl self val6 true >>= fun r7 =>
          match r7 with
          | core.result.Result.Ok val7 =>
            Kernel.parse.artifact.wire.Reader.u32 reader7 >>= fun (r8, reader8) =>
            match r8 with
            | core.result.Result.Ok val8 =>
              lift (UScalar.cast .Usize val8) >>= fun i2 =>
              Kernel.parse.artifact.wire.Reader.u32 reader8 >>= fun (r9, reader9) =>
              match r9 with
              | core.result.Result.Ok val9 =>
                lift (UScalar.cast .Usize val9) >>= fun i3 =>
                Result.ok (Sum.inl (reader9, Kernel.env.Kind.Constructor val7 i2 i3))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
            | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader8))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
      | 5#uscalar =>
        Kernel.parse.artifact.wire.Reader.u32 reader6 >>= fun (r6, reader7) =>
        match r6 with
        | core.result.Result.Ok val6 =>
          lift (UScalar.cast .Usize val6) >>= fun params =>
          Kernel.parse.artifact.wire.Reader.u32 reader7 >>= fun (r7, reader8) =>
          match r7 with
          | core.result.Result.Ok val7 =>
            lift (UScalar.cast .Usize val7) >>= fun indices =>
            Kernel.parse.artifact.wire.Reader.u32 reader8 >>= fun (r8, reader9) =>
            match r8 with
            | core.result.Result.Ok val8 =>
              lift (UScalar.cast .Usize val8) >>= fun motives =>
              Kernel.parse.artifact.wire.Reader.u32 reader9 >>= fun (r9, reader10) =>
              match r9 with
              | core.result.Result.Ok val9 =>
                lift (UScalar.cast .Usize val9) >>= fun minors =>
                Kernel.parse.artifact.wire.Reader.flag reader10 >>= fun (r10, reader11) =>
                match r10 with
                | core.result.Result.Ok val10 =>
                  Kernel.parse.artifact.wire.Reader.row reader11 >>= fun (r11, reader12) =>
                  match r11 with
                  | core.result.Result.Ok val11 =>
                    Kernel.parse.artifact.decls.BlockReader.decl self val11 true >>= fun r12 =>
                    match r12 with
                    | core.result.Result.Ok val12 =>
                      Kernel.parse.artifact.wire.Reader.count reader12 20#usize >>= fun (r13, reader13) =>
                      match r13 with
                      | core.result.Result.Ok val13 =>
                        Kernel.parse.artifact.decls.BlockReader.declaration_loop
                          self self.block input reader13 group index val val1 val2 val3 val4 val5
                          params indices motives minors val10 val12 val13
                          (alloc.vec.Vec.new Kernel.env.Rule) 0#usize
                          reader1.remaining reader3.remaining reader4.remaining reader5.remaining
                          reader6.remaining reader7.remaining reader8.remaining reader9.remaining
                          reader10.remaining reader11.remaining reader12.remaining >>= fun s4 =>
                        match s4 with
                        | Sum.inl p' => Result.ok (Sum.inr p')
                        | Sum.inr t =>
                          let (r14, i2, i3, i4, i5, v, b4, i6) := t
                          Result.ok (Sum.inl (r14, Kernel.env.Kind.Recursor i2 i3 i4 i5 v b4 i6))
                      | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader13))
                    | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader12))
                  | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader12))
                | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader11))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader10))
            | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader8))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
      | 6#uscalar =>
        Kernel.parse.artifact.wire.Reader.text reader6 >>= fun (r6, reader7) =>
        match r6 with
        | core.result.Result.Ok val6 =>
          Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr "type") >>= fun b4 =>
          (if b4 then Result.ok true
          else
            Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr "ctor") >>= fun b6 =>
            if b6 then Result.ok true
            else
              Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr "lift") >>= fun b7 =>
              if b7 then Result.ok true
              else
                Str.Insts.CoreCmpPartialEqStr.eq val6 (toStr "ind") >>= fun b8 =>
                if b8 then Result.ok true else Result.ok false) >>= fun b5 =>
          if b5 then
            core.convert.IntoFrom.into Kernel.alloc.string.String.Insts.CoreConvertFromShared0Str val6 >>= fun s4 =>
            Result.ok (Sum.inl (reader7, Kernel.env.Kind.Quot s4))
          else
            core.convert.IntoFrom.into Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid kernel artifact quotient kind") >>= fun e =>
            Result.ok (Sum.inr (core.result.Result.Err e, reader7))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader7))
      | _ =>
        core.convert.IntoFrom.into Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "invalid kernel artifact declaration kind") >>= fun e =>
        Result.ok (Sum.inr (core.result.Result.Err e, reader6))) = .ok (.inr p)) :
    p.1 ≠ .Ok decl := by
  intro hp1
  split at hs3
  · cases Result.ok_injective hs3
  · obtain ⟨⟨r6, _⟩, _, hs3⟩ := bind_eq_ok hs3
    cases r6 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
    | Ok _ =>
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨r7, _, hs3⟩ := bind_eq_ok hs3
      cases r7 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
      | Ok _ =>
        obtain ⟨⟨r8, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r8 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
        | Ok val9 =>
          change (match val9 with
            | 0#uscalar => _ | 1#uscalar => _ | 2#uscalar => _ | _ => _) = _ at hs3
          split at hs3
          · cases Result.ok_injective hs3
          · cases Result.ok_injective hs3
          · obtain ⟨⟨r9, _⟩, _, hs3⟩ := bind_eq_ok hs3
            cases r9 with
            | Ok _ => cases Result.ok_injective hs3
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
          · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
  · cases Result.ok_injective hs3
  · obtain ⟨⟨r6, _⟩, _, hs3⟩ := bind_eq_ok hs3
    cases r6 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
    | Ok _ =>
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r7, _⟩, _, hs3⟩ := bind_eq_ok hs3
      cases r7 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
      | Ok _ =>
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r8, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r8 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
        | Ok _ =>
          obtain ⟨⟨r9, _⟩, _, hs3⟩ := bind_eq_ok hs3
          cases r9 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
          | Ok _ =>
            obtain ⟨⟨r10, _⟩, _, hs3⟩ := bind_eq_ok hs3
            cases r10 with
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
            | Ok _ =>
              obtain ⟨⟨r11, _⟩, _, hs3⟩ := bind_eq_ok hs3
              cases r11 with
              | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
              | Ok _ =>
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨r12, _⟩, _, hs3⟩ := bind_eq_ok hs3
                cases r12 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                | Ok _ =>
                  obtain ⟨⟨r13, _⟩, _, hs3⟩ := bind_eq_ok hs3
                  cases r13 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                  | Ok _ =>
                    obtain ⟨r14, _, hs3⟩ := bind_eq_ok hs3
                    cases r14 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                    | Ok _ =>
                      obtain ⟨⟨r15, _⟩, _, hs3⟩ := bind_eq_ok hs3
                      cases r15 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                      | Ok _ =>
                        obtain ⟨r16, _, hs3⟩ := bind_eq_ok hs3
                        cases r16 with
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                        | Ok _ => cases Result.ok_injective hs3
  · obtain ⟨⟨r6, _⟩, _, hs3⟩ := bind_eq_ok hs3
    cases r6 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
    | Ok _ =>
      obtain ⟨r7, _, hs3⟩ := bind_eq_ok hs3
      cases r7 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
      | Ok _ =>
        obtain ⟨⟨r8, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r8 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
        | Ok _ =>
          obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨r9, _⟩, _, hs3⟩ := bind_eq_ok hs3
          cases r9 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
          | Ok _ =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
  · obtain ⟨⟨r6, _⟩, _, hs3⟩ := bind_eq_ok hs3
    cases r6 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
    | Ok _ =>
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r7, _⟩, _, hs3⟩ := bind_eq_ok hs3
      cases r7 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
      | Ok _ =>
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r8, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r8 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
        | Ok _ =>
          obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨r9, _⟩, _, hs3⟩ := bind_eq_ok hs3
          cases r9 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
          | Ok _ =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨r10, _⟩, _, hs3⟩ := bind_eq_ok hs3
            cases r10 with
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
            | Ok _ =>
              obtain ⟨⟨r11, _⟩, _, hs3⟩ := bind_eq_ok hs3
              cases r11 with
              | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
              | Ok _ =>
                obtain ⟨r12, _, hs3⟩ := bind_eq_ok hs3
                cases r12 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                | Ok _ =>
                  obtain ⟨⟨r13, _⟩, _, hs3⟩ := bind_eq_ok hs3
                  cases r13 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
                  | Ok _ =>
                    obtain ⟨s4', hs4', hs3⟩ := bind_eq_ok hs3
                    cases s4' with
                    | inr _ => cases Result.ok_injective hs3
                    | inl p' =>
                      cases Sum.inr.inj (Result.ok_injective hs3)
                      exact declaration_loop_inl_err_sad (decl := decl)
                        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        hs4' p rfl hp1
  · obtain ⟨⟨r6, _⟩, _, hs3⟩ := bind_eq_ok hs3
    cases r6 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
    | Ok _ =>
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨b5, _, hs3⟩ := bind_eq_ok hs3
      cases b5 with
      | true =>
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs3
      | false =>
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        cases Sum.inr.inj (Result.ok_injective hs3); cases hp1
  · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    cases Sum.inr.inj (Result.ok_injective hs3); cases hp1

private theorem declaration_s4_inr_err_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {input : Kernel.parse.Input}
    {reader8 : Kernel.parse.artifact.wire.Reader}
    {val6 : Std.U8} {decl : Kernel.env.Decl}
    {p1 : core.result.Result Kernel.env.Decl (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.parse.artifact.wire.Reader}
    (hs4 :
      (match val6 with
      | 0#uscalar => Result.ok (Sum.inl (reader8, (none : Option Kernel.env.Identity)))
      | 1#uscalar => do
        let (r7, reader9) ← Kernel.parse.artifact.wire.Reader.row reader8
        match r7 with
        | core.result.Result.Ok val7 =>
          let r8 ← Kernel.parse.artifact.decls.BlockReader.term self input val7 false
          match r8 with
          | core.result.Result.Ok val8 =>
            Result.ok (Sum.inl (reader9, some (Kernel.env.Identity.Body val8 false)))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
      | 2#uscalar => do
        let (r7, reader9) ← Kernel.parse.artifact.wire.Reader.bytes reader8 16#usize
        match r7 with
        | core.result.Result.Ok val7 =>
          let r8 ← core.array.TryFromArrayCopySlice.try_from 16#usize core.marker.CopyU8 val7
          let r9 ← core.result.Result.map_err
            Kernel.parse.artifact.decls.BlockReader.declaration.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared2Str
            r8 ()
          match r9 with
          | core.result.Result.Ok val8 =>
            let i2 ← lift (core.num.U128.from_le_bytes val8)
            Result.ok (Sum.inl (reader9, some (Kernel.env.Identity.Theorem i2)))
          | core.result.Result.Err e =>
            let e1 ← Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» e
            Result.ok (Sum.inr (core.result.Result.Err e1, reader9))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
      | 3#uscalar => do
        let (r7, reader9) ← Kernel.parse.artifact.wire.Reader.u32 reader8
        match r7 with
        | core.result.Result.Ok val7 =>
          let i2 ← lift (UScalar.cast .Usize val7)
          let (r8, reader10) ← Kernel.parse.artifact.wire.Reader.u32 reader9
          match r8 with
          | core.result.Result.Ok val8 =>
            let i3 ← lift (UScalar.cast .Usize val8)
            let (r9, reader11) ← Kernel.parse.artifact.decls.BlockReader.names self reader10 true
            match r9 with
            | core.result.Result.Ok val9 =>
              let (r10, reader12) ← Kernel.parse.artifact.decls.BlockReader.names self reader11 true
              match r10 with
              | core.result.Result.Ok val10 =>
                let (r11, reader13) ← Kernel.parse.artifact.wire.Reader.u32 reader12
                match r11 with
                | core.result.Result.Ok val11 =>
                  let i4 ← lift (UScalar.cast .Usize val11)
                  let (r12, reader14) ← Kernel.parse.artifact.wire.Reader.flag reader13
                  match r12 with
                  | core.result.Result.Ok val12 =>
                    let (r13, reader15) ← Kernel.parse.artifact.wire.Reader.flag reader14
                    match r13 with
                    | core.result.Result.Ok val13 =>
                      let (r14, reader16) ← Kernel.parse.artifact.wire.Reader.flag reader15
                      match r14 with
                      | core.result.Result.Ok val14 =>
                        Result.ok (Sum.inl (reader16,
                          some (Kernel.env.Identity.Inductive i2 i3 val9 val10 i4 val12 val13 val14)))
                      | core.result.Result.Err e =>
                        Result.ok (Sum.inr (core.result.Result.Err e, reader16))
                    | core.result.Result.Err e =>
                      Result.ok (Sum.inr (core.result.Result.Err e, reader15))
                  | core.result.Result.Err e =>
                    Result.ok (Sum.inr (core.result.Result.Err e, reader14))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err e, reader13))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e, reader12))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e, reader11))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader10))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
      | 4#uscalar => do
        let (r7, reader9) ← Kernel.parse.artifact.wire.Reader.row reader8
        match r7 with
        | core.result.Result.Ok val7 =>
          let r8 ← Kernel.parse.artifact.decls.BlockReader.decl self val7 true
          match r8 with
          | core.result.Result.Ok val8 =>
            let (r9, reader10) ← Kernel.parse.artifact.wire.Reader.u32 reader9
            match r9 with
            | core.result.Result.Ok val9 =>
              let i2 ← lift (UScalar.cast .Usize val9)
              let (r10, reader11) ← Kernel.parse.artifact.wire.Reader.u32 reader10
              match r10 with
              | core.result.Result.Ok val10 =>
                let i3 ← lift (UScalar.cast .Usize val10)
                let (r11, reader12) ← Kernel.parse.artifact.wire.Reader.flag reader11
                match r11 with
                | core.result.Result.Ok val11 =>
                  Result.ok (Sum.inl (reader12,
                    some (Kernel.env.Identity.Constructor val8 i2 i3 val11)))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (core.result.Result.Err e, reader12))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e, reader11))
            | core.result.Result.Err e =>
              Result.ok (Sum.inr (core.result.Result.Err e, reader10))
          | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
        | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, reader9))
      | _ => do
        let e ← core.convert.IntoFrom.into
          Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "invalid kernel artifact declaration identity")
        Result.ok (Sum.inr (core.result.Result.Err e, reader8))) = .ok (.inr p1)) :
    p1.1 ≠ .Ok decl := by
  intro hp1
  split at hs4
  · cases Result.ok_injective hs4
  · obtain ⟨⟨r7, _⟩, _, hs4⟩ := bind_eq_ok hs4
    cases r7 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
    | Ok _ =>
      obtain ⟨r8, _, hs4⟩ := bind_eq_ok hs4
      cases r8 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
      | Ok _ => cases Result.ok_injective hs4
  · obtain ⟨⟨r7, _⟩, _, hs4⟩ := bind_eq_ok hs4
    cases r7 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
    | Ok _ =>
      obtain ⟨r8, _, hs4⟩ := bind_eq_ok hs4
      obtain ⟨r9, _, hs4⟩ := bind_eq_ok hs4
      cases r9 with
      | Err _ =>
        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
        cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
      | Ok _ =>
        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
        cases Result.ok_injective hs4
  · obtain ⟨⟨r7, _⟩, _, hs4⟩ := bind_eq_ok hs4
    cases r7 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
    | Ok _ =>
      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
      obtain ⟨⟨r8, _⟩, _, hs4⟩ := bind_eq_ok hs4
      cases r8 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
      | Ok _ =>
        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
        obtain ⟨⟨r9, _⟩, _, hs4⟩ := bind_eq_ok hs4
        cases r9 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
        | Ok _ =>
          obtain ⟨⟨r10, _⟩, _, hs4⟩ := bind_eq_ok hs4
          cases r10 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
          | Ok _ =>
            obtain ⟨⟨r11, _⟩, _, hs4⟩ := bind_eq_ok hs4
            cases r11 with
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
            | Ok _ =>
              obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
              obtain ⟨⟨r12, _⟩, _, hs4⟩ := bind_eq_ok hs4
              cases r12 with
              | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
              | Ok _ =>
                obtain ⟨⟨r13, _⟩, _, hs4⟩ := bind_eq_ok hs4
                cases r13 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
                | Ok _ =>
                  obtain ⟨⟨r14, _⟩, _, hs4⟩ := bind_eq_ok hs4
                  cases r14 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
                  | Ok _ => cases Result.ok_injective hs4
  · obtain ⟨⟨r7, _⟩, _, hs4⟩ := bind_eq_ok hs4
    cases r7 with
    | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
    | Ok _ =>
      obtain ⟨r8, _, hs4⟩ := bind_eq_ok hs4
      cases r8 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
      | Ok _ =>
        obtain ⟨⟨r9, _⟩, _, hs4⟩ := bind_eq_ok hs4
        cases r9 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
        | Ok _ =>
          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
          obtain ⟨⟨r10, _⟩, _, hs4⟩ := bind_eq_ok hs4
          cases r10 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
          | Ok _ =>
            obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
            obtain ⟨⟨r11, _⟩, _, hs4⟩ := bind_eq_ok hs4
            cases r11 with
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs4); cases hp1
            | Ok _ => cases Result.ok_injective hs4
  · obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
    cases Sum.inr.inj (Result.ok_injective hs4); cases hp1

/-- Every successful `Kernel.parse.artifact.decls.BlockReader.declaration` call sets `decl.name`
to `self.rows.declarations[index]`. -/
theorem parse_artifact_decls_block_reader_declaration_name
    {self : Kernel.parse.artifact.decls.BlockReader}
    {input : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {group : Kernel.parse.artifact.decls.Group}
    {index : Std.Usize}
    {decl : Kernel.env.Decl}
    (h : Kernel.parse.artifact.decls.BlockReader.declaration self input reader group index =
      .ok (.Ok decl, reader')) :
    index.val < self.rows.declarations.val.length ∧
    decl.name = self.rows.declarations.val[index.val]! := by
  unfold Kernel.parse.artifact.decls.BlockReader.declaration at h
  obtain ⟨⟨r, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨⟨r1, reader2⟩, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val1 =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inr p =>
        have hp1 : p.1 = .Ok decl := congrArg Prod.fst (Result.ok_injective h)
        clear h
        exfalso
        cases val with
        | false => cases Result.ok_injective hs
        | true =>
          cases val1 with
          | false => cases Result.ok_injective hs
          | true =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Sum.inr.inj (Result.ok_injective hs)
            cases hp1
      | inl reader3 =>
        obtain ⟨⟨r2, reader4⟩, _, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok val2 =>
          obtain ⟨i1, _, h⟩ := bind_eq_ok h
          by_cases hne : (alloc.vec.Vec.len val2 != i1) = true
          · rw [ite_eq_left hne] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases (Prod.mk.inj (Result.ok_injective h)).1
          · rw [ite_eq_right hne] at h
            obtain ⟨b, _, h⟩ := bind_eq_ok h
            cases b with
            | true =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases (Prod.mk.inj (Result.ok_injective h)).1
            | false =>
              obtain ⟨⟨r3, reader5⟩, _, h⟩ := bind_eq_ok h
              cases r3 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
              | Ok val3 =>
                obtain ⟨⟨r4, reader6⟩, _, h⟩ := bind_eq_ok h
                cases r4 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok val4 =>
                  obtain ⟨b1, _, h⟩ := bind_eq_ok h
                  by_cases hgen : (b1 != decide (val4 = 5#u8)) = true
                  · rw [ite_eq_left hgen] at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases (Prod.mk.inj (Result.ok_injective h)).1
                  · rw [ite_eq_right hgen] at h
                    obtain ⟨b2, _, h⟩ := bind_eq_ok h
                    obtain ⟨s2, _, h⟩ := bind_eq_ok h
                    obtain ⟨b3, _, h⟩ := bind_eq_ok h
                    obtain ⟨r5, _, h⟩ := bind_eq_ok h
                    cases r5 with
                    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                    | Ok val5 =>
                      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                      cases s3 with
                      | inr p =>
                        have hp1 : p.1 = .Ok decl := congrArg Prod.fst (Result.ok_injective h)
                        exact absurd hp1 (declaration_s3_inr_err_sad hs3)
                      | inl p =>
                        rcases p with ⟨reader7, kind⟩
                        obtain ⟨⟨r6, reader8⟩, _, h⟩ := bind_eq_ok h
                        cases r6 with
                        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                        | Ok val6 =>
                          obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                          cases s4 with
                          | inr p1 =>
                            have hp1 : p1.1 = .Ok decl := congrArg Prod.fst (Result.ok_injective h)
                            exact absurd hp1 (declaration_s4_inr_err_sad hs4)
                          | inl p1 =>
                            rcases p1 with ⟨reader9, identity⟩
                            obtain ⟨o, _, h⟩ := bind_eq_ok h
                            obtain ⟨s5, _, h⟩ := bind_eq_ok h
                            obtain ⟨⟨kind1, allowed⟩, _, h⟩ := bind_eq_ok h
                            cases allowed with
                            | false =>
                              obtain ⟨_, _, h⟩ := bind_eq_ok h
                              cases (Prod.mk.inj (Result.ok_injective h)).1
                            | true =>
                              obtain ⟨o1, _, h⟩ := bind_eq_ok h
                              obtain ⟨b4, _, h⟩ := bind_eq_ok h
                              cases b4 with
                              | false =>
                                obtain ⟨_, _, h⟩ := bind_eq_ok h
                                cases (Prod.mk.inj (Result.ok_injective h)).1
                              | true =>
                                obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                                obtain ⟨o2, _, h⟩ := bind_eq_ok h
                                have hdeq := core.result.Result.Ok.inj
                                  (Prod.mk.inj (Result.ok_injective h)).1
                                subst hdeq
                                exact vec_index_ok_sad hi2

/-- `SessionDeclareInv` and whole-`views` preservation across `Kernel.quotient.check_replayed`
on every normal return (`Ok` and all 7 inner `Err` exits). -/
theorem quotient_check_replayed_inv (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {d : Kernel.env.Decl} {display : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.quotient.check_replayed input d display = .ok (r, input')) :
    SessionDeclareInv input input' bounds niBounds ∧
    input'.views = input.views := by
  unfold Kernel.quotient.check_replayed at h
  cases hdk : d.kind with
  | Axiom => simp only [hdk] at h; simp at h
  | Definition _ _ => simp only [hdk] at h; simp at h
  | Opaque => simp only [hdk] at h; simp at h
  | Inductive _ _ _ _ _ _ _ _ _ => simp only [hdk] at h; simp at h
  | Constructor _ _ _ => simp only [hdk] at h; simp at h
  | Recursor _ _ _ _ _ _ _ => simp only [hdk] at h; simp at h
  | Quot kind =>
    simp only [hdk] at h
    obtain ⟨kind1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl⟩
    | Ok val =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl⟩
      | false =>
        obtain ⟨o, _, h⟩ := bind_eq_ok h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl⟩
        | Ok val1 =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨b2, _, h⟩ := bind_eq_ok h
          obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
          have hs3_inv :
              match s3 with
              | .inl (e, _) =>
                SessionDeclareInv input { input with env := e } bounds niBounds
              | .inr (_, inp') =>
                SessionDeclareInv input inp' bounds niBounds ∧ inp'.views = input.views := by
            cases b2 with
            | false =>
              cases Result.ok_injective hs3
              exact sessionDeclareInv_refl hcore hinv hf
            | true =>
              obtain ⟨⟨mk_disp, e⟩, hname, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hdi_e, _⟩ := env_name_declare_inv_sad w64 hcore hinv hf hname
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨r2, _, hs3⟩ := bind_eq_ok hs3
              cases r2 with
              | Ok _ =>
                cases Result.ok_injective hs3
                exact hdi_e
              | Err _ =>
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                exact ⟨hdi_e, rfl⟩
          cases s3 with
          | inr _ =>
            cases Result.ok_injective h
            exact hs3_inv
          | inl p =>
            rcases p with ⟨e, mk1⟩
            obtain ⟨b3, _, h⟩ := bind_eq_ok h
            obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
            cases s4 with
            | inr _ =>
              cases Result.ok_injective h
              cases b3 with
              | false => cases Result.ok_injective hs4
              | true =>
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                cases r2 with
                | Ok _ => cases Result.ok_injective hs4
                | Err _ =>
                  obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                  cases Sum.inr.inj (Result.ok_injective hs4)
                  exact ⟨hs3_inv, rfl⟩
            | inl eq =>
              obtain ⟨l, _, h⟩ := bind_eq_ok h
              obtain ⟨s5, _, h⟩ := bind_eq_ok h
              obtain ⟨⟨r2, input1⟩, hcp, h⟩ := bind_eq_ok h
              obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩ :=
                quotient_check_primitive_frame_eq hcp
              have hdi_cp : SessionDeclareInv { input with env := e } input1 bounds niBounds :=
                sessionDeclareInv_of_frame_eq hs3_inv.1 hs3_inv.2.2.2.1 hs3_inv.2.2.2.2.1
                  hcl hna hnk hni hcni hns hviews hwr
              have hdi1 : SessionDeclareInv input input1 bounds niBounds :=
                sessionDeclareInv_trans hs3_inv hdi_cp
              cases r2 with
              | Err _ =>
                cases Result.ok_injective h
                exact ⟨hdi1, hviews⟩
              | Ok _ =>
                obtain ⟨b4, _, h⟩ := bind_eq_ok h
                cases b4 with
                | false =>
                  cases Result.ok_injective h
                  exact ⟨hdi1, hviews⟩
                | true =>
                  obtain ⟨b5, _, h⟩ := bind_eq_ok h
                  cases b5 with
                  | false =>
                    cases Result.ok_injective h
                    exact ⟨hdi1, hviews⟩
                  | true =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨r3, _, h⟩ := bind_eq_ok h
                    cases r3 with
                    | Ok _ =>
                      cases Result.ok_injective h
                      exact ⟨hdi1, hviews⟩
                    | Err _ =>
                      cases Result.ok_injective h
                      exact ⟨hdi1, hviews⟩

/-! ## Section 5: Block Replay Phase (`BlockReader.read_block`, `read_blocks`) -/

private theorem read_block_loop0_loop0_inv_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {i : Std.U32} {group g : Kernel.parse.artifact.decls.Group}
    {size start i1 : Std.Usize} {r : Kernel.parse.artifact.wire.Reader}
    {bounds niBounds : List Nat} :
    ∀ iter input input' r',
      SessionCoreWF input →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      ArtifactDeclsRowsBounded self.rows self.directory (sessionArenaLen input.env.names) →
      (∀ n ∈ iter.iter.val, n.val < sessionArenaLen input.env.names) →
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0 self iter i input r group
        size start i1 g = .ok (input', r') →
      SessionDeclareInv input input' bounds niBounds := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro _ ih iter input input' r' hcore hinv hf hrb hnames hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, hnext, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    cases Result.ok_injective hloop
    exact sessionDeclareInv_refl hcore hinv hf
  | some p =>
    rcases p with ⟨i2, nm⟩
    have hcons := enumerate_into_iter_next_some_sad hnext
    have hname_lt : nm.val < sessionArenaLen input.env.names :=
      hnames nm (by rw [hcons]; exact List.mem_cons_self)
    have htail : ∀ n ∈ iter1.iter.val, n.val < sessionArenaLen input.env.names :=
      fun n hn => hnames n (by rw [hcons]; exact List.mem_cons_of_mem _ hn)
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨i4, hi4, hloop⟩ := bind_eq_ok hloop
    have hdisp_lt : i4.val < sessionArenaLen input.env.names :=
      hrb.2.2 i4 (vec_index_mem_sad hi4)
    obtain ⟨input1, hreg, hloop⟩ := bind_eq_ok hloop
    have hdi1 := register_artifact_declaration_declare_inv_sad hcore hinv hf hname_lt hdisp_lt hreg
    have hle1 := hdi1.2.2.2.2.2.2.2.2
    have hrec := ih iter1 input1 input' r'
      hdi1.1 hdi1.2.2.2.1 hdi1.2.2.2.2.1
      (artifactDeclsRowsBounded_mono hle1 hrb)
      (fun n hn => Nat.lt_of_lt_of_le (htail n hn) hle1)
      hloop
    exact sessionDeclareInv_trans hdi1 hrec

private theorem read_block_loop0_loop1_inv_sad
    {d : Kernel.parse.artifact.decls.Directory}
    {r : Kernel.parse.artifact.wire.Reader} {start : Std.Usize}
    {bounds niBounds : List Nat} :
    ∀ declarations input i res,
      SessionCoreWF input →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      (∀ disp ∈ d.display.val, disp.val < sessionArenaLen input.env.names) →
      (∀ decl ∈ declarations.val, decl.name.val < sessionArenaLen input.env.names) →
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1 d declarations input r
        start i = .ok res →
      SessionDeclareInv input (match res with | .inl (inp', _) => inp' | .inr (_, inp', _) => inp')
        bounds niBounds := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro _ ih declarations input i res hcore hinv hf hdisp_all hdecls hloop
  dsimp only at hloop
  obtain ⟨⟨o, declarations1⟩, hpop, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    cases Result.ok_injective hloop
    exact sessionDeclareInv_refl hcore hinv hf
  | some declaration1 =>
    obtain ⟨hmem, hsub⟩ := vec_pop_some_sad hpop
    have hname_lt : declaration1.name.val < sessionArenaLen input.env.names :=
      hdecls declaration1 hmem
    obtain ⟨⟨r1, input1⟩, hins, hloop⟩ := bind_eq_ok hloop
    obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩ := parse_input_insert_decl_frame_eq hins
    have hdi1 : SessionDeclareInv input input1 bounds niBounds :=
      sessionDeclareInv_of_frame_eq hcore hinv hf hcl hna hnk hni hcni hns hviews hwr
    have hle1 := hdi1.2.2.2.2.2.2.2.2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hloop
      exact hdi1
    | Ok _ =>
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨i2, hi2, hloop⟩ := bind_eq_ok hloop
      have hdisp_lt : i2.val < sessionArenaLen input1.env.names :=
        Nat.lt_of_lt_of_le (hdisp_all i2 (vec_index_mem_sad hi2)) hle1
      obtain ⟨input2, hreg, hloop⟩ := bind_eq_ok hloop
      have hdi2 := register_artifact_declaration_declare_inv_sad
        hdi1.1 hdi1.2.2.2.1 hdi1.2.2.2.2.1
        (Nat.lt_of_lt_of_le hname_lt hle1) hdisp_lt hreg
      have hdi12 := sessionDeclareInv_trans hdi1 hdi2
      have hle12 := hdi12.2.2.2.2.2.2.2.2
      obtain ⟨i3, _, hloop⟩ := bind_eq_ok hloop
      have hrec := ih declarations1 input2 i3 res
        hdi12.1 hdi12.2.2.2.1 hdi12.2.2.2.2.1
        (fun disp hdm => Nat.lt_of_lt_of_le (hdisp_all disp hdm) hle12)
        (fun decl hd => Nat.lt_of_lt_of_le (hdecls decl (hsub decl hd)) hle12)
        hloop
      exact sessionDeclareInv_trans hdi12 hrec

private theorem read_block_loop0_inv_sad (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.artifact.decls.BlockReader}
    {i : Std.U32} {input : Kernel.parse.Input}
    {group : Kernel.parse.artifact.decls.Group}
    {size start : Std.Usize} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrb : ArtifactDeclsRowsBounded self.rows self.directory (sessionArenaLen input.env.names)) :
    ∀ reader declarations i1 r input' reader',
      (∀ decl ∈ declarations.val, decl.name.val < sessionArenaLen input.env.names) →
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0 self i input reader group size start
        declarations i1 = .ok (r, input', reader') →
      SessionDeclareInv input input' bounds niBounds := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0
  intro _ ih reader declarations i1 r input' reader' hdecls hloop
  dsimp only at hloop
  by_cases hlt : i1 < size
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨⟨r0, reader1⟩, hdecl, hloop⟩ := bind_eq_ok hloop
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hloop
      exact sessionDeclareInv_refl hcore hinv hf
    | Ok val =>
      obtain ⟨hidx_lt, hname_eq⟩ := parse_artifact_decls_block_reader_declaration_name hdecl
      have hval_mem : val.name ∈ self.rows.declarations.val := by
        rw [hname_eq, getElem!_pos self.rows.declarations.val _ hidx_lt]
        exact List.getElem_mem hidx_lt
      have hval_lt : val.name.val < sessionArenaLen input.env.names := hrb.2.1 val.name hval_mem
      obtain ⟨declarations1, hpush, hloop⟩ := bind_eq_ok hloop
      have hpush_val := vec_push_val_sad hpush
      obtain ⟨i3, _, hloop⟩ := bind_eq_ok hloop
      refine ih reader1 declarations1 i3 r input' reader' ?_ hloop
      intro d hd
      simp only [hpush_val, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hdecls d hd
      · exact hval_lt
  · rw [ite_eq_right hlt] at hloop
    obtain ⟨b, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases s with
    | inr _ =>
      cases Result.ok_injective hloop
      cases b with
      | false => cases Result.ok_injective hs
      | true =>
        obtain ⟨b1, _, hs⟩ := bind_eq_ok hs
        cases b1 with
        | false => cases Result.ok_injective hs
        | true =>
          obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
          obtain ⟨m, hm, hs⟩ := bind_eq_ok hs
          obtain ⟨names, hcol, hs⟩ := bind_eq_ok hs
          have hnames_val : names.val = declarations.val.map (·.name) := by
            have hcol_val := collect_map_slice_sad
              (g := fun (d : Kernel.env.Decl) => d.name)
              (fun _ x => ⟨(), rfl⟩) hcol
            unfold core.iter.traits.iterator.Iterator.map.default at hm
            cases Result.ok_injective hm
            unfold core.slice.Slice.iter at hi2
            cases Result.ok_injective hi2
            simpa [sliceRest_sad, alloc.vec.Vec.deref, Slice.from_val] using hcol_val
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨rm, input1⟩, hmd, hs⟩ := bind_eq_ok hs
          obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩ :=
            parse_input_mutual_definitions_frame_eq hmd
          have hdi1 : SessionDeclareInv input input1 bounds niBounds :=
            sessionDeclareInv_of_frame_eq hcore hinv hf hcl hna hnk hni hcni hns hviews hwr
          cases rm with
          | Err _ =>
            cases Sum.inr.inj (Result.ok_injective hs)
            exact hdi1
          | Ok _ =>
            obtain ⟨ii1, hii1, hs⟩ := bind_eq_ok hs
            obtain ⟨iter, hiter, hs⟩ := bind_eq_ok hs
            obtain ⟨⟨input2, r1⟩, hloop0, hs⟩ := bind_eq_ok hs
            cases Sum.inr.inj (Result.ok_injective hs)
            have hiter_val : iter.iter.val = names.val := by
              unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
              cases Result.ok_injective hiter
              unfold alloc.vec.IntoIteratorVec.into_iter at hii1
              cases Result.ok_injective hii1
              rfl
            have hle1 := hdi1.2.2.2.2.2.2.2.2
            have hdi2 := read_block_loop0_loop0_inv_sad iter input1 input' reader'
              hdi1.1 hdi1.2.2.2.1 hdi1.2.2.2.2.1
              (artifactDeclsRowsBounded_mono hle1 hrb)
              (fun n hn => by
                rw [hiter_val, hnames_val] at hn
                obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
                exact Nat.lt_of_lt_of_le (hdecls d hd) hle1)
              hloop0
            exact sessionDeclareInv_trans hdi1 hdi2
    | inl _ =>
      obtain ⟨b1, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
      cases s1 with
      | inr _ =>
        cases Result.ok_injective hloop
        have hpeq : input' = input := by
          cases b1 with
          | false => cases Result.ok_injective hs1
          | true =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
            cases b2 with
            | false =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              cases Sum.inr.inj (Result.ok_injective hs1); rfl
            | true =>
              obtain ⟨rq, _, hs1⟩ := bind_eq_ok hs1
              cases rq with
              | Ok _ => cases Result.ok_injective hs1
              | Err _ => cases Sum.inr.inj (Result.ok_injective hs1); rfl
        subst hpeq
        exact sessionDeclareInv_refl hcore hinv hf
      | inl _ =>
        obtain ⟨b2, _, hloop⟩ := bind_eq_ok hloop
        obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
        cases s2 with
        | inr _ =>
          cases Result.ok_injective hloop
          have hpeq : input' = input := by
            cases b2 with
            | false => cases Result.ok_injective hs2
            | true =>
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨b3, _, hs2⟩ := bind_eq_ok hs2
              cases b3 with
              | true => cases Result.ok_injective hs2
              | false =>
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                cases Sum.inr.inj (Result.ok_injective hs2); rfl
          subst hpeq
          exact sessionDeclareInv_refl hcore hinv hf
        | inl _ =>
          obtain ⟨b3, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
          have hs3_inv :
              match s3 with
              | .inl (d_dir, input1) =>
                d_dir = self.directory ∧ SessionDeclareInv input input1 bounds niBounds
              | .inr (_, input1, _) =>
                SessionDeclareInv input input1 bounds niBounds := by
            cases b3 with
            | false =>
              cases Result.ok_injective hs3
              exact ⟨rfl, sessionDeclareInv_refl hcore hinv hf⟩
            | true =>
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨b4, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
              have hs4_eq : s4 = s3 := by cases s4 <;> exact Result.ok_injective hs3
              subst hs4_eq
              cases b4 with
              | false =>
                cases Result.ok_injective hs4
                exact ⟨rfl, sessionDeclareInv_refl hcore hinv hf⟩
              | true =>
                obtain ⟨d1, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨i2, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨⟨rq, input1⟩, hqr, hs4⟩ := bind_eq_ok hs4
                have hdi_q := (quotient_check_replayed_inv w64 hcore hinv hf hqr).1
                cases rq with
                | Ok _ => cases Result.ok_injective hs4; exact ⟨rfl, hdi_q⟩
                | Err _ => cases Result.ok_injective hs4; exact hdi_q
          cases s3 with
          | inr _ =>
            cases Result.ok_injective hloop
            exact hs3_inv
          | inl p =>
            rcases p with ⟨d_dir, input1⟩
            obtain ⟨rfl, hdi1⟩ := hs3_inv
            obtain ⟨b4, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨size1, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨o, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨rc, _, hloop⟩ := bind_eq_ok hloop
            cases rc with
            | Err _ =>
              obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
              cases Result.ok_injective hloop
              exact hdi1
            | Ok val =>
              obtain ⟨⟨s4, deref_mut_back⟩, hdm, hloop⟩ := bind_eq_ok hloop
              obtain ⟨s5, hs5, hloop⟩ := bind_eq_ok hloop
              obtain ⟨s6, hs6, hloop⟩ := bind_eq_ok hloop
              have hdm_eq := (Result.ok_injective hdm).symm
              have hs5_eq := (Result.ok_injective hs5).symm
              subst hs5_eq
              have hrev : (deref_mut_back (core.slice.Slice.reverse s4)).val =
                  declarations.val.reverse := by
                have h1 : s4 = (alloc.vec.Vec.deref_mut declarations).1 := congrArg Prod.fst hdm_eq
                have h2 : deref_mut_back = (alloc.vec.Vec.deref_mut declarations).2 :=
                  congrArg Prod.snd hdm_eq
                rw [h1, h2]
                exact vec_deref_mut_reverse_val_sad declarations
              have hle1 := hdi1.2.2.2.2.2.2.2.2
              have hdi_cnt : SessionDeclareInv input { input1 with count := val } bounds niBounds :=
                hdi1
              have hdi_loop1 := read_block_loop0_loop1_inv_sad
                (deref_mut_back (core.slice.Slice.reverse s4))
                { input1 with count := val } 0#usize s6
                hdi_cnt.1 hdi_cnt.2.2.2.1 hdi_cnt.2.2.2.2.1
                (fun disp hdm_mem => Nat.lt_of_lt_of_le (hrb.2.2 disp hdm_mem) hle1)
                (fun decl hd => by
                  rw [hrev, List.mem_reverse] at hd
                  exact Nat.lt_of_lt_of_le (hdecls decl hd) hle1)
                hs6
              cases s6 with
              | inl _ =>
                cases Result.ok_injective hloop
                exact sessionDeclareInv_trans hdi_cnt hdi_loop1
              | inr _ =>
                cases Result.ok_injective hloop
                exact sessionDeclareInv_trans hdi_cnt hdi_loop1

/-- `SessionDeclareInv` preservation across `Kernel.parse.artifact.decls.BlockReader.read_block`
on every normal return (`Ok` and all inner `Err` exits). -/
theorem parse_artifact_decls_block_reader_read_block_inv (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.artifact.decls.BlockReader}
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {group : Kernel.parse.artifact.decls.Group}
    {size start : Std.Usize}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrows : ArtifactDeclsRowsBounded self.rows self.directory (sessionArenaLen input.env.names))
    (h : Kernel.parse.artifact.decls.BlockReader.read_block self input reader group size start =
      .ok (r, input', reader')) :
    SessionDeclareInv input input' bounds niBounds := by
  unfold Kernel.parse.artifact.decls.BlockReader.read_block at h
  exact read_block_loop0_inv_sad w64 hcore hinv hf hrows reader
    (alloc.vec.Vec.new Kernel.env.Decl) 0#usize r input' reader'
    (fun _ hd => by simp [alloc.vec.Vec.new] at hd) h

private theorem read_blocks_loop_inv_sad (w64 : System.Platform.numBits = 64)
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {needs : Slice Kernel.parse.artifact.arena.Needs}
    {rows : Kernel.parse.artifact.arena.Rows}
    {directory : Kernel.parse.artifact.decls.Directory}
    {bounds niBounds : List Nat} :
    ∀ input reader index block r input' reader',
      SessionCoreWF input →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      ArtifactDeclsRowsBounded rows directory (sessionArenaLen input.env.names) →
      Kernel.parse.artifact.decls.read_blocks_loop imported needs input reader rows directory
        index block = .ok (r, input', reader') →
      SessionDeclareInv input input' bounds niBounds := by
  partial_induct Kernel.parse.artifact.decls.read_blocks_loop
  intro _ ih input reader index block r input' reader' hcore hinv hf hrows hloop
  dsimp only at hloop
  by_cases hlt : block < alloc.vec.Vec.len directory.groups
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨group, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨size, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨r0, _, hloop⟩ := bind_eq_ok hloop
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hloop
      exact sessionDeclareInv_refl hcore hinv hf
    | Ok _ =>
      obtain ⟨⟨r1, input1, reader1⟩, hblk, hloop⟩ := bind_eq_ok hloop
      have hdi1 := parse_artifact_decls_block_reader_read_block_inv w64 hcore hinv hf hrows hblk
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hloop
        exact hdi1
      | Ok _ =>
        obtain ⟨index1, _, hloop⟩ := bind_eq_ok hloop
        obtain ⟨block1, _, hloop⟩ := bind_eq_ok hloop
        have hle1 := hdi1.2.2.2.2.2.2.2.2
        have hrec := ih input1 reader1 index1 block1 r input' reader'
          hdi1.1 hdi1.2.2.2.1 hdi1.2.2.2.2.1
          (artifactDeclsRowsBounded_mono hle1 hrows) hloop
        exact sessionDeclareInv_trans hdi1 hrec
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact sessionDeclareInv_refl hcore hinv hf

/-- `SessionDeclareInv` preservation across `Kernel.parse.artifact.decls.read_blocks` on every
normal return (`Ok` and all inner `Err` exits). -/
theorem parse_artifact_decls_read_blocks_inv (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows : Kernel.parse.artifact.arena.Rows}
    {directory : Kernel.parse.artifact.decls.Directory}
    {needs : Slice Kernel.parse.artifact.arena.Needs}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrows : ArtifactDeclsRowsBounded rows directory (sessionArenaLen input.env.names))
    (h : Kernel.parse.artifact.decls.read_blocks input reader imported rows directory needs =
      .ok (r, input', reader')) :
    SessionDeclareInv input input' bounds niBounds := by
  unfold Kernel.parse.artifact.decls.read_blocks at h
  exact read_blocks_loop_inv_sad w64 input reader 0#usize 0#usize r input' reader'
    hcore hinv hf hrows h

/-! ## Section 6: Unconditional `IndexMapsEq` Preservation (`read_directory`, `read_blocks`) -/

private theorem directory_read_block_s5_index_eq_sad
    {d : Kernel.parse.artifact.decls.Directory}
    {input : Kernel.parse.Input}
    {reader2 : Kernel.parse.artifact.wire.Reader}
    {r : Kernel.parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {start index : Std.Usize} {val4 : Std.U32} {val5 : Bool}
    {s5 : _root_.Sum (Kernel.parse.Input × Kernel.parse.artifact.wire.Reader × Std.U32)
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
        (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
        (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
          Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global))}
    (hs5 :
      (if val5 then
        Kernel.parse.artifact.wire.Reader.u32 reader2 >>= fun (r5, reader3) =>
          (match r5 with
          | core.result.Result.Ok val6 =>
            lift (UScalar.cast .Usize val6) >>= fun parent =>
              if parent >= index then
                core.convert.IntoFrom.into
                  Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "kernel artifact name parent must precede its child") >>= fun e =>
                Result.ok (Sum.inl (core.result.Result.Err e, reader3))
              else
                lift (Std.Usize.wrapping_add start parent) >>= fun i1 =>
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  r.declarations i1 >>= fun actual_parent =>
                lift (Std.Usize.wrapping_add start parent) >>= fun i2 =>
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  d.display i2 >>= fun display_parent =>
                Kernel.env.Environment.name_key input.env val4 >>= fun nk =>
                Kernel.env.NameKey.Insts.CoreCloneClone.clone nk >>= fun nk1 =>
                (match nk1 with
                | Kernel.env.NameKey.Str «prefix» suffix =>
                  if «prefix» = display_parent then
                    lift (alloc.sync.Arc.deref suffix) >>= fun s8 =>
                    Kernel.env.Environment.str_name input.env actual_parent s8 >>= fun («name», e) =>
                    Result.ok (Sum.inr ({ input with env := e }, reader3, «name»))
                  else Result.ok (Sum.inl reader3)
                | _ => Result.ok (Sum.inl reader3)) >>= fun s7 =>
                match s7 with
                | Sum.inl reader4 =>
                  core.convert.IntoFrom.into
                    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                    (toStr "kernel artifact generated name does not extend its parent") >>= fun e =>
                  Result.ok (Sum.inl (core.result.Result.Err e, reader4))
                | Sum.inr t => Result.ok (Sum.inr t)
          | core.result.Result.Err e =>
            Result.ok (Sum.inl (core.result.Result.Err e, reader3))) >>= fun s6 =>
          match s6 with
          | Sum.inl p =>
            let (r6, reader4) := p
            Result.ok (Sum.inr (r6, d.blocks, d.arities, d.display, d.generated,
              input, reader4, r.declarations, reserved))
          | Sum.inr t => Result.ok (Sum.inl t)
      else
        Kernel.parse.views.Input.replay_declaration_name input val4 >>= fun («name», input1) =>
        Result.ok (Sum.inl (input1, reader2, «name»))) = .ok s5) :
    match s5 with
    | .inl (input1, _, _) => SessionIndexRollback.IndexMapsEq input input1
    | .inr (_, _, _, _, _, input1, _, _, _) => SessionIndexRollback.IndexMapsEq input input1 := by
  cases val5 with
  | false =>
    obtain ⟨⟨_, input1⟩, hrep, hs5⟩ := bind_eq_ok hs5
    cases Result.ok_injective hs5
    exact parse_views_replay_declaration_name_index_maps_eq hrep
  | true =>
    obtain ⟨⟨r5, _⟩, _, hs5⟩ := bind_eq_ok hs5
    obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
    cases s6 with
    | inl _ =>
      cases Result.ok_injective hs5
      exact ⟨rfl, rfl, rfl⟩
    | inr _ =>
      cases Result.ok_injective hs5
      cases r5 with
      | Err _ => cases Result.ok_injective hs6
      | Ok _ =>
        obtain ⟨parent, _, hs6⟩ := bind_eq_ok hs6
        dsimp only at hs6
        by_cases hge : parent ≥ index
        · rw [ite_eq_left hge] at hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          cases Result.ok_injective hs6
        · rw [ite_eq_right hge] at hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨display_parent, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨nk1, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
          cases s7 with
          | inl _ =>
            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
            cases Result.ok_injective hs6
          | inr _ =>
            cases Sum.inr.inj (Result.ok_injective hs6)
            cases nk1 with
            | Root => cases Result.ok_injective hs7
            | Num _ _ => cases Result.ok_injective hs7
            | Str pre _ =>
              dsimp only at hs7
              by_cases hpre : pre = display_parent
              · rw [ite_eq_left hpre] at hs7
                obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
                obtain ⟨⟨_, _⟩, _, hs7⟩ := bind_eq_ok hs7
                cases Sum.inr.inj (Result.ok_injective hs7)
                exact ⟨rfl, rfl, rfl⟩
              · rw [ite_eq_right hpre] at hs7
                cases Result.ok_injective hs7

private theorem directory_read_block_s6_index_eq_sad
    {d : Kernel.parse.artifact.decls.Directory}
    {input input1 : Kernel.parse.Input}
    {reader3 : Kernel.parse.artifact.wire.Reader}
    {r : Kernel.parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : Std.U32} {provenance : Kernel.parse.artifact.manifest.Provenance}
    {val g : Kernel.parse.artifact.decls.Group}
    {val1 start index : Std.Usize} {val2 : Array Std.U8 32#usize}
    {s s1 : Slice Std.U8} {val4 nm : Std.U32} {val5 : Bool}
    (h1 : SessionIndexRollback.IndexMapsEq input input1)
    {s6 : _root_.Sum
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
        (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
        (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
          Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global))
      (Kernel.parse.artifact.decls.Directory × Kernel.parse.Input ×
        Kernel.parse.artifact.wire.Reader × Kernel.parse.artifact.arena.Rows ×
        (std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher
          alloc.alloc.Global) × Std.U32 × Kernel.parse.artifact.manifest.Provenance ×
        Kernel.parse.artifact.decls.Group × Std.Usize × (Array Std.U8 32#usize) ×
        Std.Usize × Std.Usize × Kernel.parse.artifact.decls.Group × (Slice Std.U8) ×
        (Slice Std.U8))}
    (hs6 :
      (Kernel.parse.artifact.decls.check_relocation input1 val4 nm >>= fun r5 =>
        match r5 with
        | core.result.Result.Ok _ =>
          Kernel.env.Environment.impl.decls input1.env >>= fun m =>
          Kernel.storage.Map.contains_key Kernel.U32.Insts.CoreHashHash
            core.cmp.EqU32
            Kernel.U32.Insts.Leap_kernelStorageStableHash
            Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
            Kernel.U32.Insts.Leap_kernelStorageStableHash
            (Kernel.core.borrow.Borrow.Blanket Std.U32)
            Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
            m nm >>= fun b1 =>
          (if b1 then
            Result.ok (Sum.inl reserved)
          else
            std.collections.hash.set.HashSet.insert
              core.cmp.EqU32 Kernel.U32.Insts.CoreHashHash
              Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              reserved nm >>= fun (b2, reserved1) =>
            if b2 then
              alloc.vec.Vec.push r.declarations nm >>= fun v =>
              alloc.vec.Vec.push d.display val4 >>= fun v1 =>
              alloc.vec.Vec.push d.generated val5 >>= fun v2 =>
              alloc.vec.Vec.push d.blocks block >>= fun v3 =>
              Kernel.parse.artifact.wire.Reader.u32 reader3 >>= fun (r6, reader4) =>
              match r6 with
              | core.result.Result.Ok val6 =>
                lift (UScalar.cast .Usize val6) >>= fun i1 =>
                alloc.vec.Vec.push d.arities i1 >>= fun v4 =>
                Kernel.parse.artifact.wire.index32 index >>= fun r7 =>
                match r7 with
                | core.result.Result.Ok val7 =>
                  alloc.vec.Vec.push d.addresses (val2, val7) >>= fun v5 =>
                  lift (Std.Usize.wrapping_add index 1#usize) >>= fun index1 =>
                  Result.ok (Sum.inr (Sum.inl
                    ({ groups := d.groups, sizes := d.sizes, blocks := v3, arities := v4,
                       addresses := v5, display := v1, generated := v2 },
                      input1, reader4, { r with declarations := v },
                      reserved1, block, provenance, val, val1, val2, start, index1, g, s, s1)))
                | core.result.Result.Err e =>
                  Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e, v3, v4, v1, v2,
                    input1, reader4, v, reserved1)))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e, v3, d.arities, v1, v2,
                  input1, reader4, v, reserved1)))
            else
              Result.ok (Sum.inl reserved1)) >>= fun s7 =>
          match s7 with
          | Sum.inl reserved1 =>
            core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "duplicate kernel artifact declaration") >>= fun e =>
            Result.ok (Sum.inl (core.result.Result.Err e, d.blocks, d.arities, d.display,
              d.generated, input1, reader3, r.declarations, reserved1))
          | Sum.inr s8 =>
            match s8 with
            | Sum.inl t1 => Result.ok (Sum.inr t1)
            | Sum.inr t1 => Result.ok (Sum.inl t1)
        | core.result.Result.Err _ =>
          Result.ok (Sum.inl (r5, d.blocks, d.arities, d.display, d.generated,
            input1, reader3, r.declarations, reserved))) = .ok s6) :
    match s6 with
    | .inl (_, _, _, _, _, input', _, _, _) => SessionIndexRollback.IndexMapsEq input input'
    | .inr (_, input', _, _, _, b', p', v', v1', v2', st', _, g', s', s1') =>
      SessionIndexRollback.IndexMapsEq input input' ∧
      b' = block ∧ p' = provenance ∧ v' = val ∧ v1' = val1 ∧ v2' = val2 ∧
      st' = start ∧ g' = g ∧ s' = s ∧ s1' = s1 := by
  obtain ⟨r5, _, hs6⟩ := bind_eq_ok hs6
  cases r5 with
  | Err _ => cases Result.ok_injective hs6; exact h1
  | Ok _ =>
    obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
    obtain ⟨b1, _, hs6⟩ := bind_eq_ok hs6
    obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
    cases s7 with
    | inl _ =>
      obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
      cases Result.ok_injective hs6; exact h1
    | inr s8 =>
      cases b1 with
      | true => cases Result.ok_injective hs7
      | false =>
        obtain ⟨⟨b2, _⟩, _, hs7⟩ := bind_eq_ok hs7
        cases b2 with
        | false => cases Result.ok_injective hs7
        | true =>
          obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
          obtain ⟨⟨r6, _⟩, _, hs7⟩ := bind_eq_ok hs7
          cases r6 with
          | Err _ =>
            cases Sum.inr.inj (Result.ok_injective hs7)
            cases Result.ok_injective hs6; exact h1
          | Ok _ =>
            obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
            obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
            obtain ⟨r7, _, hs7⟩ := bind_eq_ok hs7
            cases r7 with
            | Err _ =>
              cases Sum.inr.inj (Result.ok_injective hs7)
              cases Result.ok_injective hs6; exact h1
            | Ok _ =>
              obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
              obtain ⟨_, _, hs7⟩ := bind_eq_ok hs7
              cases Sum.inr.inj (Result.ok_injective hs7)
              cases Result.ok_injective hs6
              exact ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def DirReadBlockS2IndexEq (input : Kernel.parse.Input)
    (block : Std.U32) (provenance : Kernel.parse.artifact.manifest.Provenance)
    (val g : Kernel.parse.artifact.decls.Group)
    (val1 start : Std.Usize) (val2 : Array Std.U8 32#usize)
    (s s1 : Slice Std.U8)
    (s2 : _root_.Sum
      ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
        Kernel.parse.artifact.wire.Reader)
      (_root_.Sum
        (Kernel.parse.artifact.decls.Directory × Kernel.parse.Input ×
          Kernel.parse.artifact.wire.Reader × Kernel.parse.artifact.arena.Rows ×
          (std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher
            alloc.alloc.Global) × Std.U32 × Kernel.parse.artifact.manifest.Provenance ×
          Kernel.parse.artifact.decls.Group × Std.Usize × (Array Std.U8 32#usize) ×
          Std.Usize × Std.Usize × Kernel.parse.artifact.decls.Group × (Slice Std.U8) ×
          (Slice Std.U8))
        ((core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)) ×
          (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) ×
          (alloc.vec.Vec Bool) × Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
          (alloc.vec.Vec Std.U32) × (std.collections.hash.set.HashSet Std.U32
            Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global)))) : Prop :=
  match s2 with
  | .inl _ => True
  | .inr (.inl (_, input1, _, _, _, b', p', v', v1', v2', st', _, g', s', s1')) =>
    SessionIndexRollback.IndexMapsEq input input1 ∧
    b' = block ∧ p' = provenance ∧ v' = val ∧ v1' = val1 ∧ v2' = val2 ∧
    st' = start ∧ g' = g ∧ s' = s ∧ s1' = s1
  | .inr (.inr (_, _, _, _, _, input1, _, _, _)) =>
    SessionIndexRollback.IndexMapsEq input input1

private theorem directory_read_block_loop_index_maps_eq_sad
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {block : Std.U32} {provenance : Kernel.parse.artifact.manifest.Provenance}
    {val g : Kernel.parse.artifact.decls.Group}
    {val1 start : Std.Usize} {val2 : Array Std.U8 32#usize}
    {s s1 : Slice Std.U8} :
    ∀ d input reader r reserved index res,
      Kernel.parse.artifact.decls.Directory.read_block_loop imported d input reader r reserved
        block provenance val val1 val2 start index g s s1 = .ok res →
      match res with
      | .inl (_, _, input', _, _, _) => SessionIndexRollback.IndexMapsEq input input'
      | .inr (_, input', _, _, _) => SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.Directory.read_block_loop
  intro _ ih d input reader r reserved index res hloop
  dsimp only at hloop
  by_cases hlt : index < val1
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r1, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
    have hstep : DirReadBlockS2IndexEq input block provenance val g val1 start val2 s s1 s2 := by
      clear hloop hs3 ih
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; trivial
      | Ok val3 =>
        obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
        cases r2 with
        | Err _ => cases Result.ok_injective hs2; trivial
        | Ok val4 =>
          obtain ⟨s3a, hs3a, hs2⟩ := bind_eq_ok hs2
          cases s3a with
          | inl _ =>
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            exact ⟨rfl, rfl, rfl⟩
          | inr _ =>
            cases Result.ok_injective hs2
            by_cases hz : val4 = 0#u32
            · rw [ite_eq_left hz] at hs3a; cases Result.ok_injective hs3a
            · rw [ite_eq_right hz] at hs3a
              obtain ⟨b, _, hs3a⟩ := bind_eq_ok hs3a
              cases b with
              | true => cases Result.ok_injective hs3a
              | false =>
                obtain ⟨_, _, hs3a⟩ := bind_eq_ok hs3a
                obtain ⟨_, _, hs3a⟩ := bind_eq_ok hs3a
                obtain ⟨r3, _, hs3a⟩ := bind_eq_ok hs3a
                cases r3 with
                | Err _ =>
                  cases Result.ok_injective hs3a
                  exact ⟨rfl, rfl, rfl⟩
                | Ok _ =>
                  obtain ⟨⟨r4, reader2⟩, _, hs3a⟩ := bind_eq_ok hs3a
                  obtain ⟨s4', hs4', hs3a⟩ := bind_eq_ok hs3a
                  cases r4 with
                  | Err _ =>
                    cases Result.ok_injective hs4'
                    cases Result.ok_injective hs3a
                    exact ⟨rfl, rfl, rfl⟩
                  | Ok val5 =>
                    obtain ⟨s5, hs5, hs4'⟩ := bind_eq_ok hs4'
                    have hs5_eq := directory_read_block_s5_index_eq_sad hs5
                    obtain ⟨s6, hs6, hs4'⟩ := bind_eq_ok hs4'
                    cases s5 with
                    | inr _ =>
                      cases Result.ok_injective hs6
                      cases Result.ok_injective hs4'
                      cases Result.ok_injective hs3a
                      exact hs5_eq
                    | inl t =>
                      rcases t with ⟨input1, reader3, nm⟩
                      have hs6_eq := directory_read_block_s6_index_eq_sad hs5_eq hs6
                      cases s6 with
                      | inl _ =>
                        cases Result.ok_injective hs4'
                        cases Result.ok_injective hs3a
                        exact hs6_eq
                      | inr _ =>
                        cases Result.ok_injective hs4'
                        cases Result.ok_injective hs3a
                        exact hs6_eq
    cases s2 with
    | inl _ =>
      cases Result.ok_injective hs3
      cases Result.ok_injective hloop
      exact ⟨rfl, rfl, rfl⟩
    | inr s4 =>
      cases s4 with
      | inl t =>
        cases Result.ok_injective hs3
        clear hs2
        rcases t with ⟨d1, input1, reader4, r1', reserved1, b', p', v', v1', v2', st', index1, g', s', s1'⟩
        obtain ⟨h1, hb', hp', hv', hv1', hv2', hst', hg', hs', hs1'⟩ := hstep
        rw [hb', hp', hv', hv1', hv2', hst', hg', hs', hs1'] at hloop
        have hrec := ih d1 input1 reader4 r1' reserved1 index1 res hloop
        cases res with
        | inl _ => exact SessionIndexRollback.indexMapsEq_trans h1 hrec
        | inr _ => exact SessionIndexRollback.indexMapsEq_trans h1 hrec
      | inr _ =>
        cases Result.ok_injective hs3
        cases Result.ok_injective hloop
        exact hstep
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl⟩

private theorem directory_read_block_index_maps_eq_sad
    {dir dir' : Kernel.parse.artifact.decls.Directory}
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {reserved reserved' : std.collections.hash.set.HashSet Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : Std.U32}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.decls.Directory.read_block dir input reader imported rows
      reserved block provenance = .ok (r, dir', input', reader', rows', reserved')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.decls.Directory.read_block at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | Ok val =>
    obtain ⟨⟨r1, reader2⟩, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    | Ok val1 =>
      change (if val1 = 0#usize then _ else _) = _ at h
      by_cases hz : val1 = 0#usize
      · rw [ite_eq_left hz] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right hz] at h
        obtain ⟨b, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        cases s with
        | inr _ =>
          cases Result.ok_injective h
          cases b with
          | false => cases Result.ok_injective hs
          | true =>
            by_cases hne1 : (val1 != 1#usize) = true
            · rw [ite_eq_left hne1] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Sum.inr.inj (Result.ok_injective hs)
              exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hne1] at hs; cases Result.ok_injective hs
        | inl _ =>
          obtain ⟨⟨r2, reader4⟩, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨r4, _, h⟩ := bind_eq_ok h
            cases r4 with
            | Err _ =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
            | Ok _ =>
              obtain ⟨v, _, h⟩ := bind_eq_ok h
              obtain ⟨v1, _, h⟩ := bind_eq_ok h
              obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
              have hloop := directory_read_block_loop_index_maps_eq_sad
                { dir with groups := v, sizes := v1 } input reader4 rows reserved 0#usize s1 hs1
              cases s1 with
              | inl _ => cases Result.ok_injective h; exact hloop
              | inr _ => cases Result.ok_injective h; exact hloop

private theorem read_directory_loop_index_maps_eq_sad
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {count : Std.Usize} :
    ∀ input reader rows directory reserved block res,
      Kernel.parse.artifact.decls.read_directory_loop imported input reader rows provenance count
        directory reserved block = .ok res →
      match res with
      | .inl (_, input', _, _) => SessionIndexRollback.IndexMapsEq input input'
      | .inr (_, input', _, _) => SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.read_directory_loop
  intro _ ih input reader rows directory reserved block res hloop
  dsimp only at hloop
  by_cases hlt : block < count
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨block1, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨r, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases r with
    | Err _ =>
      cases Result.ok_injective hs
      cases Result.ok_injective hloop
      exact ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨⟨r1, dir1, input1, reader1, rows1, reserved1⟩, hblk, hs⟩ := bind_eq_ok hs
      have h1 := directory_read_block_index_maps_eq_sad hblk
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases Result.ok_injective hloop
        exact h1
      | Ok _ =>
        cases Result.ok_injective hs
        have hrec := ih input1 reader1 rows1 dir1 reserved1 block1 res hloop
        cases res with
        | inl _ => exact SessionIndexRollback.indexMapsEq_trans h1 hrec
        | inr _ => exact SessionIndexRollback.indexMapsEq_trans h1 hrec
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl⟩

/-- Unconditional `IndexMapsEq` preservation across `Kernel.parse.artifact.decls.read_directory`
on every normal return (`Ok` and all partial `Err` exits). -/
theorem parse_artifact_decls_read_directory_index_maps_eq
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Kernel.parse.artifact.decls.Directory
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.decls.read_directory input reader imported rows provenance =
      .ok (r, input', reader', rows')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.decls.read_directory at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | Ok count =>
    obtain ⟨reserved, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hloop := read_directory_loop_index_maps_eq_sad input reader1 rows _ reserved 0#usize s hs
    cases s with
    | inl _ => cases Result.ok_injective h; exact hloop
    | inr _ => cases Result.ok_injective h; exact hloop

private theorem quotient_check_replayed_index_maps_eq_sad
    {input input' : Kernel.parse.Input}
    {d : Kernel.env.Decl} {display : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.quotient.check_replayed input d display = .ok (r, input')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.quotient.check_replayed at h
  cases hdk : d.kind with
  | Axiom => simp only [hdk] at h; simp at h
  | Definition _ _ => simp only [hdk] at h; simp at h
  | Opaque => simp only [hdk] at h; simp at h
  | Inductive _ _ _ _ _ _ _ _ _ => simp only [hdk] at h; simp at h
  | Constructor _ _ _ => simp only [hdk] at h; simp at h
  | Recursor _ _ _ _ _ _ _ => simp only [hdk] at h; simp at h
  | Quot kind =>
    simp only [hdk] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨b2, _, h⟩ := bind_eq_ok h
          obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
          cases s3 with
          | inr _ =>
            cases Result.ok_injective h
            cases b2 with
            | false => cases Result.ok_injective hs3
            | true =>
              obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨r2, _, hs3⟩ := bind_eq_ok hs3
              cases r2 with
              | Ok _ => cases Result.ok_injective hs3
              | Err _ =>
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                cases Sum.inr.inj (Result.ok_injective hs3)
                exact ⟨rfl, rfl, rfl⟩
          | inl p =>
            rcases p with ⟨e, _⟩
            obtain ⟨b3, _, h⟩ := bind_eq_ok h
            obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
            cases s4 with
            | inr _ =>
              cases Result.ok_injective h
              cases b3 with
              | false => cases Result.ok_injective hs4
              | true =>
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                cases r2 with
                | Ok _ => cases Result.ok_injective hs4
                | Err _ =>
                  obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                  cases Sum.inr.inj (Result.ok_injective hs4)
                  exact ⟨rfl, rfl, rfl⟩
            | inl _ =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨⟨r2, input1⟩, hcp, h⟩ := bind_eq_ok h
              obtain ⟨hns, hlv, hex⟩ := quotient_check_primitive_index_maps_eq hcp
              have hcp_eq : SessionIndexRollback.IndexMapsEq input input1 := ⟨hns, hlv, hex⟩
              cases r2 with
              | Err _ => cases Result.ok_injective h; exact hcp_eq
              | Ok _ =>
                obtain ⟨b4, _, h⟩ := bind_eq_ok h
                cases b4 with
                | false => cases Result.ok_injective h; exact hcp_eq
                | true =>
                  obtain ⟨b5, _, h⟩ := bind_eq_ok h
                  cases b5 with
                  | false => cases Result.ok_injective h; exact hcp_eq
                  | true =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨r3, _, h⟩ := bind_eq_ok h
                    cases r3 with
                    | Ok _ => cases Result.ok_injective h; exact hcp_eq
                    | Err _ => cases Result.ok_injective h; exact hcp_eq

private theorem read_block_loop0_loop0_index_maps_eq_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {i : Std.U32} {group g : Kernel.parse.artifact.decls.Group}
    {size start i1 : Std.Usize} {reader : Kernel.parse.artifact.wire.Reader} :
    ∀ iter input input' reader',
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0 self iter i input reader
        group size start i1 g = .ok (input', reader') →
      SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro _ ih iter input input' reader' hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl⟩
  | some p =>
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨input1, hreg, hloop⟩ := bind_eq_ok hloop
    exact SessionIndexRollback.indexMapsEq_trans
      (parse_views_register_artifact_declaration_index_maps_eq hreg)
      (ih iter1 input1 input' reader' hloop)

private theorem read_block_loop0_loop1_index_maps_eq_sad
    {d : Kernel.parse.artifact.decls.Directory}
    {reader : Kernel.parse.artifact.wire.Reader} {start : Std.Usize} :
    ∀ declarations input i res,
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1 d declarations input reader
        start i = .ok res →
      match res with
      | .inl (input', _) => SessionIndexRollback.IndexMapsEq input input'
      | .inr (_, input', _) => SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro _ ih declarations input i res hloop
  dsimp only at hloop
  obtain ⟨⟨o, declarations1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl⟩
  | some decl =>
    obtain ⟨⟨r1, input1⟩, hins, hloop⟩ := bind_eq_ok hloop
    have h1 : SessionIndexRollback.IndexMapsEq input input1 :=
      parse_input_insert_decl_index_maps_eq hins
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hloop
      exact h1
    | Ok _ =>
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨input2, hreg, hloop⟩ := bind_eq_ok hloop
      obtain ⟨i3, _, hloop⟩ := bind_eq_ok hloop
      have h12 := SessionIndexRollback.indexMapsEq_trans h1
        (parse_views_register_artifact_declaration_index_maps_eq hreg)
      have hrec := ih declarations1 input2 i3 res hloop
      cases res with
      | inl _ => exact SessionIndexRollback.indexMapsEq_trans h12 hrec
      | inr _ => exact SessionIndexRollback.indexMapsEq_trans h12 hrec

private theorem read_block_loop0_index_maps_eq_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {i : Std.U32} {group : Kernel.parse.artifact.decls.Group}
    {size start : Std.Usize} {input : Kernel.parse.Input} :
    ∀ reader declarations i1 r input' reader',
      Kernel.parse.artifact.decls.BlockReader.read_block_loop0 self i input reader group size start
        declarations i1 = .ok (r, input', reader') →
      SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.BlockReader.read_block_loop0
  intro _ ih reader declarations i1 r input' reader' hloop
  dsimp only at hloop
  by_cases hlt : i1 < size
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨⟨rd, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    cases rd with
    | Err _ => cases Result.ok_injective hloop; exact ⟨rfl, rfl, rfl⟩
    | Ok val =>
      obtain ⟨declarations1, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨i3, _, hloop⟩ := bind_eq_ok hloop
      exact ih reader1 declarations1 i3 r input' reader' hloop
  · rw [ite_eq_right hlt] at hloop
    obtain ⟨b, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases s with
    | inr _ =>
      cases Result.ok_injective hloop
      cases b with
      | false => cases Result.ok_injective hs
      | true =>
        obtain ⟨b1, _, hs⟩ := bind_eq_ok hs
        cases b1 with
        | false => cases Result.ok_injective hs
        | true =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨rm, input1⟩, hmd, hs⟩ := bind_eq_ok hs
          have h1 : SessionIndexRollback.IndexMapsEq input input1 :=
            parse_input_mutual_definitions_index_maps_eq hmd
          cases rm with
          | Err _ =>
            cases Sum.inr.inj (Result.ok_injective hs)
            exact h1
          | Ok _ =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨⟨_, _⟩, hloop0, hs⟩ := bind_eq_ok hs
            cases Sum.inr.inj (Result.ok_injective hs)
            exact SessionIndexRollback.indexMapsEq_trans h1
              (read_block_loop0_loop0_index_maps_eq_sad _ input1 input' reader' hloop0)
    | inl _ =>
      obtain ⟨b1, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
      cases s1 with
      | inr _ =>
        cases Result.ok_injective hloop
        cases b1 with
        | false => cases Result.ok_injective hs1
        | true =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
          cases b2 with
          | false =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨rfl, rfl, rfl⟩
          | true =>
            obtain ⟨rq, _, hs1⟩ := bind_eq_ok hs1
            cases rq with
            | Ok _ => cases Result.ok_injective hs1
            | Err _ => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨rfl, rfl, rfl⟩
      | inl _ =>
        obtain ⟨b2, _, hloop⟩ := bind_eq_ok hloop
        obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
        cases s2 with
        | inr _ =>
          cases Result.ok_injective hloop
          cases b2 with
          | false => cases Result.ok_injective hs2
          | true =>
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨b3, _, hs2⟩ := bind_eq_ok hs2
            cases b3 with
            | true => cases Result.ok_injective hs2
            | false =>
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Sum.inr.inj (Result.ok_injective hs2); exact ⟨rfl, rfl, rfl⟩
        | inl _ =>
          obtain ⟨b3, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
          have hs3_eq :
              match s3 with
              | .inl (_, input1) => SessionIndexRollback.IndexMapsEq input input1
              | .inr (_, input1, _) => SessionIndexRollback.IndexMapsEq input input1 := by
            cases b3 with
            | false => cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl⟩
            | true =>
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨b4, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
              have hs4_eq : s4 = s3 := by cases s4 <;> exact Result.ok_injective hs3
              subst hs4_eq
              cases b4 with
              | false => cases Result.ok_injective hs4; exact ⟨rfl, rfl, rfl⟩
              | true =>
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                obtain ⟨⟨rq, input1⟩, hqr, hs4⟩ := bind_eq_ok hs4
                have hq := quotient_check_replayed_index_maps_eq_sad hqr
                cases rq with
                | Ok _ => cases Result.ok_injective hs4; exact hq
                | Err _ => cases Result.ok_injective hs4; exact hq
          cases s3 with
          | inr _ => cases Result.ok_injective hloop; exact hs3_eq
          | inl p =>
            rcases p with ⟨_, input1⟩
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
            obtain ⟨rc, _, hloop⟩ := bind_eq_ok hloop
            cases rc with
            | Err _ =>
              obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
              cases Result.ok_injective hloop
              exact hs3_eq
            | Ok val =>
              obtain ⟨⟨_, _⟩, _, hloop⟩ := bind_eq_ok hloop
              obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
              obtain ⟨s6, hs6, hloop⟩ := bind_eq_ok hloop
              have hloop1 := read_block_loop0_loop1_index_maps_eq_sad _
                { input1 with count := val } 0#usize s6 hs6
              cases s6 with
              | inl _ =>
                cases Result.ok_injective hloop
                exact SessionIndexRollback.indexMapsEq_trans hs3_eq hloop1
              | inr _ =>
                cases Result.ok_injective hloop
                exact SessionIndexRollback.indexMapsEq_trans hs3_eq hloop1

private theorem block_reader_read_block_index_maps_eq_sad
    {self : Kernel.parse.artifact.decls.BlockReader}
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {group : Kernel.parse.artifact.decls.Group}
    {size start : Std.Usize}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.decls.BlockReader.read_block self input reader group size start =
      .ok (r, input', reader')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.decls.BlockReader.read_block at h
  exact read_block_loop0_index_maps_eq_sad reader (alloc.vec.Vec.new Kernel.env.Decl) 0#usize
    r input' reader' h

private theorem read_blocks_loop_index_maps_eq_sad
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {needs : Slice Kernel.parse.artifact.arena.Needs}
    {rows : Kernel.parse.artifact.arena.Rows}
    {directory : Kernel.parse.artifact.decls.Directory} :
    ∀ input reader index block r input' reader',
      Kernel.parse.artifact.decls.read_blocks_loop imported needs input reader rows directory index
        block = .ok (r, input', reader') →
      SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.decls.read_blocks_loop
  intro _ ih input reader index block r input' reader' hloop
  dsimp only at hloop
  by_cases hlt : block < alloc.vec.Vec.len directory.groups
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨ri, _, hloop⟩ := bind_eq_ok hloop
    cases ri with
    | Err _ => cases Result.ok_injective hloop; exact ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨⟨r1, input1, reader1⟩, hblk, hloop⟩ := bind_eq_ok hloop
      have h1 := block_reader_read_block_index_maps_eq_sad hblk
      cases r1 with
      | Err _ => cases Result.ok_injective hloop; exact h1
      | Ok _ =>
        obtain ⟨index1, _, hloop⟩ := bind_eq_ok hloop
        obtain ⟨block1, _, hloop⟩ := bind_eq_ok hloop
        exact SessionIndexRollback.indexMapsEq_trans h1
          (ih input1 reader1 index1 block1 r input' reader' hloop)
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl⟩

/-- Unconditional `IndexMapsEq` preservation across `Kernel.parse.artifact.decls.read_blocks` on
every normal return (`Ok` and all partial `Err` exits). -/
theorem parse_artifact_decls_read_blocks_index_maps_eq
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows : Kernel.parse.artifact.arena.Rows}
    {directory : Kernel.parse.artifact.decls.Directory}
    {needs : Slice Kernel.parse.artifact.arena.Needs}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.decls.read_blocks input reader imported rows directory needs =
      .ok (r, input', reader')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.decls.read_blocks at h
  exact read_blocks_loop_index_maps_eq_sad input reader 0#usize 0#usize r input' reader' h

end LeapRefinement.Reader
