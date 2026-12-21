module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.StreamRead
public import LeapRefinement.Reader.SessionCore

/-!
# Packed Artifact Rows Source-to-Lookup (`MappedArtifactRows.from_owned`, `name`, `InstalledRows.from_owned`)

Proves the `names`-table byte layout established by `MappedArtifactRows.from_owned`, total
`.fail`-free lookup for `MappedArtifactRows.row`, `MappedArtifactRows.name`, and
`InstalledRows.get .Names`, and the `name_bound` link through `InstalledRows.from_owned`:

- `MappedArtifactNamesTable`: exact byte-range invariant for the 4-byte count header and 4-byte
  little-endian `names` payload inside `flat.Data.Bytes`.
- `storage_packed_mapped_artifact_rows_from_owned_names_table`: normal return of
  `MappedArtifactRows.from_owned` establishes `MappedArtifactNamesTable mar names.val` and
  `mar.name_bound = name_bound`.
- `storage_packed_mapped_artifact_rows_row_names`, `storage_packed_mapped_artifact_rows_name_eq`,
  and `storage_packed_mapped_artifact_rows_name_bounded`: exact total lookup specifications (proving
  `.fail` impossible) distinguishing out-of-range `none`, over-bound `none`, and bounded `some id`.
- `parse_artifact_installed_rows_from_owned_names_spec`: links `InstalledRows.from_owned` to
  `MappedArtifactNamesTable mar rows.names.val` and `mar.name_bound.val = sessionArenaLen input.env.names`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models

/-! ## Section 1: `names`-Table Byte-Range Invariant -/

/-- Exact `names`-table byte-range invariant on a `Kernel.storage.packed.MappedArtifactRows`:
the backing data is `flat.Data.Bytes raw`, bytes `[0, 4)` hold the little-endian `u32` count
`names.length`, `mar.names` spans `[4, 4 + 4 * names.length)` inside `raw.deref.val`, and those
bytes equal `Leap.Image.leBytes32 names`. -/
def MappedArtifactNamesTable (mar : Kernel.storage.packed.MappedArtifactRows)
    (names : List Std.U32) : Prop :=
  ∃ (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)) (count : Std.U32) (tail : List Std.U8),
    mar.data = Kernel.flat.Data.Bytes raw ∧
    count.val = names.length ∧
    raw.deref.val = (core.num.U32.to_le_bytes count).val ++ Leap.Image.leBytes32 names ++ tail ∧
    mar.names.start.val = 4 ∧
    mar.names.end.val = 4 + 4 * names.length

/-! ## Section 2: Private Helpers -/

private theorem clone_u8_eq_sap (x : Std.U8) : core.clone.CloneU8.clone x = .ok x := rfl

private theorem vec_extend_u8_val_sap {v v' : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok v') :
    v'.val = v.val ++ s.val :=
  vec_extend_from_slice_val clone_u8_eq_sap h

/-- Normal return of `TryFromU32Usize.try_from` followed by `Result.expect` preserves the
`Nat` value of the input `Usize`. -/
theorem try_from_u32_expect_val {n : Std.Usize} {msg : Str}
    {r : core.result.Result Std.U32 core.num.error.TryFromIntError} {m : Std.U32}
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = .ok r)
    (hexp : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = .ok m) :
    m.val = n.val := by
  have hnar : Kernel.snapshot.encode.narrow n = .ok m := by
    unfold Kernel.snapshot.encode.narrow
    rw [hr, Std.bind_ok]
    cases r with
    | Ok v =>
      simp only [core.result.Result.expect] at hexp ⊢
      exact hexp
    | Err _ =>
      simp only [core.result.Result.expect] at hexp
      exact absurd hexp Leap.Image.fail_ne_ok
  exact Leap.Image.narrow_val hnar

/-- Exact byte-output specification for `storage.packed.MappedArtifactRows.from_owned_loop0`:
appends `Leap.Image.leBytes32` of the remaining slice elements to `buf`. -/
theorem mapped_artifact_rows_from_owned_loop0_spec :
    ∀ (k : Nat) (iter : core.slice.iter.Iter Std.U32) (buf buf' : alloc.vec.Vec Std.U8),
      iter.slice.val.length - iter.i = k →
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop0 iter buf = .ok buf' →
      buf'.val = buf.val ++ Leap.Image.leBytes32 (iter.slice.val.drop iter.i) := by
  intro k
  induction k with
  | zero =>
    intro iter buf buf' hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop0.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.slice.iter.IteratorSliceIter.next at hn
    have hlen_eq : iter.slice.len.val = iter.slice.val.length := rfl
    have hnot : ¬ (iter.i < iter.slice.val.length) := by omega
    split at hn
    · omega
    · rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
      cases Result.ok_injective h
      have hnil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hnil, Leap.Image.leBytes32]
  | succ k ih =>
    intro iter buf buf' hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop0.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.slice.iter.IteratorSliceIter.next at hn
    have hlen_eq : iter.slice.len.val = iter.slice.val.length := rfl
    have hlt : iter.i < iter.slice.val.length := by omega
    split at hn
    · rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨a, ha, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
      have ha_eq : a = core.num.U32.to_le_bytes (iter.slice.val[iter.i]'hlt) :=
        (Result.ok_injective ha).symm
      have hs_eq : s = Array.to_slice a := (Result.ok_injective hs).symm
      have hbuf1_val : buf1.val = buf.val ++ (core.num.U32.to_le_bytes (iter.slice.val[iter.i]'hlt)).val := by
        rw [vec_extend_u8_val_sap hbuf1, hs_eq, ha_eq]; simp [Array.to_slice]
      have hk' : iter.slice.val.length - (iter.i + 1) = k := by omega
      have hrec := ih { slice := iter.slice, i := iter.i + 1 } buf1 buf' hk' h
      dsimp only at hrec
      have hdrop : iter.slice.val.drop iter.i =
          (iter.slice.val[iter.i]'hlt) :: iter.slice.val.drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hrec, hbuf1_val, hdrop]
      unfold Leap.Image.leBytes32
      rw [List.flatMap_cons, List.append_assoc]
    · omega

private theorem from_owned_loop1_prefix_sap :
    ∀ iter buf buf',
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop1 iter buf = .ok buf' →
      ∃ tail, buf'.val = buf.val ++ tail := by
  partial_induct Kernel.storage.packed.MappedArtifactRows.from_owned_loop1
  intro _ ih iter buf buf' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨[], by simp⟩
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s, _, h⟩
    rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
    obtain ⟨tail, htail⟩ := ih iter1 buf2 buf' h
    have h1 := vec_extend_u8_val_sap hbuf1
    have h2 := vec_push_ok_spec hbuf2
    exact ⟨s.val ++ [b] ++ tail, by rw [htail, h2, h1]; simp [List.append_assoc]⟩

private theorem from_owned_loop2_prefix_sap :
    ∀ iter buf buf',
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop2 iter buf = .ok buf' →
      ∃ tail, buf'.val = buf.val ++ tail := by
  partial_induct Kernel.storage.packed.MappedArtifactRows.from_owned_loop2
  intro _ ih iter buf buf' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨[], by simp⟩
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s, _, h⟩
    rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
    obtain ⟨tail, htail⟩ := ih iter1 buf1 buf' h
    have h1 := vec_extend_u8_val_sap hbuf1
    exact ⟨s.val ++ tail, by rw [htail, h1, List.append_assoc]⟩

private theorem from_owned_loop3_prefix_sap :
    ∀ iter buf buf',
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop3 iter buf = .ok buf' →
      ∃ tail, buf'.val = buf.val ++ tail := by
  partial_induct Kernel.storage.packed.MappedArtifactRows.from_owned_loop3
  intro _ ih iter buf buf' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨[], by simp⟩
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s, _, h⟩
    rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s1, _, h⟩
    rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
    rcases bind_eq_ok h with ⟨s2, _, h⟩
    rcases bind_eq_ok h with ⟨buf3, hbuf3, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s3, _, h⟩
    rcases bind_eq_ok h with ⟨buf4, hbuf4, h⟩
    obtain ⟨tail, htail⟩ := ih iter1 buf4 buf' h
    have h1 := vec_extend_u8_val_sap hbuf1
    have h2 := vec_extend_u8_val_sap hbuf2
    have h3 := vec_extend_u8_val_sap hbuf3
    have h4 := vec_extend_u8_val_sap hbuf4
    exact ⟨s.val ++ s1.val ++ s2.val ++ s3.val ++ tail, by
      rw [htail, h4, h3, h2, h1]; simp [List.append_assoc]⟩

/-- `storage.packed.artifact_id` decodes the first 4 bytes of any slice starting with
`(core.num.U32.to_le_bytes w).val` as `w`. -/
theorem artifact_id_of_prefix (w : Std.U32) (row : Slice Std.U8) (rest : List Std.U8)
    (hrow : row.val = (core.num.U32.to_le_bytes w).val ++ rest) :
    Kernel.storage.packed.artifact_id row = .ok w := by
  have h4w : (core.num.U32.to_le_bytes w).val.length = 4 :=
    (core.num.U32.to_le_bytes w).property
  have hlen4 : 4 ≤ row.val.length := by
    rw [hrow, List.length_append, h4w]; omega
  have hget : ∀ k (hk : k < 4), row.val[k]? = some (row.val[k]'(by omega)) := fun k hk =>
    List.getElem?_eq_getElem (by omega)
  have u0 : (0#usize : Std.Usize).val = 0 := rfl
  have u1 : (1#usize : Std.Usize).val = 1 := rfl
  have u2 : (2#usize : Std.Usize).val = 2 := rfl
  have u3 : (3#usize : Std.Usize).val = 3 := rfl
  let b0 := row.val[0]'(by omega)
  let b1 := row.val[1]'(by omega)
  let b2 := row.val[2]'(by omega)
  let b3 := row.val[3]'(by omega)
  have hi0 : Slice.index_usize row 0#usize = .ok b0 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, u0, hget 0 (by decide), b0]
  have hi1 : Slice.index_usize row 1#usize = .ok b1 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, u1, hget 1 (by decide), b1]
  have hi2 : Slice.index_usize row 2#usize = .ok b2 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, u2, hget 2 (by decide), b2]
  have hi3 : Slice.index_usize row 3#usize = .ok b3 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, u3, hget 3 (by decide), b3]
  unfold Kernel.storage.packed.artifact_id
  rw [hi0, Std.bind_ok, hi1, Std.bind_ok, hi2, Std.bind_ok, hi3, Std.bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [Leap.Image.from_le_bytes_u32_val]
  let xs : List Std.U8 := [b0, b1, b2, b3]
  have harr : (Array.make (4#usize) xs (by rfl)).val = (core.num.U32.to_le_bytes w).val := by
    apply List.ext_getElem (by simp [xs, h4w])
    intro k hk1 hk2
    have hidx : row.val[k]'(by omega) = (core.num.U32.to_le_bytes w).val[k]'hk2 := by
      have hk_eq := congrArg (fun l => l[k]?) hrow
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem hk2] at hk_eq
      exact Option.some.inj hk_eq
    rcases k with _ | _ | _ | _ | k
    · exact hidx
    · exact hidx
    · exact hidx
    · exact hidx
    · simp [xs] at hk1; omega
  rw [harr, Leap.Image.u32_le_value]

/-- Widening cast from `Std.U32` to `Std.Usize` preserves `.val` on every target where
`2 ^ 32 ≤ Usize.size`. -/
theorem u32_cast_usize_val_native (w : Std.U32) :
    (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  have hlt : w.val < 2 ^ 32 := by
    have := w.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  have hge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    simpa [UScalar.size_def, UScalarTy.numBits] using Leap.Image.usize_size_ge
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hge)

/-! ## Section 3: Public Theorems -/

/-- Every normal return of `storage.packed.MappedArtifactRows.from_owned` establishes
`MappedArtifactNamesTable mar names.val` and records `mar.name_bound = name_bound`. -/
theorem storage_packed_mapped_artifact_rows_from_owned_names_table
    {names levels : Slice Std.U32} {level_parameters : Slice Bool}
    {terms declarations display_names : Slice Std.U32}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {name_bound level_bound term_bound : Std.Usize}
    {mar : Kernel.storage.packed.MappedArtifactRows}
    (h : Kernel.storage.packed.MappedArtifactRows.from_owned
      names levels level_parameters terms declarations display_names addresses
      name_bound level_bound term_bound = .ok mar) :
    MappedArtifactNamesTable mar names.val ∧
    mar.name_bound = name_bound := by
  unfold Kernel.storage.packed.MappedArtifactRows.from_owned at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨total, _, h⟩
  rcases bind_eq_ok h with ⟨r, hr, h⟩
  rcases bind_eq_ok h with ⟨i5, hi5, h⟩
  have hi5_val : i5.val = names.val.length :=
    try_from_u32_expect_val hr hi5
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
  have ha_eq : a = core.num.U32.to_le_bytes i5 := (Result.ok_injective ha).symm
  have hs_eq : s = Array.to_slice a := (Result.ok_injective hs).symm
  have hbuf1_val : buf1.val = (core.num.U32.to_le_bytes i5).val := by
    rw [vec_extend_u8_val_sap hbuf1, hs_eq, ha_eq]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.to_slice]
  have hbuf1_len : (alloc.vec.Vec.len buf1).val = 4 := by
    change buf1.val.length = 4
    rw [hbuf1_val]; exact (core.num.U32.to_le_bytes i5).property
  rcases bind_eq_ok h with ⟨iter, hiter, h⟩
  have hiter_eq : iter = { slice := names, i := 0 } := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    exact (Result.ok_injective hiter).symm
  subst hiter_eq
  rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
  have hbuf2_val : buf2.val = (core.num.U32.to_le_bytes i5).val ++ Leap.Image.leBytes32 names.val := by
    have h0 := mapped_artifact_rows_from_owned_loop0_spec names.val.length { slice := names, i := 0 } buf1 buf2
      (by simp) hbuf2
    simpa [hbuf1_val] using h0
  have hbuf2_len : (alloc.vec.Vec.len buf2).val = 4 + 4 * names.val.length := by
    change buf2.val.length = 4 + 4 * names.val.length
    rw [hbuf2_val, List.length_append, (core.num.U32.to_le_bytes i5).property,
      Leap.Image.leBytes32_length]
    rfl
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨s1, _, h⟩
  rcases bind_eq_ok h with ⟨buf3, hbuf3, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨iter1, _, h⟩
  rcases bind_eq_ok h with ⟨buf4, hbuf4, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨s2, _, h⟩
  rcases bind_eq_ok h with ⟨buf5, hbuf5, h⟩
  rcases bind_eq_ok h with ⟨iter2, _, h⟩
  rcases bind_eq_ok h with ⟨buf6, hbuf6, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨s3, _, h⟩
  rcases bind_eq_ok h with ⟨buf7, hbuf7, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨iter3, _, h⟩
  rcases bind_eq_ok h with ⟨buf8, hbuf8, h⟩
  rcases bind_eq_ok h with ⟨a4, ha4, h⟩
  cases Result.ok_injective h
  have hbuf3_val := vec_extend_u8_val_sap hbuf3
  obtain ⟨t1, ht1⟩ := from_owned_loop1_prefix_sap iter1 buf3 buf4 hbuf4
  have hbuf5_val := vec_extend_u8_val_sap hbuf5
  obtain ⟨t2, ht2⟩ := from_owned_loop2_prefix_sap iter2 buf5 buf6 hbuf6
  have hbuf7_val := vec_extend_u8_val_sap hbuf7
  obtain ⟨t3, ht3⟩ := from_owned_loop3_prefix_sap iter3 buf7 buf8 hbuf8
  have ha4_deref : a4.deref = buf8 := by
    have := (Result.ok_injective ha4).symm
    subst this; rfl
  refine ⟨⟨a4, i5, s1.val ++ t1 ++ s2.val ++ t2 ++ s3.val ++ t3, rfl, hi5_val, ?_,
    hbuf1_len, hbuf2_len⟩, rfl⟩
  rw [ha4_deref, ht3, hbuf7_val, ht2, hbuf5_val, ht1, hbuf3_val, hbuf2_val]
  simp [List.append_assoc]

/-- Total lookup contract for `storage.packed.MappedArtifactRows.row` on the `names` table under
`MappedArtifactNamesTable mar names`: never fails (`.fail` is impossible), returns `.ok none` when
`names.length ≤ index.val`, and returns `.ok (some row)` with
`row.val = (core.num.U32.to_le_bytes (names[index.val]'hlt)).val` when `hlt : index.val < names.length`. -/
theorem storage_packed_mapped_artifact_rows_row_names
    {mar : Kernel.storage.packed.MappedArtifactRows} {names : List Std.U32}
    (ht : MappedArtifactNamesTable mar names) (index : Std.Usize) :
    (names.length ≤ index.val →
      Kernel.storage.packed.MappedArtifactRows.row mar mar.names 4#usize index = .ok none) ∧
    (∀ hlt : index.val < names.length,
      ∃ row : Slice Std.U8,
        Kernel.storage.packed.MappedArtifactRows.row mar mar.names 4#usize index = .ok (some row) ∧
        row.val = (core.num.U32.to_le_bytes (names[index.val]'hlt)).val) := by
  rcases ht with ⟨raw, count, tail, hdata, hcnt, hraw, hstart, hend⟩
  have h4len : (core.num.U32.to_le_bytes count).val.length = 4 :=
    (core.num.U32.to_le_bytes count).property
  have hraw_len : raw.deref.val.length = 4 + 4 * names.length + tail.length := by
    rw [hraw, List.length_append, List.length_append, h4len, Leap.Image.leBytes32_length]
  have hraw_max : raw.deref.val.length ≤ Usize.max := raw.deref.property
  have hbound_pow : 4 + 4 * names.length < 2 ^ UScalarTy.Usize.numBits := by
    have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    omega
  have hrlen_val :
      (UScalar.ofNatCore (mar.names.end.val - mar.names.start.val)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) mar.names.end.hBounds)).val = 4 * names.length := by
    simp only [UScalar.ofNatCore_val_eq, hend, hstart]; omega
  let lenU : Std.Usize := UScalar.ofNatCore (mar.names.end.val - mar.names.start.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) mar.names.end.hBounds)
  have hdiv : (lenU / 4#usize : Result Std.Usize) =
      .ok (UScalar.ofNatCore names.length (by omega)) := by
    change UScalar.div lenU 4#usize = .ok (UScalar.ofNatCore names.length (by omega))
    unfold UScalar.div
    split
    · apply congrArg Result.ok
      apply UScalar.eq_of_val_eq
      change (lenU.bv.udiv (4#usize).bv).toNat = (UScalar.ofNatCore names.length (by omega)).val
      have hudiv : (lenU.bv.udiv (4#usize).bv).toNat = lenU.bv.toNat / (4#usize).bv.toNat :=
        BitVec.toNat_udiv
      rw [hudiv, UScalar.ofNatCore_val_eq]
      change lenU.val / (4#usize : Std.Usize).val = names.length
      have h4 : (4#usize : Std.Usize).val = 4 := rfl
      rw [h4, hrlen_val]; omega
    · rename_i hno
      exact absurd (by decide) hno
  constructor
  · intro hge
    unfold Kernel.storage.packed.MappedArtifactRows.row
    simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
      Std.bind_ok]
    change (lenU / 4#usize >>= fun i1 => _) = _
    rw [hdiv]
    simp only [Bind.bind, Std.bind_ok]
    have hcond : index ≥ UScalar.ofNatCore names.length (by omega) := by
      change (UScalar.ofNatCore names.length (by omega)).val ≤ index.val
      simpa [UScalar.ofNatCore_val_eq] using hge
    simp only [hcond, ↓reduceIte]
  · intro hlt
    have hi2_val : (Std.Usize.wrapping_mul index 4#usize).val = 4 * index.val := by
      rw [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size_def]
      have h4 : (4#usize : Std.Usize).val = 4 := rfl
      rw [h4, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hst_val : (Std.Usize.wrapping_add mar.names.start
        (Std.Usize.wrapping_mul index 4#usize)).val = 4 + 4 * index.val := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hstart, hi2_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hi3_val : (Std.Usize.wrapping_add
        (Std.Usize.wrapping_add mar.names.start (Std.Usize.wrapping_mul index 4#usize))
        4#usize).val = 4 + 4 * index.val + 4 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hst_val]
      have h4 : (4#usize : Std.Usize).val = 4 := rfl
      rw [h4]
      exact Nat.mod_eq_of_lt (by omega)
    have hrange :
        Std.Usize.wrapping_add mar.names.start (Std.Usize.wrapping_mul index 4#usize) ≤
          Std.Usize.wrapping_add
            (Std.Usize.wrapping_add mar.names.start (Std.Usize.wrapping_mul index 4#usize)) 4#usize ∧
        (Std.Usize.wrapping_add
            (Std.Usize.wrapping_add mar.names.start (Std.Usize.wrapping_mul index 4#usize))
            4#usize).val ≤ raw.deref.val.length := by
      refine ⟨?_, by omega⟩
      change (Std.Usize.wrapping_add mar.names.start _).val ≤
        (Std.Usize.wrapping_add _ 4#usize).val
      omega
    have hslice_eq :
        raw.deref.val.slice (4 + 4 * index.val) (4 + 4 * index.val + 4) =
          (core.num.U32.to_le_bytes (names[index.val]'hlt)).val := by
      have hsplit := Leap.Image.leBytes32_split names index.val hlt
      have hpre_len : ((core.num.U32.to_le_bytes count).val ++
          Leap.Image.leBytes32 (names.take index.val)).length = 4 + 4 * index.val := by
        rw [List.length_append, h4len, Leap.Image.leBytes32_length, List.length_take,
          Nat.min_eq_left (by omega)]
      have hword_len : (core.num.U32.to_le_bytes (names[index.val]'hlt)).val.length = 4 :=
        (core.num.U32.to_le_bytes (names[index.val]'hlt)).property
      have hraw' : raw.deref.val =
          ((core.num.U32.to_le_bytes count).val ++ Leap.Image.leBytes32 (names.take index.val)) ++
          ((core.num.U32.to_le_bytes (names[index.val]'hlt)).val ++
          (Leap.Image.leBytes32 (names.drop (index.val + 1)) ++ tail)) := by
        rw [hraw, hsplit]; simp [List.append_assoc]
      rw [hraw', List.slice, List.drop_left' hpre_len]
      have hsub4 : 4 + 4 * index.val + 4 - (4 + 4 * index.val) = 4 := by omega
      rw [hsub4, List.take_left' hword_len]
    have hrow_len_le :
        (raw.deref.val.slice (4 + 4 * index.val) (4 + 4 * index.val + 4)).length ≤ Usize.max := by
      rw [hslice_eq, (core.num.U32.to_le_bytes (names[index.val]'hlt)).property]
      have h4le : 4 ≤ raw.deref.val.length := by omega
      exact h4le.trans hraw_max
    refine ⟨Slice.from (raw.deref.val.slice (4 + 4 * index.val) (4 + 4 * index.val + 4))
      hrow_len_le, ?_, ?_⟩
    · unfold Kernel.storage.packed.MappedArtifactRows.row
      simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
        Std.bind_ok]
      change (lenU / 4#usize >>= fun i1 => _) = _
      rw [hdiv]
      simp only [Bind.bind, Std.bind_ok]
      have hnot : ¬ (index ≥ UScalar.ofNatCore names.length (by omega)) := by
        change ¬ ((UScalar.ofNatCore names.length (by omega)).val ≤ index.val)
        simpa [UScalar.ofNatCore_val_eq] using Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte, lift, Std.bind_ok, hdata, Kernel.flat.Data.bytes,
        alloc.sync.Arc.deref]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        alloc.vec.Vec.deref, hrange.1, hst_val, hi3_val, true_and]
      have hle_raw : 4 + 4 * index.val + 4 ≤ raw.val.length := by
        change 4 + 4 * index.val + 4 ≤ raw.deref.val.length; omega
      simp only [Slice.length, Slice.from_val, hle_raw, ↓reduceIte, Std.bind_ok]
    · simpa [Slice.from_val] using hslice_eq

/-- Exact total lookup specification for `storage.packed.MappedArtifactRows.name` under
`MappedArtifactNamesTable mar names`: never fails (`.fail` is impossible), returning
`.ok (some id)` iff `names[index.val]? = some id` and `id.val < mar.name_bound.val`, and
`.ok none` otherwise (both for out-of-range indices and for over-bound stored IDs). -/
theorem storage_packed_mapped_artifact_rows_name_eq
    {mar : Kernel.storage.packed.MappedArtifactRows} {names : List Std.U32}
    (ht : MappedArtifactNamesTable mar names) (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.name mar index =
      .ok (match names[index.val]? with
           | some id => if id.val < mar.name_bound.val then some id else none
           | none => none) := by
  obtain ⟨hge, hlt⟩ := storage_packed_mapped_artifact_rows_row_names ht index
  unfold Kernel.storage.packed.MappedArtifactRows.name
  by_cases h : index.val < names.length
  · obtain ⟨row, hrow, hrow_val⟩ := hlt h
    rw [hrow, Std.bind_ok]
    dsimp only
    rw [artifact_id_of_prefix (names[index.val]'h) row ([] : List Std.U8) (by simpa using hrow_val),
      Std.bind_ok, lift, Std.bind_ok, core.bool.Bool.then_some, List.getElem?_eq_getElem h]
    congr 1
    have hcast := u32_cast_usize_val_native (names[index.val]'h)
    by_cases hb : (names[index.val]'h).val < mar.name_bound.val
    · have hb' : UScalar.cast .Usize (names[index.val]'h) < mar.name_bound := by
        change (UScalar.cast .Usize (names[index.val]'h)).val < mar.name_bound.val
        rw [hcast]; exact hb
      simp [hb, hb']
    · have hb' : ¬ (UScalar.cast .Usize (names[index.val]'h) < mar.name_bound) := by
        change ¬ ((UScalar.cast .Usize (names[index.val]'h)).val < mar.name_bound.val)
        rw [hcast]; exact hb
      simp [hb, hb']
  · have hge' : names.length ≤ index.val := Nat.le_of_not_lt h
    rw [hge hge', Std.bind_ok, List.getElem?_eq_none hge']

/-- When every source ID in `names` satisfies `id.val < mar.name_bound.val`,
`storage.packed.MappedArtifactRows.name mar index` and `parse.artifact.InstalledRows.get mar
.Names index` never fail and reproduce `names[index.val]?` exactly. -/
theorem storage_packed_mapped_artifact_rows_name_bounded
    {mar : Kernel.storage.packed.MappedArtifactRows} {names : List Std.U32}
    (ht : MappedArtifactNamesTable mar names)
    (hbnd : ∀ id ∈ names, id.val < mar.name_bound.val)
    (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.name mar index = .ok names[index.val]? ∧
    Kernel.parse.artifact.InstalledRows.get mar Kernel.parse.artifact.arena.Table.Names index =
      .ok names[index.val]? := by
  have heq := storage_packed_mapped_artifact_rows_name_eq ht index
  have hsimp :
      (match names[index.val]? with
       | some id => if id.val < mar.name_bound.val then some id else none
       | none => none) = names[index.val]? := by
    cases hget : names[index.val]? with
    | none => rfl
    | some id =>
      have hmem : id ∈ names := List.mem_of_getElem? hget
      simp [hbnd id hmem]
  rw [hsimp] at heq
  exact ⟨heq, heq⟩

/-- Links `parse.artifact.InstalledRows.from_owned` to `MappedArtifactNamesTable` and
`sessionArenaLen input.env.names`: under the native-width bound
`sessionArenaLen input.env.names < 2 ^ System.Platform.numBits`, every normal return establishes
`MappedArtifactNamesTable mar rows.names.val` and `mar.name_bound.val = sessionArenaLen input.env.names`. -/
theorem parse_artifact_installed_rows_from_owned_names_spec
    {input : Kernel.parse.Input} {rows : Kernel.parse.artifact.arena.Rows}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {mar : Kernel.parse.artifact.InstalledRows}
    (hlen : sessionArenaLen input.env.names < 2 ^ System.Platform.numBits)
    (h : Kernel.parse.artifact.InstalledRows.from_owned input rows addresses = .ok mar) :
    MappedArtifactNamesTable mar rows.names.val ∧
    mar.name_bound.val = sessionArenaLen input.env.names := by
  unfold Kernel.parse.artifact.InstalledRows.from_owned at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  unfold Kernel.env.Environment.impl.names at ha
  have ha_eq : a = input.env.names := (Result.ok_injective ha).symm
  subst ha_eq
  rcases bind_eq_ok h with ⟨i1, hi1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨mar1, hmar, h⟩
  cases Result.ok_injective h
  obtain ⟨ht, hnb⟩ := storage_packed_mapped_artifact_rows_from_owned_names_table hmar
  have hb_max : Leap.EndStatement.arenaLen input.env.names ≤ Usize.max := by
    have : sessionArenaLen input.env.names ≤ Usize.max := by
      simpa [Usize.max, Usize.numBits] using Nat.le_sub_one_of_lt hlen
    exact this
  have hi1_val : i1.val = sessionArenaLen input.env.names :=
    Leap.Refinement.Terms.arena_len_of_bounded hb_max hi1
  exact ⟨by simpa [alloc.vec.Vec.deref] using ht, by rw [hnb, hi1_val]⟩

end LeapRefinement.Reader
