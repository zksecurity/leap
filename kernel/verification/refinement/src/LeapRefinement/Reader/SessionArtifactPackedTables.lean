module

public import Kernel
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.StreamRead
public import LeapRefinement.Reader.SessionArtifactPacked
public import LeapRefinement.Reader.SessionArtifactPackedDecls

/-!
# Packed Levels, Terms, and Full Ordered Tables (`MappedArtifactRows.from_owned`, `level`, `term`, `encoded_tables`, `InstalledRows.from_owned`)

Proves the 5-byte `levels` table (separating general raw flag bytes from canonical `FromU8Bool`
flags), the 4-byte `terms` table, the ordered adjacent four-table layout established by
`storage.packed.MappedArtifactRows.from_owned`, full-sequence byte correspondence for
`encoded_tables`, total `.fail`-free lookup specifications for `MappedArtifactRows.level`,
`InstalledRows.level`, `InstalledRows.get .Levels`, `MappedArtifactRows.term`, and
`InstalledRows.get .Terms`, and native-width arena-length bounds through `InstalledRows.from_owned`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models

/-! ## Section 1: Table Layout Definitions & Invariants -/

/-- Raw 5-byte wire layout of one packed level row: 4-byte little-endian `level` ID followed by
one raw flag byte `flag` (which may be `> 1#u8` on arbitrary/malformed raw bytes). -/
def rawLevelRowBytes (level : Std.U32) (flag : Std.U8) : List Std.U8 :=
  (core.num.U32.to_le_bytes level).val ++ [flag]

/-- Concatenation of all 5-byte raw packed level rows. -/
def rawLevelRowsBytes (rows : List (Std.U32 × Std.U8)) : List Std.U8 :=
  rows.flatMap (fun e => rawLevelRowBytes e.1 e.2)

/-- General raw 5-byte `levels`-table byte-range invariant on a
`Kernel.storage.packed.MappedArtifactRows`: backing data is `flat.Data.Bytes raw`, bytes
`[pre.length, pre.length + 4)` hold the little-endian `u32` count `rows.length`, `mar.levels`
spans `[pre.length + 4, pre.length + 4 + 5 * rows.length)`, and those bytes equal
`rawLevelRowsBytes rows` (allowing arbitrary raw flag bytes, including `flag.val > 1`). -/
def MappedArtifactRawLevelsTable (mar : Kernel.storage.packed.MappedArtifactRows)
    (rows : List (Std.U32 × Std.U8)) : Prop :=
  ∃ (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)) (pre tail : List Std.U8) (count : Std.U32),
    mar.data = Kernel.flat.Data.Bytes raw ∧
    count.val = rows.length ∧
    raw.deref.val =
      pre ++ (core.num.U32.to_le_bytes count).val ++ rawLevelRowsBytes rows ++ tail ∧
    mar.levels.start.val = pre.length + 4 ∧
    mar.levels.end.val = pre.length + 4 + 5 * rows.length

/-- Constructed canonical-flag `levels`-table invariant: `levels` and `level_params` have equal
length, and every row's 5th byte is the canonical `core.convert.num.FromU8Bool.from` encoding
(`0#u8` or `1#u8`). -/
def MappedArtifactLevelsTable (mar : Kernel.storage.packed.MappedArtifactRows)
    (levels : List Std.U32) (level_params : List Bool) : Prop :=
  levels.length = level_params.length ∧
  MappedArtifactRawLevelsTable mar
    (levels.zip (level_params.map core.convert.num.FromU8Bool.from))

/-- Exact 4-byte `terms`-table byte-range invariant on a `Kernel.storage.packed.MappedArtifactRows`:
backing data is `flat.Data.Bytes raw`, bytes `[pre.length, pre.length + 4)` hold the little-endian
`u32` count `terms.length`, `mar.terms` spans `[pre.length + 4, pre.length + 4 + 4 * terms.length)`,
and those bytes equal `Leap.Image.leBytes32 terms`. -/
def MappedArtifactTermsTable (mar : Kernel.storage.packed.MappedArtifactRows)
    (terms : List Std.U32) : Prop :=
  ∃ (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)) (pre tail : List Std.U8) (count : Std.U32),
    mar.data = Kernel.flat.Data.Bytes raw ∧
    count.val = terms.length ∧
    raw.deref.val =
      pre ++ (core.num.U32.to_le_bytes count).val ++ Leap.Image.leBytes32 terms ++ tail ∧
    mar.terms.start.val = pre.length + 4 ∧
    mar.terms.end.val = pre.length + 4 + 4 * terms.length

/-- Full ordered four-table byte sequence written by `storage.packed.MappedArtifactRows.from_owned`:
counted `names` (4-byte rows), counted `levels` (5-byte canonical-flag rows), counted `terms`
(4-byte rows), and counted `declarations` (44-byte rows). -/
def packedEncodedTablesBytes
    (names levels : List Std.U32) (level_params : List Bool)
    (terms decls displays : List Std.U32)
    (addrs : List (Array Std.U8 32#usize × Std.U32))
    (cNames cLevels cTerms cDecls : Std.U32) : List Std.U8 :=
  (core.num.U32.to_le_bytes cNames).val ++ Leap.Image.leBytes32 names ++
  (core.num.U32.to_le_bytes cLevels).val ++
    rawLevelRowsBytes (levels.zip (level_params.map core.convert.num.FromU8Bool.from)) ++
  (core.num.U32.to_le_bytes cTerms).val ++ Leap.Image.leBytes32 terms ++
  (core.num.U32.to_le_bytes cDecls).val ++ packedDeclRowsBytes decls displays addrs

/-- Full ordered four-table layout invariant on a `Kernel.storage.packed.MappedArtifactRows`:
backing data is `flat.Data.Bytes raw` equal to `packedEncodedTablesBytes ...`, with all four table
ranges adjacent and separated only by their 4-byte little-endian `u32` count headers. -/
def MappedArtifactAllTables (mar : Kernel.storage.packed.MappedArtifactRows)
    (names levels : List Std.U32) (level_params : List Bool)
    (terms decls displays : List Std.U32)
    (addrs : List (Array Std.U8 32#usize × Std.U32)) : Prop :=
  levels.length = level_params.length ∧
  decls.length = displays.length ∧
  decls.length = addrs.length ∧
  ∃ (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)) (cNames cLevels cTerms cDecls : Std.U32),
    mar.data = Kernel.flat.Data.Bytes raw ∧
    cNames.val = names.length ∧
    cLevels.val = levels.length ∧
    cTerms.val = terms.length ∧
    cDecls.val = decls.length ∧
    raw.deref.val = packedEncodedTablesBytes names levels level_params terms decls displays addrs
      cNames cLevels cTerms cDecls ∧
    mar.names.start.val = 4 ∧
    mar.names.end.val = 4 + 4 * names.length ∧
    mar.levels.start.val = mar.names.end.val + 4 ∧
    mar.levels.end.val = mar.levels.start.val + 5 * levels.length ∧
    mar.terms.start.val = mar.levels.end.val + 4 ∧
    mar.terms.end.val = mar.terms.start.val + 4 * terms.length ∧
    mar.declarations.start.val = mar.terms.end.val + 4 ∧
    mar.declarations.end.val = mar.declarations.start.val + 44 * decls.length

/-! ## Section 2: Private Helpers -/

private theorem rawLevelRowBytes_length_sapt (level : Std.U32) (flag : Std.U8) :
    (rawLevelRowBytes level flag).length = 5 := by
  unfold rawLevelRowBytes
  simp only [List.length_append, List.length_singleton, (core.num.U32.to_le_bytes _).property]
  rfl

private theorem rawLevelRowsBytes_length_sapt (rows : List (Std.U32 × Std.U8)) :
    (rawLevelRowsBytes rows).length = 5 * rows.length :=
  flatMap_const_length rows (fun e => rawLevelRowBytes e.1 e.2) 5
    (fun e _ => rawLevelRowBytes_length_sapt e.1 e.2)

private theorem rawLevelRowsBytes_split_sapt (rows : List (Std.U32 × Std.U8))
    (k : Nat) (hk : k < rows.length) :
    rawLevelRowsBytes rows =
      rawLevelRowsBytes (rows.take k) ++
      rawLevelRowBytes (rows[k]'hk).1 (rows[k]'hk).2 ++
      rawLevelRowsBytes (rows.drop (k + 1)) := by
  have hsplit : rows = rows.take k ++ [rows[k]'hk] ++ rows.drop (k + 1) := by
    have htd := (List.take_append_drop k rows).symm
    have hdrop : rows.drop k = (rows[k]'hk) :: rows.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop] at htd
    exact htd.trans (by simp)
  unfold rawLevelRowsBytes
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]

private theorem range_len_div_eq_sapt (r : core.ops.range.Range Std.Usize)
    (w : Std.Usize) (n : Nat) (hw_pos : 0 < w.val)
    (hdiff : r.end.val - r.start.val = w.val * n)
    (hn : n < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore (r.end.val - r.start.val)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.end.hBounds) / w : Result Std.Usize) =
      .ok (UScalar.ofNatCore n hn) := by
  let lenU : Std.Usize := UScalar.ofNatCore (r.end.val - r.start.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.end.hBounds)
  change UScalar.div lenU w = .ok (UScalar.ofNatCore n hn)
  unfold UScalar.div
  split
  · apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (lenU.bv.udiv w.bv).toNat = (UScalar.ofNatCore n hn).val
    have hudiv : (lenU.bv.udiv w.bv).toNat = lenU.bv.toNat / w.bv.toNat := BitVec.toNat_udiv
    rw [hudiv, UScalar.ofNatCore_val_eq]
    change lenU.val / w.val = n
    have hlen : lenU.val = w.val * n := by simp only [lenU, UScalar.ofNatCore_val_eq, hdiff]
    rw [hlen, Nat.mul_div_right n hw_pos]
  · rename_i hno
    exfalso
    apply hno
    have hne : w.bv ≠ 0 := by
      intro h0
      have hv : w.val = 0 := by
        change w.bv.toNat = 0
        rw [h0]; rfl
      omega
    simpa [bne_iff_ne] using hne

private theorem from_owned_loop1_spec_sapt :
    ∀ (k : Nat) (levels : Slice Std.U32) (params : Slice Bool)
      (idx : Nat) (buf buf' : alloc.vec.Vec Std.U8),
      levels.val.length = params.val.length →
      levels.val.length - idx = k →
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop1
        { fst := { slice := levels, i := idx }, snd := { slice := params, i := idx } } buf =
          .ok buf' →
      buf'.val = buf.val ++
        rawLevelRowsBytes
          ((levels.val.drop idx).zip
            ((params.val.drop idx).map core.convert.num.FromU8Bool.from)) := by
  intro k
  induction k with
  | zero =>
    intro levels params idx buf buf' hlen hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop1.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn
    rcases bind_eq_ok hn with ⟨⟨o1, f1⟩, hf1, hn⟩
    unfold core.slice.iter.IteratorSliceIter.next at hf1
    dsimp only at hf1
    have hlen_l : levels.len.val = levels.val.length := rfl
    split at hf1
    · omega
    · rcases Prod.mk.inj (Result.ok_injective hf1) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
      cases Result.ok_injective h
      have hnil : levels.val.drop idx = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hnil, rawLevelRowsBytes]
  | succ k ih =>
    intro levels params idx buf buf' hlen hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop1.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn
    rcases bind_eq_ok hn with ⟨⟨o1, f1⟩, hf1, hn⟩
    unfold core.slice.iter.IteratorSliceIter.next at hf1
    dsimp only at hf1
    have hlen_l : levels.len.val = levels.val.length := rfl
    have hlen_p : params.len.val = params.val.length := rfl
    have hlt1 : idx < levels.val.length := by omega
    have hlt2 : idx < params.val.length := by omega
    split at hf1
    · rcases Prod.mk.inj (Result.ok_injective hf1) with ⟨rfl, rfl⟩
      rcases bind_eq_ok hn with ⟨⟨o2, f2⟩, hf2, hn⟩
      unfold core.slice.iter.IteratorSliceIter.next at hf2
      dsimp only at hf2
      split at hf2
      · rcases Prod.mk.inj (Result.ok_injective hf2) with ⟨rfl, rfl⟩
        rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
        rcases bind_eq_ok h with ⟨a, ha, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
        rcases bind_eq_ok h with ⟨b, hb, h⟩
        rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
        have ha_eq : a = core.num.U32.to_le_bytes (levels.val[idx]'hlt1) :=
          (Result.ok_injective ha).symm
        have hs_eq : s = Array.to_slice a := (Result.ok_injective hs).symm
        have hb_eq : b = core.convert.num.FromU8Bool.from (params.val[idx]'hlt2) :=
          (Result.ok_injective hb).symm
        have hbuf2_val : buf2.val = buf.val ++
            rawLevelRowBytes (levels.val[idx]'hlt1)
              (core.convert.num.FromU8Bool.from (params.val[idx]'hlt2)) := by
          rw [vec_push_ok_spec hbuf2, vec_extend_from_slice_val (fun _ => rfl) hbuf1,
            hs_eq, ha_eq, hb_eq]
          simp only [rawLevelRowBytes, Array.to_slice, Slice.from_val, List.append_assoc]
        have hrec := ih levels params (idx + 1) buf2 buf' hlen (by omega) h
        have hd1 : levels.val.drop idx = (levels.val[idx]'hlt1) :: levels.val.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt1
        have hd2 : params.val.drop idx = (params.val[idx]'hlt2) :: params.val.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt2
        rw [hrec, hbuf2_val, hd1, hd2]
        unfold rawLevelRowsBytes
        rw [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.append_assoc]
      · omega
    · omega

private theorem from_owned_loop2_spec_sapt :
    ∀ (k : Nat) (iter : core.slice.iter.Iter Std.U32) (buf buf' : alloc.vec.Vec Std.U8),
      iter.slice.val.length - iter.i = k →
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop2 iter buf = .ok buf' →
      buf'.val = buf.val ++ Leap.Image.leBytes32 (iter.slice.val.drop iter.i) := by
  intro k
  induction k with
  | zero =>
    intro iter buf buf' hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop2.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.slice.iter.IteratorSliceIter.next at hn
    have hlen_eq : iter.slice.len.val = iter.slice.val.length := rfl
    split at hn
    · omega
    · rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
      cases Result.ok_injective h
      have hnil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hnil, Leap.Image.leBytes32]
  | succ k ih =>
    intro iter buf buf' hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop2.eq_def] at h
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
      have hbuf1_val : buf1.val =
          buf.val ++ (core.num.U32.to_le_bytes (iter.slice.val[iter.i]'hlt)).val := by
        rw [vec_extend_from_slice_val (fun _ => rfl) hbuf1, hs_eq, ha_eq]
        simp [Array.to_slice]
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

private theorem fromU8Bool_le_one_sapt (b : Bool) :
    (core.convert.num.FromU8Bool.from b).val ≤ 1 := by
  cases b <;> decide

private theorem fromU8Bool_eq_one_sapt (b : Bool) :
    decide (core.convert.num.FromU8Bool.from b = 1#u8) = b := by
  cases b <;> decide

/-! ## Section 3: Public Theorems -/

/-- Every normal return of `storage.packed.MappedArtifactRows.from_owned` establishes
`MappedArtifactAllTables` across all four ordered adjacent tables and records all three bounds
(`name_bound`, `level_bound`, `term_bound`). -/
theorem storage_packed_mapped_artifact_rows_from_owned_all_tables
    {names levels : Slice Std.U32} {level_parameters : Slice Bool}
    {terms declarations display_names : Slice Std.U32}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {name_bound level_bound term_bound : Std.Usize}
    {mar : Kernel.storage.packed.MappedArtifactRows}
    (h : Kernel.storage.packed.MappedArtifactRows.from_owned
      names levels level_parameters terms declarations display_names addresses
      name_bound level_bound term_bound = .ok mar) :
    MappedArtifactAllTables mar names.val levels.val level_parameters.val terms.val
      declarations.val display_names.val addresses.val ∧
    mar.name_bound = name_bound ∧
    mar.level_bound = level_bound ∧
    mar.term_bound = term_bound := by
  unfold Kernel.storage.packed.MappedArtifactRows.from_owned at h
  rcases bind_eq_ok h with ⟨_, hm1, h⟩
  rcases bind_eq_ok h with ⟨_, hm2, h⟩
  rcases bind_eq_ok h with ⟨_, hm3, h⟩
  have hlenL : levels.val.length = level_parameters.val.length :=
    congrArg UScalar.val (packed_massert_ok hm1)
  have hlenD1 : declarations.val.length = display_names.val.length :=
    congrArg UScalar.val (packed_massert_ok hm2)
  have hlenD2 : declarations.val.length = addresses.val.length :=
    congrArg UScalar.val (packed_massert_ok hm3)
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
  -- Names table
  rcases bind_eq_ok h with ⟨r, hr, h⟩
  rcases bind_eq_ok h with ⟨i5, hi5, h⟩
  have hi5_val : i5.val = names.val.length := try_from_u32_expect_val hr hi5
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
  rcases bind_eq_ok h with ⟨iter, hiter, h⟩
  rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
  -- Levels table
  rcases bind_eq_ok h with ⟨r1, hr1, h⟩
  rcases bind_eq_ok h with ⟨i8, hi8, h⟩
  have hi8_val : i8.val = levels.val.length := try_from_u32_expect_val hr1 hi8
  rcases bind_eq_ok h with ⟨a1, ha1, h⟩
  rcases bind_eq_ok h with ⟨s1, hs1, h⟩
  rcases bind_eq_ok h with ⟨buf3, hbuf3, h⟩
  rcases bind_eq_ok h with ⟨i9, hi9, h⟩
  rcases bind_eq_ok h with ⟨iter1, hiter1, h⟩
  rcases bind_eq_ok h with ⟨buf4, hbuf4, h⟩
  -- Terms table
  rcases bind_eq_ok h with ⟨r2, hr2, h⟩
  rcases bind_eq_ok h with ⟨i12, hi12, h⟩
  have hi12_val : i12.val = terms.val.length := try_from_u32_expect_val hr2 hi12
  rcases bind_eq_ok h with ⟨a2, ha2, h⟩
  rcases bind_eq_ok h with ⟨s2, hs2, h⟩
  rcases bind_eq_ok h with ⟨buf5, hbuf5, h⟩
  rcases bind_eq_ok h with ⟨iter2, hiter2, h⟩
  rcases bind_eq_ok h with ⟨buf6, hbuf6, h⟩
  -- Declarations table
  rcases bind_eq_ok h with ⟨r3, hr3, h⟩
  rcases bind_eq_ok h with ⟨i15, hi15, h⟩
  have hi15_val : i15.val = declarations.val.length := try_from_u32_expect_val hr3 hi15
  rcases bind_eq_ok h with ⟨a3, ha3, h⟩
  rcases bind_eq_ok h with ⟨s3, hs3, h⟩
  rcases bind_eq_ok h with ⟨buf7, hbuf7, h⟩
  rcases bind_eq_ok h with ⟨i16, hi16, h⟩
  rcases bind_eq_ok h with ⟨z, hz, h⟩
  rcases bind_eq_ok h with ⟨iter3, hiter3, h⟩
  rcases bind_eq_ok h with ⟨buf8, hbuf8, h⟩
  rcases bind_eq_ok h with ⟨a4, ha4, h⟩
  cases Result.ok_injective h
  -- Byte contents & lengths across the 4 ordered tables
  have hbuf1_val : buf1.val = (core.num.U32.to_le_bytes i5).val := by
    have ha_eq : a = core.num.U32.to_le_bytes i5 := (Result.ok_injective ha).symm
    have hs_eq : s = Array.to_slice a := (Result.ok_injective hs).symm
    rw [vec_extend_from_slice_val (fun _ => rfl) hbuf1, hs_eq, ha_eq]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.to_slice]
  have hbuf1_len : (alloc.vec.Vec.len buf1).val = 4 := by
    change buf1.val.length = 4
    rw [hbuf1_val]; exact (core.num.U32.to_le_bytes i5).property
  have hiter_eq : iter = { slice := names, i := 0 } := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
    exact (Result.ok_injective hiter).symm
  rw [hiter_eq] at hbuf2
  have hbuf2_val : buf2.val = (core.num.U32.to_le_bytes i5).val ++ Leap.Image.leBytes32 names.val := by
    have h0 := mapped_artifact_rows_from_owned_loop0_spec names.val.length
      { slice := names, i := 0 } buf1 buf2 (by simp) hbuf2
    simpa [hbuf1_val] using h0
  have hbuf2_len : (alloc.vec.Vec.len buf2).val = 4 + 4 * names.val.length := by
    change buf2.val.length = 4 + 4 * names.val.length
    rw [hbuf2_val, List.length_append, (core.num.U32.to_le_bytes i5).property,
      Leap.Image.leBytes32_length]
    rfl
  have hbuf3_val : buf3.val = buf2.val ++ (core.num.U32.to_le_bytes i8).val := by
    have ha1_eq : a1 = core.num.U32.to_le_bytes i8 := (Result.ok_injective ha1).symm
    have hs1_eq : s1 = Array.to_slice a1 := (Result.ok_injective hs1).symm
    rw [vec_extend_from_slice_val (fun _ => rfl) hbuf3, hs1_eq, ha1_eq]
    simp only [Array.to_slice, Slice.from_val]
  have hbuf3_len : (alloc.vec.Vec.len buf3).val = (alloc.vec.Vec.len buf2).val + 4 := by
    change buf3.val.length = buf2.val.length + 4
    rw [hbuf3_val, List.length_append, (core.num.U32.to_le_bytes i8).property]; rfl
  have hiter1_eq : iter1 = ⟨⟨levels, 0⟩, ⟨level_parameters, 0⟩⟩ := by
    have hi9_eq : i9 = ⟨levels, 0⟩ := by
      unfold core.slice.Slice.iter at hi9; exact (Result.ok_injective hi9).symm
    simp only [hi9_eq, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      Std.bind_ok] at hiter1
    exact (Result.ok_injective hiter1).symm
  rw [hiter1_eq] at hbuf4
  have hbuf4_val : buf4.val = buf3.val ++
      rawLevelRowsBytes (levels.val.zip (level_parameters.val.map core.convert.num.FromU8Bool.from)) := by
    have h1 := from_owned_loop1_spec_sapt levels.val.length levels level_parameters 0 buf3 buf4
      hlenL (by omega) hbuf4
    simpa using h1
  have hbuf4_len : (alloc.vec.Vec.len buf4).val =
      (alloc.vec.Vec.len buf3).val + 5 * levels.val.length := by
    change buf4.val.length = buf3.val.length + 5 * levels.val.length
    rw [hbuf4_val, List.length_append, rawLevelRowsBytes_length_sapt, List.length_zip,
      List.length_map, ← hlenL, Nat.min_self]
  have hbuf5_val : buf5.val = buf4.val ++ (core.num.U32.to_le_bytes i12).val := by
    have ha2_eq : a2 = core.num.U32.to_le_bytes i12 := (Result.ok_injective ha2).symm
    have hs2_eq : s2 = Array.to_slice a2 := (Result.ok_injective hs2).symm
    rw [vec_extend_from_slice_val (fun _ => rfl) hbuf5, hs2_eq, ha2_eq]
    simp only [Array.to_slice, Slice.from_val]
  have hbuf5_len : (alloc.vec.Vec.len buf5).val = (alloc.vec.Vec.len buf4).val + 4 := by
    change buf5.val.length = buf4.val.length + 4
    rw [hbuf5_val, List.length_append, (core.num.U32.to_le_bytes i12).property]; rfl
  have hiter2_eq : iter2 = { slice := terms, i := 0 } := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter2
    exact (Result.ok_injective hiter2).symm
  rw [hiter2_eq] at hbuf6
  have hbuf6_val : buf6.val = buf5.val ++ Leap.Image.leBytes32 terms.val := by
    have h2 := from_owned_loop2_spec_sapt terms.val.length { slice := terms, i := 0 } buf5 buf6
      (by simp) hbuf6
    simpa using h2
  have hbuf6_len : (alloc.vec.Vec.len buf6).val =
      (alloc.vec.Vec.len buf5).val + 4 * terms.val.length := by
    change buf6.val.length = buf5.val.length + 4 * terms.val.length
    rw [hbuf6_val, List.length_append, Leap.Image.leBytes32_length]
  have hbuf7_val : buf7.val = buf6.val ++ (core.num.U32.to_le_bytes i15).val := by
    have ha3_eq : a3 = core.num.U32.to_le_bytes i15 := (Result.ok_injective ha3).symm
    have hs3_eq : s3 = Array.to_slice a3 := (Result.ok_injective hs3).symm
    rw [vec_extend_from_slice_val (fun _ => rfl) hbuf7, hs3_eq, ha3_eq]
    simp only [Array.to_slice, Slice.from_val]
  have hbuf7_len : (alloc.vec.Vec.len buf7).val = (alloc.vec.Vec.len buf6).val + 4 := by
    change buf7.val.length = buf6.val.length + 4
    rw [hbuf7_val, List.length_append, (core.num.U32.to_le_bytes i15).property]; rfl
  have hiter3_eq : iter3 = ⟨⟨⟨declarations, 0⟩, ⟨display_names, 0⟩⟩, ⟨addresses, 0⟩⟩ := by
    have hi16_eq : i16 = ⟨declarations, 0⟩ := by
      unfold core.slice.Slice.iter at hi16; exact (Result.ok_injective hi16).symm
    have hz_eq : z = ⟨⟨declarations, 0⟩, ⟨display_names, 0⟩⟩ := by
      simp only [hi16_eq, core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        Std.bind_ok] at hz
      exact (Result.ok_injective hz).symm
    simp only [hz_eq, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      Std.bind_ok] at hiter3
    exact (Result.ok_injective hiter3).symm
  rw [hiter3_eq] at hbuf8
  have hbuf8_val : buf8.val = buf7.val ++
      packedDeclRowsBytes declarations.val display_names.val addresses.val := by
    have h3 := mapped_artifact_rows_from_owned_loop3_spec declarations.val.length declarations
      display_names addresses 0 buf7 buf8 hlenD1 hlenD2 (by omega) hbuf8
    simpa using h3
  have hbuf8_len : (alloc.vec.Vec.len buf8).val =
      (alloc.vec.Vec.len buf7).val + 44 * declarations.val.length := by
    change buf8.val.length = buf7.val.length + 44 * declarations.val.length
    rw [hbuf8_val, List.length_append, packedDeclRowsBytes_length _ _ _ hlenD1 hlenD2]
  have ha4_deref : a4.deref = buf8 := by
    have := (Result.ok_injective ha4).symm
    subst this; rfl
  refine ⟨⟨hlenL, hlenD1, hlenD2, a4, i5, i8, i12, i15, rfl, hi5_val, hi8_val, hi12_val,
    hi15_val, ?_, hbuf1_len, hbuf2_len, hbuf3_len, hbuf4_len, hbuf5_len, hbuf6_len, hbuf7_len,
    hbuf8_len⟩, rfl, rfl, rfl⟩
  rw [ha4_deref, hbuf8_val, hbuf7_val, hbuf6_val, hbuf5_val, hbuf4_val, hbuf3_val, hbuf2_val]
  unfold packedEncodedTablesBytes
  simp only [List.append_assoc]

/-- Projects `MappedArtifactAllTables` to the four individual table invariants (`names`, `levels`,
`terms`, and `declarations`). -/
theorem mappedArtifactAllTables_tables
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {names levels : List Std.U32} {level_params : List Bool}
    {terms decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (hall : MappedArtifactAllTables mar names levels level_params terms decls displays addrs) :
    MappedArtifactNamesTable mar names ∧
    MappedArtifactLevelsTable mar levels level_params ∧
    MappedArtifactTermsTable mar terms ∧
    MappedArtifactDeclsTable mar decls displays addrs := by
  rcases hall with ⟨hlenL, hlenD1, hlenD2, raw, cN, cL, cT, cD, hdata, hcN, hcL, hcT, hcD,
    hraw, hns, hne, hls, hle, hts, hte, hds, hde⟩
  have h4N : (core.num.U32.to_le_bytes cN).val.length = 4 := (core.num.U32.to_le_bytes cN).property
  have h4L : (core.num.U32.to_le_bytes cL).val.length = 4 := (core.num.U32.to_le_bytes cL).property
  have h4T : (core.num.U32.to_le_bytes cT).val.length = 4 := (core.num.U32.to_le_bytes cT).property
  have hzipLen : (levels.zip (level_params.map core.convert.num.FromU8Bool.from)).length =
      levels.length := by
    rw [List.length_zip, List.length_map, ← hlenL, Nat.min_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Names
    refine ⟨raw, cN,
      (core.num.U32.to_le_bytes cL).val ++
        rawLevelRowsBytes (levels.zip (level_params.map core.convert.num.FromU8Bool.from)) ++
      (core.num.U32.to_le_bytes cT).val ++ Leap.Image.leBytes32 terms ++
      (core.num.U32.to_le_bytes cD).val ++ packedDeclRowsBytes decls displays addrs,
      hdata, hcN, ?_, hns, hne⟩
    rw [hraw]; unfold packedEncodedTablesBytes; simp only [List.append_assoc]
  · -- Levels
    refine ⟨hlenL, raw,
      (core.num.U32.to_le_bytes cN).val ++ Leap.Image.leBytes32 names,
      (core.num.U32.to_le_bytes cT).val ++ Leap.Image.leBytes32 terms ++
      (core.num.U32.to_le_bytes cD).val ++ packedDeclRowsBytes decls displays addrs,
      cL, hdata, by rw [hzipLen]; exact hcL, ?_, ?_, ?_⟩
    · rw [hraw]; unfold packedEncodedTablesBytes; simp only [List.append_assoc]
    · rw [List.length_append, h4N, Leap.Image.leBytes32_length]; omega
    · rw [List.length_append, h4N, Leap.Image.leBytes32_length, hzipLen]; omega
  · -- Terms
    refine ⟨raw,
      (core.num.U32.to_le_bytes cN).val ++ Leap.Image.leBytes32 names ++
      (core.num.U32.to_le_bytes cL).val ++
        rawLevelRowsBytes (levels.zip (level_params.map core.convert.num.FromU8Bool.from)),
      (core.num.U32.to_le_bytes cD).val ++ packedDeclRowsBytes decls displays addrs,
      cT, hdata, hcT, ?_, ?_, ?_⟩
    · rw [hraw]; unfold packedEncodedTablesBytes; simp only [List.append_assoc]
    · simp only [List.length_append, h4N, h4L, Leap.Image.leBytes32_length,
        rawLevelRowsBytes_length_sapt, hzipLen]; omega
    · simp only [List.length_append, h4N, h4L, Leap.Image.leBytes32_length,
        rawLevelRowsBytes_length_sapt, hzipLen]; omega
  · -- Declarations
    refine ⟨hlenD1, hlenD2, raw,
      (core.num.U32.to_le_bytes cN).val ++ Leap.Image.leBytes32 names ++
      (core.num.U32.to_le_bytes cL).val ++
        rawLevelRowsBytes (levels.zip (level_params.map core.convert.num.FromU8Bool.from)) ++
      (core.num.U32.to_le_bytes cT).val ++ Leap.Image.leBytes32 terms,
      cD, hdata, hcD, ?_, ?_, ?_⟩
    · rw [hraw]; unfold packedEncodedTablesBytes; simp only [List.append_assoc]
    · simp only [List.length_append, h4N, h4L, h4T, Leap.Image.leBytes32_length,
        rawLevelRowsBytes_length_sapt, hzipLen]; omega
    · simp only [List.length_append, h4N, h4L, h4T, Leap.Image.leBytes32_length,
        rawLevelRowsBytes_length_sapt, hzipLen]; omega

/-- Ties `storage.packed.MappedArtifactRows.encoded_tables` to the complete ordered four-table
serialized byte sequence `packedEncodedTablesBytes` under `MappedArtifactAllTables`. -/
theorem storage_packed_mapped_artifact_rows_encoded_tables_all
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {names levels : List Std.U32} {level_params : List Bool}
    {terms decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (hall : MappedArtifactAllTables mar names levels level_params terms decls displays addrs) :
    ∃ (bytes : Slice Std.U8) (cNames cLevels cTerms cDecls : Std.U32),
      Kernel.storage.packed.MappedArtifactRows.encoded_tables mar = .ok bytes ∧
      cNames.val = names.length ∧
      cLevels.val = levels.length ∧
      cTerms.val = terms.length ∧
      cDecls.val = decls.length ∧
      bytes.val = packedEncodedTablesBytes names levels level_params terms decls displays addrs
        cNames cLevels cTerms cDecls := by
  obtain ⟨hn, _, _, hd⟩ := mappedArtifactAllTables_tables hall
  obtain ⟨bytes, raw1, hdata1, henc, hbytes⟩ :=
    storage_packed_mapped_artifact_rows_encoded_tables_eq hn hd
  rcases hall with ⟨_, _, _, raw, cN, cL, cT, cD, hdata, hcN, hcL, hcT, hcD, hraw, _⟩
  rw [hdata] at hdata1
  cases hdata1
  exact ⟨bytes, cN, cL, cT, cD, henc, hcN, hcL, hcT, hcD, hbytes.trans hraw⟩

/-- Total lookup contract for `storage.packed.MappedArtifactRows.row` on the 5-byte `levels` table
under `MappedArtifactRawLevelsTable`: never fails (`.fail` is impossible), returns `.ok none` when
`rows.length ≤ index.val`, and returns `.ok (some row)` with
`row.val = rawLevelRowBytes (rows[index.val]'hlt).1 (rows[index.val]'hlt).2` when
`hlt : index.val < rows.length`. -/
theorem storage_packed_mapped_artifact_rows_row_levels_raw
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {rows : List (Std.U32 × Std.U8)}
    (ht : MappedArtifactRawLevelsTable mar rows) (index : Std.Usize) :
    (rows.length ≤ index.val →
      Kernel.storage.packed.MappedArtifactRows.row mar mar.levels 5#usize index = .ok none) ∧
    (∀ hlt : index.val < rows.length,
      ∃ row : Slice Std.U8,
        Kernel.storage.packed.MappedArtifactRows.row mar mar.levels 5#usize index =
          .ok (some row) ∧
        row.val = rawLevelRowBytes (rows[index.val]'hlt).1 (rows[index.val]'hlt).2) := by
  rcases ht with ⟨raw, pre, tail, count, hdata, hcnt, hraw, hstart, hend⟩
  have h4len : (core.num.U32.to_le_bytes count).val.length = 4 :=
    (core.num.U32.to_le_bytes count).property
  have hraw_len : raw.deref.val.length = pre.length + 4 + 5 * rows.length + tail.length := by
    rw [hraw, List.length_append, List.length_append, List.length_append, h4len,
      rawLevelRowsBytes_length_sapt]
  have hraw_max : raw.deref.val.length ≤ Usize.max := raw.deref.property
  have hbound_pow : pre.length + 4 + 5 * rows.length < 2 ^ UScalarTy.Usize.numBits := by
    have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    omega
  have h5 : (5#usize : Std.Usize).val = 5 := rfl
  have hdiv := range_len_div_eq_sapt mar.levels 5#usize rows.length (by rw [h5]; omega)
    (by rw [h5, hend, hstart]; omega) (by omega)
  constructor
  · intro hge
    unfold Kernel.storage.packed.MappedArtifactRows.row
    simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
      Std.bind_ok]
    rw [hdiv]
    simp only [Std.bind_ok]
    have hcond : index ≥ UScalar.ofNatCore rows.length (by omega) := by
      change (UScalar.ofNatCore rows.length (by omega)).val ≤ index.val
      simpa [UScalar.ofNatCore_val_eq] using hge
    simp only [hcond, ↓reduceIte]
  · intro hlt
    have hi2_val : (Std.Usize.wrapping_mul index 5#usize).val = 5 * index.val := by
      rw [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size_def, h5, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hst_val : (Std.Usize.wrapping_add mar.levels.start
        (Std.Usize.wrapping_mul index 5#usize)).val = pre.length + 4 + 5 * index.val := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hstart, hi2_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hi3_val : (Std.Usize.wrapping_add
        (Std.Usize.wrapping_add mar.levels.start (Std.Usize.wrapping_mul index 5#usize))
        5#usize).val = pre.length + 4 + 5 * index.val + 5 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hst_val, h5]
      exact Nat.mod_eq_of_lt (by omega)
    have hrange1 :
        Std.Usize.wrapping_add mar.levels.start (Std.Usize.wrapping_mul index 5#usize) ≤
          Std.Usize.wrapping_add
            (Std.Usize.wrapping_add mar.levels.start (Std.Usize.wrapping_mul index 5#usize))
            5#usize := by
      change (Std.Usize.wrapping_add mar.levels.start _).val ≤
        (Std.Usize.wrapping_add _ 5#usize).val
      omega
    have hslice_eq :
        raw.deref.val.slice (pre.length + 4 + 5 * index.val)
            (pre.length + 4 + 5 * index.val + 5) =
          rawLevelRowBytes (rows[index.val]'hlt).1 (rows[index.val]'hlt).2 := by
      have hsplit := rawLevelRowsBytes_split_sapt rows index.val hlt
      have hpre_len : (pre ++ (core.num.U32.to_le_bytes count).val ++
          rawLevelRowsBytes (rows.take index.val)).length = pre.length + 4 + 5 * index.val := by
        rw [List.length_append, List.length_append, h4len, rawLevelRowsBytes_length_sapt,
          List.length_take, Nat.min_eq_left (by omega)]
      have hrow_len : (rawLevelRowBytes (rows[index.val]'hlt).1 (rows[index.val]'hlt).2).length = 5 :=
        rawLevelRowBytes_length_sapt _ _
      have hraw' : raw.deref.val =
          (pre ++ (core.num.U32.to_le_bytes count).val ++
            rawLevelRowsBytes (rows.take index.val)) ++
          (rawLevelRowBytes (rows[index.val]'hlt).1 (rows[index.val]'hlt).2 ++
            (rawLevelRowsBytes (rows.drop (index.val + 1)) ++ tail)) := by
        rw [hraw, hsplit]; simp [List.append_assoc]
      rw [hraw', List.slice, List.drop_left' hpre_len]
      have hsub5 : pre.length + 4 + 5 * index.val + 5 - (pre.length + 4 + 5 * index.val) = 5 := by
        omega
      rw [hsub5, List.take_left' hrow_len]
    have hrow_len_le :
        (raw.deref.val.slice (pre.length + 4 + 5 * index.val)
            (pre.length + 4 + 5 * index.val + 5)).length ≤ Usize.max := by
      rw [hslice_eq, rawLevelRowBytes_length_sapt]
      have h5le : 5 ≤ raw.deref.val.length := by omega
      exact h5le.trans hraw_max
    refine ⟨Slice.from (raw.deref.val.slice (pre.length + 4 + 5 * index.val)
      (pre.length + 4 + 5 * index.val + 5)) hrow_len_le, ?_, ?_⟩
    · unfold Kernel.storage.packed.MappedArtifactRows.row
      simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
        Std.bind_ok]
      rw [hdiv]
      simp only [Std.bind_ok]
      have hnot : ¬ (index ≥ UScalar.ofNatCore rows.length (by omega)) := by
        change ¬ ((UScalar.ofNatCore rows.length (by omega)).val ≤ index.val)
        simpa [UScalar.ofNatCore_val_eq] using Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte, lift, Std.bind_ok, hdata, Kernel.flat.Data.bytes,
        alloc.sync.Arc.deref]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        alloc.vec.Vec.deref, hrange1, hst_val, hi3_val, true_and]
      have hle_raw : pre.length + 4 + 5 * index.val + 5 ≤ raw.val.length := by
        change pre.length + 4 + 5 * index.val + 5 ≤ raw.deref.val.length; omega
      simp only [Slice.length, Slice.from_val, hle_raw, ↓reduceIte, Std.bind_ok]
    · simpa [Slice.from_val] using hslice_eq

/-- Exact total lookup specification for `storage.packed.MappedArtifactRows.level`,
`parse.artifact.InstalledRows.level`, and `parse.artifact.InstalledRows.get .Levels` under general
raw 5-byte rows (`MappedArtifactRawLevelsTable`): never fails (`.fail` is impossible), returning
`.ok none` for out-of-range indices, over-bound IDs (`mar.level_bound.val ≤ id.val`), and malformed
raw flag bytes (`1 < flag.val`). -/
theorem storage_packed_mapped_artifact_rows_level_raw_eq
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {rows : List (Std.U32 × Std.U8)}
    (ht : MappedArtifactRawLevelsTable mar rows) (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.level mar index =
      .ok (match rows[index.val]? with
           | some (id, flag) =>
               if id.val < mar.level_bound.val ∧ flag.val ≤ 1
               then some (id, decide (flag = 1#u8))
               else none
           | none => none) ∧
    Kernel.parse.artifact.InstalledRows.level mar index =
      .ok (match rows[index.val]? with
           | some (id, flag) =>
               if id.val < mar.level_bound.val ∧ flag.val ≤ 1
               then some (id, decide (flag = 1#u8))
               else none
           | none => none) ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Levels index =
      .ok (match rows[index.val]? with
           | some (id, flag) =>
               if id.val < mar.level_bound.val ∧ flag.val ≤ 1
               then some id
               else none
           | none => none) := by
  obtain ⟨hge, hlt⟩ := storage_packed_mapped_artifact_rows_row_levels_raw ht index
  have hlev : Kernel.storage.packed.MappedArtifactRows.level mar index =
      .ok (match rows[index.val]? with
           | some (id, flag) =>
               if id.val < mar.level_bound.val ∧ flag.val ≤ 1
               then some (id, decide (flag = 1#u8))
               else none
           | none => none) := by
    unfold Kernel.storage.packed.MappedArtifactRows.level
    by_cases h : index.val < rows.length
    · obtain ⟨row, hrow, hrow_val⟩ := hlt h
      rw [hrow, Std.bind_ok]
      dsimp only
      let f : Std.U8 := (rows[index.val]'h).2
      have hid := artifact_id_of_prefix (rows[index.val]'h).1 row ([f] : List Std.U8) hrow_val
      rw [hid, Std.bind_ok, lift, Std.bind_ok, List.getElem?_eq_getElem h]
      dsimp only
      have hcast := u32_cast_usize_val_native (rows[index.val]'h).1
      by_cases hb : (rows[index.val]'h).1.val < mar.level_bound.val
      · have hnotge : ¬ (UScalar.cast .Usize (rows[index.val]'h).1 ≥ mar.level_bound) := by
          change ¬ (mar.level_bound.val ≤ (UScalar.cast .Usize (rows[index.val]'h).1).val)
          rw [hcast]; omega
        simp only [hnotge, ↓reduceIte]
        have hidx4 : Slice.index_usize row 4#usize = .ok (rows[index.val]'h).2 := by
          have u4 : (4#usize : Std.Usize).val = 4 := rfl
          have h4w : (core.num.U32.to_le_bytes (rows[index.val]'h).1).val.length = 4 :=
            (core.num.U32.to_le_bytes _).property
          have hget4 : row.val[4]? = some (rows[index.val]'h).2 := by
            rw [hrow_val, rawLevelRowBytes, List.getElem?_append_right (by omega), h4w, Nat.sub_self]
            rfl
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, u4, hget4]
        rw [hidx4, Std.bind_ok]
        by_cases hf : (rows[index.val]'h).2.val ≤ 1
        · have hnotgt : ¬ ((rows[index.val]'h).2 > 1#u8) := by
            change ¬ ((1#u8 : Std.U8).val < (rows[index.val]'h).2.val)
            have h1 : (1#u8 : Std.U8).val = 1 := rfl
            rw [h1]; omega
          simp only [hnotgt, ↓reduceIte, Std.bind_ok, hb, hf, and_self]
        · have hgt : (rows[index.val]'h).2 > 1#u8 := by
            change (1#u8 : Std.U8).val < (rows[index.val]'h).2.val
            have h1 : (1#u8 : Std.U8).val = 1 := rfl
            rw [h1]; omega
          simp only [hgt, ↓reduceIte, hf, and_false]
      · have hge_b : UScalar.cast .Usize (rows[index.val]'h).1 ≥ mar.level_bound := by
          change mar.level_bound.val ≤ (UScalar.cast .Usize (rows[index.val]'h).1).val
          rw [hcast]; omega
        simp only [hge_b, ↓reduceIte, hb, false_and]
    · have hge' : rows.length ≤ index.val := Nat.le_of_not_lt h
      rw [hge hge', Std.bind_ok, List.getElem?_eq_none hge']
  refine ⟨hlev, hlev, ?_⟩
  unfold Kernel.parse.artifact.InstalledRows.get
  rw [hlev, Std.bind_ok]
  cases hget : rows[index.val]? with
  | none => rfl
  | some p =>
    rcases p with ⟨id, flag⟩
    by_cases hc : id.val < mar.level_bound.val ∧ flag.val ≤ 1
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, core.option.Option.map,
        Kernel.parse.artifact.InstalledRows.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32BoolU32.call_once]
      exact Std.bind_ok _ _
    · simp only [hc, ↓reduceIte, core.option.Option.map]

/-- Constructed canonical-flag lookup specification for `storage.packed.MappedArtifactRows.level`,
`parse.artifact.InstalledRows.level`, and `parse.artifact.InstalledRows.get .Levels` under
`MappedArtifactLevelsTable`: canonical `FromU8Bool` flags rule out malformed-flag rejection, leaving
only the index cutoff and strict `id.val < mar.level_bound.val` check. -/
theorem storage_packed_mapped_artifact_rows_level_eq
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {levels : List Std.U32} {level_params : List Bool}
    (ht : MappedArtifactLevelsTable mar levels level_params) (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.level mar index =
      .ok (match (levels.zip level_params)[index.val]? with
           | some (id, has_param) =>
               if id.val < mar.level_bound.val then some (id, has_param) else none
           | none => none) ∧
    Kernel.parse.artifact.InstalledRows.level mar index =
      .ok (match (levels.zip level_params)[index.val]? with
           | some (id, has_param) =>
               if id.val < mar.level_bound.val then some (id, has_param) else none
           | none => none) ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Levels index =
      .ok (match levels[index.val]? with
           | some id => if id.val < mar.level_bound.val then some id else none
           | none => none) := by
  rcases ht with ⟨hlen, hraw⟩
  obtain ⟨hlev, hilev, higet⟩ := storage_packed_mapped_artifact_rows_level_raw_eq hraw index
  by_cases h : index.val < levels.length
  · have hlt_p : index.val < level_params.length := by omega
    have hget_raw : (levels.zip (level_params.map core.convert.num.FromU8Bool.from))[index.val]? =
        some (levels[index.val]'h, core.convert.num.FromU8Bool.from (level_params[index.val]'hlt_p)) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_zip, List.length_map, ← hlen, Nat.min_self]; exact h)]
      simp
    have hget_zp : (levels.zip level_params)[index.val]? =
        some (levels[index.val]'h, level_params[index.val]'hlt_p) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_zip, ← hlen, Nat.min_self]; exact h)]
      simp
    rw [hget_raw] at hlev hilev higet
    rw [hget_zp, List.getElem?_eq_getElem h]
    simp only [fromU8Bool_le_one_sapt, and_true, fromU8Bool_eq_one_sapt] at hlev hilev higet
    exact ⟨hlev, hilev, higet⟩
  · have hge : levels.length ≤ index.val := Nat.le_of_not_lt h
    have hnone_raw : (levels.zip (level_params.map core.convert.num.FromU8Bool.from))[index.val]? = none :=
      List.getElem?_eq_none (by simp [hlen]; omega)
    have hnone_zp : (levels.zip level_params)[index.val]? = none :=
      List.getElem?_eq_none (by simp [hlen]; omega)
    rw [hnone_raw] at hlev hilev higet
    rw [hnone_zp, List.getElem?_eq_none hge]
    exact ⟨hlev, hilev, higet⟩

/-- When every constructed level ID satisfies `id.val < mar.level_bound.val`,
`MappedArtifactRows.level` and `InstalledRows.level` reproduce `(levels.zip level_params)[index.val]?`
and `InstalledRows.get .Levels` reproduces `levels[index.val]?`. -/
theorem storage_packed_mapped_artifact_rows_level_bounded
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {levels : List Std.U32} {level_params : List Bool}
    (ht : MappedArtifactLevelsTable mar levels level_params)
    (hbnd : ∀ id ∈ levels, id.val < mar.level_bound.val)
    (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.level mar index =
      .ok (levels.zip level_params)[index.val]? ∧
    Kernel.parse.artifact.InstalledRows.level mar index =
      .ok (levels.zip level_params)[index.val]? ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Levels index = .ok levels[index.val]? := by
  obtain ⟨hlev, hilev, higet⟩ := storage_packed_mapped_artifact_rows_level_eq ht index
  have h1 : (match (levels.zip level_params)[index.val]? with
      | some (id, has_param) =>
          if id.val < mar.level_bound.val then some (id, has_param) else none
      | none => none) = (levels.zip level_params)[index.val]? := by
    cases hget : (levels.zip level_params)[index.val]? with
    | none => rfl
    | some p =>
      have hmem : p.1 ∈ levels := (List.of_mem_zip (List.mem_of_getElem? hget)).1
      simp [hbnd p.1 hmem]
  have h2 : (match levels[index.val]? with
      | some id => if id.val < mar.level_bound.val then some id else none
      | none => none) = levels[index.val]? := by
    cases hget : levels[index.val]? with
    | none => rfl
    | some id => simp [hbnd id (List.mem_of_getElem? hget)]
  rw [h1] at hlev hilev
  rw [h2] at higet
  exact ⟨hlev, hilev, higet⟩

/-- Total lookup contract for `storage.packed.MappedArtifactRows.row` on the 4-byte `terms` table
under `MappedArtifactTermsTable`: never fails (`.fail` is impossible), returns `.ok none` when
`terms.length ≤ index.val`, and returns `.ok (some row)` with
`row.val = (core.num.U32.to_le_bytes (terms[index.val]'hlt)).val` when `hlt : index.val < terms.length`. -/
theorem storage_packed_mapped_artifact_rows_row_terms
    {mar : Kernel.storage.packed.MappedArtifactRows} {terms : List Std.U32}
    (ht : MappedArtifactTermsTable mar terms) (index : Std.Usize) :
    (terms.length ≤ index.val →
      Kernel.storage.packed.MappedArtifactRows.row mar mar.terms 4#usize index = .ok none) ∧
    (∀ hlt : index.val < terms.length,
      ∃ row : Slice Std.U8,
        Kernel.storage.packed.MappedArtifactRows.row mar mar.terms 4#usize index = .ok (some row) ∧
        row.val = (core.num.U32.to_le_bytes (terms[index.val]'hlt)).val) := by
  rcases ht with ⟨raw, pre, tail, count, hdata, hcnt, hraw, hstart, hend⟩
  have h4len : (core.num.U32.to_le_bytes count).val.length = 4 :=
    (core.num.U32.to_le_bytes count).property
  have hraw_len : raw.deref.val.length = pre.length + 4 + 4 * terms.length + tail.length := by
    rw [hraw, List.length_append, List.length_append, List.length_append, h4len,
      Leap.Image.leBytes32_length]
  have hraw_max : raw.deref.val.length ≤ Usize.max := raw.deref.property
  have hbound_pow : pre.length + 4 + 4 * terms.length < 2 ^ UScalarTy.Usize.numBits := by
    have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    omega
  have h4 : (4#usize : Std.Usize).val = 4 := rfl
  have hdiv := range_len_div_eq_sapt mar.terms 4#usize terms.length (by rw [h4]; omega)
    (by rw [h4, hend, hstart]; omega) (by omega)
  constructor
  · intro hge
    unfold Kernel.storage.packed.MappedArtifactRows.row
    simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
      Std.bind_ok]
    rw [hdiv]
    simp only [Std.bind_ok]
    have hcond : index ≥ UScalar.ofNatCore terms.length (by omega) := by
      change (UScalar.ofNatCore terms.length (by omega)).val ≤ index.val
      simpa [UScalar.ofNatCore_val_eq] using hge
    simp only [hcond, ↓reduceIte]
  · intro hlt
    have hi2_val : (Std.Usize.wrapping_mul index 4#usize).val = 4 * index.val := by
      rw [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size_def, h4, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hst_val : (Std.Usize.wrapping_add mar.terms.start
        (Std.Usize.wrapping_mul index 4#usize)).val = pre.length + 4 + 4 * index.val := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hstart, hi2_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hi3_val : (Std.Usize.wrapping_add
        (Std.Usize.wrapping_add mar.terms.start (Std.Usize.wrapping_mul index 4#usize))
        4#usize).val = pre.length + 4 + 4 * index.val + 4 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hst_val, h4]
      exact Nat.mod_eq_of_lt (by omega)
    have hrange1 :
        Std.Usize.wrapping_add mar.terms.start (Std.Usize.wrapping_mul index 4#usize) ≤
          Std.Usize.wrapping_add
            (Std.Usize.wrapping_add mar.terms.start (Std.Usize.wrapping_mul index 4#usize))
            4#usize := by
      change (Std.Usize.wrapping_add mar.terms.start _).val ≤
        (Std.Usize.wrapping_add _ 4#usize).val
      omega
    have hslice_eq :
        raw.deref.val.slice (pre.length + 4 + 4 * index.val)
            (pre.length + 4 + 4 * index.val + 4) =
          (core.num.U32.to_le_bytes (terms[index.val]'hlt)).val := by
      have hsplit := Leap.Image.leBytes32_split terms index.val hlt
      have hpre_len : (pre ++ (core.num.U32.to_le_bytes count).val ++
          Leap.Image.leBytes32 (terms.take index.val)).length = pre.length + 4 + 4 * index.val := by
        rw [List.length_append, List.length_append, h4len, Leap.Image.leBytes32_length,
          List.length_take, Nat.min_eq_left (by omega)]
      have hword_len : (core.num.U32.to_le_bytes (terms[index.val]'hlt)).val.length = 4 :=
        (core.num.U32.to_le_bytes (terms[index.val]'hlt)).property
      have hraw' : raw.deref.val =
          (pre ++ (core.num.U32.to_le_bytes count).val ++
            Leap.Image.leBytes32 (terms.take index.val)) ++
          ((core.num.U32.to_le_bytes (terms[index.val]'hlt)).val ++
            (Leap.Image.leBytes32 (terms.drop (index.val + 1)) ++ tail)) := by
        rw [hraw, hsplit]; simp [List.append_assoc]
      rw [hraw', List.slice, List.drop_left' hpre_len]
      have hsub4 : pre.length + 4 + 4 * index.val + 4 - (pre.length + 4 + 4 * index.val) = 4 := by
        omega
      rw [hsub4, List.take_left' hword_len]
    have hrow_len_le :
        (raw.deref.val.slice (pre.length + 4 + 4 * index.val)
            (pre.length + 4 + 4 * index.val + 4)).length ≤ Usize.max := by
      rw [hslice_eq, (core.num.U32.to_le_bytes (terms[index.val]'hlt)).property]
      have h4le : 4 ≤ raw.deref.val.length := by omega
      exact h4le.trans hraw_max
    refine ⟨Slice.from (raw.deref.val.slice (pre.length + 4 + 4 * index.val)
      (pre.length + 4 + 4 * index.val + 4)) hrow_len_le, ?_, ?_⟩
    · unfold Kernel.storage.packed.MappedArtifactRows.row
      simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
        Std.bind_ok]
      rw [hdiv]
      simp only [Std.bind_ok]
      have hnot : ¬ (index ≥ UScalar.ofNatCore terms.length (by omega)) := by
        change ¬ ((UScalar.ofNatCore terms.length (by omega)).val ≤ index.val)
        simpa [UScalar.ofNatCore_val_eq] using Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte, lift, Std.bind_ok, hdata, Kernel.flat.Data.bytes,
        alloc.sync.Arc.deref]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        alloc.vec.Vec.deref, hrange1, hst_val, hi3_val, true_and]
      have hle_raw : pre.length + 4 + 4 * index.val + 4 ≤ raw.val.length := by
        change pre.length + 4 + 4 * index.val + 4 ≤ raw.deref.val.length; omega
      simp only [Slice.length, Slice.from_val, hle_raw, ↓reduceIte, Std.bind_ok]
    · simpa [Slice.from_val] using hslice_eq

/-- Exact total lookup specification for `storage.packed.MappedArtifactRows.term` and
`parse.artifact.InstalledRows.get .Terms` under `MappedArtifactTermsTable`: never fails (`.fail` is
impossible), returning `.ok (some id)` iff `terms[index.val]? = some id` and
`id.val < mar.term_bound.val`, and `.ok none` otherwise. -/
theorem storage_packed_mapped_artifact_rows_term_eq
    {mar : Kernel.storage.packed.MappedArtifactRows} {terms : List Std.U32}
    (ht : MappedArtifactTermsTable mar terms) (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.term mar index =
      .ok (match terms[index.val]? with
           | some id => if id.val < mar.term_bound.val then some id else none
           | none => none) ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Terms index =
      .ok (match terms[index.val]? with
           | some id => if id.val < mar.term_bound.val then some id else none
           | none => none) := by
  obtain ⟨hge, hlt⟩ := storage_packed_mapped_artifact_rows_row_terms ht index
  have hterm : Kernel.storage.packed.MappedArtifactRows.term mar index =
      .ok (match terms[index.val]? with
           | some id => if id.val < mar.term_bound.val then some id else none
           | none => none) := by
    unfold Kernel.storage.packed.MappedArtifactRows.term
    by_cases h : index.val < terms.length
    · obtain ⟨row, hrow, hrow_val⟩ := hlt h
      rw [hrow, Std.bind_ok]
      dsimp only
      rw [artifact_id_of_prefix (terms[index.val]'h) row ([] : List Std.U8) (by simpa using hrow_val),
        Std.bind_ok, lift, Std.bind_ok, core.bool.Bool.then_some, List.getElem?_eq_getElem h]
      congr 1
      have hcast := u32_cast_usize_val_native (terms[index.val]'h)
      by_cases hb : (terms[index.val]'h).val < mar.term_bound.val
      · have hb' : UScalar.cast .Usize (terms[index.val]'h) < mar.term_bound := by
          change (UScalar.cast .Usize (terms[index.val]'h)).val < mar.term_bound.val
          rw [hcast]; exact hb
        simp [hb, hb']
      · have hb' : ¬ (UScalar.cast .Usize (terms[index.val]'h) < mar.term_bound) := by
          change ¬ ((UScalar.cast .Usize (terms[index.val]'h)).val < mar.term_bound.val)
          rw [hcast]; exact hb
        simp [hb, hb']
    · have hge' : terms.length ≤ index.val := Nat.le_of_not_lt h
      rw [hge hge', Std.bind_ok, List.getElem?_eq_none hge']
  exact ⟨hterm, hterm⟩

/-- When every source term ID satisfies `id.val < mar.term_bound.val`,
`MappedArtifactRows.term` and `InstalledRows.get .Terms` never fail and reproduce `terms[index.val]?`
exactly. -/
theorem storage_packed_mapped_artifact_rows_term_bounded
    {mar : Kernel.storage.packed.MappedArtifactRows} {terms : List Std.U32}
    (ht : MappedArtifactTermsTable mar terms)
    (hbnd : ∀ id ∈ terms, id.val < mar.term_bound.val)
    (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.term mar index = .ok terms[index.val]? ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Terms index = .ok terms[index.val]? := by
  obtain ⟨hterm, higet⟩ := storage_packed_mapped_artifact_rows_term_eq ht index
  have hsimp :
      (match terms[index.val]? with
       | some id => if id.val < mar.term_bound.val then some id else none
       | none => none) = terms[index.val]? := by
    cases hget : terms[index.val]? with
    | none => rfl
    | some id => simp [hbnd id (List.mem_of_getElem? hget)]
  rw [hsimp] at hterm higet
  exact ⟨hterm, higet⟩

/-- Links `parse.artifact.InstalledRows.from_owned` to `MappedArtifactAllTables` and all three
arena-length bounds under native-width bounds: every normal return exposes the `display_names`
vector produced by `InstalledRows.from_owned_loop`, establishes `MappedArtifactAllTables`, and
records `mar.name_bound.val = sessionArenaLen input.env.names`,
`mar.level_bound.val = sessionArenaLen input.t.u.levels`, and
`mar.term_bound.val = sessionArenaLen input.t.scope.packed`. -/
theorem parse_artifact_installed_rows_from_owned_all_spec
    {input : Kernel.parse.Input} {rows : Kernel.parse.artifact.arena.Rows}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {mar : Kernel.parse.artifact.InstalledRows}
    (hnames : sessionArenaLen input.env.names < 2 ^ System.Platform.numBits)
    (hlevels : sessionArenaLen input.t.u.levels < 2 ^ System.Platform.numBits)
    (hterms : sessionArenaLen input.t.scope.packed < 2 ^ System.Platform.numBits)
    (h : Kernel.parse.artifact.InstalledRows.from_owned input rows addresses = .ok mar) :
    ∃ display_names : alloc.vec.Vec Std.U32,
      Kernel.parse.artifact.InstalledRows.from_owned_loop input rows
        (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations)) 0#usize =
          .ok display_names ∧
      MappedArtifactAllTables mar rows.names.val rows.levels.val rows.level_parameters.val
        rows.terms.val rows.declarations.val display_names.val addresses.val ∧
      mar.name_bound.val = sessionArenaLen input.env.names ∧
      mar.level_bound.val = sessionArenaLen input.t.u.levels ∧
      mar.term_bound.val = sessionArenaLen input.t.scope.packed := by
  unfold Kernel.parse.artifact.InstalledRows.from_owned at h
  rcases bind_eq_ok h with ⟨display_names, hloop, h⟩
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  unfold Kernel.env.Environment.impl.names at ha
  have ha_eq : a = input.env.names := (Result.ok_injective ha).symm
  subst ha_eq
  rcases bind_eq_ok h with ⟨i1, hi1, h⟩
  rcases bind_eq_ok h with ⟨i2, hi2, h⟩
  rcases bind_eq_ok h with ⟨s6, hs6, h⟩
  unfold Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs6
  have hs6_eq : s6 = input.t.scope := (Result.ok_injective hs6).symm
  subst hs6_eq
  rcases bind_eq_ok h with ⟨i3, hi3, h⟩
  unfold Kernel.scope_backend.Storage.node_len at hi3
  rcases bind_eq_ok h with ⟨mar1, hmar, h⟩
  cases Result.ok_injective h
  obtain ⟨hall, hnb, hlb, htb⟩ := storage_packed_mapped_artifact_rows_from_owned_all_tables hmar
  have hbn : Leap.EndStatement.arenaLen input.env.names ≤ Usize.max := by
    have : sessionArenaLen input.env.names ≤ Usize.max := by
      simpa [Usize.max, Usize.numBits] using Nat.le_sub_one_of_lt hnames
    exact this
  have hbl : Leap.EndStatement.arenaLen input.t.u.levels ≤ Usize.max := by
    have : sessionArenaLen input.t.u.levels ≤ Usize.max := by
      simpa [Usize.max, Usize.numBits] using Nat.le_sub_one_of_lt hlevels
    exact this
  have hbt : Leap.EndStatement.arenaLen input.t.scope.packed ≤ Usize.max := by
    have : sessionArenaLen input.t.scope.packed ≤ Usize.max := by
      simpa [Usize.max, Usize.numBits] using Nat.le_sub_one_of_lt hterms
    exact this
  have hi1_val : i1.val = sessionArenaLen input.env.names :=
    Leap.Refinement.Terms.arena_len_of_bounded hbn hi1
  have hi2_val : i2.val = sessionArenaLen input.t.u.levels :=
    Leap.Refinement.Terms.arena_len_of_bounded hbl hi2
  have hi3_val : i3.val = sessionArenaLen input.t.scope.packed :=
    Leap.Refinement.Terms.arena_len_of_bounded hbt hi3
  refine ⟨display_names, hloop, ?_, by rw [hnb, hi1_val], by rw [hlb, hi2_val],
    by rw [htb, hi3_val]⟩
  simpa [alloc.vec.Vec.deref] using hall

end LeapRefinement.Reader
