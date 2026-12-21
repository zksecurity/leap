module

public import Kernel
public import LeapRefinement.Models.Host
public import LeapRefinement.Image.StreamRead
public import LeapRefinement.Reader.SessionArtifactPacked

/-!
# Packed 44-Byte Declaration/Display Rows (`MappedArtifactRows.from_owned`, `declaration_count`, `declaration`, `encoded_tables`, `InstalledRows.from_owned`)

Proves the 44-byte `declarations`-table wire layout established by
`storage.packed.MappedArtifactRows.from_owned`, total `.fail`-free specifications for
`declaration_count`, `row(..., 44, index)`, `declaration` / `InstalledRows.get .Declarations`, and
`encoded_tables`, and the `InstalledRows.from_owned` serialization correspondence linking each row's
display name to `parse.views.Input.committed_display_name`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models

/-! ## Section 1: 44-Byte Declaration Row Layout & Table Invariant -/

/-- Exact 44-byte wire layout of one packed declaration row written by
`storage.packed.MappedArtifactRows.from_owned`: 4-byte little-endian `decl`, 4-byte
little-endian `display`, 32-byte address digest, and 4-byte little-endian member index. -/
def packedDeclRowBytes (decl display : Std.U32)
    (addr : Array Std.U8 32#usize × Std.U32) : List Std.U8 :=
  (core.num.U32.to_le_bytes decl).val ++
  (core.num.U32.to_le_bytes display).val ++
  addr.1.val ++
  (core.num.U32.to_le_bytes addr.2).val

/-- Concatenation of all 44-byte packed declaration rows for `((decls.zip displays).zip addrs)`. -/
def packedDeclRowsBytes (decls displays : List Std.U32)
    (addrs : List (Array Std.U8 32#usize × Std.U32)) : List Std.U8 :=
  ((decls.zip displays).zip addrs).flatMap
    (fun e => packedDeclRowBytes e.1.1 e.1.2 e.2)

/-- Exact `declarations`-table byte-range invariant on a `Kernel.storage.packed.MappedArtifactRows`:
`decls`, `displays`, and `addrs` have equal length `n`, the backing data is `flat.Data.Bytes raw`,
`raw.deref.val` ends with the 4-byte little-endian `u32` count `n` followed by
`packedDeclRowsBytes decls displays addrs`, and `mar.declarations` spans `[pre.length + 4,
pre.length + 4 + 44 * n)`. -/
def MappedArtifactDeclsTable (mar : Kernel.storage.packed.MappedArtifactRows)
    (decls displays : List Std.U32)
    (addrs : List (Array Std.U8 32#usize × Std.U32)) : Prop :=
  decls.length = displays.length ∧
  decls.length = addrs.length ∧
  ∃ (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)) (pre : List Std.U8) (count : Std.U32),
    mar.data = Kernel.flat.Data.Bytes raw ∧
    count.val = decls.length ∧
    raw.deref.val =
      pre ++ (core.num.U32.to_le_bytes count).val ++
        packedDeclRowsBytes decls displays addrs ∧
    mar.declarations.start.val = pre.length + 4 ∧
    mar.declarations.end.val = pre.length + 4 + 44 * decls.length

/-! ## Section 2: Private Helpers -/

private theorem clone_u8_eq_sapd (x : Std.U8) : core.clone.CloneU8.clone x = .ok x := rfl

private theorem vec_extend_u8_val_sapd {v v' : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok v') :
    v'.val = v.val ++ s.val :=
  vec_extend_from_slice_val clone_u8_eq_sapd h

/-- Normal return of `massert P` establishes `P`. -/
theorem packed_massert_ok {P : Prop} [Decidable P] {u : Unit}
    (h : massert P = .ok u) : P := by
  unfold massert at h
  split at h
  · assumption
  · exact absurd h Leap.Image.fail_ne_ok

private theorem packedDeclRowBytes_length_sapd (decl display : Std.U32)
    (addr : Array Std.U8 32#usize × Std.U32) :
    (packedDeclRowBytes decl display addr).length = 44 := by
  unfold packedDeclRowBytes
  simp only [List.length_append, (core.num.U32.to_le_bytes _).property, addr.1.property]
  rfl

/-- Length of `l.flatMap f` when every element maps to a constant-width byte list of length `w`. -/
theorem flatMap_const_length {α : Type} (l : List α) (f : α → List Std.U8) (w : Nat)
    (hf : ∀ x ∈ l, (f x).length = w) :
    (l.flatMap f).length = w * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)),
      Nat.mul_add, Nat.mul_one]
    omega

/-- Total byte length of `packedDeclRowsBytes decls displays addrs` when all three lists have
equal length. -/
theorem packedDeclRowsBytes_length
    (decls displays : List Std.U32) (addrs : List (Array Std.U8 32#usize × Std.U32))
    (h1 : decls.length = displays.length) (h2 : decls.length = addrs.length) :
    (packedDeclRowsBytes decls displays addrs).length = 44 * decls.length := by
  unfold packedDeclRowsBytes
  rw [flatMap_const_length _ _ 44 (fun e _ => packedDeclRowBytes_length_sapd e.1.1 e.1.2 e.2)]
  rw [List.length_zip, List.length_zip, ← h1, ← h2, Nat.min_self, Nat.min_self]

private theorem packedDeclRowsBytes_split_sapd
    (decls displays : List Std.U32) (addrs : List (Array Std.U8 32#usize × Std.U32))
    (h1 : decls.length = displays.length) (h2 : decls.length = addrs.length)
    (k : Nat) (hk : k < decls.length) :
    packedDeclRowsBytes decls displays addrs =
      packedDeclRowsBytes (decls.take k) (displays.take k) (addrs.take k) ++
      packedDeclRowBytes (decls[k]'hk) (displays[k]'(h1 ▸ hk)) (addrs[k]'(h2 ▸ hk)) ++
      packedDeclRowsBytes (decls.drop (k + 1)) (displays.drop (k + 1)) (addrs.drop (k + 1)) := by
  let z := (decls.zip displays).zip addrs
  have hz_len : z.length = decls.length := by
    simp only [z, List.length_zip, ← h1, ← h2, Nat.min_self]
  have hk_z : k < z.length := by omega
  have hzk : z[k]'hk_z = ((decls[k]'hk, displays[k]'(h1 ▸ hk)), addrs[k]'(h2 ▸ hk)) := by
    simp [z]
  have hz_split : z = z.take k ++ [z[k]'hk_z] ++ z.drop (k + 1) := by
    have htd := (List.take_append_drop k z).symm
    have hdrop : z.drop k = (z[k]'hk_z) :: z.drop (k + 1) := List.drop_eq_getElem_cons hk_z
    rw [hdrop] at htd
    exact htd.trans (by simp)
  have htake : z.take k = ((decls.take k).zip (displays.take k)).zip (addrs.take k) := by
    apply List.ext_getElem
    · simp [z, List.length_take, h1]; omega
    · intro i hi1 hi2
      simp [z]
  have hdrop' : z.drop (k + 1) =
      ((decls.drop (k + 1)).zip (displays.drop (k + 1))).zip (addrs.drop (k + 1)) := by
    apply List.ext_getElem
    · simp [z, List.length_drop, h1]; omega
    · intro i hi1 hi2
      simp [z]
  unfold packedDeclRowsBytes
  change z.flatMap (fun e => packedDeclRowBytes e.1.1 e.1.2 e.2) = _
  rw [hz_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    htake, hdrop', hzk]

/-- Exact byte-output specification for `storage.packed.MappedArtifactRows.from_owned_loop3` on
synchronized equal-length slice iterators. -/
theorem mapped_artifact_rows_from_owned_loop3_spec :
    ∀ (k : Nat) (decls displays : Slice Std.U32)
      (addrs : Slice (Array Std.U8 32#usize × Std.U32))
      (idx : Nat) (buf buf' : alloc.vec.Vec Std.U8),
      decls.val.length = displays.val.length →
      decls.val.length = addrs.val.length →
      decls.val.length - idx = k →
      Kernel.storage.packed.MappedArtifactRows.from_owned_loop3
        { fst := { fst := { slice := decls, i := idx }, snd := { slice := displays, i := idx } },
          snd := { slice := addrs, i := idx } } buf = .ok buf' →
      buf'.val = buf.val ++
        packedDeclRowsBytes (decls.val.drop idx) (displays.val.drop idx) (addrs.val.drop idx) := by
  intro k
  induction k with
  | zero =>
    intro decls displays addrs idx buf buf' h1 h2 hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop3.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn
    rcases bind_eq_ok hn with ⟨⟨o12, it12⟩, hn12, hn⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn12
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn12
    rcases bind_eq_ok hn12 with ⟨⟨o1, f1⟩, hf1, hn12⟩
    unfold core.slice.iter.IteratorSliceIter.next at hf1
    dsimp only at hf1
    have hlen_d : decls.len.val = decls.val.length := rfl
    split at hf1
    · omega
    · rcases Prod.mk.inj (Result.ok_injective hf1) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective hn12) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
      cases Result.ok_injective h
      have hnil1 : decls.val.drop idx = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hnil1, packedDeclRowsBytes]
  | succ k ih =>
    intro decls displays addrs idx buf buf' h1 h2 hk h
    rw [Kernel.storage.packed.MappedArtifactRows.from_owned_loop3.eq_def] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hn, h⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn
    rcases bind_eq_ok hn with ⟨⟨o12, it12⟩, hn12, hn⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn12
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hn12
    rcases bind_eq_ok hn12 with ⟨⟨o1, f1⟩, hf1, hn12⟩
    unfold core.slice.iter.IteratorSliceIter.next at hf1
    dsimp only at hf1
    have hlen_d : decls.len.val = decls.val.length := rfl
    have hlen_p : displays.len.val = displays.val.length := rfl
    have hlen_a : addrs.len.val = addrs.val.length := rfl
    have hlt1 : idx < decls.val.length := by omega
    have hlt2 : idx < displays.val.length := by omega
    have hlt3 : idx < addrs.val.length := by omega
    split at hf1
    · rcases Prod.mk.inj (Result.ok_injective hf1) with ⟨rfl, rfl⟩
      rcases bind_eq_ok hn12 with ⟨⟨o2, f2⟩, hf2, hn12⟩
      unfold core.slice.iter.IteratorSliceIter.next at hf2
      dsimp only at hf2
      split at hf2
      · rcases Prod.mk.inj (Result.ok_injective hf2) with ⟨rfl, rfl⟩
        rcases Prod.mk.inj (Result.ok_injective hn12) with ⟨rfl, rfl⟩
        rcases bind_eq_ok hn with ⟨⟨o3, f3⟩, hf3, hn⟩
        unfold core.slice.iter.IteratorSliceIter.next at hf3
        dsimp only at hf3
        split at hf3
        · rcases Prod.mk.inj (Result.ok_injective hf3) with ⟨rfl, rfl⟩
          rcases Prod.mk.inj (Result.ok_injective hn) with ⟨rfl, rfl⟩
          rcases bind_eq_ok h with ⟨a, ha, h⟩
          rcases bind_eq_ok h with ⟨s, hs, h⟩
          rcases bind_eq_ok h with ⟨buf1, hbuf1, h⟩
          rcases bind_eq_ok h with ⟨a1, ha1, h⟩
          rcases bind_eq_ok h with ⟨s1, hs1, h⟩
          rcases bind_eq_ok h with ⟨buf2, hbuf2, h⟩
          rcases bind_eq_ok h with ⟨s2, hs2, h⟩
          rcases bind_eq_ok h with ⟨buf3, hbuf3, h⟩
          rcases bind_eq_ok h with ⟨a2, ha2, h⟩
          rcases bind_eq_ok h with ⟨s3, hs3, h⟩
          rcases bind_eq_ok h with ⟨buf4, hbuf4, h⟩
          have ha_eq : a = core.num.U32.to_le_bytes (decls.val[idx]'hlt1) :=
            (Result.ok_injective ha).symm
          have hs_eq : s = Array.to_slice a := (Result.ok_injective hs).symm
          have ha1_eq : a1 = core.num.U32.to_le_bytes (displays.val[idx]'hlt2) :=
            (Result.ok_injective ha1).symm
          have hs1_eq : s1 = Array.to_slice a1 := (Result.ok_injective hs1).symm
          have hs2_eq : s2 = Array.to_slice (addrs.val[idx]'hlt3).1 :=
            (Result.ok_injective hs2).symm
          have ha2_eq : a2 = core.num.U32.to_le_bytes (addrs.val[idx]'hlt3).2 :=
            (Result.ok_injective ha2).symm
          have hs3_eq : s3 = Array.to_slice a2 := (Result.ok_injective hs3).symm
          have hbuf4_val : buf4.val = buf.val ++
              packedDeclRowBytes (decls.val[idx]'hlt1) (displays.val[idx]'hlt2)
                (addrs.val[idx]'hlt3) := by
            rw [vec_extend_u8_val_sapd hbuf4, vec_extend_u8_val_sapd hbuf3,
              vec_extend_u8_val_sapd hbuf2, vec_extend_u8_val_sapd hbuf1,
              hs3_eq, ha2_eq, hs2_eq, hs1_eq, ha1_eq, hs_eq, ha_eq]
            simp only [packedDeclRowBytes, Array.to_slice, Slice.from_val, List.append_assoc]
          have hrec := ih decls displays addrs (idx + 1) buf4 buf' h1 h2 (by omega) h
          have hd1 : decls.val.drop idx = (decls.val[idx]'hlt1) :: decls.val.drop (idx + 1) :=
            List.drop_eq_getElem_cons hlt1
          have hd2 : displays.val.drop idx =
              (displays.val[idx]'hlt2) :: displays.val.drop (idx + 1) :=
            List.drop_eq_getElem_cons hlt2
          have hd3 : addrs.val.drop idx = (addrs.val[idx]'hlt3) :: addrs.val.drop (idx + 1) :=
            List.drop_eq_getElem_cons hlt3
          rw [hrec, hbuf4_val, hd1, hd2, hd3]
          unfold packedDeclRowsBytes
          rw [List.zip_cons_cons, List.zip_cons_cons, List.flatMap_cons, List.append_assoc]
        · omega
      · omega
    · omega

private theorem vec_index_eq_sapd {v : alloc.vec.Vec Std.U32} {i : Std.Usize} {x : Std.U32}
    (hlt : i.val < v.val.length)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = .ok x) :
    x = v.val[i.val]'hlt := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq] at h
  have hsv : v.slice.val = v.val := rfl
  rw [hsv, List.getElem?_eq_getElem hlt] at h
  exact (Result.ok_injective h).symm

private theorem installed_rows_from_owned_loop_spec_sapd
    (input : Kernel.parse.Input) (r : Kernel.parse.artifact.arena.Rows) :
    ∀ (k : Nat) (acc out : alloc.vec.Vec Std.U32) (i : Std.Usize),
      r.declarations.val.length - i.val = k →
      (hle : i.val ≤ r.declarations.val.length) →
      acc.val.length = i.val →
      (∀ (j : Nat) (hj : j < i.val) (hj' : j < acc.val.length),
        Kernel.parse.views.Input.committed_display_name input
          (r.declarations.val[j]'(Nat.lt_of_lt_of_le hj hle)) = .ok (acc.val[j]'hj')) →
      Kernel.parse.artifact.InstalledRows.from_owned_loop input r acc i = .ok out →
      out.val.length = r.declarations.val.length ∧
      (∀ (j : Nat) (hj : j < r.declarations.val.length) (hj' : j < out.val.length),
        Kernel.parse.views.Input.committed_display_name input
          (r.declarations.val[j]'hj) = .ok (out.val[j]'hj')) := by
  intro k
  induction k with
  | zero =>
    intro acc out i hk hle hlen hacc h
    rw [Kernel.parse.artifact.InstalledRows.from_owned_loop.eq_def] at h
    have hnot : ¬ (i < alloc.vec.Vec.len r.declarations) := by
      change ¬ (i.val < r.declarations.val.length); omega
    simp only [hnot, ↓reduceIte] at h
    cases Result.ok_injective h
    refine ⟨by omega, fun j hj hj' => hacc j (by omega) hj'⟩
  | succ k ih =>
    intro acc out i hk hle hlen hacc h
    rw [Kernel.parse.artifact.InstalledRows.from_owned_loop.eq_def] at h
    have hlt_val : i.val < r.declarations.val.length := by omega
    have hlt : i < alloc.vec.Vec.len r.declarations := hlt_val
    simp only [hlt, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨i2, hi2, h⟩
    rcases bind_eq_ok h with ⟨i3, hi3, h⟩
    rcases bind_eq_ok h with ⟨acc1, hacc1, h⟩
    rcases bind_eq_ok h with ⟨i4, hi4, h⟩
    have hi2_eq : i2 = r.declarations.val[i.val]'hlt_val := vec_index_eq_sapd hlt_val hi2
    have hacc1_val : acc1.val = acc.val ++ [i3] := vec_push_ok_spec hacc1
    have hpow : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hmax : r.declarations.val.length ≤ Usize.max := r.declarations.property
      have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp [Usize.max, Usize.numBits, UScalarTy.numBits]
      omega
    have hi4_val : i4.val = i.val + 1 := by
      have hEq : i4 = Std.Usize.wrapping_add i 1#usize := (Result.ok_injective hi4).symm
      rw [hEq, Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def]
      have h1 : (1#usize : Std.Usize).val = 1 := rfl
      rw [h1]
      exact Nat.mod_eq_of_lt hpow
    apply ih acc1 out i4 (by omega) (by omega)
      (by rw [hacc1_val, List.length_append, List.length_singleton, hlen, hi4_val])
    · intro j hj hj'
      by_cases hlt_j : j < i.val
      · have hj_acc : j < acc.val.length := by omega
        have helem : acc1.val[j]'hj' = acc.val[j]'hj_acc := by
          have hk_eq := congrArg (fun l => l[j]?) hacc1_val
          rw [List.getElem?_eq_getElem hj', List.getElem?_append_left hj_acc,
            List.getElem?_eq_getElem hj_acc] at hk_eq
          exact Option.some.inj hk_eq
        rw [helem]
        exact hacc j hlt_j hj_acc
      · have hj_eq : j = i.val := by omega
        subst hj_eq
        have helem : acc1.val[i.val]'hj' = i3 := by
          have hk_eq := congrArg (fun l => l[i.val]?) hacc1_val
          rw [List.getElem?_eq_getElem hj', List.getElem?_append_right (by omega), hlen,
            Nat.sub_self] at hk_eq
          exact Option.some.inj hk_eq
        rw [helem, ← hi2_eq]
        exact hi3
    · exact h

/-! ## Section 3: Public Theorems -/

/-- Every normal return of `storage.packed.MappedArtifactRows.from_owned` establishes
`MappedArtifactDeclsTable mar declarations.val display_names.val addresses.val`. -/
theorem storage_packed_mapped_artifact_rows_from_owned_decls_table
    {names levels : Slice Std.U32} {level_parameters : Slice Bool}
    {terms declarations display_names : Slice Std.U32}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {name_bound level_bound term_bound : Std.Usize}
    {mar : Kernel.storage.packed.MappedArtifactRows}
    (h : Kernel.storage.packed.MappedArtifactRows.from_owned
      names levels level_parameters terms declarations display_names addresses
      name_bound level_bound term_bound = .ok mar) :
    MappedArtifactDeclsTable mar declarations.val display_names.val addresses.val := by
  unfold Kernel.storage.packed.MappedArtifactRows.from_owned at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, hm2, h⟩
  rcases bind_eq_ok h with ⟨_, hm3, h⟩
  have hlen1 : declarations.val.length = display_names.val.length := by
    have hEq := packed_massert_ok hm2
    exact congrArg UScalar.val hEq
  have hlen2 : declarations.val.length = addresses.val.length := by
    have hEq := packed_massert_ok hm3
    exact congrArg UScalar.val hEq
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
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨buf6, _, h⟩
  rcases bind_eq_ok h with ⟨r3, hr3, h⟩
  rcases bind_eq_ok h with ⟨i15, hi15, h⟩
  have hi15_val : i15.val = declarations.val.length :=
    try_from_u32_expect_val hr3 hi15
  rcases bind_eq_ok h with ⟨a3, ha3, h⟩
  rcases bind_eq_ok h with ⟨s3, hs3, h⟩
  rcases bind_eq_ok h with ⟨buf7, hbuf7, h⟩
  have ha3_eq : a3 = core.num.U32.to_le_bytes i15 := (Result.ok_injective ha3).symm
  have hs3_eq : s3 = Array.to_slice a3 := (Result.ok_injective hs3).symm
  have hbuf7_val : buf7.val = buf6.val ++ (core.num.U32.to_le_bytes i15).val := by
    rw [vec_extend_u8_val_sapd hbuf7, hs3_eq, ha3_eq]
    simp only [Array.to_slice, Slice.from_val]
  have hbuf7_len : (alloc.vec.Vec.len buf7).val = buf6.val.length + 4 := by
    change buf7.val.length = buf6.val.length + 4
    rw [hbuf7_val, List.length_append, (core.num.U32.to_le_bytes i15).property]
    rfl
  rcases bind_eq_ok h with ⟨i16, hi16, h⟩
  rcases bind_eq_ok h with ⟨z, hz, h⟩
  rcases bind_eq_ok h with ⟨iter3, hiter3, h⟩
  rcases bind_eq_ok h with ⟨buf8, hbuf8, h⟩
  rcases bind_eq_ok h with ⟨a4, ha4, h⟩
  cases Result.ok_injective h
  have hi16_eq : i16 = ⟨declarations, 0⟩ := by
    unfold core.slice.Slice.iter at hi16
    exact (Result.ok_injective hi16).symm
  have hz_eq : z = ⟨⟨declarations, 0⟩, ⟨display_names, 0⟩⟩ := by
    simp only [hi16_eq, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      Std.bind_ok] at hz
    exact (Result.ok_injective hz).symm
  have hiter3_eq : iter3 = ⟨⟨⟨declarations, 0⟩, ⟨display_names, 0⟩⟩, ⟨addresses, 0⟩⟩ := by
    simp only [hz_eq, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      Std.bind_ok] at hiter3
    exact (Result.ok_injective hiter3).symm
  rw [hiter3_eq] at hbuf8
  have hbuf8_val : buf8.val =
      buf6.val ++ (core.num.U32.to_le_bytes i15).val ++
        packedDeclRowsBytes declarations.val display_names.val addresses.val := by
    have h3 := mapped_artifact_rows_from_owned_loop3_spec declarations.val.length declarations display_names
      addresses 0 buf7 buf8 hlen1 hlen2 (by omega) hbuf8
    simpa [hbuf7_val] using h3
  have hbuf8_len : (alloc.vec.Vec.len buf8).val =
      buf6.val.length + 4 + 44 * declarations.val.length := by
    change buf8.val.length = buf6.val.length + 4 + 44 * declarations.val.length
    rw [hbuf8_val, List.length_append, List.length_append,
      (core.num.U32.to_le_bytes i15).property,
      packedDeclRowsBytes_length _ _ _ hlen1 hlen2]
    rfl
  have ha4_deref : a4.deref = buf8 := by
    have := (Result.ok_injective ha4).symm
    subst this; rfl
  refine ⟨hlen1, hlen2, a4, buf6.val, i15, rfl, hi15_val, ?_, hbuf7_len, hbuf8_len⟩
  rw [ha4_deref]
  exact hbuf8_val

/-- Total count contract for `storage.packed.MappedArtifactRows.declaration_count` under
`MappedArtifactDeclsTable`: never fails (`.fail` is impossible) and returns `.ok count` with
`count.val = decls.length`. -/
theorem storage_packed_mapped_artifact_rows_declaration_count_eq
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (ht : MappedArtifactDeclsTable mar decls displays addrs) :
    ∃ count : Std.Usize,
      Kernel.storage.packed.MappedArtifactRows.declaration_count mar = .ok count ∧
      count.val = decls.length := by
  rcases ht with ⟨h1, h2, raw, pre, count0, hdata, hcnt, hraw, hstart, hend⟩
  have h4len : (core.num.U32.to_le_bytes count0).val.length = 4 :=
    (core.num.U32.to_le_bytes count0).property
  have hraw_len : raw.deref.val.length = pre.length + 4 + 44 * decls.length := by
    rw [hraw, List.length_append, List.length_append, h4len,
      packedDeclRowsBytes_length _ _ _ h1 h2]
  have hraw_max : raw.deref.val.length ≤ Usize.max := raw.deref.property
  have hbound_pow : pre.length + 4 + 44 * decls.length < 2 ^ UScalarTy.Usize.numBits := by
    have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    omega
  let lenU : Std.Usize := UScalar.ofNatCore (mar.declarations.end.val - mar.declarations.start.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) mar.declarations.end.hBounds)
  have hrlen_val : lenU.val = 44 * decls.length := by
    simp only [lenU, UScalar.ofNatCore_val_eq, hend, hstart]; omega
  refine ⟨UScalar.ofNatCore decls.length (by omega), ?_, by simp [UScalar.ofNatCore_val_eq]⟩
  unfold Kernel.storage.packed.MappedArtifactRows.declaration_count
  simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
    Std.bind_ok]
  change UScalar.div lenU 44#usize = .ok (UScalar.ofNatCore decls.length (by omega))
  unfold UScalar.div
  split
  · apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (lenU.bv.udiv (44#usize).bv).toNat = (UScalar.ofNatCore decls.length (by omega)).val
    have hudiv : (lenU.bv.udiv (44#usize).bv).toNat = lenU.bv.toNat / (44#usize).bv.toNat :=
      BitVec.toNat_udiv
    rw [hudiv, UScalar.ofNatCore_val_eq]
    change lenU.val / (44#usize : Std.Usize).val = decls.length
    have h44 : (44#usize : Std.Usize).val = 44 := rfl
    rw [h44, hrlen_val]; omega
  · rename_i hno
    exact absurd (by decide) hno

/-- Total lookup contract for `storage.packed.MappedArtifactRows.row` on the 44-byte `declarations`
table under `MappedArtifactDeclsTable`: never fails (`.fail` is impossible), returns `.ok none`
when `decls.length ≤ index.val`, and returns `.ok (some row)` with
`row.val = packedDeclRowBytes (decls[index.val]'hlt) (displays[index.val]'...) (addrs[index.val]'...)`
when `hlt : index.val < decls.length`. -/
theorem storage_packed_mapped_artifact_rows_row_decls
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (ht : MappedArtifactDeclsTable mar decls displays addrs) (index : Std.Usize) :
    (decls.length ≤ index.val →
      Kernel.storage.packed.MappedArtifactRows.row mar mar.declarations 44#usize index = .ok none) ∧
    (∀ hlt : index.val < decls.length,
      ∃ row : Slice Std.U8,
        Kernel.storage.packed.MappedArtifactRows.row mar mar.declarations 44#usize index =
          .ok (some row) ∧
        row.val = packedDeclRowBytes
          (decls[index.val]'hlt)
          (displays[index.val]'(ht.1 ▸ hlt))
          (addrs[index.val]'(ht.2.1 ▸ hlt))) := by
  rcases ht with ⟨h1, h2, raw, pre, count, hdata, hcnt, hraw, hstart, hend⟩
  have h4len : (core.num.U32.to_le_bytes count).val.length = 4 :=
    (core.num.U32.to_le_bytes count).property
  have hraw_len : raw.deref.val.length = pre.length + 4 + 44 * decls.length := by
    rw [hraw, List.length_append, List.length_append, h4len,
      packedDeclRowsBytes_length _ _ _ h1 h2]
  have hraw_max : raw.deref.val.length ≤ Usize.max := raw.deref.property
  have hbound_pow : pre.length + 4 + 44 * decls.length < 2 ^ UScalarTy.Usize.numBits := by
    have hlt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    omega
  let lenU : Std.Usize := UScalar.ofNatCore (mar.declarations.end.val - mar.declarations.start.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) mar.declarations.end.hBounds)
  have hrlen_val : lenU.val = 44 * decls.length := by
    simp only [lenU, UScalar.ofNatCore_val_eq, hend, hstart]; omega
  have hdiv : (lenU / 44#usize : Result Std.Usize) =
      .ok (UScalar.ofNatCore decls.length (by omega)) := by
    change UScalar.div lenU 44#usize = .ok (UScalar.ofNatCore decls.length (by omega))
    unfold UScalar.div
    split
    · apply congrArg Result.ok
      apply UScalar.eq_of_val_eq
      change (lenU.bv.udiv (44#usize).bv).toNat = (UScalar.ofNatCore decls.length (by omega)).val
      have hudiv : (lenU.bv.udiv (44#usize).bv).toNat = lenU.bv.toNat / (44#usize).bv.toNat :=
        BitVec.toNat_udiv
      rw [hudiv, UScalar.ofNatCore_val_eq]
      change lenU.val / (44#usize : Std.Usize).val = decls.length
      have h44 : (44#usize : Std.Usize).val = 44 := rfl
      rw [h44, hrlen_val]; omega
    · rename_i hno
      exact absurd (by decide) hno
  constructor
  · intro hge
    unfold Kernel.storage.packed.MappedArtifactRows.row
    simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
      Std.bind_ok]
    change (lenU / 44#usize >>= fun i1 => _) = _
    rw [hdiv]
    simp only [Bind.bind, Std.bind_ok]
    have hcond : index ≥ UScalar.ofNatCore decls.length (by omega) := by
      change (UScalar.ofNatCore decls.length (by omega)).val ≤ index.val
      simpa [UScalar.ofNatCore_val_eq] using hge
    simp only [hcond, ↓reduceIte]
  · intro hlt
    have hi2_val : (Std.Usize.wrapping_mul index 44#usize).val = 44 * index.val := by
      rw [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size_def]
      have h44 : (44#usize : Std.Usize).val = 44 := rfl
      rw [h44, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hst_val : (Std.Usize.wrapping_add mar.declarations.start
        (Std.Usize.wrapping_mul index 44#usize)).val = pre.length + 4 + 44 * index.val := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hstart, hi2_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hi3_val : (Std.Usize.wrapping_add
        (Std.Usize.wrapping_add mar.declarations.start (Std.Usize.wrapping_mul index 44#usize))
        44#usize).val = pre.length + 4 + 44 * index.val + 44 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, hst_val]
      have h44 : (44#usize : Std.Usize).val = 44 := rfl
      rw [h44]
      exact Nat.mod_eq_of_lt (by omega)
    have hrange1 :
        Std.Usize.wrapping_add mar.declarations.start (Std.Usize.wrapping_mul index 44#usize) ≤
          Std.Usize.wrapping_add
            (Std.Usize.wrapping_add mar.declarations.start (Std.Usize.wrapping_mul index 44#usize))
            44#usize := by
      change (Std.Usize.wrapping_add mar.declarations.start _).val ≤
        (Std.Usize.wrapping_add _ 44#usize).val
      omega
    have hslice_eq :
        raw.deref.val.slice (pre.length + 4 + 44 * index.val)
            (pre.length + 4 + 44 * index.val + 44) =
          packedDeclRowBytes (decls[index.val]'hlt) (displays[index.val]'(h1 ▸ hlt))
            (addrs[index.val]'(h2 ▸ hlt)) := by
      have hsplit := packedDeclRowsBytes_split_sapd decls displays addrs h1 h2 index.val hlt
      have ht1 : (decls.take index.val).length = (displays.take index.val).length := by
        simp [List.length_take, h1]
      have ht2 : (decls.take index.val).length = (addrs.take index.val).length := by
        simp [List.length_take, h2]
      have hpre_len : (pre ++ (core.num.U32.to_le_bytes count).val ++
          packedDeclRowsBytes (decls.take index.val) (displays.take index.val)
            (addrs.take index.val)).length = pre.length + 4 + 44 * index.val := by
        rw [List.length_append, List.length_append, h4len,
          packedDeclRowsBytes_length _ _ _ ht1 ht2, List.length_take,
          Nat.min_eq_left (by omega)]
      have hrow_len : (packedDeclRowBytes (decls[index.val]'hlt) (displays[index.val]'(h1 ▸ hlt))
          (addrs[index.val]'(h2 ▸ hlt))).length = 44 :=
        packedDeclRowBytes_length_sapd _ _ _
      have hraw' : raw.deref.val =
          (pre ++ (core.num.U32.to_le_bytes count).val ++
            packedDeclRowsBytes (decls.take index.val) (displays.take index.val)
              (addrs.take index.val)) ++
          (packedDeclRowBytes (decls[index.val]'hlt) (displays[index.val]'(h1 ▸ hlt))
              (addrs[index.val]'(h2 ▸ hlt)) ++
            packedDeclRowsBytes (decls.drop (index.val + 1)) (displays.drop (index.val + 1))
              (addrs.drop (index.val + 1))) := by
        rw [hraw, hsplit]; simp [List.append_assoc]
      rw [hraw', List.slice, List.drop_left' hpre_len]
      have hsub44 : pre.length + 4 + 44 * index.val + 44 -
          (pre.length + 4 + 44 * index.val) = 44 := by omega
      rw [hsub44, List.take_left' hrow_len]
    have hrow_len_le :
        (raw.deref.val.slice (pre.length + 4 + 44 * index.val)
            (pre.length + 4 + 44 * index.val + 44)).length ≤ Usize.max := by
      rw [hslice_eq, packedDeclRowBytes_length_sapd]
      have h44le : 44 ≤ raw.deref.val.length := by omega
      exact h44le.trans hraw_max
    refine ⟨Slice.from (raw.deref.val.slice (pre.length + 4 + 44 * index.val)
      (pre.length + 4 + 44 * index.val + 44)) hrow_len_le, ?_, ?_⟩
    · unfold Kernel.storage.packed.MappedArtifactRows.row
      simp only [core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len,
        Std.bind_ok]
      change (lenU / 44#usize >>= fun i1 => _) = _
      rw [hdiv]
      simp only [Bind.bind, Std.bind_ok]
      have hnot : ¬ (index ≥ UScalar.ofNatCore decls.length (by omega)) := by
        change ¬ ((UScalar.ofNatCore decls.length (by omega)).val ≤ index.val)
        simpa [UScalar.ofNatCore_val_eq] using Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte, lift, Std.bind_ok, hdata, Kernel.flat.Data.bytes,
        alloc.sync.Arc.deref]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        alloc.vec.Vec.deref, hrange1, hst_val, hi3_val, true_and]
      have hle_raw : pre.length + 4 + 44 * index.val + 44 ≤ raw.val.length := by
        change pre.length + 4 + 44 * index.val + 44 ≤ raw.deref.val.length; omega
      simp only [Slice.length, Slice.from_val, hle_raw, ↓reduceIte, Std.bind_ok]
    · simpa [Slice.from_val] using hslice_eq

/-- Exact total lookup specification for `storage.packed.MappedArtifactRows.declaration` and
`parse.artifact.InstalledRows.get .Declarations` under `MappedArtifactDeclsTable`: never fails
(`.fail` is impossible) and reproduces `decls[index.val]?` unconditionally (no `name_bound` filter
is applied on lookup). -/
theorem storage_packed_mapped_artifact_rows_declaration_eq
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (ht : MappedArtifactDeclsTable mar decls displays addrs) (index : Std.Usize) :
    Kernel.storage.packed.MappedArtifactRows.declaration mar index = .ok decls[index.val]? ∧
    Kernel.parse.artifact.InstalledRows.get mar
        Kernel.parse.artifact.arena.Table.Declarations index = .ok decls[index.val]? := by
  obtain ⟨hge, hlt⟩ := storage_packed_mapped_artifact_rows_row_decls ht index
  have hdecl : Kernel.storage.packed.MappedArtifactRows.declaration mar index =
      .ok decls[index.val]? := by
    unfold Kernel.storage.packed.MappedArtifactRows.declaration
    by_cases h : index.val < decls.length
    · obtain ⟨row, hrow, hrow_val⟩ := hlt h
      rw [hrow, Std.bind_ok]
      dsimp only
      have hpref : row.val = (core.num.U32.to_le_bytes (decls[index.val]'h)).val ++
          ((core.num.U32.to_le_bytes (displays[index.val]'(ht.1 ▸ h))).val ++
            (addrs[index.val]'(ht.2.1 ▸ h)).1.val ++
            (core.num.U32.to_le_bytes (addrs[index.val]'(ht.2.1 ▸ h)).2).val) := by
        rw [hrow_val]; simp only [packedDeclRowBytes, List.append_assoc]
      rw [artifact_id_of_prefix (decls[index.val]'h) row _ hpref, Std.bind_ok,
        List.getElem?_eq_getElem h]
    · have hge' : decls.length ≤ index.val := Nat.le_of_not_lt h
      rw [hge hge', Std.bind_ok, List.getElem?_eq_none hge']
  exact ⟨hdecl, hdecl⟩

/-- Total byte-slice contract for `storage.packed.MappedArtifactRows.encoded_tables` under
`MappedArtifactNamesTable` and `MappedArtifactDeclsTable`: never fails (`.fail` is impossible)
and returns `.ok bytes` equal to the full backing buffer `raw.deref.val` (whose prefix is the
counted `names` table and whose tail is the 4-byte declaration count followed by
`packedDeclRowsBytes decls displays addrs`, as copied into `BOOTSTRAP` by
`encode_bootstrap_registry`). -/
theorem storage_packed_mapped_artifact_rows_encoded_tables_eq
    {mar : Kernel.storage.packed.MappedArtifactRows}
    {names decls displays : List Std.U32}
    {addrs : List (Array Std.U8 32#usize × Std.U32)}
    (hn : MappedArtifactNamesTable mar names)
    (hd : MappedArtifactDeclsTable mar decls displays addrs) :
    ∃ (bytes : Slice Std.U8) (raw : alloc.sync.Arc (alloc.vec.Vec Std.U8)),
      mar.data = Kernel.flat.Data.Bytes raw ∧
      Kernel.storage.packed.MappedArtifactRows.encoded_tables mar = .ok bytes ∧
      bytes.val = raw.deref.val := by
  rcases hn with ⟨_, _, _, _, _, _, hnames_start, _⟩
  rcases hd with ⟨h1, h2, raw, pre, count, hdata, _, hraw, _, hend⟩
  have h4len : (core.num.U32.to_le_bytes count).val.length = 4 :=
    (core.num.U32.to_le_bytes count).property
  have hraw_len : raw.deref.val.length = pre.length + 4 + 44 * decls.length := by
    rw [hraw, List.length_append, List.length_append, h4len,
      packedDeclRowsBytes_length _ _ _ h1 h2]
  have hwsub : (Std.Usize.wrapping_sub mar.names.start 4#usize).val = 0 := by
    rw [Usize.wrapping_sub_val_eq, hnames_start]
    have h4 : (4#usize : Std.Usize).val = 4 := rfl
    have hsz : 4 ≤ UScalar.size UScalarTy.Usize := by
      have hge := Leap.Image.usize_size_ge
      omega
    rw [h4, Nat.add_sub_of_le hsz, Nat.mod_self]
  have hle0 : Std.Usize.wrapping_sub mar.names.start 4#usize ≤ mar.declarations.end := by
    change (Std.Usize.wrapping_sub mar.names.start 4#usize).val ≤ mar.declarations.end.val
    omega
  have hle_end : mar.declarations.end.val ≤ raw.val.length := by
    change mar.declarations.end.val ≤ raw.deref.val.length
    omega
  have hslice_all : raw.deref.val.slice 0 mar.declarations.end.val = raw.deref.val := by
    rw [List.slice, List.drop_zero, Nat.sub_zero, hend, ← hraw_len, List.take_length]
  have hlen_le : (raw.deref.val.slice 0 mar.declarations.end.val).length ≤ Usize.max := by
    rw [hslice_all]; exact raw.deref.property
  refine ⟨Slice.from (raw.deref.val.slice 0 mar.declarations.end.val) hlen_le, raw, hdata, ?_, ?_⟩
  · unfold Kernel.storage.packed.MappedArtifactRows.encoded_tables
    simp only [hdata, Kernel.flat.Data.bytes, alloc.sync.Arc.deref, lift, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      alloc.vec.Vec.deref, hle0, true_and]
    simp only [Slice.length, Slice.from_val, hle_end, ↓reduceIte, hwsub]
  · simpa [Slice.from_val] using hslice_all

/-- Links `parse.artifact.InstalledRows.from_owned` to `MappedArtifactDeclsTable`: every normal
return exposes the `display_names` vector produced by `InstalledRows.from_owned_loop` (matching
the `hdn` witness consumed by `parse_artifact_import_source_bounds_through_commits`), records
pointwise `parse.views.Input.committed_display_name input` equations on `display_names.val`,
and establishes `MappedArtifactDeclsTable mar rows.declarations.val display_names.val addresses.val`. -/
theorem parse_artifact_installed_rows_from_owned_decls_spec
    {input : Kernel.parse.Input} {rows : Kernel.parse.artifact.arena.Rows}
    {addresses : Slice ((Array Std.U8 32#usize) × Std.U32)}
    {mar : Kernel.parse.artifact.InstalledRows}
    (h : Kernel.parse.artifact.InstalledRows.from_owned input rows addresses = .ok mar) :
    ∃ display_names : alloc.vec.Vec Std.U32,
      Kernel.parse.artifact.InstalledRows.from_owned_loop input rows
        (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations)) 0#usize =
          .ok display_names ∧
      (∀ (k : Nat) (hk : k < rows.declarations.val.length) (hk' : k < display_names.val.length),
        Kernel.parse.views.Input.committed_display_name input (rows.declarations.val[k]'hk) =
          .ok (display_names.val[k]'hk')) ∧
      MappedArtifactDeclsTable mar rows.declarations.val display_names.val addresses.val := by
  unfold Kernel.parse.artifact.InstalledRows.from_owned at h
  rcases bind_eq_ok h with ⟨display_names, hloop, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨mar1, hmar, h⟩
  cases Result.ok_injective h
  have hacc0_len :
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations)).val.length =
        (0#usize : Std.Usize).val := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨_, hpw⟩ := installed_rows_from_owned_loop_spec_sapd input rows
    rows.declarations.val.length
    (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len rows.declarations))
    display_names 0#usize (by rfl) (Nat.zero_le _) hacc0_len (fun _ hj _ => by cases hj) hloop
  have ht := storage_packed_mapped_artifact_rows_from_owned_decls_table hmar
  refine ⟨display_names, hloop, hpw, ?_⟩
  simpa [alloc.vec.Vec.deref] using ht

end LeapRefinement.Reader
