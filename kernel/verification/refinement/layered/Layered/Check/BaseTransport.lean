import Layered.Check.StorageBase
import Layered.Check.EnvTransaction
import Layered.Check.EnvInvariant
import Layered.Check.Iter
import LeapRefinement.Image.WriterHost
import LeapRefinement.Terms.Arena
import LeapRefinement.Image.WriterAgree
import LeapRefinement.Image.WriterSource

/-!
# Reads of a base across sealing and sharing

A base whose chunks tile its sealed range from its prefix (`BaseLayout`) reads, in its chunk range,
the value of the chunk that covers the index (`tileGet`, `get_flat`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Models Leap.Refinement.Terms
open Leap.EndStatement (arenaCell)

namespace Layered.Check

export Leap.Refinement.Terms (ChunksTile)

/-- The value at `i` of the chunk covering `i`, if any. -/
def tileGet {T : Type} : List (storage.Chunk T) → Nat → Option T
  | [], _ => none
  | c :: cs, i =>
    if c.start.val ≤ i ∧ i < c.start.val + c.values.val.length then c.values.val[i - c.start.val]?
    else tileGet cs i

/-- The layout a base's reads rely on: its length equations (`BaseLenWF`), and, for a flat part,
the image prefix within the sealed part and chunks tiling the sealed part from the prefix. -/
structure BaseLayout {T : Type} (b : storage.Base T) : Prop where
  len : BaseLenWF b
  tiles : ∀ f, b.flat = some f → f.prefix_len.val ≤ f.sealed_len.val ∧
    ChunksTile f.prefix_len.val f.chunks.val f.sealed_len.val

theorem tileGet_append_old {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)}
    (c : storage.Chunk T) {i : Nat}, ChunksTile s cs m → c.start.val = m → i < m →
      tileGet (cs ++ [c]) i = tileGet cs i
  | _, _, [], c, i, _, hc, hi => by
    simp only [List.nil_append, tileGet]
    rw [ite_eq_right (by omega)]
  | _, _, _ :: _, c, _, ⟨_, h⟩, hc, hi => by
    simp only [List.cons_append, tileGet]
    split
    · rfl
    · exact tileGet_append_old c h hc hi

theorem tileGet_append_new {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)}
    (c : storage.Chunk T) {i : Nat}, ChunksTile s cs m → c.start.val = m → m ≤ i →
      tileGet (cs ++ [c]) i = c.values.val[i - m]?
  | _, _, [], c, i, h, hc, hi => by
    simp only [ChunksTile] at h; subst h
    simp only [List.nil_append, tileGet, hc]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]
  | _, _, _ :: _, c, _, ⟨_, h⟩, hc, hi => by
    have := ChunksTile.le h
    simp only [List.cons_append, tileGet]
    rw [ite_eq_right (by omega)]
    exact tileGet_append_new c h hc hi

/-- In a tiling of `[s, e)`, an index of the range has a cut: the chunks starting at or before it
are the first `k`, and the `k`-th covers it and gives `tileGet`. -/
theorem ChunksTile.cut {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)} {i : Nat},
    ChunksTile s cs e → s ≤ i → i < e →
    ∃ k, ∃ hk : 0 < k ∧ k ≤ cs.length,
      (∀ (j : Nat) (hj : j < cs.length), (cs[j].start.val ≤ i ↔ j < k)) ∧
      cs[k - 1].start.val ≤ i ∧ tileGet cs i = cs[k - 1].values.val[i - cs[k - 1].start.val]?
  | _, _, [], _, h, hs, hi => by simp only [ChunksTile] at h; omega
  | s, e, c :: cs, i, ⟨hc, h⟩, hs, hi => by
    by_cases hin : i < s + c.values.val.length
    · refine ⟨1, ⟨by omega, by simp⟩, fun j hj => ?_, by simp [hc, hs], ?_⟩
      · cases j with
        | zero => simp [hc, hs]
        | succ j =>
          have := ChunksTile.start_ge h _ (List.getElem_mem (l := cs) (n := j) (by simpa using hj))
          simp only [List.getElem_cons_succ]
          omega
      · simp only [tileGet, Nat.sub_self, List.getElem_cons_zero]
        rw [ite_eq_left (by omega)]
    · obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hget⟩ := ChunksTile.cut h (by omega) hi
      refine ⟨k + 1, ⟨by omega, by simp; omega⟩, fun j hj => ?_, ?_, ?_⟩
      · cases j with
        | zero => simp [hc, hs]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have := hcut j (by simpa using hj)
          omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simpa using hle
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [tileGet]
        rw [ite_eq_right (by omega)]
        simpa using hget

theorem vec_slice_get {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref v) i =
      Result.ok v.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    alloc.vec.Vec.deref
  simp

/-- A flat base of the layout reads its tail past the sealed part, its cache within the prefix,
and its chunks between. -/
theorem get_flat {T : Type} (inst : storage.PageRecord T) {b : storage.Base T} {f : storage.Flat T} (hl : BaseLayout b)
    (hf : b.flat = some f) (i : Usize) :
    storage.Base.get inst b i =
      if f.sealed_len.val ≤ i.val then Result.ok f.tail.val[i.val - f.sealed_len.val]?
      else if i.val < f.prefix_len.val then
        (match f.pages with
         | some p => do let t ← storage.page_cache.Pages.get inst p i; Result.ok (some t)
         | none => Result.ok none)
      else Result.ok (tileGet f.chunks.val i.val) := by
  have hv : b.values.val = [] := by have := hl.len; simp only [BaseLenWF, hf] at this; exact this.1
  obtain ⟨hpre, htile⟩ := hl.tiles f hf
  unfold storage.Base.get storage.Base.get_packed
  simp only [vec_slice_get, hv, List.getElem?_nil, bind_ok, hf, core.option.Option.is_none,
    Option.isNone_some, Bool.false_eq_true, ↓reduceIte, core.option.Option.as_ref]
  by_cases hs : f.sealed_len.val ≤ i.val
  · have h1 : i ≥ f.sealed_len := by simp only [ge_iff_le, UScalar.le_equiv]; omega
    have hw : (Std.Usize.wrapping_sub i f.sealed_len).val = i.val - f.sealed_len.val :=
      uscalar_wrapping_sub_val i f.sealed_len hs
    simp only [h1, hs, ↓reduceIte, lift, bind_ok, hw]
  · have h1 : ¬ i ≥ f.sealed_len := by simp only [ge_iff_le, UScalar.le_equiv]; omega
    simp only [h1, hs, ↓reduceIte]
    by_cases hp : i.val < f.prefix_len.val
    · have h2 : i < f.prefix_len := by simp only [UScalar.lt_equiv]; omega
      simp only [h2, hp, ↓reduceIte]
      cases f.pages <;> rfl
    · have h2 : ¬ i < f.prefix_len := by simp only [UScalar.lt_equiv]; omega
      simp only [h2, hp, ↓reduceIte]
      obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hget⟩ := ChunksTile.cut htile (i := i.val) (by omega) (by omega)
      obtain ⟨r, hr, hrv⟩ := StdModel.partitionPoint_cut
        (storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool inst)
        (alloc.vec.Vec.deref f.chunks) i ⟨k, by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega⟩ (· = i) rfl
        (fun p hp' j => by
          subst hp'
          refine ⟨p, ?_, rfl⟩
          simp only [storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool.call_mut,
            UScalar.le_equiv]
          have := hcut j.val (by simpa [alloc.vec.Vec.deref, Slice.from_val] using j.isLt)
          simp only [alloc.vec.Vec.deref, Slice.from_val] at this ⊢
          rw [decide_eq_decide.mpr this])
      rw [hr, bind_ok]
      have hsp := Usize.checked_sub_bv_spec r 1#usize
      simp only [lift, bind_ok]
      cases hc : Usize.checked_sub r 1#usize with
      | none =>
        simp only [hc] at hsp
        exfalso
        revert hsp
        simp only [imp_false]
        scalar_tac
      | some m =>
        simp only [hc] at hsp
        have hm : m.val = k - 1 := by
          have := hsp.2.1; have h1 : (1#usize : Usize).val = 1 := rfl
          have hr1 : r.val = k := by simpa using hrv
          omega
        have hml : m.val < f.chunks.val.length := by omega
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (storage.Chunk T)) f.chunks m =
            Result.ok f.chunks.val[k - 1] := by
          simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
          have hget' : f.chunks[m.val]? = some f.chunks.val[k - 1] := by
            change f.chunks.val[m.val]? = _
            simp only [hm]
            exact List.getElem?_eq_getElem _
          rw [hget']
        have hw : (Std.Usize.wrapping_sub i f.chunks.val[k - 1].start).val = i.val - f.chunks.val[k - 1].start.val :=
          uscalar_wrapping_sub_val i _ hle
        simp only [hidx, bind_ok, alloc.sync.Arc.deref, hw, hget]

theorem get_plain {T : Type} (inst : storage.PageRecord T) {b : storage.Base T} (hf : b.flat = none) (i : Usize) :
    storage.Base.get inst b i = Result.ok b.values.val[i.val]? := by
  unfold storage.Base.get
  simp only [vec_slice_get, bind_ok]
  cases b.values.val[i.val]? <;> simp [hf, core.option.Option.is_none]

/-- `seal` moves the materialized values, or a flat part's tail, into a chunk at the sealed length:
it keeps the layout and every read, and leaves a flat part with no values and an empty tail whose
cache is the input's. -/
theorem seal_get_with_prefix {T : Type} (inst : storage.PageRecord T) {b b' : storage.Base T} (hl : BaseLayout b)
    (h : storage.Base.seal b = Result.ok b') :
    BaseLayout b' ∧ b'.values.val = [] ∧ b'.len = b.len ∧
      (∃ f', b'.flat = some f' ∧ f'.tail.val = [] ∧ f'.pages = b.flat.bind (·.pages) ∧
        f'.prefix_len = (b.flat.map (·.prefix_len)).getD 0#usize) ∧
      ∀ i, storage.Base.get inst b' i = storage.Base.get inst b i := by
  have hlen := hl.len
  have hnew : ∀ (U : Type), (alloc.vec.Vec.new U).val = [] := fun _ => rfl
  have hvl : ∀ {U : Type} (v : alloc.vec.Vec U), (alloc.vec.Vec.len v).val = v.val.length :=
    fun v => by simp [alloc.vec.Vec.len]
  unfold storage.Base.seal at h
  cases hf : b.flat with
  | none =>
    simp only [BaseLenWF, hf] at hlen
    simp only [hf, core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else,
      storage.Base.seal.closure.Insts.CoreOpsFunctionFnOnceTupleFlat.call_once, bind_ok,
      alloc.vec.Vec.is_empty, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      lift, alloc.sync.Arc.new] at h
    by_cases hve : b.values.val = []
    · simp only [hve, List.isEmpty_nil, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      have hl' : BaseLayout (storage.Base.mk b.values b.len
          (some (storage.Flat.mk 0#usize (alloc.vec.Vec.new _) 0#usize (alloc.vec.Vec.new T) none))) :=
        ⟨⟨hve, by simp [hlen, hve, hnew]⟩, fun f hf' => by
          cases hf'; exact ⟨Nat.le_refl _, rfl⟩⟩
      refine ⟨hl', hve, rfl, ⟨_, rfl, hnew T, rfl, rfl⟩, fun i => ?_⟩
      rw [get_flat inst hl' rfl, get_plain inst hf, hve]
      simp [hnew]
    · have hne : b.values.val.isEmpty = false := by simpa using hve
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      simp only at hv2
      obtain ⟨c2, hc2, hv2⟩ := bind_eq_ok hv2
      cases Result.ok_injective hv2
      simp only [uncurry_apply_pair, hnew, List.isEmpty_nil, ↓reduceIte] at h
      cases Result.ok_injective h
      cases Result.ok_injective h
      have hc2' := vec_push_val hc2
      simp only [hnew, List.nil_append] at hc2'
      have hw : (Std.Usize.wrapping_add 0#usize (alloc.vec.Vec.len b.values)).val = b.values.val.length := by
        rw [usize_wrapping_add_val _ _ (by simp only [hvl]; scalar_tac)]
        simp [hvl]
      have hl' : BaseLayout (storage.Base.mk (alloc.vec.Vec.new T) b.len (some (storage.Flat.mk 0#usize c2
          (Std.Usize.wrapping_add 0#usize (alloc.vec.Vec.len b.values)) (alloc.vec.Vec.new T) none))) := by
        refine ⟨⟨hnew T, by simp only [hw, hnew, hlen]; rfl⟩, fun f hf' => ?_⟩
        cases hf'
        refine ⟨Nat.zero_le _, ?_⟩
        simp only [hc2', ChunksTile, hw]
        exact ⟨trivial, by simp⟩
      refine ⟨hl', hnew T, rfl, ⟨_, rfl, hnew T, rfl, rfl⟩, fun i => ?_⟩
      rw [get_flat inst hl' rfl, get_plain inst hf]
      simp only [hw, hnew]
      by_cases hi : b.values.val.length ≤ i.val
      · simp [hi]
      · simp [hi, tileGet, hc2']
  | some f =>
    simp only [BaseLenWF, hf] at hlen
    obtain ⟨hpre, htile⟩ := hl.tiles f hf
    simp only [hf, core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else, bind_ok,
      alloc.vec.Vec.is_empty, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      lift, alloc.sync.Arc.new, hlen.1, List.isEmpty_nil, ↓reduceIte, uncurry_apply_pair] at h
    by_cases ht : f.tail.val = []
    · simp only [ht, List.isEmpty_nil, ↓reduceIte] at h
      cases Result.ok_injective h
      have hb : storage.Base.mk b.values b.len (some f) = b := by rw [← hf]
      rw [hb]
      exact ⟨hl, hlen.1, rfl, ⟨f, hf, ht, by simp, by simp⟩, fun _ => rfl⟩
    · have hne : f.tail.val.isEmpty = false := by simpa using ht
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hc2' := vec_push_val hc2
      have hw : (Std.Usize.wrapping_add f.sealed_len (alloc.vec.Vec.len f.tail)).val =
          f.sealed_len.val + f.tail.val.length := by
        rw [usize_wrapping_add_val _ _ (by simp only [hvl]; scalar_tac)]
        simp [hvl]
      have hl' : BaseLayout (storage.Base.mk b.values b.len (some (storage.Flat.mk f.prefix_len c2
          (Std.Usize.wrapping_add f.sealed_len (alloc.vec.Vec.len f.tail)) (alloc.vec.Vec.new T) f.pages))) := by
        refine ⟨⟨hlen.1, by simp only [hw, hnew, hlen.2]; rfl⟩, fun f' hf' => ?_⟩
        cases hf'
        refine ⟨by simp only [hw]; omega, ?_⟩
        simp only [hc2', hw]
        exact htile.append ⟨f.sealed_len, f.tail⟩ rfl
      refine ⟨hl', hlen.1, rfl, ⟨_, rfl, hnew T, by simp, by simp⟩, fun i => ?_⟩
      rw [get_flat inst hl' rfl, get_flat inst hl hf]
      simp only [hw, hnew, hc2']
      by_cases h1 : f.sealed_len.val + f.tail.val.length ≤ i.val
      · have h2 : f.sealed_len.val ≤ i.val := by omega
        simp only [h1, h2, ↓reduceIte, List.getElem?_nil]
        rw [List.getElem?_eq_none (by omega)]
      · by_cases h2 : f.sealed_len.val ≤ i.val
        · have h3 : ¬ i.val < f.prefix_len.val := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          rw [tileGet_append_new _ htile rfl h2]
        · simp only [h1, h2, ↓reduceIte]
          rw [tileGet_append_old _ htile rfl (by omega)]

/-- `append` of a tail that fits: onto the materialized values of a plain base, onto the flat
tail of a flat one. -/
theorem base_append {T : Type} {b b' : storage.Base T} {tail tail' : alloc.vec.Vec T}
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
      match b.flat with
      | none => b'.flat = none ∧ b'.values.val = b.values.val ++ tail.val
      | some f => b'.values = b.values ∧
          ∃ t', b'.flat = some { f with tail := t' } ∧ t'.val = f.tail.val ++ tail.val := by
  cases hf : b.flat with
  | none =>
    obtain ⟨hf', hl', hv', ht'⟩ := Leap.Refinement.Terms.storage_base_append_spec hf hbound h
    exact ⟨hl', ht', hf', hv'⟩
  | some f =>
    unfold storage.Base.append at h
    have hlen' := usize_wrapping_add_val b.len (alloc.vec.Vec.len tail) hbound
    simp only [hf, lift, bind_ok, alloc.vec.Vec.is_empty, uncurry_apply_pair] at h
    by_cases he : f.tail.val.isEmpty = true
    · have hnil : f.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h
      obtain ⟨_, _, h3⟩ := bind_eq_ok h
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        cases Result.ok_injective h4
        exact ⟨hlen', hnil, rfl, _, rfl, by simp [hnil]⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        cases Result.ok_injective hret
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · cases Result.ok_injective happ
          exact ⟨hlen', rfl, rfl, _, rfl, by simp [hnil]⟩
        · simp at happ
    · have heFalse : f.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h
      cases Result.ok_injective hret
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · cases Result.ok_injective happ
        exact ⟨hlen', rfl, rfl, _, rfl, by simp⟩
      · simp at happ

end Layered.Check
