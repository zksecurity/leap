module

public import Layered.Check.MapLayers
public import LeapRefinement.Host.Transfer.MapClone

/-! # The extracted seal preserves post-image reads

The hash-table walks implement left folds. Their keys are distinct within each table, so the resulting lookup is independent of the order the iterator chooses. Layer order, in contrast, is significant. Newer bindings win, including removals.
-/

@[expose] public section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Models Leap.Host.Transfer

namespace Layered.Check

abbrev FxTable (K V : Type) := std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global

variable {K V : Type} [DecidableEq K]

/-- Layers in order of publication, as functions of their full keys. -/
def layerReads (ls : List (MapLayer K V)) : List (LayerLook K V) :=
  ls.map (fun m => fmLook m.deref.contents)

theorem layerReads_lookup (ls : List (MapLayer K V)) (q : K) :
    ls.foldl (fun acc l => (l.deref.contents.lookup q).or acc) none = sealedLook (layerReads ls) q := by
  induction ls using List.reverseRecOn with
  | nil => rfl
  | append_singleton ls l ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [layerReads, List.map_append, List.map_cons, List.map_nil, sealedLook_concat,
      over, fmLook_eq_lookup]

theorem layer_lookup (H : core.hash.Hash K) (E : core.cmp.Eq K) (he : EqSpec E)
    (layers : Slice (MapLayer K V)) (q : K) :
    storage.lookup_layer H E (core.borrow.Borrow.Blanket K) H E layers q =
      ok (sealedLook (layerReads layers.val) q) := by
  rw [lookup_layer_spec H E he, layerReads_lookup]

section
variable {H : core.hash.Hash K} {E : core.cmp.Eq K} {C : core.clone.Clone K} {CV : core.clone.Clone V}

omit [DecidableEq K] in
private theorem inserted_contents {W : Type} (he : EqSpec E)
    {t out : FxTable K W} {k : K} {v : W} {old : Option W}
    (h : std.collections.hash.map.HashMap.insert E H
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher t k v = ok (old, out)) :
    out.contents = t.contents.put k v := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_identity E he, bind_ok] at h
  obtain ⟨tab, ht, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  have contents (key : K) (hw : withContents t (t.contents.put key v) = ok tab) :
      tab.contents = t.contents.put key v := by
    unfold withContents at hw
    split at hw
    · cases Result.ok_injective hw; rfl
    · simp at hw
  split at ht
  · exact contents _ ht
  · rename_i p found
    have same := find_key _ _ _ found
    rw [same] at ht
    exact contents _ ht

omit [DecidableEq K] in
theorem remove_walk (he : EqSpec E) (hc : ∀ k, C.clone k = ok k)
    (es : List (K × Unit)) {t out : FxTable K (Option V)}
    (h : storage.add_delta_loop0 H E C ⟨es⟩ t = ok out) :
    out.contents = es.foldl (fun m p => m.put p.1 none) t.contents := by
  induction es generalizing t with
  | nil =>
    rw [storage.add_delta_loop0.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons p es ih =>
    obtain ⟨k, v⟩ := p
    rw [storage.add_delta_loop0.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok, hc] at h
    obtain ⟨⟨old, next⟩, inserted, h⟩ := bind_eq_ok h
    rw [ih h, inserted_contents he inserted, List.foldl_cons]

omit [DecidableEq K] in
theorem local_walk (he : EqSpec E) (hc : ∀ k, C.clone k = ok k)
    (hv : ∀ v, CV.clone v = ok v)
    (es : List (K × V)) {t out : FxTable K (Option V)}
    (h : storage.add_delta_loop1 H E C CV ⟨es⟩ t = ok out) :
    out.contents = es.foldl (fun m p => m.put p.1 (some p.2)) t.contents := by
  induction es generalizing t with
  | nil =>
    rw [storage.add_delta_loop1.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons p es ih =>
    obtain ⟨k, v⟩ := p
    rw [storage.add_delta_loop1.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok, hc, hv] at h
    obtain ⟨⟨old, next⟩, inserted, h⟩ := bind_eq_ok h
    rw [ih h, inserted_contents he inserted, List.foldl_cons]

omit [DecidableEq K] in
theorem layer_walk (he : EqSpec E) (hc : ∀ k, C.clone k = ok k)
    (hv : ∀ v, CV.clone v = ok v)
    (es : List (K × (Option V))) {t out : FxTable K (Option V)}
    (h : storage.fold_layers_loop0_loop0 H E C CV ⟨es⟩ t = ok out) :
    out.contents = es.foldl (fun m p => m.put p.1 p.2) t.contents := by
  induction es generalizing t with
  | nil =>
    rw [storage.fold_layers_loop0_loop0.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons p es ih =>
    obtain ⟨k, v⟩ := p
    have clone : core.option.Option.Insts.CoreCloneClone.clone CV v = ok v := by
      cases v <;> simp [core.option.Option.Insts.CoreCloneClone.clone, hv]
    rw [storage.fold_layers_loop0_loop0.eq_1] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok, hc, clone] at h
    obtain ⟨⟨old, next⟩, inserted, h⟩ := bind_eq_ok h
    rw [ih h, inserted_contents he inserted, List.foldl_cons]

theorem add_delta_spec (he : EqSpec E) (hc : ∀ k, C.clone k = ok k) (hv : ∀ v, CV.clone v = ok v)
    {t out : FxTable K (Option V)} {loc : FxTable K V} {rem : FxTable K Unit}
    (h : storage.add_delta H E C CV t loc rem = ok out) :
    fmLook out.contents =
      over (privLook (fmLook loc.contents) (fun q => (fmLook rem.contents q).isSome)) (fmLook t.contents) := by
  simp only [storage.add_delta, SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    std.collections.hash.map.HashMap.iter, bind_ok] at h
  obtain ⟨mid, hr, hl⟩ := bind_eq_ok h
  rw [local_walk he hc hv _ hl, remove_walk he hc _ hr, putDelta_over]

theorem fold_layers_spec (he : EqSpec E) (hc : ∀ k, C.clone k = ok k) (hv : ∀ v, CV.clone v = ok v)
    {ls : Slice (MapLayer K V)} {out : FxTable K (Option V)}
    (call : storage.fold_layers H E C CV ls = ok out) :
    fmLook out.contents = sealedLook (layerReads ls.val) := by
  have loop : ∀ (i : Usize) (t : FxTable K (Option V)),
      storage.fold_layers_loop0 H E C CV ls i t = ok out →
      fmLook out.contents = over (sealedLook (layerReads (ls.val.drop i.val))) (fmLook t.contents) := by
    partial_induct storage.fold_layers_loop0
    intro body ih i t h
    rw [slice_get_usize_spec, bind_ok] at h
    by_cases hi : i.val < ls.val.length
    · simp only [List.getElem?_eq_getElem hi, lift, bind_ok, std.collections.hash.map.HashMap.iter] at h
      obtain ⟨mid, step, h⟩ := bind_eq_ok h
      have update : fmLook mid.contents = over (fmLook ls.val[i.val].deref.contents) (fmLook t.contents) := by
        rw [layer_walk he hc hv _ step, putAll_over _ (mapOrder_nodup _), listLook_mapOrder]
      rw [ih _ _ h, usize_wrapping_succ_val i hi ls.property, update, List.drop_eq_getElem_cons hi]
      simp only [layerReads, List.map_cons, sealedLook_cons, over_assoc]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h
      cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt hi)]
      exact (noLayer_over _).symm
  unfold storage.fold_layers at call
  obtain ⟨empty, init, call⟩ := bind_eq_ok call
  have hempty : fmLook empty.contents = noLayer := by
    cases Result.ok_injective init
    rfl
  rw [loop _ _ call, hempty, over_noLayer]
  rfl

theorem seal_layers_spec (he : EqSpec E) (hc : ∀ k, C.clone k = ok k) (hv : ∀ v, CV.clone v = ok v)
    {ls out : alloc.vec.Vec (MapLayer K V)} {loc : FxTable K V} {rem : FxTable K Unit}
    (call : storage.seal_layers H E C CV ls loc rem = ok out) :
    sealedLook (layerReads out.val) = over
      (privLook (fmLook loc.contents) (fun q => (fmLook rem.contents q).isSome)) (sealedLook (layerReads ls.val)) := by
  unfold storage.seal_layers at call
  simp only [hashMap_is_empty_spec, vec_clone_arcs, bind_ok] at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr shared =>
    split at routed
    · rename_i hl
      split at routed
      · rename_i hr
        cases Result.ok_injective routed
        cases Result.ok_injective call
        have emptyLocal := List.isEmpty_iff.mp hl
        have emptyRemoved := List.isEmpty_iff.mp hr
        funext q
        simp [over_privLook, fmLook, emptyLocal, emptyRemoved]
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed
  | inl _ =>
    obtain ⟨⟨shared, table⟩, init, call⟩ := bind_eq_ok call
    obtain ⟨delta, added, push⟩ := bind_eq_ok call
    have old : over (fmLook table.contents) (sealedLook (layerReads shared.val)) =
        sealedLook (layerReads ls.val) := by
      split at init
      · obtain ⟨merged, hm, init⟩ := bind_eq_ok init
        cases Result.ok_injective init
        rw [fold_layers_spec he hc hv hm]
        exact over_noLayer _
      · obtain ⟨empty, hd, init⟩ := bind_eq_ok init
        cases Result.ok_injective init
        cases Result.ok_injective hd
        exact noLayer_over _
    rw [vec_push_val push]
    unfold layerReads
    rw [List.map_append, List.map_singleton, sealedLook_concat]
    change over (fmLook delta.contents) (sealedLook (layerReads shared.val)) = _
    rw [add_delta_spec he hc hv added, ← over_assoc, old]

end

/-- The probe loop of a flat map lookup reads only the flat table, not the map it is threaded with. -/
theorem get_flat_loop_irrel {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq Q)
    (B : core.borrow.Borrow K Q) (P : storage.PageRecord (K × V)) (key : Q)
    (val : alloc.sync.Arc (storage.FlatMap K V)) (slots : Slice U64) (hash : U32)
    (bb : storage.Base (K × V)) (sl : storage.packed.HashSlots) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n → ∀ m1 m2 : storage.Map K V,
      storage.Map.get_flat_loop H E B P m1 key val slots hash s remaining bb sl =
      storage.Map.get_flat_loop H E B P m2 key val slots hash s remaining bb sl := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s remaining hn m1 m2
    rw [storage.Map.get_flat_loop.eq_1, storage.Map.get_flat_loop.eq_1]
    by_cases positive : remaining > 0#usize
    · have hpos : (1#usize).val ≤ remaining.val := by
        change 0 < remaining.val at positive
        change 1 ≤ remaining.val
        omega
      have step (slot : Usize) :
          storage.Map.get_flat_loop H E B P m1 key val slots hash slot
              (remaining.wrapping_sub 1#usize) bb sl =
          storage.Map.get_flat_loop H E B P m2 key val slots hash slot
              (remaining.wrapping_sub 1#usize) bb sl := by
        apply ih _ _ _ _ rfl
        have sub := Leap.Refinement.Models.uscalar_wrapping_sub_val remaining 1#usize hpos
        change (UScalar.wrapping_sub remaining 1#usize).val < n
        rw [sub]
        change remaining.val - 1 < n
        change 1 ≤ remaining.val at hpos
        omega
      simp only [positive, ↓reduceIte]
      congr 1
      funext entry
      by_cases empty : entry = 0#u64
      · simp only [empty, ↓reduceIte, bind_ok]
      · simp only [empty, ↓reduceIte, lift, bind_ok]
        by_cases hit : UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32) = hash
        · simp only [hit, ↓reduceIte]
          generalize (do
            let id ← core.option.Option.expect (U32.checked_sub (UScalar.cast .U32 entry) 1#u32)
              (toStr "invalid flat slot")
            let (k, v) ← storage.Base.Insts.CoreOpsIndexIndexUsizeT.index P val.deref.entries
              (UScalar.cast .Usize id)
            let t ← B.borrow k
            let eq ← core.cmp.impls.PartialEqShared.eq E.partialEqInst t key
            if eq then .ok (.inr (some v)) else .ok (.inl ()) :
              Result (Unit ⊕ Option V)) = found
          simp only [Aeneas.Std.bind_assoc]
          congr 1
          funext out
          cases out with
          | inl _ =>
            simp only [bind_ok]
            exact step _
          | inr _ => rfl
        · simp only [hit, ↓reduceIte, bind_ok]
          exact step _
    · simp only [positive, ↓reduceIte]

/-- A flat map lookup reads only the map's flat table. -/
theorem get_flat_congr {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (H1 : core.hash.Hash Q) (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) (B : core.borrow.Borrow K Q)
    (P : storage.PageRecord (K × V)) {m m' : storage.Map K V} (hf : m'.flat = m.flat) (q : Q) :
    storage.Map.get_flat H E S H1 E1 S1 B P m' q = storage.Map.get_flat H E S H1 E1 S1 B P m q := by
  unfold storage.Map.get_flat
  rw [hf]
  cases m.flat with
  | none => simp only [core.option.Option.as_ref, bind_ok]
  | some flat =>
    cases hk : flat.lookup with
    | MappedDense _ => simp only [lift, alloc.sync.Arc.deref, bind_ok, core.option.Option.as_ref, hk]
    | MappedHash _ =>
      simp only [lift, alloc.sync.Arc.deref, bind_ok, core.option.Option.as_ref, hk]
      simp only [get_flat_loop_irrel H E1 B P q _ _ _ _ _ _ _ _ rfl m' m]

/-- A hit in the post-image tables, with a binding or a terminal removal. -/
def postImage (m : storage.Map K V) : LayerLook K V :=
  over (privLook (fmLook m.local.contents) (fun q => (fmLook m.removed.contents q).isSome))
    (sealedLook (layerReads m.layers.val))

theorem post_image_get {H : core.hash.Hash K} {E : core.cmp.Eq K} (he : EqSpec E)
    (S : storage.StableHash K) (P : storage.PageRecord (K × V)) (m : storage.Map K V) (q : K) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m q =
      match postImage m q with
      | some v => ok v
      | none => storage.Map.get_flat H E S H E S (core.borrow.Borrow.Blanket K) P m q := by
  unfold postImage storage.Map.get
  rw [over_privLook, hashMap_get_spec E H _ he, bind_ok, fmLook_eq_lookup, fmLook_eq_lookup]
  cases m.local.contents.lookup q with
  | some _ => rfl
  | none =>
    rw [map_is_local_only_spec, bind_ok]
    split
    · rename_i localOnly
      obtain ⟨image, layers⟩ := Bool.and_eq_true_iff.mp localOnly
      have hf := Option.isNone_iff_eq_none.mp image
      have hl := List.isEmpty_iff.mp layers
      simp only [hl, layerReads, List.map_nil, sealedLook_nil, noLayer, storage.Map.get_flat,
        hf, core.option.Option.as_ref, bind_ok]
      split <;> rfl
    · rw [hashMap_contains_key_spec E H _ he, bind_ok]
      split
      · rfl
      · unfold storage.Map.get_base
        rw [layer_lookup H E he, bind_ok]
        change (match sealedLook (layerReads m.layers.val) q with
          | none => _
          | some v => core.option.Option.as_ref v) = _
        cases sealedLook (layerReads m.layers.val) q <;> rfl

theorem post_image_congr {H : core.hash.Hash K} {E : core.cmp.Eq K} (he : EqSpec E)
    (S : storage.StableHash K) (P : storage.PageRecord (K × V)) {m m' : storage.Map K V}
    (image : m'.flat = m.flat) (tables : postImage m' = postImage m) (q : K) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m' q =
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m q := by
  rw [post_image_get he, post_image_get he, tables, get_flat_congr _ _ _ _ _ _ _ _ image]

theorem map_sealed_spec {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {CV : core.clone.Clone V} (he : EqSpec E)
    (hc : ∀ k, C.clone k = ok k) (hv : ∀ v, CV.clone v = ok v) {m out : storage.Map K V}
    (call : storage.Map.sealed H E S C CV m = ok out) :
    out.flat = m.flat ∧ postImage out = postImage m ∧ out.undo = m.undo ∧
      (m.undo = none → out.local.contents = FiniteMap.empty ∧ out.removed.contents = FiniteMap.empty ∧
        storage.Map.impl.len H E S m = ok out.len) := by
  unfold storage.Map.sealed at call
  cases hu : m.undo with
  | some undo =>
    simp only [hu, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
      map_clone_eq C CV hc hv] at call
    cases Result.ok_injective call
    exact ⟨rfl, rfl, hu, by simp⟩
  | none =>
    have flat : core.option.Option.Insts.CoreCloneClone.clone
        (core.clone.CloneArc (storage.FlatMap K V)) m.flat = ok m.flat := by
      cases m.flat <;> rfl
    simp only [hu, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      flat, bind_ok] at call
    obtain ⟨layers, sealed, call⟩ := bind_eq_ok call
    obtain ⟨loc, hl, call⟩ := bind_eq_ok call
    obtain ⟨rem, hr, call⟩ := bind_eq_ok call
    obtain ⟨n, length, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    cases Result.ok_injective hl
    cases Result.ok_injective hr
    refine ⟨rfl, ?_, rfl, fun _ => ⟨rfl, rfl, length⟩⟩
    exact (noLayer_over _).trans (seal_layers_spec he hc hv sealed)

end Layered.Check
