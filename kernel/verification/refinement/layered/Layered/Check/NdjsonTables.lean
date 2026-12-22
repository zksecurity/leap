import Layered.Check.MapJournal

/-!
# NDJSON Index Maps (`parse.rs:15-136`)

The NDJSON reader maps the export's name, universe and expression indices to handles with an
`IndexMap`: a dense vector for the indices numbered in order and a hash map for the others.
`IndexMapOK P m` says every handle the map holds satisfies `P`, including the handle `cast i` that an index `i`
below the identity prefix stands for. Looking an index up returns such a handle, and inserting a handle satisfying
`P` keeps the property.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Check

attribute [local instance] Classical.propDecidable

/-- Every handle held by the index map `m` satisfies `P`: those in its dense and sparse parts, and the handle
`UScalar.cast .U32 i` that `get` and `next` return for an index `i` below the identity prefix. -/
def IndexMapOK (P : U32 → Prop) (m : parse.IndexMap) : Prop :=
  (∀ v ∈ m.dense.val, P v) ∧ (∀ k v, fmLook m.sparse.contents k = some v → P v) ∧
    ∀ i : Usize, i < m.identity → P (UScalar.cast .U32 i)

theorem IndexMapOK.mono {P Q : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m)
    (hPQ : ∀ v, P v → Q v) : IndexMapOK Q m :=
  ⟨fun v hv => hPQ v (h.1 v hv), fun k v hk => hPQ v (h.2.1 k v hk), fun i hi => hPQ _ (h.2.2 i hi)⟩

private theorem index_lawful : LawfulEq ingest.Index.Insts.CoreCmpEq := eqSpec_ingest_index

private theorem sparse_get {P : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m) (q : ingest.Index)
    {o : Option U32}
    (hg : std.collections.hash.map.HashMap.get ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket ingest.Index)
      ingest.Index.Insts.CoreHashHash ingest.Index.Insts.CoreCmpEq m.sparse q = Result.ok o) :
    ∀ v, o = some v → P v := by
  rw [hashmap_get (f := id) _ _ _ (fun _ => rfl) _ index_lawful] at hg
  cases Result.ok_injective hg
  intro v hv
  have := find_eq_fmLook m.sparse.contents q
  simp only [id] at hv
  rw [this] at hv
  cases hf : fmLook m.sparse.contents q with
  | none => rw [hf] at hv; cases hv
  | some w =>
    rw [hf] at hv
    cases hv
    exact h.2.1 q w hf

private theorem dense_get {P : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m) {i : Usize} {v : U32}
    (hg : (m.dense.val[i.val]? : Option U32) = some v) : P v :=
  h.1 v (List.mem_of_getElem? hg)







private theorem dense_set {P : U32 → Prop} {l : List U32} (hl : ∀ v ∈ l, P v) {x : U32} (hx : P x) (i : Nat) :
    ∀ v ∈ l.set i x, P v := fun v hv => (List.mem_or_eq_of_mem_set hv).elim (hl v) (fun e => e ▸ hx)

private theorem dense_push {P : U32 → Prop} {d d' : alloc.vec.Vec U32} (hl : ∀ v ∈ d.val, P v) {x : U32}
    (hx : P x) (h : alloc.vec.Vec.push d x = Result.ok d') : ∀ v ∈ d'.val, P v := by
  rw [vec_push_val h]
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hl v hv
  · simp only [List.mem_singleton] at hv; exact hv ▸ hx

private theorem sparse_insert {P : U32 → Prop}
    {sp sp' : std.collections.hash.map.HashMap ingest.Index U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hs : ∀ k v, fmLook sp.contents k = some v → P v) {k : ingest.Index} {x : U32} (hx : P x)
    {old : Option U32}
    (h : std.collections.hash.map.HashMap.insert ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher sp k x = Result.ok (old, sp')) :
    ∀ k v, fmLook sp'.contents k = some v → P v := by
  rw [(hm_insert _ _ _ index_lawful h).1]
  intro q v hq
  by_cases e : q = k
  · subst e; simp only [Function.update_self, Option.some.injEq] at hq; exact hq ▸ hx
  · rw [Function.update_of_ne e] at hq; exact hs q v hq

private theorem sparse_remove {P : U32 → Prop}
    {sp sp' : std.collections.hash.map.HashMap ingest.Index U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hs : ∀ k v, fmLook sp.contents k = some v → P v) {k : ingest.Index} {old : Option U32}
    (h : std.collections.hash.map.HashMap.remove ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket ingest.Index)
      ingest.Index.Insts.CoreHashHash ingest.Index.Insts.CoreCmpEq sp k = Result.ok (old, sp')) :
    ∀ k v, fmLook sp'.contents k = some v → P v := by
  rw [(hm_remove _ _ _ index_lawful h).1]
  intro q v hq
  by_cases e : q = k
  · subst e; simp at hq
  · rw [Function.update_of_ne e] at hq; exact hs q v hq

private theorem index_mut_set {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

private theorem cast_usize_u32 {v : U32} {j : Usize} (h : UScalar.cast .Usize v = j) : UScalar.cast .U32 j = v := by
  subst h
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq]
  have := v.hBounds
  simp [UScalarTy.numBits] at *

private theorem materialize_loop_ok {P : U32 → Prop} {im : parse.IndexMap}
    (hid : ∀ i : Usize, i < im.identity → P (UScalar.cast .U32 i)) :
    ∀ (dense : alloc.vec.Vec U32) (i : Usize) (out : alloc.vec.Vec U32), (∀ v ∈ dense.val, P v) →
      parse.IndexMap.materialize_identity_loop im dense i = Result.ok out → ∀ v ∈ out.val, P v := by
  partial_induct parse.IndexMap.materialize_identity_loop
  intro loop ih dense i out hd h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ (dense_push hd (hid i hlt) hd1) h
  · cases Result.ok_injective h
    exact hd

private theorem materialize_ok {P : U32 → Prop} {m m' : parse.IndexMap} (h : IndexMapOK P m)
    (hm : parse.IndexMap.materialize_identity m = Result.ok m') : IndexMapOK P m' := by
  unfold parse.IndexMap.materialize_identity at hm
  split at hm
  · cases Result.ok_injective hm
    exact h
  · obtain ⟨i1, -, hm⟩ := bind_eq_ok hm
    obtain ⟨d1, hd1, hm⟩ := bind_eq_ok hm
    obtain ⟨d2, hd2, hm⟩ := bind_eq_ok hm
    cases Result.ok_injective hm
    have hl := materialize_loop_ok h.2.2 _ _ _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) hd1
    refine ⟨fun v hv => ?_, h.2.1, fun i hi => ?_⟩
    · rw [vec_extend_from_slice_val (fun _ => rfl) hd2] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hl v hv
      · exact h.1 v (by simpa [alloc.vec.Vec.deref] using hv)
    · exact absurd hi (by simp [UScalar.lt_equiv])

private theorem push_fresh_ok {P : U32 → Prop} {m m' : parse.IndexMap} {x : U32} (h : IndexMapOK P m) (hx : P x)
    (hp : parse.IndexMap.push_fresh m x = Result.ok m') : IndexMapOK P m' := by
  unfold parse.IndexMap.push_fresh at hp
  obtain ⟨b, -, hp⟩ := bind_eq_ok hp
  split at hp
  · obtain ⟨j, hj, hp⟩ := bind_eq_ok hp
    simp only [lift] at hj
    cases Result.ok_injective hj
    split at hp
    · rename_i heq
      obtain ⟨i1, hi1, hp⟩ := bind_eq_ok hp
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      cases Result.ok_injective hp
      refine ⟨h.1, h.2.1, fun i hi => ?_⟩
      have hle : (m.identity.wrapping_add 1#usize).val ≤ m.identity.val + 1 := by
        simp only [Usize.wrapping_add_val_eq]
        exact le_trans (Nat.mod_le _ _) (by simp)
      have hi' : i.val < (m.identity.wrapping_add 1#usize).val := hi
      by_cases e : i.val < m.identity.val
      · exact h.2.2 i e
      · have hval : i.val = m.identity.val := by omega
        have : i = UScalar.cast .Usize x := UScalar.eq_of_val_eq (by rw [hval, heq])
        rw [this, cast_usize_u32 rfl]
        exact hx
    · obtain ⟨d, hd, hp⟩ := bind_eq_ok hp
      cases Result.ok_injective hp
      exact ⟨dense_push h.1 hx hd, h.2.1, h.2.2⟩
  · obtain ⟨d, hd, hp⟩ := bind_eq_ok hp
    cases Result.ok_injective hp
    exact ⟨dense_push h.1 hx hd, h.2.1, h.2.2⟩

/-- Inserting a handle satisfying `P` keeps `IndexMapOK P`. -/
theorem indexMap_insert_ok {P : U32 → Prop} {m m' : parse.IndexMap} {i : ingest.Index} {x : U32}
    (h : IndexMapOK P m) (hx : P x) (hi : parse.IndexMap.insert m i x = Result.ok m') : IndexMapOK P m' := by
  unfold parse.IndexMap.insert at hi
  obtain ⟨sm, hs, hi⟩ := bind_eq_ok hi
  have hS : ∀ im, sm = .inr im → IndexMapOK P im := by
    intro im e
    subst e
    split at hs
    · obtain ⟨r, -, hs⟩ := bind_eq_ok hs
      split at hs
      · obtain ⟨len, -, hs⟩ := bind_eq_ok hs
        split at hs
        · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          have hS1 : ∀ m1, s1 = .inl m1 → IndexMapOK P m1 := by
            intro m1 e
            subst e
            split at hs1
            · obtain ⟨j, -, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · cases Result.ok_injective hs1
              · obtain ⟨m2, hm2, hs1⟩ := bind_eq_ok hs1
                cases Result.ok_injective hs1
                exact materialize_ok h hm2
            · cases Result.ok_injective hs1
              exact h
          have hS2 : ∀ m1, s1 = .inr m1 → IndexMapOK P m1 := by
            intro m1 e
            subst e
            split at hs1
            · obtain ⟨j, -, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · cases Result.ok_injective hs1
                exact h
              · obtain ⟨m2, -, hs1⟩ := bind_eq_ok hs1
                cases Result.ok_injective hs1
            · cases Result.ok_injective hs1
          split at hs
          · rename_i m1
            have h1 := hS1 m1 rfl
            obtain ⟨off, -, hs⟩ := bind_eq_ok hs
            split at hs
            · obtain ⟨⟨_, back⟩, hb, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              exact ⟨by rw [index_mut_set hb]; exact dense_set h1.1 hx _, h1.2.1, h1.2.2⟩
            · split at hs
              · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
                obtain ⟨_, -, hs⟩ := bind_eq_ok hs
                obtain ⟨⟨_, back⟩, hb, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                exact ⟨by rw [index_mut_set hb]; exact dense_set h1.1 hx _, h1.2.1, h1.2.2⟩
              · obtain ⟨⟨_, back⟩, hb, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                exact ⟨by rw [index_mut_set hb]; exact dense_set h1.1 hx _, h1.2.1, h1.2.2⟩
          · cases Result.ok_injective hs
            exact hS2 _ rfl
        · split at hs
          · split at hs <;> [skip; cases Result.ok_injective hs]
            obtain ⟨⟨old, hm⟩, hrm, hs⟩ := bind_eq_ok hs
            have hsp := sparse_remove h.2.1 hrm
            have h' : IndexMapOK P { m with sparse := hm } := ⟨h.1, hsp, h.2.2⟩
            simp only [Aeneas.Std.uncurry_apply_pair] at hs
            split at hs
            · obtain ⟨m2, hm2, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              exact push_fresh_ok h' hx hm2
            · split at hs
              · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
                obtain ⟨m2, hm2, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                refine push_fresh_ok ?_ hx hm2
                exact ⟨h.1, hsp, h.2.2⟩
              · obtain ⟨m2, hm2, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                exact push_fresh_ok h' hx hm2
          · cases Result.ok_injective hs
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  split at hi
  · obtain ⟨o, -, hi⟩ := bind_eq_ok hi
    obtain ⟨key, -, hi⟩ := bind_eq_ok hi
    obtain ⟨⟨old, hm⟩, hins, hi⟩ := bind_eq_ok hi
    have hsp := sparse_insert h.2.1 hx hins
    split at hi
    · cases Result.ok_injective hi
      exact ⟨h.1, hsp, h.2.2⟩
    · obtain ⟨_, -, hi⟩ := bind_eq_ok hi
      obtain ⟨_, -, hi⟩ := bind_eq_ok hi
      obtain ⟨_, -, hi⟩ := bind_eq_ok hi
      cases Result.ok_injective hi
      exact ⟨h.1, hsp, h.2.2⟩
  · cases Result.ok_injective hi
    exact hS _ rfl




end Layered.Check
