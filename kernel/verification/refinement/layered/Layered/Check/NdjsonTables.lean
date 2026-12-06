import Layered.Check.MapJournal

/-!
# NDJSON Index Maps (`parse.rs:15-136`)

The NDJSON reader maps the export's name, universe and expression indices to handles with an
`IndexMap`: a dense vector for the indices numbered in order and a hash map for the others.
`IndexMapOK P m` says every handle the map holds satisfies `P`. Looking an index up returns such a
handle, and inserting a handle satisfying `P` keeps the property.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Check

attribute [local instance] Classical.propDecidable

/-- Every handle held by the index map `m` satisfies `P`. -/
def IndexMapOK (P : U32 → Prop) (m : parse.IndexMap) : Prop :=
  (∀ v ∈ m.dense.val, P v) ∧ ∀ k v, fmLook m.sparse.contents k = some v → P v

theorem IndexMapOK.mono {P Q : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m)
    (hPQ : ∀ v, P v → Q v) : IndexMapOK Q m :=
  ⟨fun v hv => hPQ v (h.1 v hv), fun k v hk => hPQ v (h.2 k v hk)⟩

private theorem index_lawful : LawfulEq ingest.Index.Insts.CoreCmpEq := eqSpec_ingest_index

private theorem sparse_get {P : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m) (q : ingest.Index)
    {o : Option U32}
    (hg : std.collections.hash.map.HashMap.get ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket ingest.Index)
      ingest.Index.Insts.CoreHashHash ingest.Index.Insts.CoreCmpEq m.sparse q = ok o) :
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
    exact h.2 q w hf

private theorem dense_get {P : U32 → Prop} {m : parse.IndexMap} (h : IndexMapOK P m) {i : Usize} {v : U32}
    (hg : (m.dense.val[i.val]? : Option U32) = some v) : P v :=
  h.1 v (List.mem_of_getElem? hg)

/-- An index map looks an index up to a handle it holds. -/
theorem indexMap_get_ok {P : U32 → Prop} {m : parse.IndexMap} {i : ingest.Index} {v : U32}
    (h : IndexMapOK P m) (hg : parse.IndexMap.get m i = ok (some v)) : P v := by
  unfold parse.IndexMap.get at hg
  split at hg
  · obtain ⟨r, -, hg⟩ := bind_eq_ok hg
    cases r with
    | Ok n1 =>
      dsimp only at hg
      rw [slice_get_usize_spec, bind_ok] at hg
      split at hg
      · exact sparse_get h _ hg v rfl
      · exact dense_get h (by simpa [alloc.vec.Vec.deref] using Result.ok_injective hg)
    | Err _ => exact sparse_get h _ hg v rfl
  · exact sparse_get h _ hg v rfl

#print axioms indexMap_get_ok


/-- A dense index map lookup returns a handle the map holds. -/
theorem indexMap_next_ok {P : U32 → Prop} {m : parse.IndexMap} {n : U64} {v : U32}
    (h : IndexMapOK P m) (hg : parse.IndexMap.next m n = ok (some v)) : P v := by
  unfold parse.IndexMap.next at hg
  obtain ⟨r, -, hg⟩ := bind_eq_ok hg
  obtain ⟨o, -, hg⟩ := bind_eq_ok hg
  split at hg
  · rw [slice_get_usize_spec, bind_ok] at hg
    cases hx : (alloc.vec.Vec.deref m.dense).val[(‹Usize› : Usize).val]? with
    | none => rw [hx] at hg; simp [core.option.OptionShared0T.copied] at hg
    | some x =>
      rw [hx] at hg
      simp only [core.option.OptionShared0T.copied] at hg
      cases Result.ok_injective hg
      exact dense_get h (by simpa [alloc.vec.Vec.deref] using hx)
  · simp at hg

private theorem dense_set {P : U32 → Prop} {l : List U32} (hl : ∀ v ∈ l, P v) {x : U32} (hx : P x) (i : Nat) :
    ∀ v ∈ l.set i x, P v := fun v hv => (List.mem_or_eq_of_mem_set hv).elim (hl v) (fun e => e ▸ hx)

private theorem dense_push {P : U32 → Prop} {d d' : alloc.vec.Vec U32} (hl : ∀ v ∈ d.val, P v) {x : U32}
    (hx : P x) (h : alloc.vec.Vec.push d x = ok d') : ∀ v ∈ d'.val, P v := by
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
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher sp k x = ok (old, sp')) :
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
      ingest.Index.Insts.CoreHashHash ingest.Index.Insts.CoreCmpEq sp k = ok (old, sp')) :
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

private theorem leaf_inr {P : U32 → Prop} {m im : parse.IndexMap} {sm : parse.IndexMap × ingest.Index ⊕ parse.IndexMap}
    (e : Sum.inr im = sm) (him : IndexMapOK P im) :
    (∀ p, sm = .inl p → p.1 = m) ∧ (∀ im', sm = .inr im' → IndexMapOK P im') := by
  subst e
  exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact him)⟩

private theorem leaf_inl {P : U32 → Prop} {m : parse.IndexMap} {i : ingest.Index}
    {sm : parse.IndexMap × ingest.Index ⊕ parse.IndexMap} (e : Sum.inl (m, i) = sm) :
    (∀ p, sm = .inl p → p.1 = m) ∧ (∀ im', sm = .inr im' → IndexMapOK P im') := by
  subst e
  exact ⟨fun _ h => (by cases h; rfl), fun _ h => (by cases h)⟩

/-- Inserting a handle satisfying `P` keeps `IndexMapOK P`. -/
theorem indexMap_insert_ok {P : U32 → Prop} {m m' : parse.IndexMap} {i : ingest.Index} {x : U32}
    (h : IndexMapOK P m) (hx : P x) (hi : parse.IndexMap.insert m i x = ok m') : IndexMapOK P m' := by
  have hinl : ∀ (p : parse.IndexMap × ingest.Index), IndexMapOK P p.1 →
      (do
        let o ← core.option.Option.as_ref p.1.undo
        let undo_key ← core.option.Option.map
          parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex o p.2
        let (old, hm) ← std.collections.hash.map.HashMap.insert ingest.Index.Insts.CoreCmpEq
          ingest.Index.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher p.1.sparse
          p.2 x
        match undo_key with
        | none => ok { p.1 with sparse := hm }
        | some key =>
          let (o1, as_mut_back) ← core.option.Option.as_mut p.1.undo
          let (iu, unwrap_back) ← core.option.Option.unwrapMut0T0 o1
          let v ← alloc.vec.Vec.push iu.sparse (key, old)
          let o2 := unwrap_back { iu with sparse := v }
          let o3 := as_mut_back o2
          ok { p.1 with sparse := hm, undo := o3 } : Result parse.IndexMap) = ok m' → IndexMapOK P m' := by
    intro p hp hq
    obtain ⟨_, -, hq⟩ := bind_eq_ok hq
    obtain ⟨uk, -, hq⟩ := bind_eq_ok hq
    obtain ⟨⟨old, hm⟩, hins, hq⟩ := bind_eq_ok hq
    have hsp := sparse_insert hp.2 hx hins
    cases uk with
    | none => cases Result.ok_injective hq; exact ⟨hp.1, hsp⟩
    | some key =>
      obtain ⟨_, -, hq⟩ := bind_eq_ok hq
      obtain ⟨_, -, hq⟩ := bind_eq_ok hq
      obtain ⟨_, -, hq⟩ := bind_eq_ok hq
      cases Result.ok_injective hq
      exact ⟨hp.1, hsp⟩
  unfold parse.IndexMap.insert at hi
  obtain ⟨sm, hsm, hi⟩ := bind_eq_ok hi
  have hC : (∀ p, sm = .inl p → p.1 = m) ∧ (∀ im, sm = .inr im → IndexMapOK P im) := by
    have hset : ∀ {n1 : Usize} {back : U32 → alloc.vec.Vec U32} {y : U32},
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) m.dense n1 = ok (y, back) →
        ∀ v ∈ (back x).val, P v := fun hmut => by
      rw [index_mut_set hmut x]; exact dense_set h.1 hx _
    split at hsm
    · obtain ⟨r, -, hsm⟩ := bind_eq_ok hsm
      cases r with
      | Ok n1 =>
        dsimp only at hsm
        split at hsm
        · split at hsm
          · obtain ⟨⟨y, back⟩, hmut, hsm⟩ := bind_eq_ok hsm
            exact leaf_inr (Result.ok_injective hsm) ⟨hset hmut, h.2⟩
          · split at hsm
            · obtain ⟨_, -, hsm⟩ := bind_eq_ok hsm
              obtain ⟨_, -, hsm⟩ := bind_eq_ok hsm
              obtain ⟨⟨y, back⟩, hmut, hsm⟩ := bind_eq_ok hsm
              exact leaf_inr (Result.ok_injective hsm) ⟨hset hmut, h.2⟩
            · obtain ⟨⟨y, back⟩, hmut, hsm⟩ := bind_eq_ok hsm
              exact leaf_inr (Result.ok_injective hsm) ⟨hset hmut, h.2⟩
        · split at hsm
          · obtain ⟨pr, hrem, hsm⟩ := bind_eq_ok hsm
            have hsp := sparse_remove (old := pr.1) (sp' := pr.2) h.2 hrem
            split at hsm
            · obtain ⟨d, hd, hsm⟩ := bind_eq_ok hsm
              exact leaf_inr (Result.ok_injective hsm) ⟨dense_push h.1 hx hd, hsp⟩
            · change (if core.option.Option.is_some pr.1 = true then _ else _) = ok sm at hsm
              split at hsm
              · obtain ⟨_, -, hsm⟩ := bind_eq_ok hsm
                obtain ⟨d, hd, hsm⟩ := bind_eq_ok hsm
                exact leaf_inr (Result.ok_injective hsm) ⟨dense_push h.1 hx hd, hsp⟩
              · obtain ⟨d, hd, hsm⟩ := bind_eq_ok hsm
                exact leaf_inr (Result.ok_injective hsm) ⟨dense_push h.1 hx hd, hsp⟩
          · exact leaf_inl (Result.ok_injective hsm)
      | Err _ =>
        exact leaf_inl (Result.ok_injective hsm)
    · exact leaf_inl (Result.ok_injective hsm)
  cases sm with
  | inl p => exact hinl p (hC.1 p rfl ▸ h) hi
  | inr im =>
    cases Result.ok_injective hi
    exact hC.2 _ rfl

#print axioms indexMap_insert_ok


/-- Pushing a handle satisfying `P` onto the dense part keeps `IndexMapOK P`. -/
theorem indexMap_push_ok {P : U32 → Prop} {m : parse.IndexMap} {x : U32} {d : alloc.vec.Vec U32}
    (h : IndexMapOK P m) (hx : P x) (hp : alloc.vec.Vec.push m.dense x = ok d) :
    IndexMapOK P { m with dense := d } :=
  ⟨dense_push h.1 hx hp, h.2⟩

#print axioms indexMap_push_ok

end Layered.Check
