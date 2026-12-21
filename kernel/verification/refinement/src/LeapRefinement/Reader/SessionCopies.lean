module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle

/-!
# Nested-Checkpoint Frame Algebra and `SessionCopiesValuesBounded` Supplier

Proves a generic `{K, V}` nested-checkpoint undo-frame invariant for `Kernel.storage.Map`,
instantiates it for `ModuleViews.copies` and `ModuleViews.copy_of`, and supplies
`SessionCopiesValuesBounded` across `ModuleViews.register`, view transitions, and nested
transaction checkpoints, commits, and rollbacks.

1. **Generic `{K, V}` `storage.Map` frame algebra**:
   - `LawfulEqK` and `CloneIdK` key contracts (discharged for `Std.U32` and `Kernel.env.NameKey`).
   - Entry-lookup equivalence via `FiniteMap.unique` and local-entry extraction from `Map.get` and
     `Map.index` when `m.flat = none`.
   - `SessionMapPredBounded` (live entries) and `SessionMapPredFrames` (outermost-to-innermost
     saved bounds for every open checkpoint frame), with one generic theorem per map operation:
     `default`, `insert`, `begin`, `commit`, and `rollback`.
   - `session_map_pred_frames_to_rollback_bounded`: projects `V = Std.U32` frames ending in
     `b_top` to `SessionMapRollbackBounded m b_top` (reusable for `env.name_intern`).
2. **Session views copies invariant (`SessionViewsCopiesInv`)**:
   - Initialization across `parse.Input.new` and `parse.Input.new_root`.
   - Three-map monotonicity (`session_views_copies_inv_mono`) and whole-`views` frame helpers for
     `begin_read` and `flush`.
   - `ModuleViews.register` preservation with explicit no-write projection equalities.
3. **View and transaction suppliers**:
   - `ModuleViews.clear_view`, `ModuleViews.select_all`, `Input.restore_partial_definitions`,
     `Input.enter_module_view`, and `Input.enter_root_view`.
   - `Input.checkpoint_after_flush`, `Input.checkpoint`, `Input.commit_checkpoint`,
     `ModuleViews.rollback`, and `Input.rollback` (replacing only `hcop` by
     `SessionViewsCopiesInv`, while preserving all other lifecycle premises and outputs and
     explicitly exposing error arms).
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Predicates and Key Contracts -/

/-- A Rust `Eq` dictionary on `K` agrees with Lean equality. -/
def LawfulEqK {K : Type _} (E : core.cmp.Eq K) : Prop :=
  ∀ a b : K, E.partialEqInst.eq a b = .ok (@decide (a = b) (Classical.propDecidable _))

/-- A Rust `Clone` dictionary on `K` returns the same key on normal return. -/
def CloneIdK {K : Type _} (C : core.clone.Clone K) : Prop :=
  ∀ k k' : K, C.clone k = .ok k' → k' = k

/-- Generic live-entry value predicate for an unflattened `storage.Map K V`. -/
def SessionMapPredBounded {K V : Type _} (P : V → Nat → Prop)
    (m : Kernel.storage.Map K V) (bound : Nat) : Prop :=
  m.flat = none ∧
  ∀ p ∈ m.local.contents.entries, P p.2 bound

/-- Outermost-to-innermost nested-checkpoint undo-frame predicate for an unflattened
`storage.Map K V`. Each entry `bounds[i]` bounds every value reachable after replaying the undo
suffix starting at `cuts[i]` onto `m.local.contents.lookup`. -/
def SessionMapPredFrames {K V : Type _} (P : V → Nat → Prop)
    (m : Kernel.storage.Map K V) (bounds : List Nat) : Prop :=
  m.flat = none ∧
  match m.undo with
  | none => bounds = []
  | some undo =>
    let cuts : List Nat := 0 :: undo.checkpoints.val.map (fun p => p.2.val)
    bounds.length = cuts.length ∧
    List.Pairwise (· ≤ ·) (cuts ++ [undo.entries.val.length]) ∧
    ∀ (i : Nat) (hb : i < bounds.length) (hc : i < cuts.length),
      ∀ k v,
        sessionReplayMap (undo.entries.val.drop (cuts[i]'hc)) m.local.contents.lookup k = some v →
        P v (bounds[i]'hb)

/-- Every handle in a `copies` vector lies strictly below `bound`. -/
def SessionCopiesVecBounded (v : alloc.vec.Vec Std.U32) (bound : Nat) : Prop :=
  ∀ c ∈ v.val, c.val < bound

/-- Live-entry bound on `ModuleViews.copies`. -/
def SessionCopiesEntriesBounded
    (copies : Kernel.storage.Map Std.U32 (alloc.vec.Vec Std.U32)) (bound : Nat) : Prop :=
  SessionMapPredBounded SessionCopiesVecBounded copies bound

/-- Nested-checkpoint undo-frame bound on `ModuleViews.copies`. -/
def SessionCopiesFrames
    (copies : Kernel.storage.Map Std.U32 (alloc.vec.Vec Std.U32)) (bounds : List Nat) : Prop :=
  SessionMapPredFrames SessionCopiesVecBounded copies bounds

/-- Nested-checkpoint undo-frame bound on `ModuleViews.copy_of`. -/
def SessionCopyOfFrames
    (copy_of : Kernel.storage.Map Std.U32 Std.U32) (bounds : List Nat) : Prop :=
  SessionMapPredFrames (fun d b => d.val < b) copy_of bounds

/-- Whole-input views copies invariant carrying live bounds at `sessionArenaLen self.env.names`
and outermost-to-innermost saved checkpoint frames `bounds` on `copies` and `copy_of`. -/
def SessionViewsCopiesInv (self : Kernel.parse.Input) (bounds : List Nat) : Prop :=
  let n := sessionArenaLen self.env.names
  SessionCopiesEntriesBounded self.views.copies n ∧
  SessionCopiesFrames self.views.copies bounds ∧
  SessionMapValuesBounded self.views.copy_of n ∧
  SessionCopyOfFrames self.views.copy_of bounds ∧
  SessionMapValuesBounded self.views.minted n

/-! ## Section 2: Key Instances and Low-Level Map Bridges -/

/-- `core.cmp.EqU32` agrees with Lean equality on `Std.U32`. -/
theorem lawfulEq_u32 : LawfulEqK core.cmp.EqU32 := by
  intro a b
  simp [core.cmp.impls.PartialEqU32.eq]

/-- `core.clone.CloneU32` is the identity on normal return. -/
theorem cloneId_u32 : CloneIdK core.clone.CloneU32 := by
  intro k k' h
  exact (Result.ok_injective h).symm

/-- `Kernel.env.NameKey.Insts.CoreCmpEq` agrees with Lean equality on `Kernel.env.NameKey`. -/
theorem lawfulEq_nameKey : LawfulEqK Kernel.env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [Kernel.env.NameKey.Insts.CoreCmpPartialEqNameKey.eq,
      Kernel.env.NameKey.read_discriminant, lift, alloc.sync.Arc.eq,
      core.cmp.impls.PartialEqU32.eq, Str.Insts.CoreCmpPartialEqStr.eq,
      num_bigint.biguint.BigUint.ext_iff] <;>
    split_ifs <;> simp_all

/-- `Kernel.env.NameKey.Insts.CoreCloneClone` is the identity on normal return. -/
theorem cloneId_nameKey : CloneIdK Kernel.env.NameKey.Insts.CoreCloneClone := by
  intro k k' h
  cases k with
  | Root =>
    simp only [Kernel.env.NameKey.Insts.CoreCloneClone.clone] at h
    exact (Result.ok_injective h).symm
  | Str a s =>
    simp only [Kernel.env.NameKey.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone, alloc.sync.Arc.clone, lift, Std.bind_ok] at h
    exact (Result.ok_injective h).symm
  | Num a n =>
    simp only [Kernel.env.NameKey.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone,
      num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone, lift, Std.bind_ok] at h
    exact (Result.ok_injective h).symm

private theorem finiteMap_mem_iff_lookup_sc {K V : Type _} (m : KernelModel.FiniteMap K V)
    (k : K) (v : V) :
    (k, v) ∈ m.entries ↔ m.lookup k = some v := by
  have go : ∀ (l : List (K × V)), (l.map Prod.fst).Nodup →
      ((k, v) ∈ l ↔
        (l.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))).map Prod.snd = some v) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd'⟩
      simp only [List.find?_cons]
      by_cases hp : p.1 = k
      · simp only [hp, decide_true, Option.map_some, Option.some.injEq, List.mem_cons]
        constructor
        · intro hmem
          rcases hmem with hEq | hIn
          · cases hEq; rfl
          · exfalso
            apply hnot
            exact List.mem_map.mpr ⟨(k, v), hIn, hp.symm⟩
        · intro hv
          left
          cases p; dsimp only at hp hv; subst hp; subst hv; rfl
      · simp only [hp, decide_false, List.mem_cons]
        constructor
        · intro hmem
          rcases hmem with hEq | hIn
          · exfalso; exact hp (congrArg Prod.fst hEq).symm
          · exact (ih hnd').mp hIn
        · intro hfind
          exact Or.inr ((ih hnd').mpr hfind)
  exact go m.entries m.unique

private theorem finiteMap_search_lawful_sc {K V : Type} {E : core.cmp.Eq K}
    (hE : LawfulEqK E) (q : K) :
    ∀ (l : List (K × V)),
      KernelModel.FiniteMap.search ⟨fun k => Result.ok k⟩ E q l =
        .ok (l.find? (fun p => @decide (p.1 = q) (Classical.propDecidable _)))
  | [] => rfl
  | p :: ps => by
    unfold KernelModel.FiniteMap.search
    simp only [Std.bind_ok, hE p.1 q, List.find?_cons]
    by_cases hp : p.1 = q
    · simp [hp]
    · simp [hp, finiteMap_search_lawful_sc hE q ps]

private theorem hashmap_get_lookup_sc {K V S A Hs : Type}
    {E : core.cmp.Eq K} {H : core.hash.Hash K} {B : core.hash.BuildHasher S Hs}
    (hE : LawfulEqK E)
    {m : std.collections.hash.map.HashMap K V S A} {k : K} {o : Option V}
    (h : std.collections.hash.map.HashMap.get E H B (core.borrow.Borrow.Blanket K) H E m k = .ok o) :
    o = m.contents.lookup k := by
  unfold std.collections.hash.map.HashMap.get at h
  have hs : KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket K) E k m.contents.entries =
      .ok (m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))) :=
    finiteMap_search_lawful_sc hE k m.contents.entries
  rw [hs, Std.bind_ok] at h
  exact (Result.ok_injective h).symm

private theorem hashmap_insert_lookup_sc {K V S A Hs : Type}
    {E : core.cmp.Eq K} {H : core.hash.Hash K} {B : core.hash.BuildHasher S Hs}
    (hE : LawfulEqK E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert E H B m k v = .ok (old, m')) :
    old = m.contents.lookup k ∧
    m'.contents.lookup =
      letI := Classical.decEq K
      Function.update m.contents.lookup k (some v) := by
  unfold std.collections.hash.map.HashMap.insert at h
  have hs := finiteMap_search_lawful_sc hE k m.contents.entries
  rw [hs, Std.bind_ok] at h
  rcases bind_eq_ok h with ⟨m1, hwc, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  unfold KernelModel.withContents at hwc
  split_ifs at hwc
  · cases Result.ok_injective hwc
    refine ⟨rfl, ?_⟩
    funext q
    dsimp only
    split
    · let _ := Classical.decEq K
      by_cases hq : q = k
      · subst hq; rw [Function.update_self]; exact KernelModel.FiniteMap.lookup_put_same m.contents q v
      · rw [Function.update_of_ne hq]; exact KernelModel.FiniteMap.lookup_put_other m.contents k q v hq
    · rename_i p hf
      have hp : p.1 = k := by have := List.find?_some hf; simpa using this
      rw [hp]
      let _ := Classical.decEq K
      by_cases hq : q = k
      · subst hq; rw [Function.update_self]; exact KernelModel.FiniteMap.lookup_put_same m.contents q v
      · rw [Function.update_of_ne hq]; exact KernelModel.FiniteMap.lookup_put_other m.contents k q v hq
  · simp at hwc

private theorem hashmap_remove_lookup_sc {K V S A Hs : Type}
    {E : core.cmp.Eq K} {H : core.hash.Hash K} {B : core.hash.BuildHasher S Hs}
    (hE : LawfulEqK E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {old : Option V}
    (h : std.collections.hash.map.HashMap.remove E H B (core.borrow.Borrow.Blanket K) H E m k =
      .ok (old, m')) :
    old = m.contents.lookup k ∧
    m'.contents.lookup =
      letI := Classical.decEq K
      Function.update m.contents.lookup k none := by
  unfold std.collections.hash.map.HashMap.remove at h
  have hs : KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket K) E k m.contents.entries =
      .ok (m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))) :=
    finiteMap_search_lawful_sc hE k m.contents.entries
  rw [hs, Std.bind_ok] at h
  cases hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) with
  | none =>
    simp only [hf] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    refine ⟨by simp [KernelModel.FiniteMap.lookup, hf], ?_⟩
    funext q
    let _ := Classical.decEq K
    by_cases hq : q = k
    · subst hq; simp [KernelModel.FiniteMap.lookup, hf]
    · simp [hq]
  | some p =>
    simp only [hf] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hp : p.1 = k := by have := List.find?_some hf; simpa using this
    subst hp
    refine ⟨by simp [KernelModel.FiniteMap.lookup, hf], ?_⟩
    funext q
    let _ := Classical.decEq K
    by_cases hq : q = p.1
    · subst hq; simp [KernelModel.FiniteMap.lookup_erase_same]
    · simp only [Function.update_of_ne hq, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.erase]
      congr 1
      rw [List.find?_filter]
      congr 1
      funext x
      by_cases hx : x.1 = q
      · simp [hx, hq]
      · simp [hx]

/-- When `m.flat = none` and `E` is lawful, a `some v` hit from `storage.Map.get` (at `Q = K`
with `Borrow.Blanket K`) comes from an entry `(k, v) ∈ m.local.contents.entries`. -/
theorem storage_map_get_flat_none_mem {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {PR : Kernel.storage.PageRecord (K × V)}
    (hE : LawfulEqK E)
    {m : Kernel.storage.Map K V} {k : K} {v : V}
    (hflat : m.flat = none)
    (h : Kernel.storage.Map.get H E SH H E SH (core.borrow.Borrow.Blanket K) PR m k = .ok (some v)) :
    (k, v) ∈ m.local.contents.entries := by
  unfold Kernel.storage.Map.get at h
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  have hlook := hashmap_get_lookup_sc hE ho
  cases o with
  | none =>
    simp only [hflat, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
    cases Result.ok_injective h
  | some v0 =>
    have hEq := Result.ok_injective h
    cases Option.some.inj hEq
    exact (finiteMap_mem_iff_lookup_sc m.local.contents k v).mpr hlook.symm

/-- When `m.flat = none` and `E` is lawful, a normal return from `storage.Map.index` (at `Q = K`
with `Borrow.Blanket K`) comes from an entry `(k, v) ∈ m.local.contents.entries`. -/
theorem storage_map_index_flat_none_mem {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {PR : Kernel.storage.PageRecord (K × V)}
    (hE : LawfulEqK E)
    {m : Kernel.storage.Map K V} {k : K} {v : V}
    (hflat : m.flat = none)
    (h : Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
      H E SH H E SH (core.borrow.Borrow.Blanket K) PR m k = .ok v) :
    (k, v) ∈ m.local.contents.entries := by
  unfold Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at h
  rcases bind_eq_ok h with ⟨o, hget, hexp⟩
  cases o with
  | none =>
    simp [core.option.Option.expect] at hexp
  | some v0 =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    exact storage_map_get_flat_none_mem hE hflat hget

/-- Entry-level copy vector bounds discharge `SessionCopiesValuesBounded`. -/
theorem session_copies_entries_bounded_to_values_bounded
    {copies : Kernel.storage.Map Std.U32 (alloc.vec.Vec Std.U32)} {bound : Nat}
    (hb : SessionCopiesEntriesBounded copies bound) :
    SessionCopiesValuesBounded copies bound := by
  intro k vec hidx c hc
  have hmem := storage_map_index_flat_none_mem lawfulEq_u32 hb.1 hidx
  exact hb.2 (k, vec) hmem c hc

/-- Monotonicity of `SessionMapPredBounded` in the bound argument. -/
theorem session_map_pred_bounded_mono {K V : Type _} {P : V → Nat → Prop}
    (hmono : ∀ v a b, a ≤ b → P v a → P v b)
    {m : Kernel.storage.Map K V} {a b : Nat}
    (hb : SessionMapPredBounded P m a) (hle : a ≤ b) :
    SessionMapPredBounded P m b :=
  ⟨hb.1, fun p hp => hmono p.2 a b hle (hb.2 p hp)⟩

private theorem pairwise_le_getElem_of_le {l : List Nat}
    (hpw : List.Pairwise (· ≤ ·) l) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i]'hi ≤ l[j]'hj := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt

/-- Projection from `V = Std.U32` nested frames ending in `b_top` to
`SessionMapRollbackBounded m b_top` (for any key type `K`, including `Kernel.env.NameKey`). -/
theorem session_map_pred_frames_to_rollback_bounded {K : Type _}
    {m : Kernel.storage.Map K Std.U32} {bs : List Nat} {b_top : Nat}
    (hf : SessionMapPredFrames (fun d b => d.val < b) m (bs ++ [b_top])) :
    SessionMapRollbackBounded m b_top := by
  rcases hf with ⟨hflat, hmatch⟩
  refine ⟨hflat, ?_⟩
  intro undo hundo
  rw [hundo] at hmatch
  dsimp only at hmatch
  rcases hmatch with ⟨hlen, hpw, hframes⟩
  set cuts : List Nat := 0 :: undo.checkpoints.val.map (fun p => p.2.val)
  have hlenEq : bs.length + 1 = cuts.length := by
    simpa [List.length_append] using hlen
  have hcutsLen : cuts.length = undo.checkpoints.val.length + 1 := by
    simp [cuts]
  have hbsLen : bs.length = undo.checkpoints.val.length := by omega
  have hi_b : bs.length < (bs ++ [b_top]).length := by simp
  have hi_c : bs.length < cuts.length := by omega
  have hcutLast :
      ((undo.checkpoints.val.getLast?).getD (undo.len, 0#usize)).2.val = cuts[bs.length]'hi_c := by
    cases hcp : undo.checkpoints.val with
    | nil =>
      have hbs0 : bs.length = 0 := by rw [hbsLen, hcp]; rfl
      simp [cuts, hcp, hbs0]
    | cons x xs =>
      have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
      rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
      have hlen_xs : (x :: xs).length = bs.length := by rw [hbsLen, hcp]
      have hpos : 0 < bs.length := by simp only [List.length_cons] at hlen_xs; omega
      have hsub : bs.length - 1 < (x :: xs).length := by
        simp only [List.length_cons] at hlen_xs ⊢; omega
      have hgetLast : (x :: xs).getLast hne = (x :: xs)[bs.length - 1]'hsub := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hsubMap : bs.length - 1 < ((x :: xs).map (fun p => p.2.val)).length := by
        simpa [List.length_map] using hsub
      have hcutsIdx : cuts[bs.length]'hi_c =
          ((x :: xs).map (fun p => p.2.val))[bs.length - 1]'hsubMap := by
        have hstep : ∀ (k : Nat) (hk : k + 1 < cuts.length)
            (hk' : k < ((x :: xs).map (fun p => p.2.val)).length),
            cuts[k + 1]'hk = ((x :: xs).map (fun p => p.2.val))[k]'hk' := by
          intro k hk hk'; simp [cuts, hcp]
        have h1 : (bs.length - 1) + 1 < cuts.length := by omega
        have hEqIdx : cuts[bs.length]'hi_c = cuts[(bs.length - 1) + 1]'h1 := by
          congr 1; omega
        rw [hEqIdx, hstep (bs.length - 1) h1 hsubMap]
      rw [hcutsIdx, List.getElem_map, hgetLast]
  have hstartLe :
      ((undo.checkpoints.val.getLast?).getD (undo.len, 0#usize)).2.val ≤
        undo.entries.val.length := by
    rw [hcutLast]
    have h1 : bs.length < (cuts ++ [undo.entries.val.length]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have h2 : cuts.length < (cuts ++ [undo.entries.val.length]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hle := pairwise_le_getElem_of_le hpw h1 h2 (by omega)
    have hlhs : (cuts ++ [undo.entries.val.length])[bs.length]'h1 = cuts[bs.length]'hi_c :=
      List.getElem_append_left hi_c
    have hrhs : (cuts ++ [undo.entries.val.length])[cuts.length]'h2 = undo.entries.val.length := by
      rw [List.getElem_append_right (le_refl _)]
      simp
    rwa [hlhs, hrhs] at hle
  refine ⟨hstartLe, ?_⟩
  intro k v hv
  rw [hcutLast] at hv
  have hres := hframes bs.length hi_b hi_c k v hv
  have hbTop : (bs ++ [b_top])[bs.length]'hi_b = b_top := by
    rw [List.getElem_append_right (le_refl _)]
    simp
  rwa [hbTop] at hres

/-! ## Section 3: Generic `{K, V}` `storage.Map` Frame Algebra -/

private theorem sessionReplayMap_append_sc {K V : Type _}
    (l1 l2 : List (K × Option V × Bool)) (f : K → Option V) :
    sessionReplayMap (l1 ++ l2) f = sessionReplayMap l1 (sessionReplayMap l2 f) := by
  unfold sessionReplayMap
  exact List.foldr_append

private theorem vec_pop_getLast_sc {T : Type _} {v v' : alloc.vec.Vec T} {o : Option T}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (o, v')) :
    o = v.val.getLast? ∧ v'.val = v.val.dropLast := by
  simp only [alloc.vec.Vec.pop] at h
  cases hl : v.val.getLast? with
  | none =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩
  | some x =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩

private theorem vec_push_val_sc {T : Type _} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split_ifs at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem vec_len_val_sc {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

private theorem option_as_mut_sc {T : Type _} {o o1 : Option T}
    {back : Option T → Option T}
    (h : core.option.Option.as_mut o = .ok (o1, back)) :
    o1 = o ∧ ∀ x y, o = some x → back (some y) = some y := by
  unfold core.option.Option.as_mut at h
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ hnone => by cases hnone⟩
  | some x =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem option_unwrap_mut_sc {T : Type _} {o : Option T} {x : T}
    {back : T → Option T}
    (h : core.option.Option.unwrapMut0T0 o = .ok (x, back)) :
    o = some x ∧ back = some := by
  unfold core.option.Option.unwrapMut0T0 at h
  cases o with
  | none => simp at h
  | some y =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem option_expect_mut_sc {T : Type _} {o : Option T} {msg : Str} {x : T}
    {back : T → Option T}
    (h : core.option.Option.expect0Mut1T0 o msg = .ok (x, back)) :
    o = some x ∧ back = some := by
  unfold core.option.Option.expect0Mut1T0 at h
  exact option_unwrap_mut_sc h

/-- `storage.Map::default` establishes `SessionMapPredBounded` at any bound and empty frames. -/
theorem storage_map_default_pred_inv {K V : Type} {P : V → Nat → Prop} {b : Nat}
    {m : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.Insts.CoreDefaultDefault.default K V = .ok m) :
    SessionMapPredBounded P m b ∧ SessionMapPredFrames P m [] := by
  unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default at h
  rcases bind_eq_ok h with ⟨hm, hhm, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  rcases bind_eq_ok hhm with ⟨_, _, hhm⟩
  cases Result.ok_injective hhm
  exact ⟨⟨rfl, fun _ hp => by simp [KernelModel.FiniteMap.empty] at hp⟩, ⟨rfl, rfl⟩⟩

/-- Generic live-only `storage.Map::insert` preservation requiring only `LawfulEqK E`. -/
theorem storage_map_insert_pred_bounded {K V : Type} {P : V → Nat → Prop}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {C : core.clone.Clone K} {PR : Kernel.storage.PageRecord (K × V)}
    (hE : LawfulEqK E)
    {m m' : Kernel.storage.Map K V} {k : K} {val : V} {curBound : Nat}
    (hb : SessionMapPredBounded P m curBound)
    (hval : P val curBound)
    (h : Kernel.storage.Map.insert H E SH C PR m k val = .ok m') :
    SessionMapPredBounded P m' curBound := by
  have hflat : m.flat = none := hb.1
  have hlive : ∀ {hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global}
      {old : Option V},
      std.collections.hash.map.HashMap.insert E H
        Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.local k val = .ok (old, hm) →
      ∀ p ∈ hm.contents.entries, P p.2 curBound := by
    intro hm old hins p hp
    have hlook := (hashmap_insert_lookup_sc hE hins).2
    have hpl := (finiteMap_mem_iff_lookup_sc hm.contents p.1 p.2).mp hp
    rw [hlook] at hpl
    let _ := Classical.decEq K
    by_cases hpk : p.1 = k
    · rw [hpk, Function.update_self] at hpl
      cases Option.some.inj hpl
      exact hval
    · rw [Function.update_of_ne hpk] at hpl
      exact hb.2 (p.1, p.2) ((finiteMap_mem_iff_lookup_sc m.local.contents p.1 p.2).mpr hpl)
  unfold Kernel.storage.Map.insert at h
  simp only [hflat, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
  cases hundo : m.undo with
  | none =>
    simp only [hundo, Option.isNone_none, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    rcases bind_eq_ok hs with ⟨⟨old, hm⟩, hins, hs⟩
    have hsEq := Result.ok_injective hs
    subst hsEq
    have hmEq := Result.ok_injective h
    subst hmEq
    exact ⟨rfl, hlive hins⟩
  | some undo =>
    simp only [hundo, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Std.bind_ok,
      core.option.Option.is_some, Option.isSome_none] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨uk, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨old, hm⟩, hins, h⟩
    cases uk with
    | none =>
      have hmEq := Result.ok_injective h
      subst hmEq
      exact ⟨rfl, hlive hins⟩
    | some _ =>
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have hmEq := Result.ok_injective h
      subst hmEq
      exact ⟨rfl, hlive hins⟩

/-- Generic `storage.Map::insert` preservation for both live bounds and all open undo frames. -/
theorem storage_map_insert_pred_inv {K V : Type} {P : V → Nat → Prop}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {C : core.clone.Clone K} {PR : Kernel.storage.PageRecord (K × V)}
    (hE : LawfulEqK E) (hC : CloneIdK C)
    {m m' : Kernel.storage.Map K V} {k : K} {val : V}
    {curBound : Nat} {bounds : List Nat}
    (hb : SessionMapPredBounded P m curBound)
    (hf : SessionMapPredFrames P m bounds)
    (hval : P val curBound)
    (h : Kernel.storage.Map.insert H E SH C PR m k val = .ok m') :
    SessionMapPredBounded P m' curBound ∧ SessionMapPredFrames P m' bounds := by
  have hflat : m.flat = none := hb.1
  unfold Kernel.storage.Map.insert at h
  simp only [hflat, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
  cases hundo : m.undo with
  | none =>
    simp only [hundo, Option.isNone_none, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    rcases bind_eq_ok hs with ⟨⟨old, hm⟩, hins, hs⟩
    have hsEq := Result.ok_injective hs
    subst hsEq
    have hmEq := Result.ok_injective h
    subst hmEq
    have hlook := (hashmap_insert_lookup_sc hE hins).2
    refine ⟨⟨rfl, fun p hp => ?_⟩, ?_⟩
    · have hpl := (finiteMap_mem_iff_lookup_sc hm.contents p.1 p.2).mp hp
      rw [hlook] at hpl
      let _ := Classical.decEq K
      by_cases hpk : p.1 = k
      · rw [hpk, Function.update_self] at hpl
        cases Option.some.inj hpl
        exact hval
      · rw [Function.update_of_ne hpk] at hpl
        exact hb.2 (p.1, p.2) ((finiteMap_mem_iff_lookup_sc m.local.contents p.1 p.2).mpr hpl)
    · rcases hf with ⟨_, hmatch⟩
      rw [hundo] at hmatch
      exact ⟨rfl, hmatch⟩
  | some undo =>
    simp only [hundo, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Std.bind_ok,
      core.option.Option.is_some, Option.isSome_none] at h
    rcases bind_eq_ok h with ⟨o, ho, h⟩
    unfold core.option.Option.as_ref at ho
    have hoEq := Result.ok_injective ho
    subst hoEq
    rcases bind_eq_ok h with ⟨undoKey, huk, h⟩
    unfold core.option.Option.map at huk
    simp only [Kernel.storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once] at huk
    rcases bind_eq_ok huk with ⟨key1, hclone, huk⟩
    have hukEq := Result.ok_injective huk
    subst hukEq
    have hkey1 : key1 = k := hC k key1 hclone
    rw [hkey1] at h
    rcases bind_eq_ok h with ⟨⟨rem, hs⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨old, hm⟩, hins, h⟩
    rcases hashmap_insert_lookup_sc hE hins with ⟨hold, hlook⟩
    rcases bind_eq_ok h with ⟨⟨o1, back1⟩, hasm, h⟩
    rcases option_as_mut_sc hasm with ⟨rfl, hback1⟩
    rcases bind_eq_ok h with ⟨⟨mu, back2⟩, hunw, h⟩
    rcases option_unwrap_mut_sc hunw with ⟨hmuEq, rfl⟩
    cases Option.some.inj hmuEq
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    have hvVal : v.val = undo.entries.val ++ [(k, old, rem)] := vec_push_val_sc hv
    have hmEq := Result.ok_injective h
    subst hmEq
    have hbackEq : back1 (some { undo with entries := v }) = some { undo with entries := v } :=
      hback1 undo _ rfl
    refine ⟨⟨rfl, fun p hp => ?_⟩, ?_⟩
    · have hpl := (finiteMap_mem_iff_lookup_sc hm.contents p.1 p.2).mp hp
      rw [hlook] at hpl
      let _ := Classical.decEq K
      by_cases hpk : p.1 = k
      · rw [hpk, Function.update_self] at hpl
        cases Option.some.inj hpl
        exact hval
      · rw [Function.update_of_ne hpk] at hpl
        exact hb.2 (p.1, p.2) ((finiteMap_mem_iff_lookup_sc m.local.contents p.1 p.2).mpr hpl)
    · rcases hf with ⟨_, hmatch⟩
      rw [hundo] at hmatch
      dsimp only at hmatch
      rcases hmatch with ⟨hlen, hpw, hfr⟩
      refine ⟨rfl, ?_⟩
      rw [hbackEq]
      dsimp only
      set cuts : List Nat := 0 :: undo.checkpoints.val.map (fun p => p.2.val)
      have hvLen : v.val.length = undo.entries.val.length + 1 := by
        rw [hvVal, List.length_append, List.length_singleton]
      have hpw' : List.Pairwise (· ≤ ·) (cuts ++ [v.val.length]) := by
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, by simp, ?_⟩
        intro a ha b hbMem
        simp only [List.mem_singleton] at hbMem
        subst hbMem
        have hle := hpw.2.2 a ha undo.entries.val.length (List.mem_singleton_self _)
        omega
      refine ⟨hlen, hpw', ?_⟩
      intro i hi_b hi_c q w hrep
      have hcutLe : cuts[i]'hi_c ≤ undo.entries.val.length := by
        have h1 : i < (cuts ++ [undo.entries.val.length]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have h2 : cuts.length < (cuts ++ [undo.entries.val.length]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hle := pairwise_le_getElem_of_le hpw h1 h2 (by omega)
        have hlhs : (cuts ++ [undo.entries.val.length])[i]'h1 = cuts[i]'hi_c :=
          List.getElem_append_left hi_c
        have hrhs : (cuts ++ [undo.entries.val.length])[cuts.length]'h2 = undo.entries.val.length := by
          rw [List.getElem_append_right (le_refl _)]; simp
        rwa [hlhs, hrhs] at hle
      have hdrop : v.val.drop (cuts[i]'hi_c) =
          undo.entries.val.drop (cuts[i]'hi_c) ++ [(k, old, rem)] := by
        rw [hvVal, List.drop_append_of_le_length hcutLe]
      have hcancel : sessionReplayMap [(k, old, rem)] hm.contents.lookup = m.local.contents.lookup := by
        unfold sessionReplayMap
        dsimp only [List.foldr]
        rw [hlook, hold]
        funext x
        let _ := Classical.decEq K
        by_cases hx : x = k
        · subst hx; simp
        · simp [hx]
      rw [hdrop, sessionReplayMap_append_sc, hcancel] at hrep
      exact hfr i hi_b hi_c q w hrep

/-- Generic `storage.Map::begin` preservation: appends `curBound` to the open frames stack. -/
theorem storage_map_begin_pred_inv {K V : Type} {P : V → Nat → Prop}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V} {curBound : Nat} {bounds : List Nat}
    (hb : SessionMapPredBounded P m curBound)
    (hf : SessionMapPredFrames P m bounds)
    (h : Kernel.storage.Map.begin H E SH m = .ok m') :
    SessionMapPredBounded P m' curBound ∧ SessionMapPredFrames P m' (bounds ++ [curBound]) := by
  unfold Kernel.storage.Map.begin at h
  cases hundo : m.undo with
  | none =>
    simp only [hundo] at h
    cases Result.ok_injective h
    rcases hf with ⟨hflat, hmatch⟩
    rw [hundo] at hmatch
    subst hmatch
    refine ⟨⟨hflat, hb.2⟩, ⟨hflat, ?_⟩⟩
    dsimp only
    refine ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], ?_⟩
    intro i hi_b hi_c k v hrep
    have hi0 : i = 0 := by simp at hi_b; omega
    subst hi0
    simp only [alloc.vec.Vec.new, sessionReplayMap] at hrep
    have hmem := (finiteMap_mem_iff_lookup_sc m.local.contents k v).mpr hrep
    exact hb.2 (k, v) hmem
  | some undo =>
    simp only [hundo] at h
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    cases Result.ok_injective h
    have hvVal : v.val = undo.checkpoints.val ++ [(m.len, alloc.vec.Vec.len undo.entries)] :=
      vec_push_val_sc hv
    rcases hf with ⟨hflat, hmatch⟩
    rw [hundo] at hmatch
    dsimp only at hmatch
    rcases hmatch with ⟨hlen, hpw, hfr⟩
    refine ⟨⟨hflat, hb.2⟩, ⟨hflat, ?_⟩⟩
    dsimp only
    set cuts : List Nat := 0 :: undo.checkpoints.val.map (fun p => p.2.val)
    set cuts' : List Nat := 0 :: v.val.map (fun p => p.2.val)
    have hcuts' : cuts' = cuts ++ [undo.entries.val.length] := by
      simp [cuts', cuts, hvVal]
    have hlen' : (bounds ++ [curBound]).length = cuts'.length := by
      rw [hcuts', List.length_append, List.length_append, List.length_singleton,
        List.length_singleton, hlen]
    have hpw' : List.Pairwise (· ≤ ·) (cuts' ++ [undo.entries.val.length]) := by
      rw [hcuts', List.append_assoc, List.pairwise_append]
      rw [List.pairwise_append] at hpw
      refine ⟨hpw.1, by simp, ?_⟩
      intro a ha b hbMem
      have hbEq : b = undo.entries.val.length := by
        simpa [List.mem_cons] using hbMem
      subst hbEq
      exact hpw.2.2 a ha undo.entries.val.length (List.mem_singleton_self _)
    refine ⟨hlen', hpw', ?_⟩
    intro i hi_b hi_c k v0 hrep
    by_cases hilt : i < bounds.length
    · have hi_c0 : i < cuts.length := by omega
      have hcutEq : cuts'[i]'hi_c = cuts[i]'hi_c0 := by
        simp only [hcuts']
        exact List.getElem_append_left hi_c0
      have hbEq : (bounds ++ [curBound])[i]'hi_b = bounds[i]'hilt :=
        List.getElem_append_left hilt
      rw [hcutEq] at hrep
      rw [hbEq]
      exact hfr i hilt hi_c0 k v0 hrep
    · have hiEq : i = bounds.length := by
        simp only [List.length_append, List.length_singleton] at hi_b
        omega
      subst hiEq
      have hcutLast : cuts'[bounds.length]'hi_c = undo.entries.val.length := by
        simp only [hcuts']
        rw [List.getElem_append_right (by omega)]
        have hsub : bounds.length - cuts.length = 0 := by omega
        simp [hsub]
      have hbLast : (bounds ++ [curBound])[bounds.length]'hi_b = curBound := by
        rw [List.getElem_append_right (le_refl _)]
        simp
      rw [hcutLast, List.drop_eq_nil_of_le (le_refl _)] at hrep
      simp only [sessionReplayMap, List.foldr_nil] at hrep
      rw [hbLast]
      have hmem := (finiteMap_mem_iff_lookup_sc m.local.contents k v0).mpr hrep
      exact hb.2 (k, v0) hmem

/-- Generic `storage.Map::commit` preservation: pops the innermost saved bound from `bounds`. -/
theorem storage_map_commit_pred_inv {K V : Type} {P : V → Nat → Prop}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V} {curBound : Nat} {bs : List Nat} {b_top : Nat}
    (hb : SessionMapPredBounded P m curBound)
    (hf : SessionMapPredFrames P m (bs ++ [b_top]))
    (h : Kernel.storage.Map.commit H E SH m = .ok m') :
    SessionMapPredBounded P m' curBound ∧ SessionMapPredFrames P m' bs := by
  unfold Kernel.storage.Map.commit at h
  rcases bind_eq_ok h with ⟨⟨o, back1⟩, hasm, h⟩
  rcases option_as_mut_sc hasm with ⟨rfl, hback1⟩
  rcases bind_eq_ok h with ⟨⟨undo, back2⟩, hexp, h⟩
  rcases option_expect_mut_sc hexp with ⟨hundo, rfl⟩
  rcases bind_eq_ok h with ⟨⟨o1, v⟩, hpop, h⟩
  rcases vec_pop_getLast_sc hpop with ⟨ho1, hvVal⟩
  rcases hf with ⟨hflat, hmatch⟩
  rw [hundo] at hmatch
  dsimp only at hmatch
  rcases hmatch with ⟨hlen, hpw, hfr⟩
  cases hcp : undo.checkpoints.val with
  | nil =>
    rw [hcp] at ho1 hvVal
    simp only [List.getLast?_nil] at ho1
    subst ho1
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h
    have hbsNil : bs = [] := by
      rw [hcp] at hlen
      simp only [List.length_append, List.map_nil, List.length_cons,
        List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨⟨hflat, hb.2⟩, ⟨hflat, hbsNil⟩⟩
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    rw [hcp, List.getLast?_eq_some_getLast hne] at ho1
    subst ho1
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h
    have hbackEq : back1 (some { undo with checkpoints := v }) =
        some { undo with checkpoints := v } := hback1 undo _ hundo
    refine ⟨⟨hflat, hb.2⟩, ⟨hflat, ?_⟩⟩
    rw [hbackEq]
    dsimp only
    have hcutsSub :
        (0 :: undo.checkpoints.val.map (fun p => p.2.val)) =
          (0 :: v.val.map (fun p => p.2.val)) ++ [((x :: xs).getLast hne).2.val] := by
      have hsplit : x :: xs = (x :: xs).dropLast ++ [(x :: xs).getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      rw [hcp] at hvVal
      simp only [hcp, hvVal]
      conv_lhs => rw [hsplit]
      simp
    have hlen' : bs.length = (0 :: v.val.map (fun p => p.2.val)).length := by
      rw [hcutsSub, List.length_append, List.length_append] at hlen
      simp only [List.length_singleton] at hlen
      omega
    have hpw' : List.Pairwise (· ≤ ·) ((0 :: v.val.map (fun p => p.2.val)) ++ [undo.entries.val.length]) := by
      rw [hcutsSub, List.append_assoc] at hpw
      exact hpw.sublist (List.Sublist.append_left (by simp) _)
    refine ⟨hlen', hpw', ?_⟩
    intro i hi_b hi_c k w hrep
    have hi_b0 : i < (bs ++ [b_top]).length := by simp; omega
    have hi_c0 : i < (0 :: undo.checkpoints.val.map (fun p => p.2.val)).length := by
      rw [hcutsSub, List.length_append]; omega
    have hcutEq : (0 :: undo.checkpoints.val.map (fun p => p.2.val))[i]'hi_c0 =
        (0 :: v.val.map (fun p => p.2.val))[i]'hi_c := by
      simp only [hcutsSub]
      exact List.getElem_append_left hi_c
    have hbEq : (bs ++ [b_top])[i]'hi_b0 = bs[i]'hi_b :=
      List.getElem_append_left hi_b
    rw [← hcutEq] at hrep
    rw [← hbEq]
    exact hfr i hi_b0 hi_c0 k w hrep

private theorem storage_map_rollback_loop_spec_sc {K V : Type}
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (C : core.clone.Clone K) (hE : LawfulEqK E)
    (start : Std.Usize) :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (hs : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mu : Kernel.storage.MapUndo K V)
      (hm' : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (hs' : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mu' : Kernel.storage.MapUndo K V),
      start.val ≤ mu.entries.val.length →
      Kernel.storage.Map.rollback_loop H E C hm hs mu start = .ok (hm', hs', mu') →
      hm'.contents.lookup =
        sessionReplayMap (mu.entries.val.drop start.val) hm.contents.lookup ∧
      mu'.entries.val = mu.entries.val.take start.val ∧
      mu'.checkpoints = mu.checkpoints := by
  partial_induct Kernel.storage.Map.rollback_loop
  intro loop ih hm hs mu hm' hs' mu' hst h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len mu.entries > start
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : start.val < mu.entries.val.length := by
      simpa [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq, gt_iff_lt, UScalar.lt_equiv] using hgt
    rcases bind_eq_ok h with ⟨⟨o, v⟩, hpop, h⟩
    have hnonnil : mu.entries.val ≠ [] := by
      intro hnil; simp [hnil] at hgtNat
    have hsplit : mu.entries.val = mu.entries.val.dropLast ++ [mu.entries.val.getLast hnonnil] :=
      (List.dropLast_append_getLast hnonnil).symm
    rcases vec_pop_getLast_sc hpop with ⟨hoEq, hvVal⟩
    rw [List.getLast?_eq_some_getLast hnonnil] at hoEq
    subst hoEq
    rcases bind_eq_ok h with ⟨⟨key, old, rem⟩, hunw, h⟩
    simp only [core.option.Option.unwrap] at hunw
    have hlastEq : mu.entries.val.getLast hnonnil = (key, old, rem) := Result.ok_injective hunw
    rcases bind_eq_ok h with ⟨hs1, _, h⟩
    rcases bind_eq_ok h with ⟨hm1, hhm1, h⟩
    have hhm1Look : hm1.contents.lookup =
        letI := Classical.decEq K
        Function.update hm.contents.lookup key old := by
      cases old with
      | none =>
        rcases bind_eq_ok hhm1 with ⟨⟨_, hm2⟩, hrm, hhm1⟩
        cases Result.ok_injective hhm1
        exact (hashmap_remove_lookup_sc hE hrm).2
      | some val =>
        rcases bind_eq_ok hhm1 with ⟨⟨_, hm2⟩, hins, hhm1⟩
        cases Result.ok_injective hhm1
        exact (hashmap_insert_lookup_sc hE hins).2
    have hvLen : v.val.length = mu.entries.val.length - 1 := by
      rw [hvVal, List.length_dropLast]
    have hstNext : start.val ≤ ({ mu with entries := v } : Kernel.storage.MapUndo K V).entries.val.length := by
      dsimp only
      omega
    rcases ih hm1 hs1 { mu with entries := v } hm' hs' mu' hstNext h with ⟨hihLook, hihEnt, hihCp⟩
    have hdrop : mu.entries.val.drop start.val =
        v.val.drop start.val ++ [(key, old, rem)] := by
      conv_lhs => rw [hsplit]
      rw [List.drop_append_of_le_length (by rw [List.length_dropLast]; omega), ← hvVal, hlastEq]
    have htake : v.val.take start.val = mu.entries.val.take start.val := by
      conv_rhs => rw [hsplit]
      rw [List.take_append_of_le_length (by rw [List.length_dropLast]; omega), ← hvVal]
    refine ⟨?_, ?_, hihCp⟩
    · rw [hihLook, hhm1Look, hdrop, sessionReplayMap_append_sc]; rfl
    · rw [hihEnt, htake]
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    have hle : mu.entries.val.length ≤ start.val := by
      have hnot : ¬ (start.val < mu.entries.val.length) := by
        intro hlt
        apply hgt
        simpa [gt_iff_lt, UScalar.lt_equiv, vec_len_val_sc] using hlt
      omega
    refine ⟨by rw [List.drop_eq_nil_of_le hle]; rfl, ?_, rfl⟩
    rw [List.take_of_length_le hle]

/-- Generic `storage.Map::rollback` preservation: restores live bounds at the popped saved bound
`b_top` and composes the replay into all remaining outer frames `bs`. -/
theorem storage_map_rollback_pred_inv {K V : Type} {P : V → Nat → Prop}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {C : core.clone.Clone K}
    (hE : LawfulEqK E)
    {m m' : Kernel.storage.Map K V} {bs : List Nat} {b_top : Nat}
    (hf : SessionMapPredFrames P m (bs ++ [b_top]))
    (h : Kernel.storage.Map.rollback H E SH C m = .ok m') :
    SessionMapPredBounded P m' b_top ∧ SessionMapPredFrames P m' bs := by
  unfold Kernel.storage.Map.rollback at h
  rcases bind_eq_ok h with ⟨⟨o, back1⟩, hasm, h⟩
  rcases option_as_mut_sc hasm with ⟨rfl, hback1⟩
  rcases bind_eq_ok h with ⟨⟨undo, back2⟩, hexp, h⟩
  rcases option_expect_mut_sc hexp with ⟨hundo, rfl⟩
  rcases bind_eq_ok h with ⟨⟨cpOpt, v⟩, hpop, h⟩
  rcases vec_pop_getLast_sc hpop with ⟨hcpOpt, hvVal⟩
  rcases bind_eq_ok h with ⟨⟨len, start⟩, hunw, h⟩
  rcases bind_eq_ok h with ⟨⟨hm, hs, mu⟩, hloop, h⟩
  rcases hf with ⟨hflat, hmatch⟩
  rw [hundo] at hmatch
  dsimp only at hmatch
  rcases hmatch with ⟨hlen, hpw, hfr⟩
  set cuts : List Nat := 0 :: undo.checkpoints.val.map (fun p => p.2.val)
  have hlenEq : bs.length + 1 = cuts.length := by
    simpa [List.length_append] using hlen
  have hcutsLen : cuts.length = undo.checkpoints.val.length + 1 := by
    simp [cuts]
  have hbsLen : bs.length = undo.checkpoints.val.length := by omega
  have hi_b : bs.length < (bs ++ [b_top]).length := by simp
  have hi_c : bs.length < cuts.length := by omega
  have hstartEq : start.val = cuts[bs.length]'hi_c := by
    simp only [lift, core.option.Option.unwrap_or] at hunw
    cases hcp : undo.checkpoints.val with
    | nil =>
      rw [hcp] at hcpOpt
      simp only [List.getLast?_nil] at hcpOpt
      subst hcpOpt
      rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨-, rfl⟩
      have hbs0 : bs.length = 0 := by rw [hbsLen, hcp]; rfl
      simp [cuts, hcp, hbs0]
    | cons x xs =>
      have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
      rw [hcp, List.getLast?_eq_some_getLast hne] at hcpOpt
      subst hcpOpt
      rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨-, hst⟩
      have hlen_xs : (x :: xs).length = bs.length := by rw [hbsLen, hcp]
      have hpos : 0 < bs.length := by simp only [List.length_cons] at hlen_xs; omega
      have hsub : bs.length - 1 < (x :: xs).length := by
        simp only [List.length_cons] at hlen_xs ⊢; omega
      have hgetLast : (x :: xs).getLast hne = (x :: xs)[bs.length - 1]'hsub := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hsubMap : bs.length - 1 < ((x :: xs).map (fun p => p.2.val)).length := by
        simpa [List.length_map] using hsub
      have hcutsIdx : cuts[bs.length]'hi_c =
          ((x :: xs).map (fun p => p.2.val))[bs.length - 1]'hsubMap := by
        have hstep : ∀ (k : Nat) (hk : k + 1 < cuts.length)
            (hk' : k < ((x :: xs).map (fun p => p.2.val)).length),
            cuts[k + 1]'hk = ((x :: xs).map (fun p => p.2.val))[k]'hk' := by
          intro k hk hk'; simp [cuts, hcp]
        have h1 : (bs.length - 1) + 1 < cuts.length := by omega
        have hEqIdx : cuts[bs.length]'hi_c = cuts[(bs.length - 1) + 1]'h1 := by
          congr 1; omega
        rw [hEqIdx, hstep (bs.length - 1) h1 hsubMap]
      rw [← hst, hcutsIdx, List.getElem_map, hgetLast]
  have hstartLe : start.val ≤ undo.entries.val.length := by
    rw [hstartEq]
    have h1 : bs.length < (cuts ++ [undo.entries.val.length]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have h2 : cuts.length < (cuts ++ [undo.entries.val.length]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hle := pairwise_le_getElem_of_le hpw h1 h2 (by omega)
    have hlhs : (cuts ++ [undo.entries.val.length])[bs.length]'h1 = cuts[bs.length]'hi_c :=
      List.getElem_append_left hi_c
    have hrhs : (cuts ++ [undo.entries.val.length])[cuts.length]'h2 = undo.entries.val.length := by
      rw [List.getElem_append_right (le_refl _)]; simp
    rwa [hlhs, hrhs] at hle
  rcases storage_map_rollback_loop_spec_sc H E C hE start
      m.local m.removed { undo with checkpoints := v } hm hs mu hstartLe hloop with
    ⟨hloopLook, hloopEnt, hloopCp⟩
  have hliveHm : ∀ p ∈ hm.contents.entries, P p.2 b_top := by
    intro p hp
    have hpl := (finiteMap_mem_iff_lookup_sc hm.contents p.1 p.2).mp hp
    rw [hloopLook, hstartEq] at hpl
    have hres := hfr bs.length hi_b hi_c p.1 p.2 hpl
    have hbTop : (bs ++ [b_top])[bs.length]'hi_b = b_top := by
      rw [List.getElem_append_right (le_refl _)]; simp
    rwa [hbTop] at hres
  cases hcp : undo.checkpoints.val with
  | nil =>
    rw [hcp] at hcpOpt
    simp only [List.getLast?_nil] at hcpOpt
    subst hcpOpt
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h
    have hbsNil : bs = [] := by
      exact List.eq_nil_of_length_eq_zero (by rw [hbsLen, hcp]; rfl)
    exact ⟨⟨hflat, hliveHm⟩, ⟨hflat, hbsNil⟩⟩
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    rw [hcp, List.getLast?_eq_some_getLast hne] at hcpOpt
    subst hcpOpt
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h
    have hbackEq : back1 (some mu) = some mu := hback1 undo mu hundo
    refine ⟨⟨hflat, hliveHm⟩, ⟨hflat, ?_⟩⟩
    rw [hbackEq]
    dsimp only
    set cuts' : List Nat := 0 :: mu.checkpoints.val.map (fun p => p.2.val)
    have hcutsSub : cuts = cuts' ++ [start.val] := by
      have hsplit : x :: xs = (x :: xs).dropLast ++ [(x :: xs).getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      rw [hcp] at hvVal
      have hmuVal : mu.checkpoints.val = (x :: xs).dropLast := by
        rw [hloopCp]; exact hvVal
      have hstLast : start.val = ((x :: xs).getLast hne).2.val := by
        simp only [lift, core.option.Option.unwrap_or] at hunw
        exact (congrArg (fun p => p.2.val) (Result.ok_injective hunw)).symm
      simp only [cuts, cuts', hcp, hmuVal, hstLast]
      conv_lhs => rw [hsplit]
      simp
    have hlen' : bs.length = cuts'.length := by
      have hlen1 : bs.length + 1 = cuts'.length + 1 := by
        simpa [hcutsSub, List.length_append] using hlenEq
      omega
    have hmuLen : mu.entries.val.length = start.val := by
      rw [hloopEnt, List.length_take]
      exact Nat.min_eq_left hstartLe
    have hpw' : List.Pairwise (· ≤ ·) (cuts' ++ [mu.entries.val.length]) := by
      rw [hmuLen]
      have hpw1 : List.Pairwise (· ≤ ·) ((cuts' ++ [start.val]) ++ [undo.entries.val.length]) := by
        simpa [hcutsSub] using hpw
      exact (List.pairwise_append.mp hpw1).1
    refine ⟨hlen', hpw', ?_⟩
    intro i hi_b' hi_c' k w hrep
    have hi_b0 : i < (bs ++ [b_top]).length := by simp; omega
    have hi_c0 : i < cuts.length := by rw [hcutsSub, List.length_append]; omega
    have hcutEq : cuts[i]'hi_c0 = cuts'[i]'hi_c' := by
      simp only [hcutsSub]
      exact List.getElem_append_left hi_c'
    have hbEq : (bs ++ [b_top])[i]'hi_b0 = bs[i]'hi_b' :=
      List.getElem_append_left hi_b'
    have hcutLeStart : cuts'[i]'hi_c' ≤ start.val := by
      have h1 : i < (cuts' ++ [mu.entries.val.length]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have h2 : cuts'.length < (cuts' ++ [mu.entries.val.length]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hle := pairwise_le_getElem_of_le hpw' h1 h2 (by omega)
      have hlhs : (cuts' ++ [mu.entries.val.length])[i]'h1 = cuts'[i]'hi_c' :=
        List.getElem_append_left hi_c'
      have hrhs : (cuts' ++ [mu.entries.val.length])[cuts'.length]'h2 = mu.entries.val.length := by
        rw [List.getElem_append_right (le_refl _)]; simp
      rw [hlhs, hrhs, hmuLen] at hle
      exact hle
    have hrecombine :
        (undo.entries.val.take start.val).drop (cuts'[i]'hi_c') ++ undo.entries.val.drop start.val =
          undo.entries.val.drop (cuts'[i]'hi_c') := by
      have hsplitDrop :
          undo.entries.val.drop (cuts'[i]'hi_c') =
            (undo.entries.val.drop (cuts'[i]'hi_c')).take (start.val - cuts'[i]'hi_c') ++
            (undo.entries.val.drop (cuts'[i]'hi_c')).drop (start.val - cuts'[i]'hi_c') :=
        (List.take_append_drop _ _).symm
      rw [List.drop_drop, Nat.add_sub_of_le hcutLeStart] at hsplitDrop
      rw [← List.drop_take] at hsplitDrop
      exact hsplitDrop.symm
    rw [hloopLook, hloopEnt, ← sessionReplayMap_append_sc, hrecombine, ← hcutEq] at hrep
    rw [← hbEq]
    exact hfr i hi_b0 hi_c0 k w hrep

/-- Unconditional `SessionCopiesValuesBounded` supplier for any successful `copies.rollback`
under `SessionCopiesFrames copies (bs ++ [b_top])`. -/
theorem storage_map_rollback_copies_values_bounded
    {copies copies' : Kernel.storage.Map Std.U32 (alloc.vec.Vec Std.U32)}
    {bs : List Nat} {b_top : Nat}
    (hf : SessionCopiesFrames copies (bs ++ [b_top]))
    (h : Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 copies = .ok copies') :
    SessionCopiesValuesBounded copies' b_top :=
  session_copies_entries_bounded_to_values_bounded
    (storage_map_rollback_pred_inv lawfulEq_u32 hf h).1

/-! ## Section 4: Initialization, Monotonicity, and Frame Helpers -/

private theorem module_views_default_copies_inv_sc
    {mv : Kernel.parse.views.ModuleViews} {n : Nat}
    (h : Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok mv) :
    SessionCopiesEntriesBounded mv.copies n ∧
    SessionCopiesFrames mv.copies [] ∧
    SessionMapValuesBounded mv.copy_of n ∧
    SessionCopyOfFrames mv.copy_of [] ∧
    SessionMapValuesBounded mv.minted n := by
  unfold Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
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
  rcases bind_eq_ok h with ⟨m5, hm5, h⟩
  rcases bind_eq_ok h with ⟨m6, hm6, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m8, hm8, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  rcases storage_map_default_pred_inv (P := SessionCopiesVecBounded) (b := n) hm5 with ⟨hcB, hcF⟩
  rcases storage_map_default_pred_inv (P := fun d b => d.val < b) (b := n) hm6 with ⟨hcoB, hcoF⟩
  rcases storage_map_default_pred_inv (P := fun d b => d.val < b) (b := n) hm8 with ⟨hmB, _⟩
  exact ⟨hcB, hcF, ⟨hcoB.2, hcoB.1⟩, hcoF, ⟨hmB.2, hmB.1⟩⟩

/-- `parse.Input.new` establishes `SessionViewsCopiesInv s0 []`. -/
theorem parse_input_new_views_copies_inv
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input}
    (hnew : Kernel.parse.Input.new threads = .ok s0) :
    SessionViewsCopiesInv s0 [] := by
  unfold Kernel.parse.Input.new at hnew
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨mv, hmv, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  cases Result.ok_injective hnew
  exact module_views_default_copies_inv_sc hmv

/-- `parse.Input.new_root` establishes `SessionViewsCopiesInv s0 []`. -/
theorem parse_input_new_root_views_copies_inv
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input}
    (hnew : Kernel.parse.Input.new_root threads = .ok s0) :
    SessionViewsCopiesInv s0 [] := by
  unfold Kernel.parse.Input.new_root at hnew
  rcases bind_eq_ok hnew with ⟨i, hi, hnew⟩
  unfold Kernel.parse.Input.into_root at hnew
  have hs0 := Result.ok_injective hnew
  subst hs0
  simpa only [SessionViewsCopiesInv] using parse_input_new_views_copies_inv hi

/-- Monotonicity of `SessionViewsCopiesInv` under preservation of `views.{copies, copy_of, minted}`
and non-shrinking `sessionArenaLen env.names`. -/
theorem session_views_copies_inv_mono
    {self self' : Kernel.parse.Input} {bounds : List Nat}
    (hcop : self'.views.copies = self.views.copies)
    (hcof : self'.views.copy_of = self.views.copy_of)
    (hmint : self'.views.minted = self.views.minted)
    (hle : sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names)
    (hinv : SessionViewsCopiesInv self bounds) :
    SessionViewsCopiesInv self' bounds := by
  rcases hinv with ⟨hcB, hcF, hcoB, hcoF, hmB⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcop]
    exact session_map_pred_bounded_mono
      (fun v a b hab hv c hc => Nat.lt_of_lt_of_le (hv c hc) hab) hcB hle
  · rw [hcop]; exact hcF
  · rw [hcof]
    exact ⟨fun p hp => Nat.lt_of_lt_of_le (hcoB.1 p hp) hle, hcoB.2⟩
  · rw [hcof]; exact hcoF
  · rw [hmint]
    exact ⟨fun p hp => Nat.lt_of_lt_of_le (hmB.1 p hp) hle, hmB.2⟩

private theorem if_eq_ok_sc {α : Type _} {P : Prop} [Decidable P] {t e : Result α} {x : α}
    (h : (if P then t else e) = .ok x) :
    (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hP : P
  · exact Or.inl ⟨hP, by simpa [hP] using h⟩
  · exact Or.inr ⟨hP, by simpa [hP] using h⟩

/-- Whole-`views` and `env.names` frame helper for `parse.Input.begin_read`. -/
theorem parse_input_begin_read_views_names_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {size : Option Std.U64} {drop_ingest : Bool}
    {r : core.result.Result (Bool × Bool) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.begin_read self size drop_ingest = .ok (r, self')) :
    self'.views = self.views ∧ sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold Kernel.parse.Input.begin_read at h
  rcases bind_eq_ok h with ⟨re, _, h⟩
  cases re with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨self1, hself1, h⟩
    have h1 : self1.views = self.views ∧ self1.env.names = self.env.names := by
      cases size with
      | none =>
        rcases if_eq_ok_sc hself1 with ⟨_, hself1⟩ | ⟨_, hself1⟩
        · rcases bind_eq_ok hself1 with ⟨e, he, hself1⟩
          cases Result.ok_injective hself1
          rcases if_eq_ok_sc he with ⟨_, he⟩ | ⟨_, he⟩
          · rcases env_enable_compact_name_intern_wf w64 hwf.1 hwf.2.2.2.2.2.2.2.1
              hwf.2.2.2.2.2.2.2.2 he with ⟨hen, _⟩
            exact ⟨rfl, hen⟩
          · cases Result.ok_injective he
            exact ⟨rfl, rfl⟩
        · cases Result.ok_injective hself1
          exact ⟨rfl, rfl⟩
      | some _ =>
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨e, he, hself1⟩
        cases Result.ok_injective hself1
        rcases env_reserve_for_export_wf w64 hwf.1 hwf.2.2.2.2.2.2.2.1
          hwf.2.2.2.2.2.2.2.2 he with ⟨hen, _⟩
        exact ⟨rfl, hen⟩
    rcases bind_eq_ok h with ⟨md, _, h⟩
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · cases size with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨h1.1, congrArg sessionArenaLen h1.2⟩
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨h1.1, congrArg sessionArenaLen h1.2⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨h1.1, congrArg sessionArenaLen h1.2⟩

private def ViewsEnvEqSC (a b : parse.Input) : Prop :=
  b.views = a.views ∧ b.env = a.env

private theorem viewsEnvEqSC_refl (a : parse.Input) : ViewsEnvEqSC a a := ⟨rfl, rfl⟩

private theorem viewsEnvEqSC_trans {a b c : parse.Input}
    (h1 : ViewsEnvEqSC a b) (h2 : ViewsEnvEqSC b c) : ViewsEnvEqSC a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem pooled_store_viewsEnvEq_sc {self self' : parse.Input} {store : nbe.Store}
    (h : parse.Input.pooled_store self = .ok (store, self')) : ViewsEnvEqSC self self' := by
  unfold parse.Input.pooled_store at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact viewsEnvEqSC_refl self
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact viewsEnvEqSC_refl self

private theorem join_abandoned_loop_viewsEnvEq_sc :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (self self' : parse.Input),
      parse.Input.join_abandoned_loop iter self = .ok self' → ViewsEnvEqSC self self' := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter self self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => cases Result.ok_injective h; exact viewsEnvEqSC_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, store, _, _, _⟩, _, h1⟩
    cases store with
    | none =>
      have hrec := ih iter1 _ self' h1
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ self' h1
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hrec

private theorem join_abandoned_viewsEnvEq_sc {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (h : parse.Input.join_abandoned self dispatched = .ok self') : ViewsEnvEqSC self self' := by
  unfold parse.Input.join_abandoned at h
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact join_abandoned_loop_viewsEnvEq_sc iter self self' h

private theorem dispatch_loop_viewsEnvEq_sc {T0 : Type}
    (inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ (iter : core.ops.range.Range Std.Usize) (self : parse.Input) (work : T0)
      (dispatched : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String)
      (self' : parse.Input),
      parse.Input.dispatch_loop inst iter self work dispatched = .ok (r, self') →
      ViewsEnvEqSC self self' := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter self work dispatched r self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact viewsEnvEqSC_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
    have hpsF := pooled_store_viewsEnvEq_sc hps
    have hf1 : ViewsEnvEqSC self self1 := viewsEnvEqSC_trans ⟨rfl, rfl⟩ hpsF
    rcases bind_eq_ok h with ⟨⟨_, work1⟩, _, h⟩
    rcases bind_eq_ok h with ⟨res, _, h⟩
    cases res with
    | Ok _ =>
      rcases bind_eq_ok h with ⟨dispatched1, _, h⟩
      exact viewsEnvEqSC_trans hf1 (ih iter1 self1 work1 dispatched1 r self' h)
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨self2, hj, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hjF := join_abandoned_viewsEnvEq_sc hj
      exact viewsEnvEqSC_trans hf1 (viewsEnvEqSC_trans ⟨rfl, rfl⟩ hjF)

private theorem dispatch_viewsEnvEq_sc {T0 : Type}
    {inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work}
    {self self' : parse.Input} {workers : Std.Usize} {work : T0}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    (h : parse.Input.dispatch inst self workers work = .ok (r, self')) :
    ViewsEnvEqSC self self' := by
  unfold parse.Input.dispatch at h
  exact dispatch_loop_viewsEnvEq_sc inst _ self work _ r self' h

private theorem release_batch_views_len_sc {self self' : parse.Input} {batch : parse.Batch}
    (hn : SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names)
    (hk : SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.release_batch self batch = .ok self') :
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold parse.Input.release_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  rcases env_retire_snapshot_session_wf hn hk hfn hfk he with ⟨_, _, _, _, hln', _, _, _, _⟩
  exact ⟨rfl, hln'⟩

private theorem dispatch_batch_views_len_sc (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {p : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result ((alloc.vec.Vec parse.Dispatched) × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hn : SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names)
    (hk : SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.dispatch_batch self p use_ns_lex = .ok (r, self')) :
    SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self'.env.names ∧
    SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord self'.env.name_keys ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold parse.Input.dispatch_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, e⟩, hsnap, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, dispatched⟩, hdisp, h⟩
  rcases env_snapshot_for_checking_session_wf w64 hn hk hfn hfk hsnap with
    ⟨hn1, hk1, hfn1, hfk1, hln1, _, _, _, _⟩
  have hf1 : ViewsEnvEqSC { self with env := e } self1 := by
    split at hdisp
    · rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_viewsEnvEq_sc hd
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hdF
    · rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_viewsEnvEq_sc hd
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hdF
  rcases hf1 with ⟨hv1, he1⟩
  cases dispatched with
  | Ok _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, hv1, ?_⟩
    · rw [he1]; exact hn1
    · rw [he1]; exact hk1
    · rw [he1]; exact hfn1
    · rw [he1]; exact hfk1
    · rw [he1]; exact hln1
  | Err _ =>
    rcases bind_eq_ok h with ⟨self2, hrel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    have hn1' : SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self1.env.names := by
      rw [he1]; exact hn1
    have hk1' : SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord self1.env.name_keys := by
      rw [he1]; exact hk1
    have hfn1' : SessionArenaFlatOK self1.env.names := by rw [he1]; exact hfn1
    have hfk1' : SessionArenaFlatOK self1.env.name_keys := by rw [he1]; exact hfk1
    unfold parse.Input.release_batch at hrel
    rcases bind_eq_ok hrel with ⟨_, _, hrel⟩
    rcases bind_eq_ok hrel with ⟨e2, he2, hrel⟩
    cases Result.ok_injective hrel
    rcases env_retire_snapshot_session_wf hn1' hk1' hfn1' hfk1' he2 with
      ⟨hn2, hk2, hfn2, hfk2, hln2, _, _, _, _⟩
    refine ⟨hn2, hk2, hfn2, hfk2, hv1, ?_⟩
    rw [hln2, he1]; exact hln1

private theorem settle_batch_loop_viewsEnvEq_sc (b : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
      (self : parse.Input)
      (seen : alloc.vec.Vec Bool) (cc : Std.Usize) (okB : Bool)
      (earl pan : Option (Std.Usize × error_ast.Error error.Diagnostic))
      (self' : parse.Input) (seen' : alloc.vec.Vec Bool) (cc' : Std.Usize) (okB' : Bool)
      (earl' pan' : Option (Std.Usize × error_ast.Error error.Diagnostic)),
      parse.Input.settle_batch_loop iter self b seen cc okB earl pan =
        .ok (self', seen', cc', okB', earl', pan') →
      ViewsEnvEqSC self self' := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter self seen cc okB earl pan self' seen' cc' okB' earl' pan' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩; exact viewsEnvEqSC_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _, _, _, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h1⟩
    cases o1 with
    | none =>
      have hrec := ih iter1 _ _ cc false _ _ self' seen' cc' okB' earl' pan' h1
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ _ _ okB _ _ self' seen' cc' okB' earl' pan' h1
      exact viewsEnvEqSC_trans ⟨rfl, rfl⟩ hrec

private theorem recheck_viewsEnvEq_sc {self self' : parse.Input} {batch : parse.Batch}
    {seen : Slice Bool} {before : Std.Usize}
    {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck self batch seen before = .ok (o, self')) :
    ViewsEnvEqSC self self' := by
  unfold parse.Input.recheck at h
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
  have hpsF := pooled_store_viewsEnvEq_sc hps
  have hf1 : ViewsEnvEqSC self self1 := viewsEnvEqSC_trans ⟨rfl, rfl⟩ hpsF
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨res, _⟩, _, h⟩
  cases res with
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1

private theorem settle_batch_views_len_sc {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hn : SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names)
    (hk : SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.settle_batch self dispatched batch = .ok (r, self')) :
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold parse.Input.settle_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, seen1, cc1, ok1, earl, pan⟩, hloop, h1⟩
  have hf1 := settle_batch_loop_viewsEnvEq_sc batch _ self _ _ _ _ _ _ _ _ _ _ _ hloop
  have finish : ∀ (s : parse.Input) (hr : ViewsEnvEqSC self1 s)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      (do
        let self2 ← parse.Input.release_batch s batch
        let (r0, c) ←
          core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1
            res self2.t
        Result.ok (r0, { self2 with t := c })) = .ok (r, self') →
      self'.views = self.views ∧
      sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
    intro s hr _ hm
    rcases bind_eq_ok hm with ⟨self2, hrel, hm⟩
    rcases bind_eq_ok hm with ⟨⟨_, _⟩, _, hm⟩
    rcases Prod.mk.inj (Result.ok_injective hm) with ⟨-, rfl⟩
    rcases viewsEnvEqSC_trans hf1 hr with ⟨hvS, heS⟩
    have hnS : SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names := by
      rw [heS]; exact hn
    have hkS : SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys := by
      rw [heS]; exact hk
    have hfnS : SessionArenaFlatOK s.env.names := by rw [heS]; exact hfn
    have hfkS : SessionArenaFlatOK s.env.name_keys := by rw [heS]; exact hfk
    obtain ⟨hv2, hln2⟩ := release_batch_views_len_sc hnS hkS hfnS hfkS hrel
    exact ⟨hv2.trans hvS, by rw [hln2, heS]⟩
  cases pan with
  | some _ => exact finish self1 (viewsEnvEqSC_refl self1) _ h1
  | none =>
    cases earl with
    | none =>
      cases ok1 with
      | true =>
        rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨⟨_, _⟩, _, h1⟩
          rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact finish self1 (viewsEnvEqSC_refl self1) _ h1
          · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
            exact finish self1 (viewsEnvEqSC_refl self1) _ h1
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self1 (viewsEnvEqSC_refl self1) _ h1
      | false =>
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        exact finish self1 (viewsEnvEqSC_refl self1) _ h1
    | some p =>
      rcases p with ⟨err_idx, err⟩
      rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨⟨_, self2⟩, hrc, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self2 (recheck_viewsEnvEq_sc hrc) _ h1
        · exact finish self1 (viewsEnvEqSC_refl self1) _ h1
      · exact finish self1 (viewsEnvEqSC_refl self1) _ h1

private theorem check_queued_with_order_views_len_sc (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold parse.Input.check_queued_with_order at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl⟩
  · unfold parse.Input.guarded at h
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hcall, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    unfold parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic
      parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once at hcall
    dsimp only at hcall
    rcases bind_eq_ok hcall with ⟨⟨rd, self2⟩, hdb, hcall⟩
    have hwf0 : SessionCoreWF { self with transaction_failed := true } := hwf
    obtain ⟨hn2, hk2, hfn2, hfk2, hv2, hln2⟩ :=
      dispatch_batch_views_len_sc w64 hwf0.1 hwf0.2.1 hfn hfk hdb
    cases rd with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
      exact ⟨hv2, hln2⟩
    | Ok _ =>
      obtain ⟨hv3, hln3⟩ := settle_batch_views_len_sc hn2 hk2 hfn2 hfk2 hcall
      exact ⟨hv3.trans hv2, hln3.trans hln2⟩

/-- Whole-`views` and `sessionArenaLen env.names` frame helper for `parse.Input.flush`. -/
theorem parse_input_flush_views_names_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.flush self = .ok (r, self')) :
    self'.views = self.views ∧ sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold Kernel.parse.Input.flush Kernel.parse.Input.flush_with_order at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hcq, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    obtain ⟨hv1, hln1⟩ := check_queued_with_order_views_len_sc w64 hwf hfn hfk hcq
    unfold Kernel.parse.transaction.Input.transaction_result at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h <;> (rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨hv1, hln1⟩)

/-! ## Section 5: `ModuleViews.register` Preservation and No-Write Equalities -/

private theorem clone_vec_u32_id_sc {v v' : alloc.vec.Vec Std.U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = .ok v') :
    v' = v := by
  unfold alloc.vec.CloneVec.clone at h
  rcases bind_eq_ok h with ⟨s', hs', h⟩
  have hspec := Aeneas.Std.Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone)
    (fun _ _ => rfl)
  rw [hs'] at hspec
  simp only [Aeneas.Std.WP.spec_ok] at hspec
  have hvEq := Result.ok_injective h
  subst hvEq
  cases v
  dsimp only at hspec
  subst hspec
  rfl

/-- `ModuleViews.register` preserves live and nested-frame bounds on `copies`, `copy_of`, and
`local`, preserves `minted`, leaves the whole view unchanged when `current = none`, and leaves
`copy_of`, `local`, and `minted` unchanged with `changed = false` when `display = n`. -/
theorem parse_views_register_inv
    {mv mv' : Kernel.parse.views.ModuleViews} {n display : Std.U32}
    {env1 : Kernel.env.Environment} {changed : Bool}
    {bound : Nat} {bounds : List Nat}
    (hcB : SessionCopiesEntriesBounded mv.copies bound)
    (hcF : SessionCopiesFrames mv.copies bounds)
    (hcoB : SessionMapValuesBounded mv.copy_of bound)
    (hcoF : SessionCopyOfFrames mv.copy_of bounds)
    (hlB : SessionMapValuesBounded mv.local bound)
    (hn : n.val < bound) (hdisp : display.val < bound)
    (h : Kernel.parse.views.ModuleViews.register mv n display env1 = .ok (changed, mv')) :
    SessionCopiesEntriesBounded mv'.copies bound ∧
    SessionCopiesFrames mv'.copies bounds ∧
    SessionMapValuesBounded mv'.copy_of bound ∧
    SessionCopyOfFrames mv'.copy_of bounds ∧
    SessionMapValuesBounded mv'.local bound ∧
    mv'.minted = mv.minted ∧
    (mv.current = none → changed = false ∧ mv' = mv) ∧
    (display = n →
      changed = false ∧ mv'.copy_of = mv.copy_of ∧ mv'.local = mv.local ∧ mv'.minted = mv.minted) := by
  unfold Kernel.parse.views.ModuleViews.register at h
  cases hcur : mv.current with
  | none =>
    simp only [hcur] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hcB, hcF, hcoB, hcoF, hlB, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | some current =>
    simp only [hcur] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨om, _, h⟩
    by_cases hdn : display = n
    · simp only [hdn, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨o1, hget, h⟩
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        refine ⟨hcB, hcF, hcoB, hcoF, hlB, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
        intro hnone; cases hnone
      | some copies0 =>
        rcases bind_eq_ok h with ⟨copies1, hclone, h⟩
        have hc1Eq : copies1 = copies0 := clone_vec_u32_id_sc hclone
        rw [hc1Eq] at h
        rcases bind_eq_ok h with ⟨b1, _, h⟩
        rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          refine ⟨hcB, hcF, hcoB, hcoF, hlB, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          intro hnone; cases hnone
        · rcases bind_eq_ok h with ⟨copies2, hpush, h⟩
          rcases bind_eq_ok h with ⟨m, hins, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          have hmem0 := storage_map_get_flat_none_mem lawfulEq_u32 hcB.1 hget
          have hvec0 : SessionCopiesVecBounded copies0 bound := hcB.2 (n, copies0) hmem0
          have hvec2 : SessionCopiesVecBounded copies2 bound := by
            intro c hc
            rw [vec_push_val_sc hpush, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hvec0 c hc
            · exact hn
          rcases storage_map_insert_pred_inv lawfulEq_u32 cloneId_u32 hcB hcF hvec2 hins with
            ⟨hcB', hcF'⟩
          refine ⟨hcB', hcF', hcoB, hcoF, hlB, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          intro hnone; cases hnone
    · simp only [hdn, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨o1, hget, h⟩
      rcases bind_eq_ok h with ⟨⟨rep1, copies0⟩, hcop0, h⟩
      have hvec0 : SessionCopiesVecBounded copies0 bound := by
        cases o1 with
        | none =>
          rcases bind_eq_ok hcop0 with ⟨_, _, hcop0⟩
          rcases bind_eq_ok hcop0 with ⟨_, _, hcop0⟩
          rcases bind_eq_ok hcop0 with ⟨b3, _, hcop0⟩
          rcases bind_eq_ok hcop0 with ⟨copies1, hc1, hcop0⟩
          rcases Prod.mk.inj (Result.ok_injective hcop0) with ⟨-, rfl⟩
          rcases if_eq_ok_sc hc1 with ⟨_, hc1⟩ | ⟨_, hc1⟩
          · rcases bind_eq_ok hc1 with ⟨y, hy, hc1⟩
            cases Result.ok_injective hc1
            simp only [lift] at hy
            cases Result.ok_injective hy
            intro c hc
            have hcEq : c = display := by
              simpa [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make,
                alloc.vec.Vec.val] using hc
            rw [hcEq]; exact hdisp
          · cases Result.ok_injective hc1
            intro c hc
            simp [alloc.vec.Vec.new] at hc
        | some existing =>
          rcases bind_eq_ok hcop0 with ⟨copies2, hclone, hcop0⟩
          rcases Prod.mk.inj (Result.ok_injective hcop0) with ⟨-, rfl⟩
          rw [clone_vec_u32_id_sc hclone]
          have hmem := storage_map_get_flat_none_mem lawfulEq_u32 hcB.1 hget
          exact hcB.2 (display, existing) hmem
      rcases bind_eq_ok h with ⟨copies1, hpush, h⟩
      have hvec1 : SessionCopiesVecBounded copies1 bound := by
        intro c hc
        rw [vec_push_val_sc hpush, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hvec0 c hc
        · exact hn
      rcases bind_eq_ok h with ⟨m, hinsC, h⟩
      rcases bind_eq_ok h with ⟨m1, hinsCo, h⟩
      rcases bind_eq_ok h with ⟨o2, _, h⟩
      rcases bind_eq_ok h with ⟨b2, _, h⟩
      rcases storage_map_insert_pred_inv lawfulEq_u32 cloneId_u32 hcB hcF hvec1 hinsC with
        ⟨hcB', hcF'⟩
      rcases storage_map_insert_pred_inv (P := fun (d : Std.U32) b => d.val < b)
          lawfulEq_u32 cloneId_u32 ⟨hcoB.2, hcoB.1⟩ hcoF hdisp hinsCo with
        ⟨hcoB', hcoF'⟩
      rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨m2, hinsL, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        have hlB' : SessionMapValuesBounded m2 bound := by
          have hpb := storage_map_insert_pred_bounded (P := fun d b => d.val < b)
            lawfulEq_u32 ⟨hlB.2, hlB.1⟩ hn hinsL
          exact ⟨hpb.2, hpb.1⟩
        refine ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hlB', rfl, ?_, fun heq => absurd heq hdn⟩
        intro hnone; cases hnone
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        refine ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hlB, rfl, ?_, fun heq => absurd heq hdn⟩
        intro hnone; cases hnone

/-- On the `display = n` branch of `ModuleViews.register`, `copies` is also unchanged whenever
`copies.get display` misses or returns a vector that already contains `n`. -/
theorem parse_views_register_eq_no_write
    {mv mv' : Kernel.parse.views.ModuleViews} {n display : Std.U32}
    {env1 : Kernel.env.Environment} {changed : Bool}
    (hcur : mv.current.isSome) (hdn : display = n)
    (hno :
      Kernel.storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket Std.U32)
        Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord mv.copies display = .ok none ∨
      ∃ vec,
        Kernel.storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
          core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket Std.U32)
          Kernel.PairU32VecU32.Insts.Leap_kernelStoragePageRecord mv.copies display = .ok (some vec) ∧
        core.slice.Slice.contains core.cmp.PartialEqU32 (alloc.vec.Vec.deref vec) n = .ok true)
    (h : Kernel.parse.views.ModuleViews.register mv n display env1 = .ok (changed, mv')) :
    changed = false ∧ mv'.copies = mv.copies ∧
    mv'.copy_of = mv.copy_of ∧ mv'.local = mv.local ∧ mv'.minted = mv.minted := by
  unfold Kernel.parse.views.ModuleViews.register at h
  cases hcurEq : mv.current with
  | none => simp [hcurEq] at hcur
  | some current =>
    simp only [hcurEq] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨om, _, h⟩
    simp only [hdn, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o1, hget, h⟩
    rcases hno with hnone | ⟨vec, hsome, hcont⟩
    · rw [hdn] at hnone
      rw [hnone] at hget
      cases Result.ok_injective hget
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [hdn] at hsome
      rw [hsome] at hget
      cases Result.ok_injective hget
      rcases bind_eq_ok h with ⟨copies1, hclone, h⟩
      have hc1Eq : copies1 = vec := clone_vec_u32_id_sc hclone
      rw [hc1Eq] at h
      rcases bind_eq_ok h with ⟨b1, hb1, h⟩
      rw [hcont] at hb1
      cases Result.ok_injective hb1
      simp only [↓reduceIte] at h
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 6: View and Transaction Suppliers -/

/-- `ModuleViews.clear_view` preserves `copies` and `copy_of` verbatim and resets `local` and
`minted` to empty maps bounded by any `b`. -/
theorem parse_views_clear_view_inv
    {mv mv' : Kernel.parse.views.ModuleViews} (b : Nat)
    (h : Kernel.parse.views.ModuleViews.clear_view mv = .ok mv') :
    mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧
    SessionMapValuesBounded mv'.local b ∧ SessionMapValuesBounded mv'.minted b := by
  unfold Kernel.parse.views.ModuleViews.clear_view at h
  rcases bind_eq_ok h with ⟨i, _, h⟩
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨m, hm, h⟩
    rcases bind_eq_ok h with ⟨m1, hm1, h⟩
    cases Result.ok_injective h
    have hl := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm).1
    have hmt := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm1).1
    exact ⟨rfl, rfl, ⟨hl.2, hl.1⟩, ⟨hmt.2, hmt.1⟩⟩
  · rcases bind_eq_ok h with ⟨i1, _, h⟩
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨m, hm, h⟩
      rcases bind_eq_ok h with ⟨m1, hm1, h⟩
      cases Result.ok_injective h
      have hl := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm).1
      have hmt := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm1).1
      exact ⟨rfl, rfl, ⟨hl.2, hl.1⟩, ⟨hmt.2, hmt.1⟩⟩
    · rcases bind_eq_ok h with ⟨m, hm, h⟩
      rcases bind_eq_ok h with ⟨m1, hm1, h⟩
      cases Result.ok_injective h
      have hl := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm).1
      have hmt := (storage_map_default_pred_inv (P := fun d n => d.val < n) (b := b) hm1).1
      exact ⟨rfl, rfl, ⟨hl.2, hl.1⟩, ⟨hmt.2, hmt.1⟩⟩

private theorem select_all_loop_mv_eq_sc
    (mv : Kernel.parse.views.ModuleViews) (t : Kernel.term.Terms) (env1 : Kernel.env.Environment) :
    ∀ (loc : Kernel.storage.Map Std.U32 Std.U32) (i : Std.Usize)
      (ranks : Option (alloc.vec.Vec Std.Usize))
      (res : _root_.Sum
        (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
          Kernel.parse.views.ModuleViews)
        (Kernel.parse.views.ModuleViews × Kernel.storage.Map Std.U32 Std.U32)),
      Kernel.parse.views.ModuleViews.select_all_loop mv t env1 loc i ranks = .ok res →
      (∀ r mv', res = .inl (r, mv') → mv' = mv) ∧
      (∀ mv' loc', res = .inr (mv', loc') → mv' = mv) := by
  partial_induct Kernel.parse.views.ModuleViews.select_all_loop
  intro loop ih loc i ranks res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨i1, _, h⟩
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r, ranks1⟩, _, h⟩
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨fun _ _ hEq => (by cases hEq; rfl), fun _ _ hEq => (by cases hEq)⟩
    | Ok val =>
      rcases bind_eq_ok h with ⟨loc1, _, h⟩
      rcases bind_eq_ok h with ⟨i2, _, h⟩
      exact ih loc1 i2 ranks1 res h
  · cases Result.ok_injective h
    exact ⟨fun _ _ hEq => (by cases hEq), fun _ _ hEq => (by cases hEq; rfl)⟩

/-- `ModuleViews.select_all` discharges `hcop` from `SessionCopiesEntriesBounded` and preserves
`copies`, `copy_of`, and `minted` verbatim. -/
theorem parse_views_select_all_copies_wf
    {mv mv' : Kernel.parse.views.ModuleViews} {t : Kernel.term.Terms}
    {env1 : Kernel.env.Environment} {bound : Nat}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hloc : SessionMapValuesBounded mv.local bound)
    (hcop : SessionCopiesEntriesBounded mv.copies bound)
    (h : Kernel.parse.views.ModuleViews.select_all mv t env1 = .ok (r, mv')) :
    SessionMapValuesBounded mv'.local bound ∧
    mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted := by
  have hwf := parse_views_select_all_session_wf hloc
    (session_copies_entries_bounded_to_values_bounded hcop) h
  unfold Kernel.parse.views.ModuleViews.select_all at h
  rcases bind_eq_ok h with ⟨loc0, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  rcases select_all_loop_mv_eq_sc mv t env1 loc0 0#usize none s hs with ⟨hinl, hinr⟩
  cases s with
  | inl p =>
    rcases p with ⟨r0, mv1⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    have hEq := hinl r0 mv1 rfl
    subst hEq
    exact ⟨hwf, rfl, rfl, rfl⟩
  | inr p =>
    rcases p with ⟨mv1, loc1⟩
    have hEq := hinr mv1 loc1 rfl
    rw [hEq] at h
    rcases bind_eq_ok h with ⟨i, _, h⟩
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hwf, rfl, rfl, rfl⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hwf, rfl, rfl, rfl⟩

private theorem env_replace_view_declaration_names_eq_sc
    {e e' : Kernel.env.Environment} {d : alloc.sync.Arc Kernel.env.Decl}
    (h : Kernel.env.Environment.replace_view_declaration e d = .ok e') :
    e'.names = e.names := by
  unfold Kernel.env.Environment.replace_view_declaration at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  rfl

private theorem restore_partial_loop_names_eq_sc :
    ∀ (iter : alloc.vec.drain.Drain (alloc.sync.Arc Kernel.env.Decl) alloc.alloc.Global)
      (e e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter e = .ok e' →
      e'.names = e.names := by
  partial_induct Kernel.parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih iter e e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h; rfl
  | some d =>
    rcases bind_eq_ok h with ⟨e1, hrep, h⟩
    exact (ih iter1 e1 e' h).trans (env_replace_view_declaration_names_eq_sc hrep)

private theorem module_views_restore_partial_eq_sc
    {mv mv' : Kernel.parse.views.ModuleViews} {e e' : Kernel.env.Environment}
    (h : Kernel.parse.views.ModuleViews.restore_partial_definitions mv e = .ok (mv', e')) :
    mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted ∧
    e'.names = e.names := by
  unfold Kernel.parse.views.ModuleViews.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨⟨iter, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨e2, hloop, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, restore_partial_loop_names_eq_sc iter e e2 hloop⟩

private theorem clear_checking_stores_views_names_eq_sc
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.transaction.Input.clear_checking_stores self = .ok self') :
    self'.views = self.views ∧ self'.env = self.env := by
  unfold Kernel.parse.transaction.Input.clear_checking_stores at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `parse.views.Input.refresh_context` leaves `views`, `env`, `clique`, and `names` unchanged. -/
theorem parse_views_refresh_context_views_env_eq
    {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    self'.views = self.views ∧ self'.env = self.env ∧
    self'.clique = self.clique ∧ self'.names = self.names := by
  unfold Kernel.parse.views.Input.refresh_context at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem clear_checking_stores_for_mask_views_names_eq_sc
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.transaction.Input.clear_checking_stores_for_mask self = .ok self') :
    self'.views = self.views ∧ self'.env = self.env := by
  unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at h
  rcases parse_views_refresh_context_views_env_eq h with ⟨hv, he, _, _⟩
  exact ⟨hv, he⟩

private theorem clear_dependencies_views_names_eq_sc
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.Input.clear_dependencies self = .ok self') :
    self'.views = self.views ∧ self'.env = self.env := by
  unfold Kernel.parse.Input.clear_dependencies at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem forget_fingerprints_views_names_eq_sc
    {self self' : Kernel.parse.Input}
    (h : Kernel.declaration.identical.Input.forget_fingerprints self = .ok self') :
    self'.views = self.views ∧ self'.env = self.env := by
  unfold Kernel.declaration.identical.Input.forget_fingerprints at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `parse.views.Input.restore_partial_definitions` preserves `views.{copies, copy_of, minted}`,
`env.names`, and `SessionViewsCopiesInv`. -/
theorem parse_views_restore_partial_definitions_copies_inv
    {self self' : Kernel.parse.Input} {bounds : List Nat}
    (hinv : SessionViewsCopiesInv self bounds)
    (h : Kernel.parse.views.Input.restore_partial_definitions self = .ok self') :
    SessionViewsCopiesInv self' bounds ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted ∧
    self'.env.names = self.env.names := by
  unfold Kernel.parse.views.Input.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨⟨mv, e⟩, hmv, h⟩
    rcases module_views_restore_partial_eq_sc hmv with ⟨hc, hco, hm, hen⟩
    rcases clear_checking_stores_for_mask_views_names_eq_sc h with ⟨hv', he'⟩
    have hc' : self'.views.copies = self.views.copies := by rw [hv']; exact hc
    have hco' : self'.views.copy_of = self.views.copy_of := by rw [hv']; exact hco
    have hm' : self'.views.minted = self.views.minted := by rw [hv']; exact hm
    have hen' : self'.env.names = self.env.names := by rw [he']; exact hen
    exact ⟨session_views_copies_inv_mono hc' hco' hm' (by rw [hen']) hinv,
      hc', hco', hm', hen'⟩
  · cases Result.ok_injective h
    exact ⟨hinv, rfl, rfl, rfl, rfl⟩

private theorem add_module_loop_eq_sc (imports : Slice Std.U32)
    (mv : Kernel.parse.views.ModuleViews) (modId : Std.U32) :
    ∀ (cl : alloc.vec.Vec Std.U64) (par : alloc.vec.Vec Std.U32) (i : Std.Usize)
      (res : Sum (Kernel.error_ast.Error Kernel.error.Diagnostic × Kernel.parse.views.ModuleViews)
        (Kernel.parse.views.ModuleViews × alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U32)),
      Kernel.parse.views.ModuleViews.add_module_loop imports mv modId cl par i = .ok res →
      match res with
      | .inl (_, mv') => mv' = mv
      | .inr (mv', _, _) => mv' = mv := by
  partial_induct Kernel.parse.views.ModuleViews.add_module_loop
  intro loop ih cl par i res h
  dsimp only at h
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      rfl
    | some _ =>
      rcases bind_eq_ok h with ⟨par1, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨i3, _, h⟩
      exact ih _ par1 i3 res h
  · cases Result.ok_injective h
    rfl

private theorem add_module_copies_eq_sc
    {mv mv' : Kernel.parse.views.ModuleViews} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.ModuleViews.add_module mv modId modName imports = .ok (r, mv')) :
    mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted := by
  unfold Kernel.parse.views.ModuleViews.add_module at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h1⟩
        have hsEq := add_module_loop_eq_sc imports mv modId _ _ 0#usize s hs
        cases s with
        | inl p =>
          rcases p with ⟨e0, mv1⟩
          dsimp only at hsEq h1
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, rfl⟩
          rw [hsEq]; exact ⟨rfl, rfl, rfl⟩
        | inr t =>
          rcases t with ⟨mv1, _, _⟩
          dsimp only at hsEq h1; subst hsEq
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩

private theorem select_partial_axioms_loop0_eq_sc (cur : Std.U32) (s : Str) :
    ∀ (iter : core.slice.iter.Iter (Std.U32 × Std.U32))
      (mv : Kernel.parse.views.ModuleViews) (e : Kernel.env.Environment)
      (r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic))
      (mv' : Kernel.parse.views.ModuleViews) (e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.select_partial_axioms_loop0 iter mv e cur s = .ok (r, mv', e') →
      mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted ∧
      e'.names = e.names := by
  partial_induct Kernel.parse.views.ModuleViews.select_partial_axioms_loop0
  intro loop ih iter mv e r mv' e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some p =>
    rcases p with ⟨mod0, disp0⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h1⟩
    cases r0 with
    | Err _ =>
      dsimp only at h1
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    | Ok _ =>
      dsimp only at h1
      rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases if_eq_ok_sc h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨r1, _, h2⟩
          cases r1 with
          | Err _ =>
            dsimp only at h2
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨-, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            dsimp only at h2
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases bind_eq_ok h2 with ⟨r2, _, h3⟩
            cases r2 with
            | Err _ =>
              dsimp only at h3
              rcases bind_eq_ok h3 with ⟨_, _, h3⟩
              rcases Prod.mk.inj (Result.ok_injective h3) with ⟨-, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl⟩
            | Ok _ =>
              dsimp only at h3
              rcases bind_eq_ok h3 with ⟨_, _, h3⟩
              rcases if_eq_ok_sc h3 with ⟨_, h3⟩ | ⟨_, h3⟩
              · rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨e2, hrep, h3⟩
                have hen1 := env_replace_view_declaration_names_eq_sc hrep
                rcases ih iter1 _ e2 r mv' e' h3 with ⟨gc, gco, gm, gen⟩
                exact ⟨gc, gco, gm, gen.trans hen1⟩
              · rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases Prod.mk.inj (Result.ok_injective h3) with ⟨-, hrest⟩
                rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, rfl, rfl⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl⟩

private theorem remove_last_module_copies_eq_sc
    {mv mv' : Kernel.parse.views.ModuleViews} {modId : Std.U32}
    (h : Kernel.parse.views.ModuleViews.remove_last_module mv modId = .ok mv') :
    mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted := by
  unfold Kernel.parse.views.ModuleViews.remove_last_module at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- `parse.views.Input.enter_module_view` discharges `hcop` from `SessionViewsCopiesInv`,
preserves `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, `env.written`, and
`SessionViewsCopiesInv`, and leaves `views.{copies, copy_of, minted}` and `env.names` unchanged. -/
theorem parse_views_enter_module_view_copies_wf
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (h : Kernel.parse.views.Input.enter_module_view self modId modName imports partial_axioms =
      .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    SessionViewsCopiesInv self' bounds ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted ∧
    self'.env.names = self.env.names := by
  rcases parse_views_enter_module_view_session_wf hwf hfn hfk
      (session_copies_entries_bounded_to_values_bounded hinv.1) h with
    ⟨hwf', hfn', hfk', hcl', hwr'⟩
  have hframe :
      self'.views.copies = self.views.copies ∧
      self'.views.copy_of = self.views.copy_of ∧
      self'.views.minted = self.views.minted ∧
      self'.env.names = self.env.names := by
    unfold Kernel.parse.views.Input.enter_module_view at h
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        cases s with
        | inr p =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          have hp : p.2 = self := by
            rcases if_eq_ok_sc hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · cases Result.ok_injective hs
            · rcases bind_eq_ok hs with ⟨_, _, hs⟩
              rcases if_eq_ok_sc hs with ⟨_, hs⟩ | ⟨_, hs⟩
              · cases Result.ok_injective hs
              · rcases bind_eq_ok hs with ⟨_, _, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                rfl
          rw [hp]; exact ⟨rfl, rfl, rfl, rfl⟩
        | inl _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩
          · rcases bind_eq_ok h with ⟨⟨r0, mv⟩, hadd, h⟩
            rcases add_module_copies_eq_sc hadd with ⟨hc0, hco0, hm0⟩
            cases r0 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              exact ⟨hc0, hco0, hm0, rfl⟩
            | Ok val =>
              rcases bind_eq_ok h with ⟨⟨r1, mv1, e⟩, hspa, h⟩
              unfold Kernel.parse.views.ModuleViews.select_partial_axioms at hspa
              rcases bind_eq_ok hspa with ⟨_, _, hspa⟩
              rcases bind_eq_ok hspa with ⟨_, _, hspa⟩
              rcases select_partial_axioms_loop0_eq_sc _ _ _ _ _ r1 mv1 e hspa with
                ⟨hc1, hco1, hm1, hen1⟩
              rcases bind_eq_ok h with ⟨⟨selected, c⟩, hand, h⟩
              have hmv2 : c.2.2.copies = self.views.copies ∧
                  c.2.2.copy_of = self.views.copy_of ∧
                  c.2.2.minted = self.views.minted := by
                unfold Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand
                rcases bind_eq_ok hand with ⟨⟨r_at, b_at, back⟩, hbr, hand⟩
                have hcEq : c.2.2 = back := by
                  cases b_at with
                  | true => rcases Prod.mk.inj (Result.ok_injective hand) with ⟨-, rfl⟩; rfl
                  | false => rcases Prod.mk.inj (Result.ok_injective hand) with ⟨-, rfl⟩; rfl
                rw [hcEq]
                cases r1 with
                | Err _ =>
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  exact ⟨hc1.trans hc0, hco1.trans hco0, hm1.trans hm0⟩
                | Ok _ =>
                  rcases bind_eq_ok hbr with ⟨⟨_, c1⟩, hcall, hbr⟩
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  unfold Kernel.parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
                  rcases bind_eq_ok hcall with ⟨⟨_, mv2⟩, hsel, hcall⟩
                  rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
                  unfold Kernel.parse.views.ModuleViews.select_all at hsel
                  rcases bind_eq_ok hsel with ⟨loc0, _, hsel⟩
                  rcases bind_eq_ok hsel with ⟨s0, hs0, hsel⟩
                  rcases select_all_loop_mv_eq_sc mv1 self.t e loc0 0#usize none s0 hs0 with
                    ⟨hinl0, hinr0⟩
                  cases s0 with
                  | inl p0 =>
                    rcases p0 with ⟨r0', mv2'⟩
                    rcases Prod.mk.inj (Result.ok_injective hsel) with ⟨-, rfl⟩
                    rw [hinl0 r0' mv2' rfl]
                    exact ⟨hc1.trans hc0, hco1.trans hco0, hm1.trans hm0⟩
                  | inr p0 =>
                    rcases p0 with ⟨mv2', loc1⟩
                    rw [hinr0 mv2' loc1 rfl] at hsel
                    rcases bind_eq_ok hsel with ⟨_, _, hsel⟩
                    rcases if_eq_ok_sc hsel with ⟨_, hsel⟩ | ⟨_, hsel⟩
                    · rcases bind_eq_ok hsel with ⟨_, _, hsel⟩
                      rcases bind_eq_ok hsel with ⟨_, _, hsel⟩
                      rcases Prod.mk.inj (Result.ok_injective hsel) with ⟨-, rfl⟩
                      exact ⟨hc1.trans hc0, hco1.trans hco0, hm1.trans hm0⟩
                    · rcases Prod.mk.inj (Result.ok_injective hsel) with ⟨-, rfl⟩
                      exact ⟨hc1.trans hc0, hco1.trans hco0, hm1.trans hm0⟩
              cases selected with
              | Ok _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
                · rcases bind_eq_ok h with ⟨self1, h1, h⟩
                  rcases bind_eq_ok h with ⟨self2, h2, h⟩
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                  rcases clear_checking_stores_for_mask_views_names_eq_sc h1 with ⟨hv1, he1⟩
                  rcases clear_dependencies_views_names_eq_sc h2 with ⟨hv2, he2⟩
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [hv2, hv1]; exact hmv2.1
                  · rw [hv2, hv1]; exact hmv2.2.1
                  · rw [hv2, hv1]; exact hmv2.2.2
                  · rw [he2, he1]; exact hen1
                · rcases bind_eq_ok h with ⟨self1, h1, h⟩
                  rcases bind_eq_ok h with ⟨self2, h2, h⟩
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                  rcases parse_views_refresh_context_views_env_eq h1 with ⟨hv1, he1, _, _⟩
                  rcases clear_dependencies_views_names_eq_sc h2 with ⟨hv2, he2⟩
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [hv2, hv1]; exact hmv2.1
                  · rw [hv2, hv1]; exact hmv2.2.1
                  · rw [hv2, hv1]; exact hmv2.2.2
                  · rw [he2, he1]; exact hen1
              | Err _ =>
                rcases bind_eq_ok h with ⟨⟨mv3, e1⟩, hres, h⟩
                rcases bind_eq_ok h with ⟨mv4, hrem, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                rcases module_views_restore_partial_eq_sc hres with ⟨hc3, hco3, hm3, hen3⟩
                rcases remove_last_module_copies_eq_sc hrem with ⟨hc4, hco4, hm4⟩
                exact ⟨(hc4.trans hc3).trans hmv2.1, (hco4.trans hco3).trans hmv2.2.1,
                  (hm4.trans hm3).trans hmv2.2.2, hen3.trans hen1⟩
  rcases hframe with ⟨hc', hco', hm', hen'⟩
  exact ⟨hwf', hfn', hfk', hcl', hwr',
    session_views_copies_inv_mono hc' hco' hm' (by rw [hen']) hinv,
    hc', hco', hm', hen'⟩

/-- `parse.views.Input.enter_root_view` discharges `hcop` from `SessionViewsCopiesInv`,
preserves `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, `env.written`, and
`SessionViewsCopiesInv`, and leaves `views.{copies, copy_of, minted}` and `env.names` unchanged. -/
theorem parse_views_enter_root_view_copies_wf
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (h : Kernel.parse.views.Input.enter_root_view self modId modName imports partial_axioms =
      .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    SessionViewsCopiesInv self' bounds ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted ∧
    self'.env.names = self.env.names := by
  unfold Kernel.parse.views.Input.enter_root_view at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl, hinv, rfl, rfl, rfl, rfl⟩
  | Ok _ =>
    rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hwf, hfn, hfk, rfl, rfl, hinv, rfl, rfl, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hem, h⟩
        rcases parse_views_enter_module_view_copies_wf hwf hfn hfk hinv hem with
          ⟨hwf1, hfn1, hfk1, hcl1, hwr1, hinv1, hc1, hco1, hm1, hen1⟩
        cases r1 with
        | Ok _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hwf1, hfn1, hfk1, hcl1, hwr1, hinv1, hc1, hco1, hm1, hen1⟩
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hwf1, hfn1, hfk1, hcl1, hwr1, hinv1, hc1, hco1, hm1, hen1⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hwf, hfn, hfk, rfl, rfl, hinv, rfl, rfl, rfl, rfl⟩

private theorem module_views_begin_copies_inv_sc
    {mv mv' : Kernel.parse.views.ModuleViews} {mark : Kernel.parse.views.ViewsMark}
    {curBound : Nat} {bounds : List Nat}
    (hcB : SessionCopiesEntriesBounded mv.copies curBound)
    (hcF : SessionCopiesFrames mv.copies bounds)
    (hcoB : SessionMapValuesBounded mv.copy_of curBound)
    (hcoF : SessionCopyOfFrames mv.copy_of bounds)
    (hmB : SessionMapValuesBounded mv.minted curBound)
    (h : Kernel.parse.views.ModuleViews.begin mv = .ok (mark, mv')) :
    SessionCopiesEntriesBounded mv'.copies curBound ∧
    SessionCopiesFrames mv'.copies (bounds ++ [curBound]) ∧
    SessionMapValuesBounded mv'.copy_of curBound ∧
    SessionCopyOfFrames mv'.copy_of (bounds ++ [curBound]) ∧
    SessionMapValuesBounded mv'.minted curBound := by
  unfold Kernel.parse.views.ModuleViews.begin at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m3, hm3, h⟩
  rcases bind_eq_ok h with ⟨m4, hm4, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  rcases storage_map_begin_pred_inv hcB hcF hm3 with ⟨hcB', hcF'⟩
  rcases storage_map_begin_pred_inv (P := fun (d : Std.U32) b => d.val < b) ⟨hcoB.2, hcoB.1⟩ hcoF hm4 with
    ⟨hcoB', hcoF'⟩
  exact ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hmB⟩

private theorem module_views_commit_copies_inv_sc
    {mv mv' : Kernel.parse.views.ModuleViews} {mark : Kernel.parse.views.ViewsMark}
    {curBound : Nat} {bs : List Nat} {b_top : Nat}
    (hcB : SessionCopiesEntriesBounded mv.copies curBound)
    (hcF : SessionCopiesFrames mv.copies (bs ++ [b_top]))
    (hcoB : SessionMapValuesBounded mv.copy_of curBound)
    (hcoF : SessionCopyOfFrames mv.copy_of (bs ++ [b_top]))
    (hmB : SessionMapValuesBounded mv.minted curBound)
    (h : Kernel.parse.views.ModuleViews.commit mv mark = .ok mv') :
    SessionCopiesEntriesBounded mv'.copies curBound ∧
    SessionCopiesFrames mv'.copies bs ∧
    SessionMapValuesBounded mv'.copy_of curBound ∧
    SessionCopyOfFrames mv'.copy_of bs ∧
    SessionMapValuesBounded mv'.minted curBound := by
  unfold Kernel.parse.views.ModuleViews.commit at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m3, hm3, h⟩
  rcases bind_eq_ok h with ⟨m4, hm4, h⟩
  rcases storage_map_commit_pred_inv hcB hcF hm3 with ⟨hcB', hcF'⟩
  rcases storage_map_commit_pred_inv (P := fun (d : Std.U32) b => d.val < b) ⟨hcoB.2, hcoB.1⟩ hcoF hm4 with
    ⟨hcoB', hcoF'⟩
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases parse_views_clear_view_inv curBound h with ⟨hcEq, hcoEq, _, hmB'⟩
      rw [hcEq, hcoEq]
      exact ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hmB'⟩
    · cases Result.ok_injective h
      exact ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hmB⟩
  · cases Result.ok_injective h
    exact ⟨hcB', hcF', ⟨hcoB'.2, hcoB'.1⟩, hcoF', hmB⟩

/-- `parse.transaction.Input.checkpoint_after_flush` extends `SessionViewsCopiesInv` with
`cp.names.val` on `Ok cp` and preserves `SessionViewsCopiesInv self' bounds` on `Err e`. -/
theorem parse_transaction_checkpoint_after_flush_copies_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      cp.views.current = self.views.current ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val ∧
      SessionViewsCopiesInv self' (bounds ++ [cp.names.val])) ∧
    (∀ e, r = .Err e → SessionViewsCopiesInv self' bounds) := by
  rcases parse_transaction_checkpoint_after_flush_session_wf w64 hwf hfn hfk h with
    ⟨hwf', hfn', hfk', hcl', hwr', hok⟩
  have hcopArms :
      (∀ cp, r = .Ok cp → SessionViewsCopiesInv self' (bounds ++ [cp.names.val])) ∧
      (∀ e, r = .Err e → SessionViewsCopiesInv self' bounds) := by
    unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun _ hEq => (by cases hEq), fun _ _ => hinv⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨t, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r1, e⟩, hbt, h⟩
      rcases env_begin_transaction_session_wf w64 hwf.1 hwf.2.1 hfn hfk
          hwf.2.2.2.2.2.2.2.1 hbt with
        ⟨_, _, _, _, hlenE, _, _, _, _, hokE⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨fun _ hEq => (by cases hEq),
          fun _ _ => session_views_copies_inv_mono (self := self)
            (self' := { self with t, env := e }) rfl rfl rfl (by dsimp only; rw [hlenE]) hinv⟩
      | Ok val1 =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨mark, mv⟩, hmvB, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        have hval1 : val1.val = sessionArenaLen e.names := (hokE val1 rfl).1
        refine ⟨fun cp hEq => ?_, fun _ hEq => (by cases hEq)⟩
        cases core.result.Result.Ok.inj hEq
        rcases hinv with ⟨hcB, hcF, hcoB, hcoF, hmB⟩
        rw [← hlenE] at hcB hcoB hmB
        have hres := module_views_begin_copies_inv_sc hcB hcF hcoB hcoF hmB hmvB
        simpa only [SessionViewsCopiesInv, hval1] using hres
  exact ⟨hwf', hfn', hfk', hcl', hwr',
    fun cp hcp =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := hok cp hcp
      ⟨h1, h2, h3, h4, h5, h6, hcopArms.1 cp hcp⟩,
    hcopArms.2⟩

/-- `parse.transaction.Input.checkpoint` extends `SessionViewsCopiesInv` with `cp.names.val` on
`Ok cp` and preserves `SessionViewsCopiesInv self' bounds` on `Err e`. -/
theorem parse_transaction_checkpoint_copies_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val ∧
      SessionViewsCopiesInv self' (bounds ++ [cp.names.val])) ∧
    (∀ e, r = .Err e → SessionViewsCopiesInv self' bounds) := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r0, self1⟩, hfl, h⟩
  rcases parse_input_flush_session_wf w64 hwf hfn hfk hfl with ⟨hwf1, hfn1, hfk1, hcl1, hwr1⟩
  rcases parse_input_flush_views_names_eq w64 hwf hfn hfk hfl with ⟨hv1, hln1⟩
  have hinv1 : SessionViewsCopiesInv self1 bounds :=
    session_views_copies_inv_mono (congrArg (·.copies) hv1) (congrArg (·.copy_of) hv1)
      (congrArg (·.minted) hv1) (by rw [hln1]) hinv
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hwf1, hfn1, hfk1, hcl1, hwr1, fun _ hEq => (by cases hEq), fun _ _ => hinv1⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases parse_transaction_checkpoint_after_flush_copies_inv w64 hwf1 hfn1 hfk1 hinv1 h with
      ⟨hwf2, hfn2, hfk2, hcl2, hwr2, hok2, herr2⟩
    exact ⟨hwf2, hfn2, hfk2, hcl2.trans hcl1, hwr2.trans hwr1,
      fun cp hcp =>
        let ⟨h1, h2, h3, _, h5, h6, h7⟩ := hok2 cp hcp
        ⟨h1, h2, h3, h5, h6, h7⟩,
      herr2⟩

/-- `parse.transaction.Input.commit_checkpoint` pops the top saved bound on `Ok ()` and preserves
`SessionViewsCopiesInv self' (bs ++ [b_top])` on `Err e`. -/
theorem parse_transaction_commit_checkpoint_copies_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat} {b_top : Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hinv : SessionViewsCopiesInv self (bs ++ [b_top]))
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (r = .Ok () → SessionViewsCopiesInv self' bs) ∧
    (∀ e, r = .Err e → SessionViewsCopiesInv self' (bs ++ [b_top])) := by
  rcases parse_transaction_commit_checkpoint_session_wf w64 hwf hfn hfk h with
    ⟨hwf', hfn', hfk', hcl', hwr'⟩
  have hcopArms :
      (r = .Ok () → SessionViewsCopiesInv self' bs) ∧
      (∀ e, r = .Err e → SessionViewsCopiesInv self' (bs ++ [b_top])) := by
    unfold Kernel.parse.transaction.Input.commit_checkpoint at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun hEq => (by cases hEq), fun _ _ => hinv⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨cm, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        have hp : (∃ e, p.1 = .Err e) ∧ p.2 = self := by
          rcases if_eq_ok_sc hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            rcases if_eq_ok_sc hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · rcases bind_eq_ok hs with ⟨e, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact ⟨⟨e, rfl⟩, rfl⟩
            · cases Result.ok_injective hs
          · cases Result.ok_injective hs
        rcases hp with ⟨⟨e, he⟩, hself⟩
        rw [he, hself]
        exact ⟨fun hEq => (by cases hEq), fun _ _ => hinv⟩
      | inl _ =>
        rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
        rcases parse_input_flush_views_names_eq w64 hwf hfn hfk hfl with ⟨hv1, hln1⟩
        have hinv1 : SessionViewsCopiesInv self1 (bs ++ [b_top]) :=
          session_views_copies_inv_mono (congrArg (·.copies) hv1) (congrArg (·.copy_of) hv1)
            (congrArg (·.minted) hv1) (by rw [hln1]) hinv
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨fun hEq => (by cases hEq), fun _ _ => hinv1⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨self2, hself2, h⟩
          have hinv2 : SessionViewsCopiesInv self2 (bs ++ [b_top]) := by
            rcases if_eq_ok_sc hself2 with ⟨_, hself2⟩ | ⟨_, hself2⟩
            · exact (parse_views_restore_partial_definitions_copies_inv hinv1 hself2).1
            · cases Result.ok_injective hself2; exact hinv1
          rcases bind_eq_ok h with ⟨e, he, h⟩
          rcases bind_eq_ok h with ⟨im, _, h⟩
          rcases bind_eq_ok h with ⟨im1, _, h⟩
          rcases bind_eq_ok h with ⟨im2, _, h⟩
          rcases bind_eq_ok h with ⟨mv, hmvC, h⟩
          have hen : e.names = self2.env.names := (env_commit_transaction_session_wf he).1
          rcases hinv2 with ⟨hcB2, hcF2, hcoB2, hcoF2, hmB2⟩
          have hmvInv := module_views_commit_copies_inv_sc hcB2 hcF2 hcoB2 hcoF2 hmB2 hmvC
          have hinvMid : SessionViewsCopiesInv
              { self2 with env := e, names := im, levels := im1, exprs := im2, views := mv } bs := by
            simpa only [SessionViewsCopiesInv, hen] using hmvInv
          rcases bind_eq_ok h with ⟨self3, hself3, h⟩
          have hf3 : self3.views = mv ∧ self3.env = e := by
            rcases if_eq_ok_sc hself3 with ⟨_, hself3⟩ | ⟨_, hself3⟩
            · rcases bind_eq_ok hself3 with ⟨self4, hcd, hself3⟩
              rcases clear_dependencies_views_names_eq_sc hcd with ⟨hv4, he4⟩
              rcases parse_views_refresh_context_views_env_eq hself3 with ⟨hv3, he3, _, _⟩
              exact ⟨hv3.trans hv4, he3.trans he4⟩
            · cases Result.ok_injective hself3
              exact ⟨rfl, rfl⟩
          have hinv3 : SessionViewsCopiesInv self3 bs :=
            session_views_copies_inv_mono (congrArg (·.copies) hf3.1) (congrArg (·.copy_of) hf3.1)
              (congrArg (·.minted) hf3.1) (by rw [hf3.2]) hinvMid
          rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨fun _ => hinv3, fun _ hEq => by cases hEq⟩
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨fun _ => hinv3, fun _ hEq => by cases hEq⟩
  exact ⟨hwf', hfn', hfk', hcl', hwr', hcopArms.1, hcopArms.2⟩

/-- `ModuleViews.rollback` supplies `hcop` unconditionally at `b_top`, clears `minted`, restores
live bounds at `b_top`, and preserves outer frames `bs`. -/
theorem parse_views_module_views_rollback_copies_wf
    {mv mv' : Kernel.parse.views.ModuleViews} {t : Kernel.term.Terms}
    {e : Kernel.env.Environment} {mark : Kernel.parse.views.ViewsMark}
    {bs : List Nat} {b_top : Nat}
    (hcF : SessionCopiesFrames mv.copies (bs ++ [b_top]))
    (hcoF : SessionCopyOfFrames mv.copy_of (bs ++ [b_top]))
    (h : Kernel.parse.views.ModuleViews.rollback mv t e mark = .ok mv') :
    SessionMapValuesBounded mv'.local b_top ∧
    SessionCopiesEntriesBounded mv'.copies b_top ∧
    SessionCopiesFrames mv'.copies bs ∧
    SessionMapValuesBounded mv'.copy_of b_top ∧
    SessionCopyOfFrames mv'.copy_of bs ∧
    SessionMapValuesBounded mv'.minted b_top := by
  unfold Kernel.parse.views.ModuleViews.rollback at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m3, hm3, h⟩
  rcases bind_eq_ok h with ⟨m4, hm4, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨self1, hclr, h⟩
  rcases storage_map_rollback_pred_inv lawfulEq_u32 hcF hm3 with ⟨hcB', hcF'⟩
  rcases storage_map_rollback_pred_inv (P := fun (d : Std.U32) b => d.val < b)
      lawfulEq_u32 hcoF hm4 with ⟨hcoB', hcoF'⟩
  rcases parse_views_clear_view_inv b_top hclr with ⟨hcEq, hcoEq, hl1, hm1⟩
  have hcB1 : SessionCopiesEntriesBounded self1.copies b_top := by rw [hcEq]; exact hcB'
  have hcF1 : SessionCopiesFrames self1.copies bs := by rw [hcEq]; exact hcF'
  have hcoB1 : SessionMapValuesBounded self1.copy_of b_top := by
    rw [hcoEq]; exact ⟨hcoB'.2, hcoB'.1⟩
  have hcoF1 : SessionCopyOfFrames self1.copy_of bs := by rw [hcoEq]; exact hcoF'
  rcases if_eq_ok_sc h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨⟨r, self2⟩, hsel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    rcases parse_views_select_all_copies_wf hl1 hcB1 hsel with ⟨hl2, hc2, hco2, hm2⟩
    refine ⟨hl2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc2]; exact hcB1
    · rw [hc2]; exact hcF1
    · rw [hco2]; exact hcoB1
    · rw [hco2]; exact hcoF1
    · rw [hm2]; exact hm1
  · cases Result.ok_injective h
    exact ⟨hl1, hcB1, hcF1, hcoB1, hcoF1, hm1⟩

/-- `parse.transaction.Input.rollback` replacing only `hcop` by
`SessionViewsCopiesInv self (bs ++ [cp.names.val])`, carrying every other lifecycle premise and
output and explicitly exposing both `Err` and `Ok` arms. -/
theorem parse_transaction_rollback_copies_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hpos : 0 < cp.names.val) (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hni : SessionMapRollbackBounded self.env.name_intern cp.names.val)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (him : SessionIndexMapRollbackBounded self.names cp.names.val)
    (hinv : SessionViewsCopiesInv self (bs ++ [cp.names.val]))
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.env.written = self.env.written ∧
    (∀ e, r = .Err e → self' = self ∧ SessionViewsCopiesInv self' (bs ++ [cp.names.val])) ∧
    (r = .Ok () →
      sessionArenaLen self'.env.names = cp.names.val ∧
      self'.clique = none ∧
      SessionViewsCopiesInv self' bs) := by
  have hcop : cp.views.current.isSome →
      ∀ copies',
        Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 self.views.copies = .ok copies' →
        SessionCopiesValuesBounded copies' cp.names.val :=
    fun _ _ hrb => storage_map_rollback_copies_values_bounded hinv.2.1 hrb
  rcases parse_transaction_rollback_session_wf w64 hwf hfn hfk hpos hle hni hcni him hcop h with
    ⟨hwf', hfn', hfk', hwr', herr, hok⟩
  have hinvOk : r = .Ok () → SessionViewsCopiesInv self' bs := by
    intro hrok
    unfold Kernel.parse.transaction.Input.rollback at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, _⟩
      cases hrok
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨self1, hcs, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨self2, hff, h⟩
      rcases bind_eq_ok h with ⟨e, he, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨mv, hmv, h⟩
      rcases bind_eq_ok h with ⟨self3, hrc, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      rcases clear_checking_stores_views_names_eq_sc hcs with ⟨hv1, he1⟩
      rcases forget_fingerprints_views_names_eq_sc hff with ⟨hv2, he2⟩
      rcases parse_views_refresh_context_views_env_eq hrc with ⟨hv3, he3, _, _⟩
      have hviews2 : self2.views = self.views := hv2.trans hv1
      have hlenE : sessionArenaLen e.names = cp.names.val := by
        have hen2 : self2.env = self.env := he2.trans he1
        rw [hen2] at he
        exact (env_rollback_transaction_session_wf w64 hwf.1 hwf.2.1 hfn hfk hwf.2.2.1
          hpos hle hni hcni he).2.2.2.2.1
      rw [hviews2] at hmv
      rcases parse_views_module_views_rollback_copies_wf hinv.2.1 hinv.2.2.2.1 hmv with
        ⟨_, hcB', hcF', hcoB', hcoF', hmB'⟩
      have hlen3 : sessionArenaLen self3.env.names = cp.names.val := by
        rw [he3]; exact hlenE
      simpa only [SessionViewsCopiesInv, hlen3, hv3] using
        (⟨hcB', hcF', hcoB', hcoF', hmB'⟩ :
          SessionCopiesEntriesBounded mv.copies cp.names.val ∧
          SessionCopiesFrames mv.copies bs ∧
          SessionMapValuesBounded mv.copy_of cp.names.val ∧
          SessionCopyOfFrames mv.copy_of bs ∧
          SessionMapValuesBounded mv.minted cp.names.val)
  exact ⟨hwf', hfn', hfk', hwr',
    fun e he => let hEq := herr e he; ⟨hEq, hEq ▸ hinv⟩,
    fun hrok =>
      let ⟨h1, h2⟩ := hok hrok
      ⟨h1, h2, hinvOk hrok⟩⟩

end LeapRefinement.Reader

