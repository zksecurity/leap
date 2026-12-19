module

public import Kernel
public import KernelModel.Collections
public import KernelModel.BigUint
public import KernelModel.Std
public import KernelModel.StdExtra
public import LeapRefinement.Fixpoint

/-!
# Algebraic Laws for Linked `KernelModel` Host/Stdlib Definitions

Pin-independent algebraic specifications for the pure stdlib models linked into `Kernel`
(`Option`, `Result`, `mem::take`, `Str`, `Vec`/`Slice`/`SmallVec`, `HashMap`, `HashSet`,
and `BigUint`). Has no dependency on `EndStatement`.
-/

@[expose] public section


open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel KernelModel Leap.Refinement.Fixpoint

namespace Leap.Refinement.Models

/-! ### PartialEq / EqSpec / BorrowSpec helpers -/

/-- Partial equality specification: Rust `PartialEq::eq` returns `ok (decide (x = y))`. -/
def PartialEqSpec {T : Type _} (pe : core.cmp.PartialEq T T) : Prop :=
  ∀ x y : T, pe.eq x y = ok (@decide (x = y) (Classical.propDecidable _))

theorem eqSpec_of_partialEq {T : Type _} (eqT : core.cmp.Eq T)
    (h : PartialEqSpec eqT.partialEqInst) : EqSpec eqT :=
  h

theorem u32_partialEq_spec : PartialEqSpec core.cmp.PartialEqU32 := by
  classical
  intro x y
  simp [core.cmp.impls.PartialEqU32.eq]

theorem u64_partialEq_spec : PartialEqSpec core.cmp.PartialEqU64 := by
  classical
  intro x y
  simp [core.cmp.impls.PartialEqU64.eq]

theorem usize_partialEq_spec : PartialEqSpec core.cmp.PartialEqUsize := by
  classical
  intro x y
  simp [core.cmp.impls.PartialEqUsize.eq]

theorem str_partialEq_spec (x y : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq x y = ok (decide (x = y)) := by
  cases x; cases y
  simp [Str.Insts.CoreCmpPartialEqStr.eq]

theorem option_eq_spec {T : Type _} (pe : core.cmp.PartialEq T T)
    (h : PartialEqSpec pe) (x y : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq pe x y = ok (@decide (x = y) (Classical.propDecidable _)) := by
  classical
  cases x with
  | none =>
    cases y <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some a =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some b =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
      rw [h a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]

theorem option_eq_u32_spec (x y : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y =
      ok (decide (x = y)) := by
  classical
  have h := option_eq_spec core.cmp.PartialEqU32 u32_partialEq_spec x y
  rw [h]
  by_cases hxy : x = y <;> simp [hxy]

theorem option_partial_cmp_spec {T : Type _} (po : core.cmp.PartialOrd T T)
    (cmpT : T → T → Ordering)
    (h : ∀ x y : T, po.partial_cmp x y = ok (some (cmpT x y))) (x y : Option T) :
    core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp po x y =
      ok (some (match x, y with
        | none, none => .eq
        | none, some _ => .lt
        | some _, none => .gt
        | some a, some b => cmpT a b)) := by
  cases x <;> cases y <;> simp [core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp, h]

/-! ### `core.mem`, `core.option`, `core.result` algebraic laws -/

theorem mem_take_spec {T : Type _} (d : core.default.Default T) (x defVal : T)
    (hdef : d.default = ok defVal) :
    core.mem.take d x = ok (x, defVal) := by
  simp [core.mem.take, hdef]

theorem mem_drop_spec {T : Type _} (x : T) :
    core.mem.drop x = ok () := rfl

theorem option_replace_spec {T : Type _} (x : Option T) (v : T) :
    core.option.Option.replace x v = ok (x, some v) := rfl

theorem option_as_ref_spec {T : Type _} (x : Option T) :
    core.option.Option.as_ref x = ok x := rfl

theorem option_default_spec (T : Type _) :
    core.option.Option.Insts.CoreDefaultDefault.default T = ok none := rfl

theorem option_or_spec {T : Type _} (x y : Option T) :
    core.option.Option.or x y = ok (match x with | some a => some a | none => y) := by
  cases x <;> rfl

theorem option_is_none_spec {T : Type _} (x : Option T) :
    core.option.Option.is_none0Mut1T0 x = x.isNone := by
  cases x <;> rfl

theorem option_is_some_spec {T : Type _} (x : Option T) :
    core.option.Option.is_some0Mut1T0 x = x.isSome := by
  cases x <;> rfl

theorem result_is_err_spec {T E : Type _} (r : core.result.Result T E) :
    core.result.Result.is_err r = ok (match r with | .Ok _ => false | .Err _ => true) := by
  cases r <;> rfl

theorem result_ok_spec {T E : Type _} (r : core.result.Result T E) :
    core.result.Result.ok r = ok (match r with | .Ok x => some x | .Err _ => none) := by
  cases r <;> rfl

theorem result_as_ref_spec {T E : Type _} (r : core.result.Result T E) :
    core.result.Result.as_ref r = ok r := by
  cases r <;> rfl

/-! ### `Slice` / `Vec` / `SmallVec` helpers -/

theorem slice_get_usize_spec {α : Type _} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

theorem slice_index_val {α : Type _} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) :
    ∃ hlt : i.val < s.val.length, x = s.val[i.val]'hlt := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · next v hv =>
    obtain ⟨hlt, hxv⟩ := List.getElem?_eq_some_iff.mp hv
    simp only [ok.injEq] at h
    exact ⟨hlt, h.symm.trans hxv.symm⟩

theorem vec_index_val {α : Type _} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index_usize v i = ok x) :
    ∃ hlt : i.val < v.val.length, x = v.val[i.val]'hlt := by
  simp only [alloc.vec.Vec.index_usize] at h
  split at h
  · simp at h
  · next y hy =>
    obtain ⟨hlt, hxy⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [ok.injEq] at h
    exact ⟨hlt, h.symm.trans hxy.symm⟩

theorem vec_push_val {α : Type _} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [ok.injEq] at h
    rw [← h]
    simp [List.concat_eq_append]
  · simp at h

theorem smallvec_len_spec {A T : Type _} (arr : smallvec.Array A T) (v : smallvec.SmallVec A T) :
    smallvec.SmallVec.len arr v = ok v.data.len := rfl

theorem smallvec_is_empty_spec {A T : Type _} (arr : smallvec.Array A T) (v : smallvec.SmallVec A T) :
    smallvec.SmallVec.is_empty arr v = ok v.data.val.isEmpty := by
  simp [smallvec.SmallVec.is_empty]

theorem smallvec_clear_spec {A T : Type _} (arr : smallvec.Array A T) (v : smallvec.SmallVec A T) :
    ∃ v', smallvec.SmallVec.clear arr v = ok v' ∧ v'.data.val = [] := by
  refine ⟨⟨alloc.vec.Vec.new T⟩, ?_, rfl⟩
  simp [smallvec.SmallVec.clear]

/-! ### `HashMap` algebraic laws -/

/-- Exact lookup specification for `HashMap.get` under identity borrow and lawful `Eq`. -/
theorem hashMap_get_spec {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    std.collections.hash.map.HashMap.get eqK hashK build ⟨fun x => ok x⟩ hashK eqK m k =
      ok (m.contents.lookup k) := by
  simp only [std.collections.hash.map.HashMap.get, search_identity eqK hEq, bind_ok, FiniteMap.lookup]

/-- Exact lookup specification for `HashMap.get` under a general lawful `BorrowSpec`. -/
theorem hashMap_get_borrow_spec {K V S A Q H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (borrow : core.borrow.Borrow K Q) (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (view : K → Q) (hB : BorrowSpec borrow eqQ view)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get eqK hashK build borrow hashQ eqQ m q =
      ok ((m.contents.entries.find? (fun p => @decide (view p.1 = q) (Classical.propDecidable _))).map Prod.snd) := by
  simp only [std.collections.hash.map.HashMap.get, search_spec borrow eqQ view hB, bind_ok]

/-- `HashMap.contains_key` agrees with `(m.contents.lookup k).isSome`. -/
theorem hashMap_contains_key_spec {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    std.collections.hash.map.HashMap.contains_key eqK hashK build ⟨fun x => ok x⟩ hashK eqK m k =
      ok (m.contents.lookup k).isSome := by
  simp only [std.collections.hash.map.HashMap.contains_key, search_identity eqK hEq, bind_ok,
    FiniteMap.lookup, Option.isSome_map]

/-- `HashMap.is_empty` agrees with `m.contents.entries.isEmpty`. -/
theorem hashMap_is_empty_spec {K V S A : Type _} (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.is_empty m = ok m.contents.entries.isEmpty := by
  simp [std.collections.hash.map.HashMap.is_empty]

/-- `HashMap.default` yields the empty `FiniteMap` (every lookup is `none`). -/
theorem hashMap_default_spec {K V S : Type _} (dS : core.default.Default S) {s0 : S}
    (hdS : dS.default = ok s0) :
    ∃ m, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V dS = ok m ∧
      m.contents = FiniteMap.empty ∧ ∀ k, m.contents.lookup k = none := by
  refine ⟨⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩, ?_, rfl, ?_⟩
  · simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default, hdS]
  · intro k; simp [FiniteMap.lookup, FiniteMap.empty]

/-- `HashMap.insert` returns the prior value and updates lookup at `k` while preserving all `q ≠ k`. -/
theorem hashMap_insert_spec {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m m' : std.collections.hash.map.HashMap K V S A)
    (k : K) (v : V) (prev : Option V)
    (hins : std.collections.hash.map.HashMap.insert eqK hashK build m k v = ok (prev, m')) :
    prev = m.contents.lookup k ∧
    m'.contents.lookup k = some v ∧
    ∀ q, q ≠ k → m'.contents.lookup q = m.contents.lookup q := by
  classical
  simp only [std.collections.hash.map.HashMap.insert, search_identity eqK hEq, bind_ok] at hins
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = k)) = found at hins
  cases found with
  | none =>
    simp only [withContents] at hins
    split at hins
    · simp only [bind_ok, ok.injEq, Prod.mk.injEq] at hins
      rcases hins with ⟨hprev, hm'⟩
      subst hm'
      exact ⟨by simp [FiniteMap.lookup, hf, hprev], FiniteMap.lookup_put_same _ _ _,
        fun q hq => FiniteMap.lookup_put_other _ _ _ _ hq⟩
    · simp at hins
  | some p =>
    have hk : p.1 = k := find_key _ _ _ hf
    simp only [hk, withContents] at hins
    split at hins
    · simp only [bind_ok, ok.injEq, Prod.mk.injEq] at hins
      rcases hins with ⟨hprev, hm'⟩
      subst hm'
      exact ⟨by simp [FiniteMap.lookup, hf, hprev], FiniteMap.lookup_put_same _ _ _,
        fun q hq => FiniteMap.lookup_put_other _ _ _ _ hq⟩
    · simp at hins

/-- `HashMap.remove` returns the prior value, clears `k`, and preserves all `q ≠ k`. -/
theorem hashMap_remove_spec {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    ∃ m', std.collections.hash.map.HashMap.remove eqK hashK build ⟨fun x => ok x⟩ hashK eqK m k =
        ok (m.contents.lookup k, m') ∧
      m'.contents.lookup k = none ∧
      ∀ q, q ≠ k → m'.contents.lookup q = m.contents.lookup q := by
  classical
  simp only [std.collections.hash.map.HashMap.remove, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = k)) = found
  cases found with
  | none =>
    refine ⟨m, ?_, ?_, fun _ _ => rfl⟩
    · simp [FiniteMap.lookup, hf]
    · simp [FiniteMap.lookup, hf]
  | some p =>
    rcases p with ⟨key, val⟩
    have hk : key = k := find_key _ _ _ hf
    subst hk
    refine ⟨⟨m.contents.erase key,
        Nat.le_trans (List.length_filter_le _ _) m.sizeBound⟩, ?_, ?_, ?_⟩
    · simp [FiniteMap.lookup, hf]
    · exact FiniteMap.lookup_erase_same _ _
    · intro q hq; exact FiniteMap.lookup_erase_other _ _ _ hq

/-- Helper: cloning entries with identity `Clone` returns the exact entry list. -/
theorem cloneEntries_id {K V : Type _} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hck : ∀ k, ck.clone k = ok k) (hcv : ∀ v, cv.clone v = ok v) (xs : List (K × V)) :
    cloneEntries ck cv xs = ok xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    simp [cloneEntries, hck, hcv, ih]

/-- `HashMap.clone` with identity `Clone` preserves exact map contents and every lookup. -/
theorem hashMap_clone_spec {K V S A : Type _}
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hck : ∀ k, ck.clone k = ok k) (hcv : ∀ v, cv.clone v = ok v)
    (m : std.collections.hash.map.HashMap K V S A) :
    ∃ m', std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca m = ok m' ∧
      m'.contents = m.contents ∧ ∀ k, m'.contents.lookup k = m.contents.lookup k := by
  have hle : m.contents.entries.length ≤ Usize.max := map_size_bound m
  refine ⟨⟨m.contents, hle⟩, ?_, rfl, fun _ => rfl⟩
  simp [std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone,
    cloneEntries_id ck cv hck hcv, clonedContents, m.contents.unique, hle]

/-! ### `HashSet` algebraic laws -/

/-- Membership view of a `HashSet`. -/
def hashSetMem {T S A : Type _} (s : std.collections.hash.set.HashSet T S A) (x : T) : Prop :=
  (s.map.contents.lookup x).isSome = true

theorem hashSet_contains_spec {T S A H : Type _}
    (eqT : core.cmp.Eq T) (hashT : core.hash.Hash T) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqT) (s : std.collections.hash.set.HashSet T S A) (x : T) :
    std.collections.hash.set.HashSet.contains eqT hashT build ⟨fun a => ok a⟩ hashT eqT s x =
      ok (s.map.contents.lookup x).isSome := by
  simp only [std.collections.hash.set.HashSet.contains, search_identity eqT hEq, bind_ok,
    FiniteMap.lookup, Option.isSome_map]

theorem hashSet_insert_spec {T S A H : Type _}
    (eqT : core.cmp.Eq T) (hashT : core.hash.Hash T) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqT) (s s' : std.collections.hash.set.HashSet T S A)
    (x : T) (fresh : Bool)
    (hins : std.collections.hash.set.HashSet.insert eqT hashT build s x = ok (fresh, s')) :
    fresh = (s.map.contents.lookup x).isNone ∧
    hashSetMem s' x ∧
    ∀ y, y ≠ x → (hashSetMem s' y ↔ hashSetMem s y) := by
  simp only [std.collections.hash.set.HashSet.insert] at hins
  obtain ⟨⟨prev, m'⟩, hm, hrest⟩ := bind_eq_ok hins
  change ok (prev.isNone, ⟨m'⟩) = ok (fresh, s') at hrest
  rw [ok.injEq, Prod.mk.injEq] at hrest
  rcases hrest with ⟨hfr, hs'⟩
  subst hs'
  obtain ⟨hprev, hsame, hother⟩ := hashMap_insert_spec eqT hashT build hEq s.map m' x () prev hm
  refine ⟨by simp [← hfr, hprev], by simp [hashSetMem, hsame], fun y hy => by simp [hashSetMem, hother y hy]⟩

theorem hashSet_remove_spec {T S A H : Type _}
    (eqT : core.cmp.Eq T) (hashT : core.hash.Hash T) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqT) (s : std.collections.hash.set.HashSet T S A) (x : T) :
    ∃ s', std.collections.hash.set.HashSet.remove eqT hashT build ⟨fun a => ok a⟩ hashT eqT s x =
        ok ((s.map.contents.lookup x).isSome, s') ∧
      ¬ hashSetMem s' x ∧
      ∀ y, y ≠ x → (hashSetMem s' y ↔ hashSetMem s y) := by
  obtain ⟨m', hrm, hnone, hother⟩ := hashMap_remove_spec eqT hashT build hEq s.map x
  refine ⟨⟨m'⟩, ?_, by simp [hashSetMem, hnone], fun y hy => by simp [hashSetMem, hother y hy]⟩
  simp only [std.collections.hash.set.HashSet.remove, hrm, bind_ok]
  rfl

theorem hashSet_default_spec {T S : Type _} (dS : core.default.Default S) {s0 : S}
    (hdS : dS.default = ok s0) :
    ∃ s, std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default T dS = ok s ∧
      ∀ x, ¬ hashSetMem s x := by
  obtain ⟨m, hm, _, hlu⟩ := hashMap_default_spec (K := T) (V := Unit) dS hdS
  refine ⟨⟨m⟩, ?_, fun x => by simp [hashSetMem, hlu]⟩
  simp [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default, hm]

theorem hashSet_clone_spec {T S A : Type _}
    (ct : core.clone.Clone T) (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hct : ∀ x, ct.clone x = ok x)
    (s : std.collections.hash.set.HashSet T S A) :
    ∃ s', std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone ct cs ca s = ok s' ∧
      ∀ x, hashSetMem s' x ↔ hashSetMem s x := by
  obtain ⟨m', hm', _, hlu⟩ := hashMap_clone_spec ct
    { clone := fun x => ok x, clone_from := fun _ source => ok source }
    cs ca hct (fun _ => rfl) s.map
  refine ⟨⟨m'⟩, ?_, fun x => by simp [hashSetMem, hlu]⟩
  simp only [std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone, hm', bind_ok]

/-! ### `BigUint` algebraic laws -/

theorem bigUint_zero_val :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero = ok ⟨0⟩ := rfl

theorem bigUint_one_val :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one = ok ⟨1⟩ := rfl

theorem bigUint_is_zero_iff (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero a = ok (decide (a.val = 0)) := rfl

theorem bigUint_is_one_iff (a : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.is_one a = ok (decide (a.val = 1)) := rfl

theorem bigUint_from_u32_val (a : U32) :
    num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from a = ok ⟨a.val⟩ := rfl

theorem bigUint_from_u64_val (a : U64) :
    num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from a = ok ⟨a.val⟩ := rfl

theorem bigUint_mul_val (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul a b = ok ⟨a.val * b.val⟩ := rfl

theorem bigUint_shl_val (a : num_bigint.biguint.BigUint) (b : U32) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl a b = ok ⟨a.val * 2 ^ b.val⟩ := rfl

theorem bigUint_sub_ok_iff (a b c : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub a b = ok c ↔
      b.val ≤ a.val ∧ c.val = a.val - b.val := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub]
  split
  · next h =>
    constructor
    · intro heq; simp at heq; exact ⟨h, by rw [← heq]⟩
    · rintro ⟨_, hc⟩; cases c; simp at hc; subst hc; rfl
  · next h =>
    constructor
    · intro heq; simp at heq
    · rintro ⟨hle, _⟩; exact absurd hle h

theorem bigUint_div_ok_iff (a b c : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div a b = ok c ↔
      b.val ≠ 0 ∧ c.val = a.val / b.val := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div]
  split
  · next h =>
    constructor
    · intro heq; simp at heq
    · rintro ⟨hne, _⟩; exact absurd h hne
  · next h =>
    constructor
    · intro heq; simp at heq; exact ⟨h, by rw [← heq]⟩
    · rintro ⟨_, hc⟩; cases c; simp at hc; subst hc; rfl

theorem bigUint_rem_ok_iff (a b c : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem a b = ok c ↔
      b.val ≠ 0 ∧ c.val = a.val % b.val := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem]
  split
  · next h =>
    constructor
    · intro heq; simp at heq
    · rintro ⟨hne, _⟩; exact absurd h hne
  · next h =>
    constructor
    · intro heq; simp at heq; exact ⟨h, by rw [← heq]⟩
    · rintro ⟨_, hc⟩; cases c; simp at hc; subst hc; rfl

theorem bigUint_eq_spec :
    PartialEqSpec num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint := by
  classical
  intro a b
  cases a; cases b
  simp [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq]

theorem bigUint_partial_cmp_val (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp a b =
      ok (some (compare a.val b.val)) := rfl

theorem bigUint_pow_val (a : num_bigint.biguint.BigUint) (b : U32) :
    num_bigint.biguint.BigUint.pow a b = ok ⟨a.val ^ b.val⟩ := rfl

theorem bigUint_gcd_val (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd a b =
      ok ⟨Nat.gcd a.val b.val⟩ := rfl

theorem bigUint_bitxor_val (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor a b =
      ok ⟨Nat.xor a.val b.val⟩ := rfl

theorem bigUint_div_rem_identity (a b q r : num_bigint.biguint.BigUint)
    (hq : num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div a b = ok q)
    (hr : num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem a b = ok r) :
    b.val * q.val + r.val = a.val ∧ r.val < b.val := by
  rw [bigUint_div_ok_iff] at hq
  rw [bigUint_rem_ok_iff] at hr
  rw [hq.2, hr.2]
  exact ⟨Nat.div_add_mod a.val b.val, Nat.mod_lt a.val (Nat.pos_of_ne_zero hq.1)⟩

/-! ### Checked equalities for in-house helpers mirrored in `KernelModel.Std` -/

/-- `StdModel.jsonNext` agrees identically with the extracted `json.Elements::next`. -/
theorem jsonNext_eq_extracted (self : json.Elements) :
    StdModel.jsonNext self =
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next self := by
  simp only [StdModel.jsonNext, json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next,
    json.Value.at, lift, bind_ok]

/-! ### Capacity-independence of both `HashMap.capacity` callers -/

/-- `verified_interner.Interner.clear_local` always clears `self.tail` to the empty map,
independently of whatever value `HashMap.capacity` returns. -/
theorem interner_clear_local_capacity_indep {K V : Type _}
    (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hC : core.clone.Clone K)
    (self : verified_interner.Interner K V) :
    verified_interner.Interner.clear_local hH hE hSH hC self =
      ok { self with tail := ⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩ } := by
  unfold verified_interner.Interner.clear_local
  simp only [std.collections.hash.map.HashMap.capacity.eq_source]
  unfold std.collections.hash.map.HashMap.capacity.source
    std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  simp only [bind_ok]
  split <;> rfl

/-- `verified_cache.Cache.release` always resets `self.data` to the empty map,
independently of whatever value `HashMap.capacity` returns. -/
theorem cache_release_capacity_indep (self : verified_cache.Cache) :
    verified_cache.Cache.release self =
      ok { data := ⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩ } := by
  unfold verified_cache.Cache.release
  simp only [std.collections.hash.map.HashMap.capacity.eq_source]
  unfold std.collections.hash.map.HashMap.capacity.source
    std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  simp only [bind_ok]
  split <;> rfl

/-! ### Derived `EqSpec` proofs for primitive scalar and kernel map keys -/

theorem eqSpec_u8 : EqSpec core.cmp.EqU8 := by
  intro a b
  simp [UScalar.eq_equiv]

theorem eqSpec_u32 : EqSpec core.cmp.EqU32 := by
  intro a b
  simp [UScalar.eq_equiv]

theorem eqSpec_u64 : EqSpec core.cmp.EqU64 := by
  intro a b
  simp [UScalar.eq_equiv]

theorem eqSpec_u128 : EqSpec core.cmp.EqU128 := by
  intro a b
  simp [UScalar.eq_equiv]

theorem eqSpec_usize : EqSpec core.cmp.EqUsize := by
  intro a b
  simp [UScalar.eq_equiv]

theorem eqSpec_str : EqSpec Str.Insts.CoreCmpEq := by
  intro a b
  cases a; cases b
  simp [Str.Insts.CoreCmpPartialEqStr.eq]

theorem eqSpec_nbe_v : EqSpec nbe.V.Insts.CoreCmpEq := by
  intro a b
  simp [nbe.V.Insts.CoreCmpPartialEqV.eq]

theorem eqSpec_nbe_list : EqSpec nbe.List.Insts.CoreCmpEq := by
  intro a b
  simp [nbe.List.Insts.CoreCmpPartialEqList.eq]

theorem eqSpec_ingest_index : EqSpec ingest.Index.Insts.CoreCmpEq := by
  intro a b
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      simp [ingest.Index.Insts.CoreCmpPartialEqIndex.eq, ingest.Index.read_discriminant,
        lift, UScalar.eq_equiv]
    | Big y =>
      simp [ingest.Index.Insts.CoreCmpPartialEqIndex.eq, ingest.Index.read_discriminant]
  | Big x =>
    cases b with
    | Small y =>
      simp [ingest.Index.Insts.CoreCmpPartialEqIndex.eq, ingest.Index.read_discriminant]
    | Big y =>
      cases x; cases y
      simp [ingest.Index.Insts.CoreCmpPartialEqIndex.eq, ingest.Index.read_discriminant,
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq]

theorem eqSpec_name_key : EqSpec env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a with
  | Root =>
    cases b with
    | Root =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
    | Str _ _ =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
    | Num _ _ =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
  | Str p1 s1 =>
    cases b with
    | Root =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
    | Str p2 s2 =>
      simp only [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant,
        ↓reduceIte, lift, core.cmp.impls.PartialEqU32.eq, bind_ok,
        alloc.sync.Arc.eq, Str.Insts.CoreCmpPartialEqStr.eq]
      by_cases hp : p1 = p2
      · subst hp
        simp
      · simp [hp]
    | Num _ _ =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
  | Num p1 n1 =>
    cases b with
    | Root =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
    | Str _ _ =>
      simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant]
    | Num p2 n2 =>
      simp only [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant,
        ↓reduceIte, lift, core.cmp.impls.PartialEqU32.eq, bind_ok,
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq]
      by_cases hp : p1 = p2
      · subst hp
        cases n1; cases n2
        simp
      · simp [hp]

/-! ### Order-insensitivity of `verified_cache.Cache.retain_below` -/

/-- Convert an Aeneas WP specification `x ⦃ P ⦄` into an explicit `ok` witness. -/
theorem spec_exists {α : Type _} {x : Result α} {P : α → Prop} (h : Aeneas.Std.WP.spec x P) :
    ∃ a, x = ok a ∧ P a := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Direct `ok` existence form of `HashMap.insert` under lawful `Eq` and size bound. -/
theorem hashMap_insert_exists {K V S A H : Type _}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V)
    (hSize : m.contents.entries.length + 1 ≤ Usize.max) :
    ∃ prev m',
      std.collections.hash.map.HashMap.insert eqK hashK build m k v = ok (prev, m') ∧
      m'.contents.entries.length ≤ m.contents.entries.length + 1 ∧
      prev = m.contents.lookup k ∧
      m'.contents.lookup k = some v ∧
      ∀ q, q ≠ k → m'.contents.lookup q = m.contents.lookup q := by
  classical
  have hput_len : (m.contents.put k v).entries.length ≤ Usize.max :=
    Nat.le_trans (FiniteMap.put_length_le _ _ _) hSize
  simp only [std.collections.hash.map.HashMap.insert, search_identity eqK hEq, bind_ok]
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = k)) = found
  refine ⟨found.map Prod.snd, ⟨m.contents.put k v, hput_len⟩, ?_,
    FiniteMap.put_length_le _ _ _, by simp [FiniteMap.lookup, hf],
    FiniteMap.lookup_put_same _ _ _, fun q hq => FiniteMap.lookup_put_other _ _ _ _ hq⟩
  cases found with
  | none => simp [withContents, hput_len]
  | some p =>
    have hk : p.1 = k := find_key _ _ _ hf
    simp [hk, withContents, hput_len]

/-- The value of a wrapping subtraction when the subtrahend fits. -/
theorem uscalar_wrapping_sub_val {ty : UScalarTy} (x y : UScalar ty) (h : y.val ≤ x.val) :
    (UScalar.wrapping_sub x y).val = x.val - y.val := by
  have hx : x.val < UScalar.size ty := by
    rw [UScalar.size_def]
    exact x.hBounds
  rw [UScalar.wrapping_sub_val_eq,
    show x.val + (UScalar.size ty - y.val) = x.val - y.val + UScalar.size ty by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Decrementing a positive `usize` stays in range. -/
theorem usize_wrapping_pred_val (x : Usize) (hpos : 0 < x.val) :
    (Usize.wrapping_sub x 1#usize).val = x.val - 1 := by
  have hOne : (1#usize).val ≤ x.val := by simpa using Nat.succ_le_of_lt hpos
  exact (uscalar_wrapping_sub_val x 1#usize hOne).trans (by simp)

/-- Helper: `retain_below_loop` filters any nodup list of entries into `retained` so that the
final lookup at every key `k` depends only on the key-value set, not the iteration order. -/
theorem cache_retain_below_loop_spec
    (c : verified_cache.Cache) (length : Usize)
    (entries : List (U128 × U32)) (hnodup : (entries.map Prod.fst).Nodup)
    (retained : std.collections.hash.map.HashMap U128 U32
      rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hdisj : ∀ p ∈ entries, retained.contents.lookup p.1 = none)
    (remaining : Usize) (hrem : remaining.val = entries.length)
    (hbound : retained.contents.entries.length + entries.length ≤ Usize.max) :
    ∃ out,
      verified_cache.Cache.retain_below_loop c length retained remaining ⟨entries⟩ = ok out ∧
      ∀ k : U128,
        out.contents.lookup k =
          match entries.find? (fun p => decide (p.1 = k)) with
          | some p => if p.2.val < length.val then some p.2 else none
          | none => retained.contents.lookup k := by
  induction entries generalizing retained remaining with
  | nil =>
    have hzero : remaining = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa using hrem
    subst hzero
    refine ⟨retained, ?_, fun k => rfl⟩
    rw [verified_cache.Cache.retain_below_loop]
    simp
  | cons p tl ih =>
    rcases p with ⟨key, val⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hkey_notin, htl_nodup⟩ := hnodup
    have hrem_pos : remaining > 0#usize := by
      change (0#usize).val < remaining.val
      simp [hrem]
    let rem' := Usize.wrapping_sub remaining 1#usize
    have hrem'_val : rem'.val = remaining.val - 1 := usize_wrapping_pred_val remaining (by simp [hrem])
    have hrem'_len : rem'.val = tl.length := by simp [hrem] at hrem'_val; omega
    have hkey_none : retained.contents.lookup key = none :=
      hdisj (key, val) (by simp)
    have hval_lt_pow : val.val < 2 ^ System.Platform.numBits := by
      have hv : val.val < 2 ^ 32 := val.hBounds
      have h32 : 32 ≤ System.Platform.numBits := by
        cases System.Platform.numBits_eq <;> omega
      have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h32
      omega
    have hcast_val : (UScalar.cast .Usize val).val = val.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt hval_lt_pow
    have hlt_iff : (UScalar.cast .Usize val < length) ↔ val.val < length.val := by
      change (UScalar.cast .Usize val).val < length.val ↔ val.val < length.val
      rw [hcast_val]
    have hstep :
        ∃ ret1,
          (if UScalar.cast .Usize val < length then do
            let (_, retained2) ←
              std.collections.hash.map.HashMap.insert core.cmp.EqU128
                U128.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                retained key val
            ok retained2
          else ok retained) = ok ret1 ∧
          ret1.contents.entries.length ≤ retained.contents.entries.length + 1 ∧
          (∀ k, ret1.contents.lookup k =
            if k = key then (if val.val < length.val then some val else none)
            else retained.contents.lookup k) := by
      by_cases hlt : val.val < length.val
      · have hcond : UScalar.cast .Usize val < length := hlt_iff.mpr hlt
        have hsize : retained.contents.entries.length + 1 ≤ Usize.max := by
          simp at hbound; omega
        obtain ⟨prev, ret1, hm, hlen1, _, hsame, hother⟩ :=
          hashMap_insert_exists core.cmp.EqU128 U128.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_u128
            retained key val hsize
        refine ⟨ret1, by simp [hcond, hm], hlen1, fun k => ?_⟩
        by_cases hk : k = key
        · subst hk; simp [hlt, hsame]
        · simp [hk, hother k hk]
      · have hcond : ¬ (UScalar.cast .Usize val < length) := fun h => hlt (hlt_iff.mp h)
        refine ⟨retained, by simp [hcond], Nat.le_succ _, fun k => ?_⟩
        by_cases hk : k = key
        · subst hk; simp [hlt, hkey_none]
        · simp [hk]
    obtain ⟨ret1, hret1_eq, hret1_len, hret1_lu⟩ := hstep
    have hdisj1 : ∀ q ∈ tl, ret1.contents.lookup q.1 = none := by
      intro q hq
      have hne : q.1 ≠ key := by
        intro heq
        exact hkey_notin (heq ▸ List.mem_map_of_mem hq)
      rw [hret1_lu q.1]
      simp only [hne, ↓reduceIte]
      exact hdisj q (List.mem_cons_of_mem _ hq)
    have hbound1 : ret1.contents.entries.length + tl.length ≤ Usize.max := by
      simp at hbound; omega
    obtain ⟨out, hout_eq, hout_lu⟩ := ih htl_nodup ret1 hdisj1 rem' hrem'_len hbound1
    refine ⟨out, ?_, ?_⟩
    · rw [verified_cache.Cache.retain_below_loop]
      simp only [hrem_pos, ↓reduceIte,
        std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_ok, lift]
      change (do
        let s : _root_.Sum Unit _ ← (do
          let retained1 ← (if UScalar.cast .Usize val < length then do
            let (_, retained2) ←
              std.collections.hash.map.HashMap.insert core.cmp.EqU128
                U128.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                retained key val
            ok retained2
          else ok retained)
          ok (Sum.inr (c, length, retained1, rem', std.collections.hash.map.Iter.mk tl)))
        match s with
        | Sum.inl _ => ok retained
        | Sum.inr t =>
          let (c1, i, hm, i1, i2) := t
          verified_cache.Cache.retain_below_loop c1 i hm i1 i2) = ok out
      rw [hret1_eq, bind_ok, bind_ok]
      exact hout_eq
    · intro k
      rw [hout_lu k]
      simp only [List.find?_cons]
      by_cases hk : key = k
      · subst hk
        have htl_none : tl.find? (fun p => decide (p.1 = key)) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simp only [decide_eq_true_eq]
          intro heq
          exact hkey_notin (heq ▸ List.mem_map_of_mem hq)
        simp [htl_none, hret1_lu key]
      · simp only [decide_eq_false hk]
        cases tl.find? (fun p => decide (p.1 = k)) with
        | some q => rfl
        | none =>
          rw [hret1_lu k]
          simp [Ne.symm hk]

private theorem nodup_fst_eq_of_mem {α β : Type _} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {p q : α × β} (hp : p ∈ xs) (hq : q ∈ xs)
    (hfst : p.1 = q.1) : p = q := by
  induction xs with
  | nil => cases hp
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · rfl
      · exfalso; exact hnd.1 (hfst ▸ List.mem_map_of_mem hqt)
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exfalso; exact hnd.1 (hfst.symm ▸ List.mem_map_of_mem hpt)
      · exact ih hnd.2 hpt hqt

/-- `verified_cache.Cache.retain_below` is completely insensitive to `HashMap.iter`'s
unspecified permutation `mapOrder`: the resulting map's lookup at every key `k` is
uniquely determined by `self.data.contents.lookup k`. -/
theorem cache_retain_below_order_indep (self : verified_cache.Cache) (length : Usize) :
    ∃ out,
      verified_cache.Cache.retain_below self length = ok out ∧
      ∀ k : U128,
        out.data.contents.lookup k =
          match self.data.contents.lookup k with
          | some v => if v.val < length.val then some v else none
          | none => none := by
  have hperm : (mapOrder self.data).Perm self.data.contents.entries := mapOrder_perm self.data
  have hnodup : ((mapOrder self.data).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr self.data.contents.unique
  let emptyMap : std.collections.hash.map.HashMap U128 U32
      rustc_hash.FxBuildHasher alloc.alloc.Global :=
    ⟨FiniteMap.empty, by simp [FiniteMap.empty]⟩
  have hlen_eq : (mapOrder self.data).length = self.data.contents.entries.length :=
    hperm.length_eq
  have hbound : emptyMap.contents.entries.length + (mapOrder self.data).length ≤ Usize.max := by
    simp [emptyMap, FiniteMap.empty, hlen_eq, self.data.sizeBound]
  obtain ⟨outMap, hout_eq, hout_lu⟩ :=
    cache_retain_below_loop_spec self length (mapOrder self.data) hnodup emptyMap
      (fun p _ => by simp [emptyMap, FiniteMap.lookup, FiniteMap.empty])
      (Usize.ofNatCore self.data.contents.entries.length
        (usize_lt_pow_of_le_max self.data.sizeBound))
      (by simp [hlen_eq]) hbound
  refine ⟨{ data := outMap }, ?_, ?_⟩
  · unfold verified_cache.Cache.retain_below
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
      std.collections.hash.map.HashMap.len
      std.collections.hash.map.HashMap.iter
    simp only [bind_ok]
    change (do
      let retained1 ←
        verified_cache.Cache.retain_below_loop self length emptyMap
          (Usize.ofNatCore self.data.contents.entries.length
            (usize_lt_pow_of_le_max self.data.sizeBound))
          (std.collections.hash.map.Iter.mk (mapOrder self.data))
      ok (verified_cache.Cache.mk retained1)) = ok (verified_cache.Cache.mk outMap)
    rw [hout_eq, bind_ok]
  · intro k
    rw [hout_lu k]
    have hfind_eq :
        (mapOrder self.data).find? (fun p => decide (p.1 = k)) =
          self.data.contents.entries.find? (fun p => decide (p.1 = k)) := by
      cases hf1 : (mapOrder self.data).find? (fun p => decide (p.1 = k)) with
      | none =>
        symm
        rw [List.find?_eq_none]
        intro p hp
        exact (List.find?_eq_none.mp hf1) p (hperm.mem_iff.mpr hp)
      | some p =>
        have hpmem : p ∈ self.data.contents.entries := hperm.mem_iff.mp (List.mem_of_find?_eq_some hf1)
        have hpk : p.1 = k := by simpa using List.find?_some hf1
        cases hf2 : self.data.contents.entries.find? (fun q => decide (q.1 = k)) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf2 p hpmem
          simp [hpk] at this
        | some q =>
          have hqmem : q ∈ self.data.contents.entries := List.mem_of_find?_eq_some hf2
          have hqk : q.1 = k := by simpa using List.find?_some hf2
          congr 1
          exact nodup_fst_eq_of_mem self.data.contents.unique hpmem hqmem (hpk.trans hqk.symm)
    rw [hfind_eq]
    simp only [FiniteMap.lookup]
    have hpred :
        (fun p : U128 × U32 => @decide (p.1 = k) (Classical.propDecidable _)) =
          (fun p : U128 × U32 => decide (p.1 = k)) := by
      funext p
      by_cases h : p.1 = k <;> simp [h]
    rw [hpred]
    cases self.data.contents.entries.find? (fun p => decide (p.1 = k)) <;>
      simp [emptyMap, FiniteMap.empty]

/-! ### Sealed map lookup -/

abbrev MapLayer (K V : Type) :=
  alloc.sync.Arc (std.collections.hash.map.HashMap K (Option V) rustc_hash.FxBuildHasher alloc.alloc.Global)

/-- The layer loop scans a prefix backwards. A hit decides the result even when it records a removal. -/
theorem lookup_layer_loop_spec {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (B : core.borrow.Borrow K Q) (Hq : core.hash.Hash Q) (Eq : core.cmp.Eq Q)
    (layers : Slice (MapLayer K V)) (q : Q) (read : MapLayer K V → Option (Option V))
    (hread : ∀ l, std.collections.hash.map.HashMap.get E H
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher B Hq Eq (alloc.sync.Arc.deref l) q =
        ok (read l)) (i : Usize) (hi : i.val ≤ layers.val.length) :
    storage.lookup_layer_loop H E B Hq Eq layers q i =
      ok ((layers.val.take i.val).foldl (fun acc l => (read l).or acc) none) := by
  generalize he : i.val = n at *
  induction n generalizing i with
  | zero =>
    have hz : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
    rw [storage.lookup_layer_loop.eq_1, if_neg hz, List.take_zero, List.foldl_nil]
  | succ n ih =>
    have hp : i > 0#usize := by change 0 < i.val; omega
    have hl : n < layers.val.length := hi
    have pred : (Usize.wrapping_sub i 1#usize).val = n := by
      rw [usize_wrapping_pred_val i hp, he, Nat.succ_sub_one]
    rw [storage.lookup_layer_loop.eq_1, if_pos hp]
    simp only [lift, bind_ok, slice_get_usize_spec, pred, List.getElem?_eq_getElem hl,
      hread, List.take_succ_eq_append_getElem hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases read layers.val[n] with
    | none => exact ih (Usize.wrapping_sub i 1#usize) (Nat.le_of_lt hl) pred
    | some _ => rfl

theorem lookup_layer_spec {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (hE : EqSpec E) (layers : Slice (MapLayer K V)) (q : K) :
    storage.lookup_layer H E (core.borrow.Borrow.Blanket K) H E layers q =
      ok (layers.val.foldl (fun acc l => (l.deref.contents.lookup q).or acc) none) := by
  unfold storage.lookup_layer
  have h := lookup_layer_loop_spec H E (core.borrow.Borrow.Blanket K) H E layers q
    (fun l => l.deref.contents.lookup q) (fun l => hashMap_get_spec E H _ hE _ _)
    (Slice.len layers) (by rw [Slice.len_val])
  rw [Slice.len_val, List.take_length] at h
  exact h

theorem map_is_local_only_spec {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (m : storage.Map K V) :
    storage.Map.is_local_only H E S m = ok (m.flat.isNone && m.layers.val.isEmpty) := by
  cases h : m.flat <;> simp [storage.Map.is_local_only, h, core.option.Option.is_none, alloc.vec.Vec.is_empty]

/-- Every read on an imageless map terminates, including reads through sealed layers. -/
private theorem imageless_contains_key {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (P : storage.PageRecord (K × V)) (hE : EqSpec E)
    (m : storage.Map K V) (hf : m.flat = none) (q : K) :
    ∃ b, storage.Map.contains_key H E S H E S (core.borrow.Borrow.Blanket K) P m q = ok b := by
  simp only [storage.Map.contains_key, storage.Map.get, hashMap_get_spec E H _ hE,
    map_is_local_only_spec, hashMap_contains_key_spec E H _ hE, storage.Map.get_base,
    lookup_layer_spec H E hE, storage.Map.get_flat, hf, core.option.Option.as_ref, bind_ok]
  cases m.local.contents.lookup q <;> simp only [bind_ok]
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- On an imageless map without a journal, an insertion writes the same local table in both
the local-only and the layered cases. The latter also updates the visible count and removal marks. -/
private theorem imageless_insert {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (C : core.clone.Clone K) (P : storage.PageRecord (K × V))
    (hE : EqSpec E) (m : storage.Map K V) (hf : m.flat = none) (hu : m.undo = none)
    (q : K) (v : V) {prev loc}
    (hi : std.collections.hash.map.HashMap.insert E H
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.local q v = ok (prev, loc)) :
    ∃ m', storage.Map.insert H E S C P m q v = ok m' ∧
      m'.flat = none ∧ m'.undo = none ∧ m'.local = loc := by
  obtain ⟨b, hb⟩ := imageless_contains_key H E S P hE m hf q
  obtain ⟨r, hr, -⟩ := hashMap_remove_spec E H
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher hE m.removed q
  unfold storage.Map.insert
  rw [map_is_local_only_spec, bind_ok]
  cases hl : (m.flat.isNone && m.layers.val.isEmpty) with
  | true =>
    simp only [hu, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hi, bind_ok]
    exact ⟨_, rfl, hf, rfl, rfl⟩
  | false =>
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, map_is_local_only_spec, hl, hb, lift,
        core.option.Option.as_ref, hu, core.option.Option.map, hr, hi] <;>
      exact ⟨_, rfl, hf, rfl, rfl⟩

/-! ### Order-insensitivity of `verified_interner.Interner.freeze_loop` -/

/-- `verified_interner.Interner.freeze_loop` on an in-memory map (`flat = none`, `undo = none`)
merges any nodup entry list into `base.local` so that every key lookup depends only on the
key-value set, never on the iteration order `mapOrder`. -/
theorem interner_freeze_loop_order_indep
    {K V : Type _}
    (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hCopy : core.marker.Copy K) (hCV : core.clone.Clone V)
    (hPR : storage.PageRecord (K × V)) (hEq : EqSpec hE) (hClV : ∀ v, hCV.clone v = ok v)
    (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (leases : Usize) (base : storage.Map K V)
    (hflat : base.flat = none) (hundo : base.undo = none)
    (entries : List (K × V)) (hnodup : (entries.map Prod.fst).Nodup)
    (remaining : Usize) (hrem : remaining.val = entries.length)
    (hbound : base.local.contents.entries.length + entries.length ≤ Usize.max) :
    ∃ base',
      verified_interner.Interner.freeze_loop hH hE hSH hCopy hCV hPR hm b leases base remaining ⟨entries⟩ =
        ok base' ∧
      base'.flat = none ∧ base'.undo = none ∧
      ∀ k : K,
        base'.local.contents.lookup k =
          match entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) with
          | some p => some p.2
          | none => base.local.contents.lookup k := by
  classical
  induction entries generalizing base remaining with
  | nil =>
    have hzero : remaining = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa using hrem
    subst hzero
    refine ⟨base, ?_, hflat, hundo, fun _ => rfl⟩
    rw [verified_interner.Interner.freeze_loop]
    simp
  | cons p tl ih =>
    rcases p with ⟨key, val⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hkey_notin, htl_nodup⟩ := hnodup
    have hrem_pos : remaining > 0#usize := by
      change (0#usize).val < remaining.val
      simp [hrem]
    let rem' := Usize.wrapping_sub remaining 1#usize
    have hrem'_val : rem'.val = remaining.val - 1 := usize_wrapping_pred_val remaining (by simp [hrem])
    have hrem'_len : rem'.val = tl.length := by simp [hrem] at hrem'_val; omega
    have hsize : base.local.contents.entries.length + 1 ≤ Usize.max := by
      simp at hbound; omega
    obtain ⟨prev, loc1, hmi, hlen1, _, hsame, hother⟩ :=
      hashMap_insert_exists hE hH
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher hEq
        base.local key val hsize
    obtain ⟨base1, hins_map, hf1, hu1, hl1⟩ :=
      imageless_insert hH hE hSH hCopy.cloneInst hPR hEq base hflat hundo key val hmi
    have hbound1 : base1.local.contents.entries.length + tl.length ≤ Usize.max := by
      rw [hl1]
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨base', hloop, hflat', hundo', hlu'⟩ :=
      ih base1 hf1 hu1 htl_nodup rem' hrem'_len hbound1
    refine ⟨base', ?_, hflat', hundo', ?_⟩
    · rw [verified_interner.Interner.freeze_loop]
      simp only [hrem_pos, ↓reduceIte,
        std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_ok, lift, hClV]
      change (do
        let s : _root_.Sum Unit _ ← (do
          let base1' ←
            storage.Map.insert hH hE hSH hCopy.cloneInst hPR base key val
          ok (Sum.inr (hm, b, leases, base1', rem', std.collections.hash.map.Iter.mk tl)))
        match s with
        | Sum.inl _ => ok base
        | Sum.inr t =>
          let (hm1, b1, i, m, i1, i2) := t
          verified_interner.Interner.freeze_loop hH hE hSH hCopy hCV hPR hm1 b1 i m i1 i2) = ok base'
      rw [hins_map, bind_ok, bind_ok]
      exact hloop
    · intro k
      rw [hlu' k]
      simp only [List.find?_cons]
      by_cases hk : key = k
      · subst hk
        have htl_none : tl.find? (fun p => decide (p.1 = key)) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simp only [decide_eq_true_eq]
          intro heq
          exact hkey_notin (heq ▸ List.mem_map_of_mem hq)
        simp [htl_none, hl1, hsame]
      · simp only [decide_eq_false hk]
        cases tl.find? (fun p => decide (p.1 = k)) with
        | some q => rfl
        | none => simpa [hl1] using hother k (Ne.symm hk)

/-- The value of a wrapping sum whose natural result fits in `u32`. -/
theorem u32_wrapping_add_val (a b : U32) (fit : a.val + b.val < 2 ^ 32) :
    (a.wrapping_add b).val = a.val + b.val := by
  have size : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [U32.wrapping_add_val_eq, size]
  exact Nat.mod_eq_of_lt fit

/-- The value of a wrapping sum whose natural result fits in `usize`. -/
theorem usize_wrapping_add_val (i j : Usize) (h : i.val + j.val ≤ Usize.max) :
    (Usize.wrapping_add i j).val = i.val + j.val := by
  have hsize : UScalar.size .Usize = Usize.max + 1 := by
    rw [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  rw [Usize.wrapping_add_val_eq, hsize, Nat.mod_eq_of_lt (by omega)]

/-- Incrementing a valid index in a Rust slice or vector stays in range. -/
theorem usize_wrapping_succ_val (i : Usize) {len : Nat}
    (hi : i.val < len) (hlen : len ≤ Usize.max) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have hone : (1#usize).val = 1 := by simp
  simpa only [hone] using usize_wrapping_add_val i 1#usize (by rw [hone]; omega)

/-- A forward range end computed by adding a length has no wrap if it is at least the start. -/
theorem usize_wrapping_add_val_of_le (start len : Usize)
    (ordered : start.val ≤ (start.wrapping_add len).val) :
    (start.wrapping_add len).val = start.val + len.val := by
  have size : UScalar.size .Usize = Usize.max + 1 := by
    rw [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have := Nat.two_pow_pos Usize.numBits
    omega
  have lenBound : len.val ≤ Usize.max := by scalar_tac
  rw [Usize.wrapping_add_val_eq, size] at ordered
  exact usize_wrapping_add_val start len (by
    by_contra tooLarge
    have decreased : (start.val + len.val) % (Usize.max + 1) ≤ start.val + len.val - (Usize.max + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega : Usize.max + 1 ≤ start.val + len.val)]
      exact Nat.mod_le _ _
    omega)

/-- On success, expecting the result of a checked sum yields its natural value. -/
theorem uscalar_checked_add_expect_val {ty : UScalarTy} {x y z : UScalar ty} {msg : Str}
    (h : core.option.Option.expect (core.num.checked_add_UScalar x y) msg = ok z) :
    z.val = x.val + y.val := by
  cases sum : core.num.checked_add_UScalar x y with
  | none => simp [sum, core.option.Option.expect] at h
  | some value =>
    simp only [sum, core.option.Option.expect] at h
    cases Result.ok_injective h
    have spec := core.num.checked_add_UScalar_bv_spec x y
    rw [sum] at spec
    exact spec.2.1

/-- One step of a `usize` range iterator. -/
theorem range_next_usize_spec {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

/-- One step of a `u32` range iterator. -/
theorem range_next_u32_spec {iter iter' : core.ops.range.Range U32} {o : Option U32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32)
    (cloneInst := core.clone.CloneU32)
    (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepU32 iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

/-- Extending a vector by a slice, with a clone that returns its argument, appends the slice. -/
theorem vec_extend_from_slice_val {T : Type} {c : core.clone.Clone T} (hc : ∀ x, c.clone x = ok x)
    {v v' : alloc.vec.Vec T} {s : Slice T}
    (h : alloc.vec.Vec.extend_from_slice c v s = ok v') :
    v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hsp := List.clone_spec (l := s.val) (clone := c.clone) (fun x _ => hc x)
    rw [hs', WP.spec_ok] at hsp
    simp [alloc.vec.Vec.from_val, hsp.1]
  · simp at h

end Leap.Refinement.Models
