import Layered.Check.Unwind
import Kernel

/-!
# Iterators

An iterator's `next` pops the head of the sequence it still yields. Slice iterators yield the rest
of their slice; mapping applies the closure's function to each element; chaining yields the first
iterator's elements, then the second's.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- `next` pops the head of the remaining sequence `rest`. -/
def NextPops {I T : Type} (next : I → Result (Option T × I)) (rest : I → List T) : Prop :=
  ∀ x x' o, next x = ok (o, x') → o = (rest x).head? ∧ rest x' = (rest x).tail

/-- The remaining elements of a slice iterator. -/
def sliceRest {α : Type} (it : core.slice.iter.Iter α) : List α := it.slice.val.drop it.i

theorem slice_iter_rest {T : Type} {v : alloc.vec.Vec T} {it : core.slice.iter.Iter T}
    (h : core.slice.Slice.iter (alloc.vec.Vec.deref v) = ok it) : sliceRest it = v.val := by
  unfold core.slice.Slice.iter at h
  cases Result.ok_injective h
  simp [sliceRest, alloc.vec.Vec.deref]

theorem slice_next_rest {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α}
    (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    o = (sliceRest it).head? ∧ sliceRest it' = (sliceRest it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  next hlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hlt' : it.i < it.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : it.slice.val.drop it.i = it.slice.val[it.i] :: it.slice.val.drop (it.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    simp only [sliceRest, hdrop, List.head?_cons, List.tail_cons]
    constructor <;> first | rfl | trivial
  next hnlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hge : it.slice.val.length ≤ it.i := by
      have : ¬ it.i < it.slice.val.length := by simpa [Slice.len] using hnlt
      omega
    simp only [sliceRest, List.drop_eq_nil_of_le hge, List.head?_nil, List.tail_nil]
    constructor <;> trivial

theorem slice_pops {α : Type} : NextPops (core.slice.iter.IteratorSliceIter.next (T := α)) sliceRest :=
  fun _ _ _ h => slice_next_rest h

theorem map_pops {I T U F : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {f : core.ops.function.FnMut F T U} {g : F → T → U}
    (hg : ∀ (c : F) x y c', f.call_mut c x = ok (y, c') → y = g c x ∧ c' = c) :
    NextPops (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next it f)
      (fun m => (rest m.iter).map (g m.f)) := by
  intro m m' o h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.mapIterator, StdModel.mapNext] at h
  obtain ⟨⟨item, it1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases hs : rest m.iter with _ | ⟨x, xs⟩
  · rw [hs] at ho hrest; subst ho
    simp only [List.head?_nil] at h
    cases Result.ok_injective h
    simp [hrest, hs]
  · rw [hs] at ho hrest; subst ho
    simp only [List.head?_cons] at h
    obtain ⟨⟨y, f1⟩, hy, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := hg _ _ _ _ hy
    simp [hrest, hs]

theorem chain_pops {A B T : Type} {a : core.iter.traits.iterator.Iterator A T}
    {b : core.iter.traits.iterator.Iterator B T} {ra : A → List T} {rb : B → List T}
    (ha : NextPops a.next ra) (hb : NextPops b.next rb) :
    NextPops (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next a b)
      (fun c => (c.first.map ra).getD [] ++ rb c.second) := by
  intro c c' o h
  unfold core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.chainIterator, StdModel.chainNext] at h
  cases hf : c.first with
  | some m =>
    rw [hf] at h
    obtain ⟨⟨item, first⟩, hfi, h⟩ := bind_eq_ok h
    obtain ⟨ho1, hr1⟩ := ha _ _ _ hfi
    cases item with
    | none =>
      obtain ⟨⟨item2, second⟩, hse, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨ho2, hr2⟩ := hb _ _ _ hse
      have hnil : ra m = [] := by
        cases hm : ra m with
        | nil => rfl
        | cons _ _ => rw [hm] at ho1; cases ho1
      simp only [hf, hnil, Option.map_some, Option.getD_some, List.nil_append, Option.map_none,
        Option.getD_none]
      exact ⟨ho2, hr2⟩
    | some x =>
      cases Result.ok_injective h
      cases hm : ra m with
      | nil => rw [hm] at ho1; cases ho1
      | cons y ys =>
        rw [hm] at ho1 hr1
        simp only [List.head?_cons, Option.some.injEq] at ho1
        simp only [List.tail_cons] at hr1
        subst ho1
        simp [hm, hr1, hf]
  | none =>
    rw [hf] at h
    obtain ⟨⟨item2, second⟩, hse, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ho2, hr2⟩ := hb _ _ _ hse
    simp only [hf, Option.map_none, Option.getD_none, List.nil_append]
    exact ⟨ho2, hr2⟩

/-- `any` with a predicate that keeps its state `p0`, and answers `false` only on elements
satisfying `Q`, returns `false` only when every remaining element satisfies `Q`. -/
theorem any_false {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = ok (b, p') → p' = p0 ∧ (b = false → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.any it pred self p = ok (false, r) → p = p0 →
      ∀ x ∈ rest self, Q x := by
  partial_induct StdModel.any
  intro loop ih self p r h hp x hx
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil => rw [hr] at hx; cases hx
  | cons y ys =>
    rw [hr] at ho hrest hx
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep with
    | true => simp [Aeneas.Std.uncurry_apply_pair] at h
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hQ rfl
      · exact ih _ _ _ h rfl x (by rw [hrest]; exact hx)

/-- `position` with a predicate that keeps its state `p0`, and answers `true` only on elements
satisfying `Q`, finds an index `k` (offset by `start`) of a remaining element satisfying `Q`. -/
theorem position_some {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (start : Usize) (k : Usize) (r : I),
      StdModel.positionLoop it pred self p start = ok (some k, r) → p = p0 →
      ∃ x, start.val ≤ k.val ∧ (rest self)[k.val - start.val]? = some x ∧ Q x := by
  partial_induct StdModel.positionLoop
  intro loop ih self p start k r h hp
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho; subst ho
    simp at h
  | cons y ys =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep with
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨hk1, -⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hk1
      exact ⟨y, le_refl _, by simp, hQ rfl⟩
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hs1' : s1.val = start.val + 1 := by
        have hadd : UScalar.add start 1#usize = ok s1 := hs1
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
        split at hadd
        · cases Result.ok_injective hadd; rfl
        · simp at hadd
      obtain ⟨x, hle, hx, hQx⟩ := ih _ _ _ _ _ h rfl
      rw [hrest, hs1'] at *
      refine ⟨x, by omega, ?_, hQx⟩
      have : k.val - start.val = (k.val - (start.val + 1)) + 1 := by omega
      rw [this]
      simpa using hx

/-- Collecting an iterator into a vector gathers its remaining elements in order. -/
theorem iterToList_spec {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (acc : List T) (l : List T),
      alloc.vec.FromIteratorVec.iterToList it self acc = ok l → l = acc.reverse ++ rest self := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro loop ih self acc l h
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho; subst ho
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    rw [ih _ _ _ h, hrest]
    simp

/-- The minimum of a `U32` iterator is at most the starting candidate and every remaining element. -/
theorem minLoop_le {I : Type} {it : core.iter.traits.iterator.Iterator I U32} {rest : I → List U32}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (best r : U32), StdModel.minLoop it (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) self best =
      ok r → r.val ≤ best.val ∧ ∀ y ∈ rest self, r.val ≤ y.val := by
  partial_induct StdModel.minLoop
  intro loop ih self best r h
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho; subst ho
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    simp only [Shared0A.Insts.CoreCmpOrd.cmp, liftFun2, bind_ok] at h
    obtain ⟨h1, h2⟩ := ih _ _ _ h
    rw [hrest] at h2
    by_cases hc : compare best.val y.val = .gt
    · simp only [hc, ↓reduceIte] at h1
      have : y.val < best.val := Nat.compare_eq_gt.mp hc
      refine ⟨by omega, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact h2 z hz
    · simp only [hc, ↓reduceIte] at h1
      have : best.val ≤ y.val := by
        rcases Nat.lt_trichotomy best.val y.val with h | h | h
        · omega
        · omega
        · exact absurd (Nat.compare_eq_gt.mpr h) hc
      refine ⟨h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact h2 z hz

end Layered.Check
