import Layered.Check.Unwind
import Kernel
import LeapRefinement.Models.Host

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
  ∀ x x' o, next x = Result.ok (o, x') → o = (rest x).head? ∧ rest x' = (rest x).tail

/-- The remaining elements of a slice iterator. -/
def sliceRest {α : Type} (it : core.slice.iter.Iter α) : List α := it.slice.val.drop it.i

theorem slice_iter_rest {T : Type} {v : alloc.vec.Vec T} {it : core.slice.iter.Iter T}
    (h : core.slice.Slice.iter (alloc.vec.Vec.deref v) = Result.ok it) : sliceRest it = v.val := by
  unfold core.slice.Slice.iter at h
  cases Result.ok_injective h
  simp [sliceRest, alloc.vec.Vec.deref]

theorem slice_next_rest {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α}
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (o, it')) :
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

/-- `countLoop` adds the number of remaining items to its accumulator when the sum fits a `Usize`. -/
theorem countLoop_remaining {I T : Type} {it : core.iter.traits.iterator.Iterator I T}
    {rest : I → List T} (pops : NextPops it.next rest) :
    ∀ x acc n, StdModel.countLoop it x acc = .ok n →
      acc.val + (rest x).length ≤ Usize.max → n.val = acc.val + (rest x).length := by
  partial_induct StdModel.countLoop
  intro loop ih x acc n h bound
  obtain ⟨⟨item, x'⟩, call, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := pops _ _ _ call
  cases hs : rest x with
  | nil =>
    rw [hs] at head
    cases head
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hs] at head tail bound
    cases head
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have noWrap : (acc.wrapping_add 1#usize).val = acc.val + 1 :=
      Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have one : (1#usize).val = 1 := rfl
        simp only [List.length_cons] at bound
        omega)
    have res := ih _ _ _ h (by rw [noWrap, tail]; simp only [List.tail_cons, List.length_cons] at *; omega)
    rw [noWrap, tail] at res
    simp only [List.tail_cons, List.length_cons] at res ⊢
    omega

theorem map_pops {I T U F : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {f : core.ops.function.FnMut F T U} {g : F → T → U}
    (hg : ∀ (c : F) x y c', f.call_mut c x = Result.ok (y, c') → y = g c x ∧ c' = c) :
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
      (fun c => (c.first.map ra).getD ([] : List _) ++ rb c.second) := by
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
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = false → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.any it pred self p = Result.ok (false, r) → p = p0 →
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

/-- `any` with a predicate that keeps its state `p0`, and answers `true` only on elements
satisfying `Q`, returns `true` only when some remaining element satisfies `Q`. -/
theorem any_true {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.any it pred self p = Result.ok (true, r) → p = p0 →
      ∃ x ∈ rest self, Q x := by
  partial_induct StdModel.any
  intro loop ih self p r h hp
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho
    simp only [List.head?_nil] at ho
    subst ho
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
    | true => exact ⟨y, List.mem_cons_self .., hQ rfl⟩
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨x, hx, hQx⟩ := ih _ _ _ h rfl
      exact ⟨x, List.mem_cons_of_mem _ (by rw [← hrest]; exact hx), hQx⟩

/-- `position` with a predicate that keeps its state `p0`, and answers `true` only on elements
satisfying `Q`, finds an index `k` of such an element when the offset and remaining length fit in `usize`. -/
theorem position_some {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (start : Usize) (k : Usize) (r : I),
      StdModel.positionLoop it pred self p start = Result.ok (some k, r) → p = p0 →
      start.val + (rest self).length ≤ Usize.max →
      ∃ x, start.val ≤ k.val ∧ (rest self)[k.val - start.val]? = some x ∧ Q x := by
  partial_induct StdModel.positionLoop
  intro loop ih self p start k r h hp hfit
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
      rw [hr, List.length_cons] at hfit
      have hinc := Leap.Refinement.Models.usize_wrapping_succ_val start
        (len := start.val + (ys.length + 1)) (by omega) hfit
      obtain ⟨x, hle, hx, hQx⟩ := ih _ _ _ _ _ h rfl (by rw [hrest, hinc]; omega)
      rw [hrest, hinc] at hx
      rw [hinc] at hle
      refine ⟨x, by omega, ?_, hQx⟩
      have : k.val - start.val = (k.val - (start.val + 1)) + 1 := by omega
      rw [this]
      simpa using hx

/-- Collecting an iterator into a vector gathers its remaining elements in order. -/
theorem iterToList_spec {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (acc : List T) (l : List T),
      alloc.vec.FromIteratorVec.iterToList it self acc = Result.ok l → l = acc.reverse ++ rest self := by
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

private theorem sharedU32_min (best item : U32) :
    core.cmp.Ord.min.default (core.cmp.impls.PartialOrdShared.lt core.cmp.PartialOrdU32) best item =
      Result.ok (if item.val < best.val then item else best) := by
  change (do let b ← Result.ok (decide (item.val < best.val)); if b then Result.ok item else Result.ok best) = _
  by_cases h : item.val < best.val <;> simp [h]

/-- The minimum of a `U32` iterator is at most the starting candidate and every remaining element. -/
theorem minLoop_le {I : Type} {it : core.iter.traits.iterator.Iterator I U32} {rest : I → List U32}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (best r : U32), StdModel.minLoop it (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) self best =
      Result.ok r → r.val ≤ best.val ∧ ∀ y ∈ rest self, r.val ≤ y.val := by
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
    simp only [sharedU32_min, bind_ok] at h
    obtain ⟨h1, h2⟩ := ih _ _ _ h
    rw [hrest] at h2
    by_cases hc : y.val < best.val <;> simp only [hc, ↓reduceIte] at h1
    all_goals
      refine ⟨by omega, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact h2 z hz

private theorem sliceNext_total (it : core.slice.iter.Iter U32) :
    ∃ (value : Option U32) (rest : core.slice.iter.Iter U32),
      core.slice.iter.IteratorSliceIter.next it = Result.ok (value, rest) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split <;> exact ⟨_, _, rfl⟩

private theorem minLoop_slice_fold (xs : List U32) (it : core.slice.iter.Iter U32)
    (hxs : sliceRest it = xs) (best : U32) :
    StdModel.minLoop (core.iter.traits.iterator.IteratorSliceIter U32)
        (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) it best =
      Result.ok (xs.foldl (fun a b => if b.val < a.val then b else a) best) := by
  induction xs generalizing it best with
  | nil =>
    obtain ⟨o, it', hn⟩ := sliceNext_total it
    obtain ⟨ho, _⟩ := slice_next_rest hn
    rw [hxs] at ho
    subst o
    rw [StdModel.minLoop]
    simp [hn, core.iter.traits.iterator.IteratorSliceIter, bind_ok]
  | cons x xs ih =>
    obtain ⟨o, it', hn⟩ := sliceNext_total it
    obtain ⟨ho, ht⟩ := slice_next_rest hn
    rw [hxs] at ho ht
    subst o
    rw [StdModel.minLoop]
    simpa [hn, core.iter.traits.iterator.IteratorSliceIter, sharedU32_min, bind_ok] using
      ih it' ht (if x.val < best.val then x else best)

/-- The shared `u32` slice call in `inductive::independent` folds in slice order.
The first element initializes the minimum, and an equal element retains its predecessor. -/
theorem sharedU32_slice_min (it : core.slice.iter.Iter U32) :
    core.iter.traits.iterator.Iterator.min.default (core.iter.traits.iterator.IteratorSliceIter U32)
        (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) it =
      Result.ok (match sliceRest it with
        | [] => none
        | x :: xs => some (xs.foldl (fun a b => if b.val < a.val then b else a) x)) := by
  obtain ⟨o, it', hn⟩ := sliceNext_total it
  obtain ⟨ho, ht⟩ := slice_next_rest hn
  cases hs : sliceRest it with
  | nil =>
    rw [hs] at ho
    subst o
    simp [core.iter.traits.iterator.Iterator.min.default, core.iter.traits.iterator.IteratorSliceIter, hn, bind_ok]
  | cons x xs =>
    rw [hs] at ho ht
    subst o
    have h := minLoop_slice_fold xs it' ht x
    simp [core.iter.traits.iterator.Iterator.min.default, core.iter.traits.iterator.IteratorSliceIter, hn, bind_ok] at h ⊢
    rw [h, bind_ok]

theorem map_next_vals {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = Result.ok (g x, c'))
    {m m' : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {o : Option B}
    (h : core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) inst m = Result.ok (o, m')) :
    o = ((sliceRest m.iter).map g).head? ∧ (sliceRest m'.iter).map g = ((sliceRest m.iter).map g).tail := by
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.mapIterator, StdModel.mapNext] at h
  obtain ⟨⟨item, it1⟩, hit, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hit
  rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
  · rw [hs] at ho hrest; subst ho
    cases Result.ok_injective h
    simp [hrest]
  · rw [hs] at ho hrest; subst ho
    obtain ⟨⟨y, f1⟩, hy, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨c', hc'⟩ := hg m.f x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy.symm.trans hc'))
    simp [hrest]

theorem iterToList_map {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = Result.ok (g x, c')) :
    ∀ (m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F) (acc out : List B),
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter T) inst) m acc = Result.ok out →
      out = acc.reverse ++ (sliceRest m.iter).map g := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih m acc out h
  obtain ⟨⟨o, m'⟩, hn, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := map_next_vals hg hn
  cases o with
  | none =>
    cases Result.ok_injective h1
    rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
    · simp
    · rw [hs] at ho; simp at ho
  | some y =>
    rw [ih m' (y :: acc) out h1, hrest]
    rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
    · rw [hs] at ho; simp at ho
    · rw [hs] at ho; simp at ho; subst ho; simp

/-- Collecting a mapped slice iterator lists the images of the rest of the slice. -/
theorem collect_map_slice {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = Result.ok (g x, c'))
    {m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {out : alloc.vec.Vec B}
    (h : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter T) inst)
      (core.iter.traits.collect.FromIteratorVec B) m = Result.ok out) :
    out.val = (sliceRest m.iter).map g := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  obtain ⟨list, hl, h1⟩ := bind_eq_ok h
  have := iterToList_map hg _ _ _ hl
  split at h1
  · cases Result.ok_injective h1
    simpa [alloc.vec.Vec.from, alloc.vec.Vec.val] using this
  · simp at h1

theorem forall₂_left_exists {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr hs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_left_exists hs x h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem all_mem {T F : Type} {N : Usize} {pred : core.ops.function.FnMut F T Bool} :
    ∀ (xs : List T) (p : F) (r : core.array.iter.IntoIter T N),
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all pred ⟨xs⟩ p = Result.ok (true, r) →
      ∀ x ∈ xs, ∃ p' p'', pred.call_mut p' x = Result.ok (true, p'') := by
  intro xs
  induction xs with
  | nil => intro _ _ _ x hx; cases hx
  | cons y ys ih =>
    intro p r h
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at h
    rw [StdModel.all] at h
    simp only [StdModel.arrayIterator, StdModel.arrayNext, bind_ok] at h
    obtain ⟨⟨b, p1⟩, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · intro x hx
      cases hx with
      | head => exact ⟨p, p1, hb⟩
      | tail _ hx =>
        unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all at ih
        exact ih p1 r h x hx

end Layered.Check
