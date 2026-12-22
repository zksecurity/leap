import Layered.Check.GenerateNested
import Layered.Check.IntoDecl

/-!
# Adding a Typed Inductive Block

`inductive::add_typed` (`inductive.rs:678-718`) reads a typed block into its inductive types and
constructors, computes the block header, orders the constructors and checks the block.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `inductive::block_header` (`inductive.rs:654-668`): the header of a non-empty block lists its
types' names, takes the first type's parameter count and universe parameters, and interns their levels,
which only changes the terms. -/
theorem block_header_ok {input input1 : parse.Input} {inds : Slice inductive.Ind} {header : inductive.BlockHeader}
    (h : inductive.block_header input inds = Result.ok (.Ok header, input1)) :
    header.names.val = inds.val.map (·.d.name) ∧ ∃ i0, inds.val[0]? = some i0 ∧ header.np = i0.params ∧
      header.ps = i0.d.params ∧
      term.Terms.param_levels input.t (alloc.vec.Vec.deref header.ps) = Result.ok (header.levels, input1.t) ∧
      input1 = { input with t := input1.t } := by
  unfold inductive.block_header at h
  obtain ⟨b, -, h1⟩ := bind_eq_ok h
  split at h1
  · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    cases (Prod.mk.inj (Result.ok_injective h2)).1
  obtain ⟨it, hit, h2⟩ := bind_eq_ok h1
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨names, hnames, h4⟩ := bind_eq_ok h3
  obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
  obtain ⟨i2, hi2, h5⟩ := bind_eq_ok h5
  rw [hi1] at hi2
  cases Result.ok_injective hi2
  obtain ⟨ps, hps, h6⟩ := bind_eq_ok h5
  rw [vec_clone_ok (fun _ => rfl) i1.d.params] at hps
  obtain rfl := Result.ok_injective hps
  obtain ⟨⟨levels, t⟩, hpl, h7⟩ := bind_eq_ok h6
  simp only [Aeneas.Std.uncurry_apply_pair] at h7
  have h8 := Result.ok_injective h7
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h8
  obtain ⟨rfl, rfl⟩ := h8
  refine ⟨?_, i1, by simpa using slice_index_usize_eq hi1, rfl, rfl, hpl, rfl⟩
  have := collect_map_slice (g := fun i : inductive.Ind => i.d.name) (fun _ x => ⟨(), rfl⟩) hnames
  simpa [sliceRest] using this


theorem insertByKey_perm {T K : Type} (cmp : K → K → Result Ordering) (item : T × K) :
    ∀ (l r : List (T × K)), StdModel.insertByKey cmp item l = Result.ok r → r.Perm (item :: l)
  | [], r, h => by
    simp only [StdModel.insertByKey] at h
    cases Result.ok_injective h
    exact List.Perm.refl _
  | x :: xs, r, h => by
    simp only [StdModel.insertByKey] at h
    obtain ⟨ord, -, h1⟩ := bind_eq_ok h
    cases ord with
    | lt => cases Result.ok_injective h1; exact List.Perm.refl _
    | eq =>
      obtain ⟨rest, hr, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      exact ((insertByKey_perm cmp item xs rest hr).cons x).trans (List.Perm.swap _ _ _)
    | gt =>
      obtain ⟨rest, hr, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      exact ((insertByKey_perm cmp item xs rest hr).cons x).trans (List.Perm.swap _ _ _)

theorem insertionSortByKeyGo_perm {T K : Type} (cmp : K → K → Result Ordering) :
    ∀ (l acc r : List (T × K)), StdModel.insertionSortByKeyGo cmp acc l = Result.ok r → r.Perm (acc ++ l)
  | [], acc, r, h => by
    simp only [StdModel.insertionSortByKeyGo] at h
    cases Result.ok_injective h
    simp
  | y :: ys, acc, r, h => by
    simp only [StdModel.insertionSortByKeyGo] at h
    obtain ⟨acc', ha, h1⟩ := bind_eq_ok h
    refine (insertionSortByKeyGo_perm cmp ys acc' r h1).trans ?_
    refine ((insertByKey_perm cmp y acc acc' ha).append_right ys).trans ?_
    simp [List.perm_middle.symm]

theorem insertionSortByKey_perm {T K : Type} (cmp : K → K → Result Ordering) :
    ∀ (l r : List (T × K)), StdModel.insertionSortByKey cmp l = Result.ok r → r.Perm l
  | [], r, h => by
    simp only [StdModel.insertionSortByKey] at h
    cases Result.ok_injective h
    exact List.Perm.refl _
  | x :: xs, r, h => by
    simp only [StdModel.insertionSortByKey] at h
    simpa using insertionSortByKeyGo_perm cmp xs ([x]) r h

theorem mapKeys_fst {T K F : Type} (cm : F → T → Result (K × F)) :
    ∀ (l : List T) (f : F) (r : List (T × K)) (f' : F), StdModel.mapKeys cm f l = Result.ok (r, f') → r.map Prod.fst = l
  | [], f, r, f', h => by
    simp only [StdModel.mapKeys] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | x :: xs, f, r, f', h => by
    simp only [StdModel.mapKeys] at h
    obtain ⟨⟨k, f1⟩, -, h1⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h1
    obtain ⟨⟨rest, f2⟩, hr, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    simp [mapKeys_fst cm xs f1 rest f2 hr]

/-- `[T]::sort_by_key` permutes the slice. -/
theorem sort_by_key_perm {T K F : Type} {inst : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K}
    {s s' : Slice T} {f : F} (h : alloc.slice.Slice.sort_by_key inst ord s f = Result.ok s') : s'.val.Perm s.val := by
  unfold alloc.slice.Slice.sort_by_key at h
  obtain ⟨⟨keyed, f1⟩, hk, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨sorted, hs, h2⟩ := bind_eq_ok h1
  split at h2
  · cases Result.ok_injective h2
    simp only [Slice.from_val]
    rw [← mapKeys_fst _ _ _ _ _ hk]
    exact (insertionSortByKey_perm _ _ _ hs).map _
  · simp at h2

theorem vec_extend_from_slice_u32 {v v' : alloc.vec.Vec U32} {s : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s = Result.ok v') : v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have haux : ∀ (xs : List U32) (ys : { l : List U32 // l.length = xs.length }),
        List.clone core.clone.CloneU32.clone xs = Result.ok ys → ys.val = xs := by
      intro xs
      induction xs with
      | nil => intro ys h0; unfold List.clone at h0; cases Result.ok_injective h0; rfl
      | cons x xs ih =>
        intro ys h0
        unfold List.clone at h0
        obtain ⟨⟨l, hl⟩, htl, h0⟩ := bind_eq_ok h0
        obtain ⟨a', ha', h0⟩ := bind_eq_ok h0
        cases Result.ok_injective ha'
        cases Result.ok_injective h0
        exact congrArg (x :: ·) (ih ⟨l, hl⟩ htl)
    rw [alloc.vec.Vec.from_val, haux s.val s' hs']
  · simp at h

/-- `inductive::ctor_order`'s loop (`inductive.rs:869-871`) appends the constructor names of the types it
still yields. -/
theorem ctor_order_loop_val :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (order r : alloc.vec.Vec U32),
      inductive.ctor_order_loop iter order = Result.ok r →
      r.val = order.val ++ (sliceRest iter).flatMap (fun x => x.ctors.val) := by
  partial_induct inductive.ctor_order_loop
  intro loop ih iter order r h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hr : sliceRest iter with
    | nil => simp
    | cons y ys => rw [hr] at ho; cases ho
  | some x =>
    simp only at h
    obtain ⟨order1, he, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, vec_extend_from_slice_u32 he, hrest]
    cases hr : sliceRest iter with
    | nil => rw [hr] at ho; cases ho
    | cons y ys =>
      rw [hr] at ho
      simp only [List.head?_cons, Option.some.injEq] at ho
      subst ho
      simp [alloc.vec.Vec.deref]

/-- `inductive::ctor_order` (`inductive.rs:867-873`) lists the types' constructor names, type by type. -/
theorem ctor_order_val {inds : Slice inductive.Ind} {order : alloc.vec.Vec U32}
    (h : inductive.ctor_order inds = Result.ok order) : order.val = inds.val.flatMap (fun x => x.ctors.val) := by
  unfold inductive.ctor_order at h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  rw [ctor_order_loop_val _ _ _ h]
  simp [sliceRest, alloc.vec.Vec.new]

/-- `inductive::ctor_position` (`inductive.rs:874-876`) finds a constructor's place only when its name is in
the order. -/
theorem ctor_position_mem {order : Slice U32} {c : inductive.Ctor} {k : Usize}
    (h : inductive.ctor_position order c = Result.ok (some k)) : c.d.name ∈ order.val := by
  unfold inductive.ctor_position at h
  simp only [core.slice.Slice.iter, bind_ok] at h
  obtain ⟨⟨o, it1⟩, hpos, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases Result.ok_injective h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position StdModel.position at hpos
  obtain ⟨x, -, hx, hQ⟩ := position_some (Q := fun x : U32 => x = c.d.name) (p0 := c)
    slice_pops (fun x b p' hx => by
      simp only [inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
      exact ⟨rfl, fun hb => of_decide_eq_true hb⟩) _ _ _ _ _ hpos rfl (by simp [sliceRest])
  subst hQ
  exact List.mem_of_getElem? (by simpa [sliceRest] using hx)

/-- `inductive::all_ordered`'s loop (`inductive.rs:879-885`) accepts only when every constructor it still
yields has its name in the order. -/
theorem all_ordered_loop_mem (order : Slice U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor), inductive.all_ordered_loop order iter = Result.ok true →
      ∀ c ∈ sliceRest iter, c.d.name ∈ order.val := by
  partial_induct inductive.all_ordered_loop
  intro loop ih iter h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    intro c hc
    cases hr : sliceRest iter with
    | nil => rw [hr] at hc; cases hc
    | cons y ys => rw [hr] at ho; cases ho
  | some x =>
    simp only at h
    obtain ⟨o1, hp, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp [core.option.Option.is_none] at h
    | some k =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
      have ih' := ih _ h
      rw [hrest] at ih'
      intro c hc
      cases hr : sliceRest iter with
      | nil => rw [hr] at hc; cases hc
      | cons y ys =>
        rw [hr] at ho hc ih'
        simp only [List.head?_cons, Option.some.injEq] at ho
        subst ho
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ctor_position_mem hp
        · exact ih' c hc

/-- `inductive::all_ordered` (`inductive.rs:878-885`) accepts only when every constructor's name is in the
order. -/
theorem all_ordered_mem {order : Slice U32} {ctors : Slice inductive.Ctor}
    (h : inductive.all_ordered order ctors = Result.ok true) : ∀ c ∈ ctors.val, c.d.name ∈ order.val := by
  unfold inductive.all_ordered at h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  simpa [sliceRest] using all_ordered_loop_mem order _ h

/-- `inductive::ordered_ctors` (`inductive.rs:669-677`) permutes the constructors, accepting only when the
types' constructor names are as many as the constructors and contain each constructor's name. -/
theorem ordered_ctors_ok {inds : Slice inductive.Ind} {ctors ctorsO : alloc.vec.Vec inductive.Ctor}
    (h : inductive.ordered_ctors inds ctors = Result.ok (.Ok ctorsO)) :
    ctorsO.val.Perm ctors.val ∧ (∀ c ∈ ctors.val, c.d.name ∈ inds.val.flatMap (·.ctors.val)) ∧
      (inds.val.flatMap (·.ctors.val)).length = ctors.val.length := by
  unfold inductive.ordered_ctors at h
  obtain ⟨order, ho, h1⟩ := bind_eq_ok h
  have hov := ctor_order_val ho
  dsimp only at h1
  split at h1
  · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
  · rename_i hlen
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
    | true =>
      simp only [↓reduceIte, lift, alloc.vec.Vec.deref_mut, bind_ok] at h2
      obtain ⟨s3, hs3, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      refine ⟨sort_by_key_perm hs3, fun c hc => ?_, ?_⟩
      · rw [← hov]
        simpa [alloc.vec.Vec.deref] using all_ordered_mem hb c (by simpa [alloc.vec.Vec.deref] using hc)
      · rw [← hov]
        simpa [alloc.vec.Vec.len, bne_iff_ne] using hlen

/-- `inductive::ordered_ctors` (`inductive.rs:669-677`) reorders the constructors. -/
theorem ordered_ctors_mem {inds : Slice inductive.Ind} {ctors ctorsO : alloc.vec.Vec inductive.Ctor}
    (h : inductive.ordered_ctors inds ctors = Result.ok (.Ok ctorsO)) : ∀ c ∈ ctorsO.val, c ∈ ctors.val :=
  fun _ hc => (ordered_ctors_ok h).1.subset hc

/-- `inductive::add_typed`'s constructor loop (`inductive.rs:703-713`) stops early only on an error. -/
theorem add_typed_ctors_err (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (iter1 : alloc.vec.into_iter.IntoIter declaration.Inductive) (i1 : U32)
    (b b1 b2 b3 b4 b5 : Bool) (nm : U32) :
    ∀ iter (ctors : alloc.vec.Vec inductive.Ctor) r,
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b b1 b2 b3 b4 b5 nm = Result.ok (.inr r) → ∃ e, r = .Err e := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors r h
  unwind h
  all_goals first
    | (have h' := Result.ok_injective h; simp only [Sum.inr.injEq] at h'; subst h'; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h)
    | exact ih _ _ _ h


end Layered.Check
