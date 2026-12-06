import Layered.Check.GenerateNested

/-!
# Adding a Typed Inductive Block

`inductive::add_typed` (`inductive.rs:518-557`) reads a typed block into its inductive types and
constructors, computes the block header, orders the constructors and checks the block.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `inductive::block_header` (`inductive.rs:493-509`): the header of a non-empty block lists its
types' names, takes the first type's parameter count and universe parameters, and interns their levels,
which only changes the terms. -/
theorem block_header_ok {input input1 : parse.Input} {inds : Slice inductive.Ind} {header : inductive.BlockHeader}
    (h : inductive.block_header input inds = ok (.Ok header, input1)) :
    header.names.val = inds.val.map (·.d.name) ∧ ∃ i0, inds.val[0]? = some i0 ∧ header.np = i0.params ∧
      header.ps = i0.d.params ∧
      term.Terms.param_levels input.t (alloc.vec.Vec.deref header.ps) = ok (header.levels, input1.t) ∧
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
  obtain ⟨ps, hps, h6⟩ := bind_eq_ok h5
  rw [vec_clone_ok (fun _ => rfl) i1.d.params] at hps
  obtain rfl := Result.ok_injective hps
  obtain ⟨⟨levels, t⟩, hpl, h7⟩ := bind_eq_ok h6
  try simp only [Aeneas.Std.uncurry_apply_pair] at h7
  have h8 := Result.ok_injective h7
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h8
  obtain ⟨rfl, rfl⟩ := h8
  refine ⟨?_, i1, by simpa using slice_index_usize_eq hi1, rfl, rfl, hpl, rfl⟩
  have := collect_map_slice (g := fun i : inductive.Ind => i.d.name) (fun _ x => ⟨(), rfl⟩) hnames
  simpa [sliceRest] using this

#print axioms block_header_ok

theorem intoIter_next {T : Type} {it it' : alloc.vec.into_iter.IntoIter T} {o : Option T}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ x, o = some x ∧ it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, he⟩
  · rename_i hd tl he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨hd, rfl, he.trans (by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val])⟩

theorem enumIntoIter_next {T : Type}
    {e e' : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter T)} {o : Option (Usize × T)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter T) e =
      ok (o, e')) :
    (o = none ∧ e.iter.val = []) ∨ ∃ k x, o = some (k, x) ∧ e.iter.val = x :: e'.iter.val := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o1, it1⟩, hn, h1⟩ := bind_eq_ok h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨x, rfl, he⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact .inl ⟨rfl, he⟩
  · obtain ⟨c, -, h2⟩ := bind_eq_ok h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    exact .inr ⟨_, x, rfl, he⟩

theorem has_duplicates_loop_false :
    ∀ (iter : core.slice.iter.Iter U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.has_duplicates_loop iter seen = ok false →
      (sliceRest iter).Nodup ∧ ∀ p ∈ sliceRest iter, ¬ SetMem seen p := by
  partial_induct parse.has_duplicates_loop
  intro loop ih iter seen h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]; simp
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨b, seen1⟩, hins, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨hbt, -, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    cases b with
    | false => simp at h2
    | true =>
      simp only [↓reduceIte] at h2
      obtain ⟨hnd, hdis⟩ := ih iter1 seen1 h2
      rw [hcons]
      refine ⟨List.nodup_cons.mpr ⟨fun hn => hdis n hn ((hmem n).mpr (.inl rfl)), hnd⟩, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hbt rfl
      · exact fun hs => hdis p hp ((hmem p).mpr (.inr hs))

theorem has_duplicates_false {ps : Slice U32} (h : parse.has_duplicates ps = ok false) : ps.val.Nodup := by
  unfold parse.has_duplicates at h
  obtain ⟨seen, hseen, h1⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using (has_duplicates_loop_false _ _ h2).1

theorem valid_name_ok {inp : parse.Input} {n : U32} (h : declaration.Input.valid_name inp n = ok (.Ok ())) :
    ∃ x, arenaCell inp.env.names n.val = some x := by
  unfold declaration.Input.valid_name at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at h1
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
  | some x => exact ⟨x, by simpa [cast_usize_val] using try_get_cell ho⟩

theorem valid_expr_ok {inp : parse.Input} {e : U32} (h : declaration.Input.valid_expr inp e = ok (.Ok ())) :
    ∃ x, arenaCell inp.t.scope.nodes e.val = some x := by
  unfold declaration.Input.valid_expr term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at h1
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
  | some x => exact ⟨x, by simpa [cast_usize_val] using try_get_cell ho⟩

/-- What `Signature::into_decl` (`declaration.rs:167-191`) guarantees of the declaration it builds. -/
def IntoDeclFacts (inp : parse.Input) (sig : declaration.Signature) (u : Bool) (d : env.Decl) : Prop :=
  d.name = sig.name ∧ d.params = sig.params ∧ d.ty = sig.ty ∧ d.kind = .Axiom ∧ d.unsafe_ = u ∧
    d.«partial» = false ∧ (∃ x, arenaCell inp.env.names d.name.val = some x) ∧
    (∀ p ∈ d.params.val, ∃ x, arenaCell inp.env.names p.val = some x) ∧ d.params.val.Nodup ∧
    ∃ x, arenaCell inp.t.scope.nodes d.ty.val = some x

theorem into_decl_loop_ok (s : declaration.Signature) (inp : parse.Input) (u p : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) (nm ty : U32) (u' p' : Bool),
      declaration.Signature.into_decl_loop iter s inp u p = ok (.inr (nm, ty, u', p')) →
      (∀ q ∈ sliceRest iter, ∃ x, arenaCell inp.env.names q.val = some x) ∧ s.params.val.Nodup ∧
        (∃ x, arenaCell inp.t.scope.nodes s.ty.val = some x) ∧ nm = s.name ∧ ty = s.ty ∧ u' = u ∧ p' = p := by
  partial_induct declaration.Signature.into_decl_loop
  intro loop ih iter nm ty u' p' h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    simp only at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    cases b with
    | true =>
      simp only [↓reduceIte] at h2
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨r, hr, h3⟩ := bind_eq_ok h2
      cases r with
      | Err _ => cases Result.ok_injective h3
      | Ok u0 =>
        cases u0
        have h4 := Result.ok_injective h3
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
        refine ⟨by rw [hnil]; simp, ?_, valid_expr_ok hr, rfl, rfl, rfl, rfl⟩
        simpa [vec_deref_val] using has_duplicates_false hb
  | some q =>
    simp only at h1
    have hcons : sliceRest iter = q :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
    cases r with
    | Err _ => cases Result.ok_injective h2
    | Ok u0 =>
      cases u0
      obtain ⟨hall, h3⟩ := ih iter1 nm ty u' p' h2
      refine ⟨fun x hx => ?_, h3⟩
      rw [hcons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact valid_name_ok hr
      · exact hall x hx

theorem into_decl_loop_err (s : declaration.Signature) (inp : parse.Input) (u p : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) r,
      declaration.Signature.into_decl_loop iter s inp u p = ok (.inl r) → ∃ e, r = .Err e := by
  partial_induct declaration.Signature.into_decl_loop
  intro loop ih iter r h
  unwind h
  all_goals first
    | (have h' := Result.ok_injective h; simp only [Sum.inl.injEq] at h'; subst h'; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h)
    | exact ih _ _ h

/-- `Signature::into_decl` (`declaration.rs:167-191`) with kind `Axiom` and not partial. -/
theorem into_decl_ok {inp : parse.Input} {sig : declaration.Signature} {u : Bool} {d : env.Decl}
    (h : declaration.Signature.into_decl sig inp .Axiom u false = ok (.Ok d)) : IntoDeclFacts inp sig u d := by
  unfold declaration.Signature.into_decl at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h1
  | Ok u0 =>
  cases u0
  simp only at h1
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨sres, hs, h3⟩ := bind_eq_ok h2
  cases sres with
  | inl r1 =>
    cases Result.ok_injective h3
    obtain ⟨e, he⟩ := into_decl_loop_err sig inp u false _ _ hs
    cases he
  | inr t =>
    obtain ⟨nm, ty, u', p'⟩ := t
    obtain ⟨hall, hnd, hty, rfl, rfl, rfl, rfl⟩ := into_decl_loop_ok sig inp u false _ nm ty u' p' hs
    cases Result.ok_injective h3
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, valid_name_ok hr, fun q hq => hall q (by simpa [sliceRest, alloc.vec.Vec.val] using hq),
      hnd, hty⟩


/-- General specification of `declaration.Signature.into_decl` for any `kind`, `unsafe_`, and
`partial` flags (reuses `valid_name_ok`, `into_decl_loop_ok`, and `into_decl_loop_err`). -/
theorem signature_into_decl_ok {inp : parse.Input} {sig : declaration.Signature}
    {k : env.Kind} {u p : Bool} {d : env.Decl}
    (h : declaration.Signature.into_decl sig inp k u p = Result.ok (.Ok d)) :
    d.name = sig.name ∧ d.params = sig.params ∧ d.ty = sig.ty ∧
    d.kind = k ∧ d.unsafe_ = u ∧ d.«partial» = p ∧ d.identity = none ∧
    (∃ x, arenaCell inp.env.names d.name.val = some x) ∧
    d.params.val.Nodup ∧
    (∃ x, arenaCell inp.t.scope.nodes d.ty.val = some x) := by
  unfold declaration.Signature.into_decl at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h1
  | Ok u0 =>
    cases u0
    simp only at h1
    obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    obtain ⟨sres, hs, h3⟩ := bind_eq_ok h2
    cases sres with
    | inl r1 =>
      cases Result.ok_injective h3
      obtain ⟨e, he⟩ := into_decl_loop_err sig inp u p _ _ hs
      cases he
    | inr t =>
      rcases t with ⟨nm, ty, u', p'⟩
      cases Result.ok_injective h3
      obtain ⟨_, hnd, hty, rfl, rfl, rfl, rfl⟩ := into_decl_loop_ok sig inp u p _ _ _ _ _ hs
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, valid_name_ok hr, hnd, hty⟩

theorem insertByKey_perm {T K : Type} (cmp : K → K → Result Ordering) (item : T × K) :
    ∀ (l r : List (T × K)), StdModel.insertByKey cmp item l = ok r → r.Perm (item :: l)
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
    ∀ (l acc r : List (T × K)), StdModel.insertionSortByKeyGo cmp acc l = ok r → r.Perm (acc ++ l)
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
    ∀ (l r : List (T × K)), StdModel.insertionSortByKey cmp l = ok r → r.Perm l
  | [], r, h => by
    simp only [StdModel.insertionSortByKey] at h
    cases Result.ok_injective h
    exact List.Perm.refl _
  | x :: xs, r, h => by
    simp only [StdModel.insertionSortByKey] at h
    simpa using insertionSortByKeyGo_perm cmp xs [x] r h

theorem mapKeys_fst {T K F : Type} (cm : F → T → Result (K × F)) :
    ∀ (l : List T) (f : F) (r : List (T × K)) (f' : F), StdModel.mapKeys cm f l = ok (r, f') → r.map Prod.fst = l
  | [], f, r, f', h => by
    simp only [StdModel.mapKeys] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | x :: xs, f, r, f', h => by
    simp only [StdModel.mapKeys] at h
    obtain ⟨⟨k, f1⟩, -, h1⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h1
    obtain ⟨⟨rest, f2⟩, hr, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    simp [mapKeys_fst cm xs f1 rest f2 hr]

/-- `[T]::sort_by_key` permutes the slice. -/
theorem sort_by_key_mem {T K F : Type} {inst : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K}
    {s s' : Slice T} {f : F} (h : alloc.slice.Slice.sort_by_key inst ord s f = ok s') :
    ∀ x ∈ s'.val, x ∈ s.val := by
  unfold alloc.slice.Slice.sort_by_key at h
  obtain ⟨⟨keyed, f1⟩, hk, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨sorted, hs, h2⟩ := bind_eq_ok h1
  split at h2
  · cases Result.ok_injective h2
    intro x hx
    simp only [Slice.from_val] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [← mapKeys_fst _ _ _ _ _ hk]
    exact List.mem_map.mpr ⟨p, (insertionSortByKey_perm _ _ _ hs).subset hp, rfl⟩
  · simp at h2

/-- `inductive::ordered_ctors` (`inductive.rs:510-517`) reorders the constructors. -/
theorem ordered_ctors_mem {inds : Slice inductive.Ind} {ctors ctorsO : alloc.vec.Vec inductive.Ctor}
    (h : inductive.ordered_ctors inds ctors = ok (.Ok ctorsO)) : ∀ c ∈ ctorsO.val, c ∈ ctors.val := by
  unfold inductive.ordered_ctors at h
  obtain ⟨order, -, h1⟩ := bind_eq_ok h
  dsimp only at h1
  split at h1
  · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
  · obtain ⟨b, -, h2⟩ := bind_eq_ok h1
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
    | true =>
      simp only [↓reduceIte, lift, alloc.vec.Vec.deref_mut, bind_ok] at h2
      obtain ⟨s3, hs3, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      exact sort_by_key_mem hs3

/-- A constructor `add_typed` reads from the typed constructor `cb` of the type named `nm`, in a block with
`np` parameters. -/
def CtorFromBlock (inp : parse.Input) (np nm : U32) (cb : declaration.Constructor) (c : inductive.Ctor) : Prop :=
  IntoDeclFacts inp cb.signature cb.unsafe_ c.d ∧ c.induct = nm ∧ c.params.val = np.val ∧ c.fields.val = cb.fields.val

/-- `inductive::add_typed`'s constructor loop (`inductive.rs:538-550`): the constructors read are the
type's constructors. -/
theorem add_typed_ctors_ok (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (iter1 : alloc.vec.into_iter.IntoIter declaration.Inductive) (i1 : U32)
    (b : Bool) (nm : U32) :
    ∀ iter (ctors ctors' : alloc.vec.Vec inductive.Ctor),
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b nm = ok (.inl ctors') →
      ∀ c ∈ ctors'.val, c ∈ ctors.val ∨ ∃ cb ∈ iter.iter.val, CtorFromBlock input i nm cb c := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors ctors' h
  obtain ⟨⟨o, iter2⟩, hn, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases enumIntoIter_next hn with ⟨rfl, -⟩ | ⟨k, cb, rfl, he⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact fun c hc => .inl hc
  · simp only at h1
    obtain ⟨r, -, h2⟩ := bind_eq_ok h1
    obtain ⟨r1, hme, h3⟩ := bind_eq_ok h2
    obtain ⟨s1, hs1, h4⟩ := bind_eq_ok h3
    cases r with
    | Err _ =>
      unfold core.result.Result.map_err at hme
      obtain ⟨_, -, hme⟩ := bind_eq_ok hme
      cases Result.ok_injective hme
      simp only at hs1
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs2
      cases Result.ok_injective h4
    | Ok val =>
      unfold core.result.Result.map_err at hme
      cases Result.ok_injective hme
      simp only at hs1
      obtain ⟨r2, hid, hs2⟩ := bind_eq_ok hs1
      cases r2 with
      | Err _ =>
        cases Result.ok_injective hs2
        cases Result.ok_injective h4
      | Ok val1 =>
        simp only at hs2
        obtain ⟨i2, -, hs3⟩ := bind_eq_ok hs2
        obtain ⟨i3, hi3, hs4⟩ := bind_eq_ok hs3
        obtain ⟨i4, hi4, hs5⟩ := bind_eq_ok hs4
        obtain ⟨ctors1, hpush, hs6⟩ := bind_eq_ok hs5
        cases Result.ok_injective hs6
        simp only at h4
        have hrec := ih _ _ _ h4
        intro c hc
        rcases hrec c hc with hc1 | ⟨cb', hcb', hf⟩
        · rw [Layered.Nbe.vec_push hpush] at hc1
          rcases List.mem_append.mp hc1 with hc2 | hc2
          · exact .inl hc2
          · simp only [List.mem_singleton] at hc2
            subst hc2
            simp only [lift] at hi3 hi4
            cases Result.ok_injective hi3
            cases Result.ok_injective hi4
            exact .inr ⟨cb, by rw [he]; exact List.mem_cons_self,
              into_decl_ok hid, rfl, cast_usize_val i, cast_usize_val cb.fields⟩
        · exact .inr ⟨cb', by rw [he]; exact List.mem_cons_of_mem _ hcb', hf⟩

/-- `inductive::add_typed`'s constructor loop (`inductive.rs:538-550`) stops early only on an error. -/
theorem add_typed_ctors_err (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (iter1 : alloc.vec.into_iter.IntoIter declaration.Inductive) (i1 : U32)
    (b : Bool) (nm : U32) :
    ∀ iter (ctors : alloc.vec.Vec inductive.Ctor) r,
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b nm = ok (.inr r) → ∃ e, r = .Err e := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors r h
  unwind h
  all_goals first
    | (have h' := Result.ok_injective h; simp only [Sum.inr.injEq] at h'; subst h'; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h)
    | exact ih _ _ _ h

/-- An inductive type `add_typed` reads from the typed type `tyb`, in a block with `np` parameters. -/
def IndFromBlock (inp : parse.Input) (np : U32) (tyb : declaration.Inductive) (ind : inductive.Ind) : Prop :=
  IntoDeclFacts inp tyb.signature tyb.unsafe_ ind.d ∧ ind.params.val = np.val ∧ ind.indices.val = tyb.indices.val

/-- `inductive::add_typed` loop (`inductive.rs:525-557`): every type of the block becomes an inductive type
and every constructor a constructor of it, as `Signature::into_decl` reads them, and the block is checked
over the header the types give. -/
theorem add_typed_loop_ok (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) out,
      inductive.add_typed_loop0 iter input i names inds ctors = ok (.Ok (), out) →
      ∃ (inds' : alloc.vec.Vec inductive.Ind) (ctors0 ctorsO : alloc.vec.Vec inductive.Ctor)
        (header : inductive.BlockHeader) (input1 : parse.Input),
        (∀ ind ∈ inds'.val, ind ∈ inds.val ∨ ∃ tyb ∈ iter.val, IndFromBlock input i tyb ind) ∧
        (∀ c ∈ ctors0.val, c ∈ ctors.val ∨
          ∃ tyb ∈ iter.val, ∃ cb ∈ tyb.constructors.val, CtorFromBlock input i tyb.signature.name cb c) ∧
        inductive.block_header input (alloc.vec.Vec.deref inds') = ok (.Ok header, input1) ∧
        inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors0 = ok (.Ok ctorsO) ∧
        inductive.check_block input1 inds' ctorsO header .Generated = ok (.Ok (), out) := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors out h
  obtain ⟨⟨o, iter1⟩, hn, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases intoIter_next hn with ⟨rfl, -⟩ | ⟨tyb, rfl, he⟩
  · simp only at h1
    obtain ⟨⟨r, input1⟩, hbh, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
    | Ok header =>
    simp only at h2
    obtain ⟨r1, hoc, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
    | Ok ctorsO =>
      exact ⟨inds, ctors, ctorsO, header, input1, fun ind h => .inl h, fun c h => .inl h, hbh, hoc, h3⟩
  · simp only at h1
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨_, -, h3⟩ := bind_eq_ok h2
    obtain ⟨_, -, h4⟩ := bind_eq_ok h3
    obtain ⟨r, hid, h5⟩ := bind_eq_ok h4
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok val =>
    simp only at h5
    obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
    obtain ⟨i4, hi4, h7⟩ := bind_eq_ok h6
    obtain ⟨_, -, h8⟩ := bind_eq_ok h7
    obtain ⟨inds1, hpush, h9⟩ := bind_eq_ok h8
    obtain ⟨ii, hii, h10⟩ := bind_eq_ok h9
    obtain ⟨iter2, hiter2, h11⟩ := bind_eq_ok h10
    obtain ⟨s1, hs1, h12⟩ := bind_eq_ok h11
    unfold alloc.vec.IntoIteratorVec.into_iter at hii
    cases Result.ok_injective hii
    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] at hiter2
    cases Result.ok_injective hiter2
    cases s1 with
    | inr r1 =>
      obtain ⟨e, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ hs1
      cases (Prod.mk.inj (Result.ok_injective h12)).1
    | inl v1 =>
    have hcs := add_typed_ctors_ok _ _ _ _ _ _ _ _ _ _ _ hs1
    obtain ⟨inds', ctors0, ctorsO, header, input1, hinds, hctors, hbh, hoc, hcb⟩ := ih iter1 inds1 v1 out h12
    simp only [lift] at hi3 hi4
    cases Result.ok_injective hi3
    cases Result.ok_injective hi4
    refine ⟨inds', ctors0, ctorsO, header, input1, fun ind hind => ?_, fun c hc => ?_, hbh, hoc, hcb⟩
    · rcases hinds ind hind with h | ⟨tyb', ht', hf⟩
      · rw [Layered.Nbe.vec_push hpush] at h
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h
          subst h
          exact .inr ⟨tyb, by rw [he]; exact List.mem_cons_self, into_decl_ok hid, cast_usize_val i,
            cast_usize_val tyb.indices⟩
      · exact .inr ⟨tyb', by rw [he]; exact List.mem_cons_of_mem _ ht', hf⟩
    · rcases hctors c hc with h | ⟨tyb', ht', hf⟩
      · rcases hcs c h with h' | ⟨cb, hcb', hf'⟩
        · exact .inl h'
        · exact .inr ⟨tyb, by rw [he]; exact List.mem_cons_self, cb, hcb', hf'⟩
      · exact .inr ⟨tyb', by rw [he]; exact List.mem_cons_of_mem _ ht', hf⟩

/-- `inductive::add_typed` (`inductive.rs:518-557`): the typed block is checked as a block of generated
recursors over the header of its types, on the input with the header's universe levels interned; its
inductive types and constructors are the block's, as `Signature::into_decl` reads them. -/
theorem add_typed_ok {input out : parse.Input} {block : declaration.InductiveBlock}
    (h : inductive.add_typed input block = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctorsO : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (input1 : parse.Input),
      (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock input block.params tyb ind) ∧
      (∀ c ∈ ctorsO.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
        CtorFromBlock input block.params tyb.signature.name cb c) ∧
      inductive.block_header input (alloc.vec.Vec.deref inds) = ok (.Ok header, input1) ∧
      inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = ok (.Ok ctorsO) ∧
      inductive.check_block input1 inds ctorsO header .Generated = ok (.Ok (), out) := by
  unfold inductive.add_typed at h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inds, ctors0, ctorsO, header, input1, hinds, hctors, hbh, hoc, hcb⟩ :=
    add_typed_loop_ok _ _ _ _ _ _ _ h1
  refine ⟨inds, ctors0, ctorsO, header, input1, fun ind hind => ?_, fun c hc => ?_, hbh, hoc, hcb⟩
  · rcases hinds ind hind with h | h
    · simp [alloc.vec.Vec.new] at h
    · exact h
  · rcases hctors c (ordered_ctors_mem hoc c hc) with h | h
    · simp [alloc.vec.Vec.new] at h
    · exact h

#print axioms add_typed_ok

/-- `inductive::add_typed` (`inductive.rs:518-557`) on an input satisfying the invariants: the block is
`check_block`'s run on the input with the header's universe levels interned, which satisfies every
invariant `check_block_generated_ok` reads, with the header's names the types' names. -/
theorem add_typed_block_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {input out : parse.Input} {block : declaration.InductiveBlock} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (h : inductive.add_typed input block = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (input1 : parse.Input),
      inductive.check_block input1 inds ctors header .Generated = ok (.Ok (), out) ∧
      (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock input block.params tyb ind) ∧
      (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
        CtorFromBlock input block.params tyb.signature.name cb c) ∧
      header.names.val = inds.val.map (·.d.name) ∧ header.np.val < 2 ^ 32 ∧
      input1 = { input with t := input1.t } ∧
      ArenaExtends input.t.scope.nodes input1.t.scope.nodes ∧ ArenaExtends input.t.u.levels input1.t.u.levels ∧
      StoreOK input1.t.u.levels input1.t.scope ∧ LevelArenaWF input1.t.u.levels ∧ InstOK input1.t ∧
      EnvOK input1.t input1.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input1.env synthetic.Context.LIVE = ok kn ∧
      StoreInvAt input1.t input1.env kn input1.checks ∧ NameTablesOK input1.env := by
  obtain ⟨inds, -, ctorsO, header, input1, hindsB, hctorsB, hbh, -, hcb⟩ := add_typed_ok h
  obtain ⟨hnames, i0, hi0, hnp, -, hpl, hinp1⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxN : ArenaExtends input.t.scope.nodes input1.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have hev : input1.env = input.env := by rw [hinp1]
  have hck : input1.checks = input.checks := by rw [hinp1]
  have hE1 : EnvOK input1.t input.env synthetic.Context.LIVE rows := hEI.grow hxN hlwI.mem hlw1.mem hxL
  refine ⟨inds, ctorsO, header, input1, hcb, hindsB, hctorsB, by simpa [vec_deref_val] using hnames, ?_, hinp1, hxN, hxL, hok1,
    hlw1, hinst1, by rw [hev]; exact hE1, by rw [hev]; exact hKI,
    by rw [hev, hck]; exact hstI.terms_grow hF hokI hlwI hEI hE1 hxN hxL, by rw [hev]; exact hntI⟩
  obtain ⟨tyb, -, -, hp0, -⟩ := hindsB i0 (List.mem_of_getElem? (by simpa [vec_deref_val] using hi0))
  rw [hnp, hp0]
  exact block.params.hBounds

#print axioms add_typed_block_ok
#print axioms collect_map_slice
#print axioms StoreInvAt.terms_grow

end Layered.Check
