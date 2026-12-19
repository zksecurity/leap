import Layered.Check.NestedRestoreBasics

/-!
# Converting a submitted signature into a row

`Signature::into_decl` validates the name, the parameters and the type of a submitted signature and builds the row with the requested kind and flags.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A step of an enumerated vector iterator yields the current count with the next element and counts it. -/
theorem enumIntoIter_next_count {T : Type}
    {e e' : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter T)} {o : Option (Usize × T)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter T) e =
      Result.ok (o, e')) :
    (o = none ∧ e.iter.val = []) ∨
      ∃ x, o = some (e.count, x) ∧ e.iter.val = x :: e'.iter.val ∧ e'.count.val = e.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o1, it1⟩, hn, h1⟩ := bind_eq_ok h
  rcases intoIter_next hn with ⟨rfl, he⟩ | ⟨x, rfl, he⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact .inl ⟨rfl, he⟩
  · obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    refine .inr ⟨x, rfl, he, ?_⟩
    have h := UScalar.add_equiv e.count 1#usize
    rw [hc] at h
    simp at h
    dsimp only
    omega

/-- The hashed loop of `parse::has_duplicates` (`parse.rs`), run to its end, saw no name twice and none it had
seen before. -/
theorem has_duplicates_loop1_unique :
    ∀ (iter : core.slice.iter.Iter U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.has_duplicates_loop1 iter seen = Result.ok (Sum.inl ()) →
      (sliceRest iter).Nodup ∧ ∀ p ∈ sliceRest iter, ¬ SetMem seen p := by
  partial_induct parse.has_duplicates_loop1
  intro loop ih iter seen h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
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
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨hbt, -, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    cases b with
    | false => cases Result.ok_injective h2
    | true =>
      simp only [↓reduceIte] at h2
      obtain ⟨hnd, hdis⟩ := ih iter1 seen1 h2
      rw [hcons]
      refine ⟨List.nodup_cons.mpr ⟨fun hn => hdis n hn ((hmem n).mpr (.inl rfl)), hnd⟩, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hbt rfl
      · exact fun hs => hdis p hp ((hmem p).mpr (.inr hs))

private theorem nodup_of_short {xs : List U32} (len : xs.length ≤ 1) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons a xs =>
    have empty : xs.length = 0 := by simp only [List.length_cons] at len; omega
    rw [List.length_eq_zero_iff.mp empty]
    simp

private theorem next_index_val {i : Usize} (bound : i.val < Usize.max) :
    (i.wrapping_add 1#usize).val = i.val + 1 :=
  Leap.Refinement.Models.usize_wrapping_add_val _ _ (by change i.val + 1 ≤ Usize.max; omega)

private theorem indexed_of_slice {α : Type} {s : Slice α} {i : Usize} {x : α}
    (lt : i.val < s.val.length) (h : Slice.index_usize s i = .ok x) : s.val[i.val] = x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt] at h
  exact Result.ok_injective h

private theorem pair_scan_no_match (names : Slice U32) (i : Usize) (n other : U32) :
    ∀ j, parse.has_duplicates_loop0_loop0 names i n j other = .ok (.inr ()) →
      n ∉ names.val.drop j.val := by
  partial_induct parse.has_duplicates_loop0_loop0
  intro loop ih j h
  dsimp only at h
  by_cases test : j < Slice.len names
  · rw [ite_eq_left test] at h
    obtain ⟨x, read, h⟩ := bind_eq_ok h
    by_cases same : x = n
    · rw [ite_eq_left same] at h
      cases Result.ok_injective h
    · rw [ite_eq_right same] at h
      simp only [lift, bind_ok] at h
      have inside : j.val < names.val.length := test
      have bump := next_index_val (inside.trans_le names.property)
      have rest := ih _ h
      rw [bump] at rest
      rw [List.drop_eq_getElem_cons inside, indexed_of_slice inside read]
      exact fun mem => (List.mem_cons.mp mem).elim (fun eq => same eq.symm) rest
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt test)]
    exact List.not_mem_nil

/-- The pairwise loop of `parse::has_duplicates` (`parse.rs`) answering `false` from position `i` finds the names
from `i` on pairwise distinct. -/
theorem has_duplicates_loop0_false (names : Slice U32) :
    ∀ (i : Usize), parse.has_duplicates_loop0 names i = Result.ok false → (names.val.drop i.val).Nodup := by
  partial_induct parse.has_duplicates_loop0
  intro loop ih i h
  by_cases inside : i.val < names.val.length
  · have bump := next_index_val (inside.trans_le names.property)
    simp only [lift, bind_ok] at h
    by_cases more : i.wrapping_add 1#usize < Slice.len names
    · rw [ite_eq_left more] at h
      peel h as ⟨x, read⟩
      peel h as ⟨hit, scan⟩
      cases hit with
      | inl u =>
        simp only [bind_ok] at h
        cases u
        cases Result.ok_injective h
      | inr u =>
        simp only [bind_ok] at h
        cases u
        have rest := pair_scan_no_match names i x x _ scan
        have nodup := ih _ h
        rw [bump] at rest nodup
        rw [List.drop_eq_getElem_cons inside, indexed_of_slice inside read]
        exact List.nodup_cons.mpr ⟨rest, nodup⟩
    · apply nodup_of_short
      have count : names.val.length ≤ (i.wrapping_add 1#usize).val := Nat.le_of_not_gt more
      rw [List.length_drop, bump] at *
      omega
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt inside)]
    exact List.nodup_nil

theorem has_duplicates_false {ps : Slice U32} (h : parse.has_duplicates ps = Result.ok false) : ps.val.Nodup := by
  unfold parse.has_duplicates at h
  by_cases short : Slice.len ps ≤ 1#usize
  · exact nodup_of_short short
  · rw [ite_eq_right short] at h
    by_cases small : Slice.len ps ≤ 16#usize
    · rw [ite_eq_left small] at h
      exact has_duplicates_loop0_false ps 0#usize h
    · rw [ite_eq_right small] at h
      obtain ⟨seen, _, h⟩ := bind_eq_ok h
      obtain ⟨iter, makeIter, h⟩ := bind_eq_ok h
      obtain ⟨hit, scan, h⟩ := bind_eq_ok h
      cases hit with
      | inr _ => cases Result.ok_injective h
      | inl u =>
        cases u
        unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at makeIter
        cases Result.ok_injective makeIter
        simpa [sliceRest] using (has_duplicates_loop1_unique _ _ scan).1

theorem valid_name_ok {inp : parse.Input} {n : U32} (h : declaration.Input.valid_name inp n = Result.ok (.Ok ())) :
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

/-- `Storage::try_view_node` succeeds only on handles with an occupied slot in `s.packed`. -/
theorem try_view_node_packed {s : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (h : scope_backend.Storage.try_view_node s e = Result.ok (some nv)) :
    ∃ x, arenaCell s.packed e.val = some x := by
  unfold scope_backend.Storage.try_view_node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some x => exact ⟨x, by simpa [cast_usize_val] using try_get_cell ho⟩

theorem valid_expr_ok {inp : parse.Input} {e : U32} (h : declaration.Input.valid_expr inp e = Result.ok (.Ok ())) :
    ∃ x, arenaCell inp.t.scope.packed e.val = some x := by
  unfold declaration.Input.valid_expr at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at h1
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
  | some nv => exact try_view_node_packed ho

/-- What `Signature::into_decl` (`declaration.rs:167-191`) guarantees of the declaration it builds. -/
def IntoDeclFacts (inp : parse.Input) (sig : declaration.Signature) (u : Bool) (d : env.Decl) : Prop :=
  d.name = sig.name ∧ d.params = sig.params ∧ d.ty = sig.ty ∧ d.kind = .Axiom ∧ d.unsafe_ = u ∧
    d.«partial» = false ∧ (∃ x, arenaCell inp.env.names d.name.val = some x) ∧
    (∀ p ∈ d.params.val, ∃ x, arenaCell inp.env.names p.val = some x) ∧ d.params.val.Nodup ∧
    ∃ x, arenaCell inp.t.scope.packed d.ty.val = some x

theorem into_decl_loop_ok (s : declaration.Signature) (inp : parse.Input) (u p : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) (nm ty : U32) (u' p' : Bool),
      declaration.Signature.into_decl_loop iter s inp u p = Result.ok (.inr (nm, ty, u', p')) →
      (∀ q ∈ sliceRest iter, ∃ x, arenaCell inp.env.names q.val = some x) ∧ s.params.val.Nodup ∧
        (∃ x, arenaCell inp.t.scope.packed s.ty.val = some x) ∧ nm = s.name ∧ ty = s.ty ∧ u' = u ∧ p' = p := by
  partial_induct declaration.Signature.into_decl_loop
  intro loop ih iter nm ty u' p' h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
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
      declaration.Signature.into_decl_loop iter s inp u p = Result.ok (.inl r) → ∃ e, r = .Err e := by
  partial_induct declaration.Signature.into_decl_loop
  intro loop ih iter r h
  unwind h
  all_goals first
    | (have h' := Result.ok_injective h; simp only [Sum.inl.injEq] at h'; subst h'; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h)
    | exact ih _ _ h

/-- `Signature::into_decl` (`declaration.rs:167-191`) with kind `Axiom` and not partial. -/
theorem into_decl_ok {inp : parse.Input} {sig : declaration.Signature} {u : Bool} {d : env.Decl}
    (h : declaration.Signature.into_decl sig inp .Axiom u false = Result.ok (.Ok d)) : IntoDeclFacts inp sig u d := by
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
    (∃ x, arenaCell inp.t.scope.packed d.ty.val = some x) := by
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

end Layered.Check
