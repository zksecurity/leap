module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds

/-!
# Declaration Composition (`Declaration.names`, `declare_inner`, `declare`, `register_installed`)

Proves the declaration-composition layer over `Kernel.declaration.Declaration.names`,
`Kernel.declaration.Input.declare_inner`, `Kernel.declaration.Input.declare`, and
`Kernel.parse.views.Input.register_installed`:

- Exact characterization of `Declaration.names` across all seven `Declaration` variants.
- Freshness extraction from `names.iter().any(...)` to per-name absence in `env.decls`.
- Proof that `identical_redeclaration` cannot return `.Ok true` on any fresh declaration across
  all seven variants (including empty and non-empty inductive and mutual blocks).
- Pre-state name-bound extraction (`n.val < sessionArenaLen self.env.names`) from
  `Signature.into_decl` / `declaration.Input.valid_name` and `SessionArenaBackingWF self.env.names`
  for every fresh successful `declare_inner` return.
- End-to-end composition of `declare_inner` and `declare` into `SessionDeclareInv`, deriving and
  transporting `hnames` across `declare_inner` into `parse_views_register_installed_inv` on the
  fresh + success + `in_module` path while covering non-fresh, non-module, and inner `Err` paths.

Scope conditions:
- `parse_input_declare_inner_inv_of_backends` and `parse_input_declare_inv_of_backends` are
  conditional on the four explicit backend transition hypotheses (`parse.Input.install`,
  `declaration.Input.mutual_definition_block`, `quotient.declare`, and `inductive.add_typed`),
  which are not discharged in this module. Until those four backends are discharged separately,
  no unconditional `declaration.Input.declare` preservation theorem exists here.
- `declare_inner_fresh_ok_names_lt`, `parse_input_declare_inv_of_inner`, and
  `parse_input_declare_inv_of_backends` require entry arena backing
  `SessionArenaBackingWF self.env.names`, whose whole-reader-loop supply depends on the companion
  `SessionInputBacking` preservation theorems.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Public Specifications and Invariant Bundle -/

/-- Exact `storage.Map.contains_key` lookup on `e.decls` used by `declaration.Input.declare` and
`declaration.identical.Input.identical_redeclaration`. -/
noncomputable abbrev envDeclContainsKey (e : Kernel.env.Environment) (n : Std.U32) : Result Bool :=
  Kernel.storage.Map.contains_key
    Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket Std.U32)
    Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
    (alloc.sync.Arc.deref e.decls) n

/-- Pure specification of the first component (`names`) returned by
`Kernel.declaration.Declaration.names`. -/
def declarationNames : Kernel.declaration.Declaration → List Std.U32
  | .Axiom sig _ => [sig.name]
  | .Definition sig _ _ _ => [sig.name]
  | .Theorem sig _ => [sig.name]
  | .Opaque sig _ _ => [sig.name]
  | .Inductive block =>
      block.types.val.flatMap (fun t =>
        t.signature.name :: t.constructors.val.map (·.signature.name))
  | .Quotient sig _ => [sig.name]
  | .MutualDefinitions defs _ => defs.val.map (·.signature.name)

/-- Pure specification of the second component (`types`) returned by
`Kernel.declaration.Declaration.names`. -/
def declarationTypes : Kernel.declaration.Declaration → List Std.U32
  | .Inductive block => block.types.val.map (·.signature.name)
  | _ => []

/-- Nine-conjunct session invariant transition bundle across declaration operations, matching
`SessionViewBounds.parse_views_register_installed_inv` with `env.written = none` preservation
(since `env.Environment.insert_arc` appends when `env.written = some _`). The two `.base`
equalities transport `SessionArenaBackingWF` and `SessionArenaFlatOK` on both `env.names` and
`env.name_keys`. -/
def SessionDeclareInv (self self' : Kernel.parse.Input) (bounds niBounds : List Nat) : Prop :=
  SessionCoreWF self' ∧
  self'.env.names.base = self.env.names.base ∧
  self'.env.name_keys.base = self.env.name_keys.base ∧
  SessionViewsCopiesInv self' bounds ∧
  SessionNameInternFrames self'.env.name_intern niBounds ∧
  (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
  self'.clique = self.clique ∧
  (self.env.written = none → self'.env.written = none) ∧
  sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names

/-! ## Private Basic Helpers -/

private theorem vec_push_val_sdc {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem vec_slice_val_sdc {T : Type _} (v : alloc.vec.Vec T) :
    v.slice.val = v.val := rfl

private theorem vec_deref_val_sdc {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref
  exact Slice.from_val v.val v.property

private theorem slice_iter_next_some_sdc {T : Type _} {it it' : core.slice.iter.Iter T} {x : T}
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (some x, it')) :
    ∃ hlt : it.i < it.slice.val.length,
      x = it.slice.val[it.i]'hlt ∧
      it' = { it with i := it.i + 1 } ∧
      it.slice.val.drop it.i = x :: it.slice.val.drop (it.i + 1) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hlt
    have hlt' : it.i < it.slice.val.length := hlt
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨hx, rfl⟩
    cases hx
    refine ⟨hlt', rfl, rfl, ?_⟩
    exact List.drop_eq_getElem_cons hlt'
  · cases (Prod.mk.inj (Result.ok_injective h)).1

private theorem slice_iter_next_none_sdc {T : Type _} {it it' : core.slice.iter.Iter T}
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (none, it')) :
    it.slice.val.drop it.i = [] := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i hge
    exact List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)

private theorem into_iter_next_some_sdc {T : Type _}
    {it it' : alloc.vec.into_iter.IntoIter T} {x : T}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = .ok (some x, it')) :
    it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i hd tl hval
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨hx, rfl⟩
    cases hx
    simpa [alloc.vec.Vec.from_val] using hval

private theorem into_iter_next_none_sdc {T : Type _}
    {it it' : alloc.vec.into_iter.IntoIter T}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = .ok (none, it')) :
    it.val = [] := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · assumption
  · cases (Prod.mk.inj (Result.ok_injective h)).1

private theorem envDeclContainsKey_false_get_none
    {e : Kernel.env.Environment} {n : Std.U32}
    (h : envDeclContainsKey e n = .ok false) :
    Kernel.storage.Map.get
      Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash
      Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket Std.U32)
      Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref e.decls) n = .ok none := by
  unfold envDeclContainsKey Kernel.storage.Map.contains_key at h
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  cases o with
  | none => exact ho
  | some _ =>
    have hb := Result.ok_injective h
    simp [core.option.Option.is_some] at hb

/-! ## Section 1: `Declaration.names` Specification -/

private theorem declaration_names_loop0_loop0_spec :
    ∀ iter names names',
      Kernel.declaration.Declaration.names_loop0_loop0 iter names = .ok names' →
      names'.val = names.val ++ (iter.slice.val.drop iter.i).map (·.signature.name) := by
  partial_induct Kernel.declaration.Declaration.names_loop0_loop0
  intro _ ih iter names names' h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    rw [slice_iter_next_none_sdc hnext]
    simp
  | some c =>
    rcases slice_iter_next_some_sdc hnext with ⟨_, _, rfl, hdrop⟩
    rcases bind_eq_ok h with ⟨names1, hpush, h⟩
    have hrec := ih _ names1 names' h
    rw [hrec, vec_push_val_sdc hpush, hdrop]
    simp [List.append_assoc]

private theorem declaration_names_loop0_spec :
    ∀ iter names types res,
      Kernel.declaration.Declaration.names_loop0 iter names types = .ok res →
      res.1.val = names.val ++ (iter.slice.val.drop iter.i).flatMap (fun t =>
        t.signature.name :: t.constructors.val.map (·.signature.name)) ∧
      res.2.val = types.val ++ (iter.slice.val.drop iter.i).map (·.signature.name) := by
  partial_induct Kernel.declaration.Declaration.names_loop0
  intro _ ih iter names types res h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    rw [slice_iter_next_none_sdc hnext]
    simp
  | some t =>
    rcases slice_iter_next_some_sdc hnext with ⟨_, _, rfl, hdrop⟩
    rcases bind_eq_ok h with ⟨names1, hpush1, h⟩
    rcases bind_eq_ok h with ⟨types1, hpush2, h⟩
    rcases bind_eq_ok h with ⟨iter2, hiter2, h⟩
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter] at hiter2
    cases Result.ok_injective hiter2
    rcases bind_eq_ok h with ⟨names2, hinner, h⟩
    have hin := declaration_names_loop0_loop0_spec _ names1 names2 hinner
    have hrec := ih _ names2 types1 res h
    refine ⟨?_, ?_⟩
    · rw [hrec.1, hin, vec_push_val_sdc hpush1, hdrop, vec_slice_val_sdc]
      simp [List.append_assoc]
    · rw [hrec.2, vec_push_val_sdc hpush2, hdrop]
      simp [List.append_assoc]

private theorem declaration_names_loop1_spec :
    ∀ iter names names',
      Kernel.declaration.Declaration.names_loop1 iter names = .ok names' →
      names'.val = names.val ++ (iter.slice.val.drop iter.i).map (·.signature.name) := by
  partial_induct Kernel.declaration.Declaration.names_loop1
  intro _ ih iter names names' h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    rw [slice_iter_next_none_sdc hnext]
    simp
  | some d =>
    rcases slice_iter_next_some_sdc hnext with ⟨_, _, rfl, hdrop⟩
    rcases bind_eq_ok h with ⟨names1, hpush, h⟩
    have hrec := ih _ names1 names' h
    rw [hrec, vec_push_val_sdc hpush, hdrop]
    simp [List.append_assoc]

/-- Exact characterization of `Kernel.declaration.Declaration.names` across all seven
`Declaration` variants. -/
theorem declaration_names_spec
    {decl : Kernel.declaration.Declaration} {names types : alloc.vec.Vec Std.U32}
    (h : Kernel.declaration.Declaration.names decl = .ok (names, types)) :
    names.val = declarationNames decl ∧ types.val = declarationTypes decl := by
  unfold Kernel.declaration.Declaration.names at h
  cases decl with
  | Axiom sig _ | Definition sig _ _ _ | Theorem sig _ | Opaque sig _ _ | Quotient sig _ =>
    rcases bind_eq_ok h with ⟨names1, hpush, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨by simp [vec_push_val_sdc hpush, alloc.vec.Vec.new, declarationNames],
      by simp [alloc.vec.Vec.new, declarationTypes]⟩
  | Inductive block =>
    rcases bind_eq_ok h with ⟨iter, hiter, h⟩
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter] at hiter
    cases Result.ok_injective hiter
    have hloop := declaration_names_loop0_spec _ _ _ (names, types) h
    simpa [alloc.vec.Vec.new, vec_slice_val_sdc, declarationNames, declarationTypes] using hloop
  | MutualDefinitions defs _ =>
    rcases bind_eq_ok h with ⟨iter, hiter, h⟩
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter] at hiter
    cases Result.ok_injective hiter
    rcases bind_eq_ok h with ⟨names1, hloop, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hl := declaration_names_loop1_spec _ _ names1 hloop
    exact ⟨by simpa [alloc.vec.Vec.new, vec_slice_val_sdc, declarationNames] using hl,
      by simp [alloc.vec.Vec.new, declarationTypes]⟩

/-- Every inductive type name in `declarationTypes decl` also appears in `declarationNames decl`. -/
theorem declaration_types_subset_names
    (decl : Kernel.declaration.Declaration) {n : Std.U32}
    (hn : n ∈ declarationTypes decl) :
    n ∈ declarationNames decl := by
  cases decl with
  | Inductive block =>
    simp only [declarationTypes, List.mem_map] at hn
    rcases hn with ⟨t, ht, rfl⟩
    simp only [declarationNames, List.mem_flatMap]
    exact ⟨t, ht, by simp⟩
  | Axiom _ _ | Definition _ _ _ _ | Theorem _ _ | Opaque _ _ _ | Quotient _ _
  | MutualDefinitions _ _ =>
    simp [declarationTypes] at hn

/-! ## Section 2: Freshness Extraction (`Iter.any`) and `identical_redeclaration` -/

private theorem declare_any_false_suffix
    {self : Kernel.parse.Input} {names : Slice Std.U32} :
    ∀ k idx it',
      names.val.length - idx = k →
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter Std.U32)
        Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
        ⟨names, idx⟩ self.env = .ok (false, it') →
      ∀ j, idx ≤ j → (hj : j < names.val.length) →
        envDeclContainsKey self.env names.val[j] = .ok false := by
  intro k
  induction k with
  | zero =>
    intro idx _ hk _ j hle hj
    omega
  | succ k ih =>
    intro idx it' hk h j hle hj
    rw [StdModel.any] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
    change core.slice.iter.IteratorSliceIter.next ⟨names, idx⟩ = .ok (o, iter1) at hnext
    cases o with
    | none =>
      have hdrop := slice_iter_next_none_sdc hnext
      have hge : names.val.length ≤ idx := List.drop_eq_nil_iff.mp hdrop
      omega
    | some x =>
      rcases slice_iter_next_some_sdc hnext with ⟨hlt, rfl, rfl, _⟩
      rcases bind_eq_ok h with ⟨⟨keep, env1⟩, hcall, h⟩
      change Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
        self.env (names.val[idx]'hlt) = .ok (keep, env1) at hcall
      unfold Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
        at hcall
      rcases bind_eq_ok hcall with ⟨m, hm, hcall⟩
      unfold Kernel.env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      rcases bind_eq_ok hcall with ⟨b, hb, hcall⟩
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
      cases b with
      | true =>
        have h' : Result.ok (true, ({ slice := names, i := idx + 1 } : core.slice.iter.Iter Std.U32)) =
            Result.ok (false, it') := h
        cases (Prod.mk.inj (Result.ok_injective h')).1
      | false =>
        by_cases hjeq : j = idx
        · subst hjeq; exact hb
        · exact ih (idx + 1) it' (by omega) h j (by omega) hj

/-- `Iter.any` returning `false` on `declaration.Input.declare.closure` implies every name in
`names` is absent from `self.env.decls`. -/
theorem declare_fresh_all_absent
    {self : Kernel.parse.Input} {names : Slice Std.U32}
    {it' : core.slice.iter.Iter Std.U32}
    (h : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
      ⟨names, 0⟩ self.env = .ok (false, it')) :
    ∀ n ∈ names.val, envDeclContainsKey self.env n = .ok false := by
  intro n hn
  rcases List.mem_iff_getElem.mp hn with ⟨j, hj, rfl⟩
  exact declare_any_false_suffix names.val.length 0 it' (by omega) h j (Nat.zero_le _) hj

private theorem identical_block_loop0_loop1_fresh
    {i : Kernel.parse.Input} {ib : Kernel.declaration.InductiveBlock} :
    ∀ iter used occupied missing res,
      occupied = false →
      (∀ c ∈ iter.slice.val.drop iter.i,
        envDeclContainsKey i.env c.signature.name = .ok false) →
      Kernel.declaration.identical.Input.identical_block_loop0_loop1
        iter i ib used occupied missing = .ok res →
      match res with
      | .inl (i1, _, _, occupied2, _) => i1 = i ∧ occupied2 = false
      | .inr _ => True := by
  partial_induct Kernel.declaration.identical.Input.identical_block_loop0_loop1
  intro _ ih iter used occupied missing res hocc hfresh h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, hocc⟩
  | some c =>
    rcases slice_iter_next_some_sdc hnext with ⟨_, _, rfl, hdrop⟩
    have hc : envDeclContainsKey i.env c.signature.name = .ok false :=
      hfresh c (by rw [hdrop]; simp)
    have hrest : ∀ c' ∈ iter.slice.val.drop (iter.i + 1),
        envDeclContainsKey i.env c'.signature.name = .ok false :=
      fun c' hc' => hfresh c' (by rw [hdrop]; exact List.mem_cons_of_mem _ hc')
    rcases bind_eq_ok h with ⟨⟨b, used1⟩, _, h⟩
    cases b with
    | false =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      trivial
    | true =>
      rcases bind_eq_ok h with ⟨m, hm, h⟩
      unfold Kernel.env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      rcases bind_eq_ok h with ⟨b1, hb1, h⟩
      have hb1F : b1 = false := Result.ok_injective (hb1.symm.trans hc)
      subst hb1F
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih _ used1 occupied true res hocc hrest h

private theorem identical_block_loop0_fresh :
    ∀ iter self ib names used occupied missing b,
      occupied = false →
      (∀ t ∈ iter.slice.val.drop iter.i,
        envDeclContainsKey self.env t.signature.name = .ok false ∧
        ∀ c ∈ t.constructors.val, envDeclContainsKey self.env c.signature.name = .ok false) →
      Kernel.declaration.identical.Input.identical_block_loop0
        iter self ib names used occupied missing = .ok (.Ok b) →
      b = false := by
  partial_induct Kernel.declaration.identical.Input.identical_block_loop0
  intro _ ih iter self ib names used occupied missing b hocc hfresh h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    subst hocc
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  | some t =>
    rcases slice_iter_next_some_sdc hnext with ⟨_, _, rfl, hdrop⟩
    have ht := hfresh t (by rw [hdrop]; simp)
    have hrest : ∀ t' ∈ iter.slice.val.drop (iter.i + 1),
        envDeclContainsKey self.env t'.signature.name = .ok false ∧
        ∀ c ∈ t'.constructors.val, envDeclContainsKey self.env c.signature.name = .ok false :=
      fun t' ht' => hfresh t' (by rw [hdrop]; exact List.mem_cons_of_mem _ ht')
    rcases bind_eq_ok h with ⟨names1, _, h⟩
    rcases bind_eq_ok h with ⟨⟨insOk, used1⟩, _, h⟩
    cases insOk with
    | false =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
    | true =>
      rcases bind_eq_ok h with ⟨m, hm, h⟩
      unfold Kernel.env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      rcases bind_eq_ok h with ⟨b1, hb1, h⟩
      have hb1F : b1 = false := Result.ok_injective (hb1.symm.trans ht.1)
      subst hb1F
      rcases bind_eq_ok h with ⟨⟨occ1, miss1⟩, hpair, h⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hpair
      rcases Prod.mk.inj (Result.ok_injective hpair) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨iter2, hiter2, h⟩
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter] at hiter2
      cases Result.ok_injective hiter2
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      have hinner := identical_block_loop0_loop1_fresh (i := self) (ib := ib) _ used1 occupied true s hocc
        (by simpa [vec_slice_val_sdc] using ht.2) hs
      cases s with
      | inr _ => cases Result.ok_injective h
      | inl tup =>
        rcases tup with ⟨i1, ib1, used2, occupied2, missing2⟩
        rcases hinner with ⟨hi1, rfl⟩
        subst i1
        exact ih _ self ib1 names1 used2 false missing2 b rfl hrest h

private theorem mutual_filterNext_all_false
    {self : Kernel.parse.Input} {defs : Slice Kernel.declaration.MutualDefinition} :
    ∀ k idx res,
      defs.val.length - idx = k →
      (∀ j, idx ≤ j → (hj : j < defs.val.length) →
        envDeclContainsKey self.env defs.val[j].signature.name = .ok false) →
      StdModel.filterNext
        (core.iter.traits.iterator.IteratorSliceIter Kernel.declaration.MutualDefinition)
        Kernel.declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool
        ⟨⟨defs, idx⟩, self⟩ = .ok res →
      res.1 = none := by
  intro k
  induction k with
  | zero =>
    intro idx res hk _ h
    rw [StdModel.filterNext] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
    have hge : ¬ idx < defs.val.length := by omega
    have hnext' : core.slice.iter.IteratorSliceIter.next ⟨defs, idx⟩ =
        .ok (none, ⟨defs, idx⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      simp [hge]
    change core.slice.iter.IteratorSliceIter.next ⟨defs, idx⟩ = .ok (o, iter1) at hnext
    rw [hnext'] at hnext
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    cases Result.ok_injective h
    rfl
  | succ k ih =>
    intro idx res hk hfresh h
    rw [StdModel.filterNext] at h
    rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
    change core.slice.iter.IteratorSliceIter.next ⟨defs, idx⟩ = .ok (o, iter1) at hnext
    cases o with
    | none =>
      have hdrop := slice_iter_next_none_sdc hnext
      have hge : defs.val.length ≤ idx := List.drop_eq_nil_iff.mp hdrop
      omega
    | some x =>
      rcases slice_iter_next_some_sdc hnext with ⟨hlt, rfl, rfl, _⟩
      rcases bind_eq_ok h with ⟨⟨keep, pred1⟩, hcall, h⟩
      change Kernel.declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut
        self (defs.val[idx]'hlt) = .ok (keep, pred1) at hcall
      unfold Kernel.declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut
        at hcall
      rcases bind_eq_ok hcall with ⟨m, hm, hcall⟩
      unfold Kernel.env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      rcases bind_eq_ok hcall with ⟨b1, hb1, hcall⟩
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
      have hb1F : b1 = false := Result.ok_injective (hb1.symm.trans (hfresh idx (Nat.le_refl _) hlt))
      subst hb1F
      exact ih (idx + 1) res (by omega) (fun j hle hj => hfresh j (by omega) hj) h

/-- `identical_redeclaration` cannot return `.Ok true` when every declaration name in
`declarationNames decl` is absent from `self.env.decls` (all seven variants, including empty
and non-empty inductive and mutual blocks). -/
theorem identical_redeclaration_false_of_fresh
    {self : Kernel.parse.Input} {decl : Kernel.declaration.Declaration} {b : Bool}
    (hfresh : ∀ n ∈ declarationNames decl, envDeclContainsKey self.env n = .ok false)
    (h : Kernel.declaration.identical.Input.identical_redeclaration self decl = .ok (.Ok b)) :
    b = false := by
  unfold Kernel.declaration.identical.Input.identical_redeclaration at h
  cases decl with
  | Axiom sig _ | Definition sig _ _ _ | Theorem sig _ | Opaque sig _ _ | Quotient sig _ =>
    have hnone := envDeclContainsKey_false_get_none (hfresh sig.name (by simp [declarationNames]))
    rcases bind_eq_ok h with ⟨m, hm, h⟩
    unfold Kernel.env.Environment.impl.decls at hm
    cases Result.ok_injective hm
    rcases bind_eq_ok h with ⟨o, ho, h⟩
    have ho' : o = none := Result.ok_injective (ho.symm.trans hnone)
    subst ho'
    exact (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  | Inductive block =>
    unfold Kernel.declaration.identical.Input.identical_block at h
    rcases bind_eq_ok h with ⟨used, _, h⟩
    rcases bind_eq_ok h with ⟨iter, hiter, h⟩
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter] at hiter
    cases Result.ok_injective hiter
    refine identical_block_loop0_fresh _ self block _ used false false b rfl ?_ h
    intro t ht
    simp only [List.drop_zero] at ht
    rw [vec_slice_val_sdc] at ht
    refine ⟨hfresh t.signature.name ?_, fun c hc => hfresh c.signature.name ?_⟩
    · simp only [declarationNames, List.mem_flatMap]
      exact ⟨t, ht, by simp⟩
    · simp only [declarationNames, List.mem_flatMap]
      exact ⟨t, ht, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
  | MutualDefinitions defs safety =>
    unfold Kernel.declaration.identical.Input.identical_mutual_definitions at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨hasDup, _, h⟩
    cases hasDup with
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨it1, hit1, h⟩
      simp only [core.slice.Slice.iter] at hit1
      cases Result.ok_injective hit1
      rcases bind_eq_ok h with ⟨flt, hflt, h⟩
      simp only [core.iter.traits.iterator.Iterator.filter.default] at hflt
      cases Result.ok_injective hflt
      rcases bind_eq_ok h with ⟨occupied, hcnt, h⟩
      unfold core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
        StdModel.count at hcnt
      rw [StdModel.countLoop] at hcnt
      rcases bind_eq_ok hcnt with ⟨res, hfn, hcnt⟩
      have hresNone : res.1 = none :=
        mutual_filterNext_all_false (alloc.vec.Vec.deref defs).val.length 0 res (by omega)
          (fun j _ hj => hfresh _ (by
            simp only [declarationNames, List.mem_map]
            exact ⟨(alloc.vec.Vec.deref defs).val[j],
              by simp [vec_deref_val_sdc], rfl⟩))
          hfn
      rcases res with ⟨item, flt'⟩
      dsimp only at hresNone
      subst hresNone
      have hocc0 : occupied = 0#usize := (Result.ok_injective hcnt).symm
      subst hocc0
      simp only [↓reduceIte] at h
      exact (core.result.Result.Ok.inj (Result.ok_injective h)).symm

/-! ## Section 3: Pre-State `hnames` Extraction via `valid_name` -/

/-- Under `SessionArenaBackingWF self.env.names`, a successful `Signature.into_decl` bounds
`sig.name.val` by `sessionArenaLen self.env.names`. -/
theorem signature_into_decl_ok_name_lt
    {sig : Kernel.declaration.Signature} {self : Kernel.parse.Input} {kind : Kernel.env.Kind}
    {unsafe_ isPartial : Bool} {d : Kernel.env.Decl}
    (hbN : SessionArenaBackingWF self.env.names)
    (h : Kernel.declaration.Signature.into_decl sig self kind unsafe_ isPartial = .ok (.Ok d)) :
    sig.name.val < sessionArenaLen self.env.names := by
  unfold Kernel.declaration.Signature.into_decl at h
  rcases bind_eq_ok h with ⟨r, hvn, h⟩
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok u =>
    cases u
    exact declaration_valid_name_ok_lt hbN hvn

private theorem mutual_definition_block_loop_names_lt
    {self : Kernel.parse.Input}
    (hbN : SessionArenaBackingWF self.env.names) :
    ∀ iter safety unsafe_ isPartial decls res,
      Kernel.declaration.Input.mutual_definition_block_loop
        iter self safety unsafe_ isPartial decls = .ok res →
      match res with
      | .inr r => ∃ e, r = .Err e
      | .inl (r, _) =>
        r = .Ok () → ∀ d ∈ iter.val, d.signature.name.val < sessionArenaLen self.env.names := by
  partial_induct Kernel.declaration.Input.mutual_definition_block_loop
  intro _ ih iter safety unsafe_ isPartial decls res h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    have hnil := into_iter_next_none_sdc hnext
    rcases bind_eq_ok h with ⟨p, _, h⟩
    cases Result.ok_injective h
    intro _ d hd
    rw [hnil] at hd
    cases hd
  | some d =>
    have hcons := into_iter_next_some_sdc hnext
    rcases bind_eq_ok h with ⟨rv, _, h⟩
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inl r1 =>
      cases Result.ok_injective h
      cases rv with
      | Err e =>
        have hr := Sum.inl.inj (Result.ok_injective hs)
        exact ⟨e, hr.symm⟩
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨rd, _, hs⟩
        cases rd with
        | Err e =>
          have hr := Sum.inl.inj (Result.ok_injective hs)
          exact ⟨e, hr.symm⟩
        | Ok _ =>
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          cases Result.ok_injective hs
    | inr tup =>
      cases rv with
      | Err _ => cases Result.ok_injective hs
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨rd, hrd, hs⟩
        cases rd with
        | Err _ => cases Result.ok_injective hs
        | Ok val =>
          rcases bind_eq_ok hs with ⟨decls1, _, hs⟩
          have htup := Sum.inr.inj (Result.ok_injective hs)
          subst tup
          have hd_lt : d.signature.name.val < sessionArenaLen self.env.names :=
            signature_into_decl_ok_name_lt hbN hrd
          have hrec := ih iter1 safety unsafe_ isPartial decls1 res h
          cases res with
          | inr r => exact hrec
          | inl p =>
            rcases p with ⟨r, self1⟩
            intro hr d' hd'
            rw [hcons] at hd'
            rcases List.mem_cons.mp hd' with rfl | hd'
            · exact hd_lt
            · exact hrec hr d' hd'

private theorem add_typed_loop0_loop0_names_lt
    {input : Kernel.parse.Input}
    (hbN : SessionArenaBackingWF input.env.names) :
    ∀ iter i names inds ctors iter1 i1 b indName res,
      Kernel.inductive.add_typed_loop0_loop0
        iter input i names inds ctors iter1 i1 b indName = .ok res →
      match res with
      | .inr r => ∃ e, r = .Err e
      | .inl _ => ∀ c ∈ iter.iter.val, c.signature.name.val < sessionArenaLen input.env.names := by
  partial_induct Kernel.inductive.add_typed_loop0_loop0
  intro _ ih iter i names inds ctors iter1 i1 b indName res h
  rcases bind_eq_ok h with ⟨⟨o, iter2⟩, hnext, h⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  rcases bind_eq_ok hnext with ⟨⟨opt, rawIter'⟩, hraw, hnext⟩
  cases opt with
  | none =>
    have hnil := into_iter_next_none_sdc hraw
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    cases Result.ok_injective h
    intro c hc
    rw [hnil] at hc
    cases hc
  | some c =>
    have hcons := into_iter_next_some_sdc hraw
    rcases bind_eq_ok hnext with ⟨cnt', _, hnext⟩
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨r, _, h⟩
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inl r2 =>
      cases Result.ok_injective h
      cases r1 with
      | Err e =>
        rcases bind_eq_ok hs with ⟨e1, _, hs⟩
        have hr := Sum.inl.inj (Result.ok_injective hs)
        exact ⟨e1, hr.symm⟩
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨r2', _, hs⟩
        cases r2' with
        | Err e =>
          have hr := Sum.inl.inj (Result.ok_injective hs)
          exact ⟨e, hr.symm⟩
        | Ok _ =>
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          cases Result.ok_injective hs
    | inr tup =>
      cases r1 with
      | Err _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨r2', hr2', hs⟩
        cases r2' with
        | Err _ => cases Result.ok_injective hs
        | Ok val1 =>
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨ctors1, _, hs⟩
          have htup := Sum.inr.inj (Result.ok_injective hs)
          subst tup
          have hc_lt : c.signature.name.val < sessionArenaLen input.env.names :=
            signature_into_decl_ok_name_lt hbN hr2'
          have hrec := ih ⟨rawIter', cnt'⟩ i names inds ctors1 iter1 i1 b indName res h
          cases res with
          | inr r' => exact hrec
          | inl ctors' =>
            intro c' hc'
            rw [hcons] at hc'
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact hc_lt
            · exact hrec c' hc'

private theorem add_typed_loop0_names_lt
    {input : Kernel.parse.Input} {i : Std.U32} {names : alloc.vec.Vec Std.U32}
    (hbN : SessionArenaBackingWF input.env.names) :
    ∀ iter inds ctors self1,
      Kernel.inductive.add_typed_loop0 iter input i names inds ctors = .ok (.Ok (), self1) →
      ∀ t ∈ iter.val,
        t.signature.name.val < sessionArenaLen input.env.names ∧
        ∀ c ∈ t.constructors.val, c.signature.name.val < sessionArenaLen input.env.names := by
  partial_induct Kernel.inductive.add_typed_loop0
  intro _ ih iter inds ctors self1 h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, hnext, h⟩
  cases o with
  | none =>
    have hnil := into_iter_next_none_sdc hnext
    intro t ht
    rw [hnil] at ht
    cases ht
  | some t =>
    have hcons := into_iter_next_some_sdc hnext
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r, hr, h⟩
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      have ht_lt : t.signature.name.val < sessionArenaLen input.env.names :=
        signature_into_decl_ok_name_lt hbN hr
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨inds1, _, h⟩
      rcases bind_eq_ok h with ⟨ii, hii, h⟩
      simp only [alloc.vec.IntoIteratorVec.into_iter] at hii
      cases Result.ok_injective hii
      rcases bind_eq_ok h with ⟨iter2, hiter2, h⟩
      simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default] at hiter2
      cases Result.ok_injective hiter2
      rcases bind_eq_ok h with ⟨s1, hs1, h⟩
      have hinner := add_typed_loop0_loop0_names_lt hbN _ i names inds1 ctors iter1
        t.indices t.unsafe_ t.signature.name s1 hs1
      cases s1 with
      | inr r1 =>
        rcases hinner with ⟨_, rfl⟩
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | inl v1 =>
        have hrec := ih iter1 inds1 v1 self1 h
        intro t' ht'
        rw [hcons] at ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact ⟨ht_lt, hinner⟩
        · exact hrec t' ht'

/-- A fresh, successful `declaration.Input.declare_inner` bounds every name in
`declarationNames decl` by `sessionArenaLen self.env.names` (all seven variants). -/
theorem declare_inner_fresh_ok_names_lt
    {self self1 : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    (hbN : SessionArenaBackingWF self.env.names)
    (hfresh : ∀ n ∈ declarationNames decl, envDeclContainsKey self.env n = .ok false)
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (.Ok (), self1)) :
    ∀ n ∈ declarationNames decl, n.val < sessionArenaLen self.env.names := by
  unfold Kernel.declaration.Input.declare_inner at h
  rcases bind_eq_ok h with ⟨r, hid, h⟩
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok b =>
    have hbF : b = false := identical_redeclaration_false_of_fresh hfresh hid
    subst hbF
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases decl with
    | Axiom sig unsafe_ =>
      rcases bind_eq_ok h with ⟨r1, hr1, h⟩
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok d =>
        intro n hn
        simp only [declarationNames, List.mem_singleton] at hn
        subst hn
        exact signature_into_decl_ok_name_lt hbN hr1
    | Definition sig value hints safety =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨r2, hr2, h⟩
        cases r2 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok d =>
          intro n hn
          simp only [declarationNames, List.mem_singleton] at hn
          subst hn
          exact signature_into_decl_ok_name_lt hbN hr2
    | Theorem sig value =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨r2, hr2, h⟩
        cases r2 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok d =>
          intro n hn
          simp only [declarationNames, List.mem_singleton] at hn
          subst hn
          exact signature_into_decl_ok_name_lt hbN hr2
    | Opaque sig value unsafe_ =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨r2, hr2, h⟩
        cases r2 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok d =>
          intro n hn
          simp only [declarationNames, List.mem_singleton] at hn
          subst hn
          exact signature_into_decl_ok_name_lt hbN hr2
    | Quotient sig kind =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨r1, hr1, h⟩
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok d =>
        intro n hn
        simp only [declarationNames, List.mem_singleton] at hn
        subst hn
        exact signature_into_decl_ok_name_lt hbN hr1
    | MutualDefinitions defs safety =>
      unfold Kernel.declaration.Input.mutual_definition_block at h
      rcases bind_eq_ok h with ⟨isEmp, _, h⟩
      cases isEmp with
      | true =>
        simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        cases s with
        | inr p =>
          have hp := Result.ok_injective h
          subst hp
          cases safety with
          | Safe =>
            rcases bind_eq_ok hs with ⟨_, _, hs⟩
            cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs))).1
          | Unsafe => cases Result.ok_injective hs
          | Partial => cases Result.ok_injective hs
        | inl t =>
          rcases t with ⟨safety1, unsafe_, isPartial⟩
          rcases bind_eq_ok h with ⟨iter, hiter, h⟩
          simp only [alloc.vec.IntoIteratorVec.into_iter] at hiter
          cases Result.ok_injective hiter
          rcases bind_eq_ok h with ⟨s1, hs1, h⟩
          have hloop := mutual_definition_block_loop_names_lt hbN defs safety1 unsafe_ isPartial
            _ s1 hs1
          cases s1 with
          | inr r1 =>
            rcases hloop with ⟨_, rfl⟩
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | inl p =>
            rcases p with ⟨r1, self1'⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            intro n hn
            simp only [declarationNames, List.mem_map] at hn
            rcases hn with ⟨d, hd, rfl⟩
            exact hloop rfl d hd
    | Inductive block =>
      rcases bind_eq_ok h with ⟨⟨res, self0⟩, hadd, hfin⟩
      unfold Kernel.parse.Input.finish_package at hfin
      cases res with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective hfin)).1
      | Ok u =>
        cases u
        unfold Kernel.inductive.add_typed at hadd
        rcases bind_eq_ok hadd with ⟨_, _, hadd⟩
        rcases bind_eq_ok hadd with ⟨_, _, hadd⟩
        rcases bind_eq_ok hadd with ⟨_, _, hadd⟩
        rcases bind_eq_ok hadd with ⟨iter, hiter, hadd⟩
        simp only [alloc.vec.IntoIteratorVec.into_iter] at hiter
        cases Result.ok_injective hiter
        have hloop := add_typed_loop0_names_lt (i := block.params) hbN block.types _ _ self0 hadd
        intro n hn
        simp only [declarationNames, List.mem_flatMap] at hn
        rcases hn with ⟨t, ht, hnt⟩
        rcases hloop t ht with ⟨ht_lt, hctors_lt⟩
        rcases List.mem_cons.mp hnt with rfl | hc
        · exact ht_lt
        · rcases List.mem_map.mp hc with ⟨c, hc', rfl⟩
          exact hctors_lt c hc'

/-! ## Section 4: `SessionDeclareInv` Algebra and End-to-End Composition -/

private theorem sessionDeclareInv_refl
    {self : Kernel.parse.Input} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds) :
    SessionDeclareInv self self bounds niBounds :=
  ⟨hcore, rfl, rfl, hinv, hf, id, rfl, id, Nat.le_refl _⟩

private theorem sessionDeclareInv_trans
    {a b c : Kernel.parse.Input} {bounds niBounds : List Nat}
    (h1 : SessionDeclareInv a b bounds niBounds)
    (h2 : SessionDeclareInv b c bounds niBounds) :
    SessionDeclareInv a c bounds niBounds :=
  ⟨h2.1,
   h2.2.1.trans h1.2.1,
   h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1,
   h2.2.2.2.2.1,
   fun hc => h2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 hc),
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   fun hw => h2.2.2.2.2.2.2.2.1 (h1.2.2.2.2.2.2.2.1 hw),
   Nat.le_trans h1.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2⟩

private theorem sessionDeclareInv_of_same_fields
    {self a b : Kernel.parse.Input} {bounds niBounds : List Nat}
    (h : SessionDeclareInv self a bounds niBounds)
    (henv : b.env = a.env) (hviews : b.views = a.views)
    (hcl : b.clique = a.clique) (hnames : b.names = a.names) :
    SessionDeclareInv self b bounds niBounds := by
  rcases h with ⟨hcore, hbN, hbK, hinv, hf, hnone, hcl0, hwr, hgrow⟩
  have hcore' : SessionCoreWF b := by
    rcases hcore with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    refine ⟨henv ▸ c1, henv ▸ c2, henv ▸ c3, henv ▸ c4, ?_, henv ▸ hnames ▸ c6,
      henv ▸ hviews ▸ c7, henv ▸ c8, henv ▸ c9⟩
    unfold SessionCliqueBoundsInv at c5 ⊢
    rw [hcl, henv]
    exact c5
  have hinv' : SessionViewsCopiesInv b bounds := by
    unfold SessionViewsCopiesInv at hinv ⊢
    rw [hviews, henv]
    exact hinv
  exact ⟨hcore', by rw [henv]; exact hbN, by rw [henv]; exact hbK,
    hinv', by rw [henv]; exact hf, by rw [henv]; exact hnone,
    hcl.trans hcl0, by rw [henv]; exact hwr, by rw [henv]; exact hgrow⟩

private theorem sessionDeclareInv_finish_package
    {self self1 self' : Kernel.parse.Input}
    {res r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (h1 : SessionDeclareInv self self1 bounds niBounds)
    (hfin : Kernel.parse.Input.finish_package self1 res = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  unfold Kernel.parse.Input.finish_package at hfin
  cases res with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective hfin) with ⟨-, rfl⟩
    exact h1
  | Ok _ =>
    rcases bind_eq_ok hfin with ⟨_, _, hfin⟩
    rcases Prod.mk.inj (Result.ok_injective hfin) with ⟨-, rfl⟩
    exact sessionDeclareInv_of_same_fields h1 rfl rfl rfl rfl

private theorem sessionDeclareInv_transaction_result
    {self self1 self' : Kernel.parse.Input}
    {res r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (h1 : SessionDeclareInv self self1 bounds niBounds)
    (htr : Kernel.parse.transaction.Input.transaction_result self1 res = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  unfold Kernel.parse.transaction.Input.transaction_result at htr
  rcases bind_eq_ok htr with ⟨b, _, htr⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htr
    rcases Prod.mk.inj (Result.ok_injective htr) with ⟨-, rfl⟩
    exact h1
  | true =>
    simp only [↓reduceIte] at htr
    rcases Prod.mk.inj (Result.ok_injective htr) with ⟨-, rfl⟩
    exact sessionDeclareInv_of_same_fields h1 rfl rfl rfl rfl

/-- Full `declaration.Input.declare_inner` composition over all seven `Declaration` variants (on
both inner `Ok` and inner `Err` returns), parameterized by explicit non-circular backend
hypotheses for `parse.Input.install`, `declaration.Input.mutual_definition_block`,
`quotient.declare`, and `inductive.add_typed`. -/
theorem parse_input_declare_inner_inv_of_backends
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hinst : ∀ {d value isThm fingerprinted r1 self1},
      Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hmut : ∀ {defs safety r1 self1},
      Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hquot : ∀ {d kind r1 self1},
      Kernel.quotient.declare self d kind = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  have hrefl := sessionDeclareInv_refl hcore hinv hf
  unfold Kernel.declaration.Input.declare_inner at h
  rcases bind_eq_ok h with ⟨rid, _, h⟩
  cases rid with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hrefl
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at h
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact hrefl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases decl with
      | Axiom sig unsafe_ =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact hrefl
        | Ok d =>
          unfold Kernel.parse.Input.declaration at h
          exact hinst h
      | Definition sig value hints safety =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact hrefl
        | Ok _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact hrefl
          | Ok d =>
            unfold Kernel.parse.Input.declaration at h
            exact hinst h
      | Theorem sig value =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact hrefl
        | Ok _ =>
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact hrefl
          | Ok d =>
            unfold Kernel.parse.Input.typed_theorem at h
            exact hinst h
      | Opaque sig value unsafe_ =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact hrefl
        | Ok _ =>
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact hrefl
          | Ok d =>
            unfold Kernel.parse.Input.declaration at h
            exact hinst h
      | Inductive block =>
        rcases bind_eq_ok h with ⟨⟨res, self1⟩, hadd, hfin⟩
        exact sessionDeclareInv_finish_package (hind hadd) hfin
      | Quotient sig kind =>
        rcases bind_eq_ok h with ⟨kind1, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact hrefl
        | Ok d =>
          rcases bind_eq_ok h with ⟨⟨res, self1⟩, hq, hfin⟩
          exact sessionDeclareInv_finish_package (hquot hq) hfin
      | MutualDefinitions defs safety =>
        exact hmut h

/-- Full `declaration.Input.declare` composition with internal `hnames` derivation and transport
into `SessionViewBounds.parse_views_register_installed_inv` on the fresh + success + `in_module`
path, covering non-fresh, non-module, and all inner `Err` paths. -/
theorem parse_input_declare_inv_of_inner
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hbN : SessionArenaBackingWF self.env.names)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hinner : ∀ {r1 self1},
      Kernel.declaration.Input.declare_inner self decl = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  have hrefl := sessionDeclareInv_refl hcore hinv hf
  unfold Kernel.declaration.Input.declare at h
  rcases bind_eq_ok h with ⟨rtr, _, h⟩
  cases rtr with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hrefl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨names, types⟩, hnamesSpec, h⟩
    have hns := (declaration_names_spec hnamesSpec).1
    rcases bind_eq_ok h with ⟨it, hit, h⟩
    simp only [core.slice.Slice.iter] at hit
    cases Result.ok_injective hit
    rcases bind_eq_ok h with ⟨⟨b, it'⟩, hany, h⟩
    rcases bind_eq_ok h with ⟨b1, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
      | true =>
        simp only [↓reduceIte] at hs1
        rcases bind_eq_ok hs1 with ⟨r1, _, hs1⟩
        cases r1 with
        | Ok _ => cases Result.ok_injective hs1
        | Err _ =>
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨-, rfl⟩
          exact hrefl
    | inl _ =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      rcases bind_eq_ok h with ⟨⟨result, c⟩, hand, h⟩
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
      rcases bind_eq_ok hand with ⟨⟨r_mid, b_mid, back⟩, hmatch, hand⟩
      have hhand :
          Result.ok (r_mid, ((!b, names, back, decl) : Kernel.declaration.Input.declare.closure_1)) =
          Result.ok (result, c) := by
        cases b_mid <;> exact hand
      rcases Prod.mk.inj (Result.ok_injective hhand) with ⟨hrmid, rfl⟩
      subst r_mid
      have hstep :
          SessionDeclareInv self back bounds niBounds ∧
          (b = false → result = .Ok () →
            Kernel.declaration.Input.declare_inner self decl = .ok (.Ok (), back)) := by
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective hmatch) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨-, rfl⟩
          exact ⟨hrefl, fun _ hok => by cases hok⟩
        | Ok _ =>
          rcases bind_eq_ok hmatch with ⟨⟨r2, c1⟩, hcall, hmatch⟩
          rcases Prod.mk.inj (Result.ok_injective hmatch) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨-, rfl⟩
          unfold Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
            at hcall
          cases b with
          | false =>
            rcases bind_eq_ok hcall with ⟨⟨r3, self1⟩, hdi, hcall⟩
            rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
            exact ⟨hinner hdi, fun _ hok => by subst hok; exact hdi⟩
          | true =>
            rcases bind_eq_ok hcall with ⟨s, _, hcall⟩
            cases s with
            | inl r3 =>
              rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
              exact ⟨hrefl, fun hb => by cases hb⟩
            | inr _ =>
              rcases bind_eq_ok hcall with ⟨⟨r3, self1⟩, hdi, hcall⟩
              rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
              exact ⟨hinner hdi, fun hb => by cases hb⟩
      rcases hstep with ⟨hinv1, hdiOfOk⟩
      rcases bind_eq_ok h with ⟨b2, hb2, h⟩
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact sessionDeclareInv_transaction_result hinv1 h
      | true =>
        simp only [↓reduceIte] at h
        cases b with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact sessionDeclareInv_transaction_result hinv1 h
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨b3, _, h⟩
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact sessionDeclareInv_transaction_result hinv1 h
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨self2, hreg, h⟩
            have hresOk : result = .Ok () := by
              unfold core.result.Result.is_ok at hb2
              cases result with
              | Ok u => cases u; rfl
              | Err _ => cases Result.ok_injective hb2
            have hfreshSlice := declare_fresh_all_absent hany
            have hfreshDecl : ∀ n ∈ declarationNames decl, envDeclContainsKey self.env n = .ok false := by
              intro n hn
              apply hfreshSlice n
              simpa [vec_deref_val_sdc, hns] using hn
            have hpreLt := declare_inner_fresh_ok_names_lt hbN hfreshDecl (hdiOfOk rfl hresOk)
            have hnames1 : ∀ n ∈ (alloc.vec.Vec.deref names).val,
                n.val < sessionArenaLen back.env.names := by
              intro n hn
              have hn' : n ∈ declarationNames decl := by
                simpa [vec_deref_val_sdc, hns] using hn
              exact Nat.lt_of_lt_of_le (hpreLt n hn') hinv1.2.2.2.2.2.2.2.2
            rcases parse_views_register_installed_inv w64 hinv1.1 hinv1.2.2.2.1 hinv1.2.2.2.2.1
              hnames1 hreg with
              ⟨hc2, hbN2, hbK2, hi2, hf2, hnone2, hcl2, hwr2, hgrow2⟩
            have hinv2 : SessionDeclareInv back self2 bounds niBounds :=
              ⟨hc2, hbN2, hbK2, hi2, hf2, hnone2, hcl2, fun hw => hwr2.trans hw, hgrow2⟩
            exact sessionDeclareInv_transaction_result (sessionDeclareInv_trans hinv1 hinv2) h

/-- End-to-end `declaration.Input.declare` composition from the four explicit non-circular backend
contracts (`parse.Input.install`, `declaration.Input.mutual_definition_block`, `quotient.declare`,
and `inductive.add_typed`). -/
theorem parse_input_declare_inv_of_backends
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hbN : SessionArenaBackingWF self.env.names)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hinst : ∀ {d value isThm fingerprinted r1 self1},
      Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hmut : ∀ {defs safety r1 self1},
      Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hquot : ∀ {d kind r1 self1},
      Kernel.quotient.declare self d kind = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inv_of_inner w64 hcore hbN hinv hf
    (fun hdi => parse_input_declare_inner_inv_of_backends hcore hinv hf hinst hmut hquot hind hdi)
    h

end LeapRefinement.Reader
