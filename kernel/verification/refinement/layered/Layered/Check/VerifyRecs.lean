import Layered.Check.SuppliedRecs
import Layered.Check.RecursorDeclarations
import Layered.Check.MinorPremise
import Layered.Check.GenerateInnerOk
import Layered.Check.NestedRestore
import Layered.Check.ParamsWithin

/-!
# Verifying Supplied Recursors (`inductive.rs:1878-2018`)

`verify_rec` matches a supplied recursor with the generated one of the same name, checks that their
metadata and rule shapes agree, instantiates the supplied type and rule right-hand sides at the
generated parameter levels, and compares the results with the generated ones by `same_term`. An
accepted record therefore reads, up to the positional renaming of the universe parameters, as the
generated recursor: its raw type and right-hand sides are the generated ones up to `LevelSubst`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `verify_rec`'s instantiation of the supplied rule right-hand sides (`inductive.rs:1997-1999`): each
remaining rule's right-hand side gets a handle reading as it with the parameters `v` substituted by the
levels `us` denote. -/
theorem verify_rec_rhss_ok (v us : alloc.vec.Vec U32) (vals : List Lvl) (Id : Prop) :
    ∀ (iter : core.slice.iter.Iter env.Rule) (i : parse.Input) (rhss : alloc.vec.Vec U32)
      (out : parse.Input × alloc.vec.Vec U32),
      inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok out →
      StoreOK i.t.u.levels i.t.scope → LevelArenaWF i.t.u.levels → InstOK i.t →
      List.Forall₂ (LvlEval (arenaCell i.t.u.levels)) us.val vals →
      (Id → List.Forall₂ (fun l p => arenaCell i.t.u.levels l.val = some (.Param p)) us.val v.val) →
      out.1 = { i with t := out.1.t } ∧
      ArenaExtends i.t.scope.nodes out.1.t.scope.nodes ∧ ArenaExtends i.t.u.levels out.1.t.u.levels ∧
      StoreOK out.1.t.u.levels out.1.t.scope ∧ LevelArenaWF out.1.t.u.levels ∧ InstOK out.1.t ∧
      ∃ new, out.2.val = rhss.val ++ new ∧
        List.Forall₂ (fun (r : env.Rule) (h : U32) => ∀ raw, RawTermDenotes (arenaCell i.t.scope.nodes) r.rhs raw →
          ∃ raw', RawTermDenotes (arenaCell out.1.t.scope.nodes) h raw' ∧
            RawLvlMap (LevelSubst (arenaCell out.1.t.u.levels) v.val vals) raw raw' ∧ (Id → raw' = raw))
          (sliceRest iter) new := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro loop ih iter i rhss out h hok hlw hinst hus hid
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨rfl, ArenaExtends.refl _, ArenaExtends.refl _, hok, hlw, hinst, [], by simp, .nil⟩
  | some a =>
    simp only at h
    obtain ⟨⟨i1, t⟩, hinsta, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨rhss1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨hxN, hxL, hok1, hlw1, hinst1, hraw⟩ :=
      instantiate_levels_ok hok hlw (by rw [vec_deref_val]; exact hus) hinst hinsta
    obtain ⟨hout, hxN2, hxL2, hok2, hlw2, hinst2, new, hnew, hF⟩ :=
      ih iter1 { i with t := t } rhss1 out h hok1 hlw1 hinst1 (hus.imp fun _ _ hl => hl.mono hxL)
        (fun hI => (hid hI).imp fun _ _ hc => hxL _ _ hc)
    have hcons : sliceRest iter = a :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    refine ⟨hout, hxN.trans hxN2, hxL.trans hxL2, hok2, hlw2, hinst2, i1 :: new, ?_, ?_⟩
    · rw [hnew, Layered.Nbe.vec_push hpush]; simp
    · rw [hcons]
      refine .cons (fun raw hr => ?_) (hF.imp fun r h' hr' raw hr => hr' raw (hr.mono hxN))
      obtain ⟨raw', hr', hmap⟩ := hraw raw hr
      rw [vec_deref_val] at hmap
      refine ⟨raw', hr'.mono hxN2, hmap.mono fun l l' hl => (hl.mono hxL2).1, fun hI => ?_⟩
      obtain ⟨rfl, rfl⟩ := instantiate_levels_identity hlw (by rw [vec_deref_val, vec_deref_val]; exact hid hI) hinsta
      exact hr'.functional hr

#print axioms verify_rec_rhss_ok

/-- `verify_rec`'s comparison of the instantiated right-hand sides with the generated rules
(`inductive.rs:2008-2016`): each remaining pair reads to the same raw term. -/
theorem verify_rec_rules_same (i : parse.Input) (i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32)
    (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32) (b b1 : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32) (i4 : U32) (v2 : alloc.vec.Vec U32)
    (i5 : U32) (ep ei em en : Usize) (er : alloc.vec.Vec env.Rule) (ek : Bool) (i6 : U32) (b2 b3 : Bool)
    (o1 : Option (alloc.sync.Arc env.Identity)) (us : alloc.vec.Vec U32) (actual_ty : U32)
    (rhss : alloc.vec.Vec U32) (s : Slice U32) (s1 : Str) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter env.Rule))
      (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : _root_.Sum parse.Input (error_ast.Error error.Diagnostic)),
      inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em en er ek
        i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok out →
      ∀ i', out = .inl i' → InMemoryArenaWF i.t.scope.nodes → SameSeen (arenaCell i.t.scope.nodes) seen →
      i' = i ∧ ∀ p ∈ (sliceRest iter.fst).zip (sliceRest iter.snd), ∀ ra rb,
        RawTermDenotes (arenaCell i.t.scope.nodes) p.1 ra →
        RawTermDenotes (arenaCell i.t.scope.nodes) p.2.rhs rb → ra = rb := by
  partial_induct inductive.verify_rec_loop0_loop1
  intro loop ih iter seen out h i' hout hw hS
  subst hout
  obtain ⟨⟨o2, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨rhs, e, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, fun _ hp => by cases hp⟩
  · simp only at h
    obtain ⟨⟨b4, seen1⟩, hst, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hS1, hsame⟩ := same_term_ok i.t rhs e.rhs seen _ hst hw hS
    split at h
    · rename_i hb4
      obtain ⟨hi', hall⟩ := ih iter1 seen1 _ h i' rfl hw hS1
      refine ⟨hi', fun p hp => ?_⟩
      rw [hfst, hsnd, List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hsame hb4
      · exact hall p hp
    · unwind h
      all_goals simp at h

#print axioms verify_rec_rules_same

/-- Composing a pointwise relation onto a list with a property of its zip with another list. -/
theorem forall₂_zip_comp {α β γ : Type} {R : α → β → Prop} {S : β × γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, List.Forall₂ R xs ys → (∀ p ∈ ys.zip zs, S p) →
      ∀ p ∈ xs.zip zs, ∃ y, R p.1 y ∧ S (y, p.2)
  | [], [], _, .nil, _ => fun _ hp => by cases hp
  | _ :: _, _ :: _, [], .cons _ _, _ => fun _ hp => by cases hp
  | x :: xs, y :: ys, z :: zs, .cons hr hrs, hS => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨y, hr, hS (y, z) (List.mem_cons_self)⟩
    · exact forall₂_zip_comp hrs (fun q hq => hS q (List.mem_cons_of_mem _ hq)) p hp

/-- `verify_rec`'s main loop (`inductive.rs:1960-2018`): every remaining rule pair has the same
constructor and field count, and then the supplied type and rule right-hand sides, instantiated at the
generated parameter levels, read as the generated ones: their raw terms are the generated ones up to
`LevelSubst` from the supplied parameters `v` to the generated parameters `v2`. -/
theorem verify_rec_main_ok (input : parse.Input) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (ap ai am an : Usize)
    (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i2 : U32) (b b1 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (v1 : alloc.vec.Vec U32) (i3 : U32) (v2 : alloc.vec.Vec U32) (i4 : U32) (ep ei em en : Usize)
    (er : alloc.vec.Vec env.Rule) (ek : Bool) (i5 : U32) (b2 b3 : Bool) (o1 : Option (alloc.sync.Arc env.Identity))
    (s : Slice env.Rule) (s1 : Str)
    (hok : StoreOK input.t.u.levels input.t.scope) (hlw : LevelArenaWF input.t.u.levels) (hinst : InstOK input.t) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule) (core.slice.iter.Iter env.Rule))
      (out : parse.Input),
      inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
        b2 b3 o1 s s1 = Result.ok (.inr out) →
      (∀ p ∈ (sliceRest iter.fst).zip (sliceRest iter.snd), p.1.ctor = p.2.ctor ∧ p.1.nfields = p.2.nfields) ∧
      out = { input with t := out.t } ∧ ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧
      ArenaExtends input.t.u.levels out.t.u.levels ∧ StoreOK out.t.u.levels out.t.scope ∧
      LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      (∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) i1 raw →
        RawTermDenotes (arenaCell out.t.scope.nodes) i4 rawg →
        RawLvlMap (LevelSubst (arenaCell out.t.u.levels) v.val (paramLevels v2.val)) raw rawg) ∧
      (∀ p ∈ rules.val.zip er.val, ∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) p.1.rhs raw →
        RawTermDenotes (arenaCell out.t.scope.nodes) p.2.rhs rawg →
        RawLvlMap (LevelSubst (arenaCell out.t.u.levels) v.val (paramLevels v2.val)) raw rawg) ∧
      (v.val = v2.val →
        (∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) i1 raw →
          RawTermDenotes (arenaCell out.t.scope.nodes) i4 rawg → raw = rawg) ∧
        ∀ p ∈ rules.val.zip er.val, ∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) p.1.rhs raw →
          RawTermDenotes (arenaCell out.t.scope.nodes) p.2.rhs rawg → raw = rawg) := by
  partial_induct inductive.verify_rec_loop0
  intro loop ih iter out h
  obtain ⟨⟨o2, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨a, e, rfl, hfst, hsnd⟩
  · simp only at h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    refine ⟨fun _ hp => (by simp at hp), ?_⟩
    obtain ⟨⟨us, t⟩, hpl, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨actual_ty, t1⟩, hia, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨iter2, hiter2, h⟩ := bind_eq_ok h
    obtain ⟨⟨i7, rhss1⟩, hl0, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨seen, hseen, h⟩ := bind_eq_ok h
    obtain ⟨⟨b4, seen1⟩, hst, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
    -- the parameter levels and the instantiated type
    obtain ⟨hscT, hokT, hlwT, hinstT, hxLT⟩ := (terms_param_levels_steps hpl).ok hok hlw hinst
    have hus := terms_param_levels_lvl hpl hlw
    rw [vec_deref_val] at hus
    obtain ⟨hxN1, hxL1, hok1, hlw1, hinst1, hraw1⟩ :=
      instantiate_levels_ok hokT hlwT (by rw [vec_deref_val]; exact hus) hinstT hia
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter2
    cases Result.ok_injective hiter2
    have hcells := terms_param_levels_cells hpl hlw
    rw [vec_deref_val] at hcells
    obtain ⟨hi7, hxN7, hxL7, hok7, hlw7, hinst7, new, hnew, hF⟩ :=
      verify_rec_rhss_ok v us (paramLevels v2.val) (v.val = v2.val) _ { input with t := t1 } _ (i7, rhss1) hl0
        hok1 hlw1 hinst1 (hus.imp fun _ _ hl => hl.mono hxL1)
        (fun hv => by rw [hv]; exact hcells.imp fun _ _ hc => hxL1 _ _ hc)
    simp only at hi7 hxN7 hxL7 hok7 hlw7 hinst7 hnew hF
    have hnone : ∀ k, ¬ SetMem seen k := by
      simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
      unwind hseen
      all_goals (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
    have hw7 := hok7.terms.nodesWF
    obtain ⟨hS1, hsame⟩ := same_term_ok i7.t actual_ty i4 seen _ hst hw7 (fun k hk => absurd hk (hnone k))
    cases b4 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      unwind hs5
      all_goals (cases Result.ok_injective hs5; simp at h)
    | true =>
      simp only [↓reduceIte] at hs5
      obtain ⟨i8, hi8, hs5⟩ := bind_eq_ok hs5
      obtain ⟨iter3, hiter3, hs5⟩ := bind_eq_ok hs5
      obtain ⟨s7, hs7, hs5⟩ := bind_eq_ok hs5
      cases s7 with
      | inr _ =>
        cases Result.ok_injective hs5
        simp at h
      | inl i9 =>
        cases Result.ok_injective hs5
        have hout := Result.ok_injective h
        simp only [Sum.inr.injEq] at hout
        subst hout
        unfold core.slice.Slice.iter at hi8
        cases Result.ok_injective hi8
        simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
          SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter,
          bind_ok] at hiter3
        cases Result.ok_injective hiter3
        obtain ⟨hi9, hpairs⟩ := verify_rec_rules_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hs7 _ rfl hw7 hS1
        subst i9
        have hxNA : ArenaExtends input.t.scope.nodes i7.t.scope.nodes := by
          have : t.scope = input.t.scope := hscT
          exact (show ArenaExtends input.t.scope.nodes t.scope.nodes by rw [this]; exact ArenaExtends.refl _).trans
            (hxN1.trans hxN7)
        refine ⟨hi7, hxNA, hxLT.trans (hxL1.trans hxL7), hok7, hlw7, hinst7, fun raw rawg hr hrg => ?_,
          fun p hp raw rawg hr hrg => ?_, fun hv => ⟨fun raw rawg hr hrg => ?_, fun p hp raw rawg hr hrg => ?_⟩⟩
        · have hrT : RawTermDenotes (arenaCell t.scope.nodes) i1 raw := by rw [hscT]; exact hr
          obtain ⟨raw', hr', hmap⟩ := hraw1 raw hrT
          rw [vec_deref_val] at hmap
          rw [← hsame rfl raw' rawg (hr'.mono hxN7) hrg]
          exact hmap.mono fun l l' hl => (hl.mono hxL7).1
        · have hsl : ∀ {α : Type} (sl : Slice α), sliceRest { slice := sl, i := 0 } = sl.val := fun sl => by
            simp [sliceRest]
          rw [hsl] at hF
          rw [hsl, hsl] at hpairs
          change List.Forall₂ _ rules.val new at hF
          rw [vec_deref_val, hnew] at hpairs
          simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hpairs
          obtain ⟨y, hy, hS⟩ := forall₂_zip_comp hF hpairs p hp
          have hr1 : RawTermDenotes (arenaCell t1.scope.nodes) p.1.rhs raw := hr.mono (by
            have : t.scope = input.t.scope := hscT
            exact (show ArenaExtends input.t.scope.nodes t.scope.nodes by rw [this]; exact ArenaExtends.refl _).trans hxN1)
          obtain ⟨raw', hr', hmap, -⟩ := hy raw hr1
          rw [← hS raw' rawg hr' hrg]
          exact hmap
        · obtain ⟨hae, hte⟩ := instantiate_levels_identity hlwT
            (by rw [vec_deref_val, vec_deref_val, hv]; exact hcells) hia
          have hrT : RawTermDenotes (arenaCell t.scope.nodes) i1 raw := by rw [hscT]; exact hr
          obtain ⟨raw', hr', -⟩ := hraw1 raw hrT
          rw [← hsame rfl raw' rawg (hr'.mono hxN7) hrg]
          rw [hae, hte] at hr'
          exact (hr'.functional hrT).symm
        · have hsl : ∀ {α : Type} (sl : Slice α), sliceRest { slice := sl, i := 0 } = sl.val := fun sl => by
            simp [sliceRest]
          rw [hsl] at hF
          rw [hsl, hsl] at hpairs
          change List.Forall₂ _ rules.val new at hF
          rw [vec_deref_val, hnew] at hpairs
          simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hpairs
          obtain ⟨y, hy, hS⟩ := forall₂_zip_comp hF hpairs p hp
          have hr1 : RawTermDenotes (arenaCell t1.scope.nodes) p.1.rhs raw := hr.mono (by
            have : t.scope = input.t.scope := hscT
            exact (show ArenaExtends input.t.scope.nodes t.scope.nodes by rw [this]; exact ArenaExtends.refl _).trans hxN1)
          obtain ⟨raw', hr', -, hid'⟩ := hy raw hr1
          rw [← hS raw' rawg hr' hrg]
          exact (hid' hv).symm
  · obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    split at hs2
    · cases Result.ok_injective hs2
      unwind h
      all_goals simp at h
    · split at hs2
      · cases Result.ok_injective hs2
        unwind h
        all_goals simp at h
      · rename_i hc hnf
        cases Result.ok_injective hs2
        obtain ⟨hpairs, hrest⟩ := ih iter1 out h
        refine ⟨fun p hp => ?_, hrest⟩
        rw [hfst, hsnd, List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨UScalar.eq_of_val_eq (by simpa using hc), UScalar.eq_of_val_eq (by simpa using hnf)⟩
        · exact hpairs p hp

#print axioms verify_rec_main_ok

/-- `find` with a predicate that keeps its state `p0` returns only an element satisfying `Q` when the
predicate answers `true` only on such elements. -/
theorem find_some_spec {T P : Type} {inst : core.ops.function.FnMut P T Bool} {p0 : P} {Q : T → Prop}
    (hq : ∀ x b p', inst.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ {it it' : core.slice.iter.Iter T} {x : T},
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find inst it p0 = Result.ok (some x, it') →
      x ∈ sliceRest it ∧ Q x := by
  intro it it' x h
  refine ⟨slice_find_mem h, ?_⟩
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at h
  revert h
  suffices ∀ (it it' : core.slice.iter.Iter T) (p : P) (o : Option T),
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) inst it p = Result.ok (o, it') → p = p0 →
      ∀ x, o = some x → Q x from fun h => this _ _ _ _ h rfl x rfl
  intro it it' p o h
  revert h
  revert it it' p o
  partial_induct StdModel.find
  intro loop ih it it' p o h hp x hx
  subst hp
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; cases hx
  | some y =>
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep
    · exact ih _ _ _ _ h rfl x hx
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hx
      exact hQ rfl

/-- `verify_rec`'s scan of the supplied rules (`inductive.rs:1957`) answers `false` only when every rule's
right-hand side reads its universe levels over the supplied recursor's parameters. -/
theorem rules_params_within {t : term.Terms} {actual : inductive.Rec} {rules : alloc.vec.Vec env.Rule}
    {i4 i' : core.slice.iter.Iter env.Rule} (hi : core.slice.Slice.iter (alloc.vec.Vec.deref rules) = Result.ok i4)
    (ha : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool i4 (t, actual) = Result.ok (false, i')) :
    ∀ r ∈ rules.val, inductive.params_within t r.rhs (alloc.vec.Vec.deref actual.d.params) = Result.ok true := by
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  have hall := any_false (Q := fun r : env.Rule =>
      inductive.params_within t r.rhs (alloc.vec.Vec.deref actual.d.params) = Result.ok true)
    (p0 := ((t, actual) : inductive.verify_rec.closure_1)) slice_pops (fun x b p' hx => by
      simp only [inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut] at hx
      obtain ⟨b0, hb0, hx⟩ := bind_eq_ok hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
      exact ⟨rfl, fun hb => by cases b0 <;> simp_all⟩) _ _ _ ha rfl
  intro r hr
  exact hall r (by simpa [sliceRest, vec_deref_val] using hr)

/-- `inductive::verify_rec` (`inductive.rs:1933-2018`): an accepted supplied recursor names a generated
recursor of the same name, safety and universe arity, with equal metadata and rule shapes, and its type
and rule right-hand sides read as the generated ones up to `LevelSubst` from its parameters to the
generated ones. Only the term store grows. -/
theorem verify_rec_ok {input input' : parse.Input} {actual : inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32}
    (hok : StoreOK input.t.u.levels input.t.scope) (hlw : LevelArenaWF input.t.u.levels) (hinst : InstOK input.t)
    (h : inductive.verify_rec input actual generated names = Result.ok (.Ok (), input')) :
    ∃ val ∈ generated.val, val.name = actual.d.name ∧ actual.d.unsafe_ = val.unsafe_ ∧
      actual.d.params.val.length = val.params.val.length ∧
      ∃ (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32)
        (er : alloc.vec.Vec env.Rule) (ek : Bool) (i4 : U32),
        actual.d.kind = .Recursor ap ai am an rules ak i3 ∧ val.kind = .Recursor ap ai am an er ek i4 ∧
        ak = ek ∧ rules.val.length = er.val.length ∧
        (∀ p ∈ rules.val.zip er.val, p.1.ctor = p.2.ctor ∧ p.1.nfields = p.2.nfields) ∧
        input' = { input with t := input'.t } ∧ ArenaExtends input.t.scope.nodes input'.t.scope.nodes ∧
        ArenaExtends input.t.u.levels input'.t.u.levels ∧ StoreOK input'.t.u.levels input'.t.scope ∧
        LevelArenaWF input'.t.u.levels ∧ InstOK input'.t ∧
        (∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) actual.d.ty raw →
          RawTermDenotes (arenaCell input'.t.scope.nodes) val.ty rawg →
          RawLvlMap (LevelSubst (arenaCell input'.t.u.levels) actual.d.params.val (paramLevels val.params.val))
            raw rawg) ∧
        (∀ p ∈ rules.val.zip er.val, ∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) p.1.rhs raw →
          RawTermDenotes (arenaCell input'.t.scope.nodes) p.2.rhs rawg →
          RawLvlMap (LevelSubst (arenaCell input'.t.u.levels) actual.d.params.val (paramLevels val.params.val))
            raw rawg) ∧
        ((actual.d.params.val = val.params.val ∧
          (∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) actual.d.ty raw →
            RawTermDenotes (arenaCell input'.t.scope.nodes) val.ty rawg → raw = rawg) ∧
          (∀ p ∈ rules.val.zip er.val, ∀ raw rawg, RawTermDenotes (arenaCell input.t.scope.nodes) p.1.rhs raw →
            RawTermDenotes (arenaCell input'.t.scope.nodes) p.2.rhs rawg → raw = rawg)) ∨
         (inductive.params_within input.t actual.d.ty (alloc.vec.Vec.deref actual.d.params) = Result.ok true ∧
          ∀ r ∈ rules.val, inductive.params_within input.t r.rhs (alloc.vec.Vec.deref actual.d.params) =
            Result.ok true)) := by
  unfold inductive.verify_rec at h
  obtain ⟨bn, -, h1⟩ := bind_eq_ok h
  cases bn
  case true =>
    simp only [↓reduceIte] at h1
    unwind h1
    all_goals simp at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨it, hit, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨o, it'⟩, hfind, h3⟩ := bind_eq_ok h2
  try simp only [Aeneas.Std.uncurry_apply_pair] at h3
  obtain ⟨r, hr, h4⟩ := bind_eq_ok h3
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  cases o with
  | none =>
    simp only [core.option.Option.ok_or] at hr
    cases Result.ok_injective hr
    unwind h4
    all_goals simp at h4
  | some val =>
  simp only [core.option.Option.ok_or] at hr
  cases Result.ok_injective hr
  obtain ⟨hmem, hname⟩ := find_some_spec (Q := fun d : env.Decl => d.name = actual.d.name) (p0 := actual)
    (fun x b p' hx => by
      simp only [inductive.verify_rec.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool.call_mut] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
      exact ⟨rfl, fun hb => of_decide_eq_true hb⟩) hfind
  have hmem' : val ∈ generated.val := by simpa [sliceRest] using hmem
  simp only at h4
  split at h4
  · unwind h4; all_goals simp at h4
  rename_i hus
  split at h4
  · unwind h4; all_goals simp at h4
  rename_i hlen
  split at h4
  case h_2 => simp at h4
  rename_i ap ai am an rules ak i3 hkind
  obtain ⟨b1, hb1, h5⟩ := bind_eq_ok h4
  obtain ⟨s2, hs2, h6⟩ := bind_eq_ok h5
  cases s2 with
  | inr p =>
    exfalso
    split at hs2
    · unwind hs2
      all_goals first
        | (simp at hs2; done)
        | (have hp := Sum.inr.inj (Result.ok_injective hs2); subst hp; simp at h6)
    · simp at hs2
  | inl input1 =>
  have hbr : b1 = false ∨
      (inductive.params_within input.t actual.d.ty (alloc.vec.Vec.deref actual.d.params) = Result.ok true ∧
        ∀ r ∈ rules.val, inductive.params_within input.t r.rhs (alloc.vec.Vec.deref actual.d.params) =
          Result.ok true) := by
    cases b1
    · exact .inl rfl
    · right
      simp only [↓reduceIte] at hs2
      obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
      · simp only [↓reduceIte] at hs2
        obtain ⟨i4', hi4', hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨b3, it3⟩, hany, hs2⟩ := bind_eq_ok hs2
        cases b3
        · exact ⟨hb2, rules_params_within hi4' hany⟩
        · simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hs2
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
  have hi1 : input1 = input := by
    split at hs2
    · unwind hs2
      all_goals first
        | (simp at hs2; done)
        | exact (Sum.inl.inj (Result.ok_injective hs2)).symm
    · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
  subst hi1
  simp only at h6
  split at h6
  case h_2 => simp at h6
  rename_i ep ei em en er ek i4 hvk
  obtain ⟨bm, hbm, h7⟩ := bind_eq_ok h6
  cases bm
  case true =>
    simp only [↓reduceIte] at h7
    unwind h7
    all_goals simp at h7
  simp only [Bool.false_eq_true, ↓reduceIte] at h7
  split at h7
  · unwind h7; all_goals simp at h7
  rename_i hrl
  obtain ⟨it2, hit2, h8⟩ := bind_eq_ok h7
  obtain ⟨iter, hiter, h9⟩ := bind_eq_ok h8
  obtain ⟨s3, hs3, h10⟩ := bind_eq_ok h9
  cases s3 with
  | inl p => unwind h10; all_goals simp at h10
  | inr i8 =>
  have hfin := Result.ok_injective h10
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, rfl⟩ := hfin
  unfold core.slice.Slice.iter at hit2
  cases Result.ok_injective hit2
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter, bind_ok]
    at hiter
  cases Result.ok_injective hiter
  obtain ⟨hpairs, hi8, hxN, hxL, hok8, hlw8, hinst8, hty, hrules, hidm⟩ :=
    verify_rec_main_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hlw hinst _ _ hs3
  have hsl : ∀ {α : Type} (sl : Slice α), sliceRest { slice := sl, i := 0 } = sl.val := fun sl => by
    simp [sliceRest]
  rw [hsl, hsl] at hpairs
  simp only [TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne] at hbm
  have hmd : ap = ep ∧ ai = ei ∧ am = em ∧ an = en ∧ ak = ek := by
    simp [core.cmp.impls.PartialEqShared.ne] at hbm
    split at hbm
    · rename_i e1
      split at hbm
      · rename_i e2
        split at hbm
        · rename_i e3
          split at hbm
          · rename_i e4
            refine ⟨UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2, UScalar.eq_of_val_eq e3,
              UScalar.eq_of_val_eq e4, ?_⟩
            simpa [core.cmp.impls.PartialEqBool.eq] using hbm
          · simp at hbm
        · simp at hbm
      · simp at hbm
    · simp at hbm
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmd
  have hus' : actual.d.unsafe_ = val.unsafe_ := by simpa using hus
  have hlen' : actual.d.params.val.length = val.params.val.length := by simpa using hlen
  have hrl' : rules.val.length = er.val.length := by simpa using hrl
  rw [vec_deref_val] at hpairs
  refine ⟨val, hmem', hname, hus', hlen', ap, ai, am, an, rules, ak, i3, er, ak, i4, hkind, hvk, rfl, hrl', hpairs,
    hi8, hxN, hxL, hok8, hlw8, hinst8, hty, hrules, ?_⟩
  rcases hbr with hb0 | hpw
  · subst hb0
    have heq := vec_u32_ne_false hb1
    exact .inl ⟨heq, (hidm heq).1, (hidm heq).2⟩
  · exact .inr hpw

#print axioms verify_rec_ok

/-- What `verify_rec` certifies of the supplied recursor `actual`, whose terms are read in the node table
`nodes₀`, against the generated recursors `generated`, read in the term store `t`: a generated recursor of
the same name, safety, universe arity, metadata and rule shapes, whose type and rule right-hand sides are
the supplied ones with the supplied parameters substituted by the generated ones. Either the supplied
parameters are the generated ones and the supplied terms read as the generated ones, or the supplied type
and rule right-hand sides read their universe levels over the supplied parameters, when those are distinct
(`inductive.rs:1949-1960`). -/
def SuppliedRecCert (nodes₀ : Nat → Option expr_ast.Node) (t : term.Terms) (generated : List env.Decl)
    (actual : inductive.Rec) : Prop :=
  ∃ val ∈ generated, val.name = actual.d.name ∧ actual.d.unsafe_ = val.unsafe_ ∧
    actual.d.params.val.length = val.params.val.length ∧
    ∃ (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32)
      (er : alloc.vec.Vec env.Rule) (i4 : U32),
      actual.d.kind = .Recursor ap ai am an rules ak i3 ∧ val.kind = .Recursor ap ai am an er ak i4 ∧
      rules.val.length = er.val.length ∧
      (∀ p ∈ rules.val.zip er.val, p.1.ctor = p.2.ctor ∧ p.1.nfields = p.2.nfields) ∧
      (∀ raw, RawTermDenotes nodes₀ actual.d.ty raw →
        ∃ rawg, RawTermDenotes (arenaCell t.scope.nodes) val.ty rawg ∧
          RawLvlMap (LevelSubst (arenaCell t.u.levels) actual.d.params.val (paramLevels val.params.val)) raw rawg) ∧
      (∀ p ∈ rules.val.zip er.val, ∀ raw, RawTermDenotes nodes₀ p.1.rhs raw →
        ∃ rawg, RawTermDenotes (arenaCell t.scope.nodes) p.2.rhs rawg ∧
          RawLvlMap (LevelSubst (arenaCell t.u.levels) actual.d.params.val (paramLevels val.params.val)) raw rawg) ∧
      ((actual.d.params.val = val.params.val ∧
        (∀ raw, RawTermDenotes nodes₀ actual.d.ty raw →
          RawTermDenotes (arenaCell t.scope.nodes) val.ty raw) ∧
        ∀ p ∈ rules.val.zip er.val, ∀ raw, RawTermDenotes nodes₀ p.1.rhs raw →
          RawTermDenotes (arenaCell t.scope.nodes) p.2.rhs raw) ∨
       ∀ hnd : actual.d.params.val.Nodup,
        (∀ raw, RawTermDenotes nodes₀ actual.d.ty raw →
          raw.LevelsOK (fun l => ∃ u, UnivDenotes (arenaCell t.u.levels) actual.d.params.val hnd l u)) ∧
        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes nodes₀ r.rhs raw →
          raw.LevelsOK (fun l => ∃ u, UnivDenotes (arenaCell t.u.levels) actual.d.params.val hnd l u))

theorem SuppliedRecCert.mono {nodes₀ : Nat → Option expr_ast.Node} {t t' : term.Terms} {generated : List env.Decl}
    {actual : inductive.Rec} (h : SuppliedRecCert nodes₀ t generated actual)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends t.u.levels t'.u.levels) :
    SuppliedRecCert nodes₀ t' generated actual := by
  obtain ⟨val, hv, h1, h2, h3, ap, ai, am, an, rules, ak, i3, er, i4, hk, hvk, hrl, hpairs, hty, hrules, hbr⟩ := h
  refine ⟨val, hv, h1, h2, h3, ap, ai, am, an, rules, ak, i3, er, i4, hk, hvk, hrl, hpairs,
    fun raw hr => ?_, fun p hp raw hr => ?_,
    hbr.imp (fun ⟨he, hty', hr'⟩ => ⟨he, fun raw h => (hty' raw h).mono hxN,
      fun p hp raw h => (hr' p hp raw h).mono hxN⟩)
      fun hl hnd => ⟨fun raw h => RawTerm.LevelsOK.mono (fun _ ⟨u, hu⟩ => ⟨u, hu.mono hxL⟩) raw ((hl hnd).1 raw h),
        fun r hr raw h => RawTerm.LevelsOK.mono (fun _ ⟨u, hu⟩ => ⟨u, hu.mono hxL⟩) raw ((hl hnd).2 r hr raw h)⟩⟩
  · obtain ⟨rawg, hg, hm⟩ := hty raw hr
    exact ⟨rawg, hg.mono hxN, hm.mono fun _ _ hl => hl.mono hxL⟩
  · obtain ⟨rawg, hg, hm⟩ := hrules p hp raw hr
    exact ⟨rawg, hg.mono hxN, hm.mono fun _ _ hl => hl.mono hxL⟩

theorem univDenotes_params_congr {c : Nat → Option level_ast.Univ} {ps ps' : List U32} (h : ps = ps')
    {hnd : ps.Nodup} {hnd' : ps'.Nodup} {l : U32} {u : Metalean.Level ps.length} (hu : UnivDenotes c ps hnd l u) :
    ∃ u', UnivDenotes c ps' hnd' l u' := by
  subst h
  exact ⟨u, hu⟩

/-- The generated recursors' type and rule right-hand sides read in the node table `nodes`. -/
def GeneratedReads (nodes : Nat → Option expr_ast.Node) (generated : List env.Decl) : Prop :=
  ∀ val ∈ generated, (∃ raw, RawTermDenotes nodes val.ty raw) ∧
    ∀ ep ei em en er ek i4, val.kind = .Recursor ep ei em en er ek i4 → ∀ r ∈ er.val, ∃ raw, RawTermDenotes nodes r.rhs raw

/-- `verify_recs`' loop over the supplied recursors (`inductive.rs:1887-1889`): every remaining
supplied recursor is certified against the generated ones, and only the term store grows. -/
theorem verify_recs_loop_ok (generated : Slice env.Decl) (names : Slice U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Rec) (input out : parse.Input),
      inductive.verify_recs_loop0 generated names iter input = Result.ok (.inl out) →
      StoreOK input.t.u.levels input.t.scope → LevelArenaWF input.t.u.levels → InstOK input.t →
      GeneratedReads (arenaCell input.t.scope.nodes) generated.val →
      out = { input with t := out.t } ∧ ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧
      ArenaExtends input.t.u.levels out.t.u.levels ∧ StoreOK out.t.u.levels out.t.scope ∧
      LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      ∀ actual ∈ sliceRest iter, SuppliedRecCert (arenaCell input.t.scope.nodes) out.t generated.val actual := by
  partial_induct inductive.verify_recs_loop0
  intro loop ih iter input out h hok hlw hinst hgen
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨rfl, ArenaExtends.refl _, ArenaExtends.refl _, hok, hlw, hinst, fun _ ha => by cases ha⟩
  | some actual =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hvr, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ => cases Result.ok_injective h2
    | Ok u =>
    cases u
    obtain ⟨val, hv, hname, hus, hlen, ap, ai, am, an, rules, ak, i3, er, ek, i4, hk, hvk, rfl, hrl, hpairs, hi1, hxN1,
      hxL1, hok1, hlw1, hinst1, hty, hrules, hbr⟩ := verify_rec_ok hok hlw hinst hvr
    have hgen1 : GeneratedReads (arenaCell input1.t.scope.nodes) generated.val := fun v hv' =>
      ⟨(hgen v hv').1.imp fun _ h => h.mono hxN1,
        fun ep ei em en er ek i4 hk r hr => ((hgen v hv').2 ep ei em en er ek i4 hk r hr).imp fun _ h => h.mono hxN1⟩
    obtain ⟨hout, hxN2, hxL2, hok2, hlw2, hinst2, hall⟩ := ih iter1 input1 out h2 hok1 hlw1 hinst1 hgen1
    have hcons : sliceRest iter = actual :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    refine ⟨by rw [hout, hi1], hxN1.trans hxN2, hxL1.trans hxL2, hok2, hlw2, hinst2, fun a ha => ?_⟩
    rw [hcons] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine SuppliedRecCert.mono (t := input1.t) ⟨val, hv, hname, hus, hlen, ap, ai, am, an, rules, ak, i3, er, i4, hk, hvk,
        hrl, hpairs, fun raw hr => ?_, fun p hp raw hr => ?_, ?_⟩ hxN2 hxL2
      · obtain ⟨rawg, hg⟩ := (hgen val hv).1
        exact ⟨rawg, hg.mono hxN1, hty raw rawg hr (hg.mono hxN1)⟩
      · obtain ⟨rawg, hg⟩ := (hgen val hv).2 ap ai am an er ak i4 hvk p.2 (List.of_mem_zip hp).2
        exact ⟨rawg, hg.mono hxN1, hrules p hp raw rawg hr (hg.mono hxN1)⟩
      · refine hbr.imp (fun ⟨he, hty', hr'⟩ => ⟨he, fun raw hr => ?_, fun p hp raw hr => ?_⟩)
          (fun ⟨hpt, hpr⟩ hnd => ⟨fun raw hr => ?_, fun r hr raw hrr => ?_⟩)
        · obtain ⟨rawg, hg⟩ := (hgen val hv).1
          rw [hty' raw rawg hr (hg.mono hxN1)]
          exact hg.mono hxN1
        · obtain ⟨rawg, hg⟩ := (hgen val hv).2 ap ai am an er ak i4 hvk p.2 (List.of_mem_zip hp).2
          rw [hr' p hp raw rawg hr (hg.mono hxN1)]
          exact hg.mono hxN1
        · have h1 := params_within_levelsOK (by rw [vec_deref_val]; exact hnd) hok hlw hpt hr
          exact RawTerm.LevelsOK.mono (fun _ ⟨u, hu⟩ =>
            (univDenotes_params_congr (vec_deref_val _) hu).imp fun _ h => h.mono hxL1) raw h1
        · have h1 := params_within_levelsOK (by rw [vec_deref_val]; exact hnd) hok hlw (hpr r hr) hrr
          exact RawTerm.LevelsOK.mono (fun _ ⟨u, hu⟩ =>
            (univDenotes_params_congr (vec_deref_val _) hu).imp fun _ h => h.mono hxL1) raw h1
    · have := hall a ha
      obtain ⟨val', hv', h1', h2', h3', ap', ai', am', an', rules', ak', i3', er', i4', hk', hvk', hrl', hpairs', hty',
        hrules', hbr'⟩ := this
      refine ⟨val', hv', h1', h2', h3', ap', ai', am', an', rules', ak', i3', er', i4', hk', hvk', hrl', hpairs',
        fun raw hr => hty' raw (hr.mono hxN1), fun p hp raw hr => hrules' p hp raw (hr.mono hxN1),
        hbr'.imp (fun ⟨he, hty'', hr''⟩ => ⟨he, fun raw h => hty'' raw (h.mono hxN1),
          fun p hp raw h => hr'' p hp raw (h.mono hxN1)⟩)
          fun hl hnd => ⟨fun raw h => (hl hnd).1 raw (h.mono hxN1), fun r hr raw h => (hl hnd).2 r hr raw (h.mono hxN1)⟩⟩

#print axioms verify_recs_loop_ok

/-- `filter` with a predicate that keeps its state pops the head of the filtered remaining sequence. -/
theorem filter_pops {I T P : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {p : core.ops.function.FnMut P T Bool} {q : P → T → Bool}
    (hq : ∀ (c : P) x b c', p.call_mut c x = Result.ok (b, c') → b = q c x ∧ c' = c) :
    NextPops (StdModel.filterNext it p) (fun f => (rest f.iter).filter (q f.predicate)) := by
  suffices ∀ m out, StdModel.filterNext it p m = Result.ok out →
      out.1 = ((rest m.iter).filter (q m.predicate)).head? ∧
        (rest out.2.iter).filter (q out.2.predicate) = ((rest m.iter).filter (q m.predicate)).tail from
    fun m m' o h => this m (o, m') h
  partial_induct StdModel.filterNext
  intro loop ih m out h
  obtain ⟨⟨item, it1⟩, hn, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases hr : rest m.iter with
  | nil =>
    rw [hr] at ho hrest
    subst ho
    cases Result.ok_injective h1
    simp [hrest]
  | cons x xs =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    obtain ⟨⟨keep, pr⟩, hk, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨rfl, rfl⟩ := hq _ _ _ _ hk
    cases hkeep : q m.predicate x
    · rw [hkeep] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨h3, h4⟩ := ih _ _ h2
      simp only at h3 h4
      rw [hrest] at h3 h4
      simp only [List.filter_cons, hkeep, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h3, h4⟩
    · rw [hkeep] at h2
      simp only [↓reduceIte] at h2
      cases Result.ok_injective h2
      simp [hkeep, hrest]

/-- `all` with a predicate that keeps its state answers whether every remaining element passes. -/
theorem all_eq {I T P : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {p : core.ops.function.FnMut P T Bool} {p0 : P} {g : T → Bool}
    (hq : ∀ x b c', p.call_mut p0 x = Result.ok (b, c') → b = g x ∧ c' = p0) :
    ∀ (self : I) (c : P) (r : Bool × I), StdModel.all it p self c = Result.ok r → c = p0 →
      r.1 = (rest self).all g := by
  partial_induct StdModel.all
  intro loop ih self c r h hc
  subst hc
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases hr : rest self with
  | nil =>
    rw [hr] at ho
    subst ho
    cases Result.ok_injective h1
    rfl
  | cons x xs =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h1
    obtain ⟨⟨keep, c1⟩, hk, h2⟩ := bind_eq_ok h1
    obtain ⟨rfl, rfl⟩ := hq _ _ _ hk
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    split at h2
    · rename_i hk1
      rw [ih _ _ _ h2 rfl, hrest]
      simp [hk1]
    · rename_i hk1
      cases Result.ok_injective h2
      simp [hk1]

#print axioms filter_pops
#print axioms all_eq

/-- The names `verify_recs` leaves out (`inductive.rs:1881-1885`): the generated recursors no supplied
recursor names. -/
theorem verify_recs_omitted {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    {f : core.iter.adapters.filter.Filter (core.iter.adapters.map.Map (core.slice.iter.Iter env.Decl)
      inductive.verify_recs.closure) inductive.verify_recs.closure_1} {omitted : alloc.vec.Vec U32}
    (hf : f = ⟨⟨{ slice := generated, i := 0 }, ()⟩, recs⟩)
    (hom : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter env.Decl)
          inductive.verify_recs.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclU32)
        inductive.verify_recs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool)
      (core.iter.traits.collect.FromIteratorVec U32) f = Result.ok omitted) :
    omitted.val = (generated.val.map (·.name)).filter (fun n => recs.val.all (fun r => r.d.name != n)) := by
  subst hf
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at hom
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hom
  obtain ⟨l, hl, hom1⟩ := bind_eq_ok hom
  have hl' := iterToList_spec (filter_pops (map_pops slice_pops
      (f := inductive.verify_recs.closure.Insts.CoreOpsFunctionFnMutTupleShared0DeclU32)
      (g := fun _ (d : env.Decl) => d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩))
      (p := inductive.verify_recs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool)
      (q := fun (c : inductive.verify_recs.closure_1) (n : U32) => c.val.all (fun r => r.d.name != n))
      (fun c x b c' hc => by
        simp only [inductive.verify_recs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut,
          core.slice.Slice.iter, bind_ok] at hc
        obtain ⟨⟨b0, it0⟩, hall, hc1⟩ := bind_eq_ok hc
        simp only [Aeneas.Std.uncurry_apply_pair] at hc1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc1)
        have := all_eq slice_pops (p0 := x) (g := fun r : inductive.Rec => r.d.name != x)
          (fun r b' c'' hr => by
            simp only [inductive.verify_recs.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared0RecBool.call_mut]
              at hr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
            exact ⟨rfl, rfl⟩) _ _ _ hall rfl
        refine ⟨?_, rfl⟩
        simpa [sliceRest] using this)) _ _ _ hl
  split at hom1
  · cases Result.ok_injective hom1
    rw [alloc.vec.Vec.from_val, hl']
    simp [sliceRest]
  · simp at hom1

#print axioms verify_recs_omitted

end Layered.Check
