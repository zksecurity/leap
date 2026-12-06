import Layered.Check.VerifyRecs
import Layered.Check.EnvOps
import Layered.Check.HasOcc
import Layered.Check.MapJournal
import Layered.Check.NameScoping

/-!
# Supplied Recursors (`inductive.rs:1878-1931`)

`verify_recs` computes the generated recursors no supplied recursor names, rejects supplied rules whose
right-hand sides mention them, certifies every supplied recursor against the generated one of its name,
writes each supplied recursor with the generated recursor's inductive type, and removes the omitted
rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A term mentioning a constant among `names` has an occurrence of them. -/
theorem occ_of_constIn {names : List U32} {natOcc strOcc : Prop} {c : U32} (hc : c ∈ names) :
    ∀ {raw : RawTerm}, ConstIn c raw → Occ names natOcc strOcc raw := by
  intro raw h
  induction raw with
  | const n us =>
    obtain rfl : n = c := h
    exact .const hc
  | proj n i s ih =>
    rcases h with rfl | h
    · exact .projOwner hc
    · exact .projS (ih h)
  | app f a ihf iha =>
    rcases h with h | h
    · exact .appF (ihf h)
    · exact .appA (iha h)
  | lam f a ihf iha =>
    rcases h with h | h
    · exact .lamT (ihf h)
    · exact .lamB (iha h)
  | pi f a ihf iha =>
    rcases h with h | h
    · exact .piT (ihf h)
    · exact .piB (iha h)
  | letE t v b iht ihv ihb =>
    rcases h with h | h | h
    · exact .letT (iht h)
    · exact .letV (ihv h)
    · exact .letB (ihb h)
  | bound => exact (h : False).elim
  | free => exact (h : False).elim
  | sort => exact (h : False).elim
  | natLit => exact (h : False).elim
  | strLit => exact (h : False).elim

/-- `has_occ_any` (`inductive.rs:49-56`) answers `false` only when `has_occ` answers `false` on every
term. -/
theorem has_occ_any_loop_false (names : Slice U32) (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) :
    ∀ (iter : core.slice.iter.Iter U32), inductive.has_occ_any_loop names iter t ev ctx = Result.ok false →
      ∀ e ∈ sliceRest iter, inductive.has_occ t ev ctx e names = Result.ok false := by
  partial_induct inductive.has_occ_any_loop
  intro loop ih iter h e he
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    rw [hnil] at he
    cases he
  | some x =>
    simp only at h1
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have hcons : sliceRest iter = x :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h2
      rw [hcons] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb
      · exact ih iter1 h2 e he
    · simp only [↓reduceIte] at h2
      cases Result.ok_injective h2

/-- `reject_omitted_reductions` (`inductive.rs:1901-1912`): every rule right-hand side of every supplied
recursor has no occurrence of the omitted names. -/
theorem reject_omitted_loop_ok (omitted : Slice U32) (input : parse.Input) :
    ∀ (iter : core.slice.iter.Iter inductive.Rec),
      inductive.reject_omitted_reductions_loop omitted iter input = Result.ok (.Ok ()) →
      ∀ actual ∈ sliceRest iter, ∀ np ni nm nmin rules k ind,
        actual.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ r ∈ rules.val, inductive.has_occ input.t input.env synthetic.Context.LIVE r.rhs omitted = Result.ok false := by
  partial_induct inductive.reject_omitted_reductions_loop
  intro loop ih iter h actual ha np ni nm nmin rules k ind hk r hr
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    rw [hnil] at ha
    cases ha
  | some x =>
    simp only at h1
    have hcons : sliceRest iter = x :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    split at h1
    case h_2 => simp at h1
    rename_i rules' _ _ hk'
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h1
    obtain ⟨rhs, hrhs, h2⟩ := bind_eq_ok h1
    have hrv : rhs.val = rules'.val.map (·.rhs) := by
      unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
        alloc.vec.FromIteratorVec.from_iter at hrhs
      simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hrhs
      obtain ⟨l, hl, hrhs⟩ := bind_eq_ok hrhs
      have hl' := iterToList_spec (map_pops
        (f := inductive.reject_omitted_reductions.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32) slice_pops
        (g := fun _ (x : env.Rule) => x.rhs)
        (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
          (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
      split at hrhs
      · cases Result.ok_injective hrhs
        rw [alloc.vec.Vec.from_val, hl']
        simp [sliceRest, vec_deref_val]
      · simp at hrhs
    obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3
      rw [hcons] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hk] at hk'
        cases hk'
        unfold inductive.has_occ_any at hb
        obtain ⟨it, hit, hb⟩ := bind_eq_ok hb
        unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
        cases Result.ok_injective hit
        refine has_occ_any_loop_false _ _ _ _ _ hb r.rhs ?_
        simp only [sliceRest, vec_deref_val, hrv]
        simpa using List.mem_map_of_mem hr
      · exact ih iter1 h3 actual ha np ni nm nmin rules k ind hk r hr
    · simp only [↓reduceIte] at h3
      obtain ⟨_, -, h3⟩ := bind_eq_ok h3
      cases Result.ok_injective h3

/-- The kind `declare_supplied` writes (`inductive.rs:1915-1926`): a supplied recursor's kind with the
inductive type of the generated recursor of its name. -/
def withInduct : env.Kind → env.Kind → env.Kind
  | .Recursor i1 i2 i3 i4 v b _, .Recursor _ _ _ _ _ _ b1 => .Recursor i1 i2 i3 i4 v b b1
  | k, _ => k

/-- The row `declare_supplied` writes for the supplied recursor `a`, given the generated recursors. -/
def SuppliedRow (generated : List env.Decl) (a : inductive.Rec) (d : env.Decl) : Prop :=
  ∃ g ∈ generated, g.name = a.d.name ∧ d = { a.d with kind := withInduct a.d.kind g.kind }

theorem replace_eq {inp inp' : parse.Input} {d : env.Decl} (h : inductive.replace inp d = Result.ok inp') :
    inp' = { inp with env := inp'.env } := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `declare_supplied` (`inductive.rs:1915-1926`) writes the supplied rows over the earlier rows and keeps
everything but the environment's rows. -/
theorem declare_supplied_loop_ok (generated : Slice env.Decl) :
    ∀ (iter : core.slice.iter.Iter inductive.Rec) (input out : parse.Input) (rows : U32 → Option env.Decl),
      inductive.declare_supplied_loop generated iter input = Result.ok out → EnvRows input.env rows →
      ∃ ds : List env.Decl, List.Forall₂ (SuppliedRow generated.val) (sliceRest iter) ds ∧
        EnvRows out.env (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ∧
        out = { input with env := out.env } ∧ out.env.names = input.env.names ∧
        out.env.name_map = input.env.name_map ∧ out.env.name_keys = input.env.name_keys ∧
        out.env.name_intern = input.env.name_intern := by
  partial_induct inductive.declare_supplied_loop
  intro loop ih iter input out rows h hrows
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    rw [hnil]
    exact ⟨[], .nil, hrows, rfl, rfl, rfl, rfl, rfl⟩
  | some actual =>
    simp only at h1
    have hcons : sliceRest iter = actual :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    cases decl_clone_eq hd
    obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
    unfold core.slice.Slice.iter at hi
    cases Result.ok_injective hi
    obtain ⟨⟨o1, it1⟩, hfind, h4⟩ := bind_eq_ok h3
    try simp only [Aeneas.Std.uncurry_apply_pair] at h4
    obtain ⟨g, hg, h5⟩ := bind_eq_ok h4
    cases o1 with
    | none =>
      unfold core.option.Option.unwrap at hg
      simp at hg
    | some g' =>
    unfold core.option.Option.unwrap at hg
    cases Result.ok_injective hg
    obtain ⟨hmem, hname⟩ := find_some_spec (Q := fun x : env.Decl => x.name = actual.d.name) (p0 := actual.d.name)
      (fun x b p' hx => by
        simp only [inductive.declare_supplied.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool.call_mut]
          at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
        exact ⟨rfl, fun hb => of_decide_eq_true hb⟩) hfind
    have hmem' : g ∈ generated.val := by simpa [sliceRest] using hmem
    obtain ⟨kd, hkd, h6⟩ := bind_eq_ok h5
    have hkd' : kd = withInduct actual.d.kind g.kind := by
      revert hkd
      cases actual.d.kind <;> try (intro hkd; cases Result.ok_injective hkd; rfl)
      cases g.kind <;> (intro hkd; cases Result.ok_injective hkd; rfl)
    subst hkd'
    obtain ⟨input1, hrep, h7⟩ := bind_eq_ok h6
    obtain ⟨hr1, hn1, hm1, hk1, hi1, -⟩ := replace_rows hrows hrep
    obtain ⟨ds, hds, hrows2, hout, hn2, hm2, hk2, hi2⟩ := ih iter1 input1 out _ h7 hr1
    refine ⟨{ actual.d with kind := withInduct actual.d.kind g.kind } :: ds, ?_, hrows2, ?_,
      hn2.trans hn1, hm2.trans hm1, hk2.trans hk1, hi2.trans hi1⟩
    · rw [hcons]
      exact .cons ⟨g, hmem', hname, rfl⟩ hds
    · rw [hout, replace_eq hrep]

/-- `verify_recs`' loop over the supplied recursors stops early only with an error. -/
theorem verify_recs_loop0_inr (generated : Slice env.Decl) (names : Slice U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Rec) (input : parse.Input) p,
      inductive.verify_recs_loop0 generated names iter input = Result.ok (.inr p) → ∃ e, p.1 = .Err e := by
  partial_induct inductive.verify_recs_loop0
  intro loop ih iter input p h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1
  | some actual =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, -, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Ok _ => exact ih iter1 input1 p h2
    | Err e =>
      cases Result.ok_injective h2
      exact ⟨e, rfl⟩

/-- Removing the omitted rows (`inductive.rs:1894-1898`): the map answers nothing at the removed names
and the earlier lookup elsewhere. -/
theorem verify_recs_loop1_get :
    ∀ (iter : core.slice.iter.Iter U32) (decls out : storage.Map U32 (alloc.sync.Arc env.Decl)),
      inductive.verify_recs_loop1 iter decls = Result.ok out → ∀ n,
        lookupDeclInMap out n = if n ∈ sliceRest iter then Result.ok none else lookupDeclInMap decls n := by
  partial_induct inductive.verify_recs_loop1
  intro loop ih iter decls out h n
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    simp [hnil]
  | some x =>
    simp only at h1
    have hcons : sliceRest iter = x :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨b, decls1⟩, hrm, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hget := map_get_remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 ⟨lawfulEq_u32, fun _ => rfl⟩ hrm n
    rw [ih iter1 decls1 out h2 n, hcons]
    unfold lookupDeclInMap
    rw [hget]
    by_cases hx : n = x
    · subst hx; simp
    · by_cases hn : n ∈ sliceRest iter1 <;> simp [hx, hn]

/-- Rows read off the declaration map of an environment without checking tables. -/
theorem EnvRows.of_map {ev : env.Environment} {rows : U32 → Option env.Decl}
    (hmap : ∀ n, lookupDeclInMap ev.decls n = Result.ok (rows n)) (hnames : ∀ n d, rows n = some d → d.name = n)
    (hc : ev.checking_cache = none) : EnvRows ev rows where
  map := hmap
  names := hnames
  dense c _ e := by rw [hc] at e; cases e
  metaAbsent c _ e := by rw [hc] at e; cases e
  metaClass c _ e := by rw [hc] at e; cases e
  metaNonrec c _ e := by rw [hc] at e; cases e
  metaPresent c _ e := by rw [hc] at e; cases e

/-- `verify_recs` (`inductive.rs:1878-1900`): every supplied recursor is certified against the generated
one of its name, and its rule right-hand sides mention no omitted recursor; the rows are the earlier rows
with the supplied recursors written over them and the omitted recursors removed; only the term store and
the rows change. -/
theorem verify_recs_ok {input out : parse.Input} {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32} {rows : U32 → Option env.Decl}
    (hok : StoreOK input.t.u.levels input.t.scope) (hlw : LevelArenaWF input.t.u.levels) (hinst : InstOK input.t)
    (hgen : GeneratedReads (arenaCell input.t.scope.nodes) generated.val) (hrows : EnvRows input.env rows)
    (h : inductive.verify_recs input recs generated names = Result.ok (.Ok (), out)) :
    ∃ ds : List env.Decl, List.Forall₂ (SuppliedRow generated.val) recs.val ds ∧
      EnvRows out.env (fun n => if n ∈ (generated.val.map (·.name)).filter (fun n => recs.val.all (·.d.name != n))
        then none else ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows n) ∧
      out = { input with t := out.t, env := out.env } ∧ out.env.names = input.env.names ∧
      out.env.name_map = input.env.name_map ∧ out.env.name_keys = input.env.name_keys ∧
      out.env.name_intern = input.env.name_intern ∧
      ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell input.t.scope.nodes) out.t generated.val actual) ∧
      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind, actual.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell input.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
          c ∉ (generated.val.map (·.name)).filter (fun n => recs.val.all (·.d.name != n))) := by
  unfold inductive.verify_recs at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.filter] at hf
  obtain ⟨omitted, hom, h⟩ := bind_eq_ok h
  have homv := verify_recs_omitted (Result.ok_injective hf).symm hom
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
  cases u
  simp only at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p =>
    obtain ⟨e, he⟩ := verify_recs_loop0_inr _ _ _ _ _ hs1
    cases Result.ok_injective h
    cases he
  | inl input1 =>
  simp only at h
  obtain ⟨input2, hds, h⟩ := bind_eq_ok h
  obtain ⟨⟨decls, back⟩, hdm, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨iter1, hit1, h⟩ := bind_eq_ok h
  simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
    at hit1
  cases Result.ok_injective hit1
  obtain ⟨decls1, hl1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hin1, hxN, hxL, hok1, hlw1, hinst1, hcert⟩ := verify_recs_loop_ok generated names _ input input1 hs1 hok hlw
    hinst hgen
  have hev1 : input1.env = input.env := by rw [hin1]
  unfold inductive.declare_supplied at hds
  obtain ⟨it2, hit2, hds⟩ := bind_eq_ok hds
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit2
  cases Result.ok_injective hit2
  obtain ⟨ds, hds', hrows2, hinp2, hn2, hm2, hk2, hi2⟩ :=
    declare_supplied_loop_ok generated _ input1 input2 rows hds (by rw [hev1]; exact hrows)
  obtain ⟨hdec, hdecls, hcache, hnames, hmap, hkeys, hint⟩ := decls_mut_back hdm decls1
  have hsr : ∀ {α : Type} (sl : Slice α), sliceRest { slice := sl, i := 0 } = sl.val := fun sl => by
    simp [sliceRest]
  rw [hsr] at hds' hcert
  have hrej : ∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind, actual.d.kind = .Recursor np ni nm nmin rules k ind →
      ∀ r ∈ rules.val, inductive.has_occ input.t input.env synthetic.Context.LIVE r.rhs
        (alloc.vec.Vec.deref omitted) = Result.ok false := by
    unfold inductive.reject_omitted_reductions at hr
    obtain ⟨it3, hit3, hr⟩ := bind_eq_ok hr
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit3
    cases Result.ok_injective hit3
    have := reject_omitted_loop_ok _ input _ hr
    rw [hsr] at this
    exact this
  have hdv : (alloc.vec.Vec.deref omitted).val = omitted.val := vec_deref_val omitted
  have ht2 : input2.t = input1.t := by rw [hinp2]
  refine ⟨ds, hds', EnvRows.of_map (fun n => ?_) (fun n d hd => ?_) (by simp only; exact hcache), ?_,
    by simp only; rw [hnames, hn2, hev1], by simp only; rw [hmap, hm2, hev1], by simp only; rw [hkeys, hk2, hev1],
    by simp only; rw [hint, hi2, hev1], ?_, ?_, ?_, ?_, ?_, by simp only; rw [ht2]; exact hcert, fun actual ha np ni nm nmin rules k ind hk r hrr raw
      hraw c hc hcom => ?_⟩
  · simp only
    have homv' : omitted.slice.val = _ := homv
    rw [hdecls, verify_recs_loop1_get _ _ _ hl1 n, hsr, homv', hdec]
    split
    · rfl
    · exact hrows2.map n
  · split at hd
    · cases hd
    · exact hrows2.names n d hd
  · rw [hinp2, hin1]
  · simp only; rw [ht2]; exact hxN
  · simp only; rw [ht2]; exact hxL
  · simp only; rw [ht2]; exact hok1
  · simp only; rw [ht2]; exact hlw1
  · simp only; rw [ht2]; exact hinst1
  · exact has_occ_false hok.terms.nodesWF hraw (hrej actual ha np ni nm nmin rules k ind hk r hrr)
      (occ_of_constIn (by rw [hdv, homv]; exact hcom) hc)

/-- The environment invariant moves to new rows over the same name tables when every new row is an old
row or admissible. -/
theorem EnvOK.of_rows {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {R R' : U32 → Option env.Decl} (hE : EnvOK t ev ctx R) (htab : EnvRows ev' R') (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hrow : ∀ n d, R' n = some d → R n = some d ∨ RowOK t ev d) :
    EnvOK t ev' ctx R' := by
  refine ⟨htab, fun n d' hd => ?_, fun n d' val hints hd hk => ?_,
    fun n d' np ni nm nmin rules k ind r hd hk hr => ?_,
    fun n d' np ni ctors rec refl nst all res idx hd hk => ?_, fun n d' parent cparams fields hd hk => ?_,
    fun n d' text hd hc ht => ?_, fun text n ht hr => ?_, fun n d' hd => ?_, hn ▸ hE.namesWF,
    fun n d' q hd hk => ?_⟩
  · rcases hrow n d' hd with e | ⟨h, -⟩
    · exact hE.tyClosed n d' e
    · exact h
  · rcases hrow n d' hd with e | ⟨-, h, -⟩
    · exact hE.valueClosed n d' val hints e hk
    · exact h val hints hk
  · rcases hrow n d' hd with e | ⟨-, -, h, -⟩
    · exact hE.rhsClosed n d' np ni nm nmin rules k ind r e hk hr
    · exact h np ni nm nmin rules k ind r hk hr
  · rcases hrow n d' hd with e | ⟨-, -, -, h, -⟩
    · exact hE.resLevel n d' np ni ctors rec refl nst all res idx e hk
    · exact h np ni ctors rec refl nst all res idx hk
  · rcases hrow n d' hd with e | ⟨-, -, -, -, h, -⟩
    · exact hE.ctorFields n d' parent cparams fields e hk
    · exact h parent cparams fields hk
  · rw [hn] at hc
    rcases hrow n d' hd with e | ⟨-, -, -, -, -, h, -⟩
    · exact hE.reservedSafe n d' text e hc ht
    · rw [htab.names n d' hd] at h
      exact h text hc ht
  · have hres : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
      unfold synthetic.resolve
      simp only [env.Environment.impl.name_map, hm]
    rw [hres] at hr
    rw [hn]
    exact hE.reservedNamed text n ht hr
  · rw [hn]
    rcases hrow n d' hd with e | ⟨-, -, -, -, -, -, h, -⟩
    · exact hE.rowsNamed n d' e
    · rw [htab.names n d' hd] at h
      exact h
  · rcases hrow n d' hd with e | ⟨-, -, -, -, -, -, -, h⟩
    · exact hE.quotKind n d' q e hk
    · exact h q hk

#print axioms reject_omitted_loop_ok
#print axioms declare_supplied_loop_ok
#print axioms verify_recs_ok

end Layered.Check
