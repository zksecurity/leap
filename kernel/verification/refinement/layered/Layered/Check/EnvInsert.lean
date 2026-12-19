import Layered.Check.MapSpec
import Layered.Check.EnvName
import Layered.Check.ArcLaw
import Layered.Check.Unwind
import LeapRefinement.Terms.MapBacking

/-!
# Installing a Declaration

`Environment::insert` (`env.rs:632-645`) refuses a name that is already declared, and otherwise
writes the row at the declaration's name and drops the checking tables. The rows after it are the
earlier rows updated at that name, and the name tables are untouched.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

theorem lawfulEq_u32 : LawfulEq core.cmp.EqU32 := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_u32 a b]
  congr

theorem decls_mut_back {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    m = ev.decls ∧ (back m').decls = m' ∧ (back m').checking_cache = none ∧ (back m').names = ev.names ∧
      (back m').name_map = ev.name_map ∧ (back m').name_keys = ev.name_keys ∧
      (back m').name_intern = ev.name_intern := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `decls_mut`'s write-back leaves every environment field but `decls` and `checking_cache` alone. -/
theorem decls_mut_back_fields {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    (back m').decls_ledger.holders = ev.decls_ledger.holders ∧
      (back m').names_ledger = ev.names_ledger ∧
      (back m').saved_decls_undo = ev.saved_decls_undo ∧
      (back m').compact_name_intern = ev.compact_name_intern ∧
      (back m').written = ev.written := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- `inductive.replace` (an `Environment::put`) keeps the ledgers' holders, the saved-decls undo
counter, the compact name intern table and the written-label list of the input's environment.
(`decls_ledger.label` and `last_label` are the map's own mutation label and do change.) -/
theorem replace_env_fields {inp inp' : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok inp') :
    inp'.env.decls_ledger.holders = inp.env.decls_ledger.holders ∧
      inp'.env.names_ledger = inp.env.names_ledger ∧
      inp'.env.saved_decls_undo = inp.env.saved_decls_undo ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hput, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.put at hput
  split at hput
  · obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    cases Result.ok_injective hput
    obtain ⟨a1, a2, a3, a4, -⟩ := decls_mut_back_fields hdm _
    exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    cases Result.ok_injective hput
    obtain ⟨a1, a2, a3, a4, -⟩ := decls_mut_back_fields hdm _
    exact ⟨a1, a2, a3, a4⟩

private theorem updateRows {ev ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (old : EnvRows ev rows) (cache : ev'.checking_cache = none)
    (read : ∀ n, lookupDeclInMap ev'.decls n =
      if n = d.name then .ok (some d) else lookupDeclInMap ev.decls n) :
    EnvRows ev' (Function.update rows d.name (some d)) := by
  refine ⟨?_, ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  · intro n
    rw [read, old.map]
    by_cases atNew : n = d.name
    · subst n
      simp only [↓reduceIte, Function.update_self]
    · rw [Function.update_of_ne atNew, ite_eq_right atNew]
  · intro n row hit
    by_cases atNew : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hit
      exact congrArg env.Decl.name hit.symm
    · rw [Function.update_of_ne atNew] at hit
      exact old.names n row hit
  all_goals rw [cache] at h; cases h

/-- Writing the row of `d` through `Environment::decls_mut` updates the rows at `d.name` and keeps
the name tables. -/
theorem decls_insert_rows {ev ev0 : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment} (h : EnvRows ev rows)
    (hdm : env.Environment.decls_mut ev0 = Result.ok (m1, back)) (hdec : ev0.decls = ev.decls)
    (hnm : ev0.names = ev.names) (hnmap : ev0.name_map = ev.name_map) (hnk : ev0.name_keys = ev.name_keys)
    (hni : ev0.name_intern = ev.name_intern)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1 d.name d = Result.ok m2) :
    EnvRows (back m2) (Function.update rows d.name (some d)) ∧ (back m2).names = ev.names ∧
      (back m2).name_map = ev.name_map ∧ (back m2).name_keys = ev.name_keys ∧
      (back m2).name_intern = ev.name_intern := by
  obtain ⟨hm1, hdecls, hcache, hnames, hmap, hkeys, hint⟩ := decls_mut_back hdm m2
  rw [hdec] at hm1
  subst m1
  refine ⟨updateRows h hcache ?_, hnames.trans hnm, hmap.trans hnmap, hkeys.trans hnk, hint.trans hni⟩
  intro n
  unfold lookupDeclInMap
  rw [hdecls, map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
    (f := id) (fun _ => rfl) lawfulEq_u32 hins n]
  rfl

/-- `Environment::put` writes `d` at `d.name` and keeps the name tables. -/
theorem env_put_rows {ev ev0 ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows ev rows) (hpu : env.Environment.put ev0 d = Result.ok ev')
    (hd : ev0.decls = ev.decls) (hn : ev0.names = ev.names) (hm : ev0.name_map = ev.name_map)
    (hk : ev0.name_keys = ev.name_keys) (hint : ev0.name_intern = ev.name_intern) :
    EnvRows ev' (Function.update rows d.name (some d)) ∧
      ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧ ev'.name_keys = ev.name_keys ∧
      ev'.name_intern = ev.name_intern := by
  unfold env.Environment.put at hpu
  cases hw : ev0.written with
  | none =>
    rw [hw] at hpu; dsimp only at hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact decls_insert_rows h hdm hd hn hm hk hint hins
  | some w =>
    rw [hw] at hpu; dsimp only at hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact decls_insert_rows h hdm hd hn hm hk hint hins

/-- An accepted `Environment::insert` of `d` writes the row of `d.name`, which was undeclared. -/
theorem env_insert_rows {ev ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows ev rows) (hi : env.Environment.insert ev d = Result.ok (.Ok (), ev')) :
    rows d.name = none ∧ EnvRows ev' (Function.update rows d.name (some d)) ∧
      ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧ ev'.name_keys = ev.name_keys ∧
      ev'.name_intern = ev.name_intern := by
  unfold env.Environment.insert env.Environment.insert_arc at hi
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at hi
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases (Prod.mk.inj (Result.ok_injective hi)).1
  simp only [anon, ↓reduceIte] at hi
  obtain ⟨held, _, hi⟩ := bind_eq_ok hi
  obtain ⟨step, choose, hi⟩ := bind_eq_ok hi
  have keep : match step with
      | .inl out => out = ev
      | .inr out => out.1 = .Ok () →
          rows d.name = none ∧ EnvRows out.2 (Function.update rows d.name (some d)) ∧
          out.2.names = ev.names ∧ out.2.name_map = ev.name_map ∧
          out.2.name_keys = ev.name_keys ∧ out.2.name_intern = ev.name_intern := by
    cases held with
    | true =>
      simp only [↓reduceIte] at choose
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => out.1 = .Ok () →
              rows d.name = none ∧ EnvRows out.2 (Function.update rows d.name (some d)) ∧
              out.2.names = ev.names ∧ out.2.name_map = ev.name_map ∧
              out.2.name_keys = ev.name_keys ∧ out.2.name_intern = ev.name_intern := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, insert, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              obtain ⟨absent, reads⟩ := (map_get_insert_if_absent _ _ _
                U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                _ core.clone.CloneU32 lawfulEq_u32
                (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl)
                lawfulEq_u32 insert).1 rfl
              intro _
              refine ⟨Result.ok_injective ((h.map d.name).symm.trans absent), updateRows h rfl ?_,
                rfl, rfl, rfl, rfl⟩
              intro n
              change lookupDeclInMap (back (some m)) n = _
              rw [restore]
              exact reads n
            | false =>
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro impossible
              change core.result.Result.Err _ = core.result.Result.Ok () at impossible
              cases impossible
        · rw [ite_eq_right noWrites] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at hi
    peel hi as ⟨present, found⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at hi
      unwind hi
      cases (Prod.mk.inj (Result.ok_injective hi)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hi
      peel hi as ⟨out, put⟩
      cases Result.ok_injective hi
      refine ⟨?_, env_put_rows h put rfl rfl rfl rfl rfl⟩
      unfold storage.Map.contains_key at found
      obtain ⟨o, lookup, found⟩ := bind_eq_ok found
      have read := h.map d.name
      unfold lookupDeclInMap at read
      rw [read] at lookup
      cases Result.ok_injective lookup
      cases key : rows d.name with
      | none => rfl
      | some row => rw [key] at found; cases Result.ok_injective found
  | inr out =>
    cases Result.ok_injective hi
    exact keep rfl

private theorem map_insert_if_absent_flat_decl {m m' : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {k : U32} {v : alloc.sync.Arc env.Decl} {inserted : Bool}
    (h : storage.Map.insert_if_absent U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m k v = Result.ok (inserted, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | rfl | exact map_insert_flat (by assumption)

theorem env_put_decls_flat_ok {ev0 ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev0 d = Result.ok ev') : ev'.decls.flat = ev0.decls.flat := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]

theorem env_insert_decls_flat_ok {ev ev' : env.Environment} {d : env.Decl}
    (h : env.Environment.insert ev d = Result.ok (.Ok (), ev')) :
    ev'.decls.flat = ev.decls.flat := by
  unfold env.Environment.insert env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at h
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [anon, ↓reduceIte] at h
  obtain ⟨held, _, h⟩ := bind_eq_ok h
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have keep : match step with
      | .inl out => out = ev
      | .inr out => out.1 = .Ok () → out.2.decls.flat = ev.decls.flat := by
    cases held with
    | true =>
      simp only [↓reduceIte] at choose
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => out.1 = .Ok () → out.2.decls.flat = ev.decls.flat := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, insert, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro _
              change (back (some m)).flat = ev.decls.flat
              rw [restore]
              exact map_insert_if_absent_flat_decl insert
            | false =>
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro impossible
              change core.result.Result.Err _ = core.result.Result.Ok () at impossible
              cases impossible
        · rw [ite_eq_right noWrites] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at h
    obtain ⟨present, _, h⟩ := bind_eq_ok h
    cases present with
    | true =>
      simp only [↓reduceIte] at h
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨out, put, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact env_put_decls_flat_ok put
  | inr out =>
    cases Result.ok_injective h
    exact keep rfl

theorem env_insert_err {ev ev' : env.Environment} {d : env.Decl} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.insert ev d = Result.ok (.Err e, ev')) : ev' = ev := by
  unfold env.Environment.insert env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at h
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  simp only [anon, ↓reduceIte] at h
  obtain ⟨held, _, h⟩ := bind_eq_ok h
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have keep : match step with
      | .inl out => out = ev
      | .inr out => (∃ err, out.1 = .Err err) → out.2 = ev := by
    cases held with
    | true =>
      simp only [↓reduceIte] at choose
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => (∃ err, out.1 = .Err err) → out.2 = ev := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, insert, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              rintro ⟨err, bad⟩
              change core.result.Result.Ok () = core.result.Result.Err err at bad
              cases bad
            | false =>
              have same := (map_get_insert_if_absent _ _ _
                U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                _ core.clone.CloneU32 lawfulEq_u32
                (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl)
                lawfulEq_u32 insert).2 rfl
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro _
              rw [restore, same.1]
        · rw [ite_eq_right noWrites] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at h
    peel h as ⟨present, _found⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at h
      unwind h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      peel h as ⟨out, _put⟩
      cases (Prod.mk.inj (Result.ok_injective h)).1
  | inr out =>
    cases Result.ok_injective h
    exact keep ⟨e, rfl⟩


end Layered.Check
