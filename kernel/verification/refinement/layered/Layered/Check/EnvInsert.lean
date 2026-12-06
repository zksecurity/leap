import Layered.Check.MapSpec
import Layered.Check.EnvName

/-!
# Installing a Declaration

`Environment::insert` (`env.rs:632-645`) refuses a name that is already declared, and otherwise
writes the row at the declaration's name and drops the checking tables. The rows after it are the
earlier rows updated at that name, and the name tables are untouched.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

theorem lawfulEq_u32 : LawfulEq core.cmp.EqU32 := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_u32 a b]
  congr

theorem decls_mut_back {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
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

/-- Writing the row of `d` through `Environment::decls_mut` updates the rows at `d.name` and keeps
the name tables. -/
theorem decls_insert_rows {ev ev0 : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment} (h : EnvRows ev rows)
    (hdm : env.Environment.decls_mut ev0 = ok (m1, back)) (hdec : ev0.decls = ev.decls)
    (hnm : ev0.names = ev.names) (hnmap : ev0.name_map = ev.name_map) (hnk : ev0.name_keys = ev.name_keys)
    (hni : ev0.name_intern = ev.name_intern)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 m1 d.name d = ok m2) :
    EnvRows (back m2) (Function.update rows d.name (some d)) ∧ (back m2).names = ev.names ∧
      (back m2).name_map = ev.name_map ∧ (back m2).name_keys = ev.name_keys ∧
      (back m2).name_intern = ev.name_intern := by
  obtain ⟨hm1, hdecls, hcache, hnames, hmap, hkeys, hint⟩ := decls_mut_back hdm m2
  rw [hdec] at hm1
  subst hm1
  refine ⟨⟨fun n => ?_, fun n d' hn => ?_, fun c _ hc => ?_, fun c _ hc => ?_, fun c _ hc => ?_,
    fun c _ hc => ?_, fun c _ hc => ?_⟩, hnames.trans hnm, hmap.trans hnmap, hkeys.trans hnk, hint.trans hni⟩
  · unfold lookupDeclInMap
    rw [hdecls, map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32 (f := id) (fun _ => rfl)
      lawfulEq_u32 hins n]
    by_cases hn : n = d.name
    · subst hn; simp only [id_eq, ↓reduceIte, Function.update_self]
    · simp only [id_eq, hn, ↓reduceIte, Function.update_of_ne hn]
      exact h.map n
  · by_cases hnd : n = d.name
    · subst hnd; simp at hn; rw [← hn]
    · rw [Function.update_of_ne hnd] at hn; exact h.names n d' hn
  all_goals (rw [hcache] at hc; cases hc)

/-- `Environment::put` writes `d` at `d.name` and keeps the name tables. -/
theorem env_put_rows {ev ev0 ev' : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows ev rows) (hpu : env.Environment.put ev0 d = ok ev')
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
    (h : EnvRows ev rows) (hi : env.Environment.insert ev d = ok (.Ok (), ev')) :
    rows d.name = none ∧ EnvRows ev' (Function.update rows d.name (some d)) ∧
      ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧ ev'.name_keys = ev.name_keys ∧
      ev'.name_intern = ev.name_intern := by
  unfold env.Environment.insert env.Environment.insert_arc at hi
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at hi
  split at hi
  · obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases (Prod.mk.inj (Result.ok_injective hi)).1
  obtain ⟨b, hb, hi⟩ := bind_eq_ok hi
  have hnone : rows d.name = none := by
    unfold storage.Map.contains_key at hb
    obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
    have hm := h.map d.name
    unfold lookupDeclInMap at hm
    rw [hm] at ho
    cases Result.ok_injective ho
    cases b
    · cases hr : rows d.name with
      | none => rfl
      | some x => rw [hr] at hb; cases Result.ok_injective hb
    · split at hi
      · iterate 6 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
        cases (Prod.mk.inj (Result.ok_injective hi)).1
      · rename_i hbf; cases hbf rfl
  refine ⟨hnone, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨sp, _, hi⟩ := bind_eq_ok hi
    split at hi
    · obtain ⟨i, _, hi⟩ := bind_eq_ok hi
      obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      exact env_put_rows h hpu rfl rfl rfl rfl rfl
    · obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      exact env_put_rows h hpu rfl rfl rfl rfl rfl
  · simp only [↓reduceIte] at hi
    iterate 6 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases (Prod.mk.inj (Result.ok_injective hi)).1

#print axioms decls_mut_back

end Layered.Check
