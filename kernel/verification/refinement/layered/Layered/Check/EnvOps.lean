import Layered.Check.ValidateAll

/-!
# Environment Operations of Inductive Admission

Replacing a row (`inductive.rs:1928-1931`) writes the row at the declaration's name. Restoring saved declarations whose lookup agrees with the earlier map, with the checking tables dropped, brings back the earlier rows. Interning a structural or fresh universe name keeps the rows and only adds names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- `inductive::replace` writes the row of `d.name` and keeps the name tables and the terms. -/
theorem replace_rows {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows inp.env rows) (hr : inductive.replace inp d = Result.ok inp') :
    EnvRows inp'.env (Function.update rows d.name (some d)) ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧ inp'.t = inp.t := by
  unfold inductive.replace at hr
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hr
  obtain ⟨e1, hpu, hr⟩ := bind_eq_ok hr
  cases Result.ok_injective hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := env_put_rows h hpu rfl rfl rfl rfl rfl
  exact ⟨h1, h2, h3, h4, h5, rfl⟩

/-- Rows are read off the declaration map once the checking tables are dropped. -/
theorem EnvRows.restore {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hd : ∀ n, lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n) (hc : ev'.checking_cache = none) :
    EnvRows ev' rows where
  map n := by rw [hd]; exact h.map n
  names := h.names
  dense c _ e := by rw [hc] at e; cases e
  metaAbsent c _ e := by rw [hc] at e; cases e
  metaClass c _ e := by rw [hc] at e; cases e
  metaNonrec c _ e := by rw [hc] at e; cases e
  metaPresent c _ e := by rw [hc] at e; cases e

/-- `inductive::fresh_universe` interns a fresh universe name. -/
theorem fresh_universe_interns {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (h : inductive.fresh_universe ev ps = Result.ok (n, ev')) :
    DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' := by
  unfold inductive.fresh_universe at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ⟨name_kept h, name_grow h, name_keep h, name_cells h⟩

theorem fresh_universe_map_flat {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (h : inductive.fresh_universe ev ps = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat := by
  unfold inductive.fresh_universe at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact name_map_flat h

end Layered.Check
