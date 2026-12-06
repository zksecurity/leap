import Layered.Check.ValidateAll

/-!
# Environment Operations of Inductive Admission

Replacing a row (`inductive.rs:1928-1931`) writes the row at the declaration's name. Running a
generation step under `Input::with_saved_decls` (`parse.rs`) and restoring the saved declarations
brings back the rows from before the step while keeping the names it interned. Interning a
structural or fresh universe name keeps the rows and only adds names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- `inductive::replace` writes the row of `d.name` and keeps the name tables and the terms. -/
theorem replace_rows {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (h : EnvRows inp.env rows) (hr : inductive.replace inp d = ok inp') :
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
    (hd : ev'.decls = ev.decls) (hc : ev'.checking_cache = none) : EnvRows ev' rows where
  map n := by rw [hd]; exact h.map n
  names := h.names
  dense c _ e := by rw [hc] at e; cases e
  metaAbsent c _ e := by rw [hc] at e; cases e
  metaClass c _ e := by rw [hc] at e; cases e
  metaNonrec c _ e := by rw [hc] at e; cases e
  metaPresent c _ e := by rw [hc] at e; cases e

/-- `Input::with_saved_decls`: an accepted step runs on the input with its declarations held, and
afterwards the declarations are the saved ones while the names and terms are the step's. -/
theorem with_saved_decls_ok {T T1 : Type}
    {inst : core.ops.function.FnOnce T1 parse.Input
      (core.result.Result T (error_ast.Error error.Diagnostic) × parse.Input)}
    {inp inp' : parse.Input} {f : T1} {x : T}
    (h : parse.Input.with_saved_decls inst inp f = ok (.Ok x, inp')) :
    ∃ inp0 inp1, inp0.env.decls = inp.env.decls ∧ inp0.env.checking_cache = inp.env.checking_cache ∧
      inp0.env.names = inp.env.names ∧ inp0.env.name_map = inp.env.name_map ∧
      inp0.env.name_keys = inp.env.name_keys ∧ inp0.env.name_intern = inp.env.name_intern ∧ inp0.t = inp.t ∧
      inp0.checks = inp.checks ∧ inst.call_once f inp0 = ok (.Ok x, inp1) ∧
      inp'.env.decls = inp.env.decls ∧ inp'.env.checking_cache = none ∧ inp'.env.names = inp1.env.names ∧
      inp'.env.name_map = inp1.env.name_map ∧ inp'.env.name_keys = inp1.env.name_keys ∧
      inp'.env.name_intern = inp1.env.name_intern ∧ inp'.t = inp1.t ∧ inp'.checks = inp1.checks := by
  unfold parse.Input.with_saved_decls at h
  obtain ⟨⟨saved, e⟩, hsave, h⟩ := bind_eq_ok h
  unfold env.Environment.save_decls at hsave
  obtain ⟨⟨label, ml⟩, _, hsave⟩ := bind_eq_ok hsave
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at hsave
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsave)
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, inp1⟩, hg, h⟩ := bind_eq_ok h
  unfold parse.Input.guarded at hg
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hg
  obtain ⟨⟨r', inp2⟩, hcall, hg⟩ := bind_eq_ok hg
  simp only [Aeneas.Std.uncurry_apply_pair] at hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r' with
  | Err e =>
    simp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok y =>
  simp only at h
  obtain ⟨e1, hres, h⟩ := bind_eq_ok h
  unfold env.Environment.restore_decls at hres
  obtain ⟨ml', _, hres⟩ := bind_eq_ok hres
  cases Result.ok_injective hres
  obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hr
  refine ⟨_, inp2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `Environment::str_name` interns a structural name. -/
theorem str_name_interns {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = ok (n, ev')) :
    DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' := by
  unfold env.Environment.str_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ⟨intern_name_kept h, intern_name_grow h, intern_name_keep h, intern_name_cells h⟩

/-- `inductive::fresh_universe` interns a fresh universe name. -/
theorem fresh_universe_interns {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (h : inductive.fresh_universe ev ps = ok (n, ev')) :
    DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' := by
  unfold inductive.fresh_universe at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ⟨name_kept h, name_grow h, name_keep h, name_cells h⟩

end Layered.Check
