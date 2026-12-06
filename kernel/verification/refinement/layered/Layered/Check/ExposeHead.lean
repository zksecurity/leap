import Layered.Check.QuotientSteps
import Layered.Check.EnvOK
import Layered.Terms.Substitute
import Layered.Terms.Spine

/-!
# Exposing a Head (`inductive::expose_head`)

`expose_head` contracts the head of a term's spine by source β, ζ or δ, by substitution and level
instantiation only. An exposed result reads a raw term related to the input by `ExposeStep`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `raw'` contracts the head of `raw`: β of a λ head applied to an argument, ζ of a `let` head, or
δ of a safe, total definition applied at as many levels as it has universe parameters. -/
def ExposeStep (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (raw raw' : RawTerm) : Prop :=
  (∃ ty b a rest, RawTerm.spine raw = (.lam ty b, a :: rest) ∧ raw' = rest.foldl .app (b.substOne a 0)) ∨
  (∃ ty v b, (RawTerm.spine raw).1 = .letE ty v b ∧ raw' = (RawTerm.spine raw).2.foldl .app (b.substOne v 0)) ∨
  (∃ n us d value hints vals V V', (RawTerm.spine raw).1 = .const n us ∧ rows n = some d ∧
    d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    List.Forall₂ (LvlEval levels) us vals ∧ d.params.val.length = us.length ∧
    RawTermDenotes nodes value V ∧ RawLvlMap (LevelMapped levels d.params.val us vals) V V' ∧
    raw' = (RawTerm.spine raw).2.foldl .app V')

theorem split_first_some {α : Type} {s r : Slice α} {x : α}
    (h : core.slice.Slice.split_first s = ok (some (x, r))) : s.val = x :: r.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  · cases Result.ok_injective h
  · rename_i y ys hy
    cases Result.ok_injective h
    simpa [Slice.from_val] using hy

/-- Every level of a list below the length of a well-formed level arena evaluates. -/
theorem lvlEval_list {L : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF L) :
    ∀ us : List U32, (∀ l ∈ us, l.val < arenaLen L) → ∃ vals, List.Forall₂ (LvlEval (arenaCell L)) us vals
  | [], _ => ⟨[], .nil⟩
  | l :: us, h => by
    obtain ⟨u, hu⟩ := lvlEval_exists hw l.val l rfl (h l (by simp))
    obtain ⟨vals, hv⟩ := lvlEval_list hw us (fun x hx => h x (by simp [hx]))
    exact ⟨u :: vals, .cons hu hv⟩

/-- `inductive::expose_head` (`inductive.rs:295-318`). -/
theorem expose_head_ok {ck ck' : check.Checker} {e : U32} {o : Option U32} {raw : RawTerm}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (hr : RawTermDenotes (arenaCell ck.en.t.scope.nodes) e raw)
    (h : inductive.expose_head ck e = ok (o, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (arenaCell ck'.en.t.scope.nodes) i raw' ∧
        ExposeStep (arenaCell ck'.en.t.scope.nodes) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
  have hnone : (none, ck) = (o, ck') → ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (arenaCell ck'.en.t.scope.nodes) i raw' ∧
        ExposeStep (arenaCell ck'.en.t.scope.nodes) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
    intro heq
    cases heq
    exact ⟨rfl, ArenaExtends.refl _, ArenaExtends.refl _, hok, hw, hinst, fun _ hi => by cases hi⟩
  -- The tail shared by the three contractions: the head applied to the remaining arguments.
  have finish : ∀ (t1 t2 : term.Terms) (head i : U32) (rest : Slice U32) (H : RawTerm) (ras : List RawTerm),
      ArenaExtends ck.en.t.scope.nodes t1.scope.nodes → ArenaExtends ck.en.t.u.levels t1.u.levels →
      StoreOK t1.u.levels t1.scope → LevelArenaWF t1.u.levels → InstOK t1 →
      RawTermDenotes (arenaCell t1.scope.nodes) head H →
      List.Forall₂ (RawTermDenotes (arenaCell ck.en.t.scope.nodes)) rest.val ras →
      term.Terms.apps t1 head rest = ok (i, t2) →
      ArenaExtends ck.en.t.scope.nodes t2.scope.nodes ∧ ArenaExtends ck.en.t.u.levels t2.u.levels ∧
        StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
        ArenaExtends t1.scope.nodes t2.scope.nodes ∧ t2.u = t1.u ∧
        RawTermDenotes (arenaCell t2.scope.nodes) i (ras.foldl .app H) := by
    intro t1 t2 head i rest H ras hx1 hl1 hok1 hw1 hi1 hH hras happ
    obtain ⟨hok2, hx2, hu2, hi⟩ :=
      apps_store_ok hok1 hH (hras.imp (fun _ _ hr' => hr'.mono hx1)) happ
    refine ⟨hx1.trans hx2, by rw [hu2]; exact hl1, hok2, by rw [hu2]; exact hw1,
      hi1.scope_grow (apps_scope happ) hx2, hx2, hu2, hi⟩
  unfold inductive.expose_head at h
  obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hargsOK, hf, hargs⟩ := terms_spine_spec hok.terms.nodesWF hr hsp
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hok.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  rw [node_clone, bind_ok] at h
  have hraw := raw_inv hcell hf
  generalize hS : RawTerm.spine raw = S at hraw hargs
  obtain ⟨S1, S2⟩ := S
  dsimp only at hraw hargs
  split at h
  · -- δ
    rename_i n2 us
    simp only [RawOfNode] at hraw
    have hmap := hE.table.map n2
    unfold lookupDeclInMap at hmap
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hmap] at h
    cases hrow : rows n2 with
    | none => rw [hrow] at h; exact hnone (Result.ok_injective h)
    | some d =>
      rw [hrow] at h
      dsimp only at h
      split at h
      · rename_i value hints hkind
        cases hunsafe : d.unsafe_
        swap
        · simp only [hunsafe, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        simp only [hunsafe, Bool.false_eq_true, ↓reduceIte] at h
        cases hpartial : d.«partial»
        swap
        · simp only [hpartial, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        simp only [hpartial, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        have hs1v : s1.val = UniverseArgs.toList us := by
          unfold expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref at hs1
          exact universe_args_slice hs1
        by_cases hlen : (alloc.vec.Vec.len d.params != Slice.len s1) = true
        · simp only [hlen, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
        have hlenv : d.params.val.length = (UniverseArgs.toList us).length := by
          simpa [hs1v] using hlen
        obtain ⟨us1, hus1, h⟩ := bind_eq_ok h
        have hus1v : us1.val = s1.val := by
          have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s1 (fun _ _ => rfl)
          rw [hus1, WP.spec_ok] at hsp
          rw [hsp]; rfl
        obtain ⟨⟨head, t1⟩, hinstl, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hin : ∀ l ∈ UniverseArgs.toList us, l.val < arenaLen ck.en.t.u.levels :=
          hok.terms.levelsIn _ _ hcell
        obtain ⟨vals, hvals⟩ := lvlEval_list hw _ hin
        have hderef : ∀ v : alloc.vec.Vec U32, (alloc.vec.Vec.deref v).val = v.val := fun v => by
          simp [alloc.vec.Vec.deref]
        have hvals' : List.Forall₂ (LvlEval (arenaCell ck.en.t.u.levels)) (alloc.vec.Vec.deref us1).val vals := by
          rw [hderef, hus1v, hs1v]; exact hvals
        obtain ⟨hx1, hl1, hok1, hw1, hi1, hden⟩ := instantiate_levels_ok hok hw hvals' hinst hinstl
        obtain ⟨V, hV, _⟩ := hE.valueClosed n2 d value hints hrow hkind
        obtain ⟨V', hV', hmapV⟩ := hden V hV
        obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
        have hs4v := args_deref hargsOK hs4
        obtain ⟨rest, hrest, h⟩ := bind_eq_ok h
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index] at hrest
        cases Result.ok_injective hrest
        obtain ⟨⟨i3, t2⟩, happ, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        obtain ⟨hx, hl, hok2, hw2, hi2, hx2, hu2, hres⟩ :=
          finish t1 t2 head i3 s4 V' S2 hx1 hl1 hok1 hw1 hi1 hV' (by rw [hs4v]; exact hargs) happ
        refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
        cases hi
        refine ⟨_, hres, .inr (.inr ⟨n2, _, d, value, hints, vals, V, V', by rw [hS]; exact hraw, hrow,
          hkind, hunsafe, hpartial, ?_, hlenv, ?_, ?_, by rw [hS]⟩)⟩
        · rw [hu2]; exact hvals.imp (fun _ _ hv => hv.mono hl1)
        · exact hV.mono (hx1.trans hx2)
        · rw [hu2]
          simp only [hderef, hus1v, hs1v] at hmapV
          exact hmapV
      · exact hnone (Result.ok_injective h)
  · -- β
    rename_i _ body
    simp only [RawOfNode] at hraw
    obtain ⟨rty, rb, rfl, _, hbody⟩ := hraw
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v := args_deref hargsOK hs1
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact hnone (Result.ok_injective h)
    | some p =>
      obtain ⟨arg, rest⟩ := p
      dsimp only at h
      have hsplit := split_first_some ho1
      rw [← hs1v, hsplit] at hargs
      cases hargs with
      | cons harg hrest =>
        rename_i ta ras
        obtain ⟨⟨head, t1⟩, hsub, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hso, hok1, hx1, hhead⟩ := terms_subst_ok hok hbody harg hsub
        have hu1 : t1.u = ck.en.t.u := by rw [hso]
        obtain ⟨⟨i1, t2⟩, happ, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        obtain ⟨hx, hl, hok2, hw2, hi2, -, -, hres⟩ :=
          finish t1 t2 head i1 rest _ ras hx1 (by rw [hu1]; exact ArenaExtends.refl _) hok1
            (by rw [hu1]; exact hw) (hinst.scope_grow hso hx1) hhead hrest happ
        refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
        cases hi
        exact ⟨_, hres, .inl ⟨rty, rb, ta, ras, hS, rfl⟩⟩
  · -- ζ
    rename_i _ value body
    simp only [RawOfNode] at hraw
    obtain ⟨rty, rv, rb, rfl, _, hvalue, hbody⟩ := hraw
    obtain ⟨⟨head, t1⟩, hsub, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hso, hok1, hx1, hhead⟩ := terms_subst_ok hok hbody hvalue hsub
    have hu1 : t1.u = ck.en.t.u := by rw [hso]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v := args_deref hargsOK hs1
    obtain ⟨rest, hrest, h⟩ := bind_eq_ok h
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index] at hrest
    cases Result.ok_injective hrest
    obtain ⟨⟨i1, t2⟩, happ, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    obtain ⟨hx, hl, hok2, hw2, hi2, -, -, hres⟩ :=
      finish t1 t2 head i1 s1 _ S2 hx1 (by rw [hu1]; exact ArenaExtends.refl _) hok1
        (by rw [hu1]; exact hw) (hinst.scope_grow hso hx1) hhead (by rw [hs1v]; exact hargs) happ
    refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
    cases hi
    exact ⟨_, hres, .inr (.inl ⟨rty, rv, rb, by rw [hS], by rw [hS]⟩)⟩
  · exact hnone (Result.ok_injective h)

#print axioms expose_head_ok

end Layered.Check
