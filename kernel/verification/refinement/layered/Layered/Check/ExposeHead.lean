import Model.ProofParts
import Layered.Check.QuotientSteps
import Layered.Check.EnvOKSteps
import Layered.Check.HasOcc
import Layered.Terms.Substitute
import Layered.Terms.Spine

/-!
# Exposing a Head (`inductive::expose_step`)

`expose_head` contracts the head of a term's spine by source β, ζ or δ, by substitution and level
instantiation only. `expose_step` also selects constructor fields and descends into projection
receivers. Its stack records the surrounding projections with their application spines.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check
open scoped Model.ProofParts

/-- `raw'` contracts the head of `raw`: β of a λ head applied to an argument, ζ of a `let` head, or
δ of a safe, total definition applied at as many levels as it has universe parameters. -/
def ExposeHead (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (raw raw' : RawTerm) : Prop :=
  (∃ ty b a rest, RawTerm.spine raw = (.lam ty b, a :: rest) ∧ raw' = rest.foldl .app (b.substOne a 0)) ∨
  (∃ ty v b, (RawTerm.spine raw).1 = .letE ty v b ∧ raw' = (RawTerm.spine raw).2.foldl .app (b.substOne v 0)) ∨
  (∃ n us d value hints vals V V', (RawTerm.spine raw).1 = .const n us ∧ rows n = some d ∧
    d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    List.Forall₂ (LvlEval levels) us vals ∧ d.params.val.length = us.length ∧
    RawTermDenotes nodes value V ∧ RawLvlMap (LevelMapped levels d.params.val us vals) V V' ∧
    raw' = (RawTerm.spine raw).2.foldl .app V')

/-- The selected argument of a saturated, safe constructor of the projection owner.
The constructor's parameter count is the offset of its first field in the source spine. -/
def SelectedField (rows : U32 → Option env.Decl) (owner idx : U32) (receiver field : RawTerm) : Prop :=
  ∃ cname us d np nf, (RawTerm.spine receiver).1 = .const cname us ∧ rows cname = some d ∧
    d.kind = .Constructor owner np nf ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    (RawTerm.spine receiver).2.length = np.val + nf.val ∧ idx.val < nf.val ∧
    (RawTerm.spine receiver).2[np.val + idx.val]? = some field

theorem SelectedField.mem {rows : U32 → Option env.Decl} {owner idx : U32} {receiver field : RawTerm}
    (h : SelectedField rows owner idx receiver field) : field ∈ (RawTerm.spine receiver).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hget⟩ := h
  exact List.mem_of_getElem? hget

/-- One contraction, possibly inside the receiver of a projection. Every enclosing
application keeps its trailing arguments. -/
inductive ExposeStep (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) : RawTerm → RawTerm → Prop
  | head {x y} : ExposeHead nodes levels rows x y → ExposeStep nodes levels rows x y
  | select {x owner idx receiver field} : (RawTerm.spine x).1 = .proj owner idx receiver →
      SelectedField rows owner idx receiver field →
      ExposeStep nodes levels rows x ((RawTerm.spine x).2.foldl .app field)
  | receiver {x owner idx s s'} : (RawTerm.spine x).1 = .proj owner idx s →
      ExposeStep nodes levels rows s s' →
      ExposeStep nodes levels rows x ((RawTerm.spine x).2.foldl .app (.proj owner idx s'))

theorem split_first_some {α : Type} {s r : Slice α} {x : α}
    (h : core.slice.Slice.split_first s = Result.ok (some (x, r))) : s.val = x :: r.val := by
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

/-- `inductive::expose_head` performs a head contraction without descending into receivers. -/
theorem expose_head_ok {ck ck' : check.Checker} {e : U32} {o : Option U32} {raw : RawTerm}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.expose_head ck e = Result.ok (o, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeHead (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
  have hnone : (none, ck) = (o, ck') → ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeHead (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
    intro heq
    cases heq
    exact ⟨rfl, TermArenasExtend.refl _, ArenaExtends.refl _, hok, hw, hinst, fun _ hi => by cases hi⟩
  -- The tail shared by the three contractions: the head applied to the remaining arguments.
  have finish : ∀ (t1 t2 : term.Terms) (head i : U32) (rest : Slice U32) (H : RawTerm) (ras : List RawTerm),
      TermArenasExtend ck.en.t.scope t1.scope → ArenaExtends ck.en.t.u.levels t1.u.levels →
      StoreOK t1.u.levels t1.scope → LevelArenaWF t1.u.levels → InstOK t1 →
      RawTermDenotes (termCell t1.scope) head H →
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) rest.val ras →
      term.Terms.apps t1 head rest = ok (i, t2) →
      TermArenasExtend ck.en.t.scope t2.scope ∧ ArenaExtends ck.en.t.u.levels t2.u.levels ∧
        StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
        TermArenasExtend t1.scope t2.scope ∧ t2.u = t1.u ∧
        RawTermDenotes (termCell t2.scope) i (ras.foldl .app H) := by
    intro t1 t2 head i rest H ras hx1 hl1 hok1 hw1 hi1 hH hras happ
    obtain ⟨hok2, hx2, hu2, hi⟩ :=
      apps_store_ok hok1 hH (hras.imp (fun _ _ hr' => hr'.mono hx1.cells)) happ
    refine ⟨hx1.trans hx2, by rw [hu2]; exact hl1, hok2, by rw [hu2]; exact hw1,
      hi1.scope_grow (apps_scope happ) hx2, hx2, hu2, hi⟩
  unfold inductive.expose_head at h
  obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hargsOK, hf, hargs⟩ := terms_spine_spec hok.terms.store.packed hok.terms.store.extra hr hsp
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨view, hView, h⟩ := bind_eq_ok h
  generalize hS : RawTerm.spine raw = S at hf hargs
  obtain ⟨S1, S2⟩ := S
  dsimp only at hf hargs
  obtain ⟨n, hCell⟩ : ∃ n, termCell ck.en.t.scope f.val = some n := by
    cases hf <;> exact ⟨_, ‹_›⟩
  have hfields := view_node_cell hok.terms.store.packed hok.terms.store.extra hView hCell
  cases view <;> dsimp only at hfields h
  all_goals try exact hnone (Result.ok_injective h)
  case Const n2 empty =>
    obtain ⟨hidden, _, h⟩ := bind_eq_ok h
    cases hidden
    case true => exact hnone (Result.ok_injective h)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨packed, ls, us, hPacked, hLevels, hUS, rfl, hEmpty⟩ := hfields
    have hraw := raw_inv hCell hf
    have hus : UniverseArgs.toList us = ls := universeArgsOfList_toList hUS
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
        obtain ⟨argsL, hArgsL, h⟩ := bind_eq_ok h
        have hArgLevels : argsL.data.val = ls := by
          by_cases he : empty = true
          · simp only [he] at hArgsL
            rw [hEmpty he]
            unfold smallvec.SmallVec.new at hArgsL
            cases Result.ok_injective hArgsL
            rfl
          · simp only [he] at hArgsL
            simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hArgsL
            unfold scope_backend.Storage.const_universe_args at hArgsL
            simp only [lift, bind_ok] at hArgsL
            obtain ⟨packed', hPacked', hArgsL⟩ := bind_eq_ok hArgsL
            have hRead := hok.terms.store.packed.arenaCell_of_packed_uncached hPacked'
            rw [cast_usize_val, hPacked] at hRead
            cases hRead
            exact const_universe_args_spec hok.terms.store.level_args hok.terms.store.levelArgsBound hLevels hArgsL
        by_cases hunsafe : d.unsafe_ = true
        · simp only [hunsafe, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        have hunsafe' : d.unsafe_ = false := Bool.eq_false_iff.mpr hunsafe
        simp only [hunsafe', Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpartial : d.«partial» = true
        · simp only [hpartial, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        have hpartial' : d.«partial» = false := Bool.eq_false_iff.mpr hpartial
        simp only [hpartial', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨len, hLen, h⟩ := bind_eq_ok h
        rw [Leap.Refinement.Models.smallvec_len_spec] at hLen
        cases Result.ok_injective hLen
        by_cases hlen : (alloc.vec.Vec.len d.params != alloc.vec.Vec.len argsL.data) = true
        · simp only [hlen, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        simp only [hlen] at h
        have hlenv : d.params.val.length = (UniverseArgs.toList us).length := by
          simpa [hus, hArgLevels] using hlen
        obtain ⟨levels, hReadLevels, h⟩ := bind_eq_ok h
        have hLevelVals : levels.val = UniverseArgs.toList us := by
          unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hReadLevels
          cases Result.ok_injective hReadLevels
          exact hArgLevels.trans hus.symm
        obtain ⟨⟨head, t1⟩, hinstl, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hin : ∀ l ∈ UniverseArgs.toList us, l.val < arenaLen ck.en.t.u.levels :=
          hok.terms.levelsIn _ _ hCell
        obtain ⟨vals, hvals⟩ := lvlEval_list hw _ hin
        have hvals' : List.Forall₂ (LvlEval (arenaCell ck.en.t.u.levels)) levels.val vals := by
          rw [hLevelVals]; exact hvals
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
          hkind, hunsafe', hpartial', ?_, hlenv, ?_, ?_, by rw [hS]⟩)⟩
        · rw [hu2]; exact hvals.imp (fun _ _ hv => hv.mono hl1)
        · exact hV.mono (hx1.trans hx2).cells
        · rw [hu2]
          rw [hLevelVals] at hmapV
          simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using hmapV
      · exact hnone (Result.ok_injective h)
  case Lam ty body =>
    rw [hfields] at hCell
    have hraw := raw_inv hCell hf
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
  case Let ty value body =>
    rw [hfields] at hCell
    have hraw := raw_inv hCell hf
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

theorem ExposeStep.mono {a b : scope_backend.Storage} {la lb : verified_arena.Arena level_ast.Univ}
    {rows : U32 → Option env.Decl} {raw raw' : RawTerm}
    (hn : TermArenasExtend a b) (hl : ArenaExtends la lb)
    (h : ExposeStep (termCell a) (arenaCell la) rows raw raw') :
    ExposeStep (termCell b) (arenaCell lb) rows raw raw' := by
  induction h with
  | select h f => exact .select h f
  | receiver h _ ih => exact .receiver h ih
  | head h =>
    apply ExposeStep.head
    rcases h with h | h | ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5,
        h6.imp (fun _ _ hv => hv.mono hl), h7, ?_, h9.mono (fun _ _ hs => hs.mono hl), h10⟩)
      exact h8.mono hn.cells

theorem head_arity_loop_spine {sc : scope_backend.Storage}
    (hp : ArenaWF sc.packed) (he : ArenaWF sc.extra) :
    ∀ (e : U32) (count : Usize) (out : U32 × Usize),
      verified_structural.head_arity_loop e sc count = .ok out →
      ∀ (r : RawTerm), RawTermDenotes (termCell sc) e r →
        RawTermDenotes (termCell sc) out.1 (RawTerm.spine r).1 := by
  partial_induct verified_structural.head_arity_loop
  intro loop ih e count out h r hr
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | App f a =>
    obtain ⟨count', _, h⟩ := bind_eq_ok h
    cases hr with
    | app hc hf ha =>
      have hcell := Layered.Check.view_node_cell hp he hnv hc
      cases hcell
      simpa [RawTerm.spine] using ih _ _ _ h _ hf
    | bound hc | free hc | sort hc | const hc | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      have hcell := Layered.Check.view_node_cell hp he hnv hc
      cases hcell
  | _ =>
    cases Result.ok_injective h
    cases hr with
    | app hc _ _ =>
      have hcell := Layered.Check.view_node_cell hp he hnv hc
      first | (cases hcell; done) | (obtain ⟨_, _, _, _, _, _, hEq, _⟩ := hcell; cases hEq) | (obtain ⟨_, hEq⟩ := hcell; cases hEq)
    | bound hc => exact .bound hc
    | free hc => exact .free hc
    | sort hc => exact .sort hc
    | const hc => exact .const hc
    | lam hc ha hb => exact .lam hc ha hb
    | pi hc ha hb => exact .pi hc ha hb
    | letE hc ha hb hd => exact .letE hc ha hb hd
    | proj hc hs => exact .proj hc hs
    | natLit hc => exact .natLit hc
    | strLit hc => exact .strLit hc


/-- Pending projections, innermost first. Each saved handle names the whole enclosing
application, so its trailing arguments can be recovered after the receiver changes. -/
private inductive ProjectionParents (nodes : Nat → Option expr_ast.Node) (root : RawTerm) :
    List U32 → RawTerm → Prop
  | nil : ProjectionParents nodes root [] root
  | push {stack parent x o i u} : ProjectionParents nodes root stack x →
      RawTermDenotes nodes parent x → (RawTerm.spine x).1 = .proj o i u →
      ProjectionParents nodes root (parent :: stack) u

private theorem ProjectionParents.mono {a b : scope_backend.Storage} {root x : RawTerm} {stack : List U32}
    (h : ProjectionParents (termCell a) root stack x) (hx : TermArenasExtend a b) :
    ProjectionParents (termCell b) root stack x := by
  induction h with
  | nil => exact .nil
  | push _ hr hp ih => exact .push ih (hr.mono hx.cells) hp

private theorem view_proj_denotes {sc : scope_backend.Storage} {f o i e : U32} {x : RawTerm}
    (hp : ArenaWF sc.packed) (he : ArenaWF sc.extra)
    (hr : RawTermDenotes (termCell sc) f x)
    (hv : scope_backend.Storage.view_node sc f = .ok (.Proj o i e)) :
    ∃ u, x = .proj o i u ∧ RawTermDenotes (termCell sc) e u := by
  obtain ⟨n, hc⟩ : ∃ n, termCell sc f.val = some n := by
    cases hr <;> exact ⟨_, ‹_›⟩
  have hn : n = .Proj o i e := view_node_cell hp he hv hc
  subst n
  exact raw_inv hc hr

/-- Rebuild a projection in the extended store, applying its original arguments in order. -/
private theorem rebuild_projection {t t₁ t₂ : term.Terms} {o i head next out : U32}
    {args : Slice U32} {xs : List RawTerm} {v : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hinst : InstOK t)
    (hnext : RawTermDenotes (termCell t.scope) next v)
    (hargs : List.Forall₂ (RawTermDenotes (termCell t.scope)) args.val xs)
    (hn : term.Terms.node t (.Proj o i next) = ok (head, t₁))
    (ha : term.Terms.apps t₁ head args = ok (out, t₂)) :
    TermArenasExtend t.scope t₂.scope ∧ t₂.u = t.u ∧ StoreOK t₂.u.levels t₂.scope ∧ InstOK t₂ ∧
      RawTermDenotes (termCell t₂.scope) out (xs.foldl .app (.proj o i v)) := by
  obtain ⟨hok₁, hx₁, hu₁, hf⟩ := terms_node_store_ok hok hn
  have hproj : RawTermDenotes (termCell t₁.scope) head (.proj o i v) :=
    found_raw hf ⟨v, rfl, hnext.mono hx₁.cells⟩
  obtain ⟨hok₂, hx₂, hu₂, hr⟩ :=
    apps_store_ok hok₁ hproj (hargs.imp (fun _ _ h => h.mono hx₁.cells)) ha
  have hi := hinst.scope_grow (terms_node_scope hn) hx₁
  exact ⟨hx₁.trans hx₂, hu₂.trans hu₁, hok₂, hi.scope_grow (apps_scope ha) hx₂, hr⟩

/-- The writes made while popping the saved applications. The defensive early
return has no contractum and makes no further writes. -/
inductive ProjectionRebuild : term.Terms → List U32 → U32 → Option U32 → term.Terms → Prop
  | done {t next} : ProjectionRebuild t [] next (some next) t
  | stop {t parent stack next} : ProjectionRebuild t (parent :: stack) next none t
  | step {t t₁ t₂ t' : term.Terms} {parent stack next f args o i e head xs out result} :
      term.Terms.spine t parent = ok (f, args) →
      scope_backend.Storage.view_node t.scope f = ok (.Proj o i e) →
      term.Terms.node t (.Proj o i next) = ok (head, t₁) →
      small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok xs →
      term.Terms.apps t₁ head xs = ok (out, t₂) →
      ProjectionRebuild t₂ stack out result t' →
      ProjectionRebuild t (parent :: stack) next result t'

private theorem ProjectionRebuild.sound {t t' : term.Terms} {stack : List U32} {next : U32}
    {result : Option U32} {rows : U32 → Option env.Decl} {root x y : RawTerm}
    (run : ProjectionRebuild t stack next result t')
    (hok : StoreOK t.u.levels t.scope) (hi : InstOK t)
    (parents : ProjectionParents (termCell t.scope) root stack x)
    (read : RawTermDenotes (termCell t.scope) next y)
    (step : ExposeStep (termCell t.scope) (arenaCell t.u.levels) rows x y) :
    TermArenasExtend t.scope t'.scope ∧ t'.u = t.u ∧ StoreOK t'.u.levels t'.scope ∧ InstOK t' ∧
    ∀ j, result = some j → ∃ z, RawTermDenotes (termCell t'.scope) j z ∧
      ExposeStep (termCell t'.scope) (arenaCell t'.u.levels) rows root z := by
  induction run generalizing x y with
  | done =>
    cases parents
    exact ⟨.refl _, rfl, hok, hi, fun _ eq => by cases eq; exact ⟨_, read, step⟩⟩
  | stop => exact ⟨.refl _, rfl, hok, hi, fun _ eq => by cases eq⟩
  | @step t t₁ t₂ t' parent stack next f args o i e head xs out result spine view node deref apps _ ih =>
    cases parents with
    | push rest par hp =>
      obtain ⟨okArgs, hf, ha⟩ :=
        terms_spine_spec hok.terms.store.packed hok.terms.store.extra par spine
      obtain ⟨_, hp', _⟩ :=
        view_proj_denotes hok.terms.store.packed hok.terms.store.extra hf view
      rw [hp] at hp'
      cases hp'
      obtain ⟨grow, hu, hok₂, hi₂, read₂⟩ :=
        rebuild_projection hok hi read (by rw [args_deref okArgs deref]; exact ha) node apps
      have levels : ArenaExtends t.u.levels t₂.u.levels := by rw [hu]; exact .refl _
      obtain ⟨grow', hu', tail⟩ := ih hok₂ hi₂ (rest.mono grow) read₂
        (.receiver hp (step.mono grow levels))
      exact ⟨grow.trans grow', hu'.trans hu, tail⟩

private def rebuilt : (check.Checker × U32) ⊕ check.Checker → Option U32 × check.Checker
  | .inl (ck, next) => (some next, ck)
  | .inr ck => (none, ck)

private theorem rebuild_loop_trace :
    ∀ outer ck next out, inductive.expose_step_loop0_loop0 outer ck next = ok out →
      (rebuilt out).2 = { ck with en := { ck.en with t := (rebuilt out).2.en.t } } ∧
      ProjectionRebuild ck.en.t outer.val.reverse next (rebuilt out).1 (rebuilt out).2.en.t := by
  partial_induct inductive.expose_step_loop0_loop0
  intro loop ih outer ck next out run
  obtain ⟨⟨op, tail⟩, pop, run⟩ := bind_eq_ok run
  rcases vec_pop_spec pop with ⟨rfl, empty⟩ | ⟨parent, rfl, pushed⟩
  · cases Result.ok_injective run
    rw [empty, List.reverse_nil]
    exact ⟨rfl, .done⟩
  rw [pushed, List.reverse_append]
  obtain ⟨⟨f, args⟩, sp, run⟩ := bind_eq_ok run
  simp only [Aeneas.Std.uncurry_apply_pair, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨nv, view, run⟩ := bind_eq_ok run
  cases nv with
  | Proj o i e =>
    obtain ⟨⟨proj, t⟩, node, run⟩ := bind_eq_ok run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    obtain ⟨xs, deref, run⟩ := bind_eq_ok run
    obtain ⟨⟨j, t'⟩, apps, run⟩ := bind_eq_ok run
    obtain ⟨same, rest⟩ := ih _ _ _ _ run
    exact ⟨same, .step sp view node deref apps rest⟩
  | _ => cases Result.ok_injective run; exact ⟨rfl, .stop⟩

/-- A descent saves the enclosing application, a contraction rebuilds the
saved spine. Read-only tests on unsuccessful paths need no shape evidence. -/
inductive ExposureRun : check.Checker → U32 → List U32 → Option U32 → check.Checker → Prop
  | stop {ck e stack mid} :
      inductive.expose_head ck e = ok (none, mid) → ExposureRun ck e stack none mid
  | head {ck e stack mid next result t} :
      inductive.expose_head ck e = ok (some next, mid) →
      ProjectionRebuild mid.en.t stack next result t →
      ExposureRun ck e stack result { mid with en := { mid.en with t } }
  | select {ck e stack mid f n o i receiver field g args xs next t result t'} :
      inductive.expose_head ck e = ok (none, mid) →
      term.Terms.head_arity mid.en.t e = ok (f, n) →
      scope_backend.Storage.view_node mid.en.t.scope f = ok (.Proj o i receiver) →
      inductive.projected_field mid.en.t mid.en.env o i receiver = ok (some field) →
      term.Terms.spine mid.en.t e = ok (g, args) →
      small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok xs →
      term.Terms.apps mid.en.t field xs = ok (next, t) →
      ProjectionRebuild t stack next result t' →
      ExposureRun ck e stack result { mid with en := { mid.en with t := t' } }
  | descend {ck e stack mid f n o i receiver result ck'} :
      inductive.expose_head ck e = ok (none, mid) →
      term.Terms.head_arity mid.en.t e = ok (f, n) →
      scope_backend.Storage.view_node mid.en.t.scope f = ok (.Proj o i receiver) →
      ExposureRun mid receiver (e :: stack) result ck' →
      ExposureRun ck e stack result ck'

private theorem exposure_push {v v' : alloc.vec.Vec U32} {e : U32}
    (h : alloc.vec.Vec.push v e = ok v') : v'.val.reverse = e :: v.val.reverse := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem exposure_loop_trace :
    ∀ ck e outer ev ctx out, inductive.expose_step_loop0 ck e outer ev ctx = ok out →
      ExposureRun ck e outer.val.reverse out.1 out.2 := by
  partial_induct inductive.expose_step_loop0
  intro loop ih ck e outer ev ctx out run
  obtain ⟨⟨o, mid⟩, head, run⟩ := bind_eq_ok run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  obtain ⟨branch, choice, run⟩ := bind_eq_ok run
  have finish (c : check.Checker) (next : U32) (pick : Sum.inl (c, next) = branch) :
      out.2 = { c with en := { c.en with t := out.2.en.t } } ∧
      ProjectionRebuild c.en.t outer.val.reverse next out.1 out.2.en.t := by
    subst branch
    obtain ⟨result, rebuild, run⟩ := bind_eq_ok run
    have trace := rebuild_loop_trace _ _ _ _ rebuild
    cases result with
    | inl pair =>
      cases pair
      cases Result.ok_injective run
      exact trace
    | inr _ =>
      cases Result.ok_injective run
      exact trace
  cases o with
  | some next =>
    obtain ⟨shape, trace⟩ := finish mid next (Result.ok_injective choice)
    rw [shape]
    exact .head head trace
  | none =>
    obtain ⟨⟨f, n⟩, arity, choice⟩ := bind_eq_ok choice
    simp only [Aeneas.Std.uncurry_apply_pair, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at choice
    obtain ⟨nv, view, choice⟩ := bind_eq_ok choice
    cases nv with
    | Proj owner index receiver =>
      obtain ⟨field, sel, choice⟩ := bind_eq_ok choice
      cases field with
      | none =>
        obtain ⟨more, push, choice⟩ := bind_eq_ok choice
        cases Result.ok_injective choice
        have rest := ih mid receiver more ev ctx out run
        rw [exposure_push push] at rest
        exact .descend head arity view rest
      | some field =>
        obtain ⟨⟨g, args⟩, sp, choice⟩ := bind_eq_ok choice
        simp only [Aeneas.Std.uncurry_apply_pair] at choice
        obtain ⟨xs, deref, choice⟩ := bind_eq_ok choice
        obtain ⟨⟨next, t⟩, apps, choice⟩ := bind_eq_ok choice
        obtain ⟨shape, trace⟩ :=
          finish { mid with en := { mid.en with t } } next (Result.ok_injective choice)
        rw [shape]
        exact .select (mid := mid) head arity view sel sp deref apps trace
    | _ =>
      cases Result.ok_injective choice
      cases Result.ok_injective run
      exact .stop head

theorem exposure_trace {ck ck' : check.Checker} {e : U32} {result : Option U32}
    (h : inductive.expose_step ck e = ok (result, ck')) : ExposureRun ck e [] result ck' :=
  exposure_loop_trace ck e (alloc.vec.Vec.new U32) ck.en.env ck.en.context _ h

private theorem selected_index {args : small_args.Arguments} {xs : List RawTerm}
    {s₁ s₂ s₃ : Slice U32} {params fields : Usize} {index field : U32}
    {sc : scope_backend.Storage}
    (ha : ArgsOK args) (read : List.Forall₂ (RawTermDenotes (termCell sc)) (argsVal args) xs)
    (hi : ¬ UScalar.cast .Usize index ≥ fields)
    (h₁ : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok s₁)
    (hp : ¬ params > Slice.len s₁)
    (h₂ : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok s₂)
    (hf : ¬ (Usize.wrapping_sub (Slice.len s₂) params != fields) = true)
    (h₃ : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = ok s₃)
    (atField : Slice.index_usize s₃ (Usize.wrapping_add params (UScalar.cast .Usize index)) = ok field) :
    xs.length = params.val + fields.val ∧ index.val < fields.val ∧
    ∃ v, RawTermDenotes (termCell sc) field v ∧ xs[params.val + index.val]? = some v := by
  have inside : (UScalar.cast .Usize index).val < fields.val := Nat.lt_of_not_ge hi
  have fits : params.val ≤ (Slice.len s₂).val := by
    have le : params.val ≤ (Slice.len s₁).val := Nat.le_of_not_gt hp
    cases Result.ok_injective (h₁.symm.trans h₂)
    exact le
  have eq : Usize.wrapping_sub (Slice.len s₂) params = fields := by simpa only [bne_iff_ne, not_not] using hf
  have count : fields.val = (Slice.len s₂).val - params.val := by
    rw [← eq]
    change ((Slice.len s₂).bv - params.bv).toNat = _
    rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using fits)]
    rfl
  have sat : xs.length = params.val + fields.val := by
    rw [← read.length_eq, ← args_deref ha h₂]
    change (Slice.len s₂).val = _
    omega
  have bound : params.val + (UScalar.cast .Usize index).val ≤ Usize.max := by
    have hlen : (Slice.len s₂).val ≤ Usize.max := by scalar_tac
    omega
  have get := slice_index_usize_eq atField
  rw [args_deref ha h₃, Leap.Refinement.Models.usize_wrapping_add_val _ _ bound, cast_usize_val] at get
  obtain ⟨v, atV, den⟩ := List.Forall₂.getElem?_left read get
  exact ⟨sat, by rwa [cast_usize_val] at inside, v, den, atV⟩

private theorem selected_continue {p : Prop} [Decidable p] {x : U32}
    {r : Result (Option U32)} (run : (if p then ok none else r) = ok (some x)) :
    ¬p ∧ r = ok (some x) := by
  split at run
  · cases Result.ok_injective run
  exact ⟨‹¬p›, run⟩

/- Selection only needs the constructor facts from the successful path.
The owner's extra eligibility checks can further restrict that path. -/
start_proof projected_field_ok {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {owner index receiver field : U32} {x : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (table : EnvRows ev rows)
    (read : RawTermDenotes (termCell t.scope) receiver x)
    (run : inductive.projected_field t ev owner index receiver = ok (some field)) :
    ∃ y, RawTermDenotes (termCell t.scope) field y ∧ SelectedField rows owner index x y := by
  unfold inductive.projected_field at run
  obtain ⟨⟨f, args⟩, sp, run⟩ := bind_eq_ok run
  simp only [Aeneas.Std.uncurry_apply_pair, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨nv, view, run⟩ := bind_eq_ok run
  cases nv <;> try cases Result.ok_injective run
  rename_i n empty
  obtain ⟨ha, hf, hargs⟩ :=
    terms_spine_spec hok.terms.store.packed hok.terms.store.extra read sp
  obtain ⟨nd, cell⟩ := rawTermDenotes_cell hf
  obtain ⟨_, _, us, _, _, _, rfl, _⟩ :=
    view_node_cell hok.terms.store.packed hok.terms.store.extra view cell
  have map := table.map n
  unfold lookupDeclInMap at map
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, map, lift] at run
  cases row : rows n
  · rw [row] at run; cases Result.ok_injective run
  rename_i d
  rw [row] at run
  dsimp only at run
  generalize kind : d.kind = k at run
  cases k <;> try cases Result.ok_injective run
  rename_i ind np nf
  dsimp only at run
  clear * - ha hf hargs cell row kind run

resume_proof projected_field_ok := by
  obtain ⟨safe, run⟩ := selected_continue run
  obtain ⟨total, run⟩ := selected_continue run
  obtain ⟨same, run⟩ := selected_continue run
  have eq : ind = owner := by simpa only [bne_iff_ne, not_not] using same
  obtain ⟨hi, run⟩ := selected_continue run
  obtain ⟨s₁, h₁, run⟩ := bind_eq_ok run
  obtain ⟨hp, run⟩ := selected_continue run
  obtain ⟨s₂, h₂, run⟩ := bind_eq_ok run
  obtain ⟨hcount, run⟩ := selected_continue run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := selected_continue run
  obtain ⟨decl, _, run⟩ := bind_eq_ok run
  cases decl
  · cases Result.ok_injective run
  dsimp only at run
  split at run <;> try cases Result.ok_injective run
  clear * - ha hf hargs cell row kind eq safe total hi h₁ hp h₂ hcount run

finish_proof projected_field_ok := by
  iterate 6 obtain ⟨_, run⟩ := selected_continue run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := selected_continue run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · obtain ⟨_, h₃, run⟩ := bind_eq_ok run
    obtain ⟨_, get, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    obtain ⟨len, bound, v, den, hit⟩ := selected_index ha hargs hi h₁ hp h₂ hcount h₃ get
    exact ⟨v, den, n, UniverseArgs.toList us, d, np, nf, raw_inv cell hf, row, eq ▸ kind,
      Bool.eq_false_iff.mpr safe, Bool.eq_false_iff.mpr total, len, bound, hit⟩
  · cases Result.ok_injective run

theorem projected_field_denotes {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {owner index receiver field : U32} {x : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (table : EnvRows ev rows)
    (read : RawTermDenotes (termCell t.scope) receiver x)
    (run : inductive.projected_field t ev owner index receiver = ok (some field)) :
    ∃ y, RawTermDenotes (termCell t.scope) field y := by
  obtain ⟨y, den, _⟩ := projected_field_ok hok table read run
  exact ⟨y, den⟩

private theorem exposure_read_receiver {t : term.Terms} {e f o i r : U32}
    {n : Usize} {x : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (read : RawTermDenotes (termCell t.scope) e x)
    (arity : term.Terms.head_arity t e = ok (f, n))
    (view : scope_backend.Storage.view_node t.scope f = ok (.Proj o i r)) :
    ∃ u, (RawTerm.spine x).1 = .proj o i u ∧ RawTermDenotes (termCell t.scope) r u := by
  have hp := hok.terms.store.packed
  have he := hok.terms.store.extra
  exact view_proj_denotes hp he (head_arity_loop_spine hp he e 0#usize (f, n) arity x read) view

private theorem ExposureRun.sound {ck ck' : check.Checker} {e : U32} {stack : List U32}
    {o : Option U32} {root x : RawTerm} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (run : ExposureRun ck e stack o ck')
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hi : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (parents : ProjectionParents (termCell ck.en.t.scope) root stack x)
    (read : RawTermDenotes (termCell ck.en.t.scope) e x) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ j, o = some j → ∃ z, RawTermDenotes (termCell ck'.en.t.scope) j z ∧
        ExposeStep (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows root z := by
  induction run generalizing x with
  | stop head =>
    obtain ⟨shape, hx, hl, ok₁, wf₁, inst₁, _⟩ := expose_head_ok hok hw hi hE read head
    exact ⟨shape, hx, hl, ok₁, wf₁, inst₁, fun _ eq => by cases eq⟩
  | @head ck e stack mid next result t head rebuild =>
    obtain ⟨shape, hx, hl, ok₁, wf₁, inst₁, contract⟩ := expose_head_ok hok hw hi hE read head
    obtain ⟨y, ry, step⟩ := contract next rfl
    obtain ⟨grow, hu, ok₂, inst₂, out⟩ :=
      rebuild.sound ok₁ inst₁ (parents.mono hx) ry (ExposeStep.head step)
    exact ⟨by rw [shape], hx.trans grow, by change ArenaExtends _ t.u.levels; rw [hu]; exact hl,
      ok₂, by change LevelArenaWF t.u.levels; rw [hu]; exact wf₁, inst₂, out⟩
  | @descend ck e stack mid f n o i receiver result ck' head arity view _ ih =>
    obtain ⟨shape, hx, hl, ok₁, wf₁, inst₁, _⟩ := expose_head_ok hok hw hi hE read head
    have read₁ := read.mono hx.cells
    obtain ⟨u, hp, ru⟩ := exposure_read_receiver ok₁ read₁ arity view
    have env₁ : EnvOK mid.en.t mid.en.env ctx rows := by
      rw [show mid.en.env = ck.en.env by rw [shape]]
      exact hE.grow hx hw.mem wf₁.mem hl
    obtain ⟨shape', grow, levels, tail⟩ :=
      ih ok₁ wf₁ inst₁ env₁ (.push (parents.mono hx) read₁ hp) ru
    exact ⟨by rw [shape] at shape'; exact shape', hx.trans grow, hl.trans levels, tail⟩
  | @select ck e stack mid f n o i receiver field g args xs next t result t' head arity view sel sp deref apps rebuild =>
    obtain ⟨shape, hx, hl, ok₁, wf₁, inst₁, _⟩ := expose_head_ok hok hw hi hE read head
    have read₁ := read.mono hx.cells
    obtain ⟨u, hp, ru⟩ := exposure_read_receiver ok₁ read₁ arity view
    have table : EnvRows mid.en.env rows := by rw [show mid.en.env = ck.en.env by rw [shape]]; exact hE.table
    obtain ⟨v, rv, selected⟩ := projected_field_ok ok₁ table ru sel
    obtain ⟨ha, _, hr⟩ :=
      terms_spine_spec ok₁.terms.store.packed ok₁.terms.store.extra read₁ sp
    rw [← args_deref ha deref] at hr
    obtain ⟨ok₂, hx₂, hu₂, ry⟩ := apps_store_ok ok₁ rv hr apps
    have inst₂ := inst₁.scope_grow (apps_scope apps) hx₂
    obtain ⟨grow, hu, ok₃, inst₃, out⟩ :=
      rebuild.sound ok₂ inst₂ (parents.mono (hx.trans hx₂)) ry
        (ExposeStep.select (rows := rows) hp selected)
    exact ⟨by rw [shape], hx.trans (hx₂.trans grow),
      by change ArenaExtends _ t'.u.levels; rw [hu, hu₂]; exact hl, ok₃,
      by change LevelArenaWF t'.u.levels; rw [hu, hu₂]; exact wf₁, inst₃, out⟩

theorem expose_step_ok {ck ck' : check.Checker} {e : U32} {o : Option U32} {raw : RawTerm}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.expose_step ck e = Result.ok (o, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeStep (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' :=
  (exposure_trace h).sound hok hw hinst hE .nil hr

end Layered.Check
