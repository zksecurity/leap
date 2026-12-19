import Layered.Session.Alloc
import Layered.Check.Instantiate

/-!
# The level map stays unpacked

Only interning writes the level map, and interning never packs its base (`level_store_intern_flat`). Every construction that writes levels (substitution, `instantiate_levels`, level interning in a checker) therefore keeps the map's base unpacked, and so do writes to the expression scope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem make_max_flat {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {o : Option U32}
    (h : verified_level_store.make_max a m x y = Result.ok (o, a', m')) : m'.base.flat = m.base.flat := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  exact level_store_intern_flat h

theorem make_imax_flat {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {o : Option U32}
    (h : verified_level_store.make_imax a m x y = Result.ok (o, a', m')) : m'.base.flat = m.base.flat := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  split at h
  · cases Result.ok_injective h; rfl
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · exact make_max_flat h
  · exact level_store_intern_flat h

theorem substitute_flat (params args : Slice U32) :
    ∀ (source : verified_arena.Arena level_ast.Univ) (hints : verified_interner.Interner level_ast.Univ U32)
      (index : U32) out, verified_level_subst.substitute source hints index params args = Result.ok out →
      out.2.2.base.flat = hints.base.flat := by
  partial_induct verified_level_subst.substitute
  intro loop ih source hints index out h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨node, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hS : ∀ t, s = Sum.inr t → t.2.2.base.flat = hints.base.flat := by
    intro t ht
    subst ht
    cases node with
    | Zero => cases Result.ok_injective hs; rfl
    | Param nm =>
      simp only at hs
      obtain ⟨res, -, hs⟩ := bind_eq_ok hs
      cases res <;> (cases Result.ok_injective hs; rfl)
    | Succ c =>
      simp only at hs
      obtain ⟨⟨o, s1, h1⟩, hsub, hs⟩ := bind_eq_ok hs
      cases o with
      | none => cases Result.ok_injective hs; exact ih _ _ _ _ hsub
      | some a =>
        obtain ⟨⟨res, s2, h2⟩, hint, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact (level_store_intern_flat hint).trans (ih _ _ _ _ hsub)
    | Max l r => cases Result.ok_injective hs
    | IMax l r => cases Result.ok_injective hs
  cases s with
  | inr t =>
    cases Result.ok_injective h
    exact hS _ rfl
  | inl t =>
    obtain ⟨node1, left, right⟩ := t
    simp only at h
    obtain ⟨⟨o, s1, h1⟩, hl, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h; exact ih _ _ _ _ hl
    | some a =>
      obtain ⟨⟨o1, s2, h2⟩, hr, h⟩ := bind_eq_ok h
      have e : h2.base.flat = hints.base.flat := (ih _ _ _ _ hr).trans (ih _ _ _ _ hl)
      cases o1 with
      | none => cases Result.ok_injective h; exact e
      | some b =>
        split at h
        · exact (make_max_flat h).trans e
        · exact (make_imax_flat h).trans e

theorem terms_subst_level_mapKeep {t t' : term.Terms} {l i : U32} {ps us : Slice U32}
    (h : term.Terms.subst_level t l ps us = Result.ok (i, t')) : MapKeep t t' := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨i0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.subst_level at hu
  dsimp only at hu
  split at hu
  · obtain ⟨⟨o, a, m⟩, hsub, hu⟩ := bind_eq_ok hu
    obtain ⟨i1, -, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    exact substitute_flat ps us _ _ _ _ hsub
  · obtain ⟨_, _, hu⟩ := bind_eq_ok hu
    simp at hu

theorem subst_levels_loop_mapKeep (ps us : Slice U32) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (out : alloc.vec.Vec U32) res,
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok res → MapKeep t res.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t out res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact .refl _
  | some l =>
    obtain ⟨⟨i, t1⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨out1, -, h⟩ := bind_eq_ok h
    exact (terms_subst_level_mapKeep hs).trans (ih _ _ _ _ h)

theorem subst_levels_mapKeep {t t' : term.Terms} {ls ps us : Slice U32}
    {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok (ua, t')) : MapKeep t t' := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, out1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨ua1, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact subst_levels_loop_mapKeep ps us _ _ _ _ hl

theorem instantiate_go_mapKeep (ps us : Slice U32) :
    ∀ (t : term.Terms) (e : U32) (cache : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global) out,
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out → MapKeep t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro loop ih t e cache out h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | some r => cases Result.ok_injective h; exact .refl _
    | none =>
      obtain ⟨s1, -, h⟩ := bind_eq_ok h
      obtain ⟨nv, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, hstep, h⟩ := bind_eq_ok h
      cases s2 with
      | inr q =>
        have hq : q.2.1 = t := by
          cases nv with
          | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
            unwind hstep
            all_goals cases Result.ok_injective hstep
          | _ => cases Result.ok_injective hstep; rfl
        cases Result.ok_injective h
        rw [hq]; exact .refl _
      | inl q =>
        obtain ⟨t2, cache1, nd⟩ := q
        have hmid : MapKeep t t2 := by
          cases nv with
          | «Sort» l =>
            obtain ⟨⟨i, t1⟩, hsl, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact terms_subst_level_mapKeep hsl
          | Const c empty =>
            obtain ⟨⟨t1, ls⟩, hsel, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            split at hsel
            · obtain ⟨ls1, -, hsel⟩ := bind_eq_ok hsel
              cases Result.ok_injective hsel
              exact .refl _
            · obtain ⟨s3, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨args, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨s4, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨⟨ls1, t3⟩, hsls, hsel⟩ := bind_eq_ok hsel
              cases Result.ok_injective hsel
              exact subst_levels_mapKeep hsls
          | App a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t3, c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact (ih _ _ _ _ h1).trans (ih _ _ _ _ h2)
          | Lam a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t3, c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact (ih _ _ _ _ h1).trans (ih _ _ _ _ h2)
          | Pi a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t3, c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact (ih _ _ _ _ h1).trans (ih _ _ _ _ h2)
          | Let a b1 c =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t3, c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i2, t4, c3⟩, h3, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact ((ih _ _ _ _ h1).trans (ih _ _ _ _ h2)).trans (ih _ _ _ _ h3)
          | Proj n i a =>
            obtain ⟨⟨i1, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact ih _ _ _ _ h1
          | _ => cases Result.ok_injective hstep
        obtain ⟨s3, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨_, c2⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hmid
        · obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, c2⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact hmid.trans (terms_node_mapKeep hnode)
  · cases Result.ok_injective h; exact .refl _

theorem instantiate_levels_mapKeep {t t' : term.Terms} {e r : U32} {ps us : Slice U32}
    (h : term.Terms.instantiate_levels t e ps us = Result.ok (r, t')) : MapKeep t t' := by
  unfold term.Terms.instantiate_levels at h
  unwind h
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact .refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       exact instantiate_go_mapKeep ps us _ _ _ _ ‹_›)

end Layered.Session
