import Layered.Check.InputShape
import LeapRefinement.Image.Install
import Layered.Check.EnvTransaction
import Layered.Check.Instantiate
import LeapRefinement.Terms.MapBacking

/-!
# The level map's base stays unpacked

Interning and removal write an interner's base map only through `Arc::get_mut`, and neither packs it: the base's `flat` field is kept by level interning and by a rewind of the term store (`MapKeep`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Check

namespace Layered.Session

theorem level_store_intern_flat {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) : m'.base.flat = m.base.flat := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.2 = m := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; rfl
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; rfl
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact interner_insert_flat hm1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      exact congrArg (fun x => x.base.flat) hp
  · cases Result.ok_injective h; rfl

theorem universes_level_flat {u u' : term.Universes} {n : level_ast.Univ} {r : U32}
    (h : term.Universes.level u n = Result.ok (r, u')) : u'.map.base.flat = u.map.base.flat := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, a', m'⟩, hint, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact level_store_intern_flat hint

theorem terms_succ_map_flat {t t' : term.Terms} {a r : U32}
    (h : term.Terms.succ t a = Result.ok (r, t')) : t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨⟨i, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact universes_level_flat hu

theorem level_rewind_loop_flat :
    ∀ (hints : verified_interner.Interner level_ast.Univ U32) (removed : alloc.vec.Vec level_ast.Univ)
      (out : verified_interner.Interner level_ast.Univ U32),
      verified_level_store.rewind_loop hints removed = Result.ok out → out.base.flat = hints.base.flat := by
  partial_induct verified_level_store.rewind_loop
  intro loop ih hints removed out h
  dsimp only at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨⟨o, removed1⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, hints1⟩, hr, h⟩ := bind_eq_ok h
    exact (ih _ _ _ h).trans (interner_remove_flat hr)

theorem terms_rewind_map_flat {t t' : term.Terms} {mark : term.TermsCheckpoint}
    (h : term.Terms.rewind t mark = Result.ok t') : t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.rewind at h
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hu1 : t1.u = t.u := by
    unfold term.Terms.rewind_nodes at ht1
    iterate 3 obtain ⟨_, -, ht1⟩ := bind_eq_ok ht1
    obtain ⟨⟨_, _⟩, -, ht1⟩ := bind_eq_ok ht1
    simp only [Aeneas.Std.uncurry_apply_pair] at ht1
    obtain ⟨_, -, ht1⟩ := bind_eq_ok ht1
    cases Result.ok_injective ht1; rfl
  unfold term.Universes.rewind at hu
  obtain ⟨⟨b, a, i⟩, hr, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  change i.base.flat = _
  rw [← hu1]
  unfold verified_level_store.rewind at hr
  obtain ⟨⟨o, s1⟩, -, hr⟩ := bind_eq_ok hr
  cases o with
  | none => cases Result.ok_injective hr; rfl
  | some removed =>
    obtain ⟨hints1, hl, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    exact level_rewind_loop_flat _ _ _ hl

/-- `t'` has the level map base of `t`'s packing. -/
def MapKeep (t t' : term.Terms) : Prop := t'.u.map.base.flat = t.u.map.base.flat

theorem MapKeep.refl (t : term.Terms) : MapKeep t t := rfl

theorem MapKeep.trans {a b c : term.Terms} (h₁ : MapKeep a b) (h₂ : MapKeep b c) : MapKeep a c :=
  Eq.trans h₂ h₁

theorem MapKeep.of_u {t t' : term.Terms} (h : t'.u = t.u) : MapKeep t t' := by
  unfold MapKeep; rw [h]

theorem MapKeep.of_scopeOnly {t t' : term.Terms} (h : ScopeOnly t t') : MapKeep t t' := by
  unfold MapKeep; rw [h]

theorem terms_level_mapKeep {t t' : term.Terms} {n : level_ast.Univ} {r : U32}
    (h : term.Terms.level t n = Result.ok (r, t')) : MapKeep t t' := by
  unfold term.Terms.level at h
  obtain ⟨⟨i, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact universes_level_flat hu

theorem terms_succ_mapKeep {t t' : term.Terms} {a r : U32}
    (h : term.Terms.succ t a = Result.ok (r, t')) : MapKeep t t' :=
  terms_succ_map_flat h

theorem terms_node_mapKeep {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = Result.ok (i, t')) : MapKeep t t' :=
  .of_scopeOnly (terms_node_scope h)

theorem LevelSteps.mapKeep {t t' : term.Terms} (h : LevelSteps t t') : MapKeep t t' := by
  induction h with
  | refl => exact .refl _
  | step _ hl ih => exact ih.trans (terms_level_mapKeep hl)

end Layered.Session
