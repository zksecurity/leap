import Layered.Check.Instantiate
import Layered.Check.CheckSoundness
import Layered.Check.NativeAuthorization
import Layered.Check.QuotientDeclare
import Layered.Nbe.WorldMono
import Layered.Nbe.Physical.OuterNbe

/-!
# `builtins::validate` Private Arena Framing and `Derives` Arena Restriction

When `parse::check_one` validates a declaration (including prelude reserved axioms such as
`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`), `builtins::validate` constructs
expected types into the worker's private `Terms` tail before `check::check_declaration` runs, and
`Terms::rewind` then restores `Terms` back to its checkpoint.

This module proves:
1. **`TermsPrivExt` & `builtins_validate_priv_ext`:** `builtins.validate` preserves `StoreOK`,
   `LevelArenaWF`, `InstOK`, and the `.base`/`.private` fields of `nodes`/`meta`/`levels`, and
   only monotonically extends `nodes` and `levels` (`ArenaExtends`).
2. **`staticWorld_extends_of_priv_ext`:** the resulting `staticWorld` extends the base
   `staticWorld` (`WorldExtends`), allowing `StoreInv.mono_world` across `builtins.validate`.
3. **`derives_restrict_arenas`:** any `Derives` derivation in `staticWorld t₁ ev ctx kn` whose
   input handles lie in `t₀` restricts back to `staticWorld t₀ ev ctx kn` with no change to
   judgments or values, because `Derives` never allocates nodes or levels and `EnvOK` keeps all
   declaration terms/levels inside `t₀`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. `TermsPrivExt` and Primitive Preservation -/

/-- `t₁` privately extends `t₀`: preserves `StoreOK`, `LevelArenaWF`, `InstOK`, the `.base` and
`.private` fields of `nodes`/`meta`/`levels`, and monotonically extends `nodes` and `levels`. -/
def TermsPrivExt (t₀ t₁ : term.Terms) : Prop :=
  StoreOK t₁.u.levels t₁.scope ∧
  LevelArenaWF t₁.u.levels ∧
  InstOK t₁ ∧
  t₁.scope.nodes.base = t₀.scope.nodes.base ∧
  t₁.scope.«meta».base = t₀.scope.«meta».base ∧
  t₁.u.levels.base = t₀.u.levels.base ∧
  t₁.scope.nodes.private = t₀.scope.nodes.private ∧
  t₁.scope.«meta».private = t₀.scope.«meta».private ∧
  t₁.u.levels.private = t₀.u.levels.private ∧
  ArenaExtends t₀.scope.nodes t₁.scope.nodes ∧
  ArenaExtends t₀.u.levels t₁.u.levels

theorem TermsPrivExt.of_base {t : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    TermsPrivExt t t :=
  ⟨hok, hlw, hinst, rfl, rfl, rfl, rfl, rfl, rfl, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem TermsPrivExt.nodesExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.scope.nodes t₁.scope.nodes :=
  h.2.2.2.2.2.2.2.2.2.1

theorem TermsPrivExt.levelsExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.u.levels t₁.u.levels :=
  h.2.2.2.2.2.2.2.2.2.2

theorem TermsPrivExt.trans {t₀ t₁ t₂ : term.Terms}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ t₂) : TermsPrivExt t₀ t₂ :=
  ⟨h2.1, h2.2.1, h2.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
    h1.nodesExt.trans h2.nodesExt,
    h1.levelsExt.trans h2.levelsExt⟩

private theorem arena_push_base_priv {α : Type} {a a' : verified_arena.Arena α} {v : α}
    (h : verified_arena.Arena.push a v = Result.ok a') :
    a'.base = a.base ∧ a'.private = a.private := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem rawTermDenotes_lt {A : verified_arena.Arena expr_ast.Node} (hw : InMemoryArenaWF A)
    {e : U32} {r : RawTerm} (h : RawTermDenotes (arenaCell A) e r) : e.val < arenaLen A := by
  cases h <;> exact arenaCell_some_lt hw ‹_›

private theorem level_intern_base_priv {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    a'.base = a.base ∧ a'.private = a.private := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a := by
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
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_base_priv ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl⟩

theorem terms_level_priv_ext {t₀ t₁ t₂ : term.Terms} {n : level_ast.Univ} {r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.level t₁ n = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  obtain ⟨ht2, hok2, hlw2, hinst2, hxL, _⟩ := terms_level_ok hExt.1 hExt.2.1 hExt.2.2.1 h
  have hbp : t₂.u.levels.base = t₁.u.levels.base ∧ t₂.u.levels.private = t₁.u.levels.private := by
    unfold term.Terms.level at h
    obtain ⟨⟨i, u1⟩, hu, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold term.Universes.level at hu
    obtain ⟨⟨o, a, m⟩, hi, hu⟩ := bind_eq_ok hu
    obtain ⟨_, _, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    exact level_intern_base_priv hi
  have hsc : t₂.scope = t₁.scope := by rw [ht2]
  exact hExt.trans ⟨hok2, hlw2, hinst2, by rw [hsc], by rw [hsc], hbp.1,
    by rw [hsc], by rw [hsc], hbp.2, by rw [hsc]; exact ArenaExtends.refl _, hxL⟩

theorem terms_succ_priv_ext {t₀ t₁ t₂ : term.Terms} {a r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.succ t₁ a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  unfold term.Terms.succ term.Universes.succ at h
  exact terms_level_priv_ext hExt h

private theorem storage_free_variable_base_priv {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o0, _, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
    intro p hp
    cases o0 with
    | none => rw [hp] at hs0; cases Result.ok_injective hs0
    | some idx =>
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨o1, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      cases s1 with
      | inl _ => rw [hp] at hs0; cases Result.ok_injective hs0
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs0).trans hp)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some nd =>
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr p2 =>
            have hp2 : p2 = p1 := Sum.inr.inj (Result.ok_injective hs1)
            subst hp2
            cases nd with
            | Free found =>
              by_cases hfv : found = var
              · simp only [hfv, ↓reduceIte] at hs2
                cases Sum.inr.inj (Result.ok_injective hs2); rfl
              · simp only [hfv, ↓reduceIte] at hs2
                cases Result.ok_injective hs2
            | _ => cases Result.ok_injective hs2
  cases s0 with
  | inl _ =>
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some val =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have h1 := arena_push_base_priv ha
        have h2 := arena_push_base_priv ha1
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  | inr p =>
    have hp := hs0Eq p rfl
    cases Result.ok_injective h
    dsimp only at hp
    rw [hp]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem storage_node_base_priv {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.node at h
  cases nd with
  | Free var => exact storage_free_variable_base_priv h
  | _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
      have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
        intro p hp
        split at hs0
        · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨o0, _, hs0⟩ := bind_eq_ok hs0
          cases o0 with
          | none => rw [hp] at hs0; cases Result.ok_injective hs0
          | some _ => rw [hp] at hs0; cases Sum.inr.inj (Result.ok_injective hs0); rfl
        · rw [hp] at hs0; cases Result.ok_injective hs0
      cases s0 with
      | inl _ =>
        obtain ⟨o1, _, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
        | some val =>
          obtain ⟨o2, _, h⟩ := bind_eq_ok h
          cases o2 with
          | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
          | some val1 =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            have h1 := arena_push_base_priv ha
            have h2 := arena_push_base_priv ha1
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
            · cases Result.ok_injective h
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      | inr p =>
        have hp := hs0Eq p rfl
        cases Result.ok_injective h
        dsimp only at hp
        rw [hp]; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem terms_node_base_priv {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = Result.ok (i, t')) :
    t'.scope.nodes.base = t.scope.nodes.base ∧ t'.scope.«meta».base = t.scope.«meta».base ∧
    t'.scope.nodes.private = t.scope.nodes.private ∧ t'.scope.«meta».private = t.scope.«meta».private := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.construct at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  obtain ⟨b, _, hc⟩ := bind_eq_ok hc
  split at hc
  · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    exact storage_node_base_priv hc
  · cases Result.ok_injective hc; exact ⟨rfl, rfl, rfl, rfl⟩

theorem terms_node_priv_ext {t₀ t₁ t₂ : term.Terms} {nd : expr_ast.Node} {r : RawTerm} {i : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.node t₁ nd = Result.ok (i, t₂))
    (hr : RawOfNode (arenaCell t₁.scope.nodes) nd r) :
    TermsPrivExt t₀ t₂ ∧ i.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := terms_node_store_ok hExt.1 hr h
  have hsc := terms_node_scope h
  have hbp := terms_node_base_priv h
  refine ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF hraw⟩

theorem terms_app_priv_ext {t₀ t₁ t₂ : term.Terms} {f a r : U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes) (ha : a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.app t₁ f a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.app at h
  obtain ⟨rf, hrf⟩ := hExt.1.terms.decodes f hf
  obtain ⟨ra, hra⟩ := hExt.1.terms.decodes a ha
  exact terms_node_priv_ext hExt h (r := .app rf ra) ⟨rf, ra, rfl, hrf, hra⟩

theorem terms_apps_loop_priv_ext (t₀ : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (t₁ : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t₁ f = Result.ok res →
      TermsPrivExt t₀ t₁ → f.val < arenaLen t₁.scope.nodes →
      (∀ a ∈ iter.slice.val.drop iter.i, a.val < arenaLen t₁.scope.nodes) →
      TermsPrivExt t₀ res.2 ∧ res.1.val < arenaLen res.2.scope.nodes := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t₁ f res h hExt hf hargs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨f1, t2⟩, happ, hloop⟩ := bind_eq_ok h
    have ha0 : (iter.slice.val[iter.i]'hlt').val < arenaLen t₁.scope.nodes :=
      hargs _ (by rw [hdrop]; exact .head _)
    obtain ⟨hExt2, hf1⟩ := terms_app_priv_ext (t₀ := t₁) (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hf ha0 happ
    have hle : arenaLen t₁.scope.nodes ≤ arenaLen t2.scope.nodes :=
      arenaLen_le_of_extends hExt.1.terms.nodesWF hExt2.1.terms.nodesWF hExt2.nodesExt
    exact ih { iter with i := iter.i + 1 } t2 f1 res hloop (hExt.trans hExt2) hf1
      (fun a ha => Nat.lt_of_lt_of_le (hargs a (by rw [hdrop]; exact .tail _ ha)) hle)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨hExt, hf⟩

theorem terms_apps_priv_ext {t₀ t₁ t₂ : term.Terms} {f r : U32} {args : Slice U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes)
    (hargs : ∀ a ∈ args.val, a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.apps t₁ f args = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact terms_apps_loop_priv_ext t₀ _ t₁ f (r, t₂) h hExt hf (by simpa using hargs)

theorem terms_constant_priv_ext {t₀ t₁ t₂ : term.Terms} {n r : U32} {us : Slice U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.constant t₁ n us = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.constant at h
  obtain ⟨ua, _, h⟩ := bind_eq_ok h
  exact terms_node_priv_ext hExt h (r := .const n (UniverseArgs.toList ua)) rfl

private theorem abstract_range_go_base_priv (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      out.2.1.scope.nodes.base = t.scope.nodes.base ∧
      out.2.1.scope.«meta».base = t.scope.«meta».base ∧
      out.2.1.scope.nodes.private = t.scope.nodes.private ∧
      out.2.1.scope.«meta».private = t.scope.«meta».private := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨n, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      cases n with
      | Free i2 =>
        dsimp only at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact terms_node_base_priv hnode
        · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      | App a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Lam a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Pi a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Let a v b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3, c3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := ih _ _ _ _ _ h3
        have b4 := terms_node_base_priv hnode
        exact ⟨b4.1.trans (b3.1.trans (b2.1.trans b1.1)),
          b4.2.1.trans (b3.2.1.trans (b2.2.1.trans b1.2.1)),
          b4.2.2.1.trans (b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1)),
          b4.2.2.2.trans (b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2))⟩
      | Proj _ _ a =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := terms_node_base_priv hnode
        exact ⟨b2.1.trans b1.1, b2.2.1.trans b1.2.1, b2.2.2.1.trans b1.2.2.1, b2.2.2.2.trans b1.2.2.2⟩
      | _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem terms_abstract_range_priv_ext {t₀ t₁ t₂ : term.Terms} {e lo hi r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_range_ok hExt.1 h
  have hsc := abstract_range_scope h
  have hbp : t₂.scope.nodes.base = t₁.scope.nodes.base ∧ t₂.scope.«meta».base = t₁.scope.«meta».base ∧
      t₂.scope.nodes.private = t₁.scope.nodes.private ∧ t₂.scope.«meta».private = t₁.scope.«meta».private := by
    unfold term.Terms.abstract_range at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact abstract_range_go_base_priv _ _ _ _ _ _ hgo
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

private theorem storage_intern_base_priv {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  cases sh with
  | Rigid key =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      split at h <;> (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩)
  | _ =>
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some val => exact storage_node_base_priv h

private theorem close_atom_base_priv (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      res.2.nodes.base = s.nodes.base ∧ res.2.«meta».base = s.«meta».base ∧
      res.2.nodes.private = s.nodes.private ∧ res.2.«meta».private = s.«meta».private := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth res h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hsmBP : ∀ s1 sh1, sm = Sum.inl (s1, sh1) →
          s1.nodes.base = s.nodes.base ∧ s1.«meta».base = s.«meta».base ∧
          s1.nodes.private = s.nodes.private ∧ s1.«meta».private = s.«meta».private := by
        intro s1 sh1 hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
          · simp only [hne] at hsm; rw [hEq] at hsm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm)); exact ⟨rfl, rfl, rfl, rfl⟩
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none => rw [hEq] at hsm; cases Result.ok_injective hsm
                | some _ =>
                  rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨b3p.1.trans (b2p.1.trans b1p.1), b3p.2.1.trans (b2p.2.1.trans b1p.2.1),
                    b3p.2.2.1.trans (b2p.2.2.1.trans b1p.2.2.1), b3p.2.2.2.trans (b2p.2.2.2.trans b1p.2.2.2)⟩
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
            exact ih _ _ _ _ h1
      have hsmBPR : ∀ p, sm = Sum.inr p →
          p.2.nodes.base = s.nodes.base ∧ p.2.«meta».base = s.«meta».base ∧
          p.2.nodes.private = s.nodes.private ∧ p.2.«meta».private = s.«meta».private := by
        intro p hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none =>
              rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
            | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
              | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none =>
                  rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨b3p.1.trans (b2p.1.trans b1p.1), b3p.2.1.trans (b2p.2.1.trans b1p.2.1),
                    b3p.2.2.1.trans (b2p.2.2.1.trans b1p.2.2.1), b3p.2.2.2.trans (b2p.2.2.2.trans b1p.2.2.2)⟩
                | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      cases sm with
      | inl p =>
        obtain ⟨st1, sh1⟩ := p
        have bp1 := hsmBP st1 sh1 rfl
        obtain ⟨⟨o1, st2⟩, hint, h⟩ := bind_eq_ok h
        have bp2 := storage_intern_base_priv hint
        cases o1 with
        | none =>
          cases Result.ok_injective h
          exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
        | some _ =>
          obtain ⟨st3, hsave, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at hsave
          obtain ⟨_, _, hsave⟩ := bind_eq_ok hsave
          cases Result.ok_injective hsave
          exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
      | inr p =>
        have hp := hsmBPR p rfl
        cases Result.ok_injective h
        exact hp

theorem terms_abstract_free_priv_ext {t₀ t₁ t₂ : term.Terms} {e var depth r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_free_ok hExt.1 h
  have hsc := abstract_free_scope h
  have hbp : t₂.scope.nodes.base = t₁.scope.nodes.base ∧ t₂.scope.«meta».base = t₁.scope.«meta».base ∧
      t₂.scope.nodes.private = t₁.scope.nodes.private ∧ t₂.scope.«meta».private = t₁.scope.«meta».private := by
    unfold term.Terms.abstract_free at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift, bind_ok] at h
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold term.scope_adapter.close at h
      obtain ⟨⟨target, t1'⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨⟨o, s'⟩, hcl, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have bp1 := terms_node_base_priv hnode
      unfold scope_backend.Storage.close at hcl
      have bp2 := close_atom_base_priv target _ _ _ _ hcl
      exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

/-! ### 2. `Checker` Helpers and `builtins::validate` Framing -/

/-- Invariant carried on `ck` through `builtins.expected_type`: `ck.en.t` privately extends `t₀`
and every local's type in `ck.en.locals` is an in-bounds node handle. -/
def CheckerPrivExt (t₀ : term.Terms) (ck : check.Checker) : Prop :=
  TermsPrivExt t₀ ck.en.t ∧
  ∀ p ∈ ck.en.locals.val, p.1.val < arenaLen ck.en.t.scope.nodes

private theorem checkerPrivExt_set_t {t₀ : term.Terms} {ck : check.Checker} {t' : term.Terms}
    (hCk : CheckerPrivExt t₀ ck) (hExt : TermsPrivExt ck.en.t t') :
    CheckerPrivExt t₀ { ck with en := { ck.en with t := t' } } := by
  have hle := arenaLen_le_of_extends hCk.1.1.terms.nodesWF hExt.1.terms.nodesWF hExt.2.2.2.2.2.2.2.2.2.1
  exact ⟨hCk.1.trans hExt, fun p hp => Nat.lt_of_lt_of_le (hCk.2 p hp) hle⟩

private theorem vec_push_mem_iff {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : ∀ y, y ∈ v'.val ↔ y ∈ v.val ∨ y = x := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; intro y; simp
  · simp at h

theorem checker_local_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hCk : CheckerPrivExt t₀ ck) (hty : ty.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) :
    CheckerPrivExt t₀ ck' ∧ r.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpush, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨idx, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨v, hv, hpush⟩ := bind_eq_ok hpush
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
  have hvMem := vec_push_mem_iff hv
  cases binder with
  | none =>
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hExt1, hr1⟩ := terms_node_priv_ext (t₀ := ck.en.t) (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1)
      hnd (r := .free idx) rfl
    have hle := arenaLen_le_of_extends hCk.1.1.terms.nodesWF hExt1.1.terms.nodesWF hExt1.nodesExt
    refine ⟨⟨hCk.1.trans hExt1, fun p hp => ?_⟩, hr1⟩
    rcases (hvMem p).mp hp with hp0 | rfl
    · exact Nat.lt_of_lt_of_le (hCk.2 p hp0) hle
    · exact Nat.lt_of_lt_of_le hty hle
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hExt1, hr1⟩ := terms_node_priv_ext (t₀ := ck.en.t) (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1)
      hnd (r := .free idx) rfl
    have hle := arenaLen_le_of_extends hCk.1.1.terms.nodesWF hExt1.1.terms.nodesWF hExt1.nodesExt
    refine ⟨⟨hCk.1.trans hExt1, fun p hp => ?_⟩, hr1⟩
    rcases (hvMem p).mp hp with hp0 | rfl
    · exact Nat.lt_of_lt_of_le (hCk.2 p hp0) hle
    · exact Nat.lt_of_lt_of_le hty hle

theorem checker_named_const_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {n : Str} {us : Slice U32} {res : U32}
    (hCk : CheckerPrivExt t₀ ck)
    (h : check.Checker.named_const ck n us = Result.ok (.Ok res, ck')) :
    CheckerPrivExt t₀ ck' ∧ res.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.named_const at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok val =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨⟨i, t1⟩, hconst, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hExt1, hi1⟩ := terms_constant_priv_ext
        (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hconst
      exact ⟨checkerPrivExt_set_t hCk hExt1, hi1⟩

private theorem slice_index_mem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : x ∈ s.val := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    exact List.mem_of_getElem? hg

private theorem bind_loop0_priv_ext (self : check.Checker)
    (e : env.Environment) (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (o : Option Bool) (b1 : Bool) (i1 i2 i3 : U32) (b2 : limits.Budget)
    (a : nbe.reduction.Admission) (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (o1 : Option U32) (b4 : Bool) (o2 : Option inductive.Gadgets)
    (lambda : Bool) (first last first1 last1 lo : U32) (t₀ : term.Terms) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3
        i4 v4 o1 b4 o2 body lambda first last first1 last1 lo = Result.ok res →
      TermsPrivExt t₀ t →
      body.val < arenaLen t.scope.nodes →
      (∀ p ∈ v1.val, p.1.val < arenaLen t.scope.nodes) →
      TermsPrivExt t₀ res.1 ∧ res.2.val < arenaLen res.1.scope.nodes := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body res h hExt hbod hloc
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact ⟨hExt, hbod⟩
  | some i5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs1
    cases Result.ok_injective hs1
    obtain ⟨i6, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨ty, _⟩, hidx, h⟩ := bind_eq_ok h
    have htyLt : ty.val < arenaLen t.scope.nodes :=
      hloc _ (by simpa [alloc.vec.Vec.deref] using slice_index_mem hidx)
    obtain ⟨⟨t3, ty1⟩, htyStep, h⟩ := bind_eq_ok h
    have ht3 : TermsPrivExt t t3 ∧ ty1.val < arenaLen t3.scope.nodes := by
      split at htyStep
      · obtain ⟨_, _, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨⟨ty2, t4⟩, habs, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact terms_abstract_range_priv_ext (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) htyLt habs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact ⟨TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1, htyLt⟩
    have hle3 := arenaLen_le_of_extends hExt.1.terms.nodesWF ht3.1.1.terms.nodesWF ht3.1.nodesExt
    have hbod3 : body.val < arenaLen t3.scope.nodes := Nat.lt_of_lt_of_le hbod hle3
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨rty, hrty⟩ := ht3.1.1.terms.decodes ty1 ht3.2
    obtain ⟨rbod, hrbod⟩ := ht3.1.1.terms.decodes body hbod3
    have hrawNd : ∃ rn, RawOfNode (arenaCell t3.scope.nodes) nd rn := by
      split at hnd
      · cases Result.ok_injective hnd; exact ⟨.lam rty rbod, rty, rbod, rfl, hrty, hrbod⟩
      · cases Result.ok_injective hnd; exact ⟨.pi rty rbod, rty, rbod, rfl, hrty, hrbod⟩
    obtain ⟨rn, hrn⟩ := hrawNd
    obtain ⟨hExt4, hbod4⟩ := terms_node_priv_ext ht3.1 hnode hrn
    have hle4 := arenaLen_le_of_extends hExt.1.terms.nodesWF hExt4.1.terms.nodesWF hExt4.nodesExt
    exact ih iter1 t4 body1 res h (hExt.trans hExt4) hbod4
      (fun p hp => Nat.lt_of_lt_of_le (hloc p hp) hle4)

private theorem bind_loop1_priv_ext (self : check.Checker)
    (e : env.Environment) (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (o : Option Bool) (b1 : Bool) (i1 i2 i3 : U32) (b2 : limits.Budget)
    (a : nbe.reduction.Admission) (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (o1 : Option U32) (b4 : Bool) (lambda : Bool) (t₀ : term.Terms) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3
        i4 v4 o1 b4 body lambda = Result.ok res →
      TermsPrivExt t₀ t →
      body.val < arenaLen t.scope.nodes →
      (∀ p ∈ v1.val, p.1.val < arenaLen t.scope.nodes) →
      TermsPrivExt t₀ res.1 ∧ res.2.val < arenaLen res.1.scope.nodes := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body res h hExt hbod hloc
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact ⟨hExt, hbod⟩
  | some v5 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    cases nd with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, habs, h⟩ := bind_eq_ok h
      obtain ⟨hExt3, hbod1⟩ := terms_abstract_free_priv_ext
        (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hbod habs
      have hle3 := arenaLen_le_of_extends hExt.1.terms.nodesWF hExt3.1.terms.nodesWF hExt3.nodesExt
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      unfold nbe.Engine.impl.locals at hs2
      cases Result.ok_injective hs2
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨ty, _⟩, hidx, h⟩ := bind_eq_ok h
      have htyLt : ty.val < arenaLen t3.scope.nodes :=
        Nat.lt_of_lt_of_le (hloc _ (by simpa [alloc.vec.Vec.deref] using slice_index_mem hidx)) hle3
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rty, hrty⟩ := hExt3.1.terms.decodes ty htyLt
      obtain ⟨rbod, hrbod⟩ := hExt3.1.terms.decodes body1 hbod1
      have hrawNd : ∃ rn, RawOfNode (arenaCell t3.scope.nodes) n1 rn := by
        split at hn1
        · cases Result.ok_injective hn1; exact ⟨.lam rty rbod, rty, rbod, rfl, hrty, hrbod⟩
        · cases Result.ok_injective hn1; exact ⟨.pi rty rbod, rty, rbod, rfl, hrty, hrbod⟩
      obtain ⟨rn, hrn⟩ := hrawNd
      obtain ⟨hExt4, hbod4⟩ := terms_node_priv_ext hExt3 hnode hrn
      have hle4 := arenaLen_le_of_extends hExt.1.terms.nodesWF hExt4.1.terms.nodesWF hExt4.nodesExt
      exact ih iter1 t4 body2 res h (hExt.trans hExt4) hbod4
        (fun p hp => Nat.lt_of_lt_of_le (hloc p hp) hle4)
    | _ => simp at h

theorem checker_bind_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {vars : Slice U32} {body r : U32} {lambda : Bool}
    (hCk : CheckerPrivExt t₀ ck) (hbod : body.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    CheckerPrivExt t₀ ck' ∧ r.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hInr : ∀ p, sm = Sum.inr p → CheckerPrivExt t₀ p.2 ∧ p.1.val < arenaLen p.2.en.t.scope.nodes := by
    intro p hEq
    cases o with
    | none => rw [hEq] at hsm; cases Result.ok_injective hsm
    | some first =>
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      cases s1 with
      | inl _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hsm).trans hEq)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some last =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨lo, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t1⟩, habs, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨iter, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t2, body2⟩, hlp0, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            obtain ⟨hExt1, hbod1⟩ := terms_abstract_range_priv_ext
              (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hbod habs
            have hle1 := arenaLen_le_of_extends hCk.1.1.terms.nodesWF hExt1.1.terms.nodesWF hExt1.nodesExt
            obtain ⟨hExt2, hbod2⟩ := bind_loop0_priv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ck.en.t
              _ t1 body1 _ hlp0 hExt1 hbod1 (fun q hq => Nat.lt_of_lt_of_le (hCk.2 q hq) hle1)
            exact ⟨checkerPrivExt_set_t hCk hExt2, hbod2⟩
          · cases Result.ok_injective hs1
  cases sm with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, body1⟩, hlp1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hExt1, hbod1⟩ := bind_loop1_priv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ck.en.t
      _ ck.en.t body _ hlp1 (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hbod hCk.2
    exact ⟨checkerPrivExt_set_t hCk hExt1, hbod1⟩
  | inr p =>
    have hp := hInr p rfl
    cases Result.ok_injective h
    exact hp

private theorem checker_apps_priv_ext {t₀ : term.Terms} {ck : check.Checker} {t' : term.Terms}
    {f r : U32} {args : Slice U32}
    (hCk : CheckerPrivExt t₀ ck) (hf : f.val < arenaLen ck.en.t.scope.nodes)
    (hargs : ∀ a ∈ args.val, a.val < arenaLen ck.en.t.scope.nodes)
    (h : term.Terms.apps ck.en.t f args = Result.ok (r, t')) :
    CheckerPrivExt t₀ { ck with en := { ck.en with t := t' } } ∧ r.val < arenaLen t'.scope.nodes := by
  obtain ⟨hExt, hr⟩ := terms_apps_priv_ext (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hf hargs h
  exact ⟨checkerPrivExt_set_t hCk hExt, hr⟩

private theorem checker_app_priv_ext {t₀ : term.Terms} {ck : check.Checker} {t' : term.Terms}
    {f a r : U32}
    (hCk : CheckerPrivExt t₀ ck) (hf : f.val < arenaLen ck.en.t.scope.nodes)
    (ha : a.val < arenaLen ck.en.t.scope.nodes)
    (h : term.Terms.app ck.en.t f a = Result.ok (r, t')) :
    CheckerPrivExt t₀ { ck with en := { ck.en with t := t' } } ∧ r.val < arenaLen t'.scope.nodes := by
  obtain ⟨hExt, hr⟩ := terms_app_priv_ext (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hf ha h
  exact ⟨checkerPrivExt_set_t hCk hExt, hr⟩

private theorem lt_of_priv_ext {t₀ t₁ : term.Terms} (hExt : TermsPrivExt t₀ t₁)
    {x : U32} (hx : x.val < arenaLen t₀.scope.nodes)
    (hwf0 : InMemoryArenaWF t₀.scope.nodes) :
    x.val < arenaLen t₁.scope.nodes :=
  Nat.lt_of_lt_of_le hx (arenaLen_le_of_extends hwf0 hExt.1.terms.nodesWF hExt.2.2.2.2.2.2.2.2.2.1)

private theorem checker_lt_trans {t₀ t₁ : term.Terms} {ck₁ ck₂ : check.Checker}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ ck₂.en.t) (h12 : ck₁.en.t = t₁)
    {x : U32} (hx : x.val < arenaLen ck₁.en.t.scope.nodes) :
    x.val < arenaLen ck₂.en.t.scope.nodes :=
  lt_of_priv_ext h2 (h12 ▸ hx) h1.1.terms.nodesWF

/-- `builtins.expected_type` preserves `CheckerPrivExt` on every `Ok` return. -/
theorem builtins_expected_type_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {nm : Str} {u res : U32}
    (hCk : CheckerPrivExt t₀ ck)
    (h : builtins.expected_type ck nm u = Result.ok (.Ok res, ck')) :
    CheckerPrivExt t₀ ck' := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, hsucc, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, hprop, h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, htype, h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, hsort, h⟩ := bind_eq_ok h
  have hE0 := TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1
  have hEt := terms_succ_priv_ext hE0 hsucc
  obtain ⟨hEt1, hpropLt1⟩ := terms_node_priv_ext hEt hprop (r := .sort 0#u32) rfl
  obtain ⟨hEt2, htypeLt2⟩ := terms_node_priv_ext hEt1 htype (r := .sort one) rfl
  obtain ⟨hEt3, hsortLt3⟩ := terms_node_priv_ext hEt2 hsort (r := .sort u) rfl
  have hpropLt3 : prop.val < arenaLen t3.scope.nodes := by
    have h12 : prop.val < arenaLen t2.scope.nodes := by
      have hEt12 := (terms_node_priv_ext (TermsPrivExt.of_base hEt1.1 hEt1.2.1 hEt1.2.2.1) htype (r := .sort one) rfl).1
      have hle := arenaLen_le_of_extends hEt1.1.terms.nodesWF hEt2.1.terms.nodesWF hEt12.nodesExt
      omega
    have hEt23 := (terms_node_priv_ext (TermsPrivExt.of_base hEt2.1 hEt2.2.1 hEt2.2.2.1) hsort (r := .sort u) rfl).1
    have hle := arenaLen_le_of_extends hEt2.1.terms.nodesWF hEt3.1.terms.nodesWF hEt23.nodesExt
    omega
  have hCk3 : CheckerPrivExt t₀ { ck with en := { ck.en with t := t3 } } :=
    checkerPrivExt_set_t hCk hEt3
  have hGrow : ∀ {cA cB : check.Checker} {x : U32},
      CheckerPrivExt t₀ cA → TermsPrivExt cA.en.t cB.en.t →
      x.val < arenaLen cA.en.t.scope.nodes → x.val < arenaLen cB.en.t.scope.nodes :=
    fun hA hAB hx => lt_of_priv_ext hAB hx hA.1.1.terms.nodesWF
  -- Helper: track `CheckerPrivExt t3 c` (which gives both `CheckerPrivExt t₀ c` and `TermsPrivExt t3 c.en.t`!).
  have hCk3_self : CheckerPrivExt t3 { ck with en := { ck.en with t := t3 } } :=
    ⟨TermsPrivExt.of_base hEt3.1 hEt3.2.1 hEt3.2.2.1, hCk3.2⟩
  have hFinish : ∀ {c : check.Checker}, CheckerPrivExt t3 c → CheckerPrivExt t₀ c :=
    fun hc => ⟨hCk3.1.trans hc.1, hc.2⟩
  -- Short helpers over `CheckerPrivExt cA.en.t` to avoid repeating `lt_of_priv_ext` chains:
  have mkLoc : ∀ {c1 c2 : check.Checker} {ty x : U32},
      CheckerPrivExt t3 c1 → ty.val < arenaLen c1.en.t.scope.nodes →
      check.Checker.local c1 ty none none = Result.ok (x, c2) →
      CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < arenaLen c2.en.t.scope.nodes := by
    intro c1 c2 ty x hc1 hty hloc
    obtain ⟨hc2, hx⟩ := checker_local_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hty hloc
    exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩
  have mkConst : ∀ {c1 c2 : check.Checker} {s0 : Str} {us : Slice U32} {x : U32},
      CheckerPrivExt t3 c1 →
      check.Checker.named_const c1 s0 us = Result.ok (.Ok x, c2) →
      CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < arenaLen c2.en.t.scope.nodes := by
    intro c1 c2 s0 us x hc1 hnc
    obtain ⟨hc2, hx⟩ := checker_named_const_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hnc
    exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩
  have mkBind : ∀ {c1 c2 : check.Checker} {vs : Slice U32} {bd x : U32},
      CheckerPrivExt t3 c1 → bd.val < arenaLen c1.en.t.scope.nodes →
      check.Checker.bind c1 vs bd false = Result.ok (x, c2) →
      CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < arenaLen c2.en.t.scope.nodes := by
    intro c1 c2 vs bd x hc1 hbd hbn
    obtain ⟨hc2, hx⟩ := checker_bind_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hbd hbn
    exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩
  have mkApps : ∀ {c1 : check.Checker} {t' : term.Terms} {f x : U32} {args : Slice U32},
      CheckerPrivExt t3 c1 → f.val < arenaLen c1.en.t.scope.nodes →
      (∀ a ∈ args.val, a.val < arenaLen c1.en.t.scope.nodes) →
      term.Terms.apps c1.en.t f args = Result.ok (x, t') →
      CheckerPrivExt t3 { c1 with en := { c1.en with t := t' } } ∧ TermsPrivExt c1.en.t t' ∧ x.val < arenaLen t'.scope.nodes := by
    intro c1 t' f x args hc1 hf ha happ
    obtain ⟨hE, hx⟩ := terms_apps_priv_ext (TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1) hf ha happ
    exact ⟨checkerPrivExt_set_t hc1 hE, hE, hx⟩
  have mkApp : ∀ {c1 : check.Checker} {t' : term.Terms} {f a x : U32},
      CheckerPrivExt t3 c1 → f.val < arenaLen c1.en.t.scope.nodes →
      a.val < arenaLen c1.en.t.scope.nodes →
      term.Terms.app c1.en.t f a = Result.ok (x, t') →
      CheckerPrivExt t3 { c1 with en := { c1.en with t := t' } } ∧ TermsPrivExt c1.en.t t' ∧ x.val < arenaLen t'.scope.nodes := by
    intro c1 t' f a x hc1 hf ha happ
    obtain ⟨hE, hx⟩ := terms_app_priv_ext (TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1) hf ha happ
    exact ⟨checkerPrivExt_set_t hc1 hE, hE, hx⟩
  have liftLt : ∀ {c1 c2 : check.Checker} {x : U32},
      CheckerPrivExt t3 c1 → TermsPrivExt c1.en.t c2.en.t →
      x.val < arenaLen c1.en.t.scope.nodes → x.val < arenaLen c2.en.t.scope.nodes :=
    fun h1 h12 hx => lt_of_priv_ext h12 hx h1.1.1.terms.nodesWF
  -- Now walk the branches of `builtins.expected_type`:
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, _, h⟩ := bind_eq_ok h
  cases b1 with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b2, _, h⟩ := bind_eq_ok h
  cases b2 with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b3, _, h⟩ := bind_eq_ok h
  cases b3 with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b4, _, h⟩ := bind_eq_ok h
  cases b4 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (checker_named_const_priv_ext hCk3 h).1
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b5, _, h⟩ := bind_eq_ok h
  cases b5 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (checker_named_const_priv_ext hCk3 h).1
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b6, _, h⟩ := bind_eq_ok h
  cases b6 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ck1⟩, hnc, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok val =>
      obtain ⟨hCk1, _, hval1⟩ := mkConst hCk3_self hnc
      obtain ⟨⟨x, ck2⟩, hloc, h⟩ := bind_eq_ok h
      obtain ⟨hCk2, h12, _⟩ := mkLoc hCk1 hval1 hloc
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hbn, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hFinish (mkBind hCk2 (liftLt hCk1 h12 hval1) hbn).1
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b7, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, hS⟩ := bind_eq_ok h
  -- First handle the outer `match s` for `Bool.false` / `Bool.true` (`Sum.inl t4`) vs `Sum.inr p`:
  have hsPost : (∀ t4, s = Sum.inl t4 → t4 = t3) ∧
      (∀ r' ck', s = Sum.inr (.Ok r', ck') → CheckerPrivExt t₀ ck') := by
    cases b7 with
    | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨b8, _, hs⟩ := bind_eq_ok hs
    cases b8 with
    | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨b9, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hsS1⟩ := bind_eq_ok hs
    have hs1Post : (∀ t4, s1 = Sum.inl t4 → t4 = t3) ∧
        (∀ r' ck', s1 = Sum.inr (.Ok r', ck') → CheckerPrivExt t₀ ck') := by
      cases b9 with
      | true => simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨b10, _, hs1⟩ := bind_eq_ok hs1
      cases b10 with
      | true => simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨b11, _, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1S2⟩ := bind_eq_ok hs1
      have hs2Post : (∀ t4, s2 = Sum.inl t4 → t4 = t3) ∧
          (∀ r' ck', s2 = Sum.inr (.Ok r', ck') → CheckerPrivExt t₀ ck') := by
        cases b11 with
        | true => simp only [↓reduceIte] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨b12, _, hs2⟩ := bind_eq_ok hs2
        cases b12 with
        | true => simp only [↓reduceIte] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨b13, _, hs2⟩ := bind_eq_ok hs2
        cases b13 with
        | true => simp only [↓reduceIte] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨b14, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2S3⟩ := bind_eq_ok hs2
        have hs3Post : (∀ t4, s3 = Sum.inl t4 → t4 = t3) ∧
            (∀ r' ck', s3 = Sum.inr (.Ok r', ck') → CheckerPrivExt t₀ ck') := by
          cases b14 with
          | true => simp only [↓reduceIte] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
          | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          obtain ⟨b15, _, hs3⟩ := bind_eq_ok hs3
          cases b15 with
          | true => simp only [↓reduceIte] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
          | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          obtain ⟨b16, _, hs3⟩ := bind_eq_ok hs3
          cases b16 with
          | true => simp only [↓reduceIte] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
          | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          obtain ⟨b17, _, hs3⟩ := bind_eq_ok hs3
          cases b17 with
          | true =>
            simp only [↓reduceIte] at hs3
            -- `Quot.sound` branch!
            refine ⟨fun _ hq => ?_, fun r' ck' hq => ?_⟩
            · -- Cannot be `Sum.inl`: every return in this branch is `Sum.inr`.
              obtain ⟨⟨a, ck1⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨x, ck2⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨y, ck3⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨_, ck4⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨_, ck5⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨_, ck6⟩, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨r, ck7⟩, _, hs3⟩ := bind_eq_ok hs3
              cases r with
              | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
              | Ok _ =>
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨r1, ck8⟩, _, hs3⟩ := bind_eq_ok hs3
                cases r1 with
                | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
                | Ok _ =>
                  obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨r2, ck9⟩, _, hs3⟩ := bind_eq_ok hs3
                  cases r2 with
                  | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
                  | Ok _ =>
                    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨_, _⟩, _, hs3⟩ := bind_eq_ok hs3
                    rw [hq] at hs3; cases Result.ok_injective hs3
            · obtain ⟨⟨a, ck1⟩, h1, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
              obtain ⟨⟨x, ck2⟩, h2, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hCk2, hE2, hx2⟩ := mkLoc hCk1 ha1 h2
              obtain ⟨⟨y, ck3⟩, h3, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hCk3', hE3, hy3⟩ := mkLoc hCk2 (liftLt hCk1 hE2 ha1) h3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨relTy, ck4⟩, h4, hs3⟩ := bind_eq_ok hs3
              have hprop3' : prop.val < arenaLen ck3.en.t.scope.nodes :=
                liftLt hCk3_self hCk3'.1 hpropLt3
              obtain ⟨hCk4, hE4, hrelTy4⟩ := mkBind hCk3' hprop3' h4
              obtain ⟨⟨rel, ck5⟩, h5, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hCk5, hE5, hrel5⟩ := mkLoc hCk4 hrelTy4 h5
              obtain ⟨s5, hs5, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨rxy, t4⟩, h6, hs3⟩ := bind_eq_ok hs3
              have hxy5 : ∀ z ∈ s5.val, z.val < arenaLen ck5.en.t.scope.nodes := by
                cases Result.ok_injective hs5
                intro z hz; simp [Array.val_to_slice, Array.make] at hz
                rcases hz with rfl | rfl
                · exact liftLt hCk2 (hE3.trans (hE4.trans hE5)) hx2
                · exact liftLt hCk3' (hE4.trans hE5) hy3
              obtain ⟨hCk5', hE5', hrxy⟩ := mkApps hCk5 hrel5 hxy5 h6
              obtain ⟨⟨hh, ck6⟩, h7, hs3⟩ := bind_eq_ok hs3
              obtain ⟨hCk6, hE6, _⟩ := mkLoc hCk5' hrxy h7
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨⟨r, ck7⟩, h8, hs3⟩ := bind_eq_ok hs3
              cases r with
              | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
              | Ok val =>
                obtain ⟨hCk7, hE7, hval7⟩ := mkConst hCk6 h8
                obtain ⟨s7, hs7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨q, t5⟩, h9, hs3⟩ := bind_eq_ok hs3
                have har7 : ∀ z ∈ s7.val, z.val < arenaLen ck7.en.t.scope.nodes := by
                  cases Result.ok_injective hs7
                  intro z hz; simp [Array.val_to_slice, Array.make] at hz
                  rcases hz with rfl | rfl
                  · exact liftLt hCk1 (hE2.trans (hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans hE7)))))) ha1
                  · exact liftLt hCk5 (hE5'.trans (hE6.trans hE7)) hrel5
                obtain ⟨hCk7', hE7', hq7'⟩ := mkApps hCk7 hval7 har7 h9
                obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨⟨r1, ck8⟩, h10, hs3⟩ := bind_eq_ok hs3
                cases r1 with
                | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
                | Ok val1 =>
                  obtain ⟨hCk8, hE8, hval1_8⟩ := mkConst hCk7' h10
                  obtain ⟨s9, hs9, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨qx, t6⟩, h11, hs3⟩ := bind_eq_ok hs3
                  have hE1_8 : TermsPrivExt ck1.en.t ck8.en.t :=
                    hE2.trans (hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))))))
                  have hE2_8 : TermsPrivExt ck2.en.t ck8.en.t :=
                    hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8))))))
                  have hE3_8 : TermsPrivExt ck3.en.t ck8.en.t :=
                    hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))))
                  have hE5_8 : TermsPrivExt ck5.en.t ck8.en.t := hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))
                  have har9 : ∀ z ∈ s9.val, z.val < arenaLen ck8.en.t.scope.nodes := by
                    cases Result.ok_injective hs9
                    intro z hz; simp [Array.val_to_slice, Array.make] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact liftLt hCk1 hE1_8 ha1
                    · exact liftLt hCk5 hE5_8 hrel5
                    · exact liftLt hCk2 hE2_8 hx2
                  obtain ⟨hCk8a, hE8a, hqx⟩ := mkApps hCk8 hval1_8 har9 h11
                  obtain ⟨s10, hs10, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨qy, t7⟩, h12, hs3⟩ := bind_eq_ok hs3
                  have har10 : ∀ z ∈ s10.val, z.val < arenaLen t6.scope.nodes := by
                    cases Result.ok_injective hs10
                    intro z hz; simp [Array.val_to_slice, Array.make] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact lt_of_priv_ext (hE1_8.trans hE8a) ha1 hCk1.1.1.terms.nodesWF
                    · exact lt_of_priv_ext (hE5_8.trans hE8a) hrel5 hCk5.1.1.terms.nodesWF
                    · exact lt_of_priv_ext (hE3_8.trans hE8a) hy3 hCk3'.1.1.terms.nodesWF
                  obtain ⟨hCk8b, hE8b, hqy⟩ := mkApps hCk8a (liftLt hCk8 hE8a hval1_8) har10 h12
                  obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨⟨r2, ck9⟩, h13, hs3⟩ := bind_eq_ok hs3
                  cases r2 with
                  | Err _ => rw [hq] at hs3; cases Result.ok_injective hs3
                  | Ok val2 =>
                    obtain ⟨hCk9, hE9, hval2_9⟩ := mkConst hCk8b h13
                    obtain ⟨s12, hs12, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨eq, t8⟩, h14, hs3⟩ := bind_eq_ok hs3
                    have har12 : ∀ z ∈ s12.val, z.val < arenaLen ck9.en.t.scope.nodes := by
                      cases Result.ok_injective hs12
                      intro z hz; simp [Array.val_to_slice, Array.make] at hz
                      rcases hz with rfl | rfl | rfl
                      · exact liftLt hCk7' (hE8.trans (hE8a.trans (hE8b.trans hE9))) hq7'
                      · exact liftLt hCk8a (hE8b.trans hE9) hqx
                      · exact liftLt hCk8b hE9 hqy
                    obtain ⟨hCk9', _, heq9⟩ := mkApps hCk9 hval2_9 har12 h14
                    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨⟨_, ck10⟩, h15, hs3⟩ := bind_eq_ok hs3
                    rw [hq] at hs3; cases Result.ok_injective hs3
                    exact hFinish (mkBind hCk9' heq9 h15).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs3
            -- `Lean.trustCompiler` branch
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨r, ck1⟩, hnc, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
            cases Sum.inr.inj hq
            exact (checker_named_const_priv_ext hCk3 hnc).1
        cases s3 with
        | inl t4 =>
          have ht4 := hs3Post.1 t4 rfl; subst ht4
          obtain ⟨⟨a, ck1⟩, h1, hs2⟩ := bind_eq_ok hs2S3
          obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hpropLt3 h1
          obtain ⟨⟨b15, ck2⟩, h2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hCk2, hE2, hb15⟩ := mkLoc hCk1 (liftLt hCk3_self hE1 hpropLt3) h2
          cases b14 with
          | true =>
            simp only [↓reduceIte] at hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨_, ck3⟩, h3, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
            cases Sum.inr.inj hq
            exact hFinish (mkBind hCk2 (liftLt hCk3_self (hE1.trans hE2) hpropLt3) h3).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨r, ck3⟩, h3, hs2⟩ := bind_eq_ok hs2
            cases r with
            | Err _ =>
              cases Result.ok_injective hs2
              exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq⟩
            | Ok val =>
              obtain ⟨hCk3', hE3, hval3⟩ := mkConst hCk2 h3
              obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨iff, t5⟩, h4, hs2⟩ := bind_eq_ok hs2
              have har5 : ∀ z ∈ s5.val, z.val < arenaLen ck3.en.t.scope.nodes := by
                cases Result.ok_injective hs5
                intro z hz; simp [Array.val_to_slice, Array.make] at hz
                rcases hz with rfl | rfl
                · exact liftLt hCk1 (hE2.trans hE3) ha1
                · exact liftLt hCk2 hE3 hb15
              obtain ⟨hCk3a, hE3a, hiff⟩ := mkApps hCk3' hval3 har5 h4
              obtain ⟨b16, _, hs2⟩ := bind_eq_ok hs2
              cases b16 with
              | true =>
                simp only [↓reduceIte] at hs2
                obtain ⟨⟨x, ck4⟩, h5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk4, hE4, _⟩ := mkLoc hCk3a (liftLt hCk1 (hE2.trans (hE3.trans hE3a)) ha1) h5
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨ab, ck5⟩, h6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk5, hE5, hab5⟩ := mkBind hCk4 (liftLt hCk2 (hE3.trans (hE3a.trans hE4)) hb15) h6
                obtain ⟨⟨y, ck6⟩, h7, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk6, hE6, _⟩ := mkLoc hCk5 (liftLt hCk2 (hE3.trans (hE3a.trans (hE4.trans hE5))) hb15) h7
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨ba, ck7⟩, h8, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk7, hE7, hba7⟩ := mkBind hCk6
                  (liftLt hCk1 (hE2.trans (hE3.trans (hE3a.trans (hE4.trans (hE5.trans hE6))))) ha1) h8
                obtain ⟨⟨hh, ck8⟩, h9, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk8, hE8, _⟩ := mkLoc hCk7 (liftLt hCk5 (hE6.trans hE7) hab5) h9
                obtain ⟨⟨hk, ck9⟩, h10, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk9, hE9, _⟩ := mkLoc hCk8 (liftLt hCk7 hE8 hba7) h10
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨_, ck10⟩, h11, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
                cases Sum.inr.inj hq
                exact hFinish (mkBind hCk9
                  (liftLt hCk3a (hE4.trans (hE5.trans (hE6.trans (hE7.trans (hE8.trans hE9))))) hiff) h11).1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                obtain ⟨⟨hh, ck4⟩, h5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk4, hE4, _⟩ := mkLoc hCk3a hiff h5
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r1, ck5⟩, h6, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ =>
                  cases Result.ok_injective hs2
                  exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq⟩
                | Ok val1 =>
                  obtain ⟨hCk5, hE5, hval1_5⟩ := mkConst hCk4 h6
                  obtain ⟨s7, hs7, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨⟨eq, t6⟩, h7, hs2⟩ := bind_eq_ok hs2
                  have har7 : ∀ z ∈ s7.val, z.val < arenaLen ck5.en.t.scope.nodes := by
                    cases Result.ok_injective hs7
                    intro z hz; simp [Array.val_to_slice, Array.make] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact liftLt hCk3_self hCk5.1 hpropLt3
                    · exact liftLt hCk1 (hE2.trans (hE3.trans (hE3a.trans (hE4.trans hE5)))) ha1
                    · exact liftLt hCk2 (hE3.trans (hE3a.trans (hE4.trans hE5))) hb15
                  obtain ⟨hCk5a, _, heq5a⟩ := mkApps hCk5 hval1_5 har7 h7
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨⟨_, ck6⟩, h8, hs2⟩ := bind_eq_ok hs2
                  cases Result.ok_injective hs2
                  refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
                  cases Sum.inr.inj hq
                  exact hFinish (mkBind hCk5a heq5a h8).1
        | inr p =>
          cases Result.ok_injective hs2S3
          exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs3Post.2 r' ck' hq⟩
      cases s2 with
      | inl t4 =>
        have ht4 := hs2Post.1 t4 rfl; subst ht4
        obtain ⟨⟨a, ck1⟩, h1, hs1⟩ := bind_eq_ok hs1S2
        obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
        cases b11 with
        | true =>
          simp only [↓reduceIte] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨_, ck2⟩, h2, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
          cases Sum.inr.inj hq
          exact hFinish (mkBind hCk1 (liftLt hCk3_self hE1 hpropLt3) h2).1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨r, ck2⟩, h2, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Err _ =>
            cases Result.ok_injective hs1
            exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq⟩
          | Ok val =>
            obtain ⟨hCk2, hE2, hval2⟩ := mkConst hCk1 h2
            obtain ⟨⟨ne, t5⟩, h3, hs1⟩ := bind_eq_ok hs1
            obtain ⟨hCk2a, hE2a, hne⟩ := mkApp hCk2 hval2 (liftLt hCk1 hE2 ha1) h3
            obtain ⟨b12, _, hs1⟩ := bind_eq_ok hs1
            cases b12 with
            | true =>
              simp only [↓reduceIte] at hs1
              obtain ⟨⟨x, ck3⟩, h4, hs1⟩ := bind_eq_ok hs1
              obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2a (liftLt hCk1 (hE2.trans hE2a) ha1) h4
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, ck4⟩, h5, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
              cases Sum.inr.inj hq
              exact hFinish (mkBind hCk3' (liftLt hCk2a hE3 hne) h5).1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              obtain ⟨⟨hh, ck3⟩, h4, hs1⟩ := bind_eq_ok hs1
              obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2a hne h4
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, ck4⟩, h5, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
              cases Sum.inr.inj hq
              exact hFinish (mkBind hCk3' (liftLt hCk1 (hE2.trans (hE2a.trans hE3)) ha1) h5).1
      | inr p =>
        cases Result.ok_injective hs1S2
        exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs2Post.2 r' ck' hq⟩
    cases s1 with
    | inl t4 =>
      have ht4 := hs1Post.1 t4 rfl; subst ht4
      obtain ⟨⟨a, ck1⟩, h1, hs⟩ := bind_eq_ok hsS1
      obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
      obtain ⟨⟨x, ck2⟩, h2, hs⟩ := bind_eq_ok hs
      obtain ⟨hCk2, hE2, hx2⟩ := mkLoc hCk1 ha1 h2
      cases b9 with
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨y, ck3⟩, h3, hs⟩ := bind_eq_ok hs
        obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2 (liftLt hCk1 hE2 ha1) h3
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨_, ck4⟩, h4, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
        cases Sum.inr.inj hq
        exact hFinish (mkBind hCk3' (liftLt hCk3_self (hE1.trans (hE2.trans hE3)) hpropLt3) h4).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨r, ck3⟩, h3, hs⟩ := bind_eq_ok hs
        cases r with
        | Err _ =>
          cases Result.ok_injective hs
          exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq⟩
        | Ok val =>
          obtain ⟨hCk3', hE3, hval3⟩ := mkConst hCk2 h3
          obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨r1, t5⟩, h4, hs⟩ := bind_eq_ok hs
          have har3 : ∀ z ∈ s3.val, z.val < arenaLen ck3.en.t.scope.nodes := by
            cases Result.ok_injective hs3
            intro z hz; simp [Array.val_to_slice, Array.make] at hz
            rcases hz with rfl | rfl
            · exact liftLt hCk1 (hE2.trans hE3) ha1
            · exact liftLt hCk2 hE3 hx2
          obtain ⟨hCk3a, _, hr1⟩ := mkApps hCk3' hval3 har3 h4
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨_, ck4⟩, h5, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
          cases Sum.inr.inj hq
          exact hFinish (mkBind hCk3a hr1 h5).1
    | inr p =>
      cases Result.ok_injective hsS1
      exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs1Post.2 r' ck' hq⟩
  cases s with
  | inl t4 =>
    have ht4 := hsPost.1 t4 rfl; subst ht4
    obtain ⟨_, _, h⟩ := bind_eq_ok hS
    exact (checker_named_const_priv_ext hCk3 h).1
  | inr p =>
    have hPost := hsPost.2
    cases Result.ok_injective hS
    exact hPost res ck' rfl

/-- `builtins.validate` preserves `TermsPrivExt t t'` on every `Ok ()` return, for ALL
declarations (including prelude reserved axioms `propext`, `Classical.choice`, `Quot.sound`,
`Lean.trustCompiler`, and reserved inductives/constructors). -/
theorem builtins_validate_priv_ext {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    TermsPrivExt t t' := by
  have hBase := TermsPrivExt.of_base hok hlw hinst
  unfold builtins.validate at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsEq : ∀ p, s = Sum.inr p → p.2 = t := by
    intro p hp
    cases quotient1 with
    | true => simp only [↓reduceIte] at hs; rw [hp] at hs; cases Result.ok_injective hs
    | false =>
      cases shape with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        rw [hp] at hs; cases Sum.inr.inj (Result.ok_injective hs); rfl
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        rw [hp] at hs; cases Result.ok_injective hs
  cases s with
  | inr p =>
    have hp := hsEq p rfl
    cases Result.ok_injective h
    dsimp only at hp
    rw [hp]; exact hBase
  | inl shape1 =>
    cases hdu : d.unsafe_ with
    | true =>
      simp only [hdu, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    | false =>
    simp only [hdu, Bool.false_eq_true, ↓reduceIte] at h
    cases hdp : d.partial with
    | true =>
      simp only [hdp, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    | false =>
    simp only [hdp, Bool.false_eq_true, ↓reduceIte] at h
    cases shape1 with
    | none =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hBase
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    | some p =>
      rcases p with ⟨arity, shape2⟩
      change (if (d.params.len != arity) = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr p1 =>
        -- All `Sum.inr` returns from the `shape2` match carry `Err _`, contradicting `Ok ()`:
        have hErr : ∀ r1 t1', p1 = (r1, t1') → r1 ≠ core.result.Result.Ok () := by
          intro r1 t1' hEq
          cases shape2 with
          | Inductive np ni expected =>
            cases hdk : d.kind with
            | Inductive params indices ctors _ _ _ all _ _ =>
              simp only [hdk] at hs1
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              obtain ⟨bAll, _, hs1⟩ := bind_eq_ok hs1
              cases bAll with
              | true => simp only [↓reduceIte] at hs1; rw [hEq] at hs1; cases Result.ok_injective hs1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
            | _ =>
              simp only [hdk] at hs1
              iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
          | Constructor parent np nf =>
            cases hdk : d.kind with
            | Constructor induct params fields =>
              simp only [hdk] at hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              split at hs1
              · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
              · rw [hEq] at hs1; cases Result.ok_injective hs1
            | _ =>
              simp only [hdk] at hs1
              iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
          | Axiom =>
            cases hdk : d.kind with
            | Axiom => simp only [hdk] at hs1; rw [hEq] at hs1; cases Result.ok_injective hs1
            | _ =>
              simp only [hdk] at hs1
              iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); intro h0; cases h0
        have hp1 := hErr p1.1 p1.2 rfl
        cases Result.ok_injective h
        exact (hp1 rfl).elim
      | inl _ =>
        obtain ⟨⟨t1, u⟩, ht1, h⟩ := bind_eq_ok h
        have hEt1 : TermsPrivExt t t1 := by
          split at ht1
          · obtain ⟨_, _, ht1⟩ := bind_eq_ok ht1
            obtain ⟨⟨_, t2⟩, hlv, ht1⟩ := bind_eq_ok ht1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht1)
            exact terms_level_priv_ext hBase hlv
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht1)
            exact hBase
        obtain ⟨⟨t2, _⟩, htake, h⟩ := bind_eq_ok h
        unfold core.mem.take at htake
        obtain ⟨_, _, htake⟩ := bind_eq_ok htake
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htake)
        obtain ⟨s2, _, h⟩ := bind_eq_ok h
        obtain ⟨v, _, h⟩ := bind_eq_ok h
        obtain ⟨ck, hck, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, ck1⟩, hsig, h⟩ := bind_eq_ok h
        obtain ⟨⟨t3, _⟩, hparts, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold check.Checker.into_parts nbe.Engine.into_parts at hparts
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hparts)
        unfold check.Checker.new check.Checker.with_safety at hck
        obtain ⟨_, _, hck⟩ := bind_eq_ok hck
        obtain ⟨en, hen, hck⟩ := bind_eq_ok hck
        cases Result.ok_injective hck
        have hf := engine_new_fields hen
        have hCk0 : CheckerPrivExt t { en := en, gadgets := none } :=
          ⟨by rw [hf.1]; exact hEt1, fun _ hp => by rw [hf.2.2.2.2.2.2.1] at hp; cases hp⟩
        unfold builtins.check_signature at hsig
        obtain ⟨⟨rExp, ckExp⟩, hexp, hsig⟩ := bind_eq_ok hsig
        cases rExp with
        | Err _ => cases Result.ok_injective hsig
        | Ok val =>
          obtain ⟨b, _, hsig⟩ := bind_eq_ok hsig
          cases b with
          | true =>
            simp only [↓reduceIte] at hsig
            cases Result.ok_injective hsig
            exact (builtins_expected_type_priv_ext hCk0 hexp).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hsig
            iterate 5 obtain ⟨_, _, hsig⟩ := bind_eq_ok hsig
            cases Result.ok_injective hsig

/-! ### 3. `WorldExtends` and `Derives` Arena Restriction (`t₁ → t₀`) -/

private theorem staticWorld_level_eq_of_lt {t₀ t₁ : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {l : U32} (hl : l.val < arenaLen t₀.u.levels) :
    (staticWorld t₁ ev ctx kn).level l = (staticWorld t₀ ev ctx kn).level l := by
  obtain ⟨u, hu0⟩ := lvlEval_exists hlw0 l.val l rfl hl
  have hu1 : LvlEval (arenaCell t₁.u.levels) l u := hu0.mono hxL
  unfold staticWorld; dsimp only
  have h0 : ∃ u', LvlEval (arenaCell t₀.u.levels) l u' := ⟨u, hu0⟩
  have h1 : ∃ u', LvlEval (arenaCell t₁.u.levels) l u' := ⟨u, hu1⟩
  simp only [h0, h1, ↓reduceDIte]
  congr 1
  exact LvlEval.functional h1.choose_spec (h0.choose_spec.mono hxL)

/-- Extending `Terms` privately yields `WorldExtends` on `staticWorld`. -/
theorem staticWorld_extends_of_priv_ext {t₀ t₁ : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    {rows : U32 → Option env.Decl}
    (hExt : TermsPrivExt t₀ t₁)
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows) :
    WorldExtends (staticWorld t₀ ev ctx kn) (staticWorld t₁ ev ctx kn) := by
  have hxN := hExt.2.2.2.2.2.2.2.2.2.1
  have hxL := hExt.2.2.2.2.2.2.2.2.2.2
  refine
    { node := fun e nd h => hxN e.val nd h
      srcLevel := fun l u h => hxL l.val u h
      level := fun l u h => by
        have hlt : l.val < arenaLen t₀.u.levels := by
          unfold staticWorld at h; dsimp only at h
          split at h
          · rename_i hex; exact lvlEval_lt hlw0.mem hex.choose_spec
          · cases h
        rw [staticWorld_level_eq_of_lt hlw0 hxL hlt]; exact h
      decl := fun _ _ h => h
      known := rfl
      natOp := fun _ _ h => h
      authorized := fun n ⟨hnat, hauth⟩ =>
        ⟨hnat, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mpr hauth⟩ }

-- Every node handle occurring inside a `CVal` / `CHead` / `CEnv` lies below `N`.
mutual
def InBaseVal (N : Nat) : CVal → Prop
  | .sort _ => True
  | .nat _ => True
  | .unused => True
  | .str e => e.val < N
  | .lam d σ b => d.val < N ∧ b.val < N ∧ InBaseEnv N σ
  | .pi d σ b => d.val < N ∧ b.val < N ∧ InBaseEnv N σ
  | .lamType D σ b => InBaseVal N D ∧ b.val < N ∧ InBaseEnv N σ
  | .neutral h args => InBaseHead N h ∧ InBaseList N args

def InBaseHead (N : Nat) : CHead → Prop
  | .rigid _ ty => InBaseVal N ty
  | .loc _ _ ty v => InBaseVal N ty ∧ ∀ e, v = some e → e.val < N
  | .const _ _ _ => True
  | .proj _ _ recv => InBaseVal N recv

def InBaseEnv (N : Nat) : CEnv → Prop
  | .mk _ cs => InBaseOptList N cs

def InBaseList (N : Nat) : List CVal → Prop
  | [] => True
  | v :: vs => InBaseVal N v ∧ InBaseList N vs

def InBaseOptList (N : Nat) : List (Option CVal) → Prop
  | [] => True
  | none :: vs => InBaseOptList N vs
  | some v :: vs => InBaseVal N v ∧ InBaseOptList N vs
end

private theorem inBaseList_iff {N : Nat} : ∀ {xs : List CVal},
    InBaseList N xs ↔ ∀ a ∈ xs, InBaseVal N a
  | [] => ⟨fun _ _ h => (by cases h), fun _ => trivial⟩
  | v :: vs =>
    ⟨fun ⟨hv, hvs⟩ a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · exact inBaseList_iff.mp hvs a ha,
     fun h => ⟨h v (.head _), inBaseList_iff.mpr fun a ha => h a (.tail _ ha)⟩⟩

private theorem inBaseList_append {N : Nat} {xs ys : List CVal}
    (hx : InBaseList N xs) (hy : InBaseList N ys) : InBaseList N (xs ++ ys) :=
  inBaseList_iff.mpr fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact inBaseList_iff.mp hx a h
    · exact inBaseList_iff.mp hy a h

private theorem inBaseList_take {N : Nat} {xs : List CVal} (k : Nat) (hx : InBaseList N xs) :
    InBaseList N (xs.take k) :=
  inBaseList_iff.mpr fun a ha => inBaseList_iff.mp hx a (List.mem_of_mem_take ha)

private theorem inBaseList_drop {N : Nat} {xs : List CVal} (k : Nat) (hx : InBaseList N xs) :
    InBaseList N (xs.drop k) :=
  inBaseList_iff.mpr fun a ha => inBaseList_iff.mp hx a (List.mem_of_mem_drop ha)

private theorem inBaseOptList_get {N : Nat} : ∀ {cs : List (Option CVal)} {i : Nat} {v : CVal},
    InBaseOptList N cs → cs[i]? = some (some v) → InBaseVal N v
  | [], _, _, _, h => by simp at h
  | none :: _, 0, _, _, h => by simp at h
  | some w :: _, 0, _, ⟨hw, _⟩, h => by simp at h; subst h; exact hw
  | none :: cs, i + 1, v, hcs, h => inBaseOptList_get (cs := cs) (i := i) hcs (by simpa using h)
  | some _ :: cs, i + 1, v, ⟨_, hcs⟩, h => inBaseOptList_get (cs := cs) (i := i) hcs (by simpa using h)

private theorem inBaseEnv_cell {N : Nat} : ∀ {σ : CEnv} {i : Nat} {v : CVal},
    InBaseEnv N σ → σ.cell i = some v → InBaseVal N v
  | .mk _ cs, i, v, hcs, h => by
    unfold CEnv.cell CEnv.cells at h
    cases hg : cs[i]? with
    | none => rw [hg] at h; cases h
    | some o => rw [hg] at h; cases o <;> simp at h; subst h; exact inBaseOptList_get hcs hg

private theorem inBaseEnv_push {N : Nat} {σ : CEnv} {v : CVal}
    (hσ : InBaseEnv N σ) (hv : InBaseVal N v) : InBaseEnv N (σ.push v) := by
  cases σ with
  | mk s cs => exact ⟨hv, hσ⟩

private theorem inBaseEnv_of_isRoot {N : Nat} {σ : CEnv} {ps : List U32} {us : List Lvl}
    (h : σ.IsRoot ps us) : InBaseEnv N σ := by
  cases σ with
  | mk s cs =>
    have hc : cs = [] := h.1
    subst hc; trivial

private theorem inBaseEnv_restricts {N : Nat} {σ σ' : CEnv}
    (hσ : InBaseEnv N σ) (hr : σ'.Restricts σ) : InBaseEnv N σ' := by
  have hCell : ∀ i v, σ'.cell i = some v → InBaseVal N v := fun i v hc =>
    inBaseEnv_cell hσ (hr.2 i v hc)
  cases σ' with
  | mk s cs =>
    have goL : ∀ (ls : List (Option CVal)),
        (∀ (j : Nat) v, ls[j]? = some (some v) → InBaseVal N v) → InBaseOptList N ls := by
      intro ls
      induction ls with
      | nil => intro _; trivial
      | cons o ls ih =>
        intro h
        cases o with
        | none => exact ih (fun j v hj => h (j + 1) v hj)
        | some x => exact ⟨h 0 x rfl, ih (fun j v hj => h (j + 1) v hj)⟩
    exact goL cs (fun j v hj => hCell j v (by unfold CEnv.cell CEnv.cells; rw [hj]; rfl))

private def InBaseTag (N : Nat) : (k : TagKind) → k.Code → Prop
  | .val => InBaseVal N
  | .head => InBaseHead N
  | .spine => InBaseList N
  | .env => InBaseEnv N
  | .cells => InBaseOptList N

private theorem inBaseTag_tagRel {N : Nat} {P : U32 → nbe.Class → Prop}
    {k : TagKind} {c c' : k.Code} (hr : TagRel P k c c') : InBaseTag N k c → InBaseTag N k c' := by
  induction hr with
  | neutral _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | lam _ ih => intro ⟨ha, hb, hc⟩; exact ⟨ha, hb, ih hc⟩
  | pi _ ih => intro ⟨ha, hb, hc⟩; exact ⟨ha, hb, ih hc⟩
  | lamType _ _ ih1 ih2 => intro ⟨ha, hb, hc⟩; exact ⟨ih1 ha, hb, ih2 hc⟩
  | sort | nat | unused | const _ _ | nil | cellsNil => intro _; trivial
  | str => intro h; exact h
  | rigid _ ih | proj _ ih | env _ ih | none _ ih => intro h; exact ih h
  | loc _ ih => intro ⟨ha, hb⟩; exact ⟨ih ha, hb⟩
  | cons _ _ ih1 ih2 | some _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩

private theorem tagRel_imp {P Q : U32 → nbe.Class → Prop} (hPQ : ∀ n c, P n c → Q n c) :
    ∀ {k : TagKind} {c c' : k.Code}, TagRel P k c c' → TagRel Q k c c'
  | _, _, _, .neutral h1 h2 => .neutral (tagRel_imp hPQ h1) (tagRel_imp hPQ h2)
  | _, _, _, .lam h1 => .lam (tagRel_imp hPQ h1)
  | _, _, _, .pi h1 => .pi (tagRel_imp hPQ h1)
  | _, _, _, .lamType h1 h2 => .lamType (tagRel_imp hPQ h1) (tagRel_imp hPQ h2)
  | _, _, _, .sort => .sort
  | _, _, _, .nat => .nat
  | _, _, _, .str => .str
  | _, _, _, .unused => .unused
  | _, _, _, .rigid h1 => .rigid (tagRel_imp hPQ h1)
  | _, _, _, .loc h1 => .loc (tagRel_imp hPQ h1)
  | _, _, _, .const h1 h2 => .const (hPQ _ _ h1) (hPQ _ _ h2)
  | _, _, _, .proj h1 => .proj (tagRel_imp hPQ h1)
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (tagRel_imp hPQ h1) (tagRel_imp hPQ h2)
  | _, _, _, .env h1 => .env (tagRel_imp hPQ h1)
  | _, _, _, .cellsNil => .cellsNil
  | _, _, _, .none h1 => .none (tagRel_imp hPQ h1)
  | _, _, _, .some h1 h2 => .some (tagRel_imp hPQ h1) (tagRel_imp hPQ h2)

private theorem inBaseVal_tagVariant {N : Nat} {P : U32 → nbe.Class → Prop}
    {c c' : CVal} (h : TagVariant P c c') (hc : InBaseVal N c) : InBaseVal N c' :=
  inBaseTag_tagRel h hc

private theorem inBaseVal_bare {N : Nat} {h : CHead} (hh : InBaseHead N h) :
    InBaseVal N h.bare := by
  unfold CHead.bare; exact ⟨hh, trivial⟩

private theorem inBaseVal_snocApp {N : Nat} {c a : CVal}
    (hc : InBaseVal N c) (ha : InBaseVal N a) : InBaseVal N (c.snocApp a) := by
  unfold CVal.snocApp
  cases c with
  | neutral h args =>
    exact ⟨hc.1, inBaseList_append hc.2 ⟨ha, trivial⟩⟩
  | sort _ | nat _ | unused | str _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => exact hc

private theorem inBaseVal_rigidVar {N k : Nat} {ty : CVal} (h : InBaseVal N ty) :
    InBaseVal N (.rigidVar k ty) := ⟨h, trivial⟩

private theorem inBaseVal_natPredV {N : Nat} {W : Nbe.World}
    {x px : CVal} (h : NatPredV W x px) (hx : InBaseVal N x) : InBaseVal N px := by
  cases x with
  | nat k =>
    cases k with
    | zero => exact False.elim h
    | succ _ => rw [h]; trivial
  | neutral hd sp =>
    cases hd with
    | const _ _ cls =>
      cases cls with
      | Constructor =>
        cases sp with
        | nil => exact False.elim h
        | cons a tl =>
          cases tl with
          | nil => rw [h.2]; exact hx.2.1
          | cons _ _ => exact False.elim h
      | _ => exact False.elim h
    | _ => exact False.elim h
  | _ => exact False.elim h

/-- Context locals have handles `< N`. -/
def LocalsInBase (N : Nat) (Δ : Ctx) : Prop :=
  ∀ lid l, Δ.locals lid = some l → InBaseVal N l.ty ∧ ∀ e, l.value = some e → e.val < N

private theorem localsInBase_rescope {N : Nat} {Δ : Ctx} {ps : List U32} {sc : Nat} {u p : Bool}
    (h : LocalsInBase N Δ) : LocalsInBase N (Δ.rescope ps sc u p) := h

/-- Input positions of a `Form` lie in `t₀` (`< N`). -/
def FormInBase (N : Nat) : Form → Prop
  | .eval σ e _ => InBaseEnv N σ ∧ e.val < N
  | .apply f a _ => InBaseVal N f ∧ InBaseVal N a
  | .applySpine f args _ => InBaseVal N f ∧ InBaseList N args
  | .project s _ _ _ => InBaseVal N s
  | .strList _ _ _ => True
  | .strCtor s _ => InBaseVal N s
  | .stringType _ s _ => InBaseVal N s
  | .asNat v _ => InBaseVal N v
  | .whnf v _ => InBaseVal N v
  | .step v _ => InBaseVal N v
  | .iotaK _ _ _ m _ => InBaseVal N m
  | .iotaEta _ m _ => InBaseVal N m
  | .iotaLit m _ => InBaseVal N m
  | .iotaCheck _ _ _ _ pre m => InBaseList N pre ∧ InBaseVal N m
  | .quotCheck _ _ pre m => InBaseList N pre ∧ InBaseVal N m
  | .kCtor _ _ m _ => InBaseVal N m
  | .structEta _ m _ => InBaseVal N m
  | .etaProp ty _ _ targs _ => InBaseVal N ty ∧ InBaseList N targs
  | .etaFields m _ _ _ acc _ => InBaseVal N m ∧ InBaseVal N acc
  | .proofOnly _ _ targs => InBaseList N targs
  | .fieldsProofs T => InBaseVal N T
  | .instMany T args _ => InBaseVal N T ∧ InBaseList N args
  | .majorPremise _ _ pre _ => InBaseList N pre
  | .sameFamily a e => InBaseVal N a ∧ InBaseVal N e
  | .convArgs xs ys => InBaseList N xs ∧ InBaseList N ys
  | .conv x y => InBaseVal N x ∧ InBaseVal N y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      d₁.val < N ∧ InBaseEnv N σ₁ ∧ b₁.val < N ∧ d₂.val < N ∧ InBaseEnv N σ₂ ∧ b₂.val < N ∧ InBaseVal N dx
  | .cong x y => InBaseVal N x ∧ InBaseVal N y
  | .congBody x y => InBaseVal N x ∧ InBaseVal N y
  | .congArgs xs ys => InBaseList N xs ∧ InBaseList N ys
  | .spines h xs ys => InBaseHead N h ∧ InBaseList N xs ∧ InBaseList N ys
  | .sigArg _ _ => True
  | .teleArg T _ _ => InBaseVal N T
  | .etaConv x y => InBaseVal N x ∧ InBaseVal N y
  | .etaConvFields x _ _ args => InBaseVal N x ∧ InBaseList N args
  | .dom v _ => InBaseVal N v
  | .constType _ _ _ => True
  | .headTy _ h _ => InBaseHead N h
  | .infer _ σ e _ => InBaseEnv N σ ∧ e.val < N
  | .vtype _ v _ => InBaseVal N v
  | .inst p a _ => InBaseVal N p ∧ InBaseVal N a
  | .spine _ c T args _ => InBaseVal N c ∧ InBaseVal N T ∧ InBaseList N args
  | .level T _ => InBaseVal N T
  | .isProp T _ => InBaseVal N T
  | .propGuard _ D => InBaseVal N D
  | .projProp _ st _ => InBaseVal N st
  | .projType _ s st _ _ _ => InBaseVal N s ∧ InBaseVal N st
  | .projFields s _ _ _ _ T _ => InBaseVal N s ∧ InBaseVal N T
  | .checkValue _ σ v t => InBaseEnv N σ ∧ v.val < N ∧ t.val < N

/-- Output positions of a `Form` lie in `t₀` (`< N`). -/
def FormOutInBase (N : Nat) : Form → Prop
  | .eval _ _ v => InBaseVal N v
  | .apply _ _ r => InBaseVal N r
  | .applySpine _ _ r => InBaseVal N r
  | .project _ _ _ r => InBaseVal N r
  | .strList _ _ r => InBaseVal N r
  | .strCtor _ r => InBaseVal N r
  | .stringType _ _ τ => InBaseVal N τ
  | .whnf _ r => InBaseVal N r
  | .step _ r => InBaseVal N r
  | .iotaK _ _ _ _ m' => InBaseVal N m'
  | .iotaEta _ _ m' => InBaseVal N m'
  | .iotaLit _ m' => InBaseVal N m'
  | .kCtor _ _ _ c => InBaseVal N c
  | .structEta _ _ r => InBaseVal N r
  | .etaFields _ _ _ _ _ r => InBaseVal N r
  | .instMany _ _ R => InBaseVal N R
  | .majorPremise _ _ _ D => InBaseVal N D
  | .dom _ D => InBaseVal N D
  | .constType _ _ T => InBaseVal N T
  | .headTy _ _ τ => InBaseVal N τ
  | .infer _ _ _ τ => InBaseVal N τ
  | .vtype _ _ τ => InBaseVal N τ
  | .inst _ _ τ => InBaseVal N τ
  | .spine _ _ _ _ τ => InBaseVal N τ
  | .projType _ _ _ _ _ τ => InBaseVal N τ
  | .projFields _ _ _ _ _ _ R => InBaseVal N R
  | _ => True

private theorem children_lt_of_storeOK {t : term.Terms} (hok : StoreOK t.u.levels t.scope)
    {e : U32} {nd : expr_ast.Node} (hc : arenaCell t.scope.nodes e.val = some nd) :
    match nd with
    | .App f a => f.val < arenaLen t.scope.nodes ∧ a.val < arenaLen t.scope.nodes
    | .Lam d b => d.val < arenaLen t.scope.nodes ∧ b.val < arenaLen t.scope.nodes
    | .Pi d b => d.val < arenaLen t.scope.nodes ∧ b.val < arenaLen t.scope.nodes
    | .Let ty v b => ty.val < arenaLen t.scope.nodes ∧ v.val < arenaLen t.scope.nodes ∧ b.val < arenaLen t.scope.nodes
    | .Proj _ _ s => s.val < arenaLen t.scope.nodes
    | _ => True := by
  have hlt := arenaCell_some_lt hok.terms.nodesWF hc
  obtain ⟨raw, hraw⟩ := hok.terms.decodes e hlt
  cases hraw with
  | app hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.nodesWF hf, rawTermDenotes_lt hok.terms.nodesWF ha⟩
  | lam hc' hd hb => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.nodesWF hd, rawTermDenotes_lt hok.terms.nodesWF hb⟩
  | pi hc' hd hb => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.nodesWF hd, rawTermDenotes_lt hok.terms.nodesWF hb⟩
  | letE hc' ht hv hb =>
    rw [hc] at hc'; cases hc'
    exact ⟨rawTermDenotes_lt hok.terms.nodesWF ht, rawTermDenotes_lt hok.terms.nodesWF hv, rawTermDenotes_lt hok.terms.nodesWF hb⟩
  | proj hc' hs => rw [hc] at hc'; cases hc'; exact rawTermDenotes_lt hok.terms.nodesWF hs
  | bound hc' | free hc' | sort hc' | const hc' | natLit hc' | strLit hc' => rw [hc] at hc'; cases hc'; trivial

private theorem node_down {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known}
    (hwf0 : InMemoryArenaWF t₀.scope.nodes) (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {e : U32} {nd : expr_ast.Node} (he : e.val < arenaLen t₀.scope.nodes)
    (h1 : (staticWorld t₁ ev ctx kn).node e = some nd) :
    (staticWorld t₀ ev ctx kn).node e = some nd := by
  obtain ⟨nd0, h0⟩ := arenaCell_of_lt hwf0 he
  have h1' := hxN e.val nd0 h0
  change arenaCell t₁.scope.nodes e.val = some nd at h1
  rw [h1'] at h1; cases h1; exact h0

private theorem srcLevel_down {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known}
    (hwf0 : InMemoryArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {l : U32} {u : level_ast.Univ} (hl : l.val < arenaLen t₀.u.levels)
    (h1 : (staticWorld t₁ ev ctx kn).srcLevel l = some u) :
    (staticWorld t₀ ev ctx kn).srcLevel l = some u := by
  obtain ⟨u0, h0⟩ := arenaCell_of_lt hwf0 hl
  have h1' := hxL l.val u0 h0
  change arenaCell t₁.u.levels l.val = some u at h1
  rw [h1'] at h1; cases h1; exact h0

private theorem levelUsesOnly_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {ps : List U32} {l : U32} (h : (staticWorld t₁ ev ctx kn).LevelUsesOnly l ps)
    (hl : l.val < arenaLen t₀.u.levels) :
    (staticWorld t₀ ev ctx kn).LevelUsesOnly l ps := by
  induction h with
  | zero hc => exact .zero (srcLevel_down hlw0.mem hxL hl hc)
  | param hc hp => exact .param (srcLevel_down hlw0.mem hxL hl hc) hp
  | succ hc _ ih =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    have hear : _ < _ := hlw0.earlier _ _ hc0
    exact .succ hc0 (ih (by omega))
  | max hc _ _ iha ihb =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    obtain ⟨ha, hb⟩ : _ ∧ _ := hlw0.earlier _ _ hc0
    exact .max hc0 (iha (by omega)) (ihb (by omega))
  | imax hc _ _ iha ihb =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    obtain ⟨ha, hb⟩ : _ ∧ _ := hlw0.earlier _ _ hc0
    exact .imax hc0 (iha (by omega)) (ihb (by omega))

private theorem args_down {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    (hus : ∀ l ∈ UniverseArgs.toList us, l.val < arenaLen t₀.u.levels)
    (h : (staticWorld t₁ ev ctx kn).args us = some ls) :
    (staticWorld t₀ ev ctx kn).args us = some ls := by
  unfold World.args at h ⊢
  have go : ∀ (xs : List U32) (ys : List Lvl),
      (∀ l ∈ xs, l.val < arenaLen t₀.u.levels) →
      xs.mapM (staticWorld t₁ ev ctx kn).level = some ys →
      xs.mapM (staticWorld t₀ ev ctx kn).level = some ys := by
    intro xs
    induction xs with
    | nil => intro ys _ h; exact h
    | cons x xs ih =>
      intro ys hxs h
      rw [List.mapM_cons] at h ⊢
      rw [staticWorld_level_eq_of_lt hlw0 hxL (hxs x (.head _))] at h
      cases hx : (staticWorld t₀ ev ctx kn).level x with
      | none => simp [hx] at h
      | some u =>
        cases hr : xs.mapM (staticWorld t₁ ev ctx kn).level with
        | none => simp [hx, hr] at h
        | some us' =>
          simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          rw [ih us' (fun l hl => hxs l (.tail _ hl)) hr]; rfl
  exact go _ _ hus h

private theorem avoids_iff_of_lt {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {e : U32} {i : Nat} (he : e.val < arenaLen t₀.scope.nodes) :
    Avoids (staticWorld t₀ ev ctx kn) e i ↔ Avoids (staticWorld t₁ ev ctx kn) e i := by
  constructor
  · intro h
    induction h with
    | bound hc hne => exact .bound (hxN _ _ hc) hne
    | free hc => exact .free (hxN _ _ hc)
    | sort hc => exact .sort (hxN _ _ hc)
    | const hc => exact .const (hxN _ _ hc)
    | nat hc => exact .nat (hxN _ _ hc)
    | str hc => exact .str (hxN _ _ hc)
    | app hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .app (hxN _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | lam hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .lam (hxN _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | pi hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .pi (hxN _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | letE hc _ _ _ ih1 ih2 ih3 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .letE (hxN _ _ hc) (ih1 hch.1) (ih2 hch.2.1) (ih3 hch.2.2)
    | proj hc _ ih =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .proj (hxN _ _ hc) (ih hch)
  · intro h
    induction h with
    | bound hc hne => exact .bound (node_down hok0.terms.nodesWF hxN he hc) hne
    | free hc => exact .free (node_down hok0.terms.nodesWF hxN he hc)
    | sort hc => exact .sort (node_down hok0.terms.nodesWF hxN he hc)
    | const hc => exact .const (node_down hok0.terms.nodesWF hxN he hc)
    | nat hc => exact .nat (node_down hok0.terms.nodesWF hxN he hc)
    | str hc => exact .str (node_down hok0.terms.nodesWF hxN he hc)
    | app hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms.nodesWF hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .app hc0 (ih1 hch.1) (ih2 hch.2)
    | lam hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms.nodesWF hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .lam hc0 (ih1 hch.1) (ih2 hch.2)
    | pi hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms.nodesWF hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .pi hc0 (ih1 hch.1) (ih2 hch.2)
    | letE hc _ _ _ ih1 ih2 ih3 =>
      have hc0 := node_down hok0.terms.nodesWF hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .letE hc0 (ih1 hch.1) (ih2 hch.2.1) (ih3 hch.2.2)
    | proj hc _ ih =>
      have hc0 := node_down hok0.terms.nodesWF hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .proj hc0 (ih hch)

private theorem lamsTo_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {e b : U32} {k : Nat} (h : LamsTo (staticWorld t₁ ev ctx kn) e k b)
    (he : e.val < arenaLen t₀.scope.nodes) :
    LamsTo (staticWorld t₀ ev ctx kn) e k b ∧ b.val < arenaLen t₀.scope.nodes := by
  induction h with
  | zero => exact ⟨.zero, he⟩
  | succ hc _ ih =>
    have hc0 := node_down hok0.terms.nodesWF hxN he hc
    have hch := children_lt_of_storeOK hok0 hc0
    obtain ⟨hl, hb⟩ := ih hch.2
    exact ⟨.succ hc0 hl, hb⟩

private theorem pisTo_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {e b : U32} {k : Nat} (h : PisTo (staticWorld t₁ ev ctx kn) e k b)
    (he : e.val < arenaLen t₀.scope.nodes) :
    PisTo (staticWorld t₀ ev ctx kn) e k b ∧ b.val < arenaLen t₀.scope.nodes := by
  induction h with
  | zero => exact ⟨.zero, he⟩
  | succ hc _ ih =>
    have hc0 := node_down hok0.terms.nodesWF hxN he hc
    have hch := children_lt_of_storeOK hok0 hc0
    obtain ⟨hl, hb⟩ := ih hch.2
    exact ⟨.succ hc0 hl, hb⟩

private theorem decl_to_rows {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ r : env.Decl, rows n = some r ∧ d = declInfo r := by
  unfold staticWorld at hd; dsimp only at hd
  split at hd
  · rename_i hex
    cases Option.some.inj hd
    have hspec := hex.choose_spec
    obtain ⟨r, hg, hs⟩ := bind_eq_ok hspec
    cases r with
    | Ok v =>
      have hv := core.result.Result.Ok.inj (Result.ok_injective hs)
      subst hv
      exact ⟨hex.choose, (env_get_rows hE.table n hex.choose).mp hg, rfl⟩
    | Err _ => obtain ⟨_, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
  · cases hd

/-- Downward arena restriction for `AbsentArg` when `t₁` extends `t₀` on `nodes`. -/
theorem absentArg_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n : U32} {i : Nat} (h : AbsentArg (staticWorld t₁ ev ctx kn) n i) :
    AbsentArg (staticWorld t₀ ev ctx kn) n i := by
  obtain ⟨d, val, hints, k, body, t, dom, rest, hd, hdk, hsafe, hlams, hik, havB, hpis, hpi, havR⟩ := h
  have hd0 : (staticWorld t₀ ev ctx kn).decl n = some d := hd
  have hDeclTyLt : d.ty.val < arenaLen t₀.scope.nodes := by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd0
    obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
    exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  have hDeclValLt : val.val < arenaLen t₀.scope.nodes := by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd0
    obtain ⟨raw, hraw, _⟩ := hE0.valueClosed n r val hints hr hdk
    exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  obtain ⟨hlams0, hbodLt⟩ := lamsTo_down hok0 hxN hlams hDeclValLt
  obtain ⟨hpis0, htLt⟩ := pisTo_down hok0 hxN hpis hDeclTyLt
  have hpi0 := node_down hok0.terms.nodesWF hxN htLt hpi
  have hch := children_lt_of_storeOK hok0 hpi0
  exact ⟨d, val, hints, k, body, t, dom, rest, hd0, hdk, hsafe, hlams0, hik,
    (avoids_iff_of_lt hok0 hxN hbodLt).mpr havB, hpis0, hpi0, (avoids_iff_of_lt hok0 hxN hch.2).mpr havR⟩

private theorem derives_restrict_core {W₁ : Nbe.World}
    {nd₀ : U32 → Option expr_ast.Node}
    {sl₀ : U32 → Option level_ast.Univ}
    {lv₀ : U32 → Option Lvl} {N L : Nat}
    (hNodeDown : ∀ {e nd}, e.val < N → W₁.node e = some nd → nd₀ e = some nd)
    (hChildren : ∀ {e nd}, nd₀ e = some nd →
      match nd with
      | .App f a => f.val < N ∧ a.val < N
      | .Lam d b => d.val < N ∧ b.val < N
      | .Pi d b => d.val < N ∧ b.val < N
      | .Let ty v b => ty.val < N ∧ v.val < N ∧ b.val < N
      | .Proj _ _ s => s.val < N
      | _ => True)
    (hSortLvl : ∀ {e l}, nd₀ e = some (.«Sort» l) → l.val < L)
    (hConstLvls : ∀ {e n us}, nd₀ e = some (.Const n us) → ∀ j ∈ UniverseArgs.toList us, j.val < L)
    (hLvlDown : ∀ {l}, l.val < L → W₁.level l = lv₀ l)
    (hArgsDown : ∀ {us ls}, (∀ j ∈ UniverseArgs.toList us, j.val < L) →
      W₁.args us = some ls → ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).args us = some ls)
    (hLvlUsesDown : ∀ {l ps}, W₁.LevelUsesOnly l ps → l.val < L →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).LevelUsesOnly l ps)
    (hDeclTyLt : ∀ n d, W₁.decl n = some d → d.ty.val < N)
    (hDeclValLt : ∀ n d val hints, W₁.decl n = some d → d.kind = .Definition val hints → val.val < N)
    (hDeclRhsLt : ∀ n d np ni nm nmin rules k ind rule, W₁.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → rule ∈ rules.val → rule.rhs.val < N)
    (hDeclResLt : ∀ n d np ni ctors rec refl nst all res idx, W₁.decl n = some d →
      d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < L)
    (hAgreeDown : ∀ e σ σ', e.val < N → Agree W₁ e σ σ' →
      Agree ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) e σ σ')
    (hPiAvoidsDown : ∀ P, InBaseVal N P → PiAvoids W₁ P →
      PiAvoids ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) P)
    (hSameClosureDown : ∀ x y, InBaseVal N x → InBaseVal N y → SameClosure W₁ x y →
      SameClosure ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) x y)
    (hStrWrapDown : ∀ ol, W₁.StringWrapper ol →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).StringWrapper ol)
    (hStrSchemaDown : ∀ e, e.val < N → W₁.StringTypeSchema e →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).StringTypeSchema e)
    (hNeverZeroDown : ∀ n, NeverZeroOwner W₁ n →
      NeverZeroOwner ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n)
    (hProjOwnerDown : ∀ n b, ProjectionOwnerSort W₁ n b →
      ProjectionOwnerSort ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n b)
    (hAbsentDown : ∀ n i, AbsentArg W₁ n i →
      AbsentArg ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n i) :
    ∀ {Δ : Ctx} {f : Form},
      Derives W₁ Δ f → LocalsInBase N Δ → FormInBase N f →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) Δ f ∧ FormOutInBase N f := by
  let W₀ : Nbe.World := { W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }
  have hAuthEq : W₁.authorized = W₀.authorized := rfl
  have hClassIsEq : ∀ n c, W₁.ClassIs n c → W₀.ClassIs n c := fun _ _ h => h
  have hClassFitsEq : ∀ n c, W₁.ClassFits n c → W₀.ClassFits n c := fun _ _ h => h
  have hKnownP : ∀ k n, W₁.Known k n → W₀.Known k n := fun _ _ h => h
  have hNamedP : ∀ n ls v, W₁.Named n ls v → W₀.Named n ls v ∧ InBaseVal N v := by
    intro n ls v ⟨c, hf, hv⟩
    exact ⟨⟨c, hf, hv⟩, by rw [hv]; exact ⟨trivial, trivial⟩⟩
  have hResSafeP : ∀ k n, W₁.ReservedSafe k n → W₀.ReservedSafe k n := fun _ _ h => h
  have hNatCtorP : ∀ k c, NatCtor W₁ k c → NatCtor W₀ k c ∧ InBaseVal N c := by
    intro k c h
    cases k with
    | zero =>
      obtain ⟨z, hr, hn⟩ := h
      obtain ⟨hn0, hb⟩ := hNamedP _ _ _ hn
      exact ⟨⟨z, hr, hn0⟩, hb⟩
    | succ k' =>
      obtain ⟨s, hr, cls, hf, hc⟩ := h
      exact ⟨⟨s, hr, cls, hf, hc⟩, by rw [hc]; exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  have hNatResP : ∀ op x y r, NativeResult W₁ op x y r → NativeResult W₀ op x y r ∧ InBaseVal N r := by
    intro op x y r h
    cases op with
    | Beq =>
      unfold NativeResult at h ⊢
      by_cases hcmp : (x == y) = true
      · simp only [hcmp] at h ⊢
        obtain ⟨b, hr, hn⟩ := h; obtain ⟨hn0, hb⟩ := hNamedP _ _ _ hn; exact ⟨⟨b, hr, hn0⟩, hb⟩
      · simp only [hcmp] at h ⊢
        obtain ⟨b, hr, hn⟩ := h; obtain ⟨hn0, hb⟩ := hNamedP _ _ _ hn; exact ⟨⟨b, hr, hn0⟩, hb⟩
    | Ble =>
      unfold NativeResult at h ⊢
      by_cases hcmp : x ≤ y
      · simp only [hcmp, ↓reduceIte] at h ⊢
        obtain ⟨b, hr, hn⟩ := h; obtain ⟨hn0, hb⟩ := hNamedP _ _ _ hn; exact ⟨⟨b, hr, hn0⟩, hb⟩
      · simp only [hcmp, ↓reduceIte] at h ⊢
        obtain ⟨b, hr, hn⟩ := h; obtain ⟨hn0, hb⟩ := hNamedP _ _ _ hn; exact ⟨⟨b, hr, hn0⟩, hb⟩
    | _ => exact ⟨h, by rw [h]; trivial⟩
  have hSameHeadDown : ∀ hx hy, SameHead W₁ hx hy → SameHead W₀ hx hy := fun _ _ h => h
  have hNeutralAppDown : ∀ h args a, NeutralApplication W₁ h args a → NeutralApplication W₀ h args a :=
    fun _ _ _ h => h
  -- Main structural induction over `Derives W₁ Δ f`:
  intro Δ f hDer
  induction hDer with
  | bound h1 h2 =>
    intro _ ⟨hσ, he⟩
    exact ⟨.bound (hNodeDown he h1) h2, inBaseEnv_cell hσ h2⟩
  | free h1 h2 h3 =>
    intro hLoc ⟨_, he⟩
    obtain ⟨hty, hval⟩ := hLoc _ _ h2
    exact ⟨.free (hNodeDown he h1) h2 h3, ⟨⟨hty, hval⟩, trivial⟩⟩
  | sort h1 h2 h3 =>
    intro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    have hlvLt : _ < L := hSortLvl h10
    exact ⟨.sort h10 (by change lv₀ _ = _; rw [← hLvlDown hlvLt]; exact h2) h3, by rw [h3]; trivial⟩
  | const h1 h2 h3 h4 =>
    intro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    exact ⟨.const h10 (hArgsDown (hConstLvls h10) h2) (hClassFitsEq _ _ h3) h4,
      by rw [h4]; exact ⟨trivial, trivial⟩⟩
  | nat h1 =>
    intro _ ⟨_, he⟩; exact ⟨.nat (hNodeDown he h1), trivial⟩
  | str h1 =>
    intro _ ⟨_, he⟩; exact ⟨.str (hNodeDown he h1), he⟩
  | lam h1 h2 h3 =>
    intro _ ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    exact ⟨.lam h10 (hAgreeDown _ _ _ he h2) h3, ⟨hch.1, hch.2, inBaseEnv_restricts hσ h3⟩⟩
  | pi h1 h2 h3 =>
    intro _ ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    exact ⟨.pi h10 (hAgreeDown _ _ _ he h2) h3, ⟨hch.1, hch.2, inBaseEnv_restricts hσ h3⟩⟩
  | app h1 _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hσ, hch.2⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o1, o2⟩
    exact ⟨.app h10 d1 d2 d3, o3⟩
  | letE h1 _ _ ih1 ih2 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.2.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨inBaseEnv_push hσ o1, hch.2.2⟩
    exact ⟨.letE h10 d1 d2, o2⟩
  | proj h1 _ _ ih1 ih2 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.proj h10 d1 d2, o2⟩
  | beta _ ih =>
    intro hLoc ⟨hf, ha⟩
    obtain ⟨d1, o1⟩ := ih hLoc ⟨inBaseEnv_push hf.2.2 ha, hf.2.1⟩
    exact ⟨.beta d1, o1⟩
  | succLit h1 => intro _ _; exact ⟨.succLit h1, trivial⟩
  | neutralApp h1 =>
    intro _ ⟨hf, ha⟩
    exact ⟨.neutralApp (hNeutralAppDown _ _ _ h1), ⟨hf.1, inBaseList_append hf.2 ⟨ha, trivial⟩⟩⟩
  | applySpineNil => intro _ ⟨hf, _⟩; exact ⟨.applySpineNil, hf⟩
  | applySpineCons _ _ ih1 ih2 =>
    intro hLoc ⟨hf, ha, hargs⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hf, ha⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, hargs⟩
    exact ⟨.applySpineCons d1 d2, o2⟩
  | ctorProjNever h1 h2 h3 h4 h5 =>
    intro _ hs
    exact ⟨.ctorProjNever h1 h2 h3 h4 (hNeverZeroDown _ h5),
      inBaseList_iff.mp hs.2 _ (List.mem_of_getElem? h4)⟩
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    intro hLoc hs
    obtain ⟨d1, o1⟩ := ih1 (localsInBase_rescope hLoc) hs
    obtain ⟨d2, _⟩ := ih2 (localsInBase_rescope hLoc) ⟨hs, o1⟩
    exact ⟨.ctorProjChecked h1 h2 h3 h4 d1 d2, inBaseList_iff.mp hs.2 _ (List.mem_of_getElem? h4)⟩
  | neutralProj h1 => intro _ hs; exact ⟨.neutralProj h1, ⟨hs, trivial⟩⟩
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc hs
    obtain ⟨d1, o1⟩ := ih1 hLoc hs
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    exact ⟨.strProj d1 d2 d3, o3⟩
  | strNil h1 h2 h3 h4 h5 h6 h7 _ h9 ih1 ih2 =>
    intro hLoc _
    obtain ⟨hn6, hb6⟩ := hNamedP _ _ _ h6
    obtain ⟨hn7, hb7⟩ := hNamedP _ _ _ h7
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hb7, hb6⟩
    exact ⟨.strNil (hKnownP _ _ h1) (hKnownP _ _ h2) h3 h4 (hKnownP _ _ h5) hn6 hn7 d1
      (fun hc => (ih2 hc hLoc o1).1), o1⟩
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc _
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    obtain ⟨hn5, hb5⟩ := hNamedP _ _ _ h5
    obtain ⟨hn6, hb6⟩ := hNamedP _ _ _ h6
    obtain ⟨hn7, hb7⟩ := hNamedP _ _ _ h7
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hb6, hb5⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hb7, trivial⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o2, o3⟩
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨o4, o1⟩
    exact ⟨.strCons d1 (hKnownP _ _ h2) (hKnownP _ _ h3) (hKnownP _ _ h4) hn5 hn6 hn7 d2 d3 d4 d5
      (fun hc => (ih6 hc hLoc o5).1), o5⟩
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    intro hLoc he
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    obtain ⟨hn4, hb4⟩ := hNamedP _ _ _ h4
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hb4, o1⟩
    exact ⟨.strCtor (hNodeDown he h1) d1 (hStrWrapDown _ h3) hn4 d2, o2⟩
  | stringIO h1 h2 =>
    intro _ _; obtain ⟨hn2, hb2⟩ := hNamedP _ _ _ h2; exact ⟨.stringIO (hKnownP _ _ h1) hn2, hb2⟩
  | stringFullSchema h1 h2 h3 =>
    intro _ he; obtain ⟨hn2, hb2⟩ := hNamedP _ _ _ h2
    exact ⟨.stringFullSchema (hKnownP _ _ h1) hn2 (hStrSchemaDown _ he h3), hb2⟩
  | stringFull h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ h12 h13 ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc he
    obtain ⟨hn3, hb3⟩ := hNamedP _ _ _ h3
    obtain ⟨hn9, hb9⟩ := hNamedP _ _ _ h9
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hb9, o1⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    exact ⟨.stringFull (hNodeDown he h1) (hKnownP _ _ h2) hn3 h4 h5 h6
      d1 (hKnownP _ _ h8) hn9 d2 d3
      (fun ht => (ih4 ht hLoc ⟨o3, hb3⟩).1) (fun hf => (ih5 hf hLoc ⟨hb3, o3⟩).1), hb3⟩
  | asNatLit _ ih => intro hLoc hv; exact ⟨.asNatLit (ih hLoc hv).1, trivial⟩
  | asNatZero _ h2 ih => intro hLoc hv; exact ⟨.asNatZero (ih hLoc hv).1 (hResSafeP _ _ h2), trivial⟩
  | asNatSucc _ h2 _ ih1 ih2 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc hv
    exact ⟨.asNatSucc d1 (hResSafeP _ _ h2) (ih2 hLoc o1.2.1).1, trivial⟩
  | whnfRefl => intro _ hv; exact ⟨.whnfRefl, hv⟩
  | whnfStep _ _ ih1 ih2 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc hv
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.whnfStep d1 d2, o2⟩
  | stepLocal _ _ h3 ih1 ih2 =>
    intro hLoc hv
    obtain ⟨_, hval⟩ := hLoc _ _ h3
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨trivial, hval _ rfl⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, hv.2⟩
    exact ⟨.stepLocal d1 d2 h3, o2⟩
  | stepProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc hv.1
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o2, hv.2⟩
    exact ⟨.stepProj d1 d2 d3, o3⟩
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    intro hLoc hv
    obtain ⟨d1, _⟩ := ih1 hLoc hv.2.1
    obtain ⟨d2, _⟩ := ih2 hLoc hv.2.2.1
    obtain ⟨h60, o6⟩ := hNatResP _ _ _ _ h6
    exact ⟨.stepNative (hClassIsEq _ _ h1) h2 (by rw [← hAuthEq]; exact h3) d1 d2 h60, o6⟩
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    intro hLoc hv
    have hvalLt := hDeclValLt _ _ _ _ h1 h2
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h5
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ0, hvalLt⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, hv.2⟩
    exact ⟨.stepDelta h1 h2 h3 h4 h5 d1 d2, o2⟩
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc hv
    have hm0 := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h4)
    obtain ⟨d1, o1⟩ := ih1 hLoc hm0
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc o3
    obtain ⟨d5, _⟩ := ih5 hLoc ⟨inBaseList_take _ hv.2, o4⟩
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h15
    have hrhsLt := hDeclRhsLt _ _ _ _ _ _ _ _ _ _ h1 h2 (List.mem_of_find?_eq_some h9)
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hσ0, hrhsLt⟩
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨o6, inBaseList_append (inBaseList_append (inBaseList_take _ hv.2)
      (inBaseList_drop _ o4.2)) (inBaseList_drop _ hv.2)⟩
    exact ⟨.stepIota h1 h2 h3 h4 d1 d2 d3 d4 h9 h10 h11 h12 h13 d5 h15 d6 d7, o7⟩
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro hLoc hv
    have hm0 := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h3)
    obtain ⟨d1, o1⟩ := ih1 hLoc hm0
    obtain ⟨d2, _⟩ := ih2 hLoc ⟨inBaseList_take _ hv.2, o1⟩
    have hf := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h6)
    have hrep := o1.2.2.2.1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hf, hrep⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o3, inBaseList_drop _ hv.2⟩
    exact ⟨.stepQuot h1 (hClassIsEq _ _ h2) h3 d1 d2 h6 d3 d4 (hClassIsEq _ _ h9), o4⟩
  | iotaPlain => intro _ hm; exact ⟨.iotaPlain, hm⟩
  | iotaKLike _ ih => intro hLoc hm; obtain ⟨d, o⟩ := ih hLoc hm; exact ⟨.iotaKLike d, o⟩
  | etaSame => intro _ hm; exact ⟨.etaSame, hm⟩
  | etaExpand h1 _ ih => intro hLoc hm; obtain ⟨d, o⟩ := ih hLoc hm; exact ⟨.etaExpand h1 d, o⟩
  | litSame => intro _ hm; exact ⟨.litSame, hm⟩
  | litNat h1 => intro _ _; obtain ⟨h10, o1⟩ := hNatCtorP _ _ h1; exact ⟨.litNat h10, o1⟩
  | litStr _ _ ih1 ih2 =>
    intro hLoc hm
    obtain ⟨d1, o1⟩ := ih1 hLoc hm
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.litStr d1 d2, o2⟩
  | checkK => intro _ _; exact ⟨.checkK, trivial⟩
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hpre, hm⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hpre
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, _⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc o1
    obtain ⟨d5, _⟩ := ih5 hLoc ⟨inBaseList_take _ hm.2, inBaseList_take _ o4.2⟩
    exact ⟨.checkPositive d1 d2 d3 h4 h5 h6 h7 d4 h9 d5, trivial⟩
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hpre, hm⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hpre
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, _⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 (localsInBase_rescope hLoc) hm
    obtain ⟨d5, _⟩ := ih5 hLoc ⟨o4, o1⟩
    exact ⟨.checkFamily d1 d2 d3 d4 d5, trivial⟩
  | quotPositive h1 h2 h3 _ ih =>
    intro hLoc ⟨hpre, hm⟩
    have ha := inBaseList_iff.mp hpre _ (List.mem_of_getElem? h2)
    have hrel := inBaseList_iff.mp hpre _ (List.mem_of_getElem? h3)
    obtain ⟨d, _⟩ := ih hLoc ⟨⟨hm.2.1, hm.2.2.1, trivial⟩, ⟨ha, hrel, trivial⟩⟩
    exact ⟨.quotPositive h1 h2 h3 d, trivial⟩
  | quotFamily _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hpre, hm⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hpre
    obtain ⟨d2, o2⟩ := ih2 (localsInBase_rescope hLoc) hm
    obtain ⟨d3, _⟩ := ih3 hLoc ⟨o2, o1⟩
    exact ⟨.quotFamily d1 d2 d3, trivial⟩
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ h11 h12 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc hm
    obtain ⟨d1, o1⟩ := ih1 hLoc hm
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨hn8, hb8⟩ := hNamedP _ _ _ h8
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hb8, inBaseList_take _ o2.2⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc o3
    exact ⟨.kCtor d1 d2 h3 h4 h5 h6 h7 hn8 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o4, o2⟩).1) (fun hf => (ih6 hf hLoc ⟨o2, o4⟩).1), o3⟩
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hm
    obtain ⟨d1, o1⟩ := ih1 (localsInBase_rescope hLoc) hm
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, _⟩ := ih3 hLoc ⟨o2, o2.2⟩
    obtain ⟨hn13, hb13⟩ := hNamedP _ _ _ h13
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨hb13, inBaseList_take _ o2.2⟩
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hm, o4⟩
    exact ⟨.structEta h1 h2 d1 d2 d3 h6 h7
      (h8.imp id fun ⟨lv, hlv, hpos⟩ => ⟨lv, by change lv₀ _ = _; rw [← hLvlDown (hDeclResLt _ _ _ _ _ _ _ _ _ _ _ h6 h7)]; exact hlv, hpos⟩)
      h9 h10 h11 h12 hn13 d4 d5, o5⟩
  | etaNotProp _ ih => intro hLoc ⟨hty, _⟩; exact ⟨.etaNotProp (ih hLoc hty).1, trivial⟩
  | etaProofOnly _ _ ih1 ih2 =>
    intro hLoc ⟨hty, hta⟩; exact ⟨.etaProofOnly (ih1 hLoc hty).1 (ih2 hLoc hta).1, trivial⟩
  | etaFieldsDone => intro _ ⟨_, hacc⟩; exact ⟨.etaFieldsDone, hacc⟩
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hm, hacc⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hm
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hacc, o1⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hm, o2⟩
    exact ⟨.etaFieldsNext h1 d1 d2 d3, o3⟩
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    intro hLoc hta
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, inBaseList_take _ hta⟩
    obtain ⟨d3, _⟩ := ih3 hLoc o2
    exact ⟨.proofOnly h1 h2 h3 h4 d1 d2 d3, trivial⟩
  | fieldsEnd _ h2 ih => intro hLoc hT; exact ⟨.fieldsEnd (ih hLoc hT).1 h2, trivial⟩
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, _⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o1, inBaseVal_rigidVar o2⟩
    obtain ⟨d5, _⟩ := ih5 hLoc o4
    exact ⟨.fieldsStep d1 h2 d2 d3 h5 h6 d4 d5, trivial⟩
  | instManyNil => intro _ ⟨hT, _⟩; exact ⟨.instManyNil, hT⟩
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hT, ha, hargs⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, ha⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o2, hargs⟩
    exact ⟨.instManyCons d1 h2 d2 d3, o3⟩
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    intro hLoc hpre
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, hpre⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc o3
    exact ⟨.majorPremise d1 d2 d3 h4 d4, o4⟩
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    intro hLoc ⟨ha, he⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc ha
    obtain ⟨d2, o2⟩ := ih2 hLoc he
    obtain ⟨d3, _⟩ := ih3 hLoc ⟨o1.2, o2.2⟩
    exact ⟨.sameFamily d1 d2 h3 d3, trivial⟩
  | convArgsNil => intro _ _; exact ⟨.convArgsNil, trivial⟩
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨⟨hx, hxs⟩, ⟨hy, hys⟩⟩
    exact ⟨.convArgsCons (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1)
      (ih3 hLoc ⟨hxs, hys⟩).1, trivial⟩
  | convRefl => intro _ _; exact ⟨.convRefl, trivial⟩
  | convCong _ ih => intro hLoc hxy; exact ⟨.convCong (ih hLoc hxy).1, trivial⟩
  | convStepL _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    exact ⟨.convStepL d1 (fun ht => (ih2 ht hLoc ⟨o1, hy⟩).1) (fun hf => (ih3 hf hLoc ⟨hy, o1⟩).1), trivial⟩
  | convStepR _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hy
    exact ⟨.convStepR d1 (fun ht => (ih2 ht hLoc ⟨hx, o1⟩).1) (fun hf => (ih3 hf hLoc ⟨o1, hx⟩).1), trivial⟩
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    exact ⟨.convWhnfL d1 (fun ht => (ih2 ht hLoc ⟨o1, hy⟩).1) (fun hf => (ih3 hf hLoc ⟨hy, o1⟩).1), trivial⟩
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hy
    exact ⟨.convWhnfR d1 (fun ht => (ih2 ht hLoc ⟨hx, o1⟩).1) (fun hf => (ih3 hf hLoc ⟨o1, hx⟩).1), trivial⟩
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, inBaseVal_rigidVar o1⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, inBaseVal_rigidVar o1⟩
    obtain ⟨d7, _⟩ := ih7 hLoc ⟨hx.1, hx.2.2, hx.2.1, hy.1, hy.2.2, hy.2.1, o1⟩
    exact ⟨.convLam d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      h5 h6 h7 h8 d5 d6 d7 (fun ht => (ih8 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih9 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, inBaseVal_rigidVar o1⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, inBaseVal_rigidVar o1⟩
    exact ⟨.convLamNested d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      h5 h6 h7 h8 d5 d6 h11 h12 (fun ht => (ih7 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih8 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc ⟨_, hσ1, hb1, _, hσ2, hb2, hdx⟩
    obtain ⟨d1, o1⟩ := ih1 (localsInBase_rescope hLoc) ⟨inBaseEnv_push hσ1 (inBaseVal_rigidVar hdx), hb1⟩
    obtain ⟨d2, o2⟩ := ih2 (localsInBase_rescope hLoc) ⟨inBaseEnv_push hσ2 (inBaseVal_rigidVar hdx), hb2⟩
    exact ⟨.bodiesTyped d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1), trivial⟩
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, inBaseVal_rigidVar o1⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, inBaseVal_rigidVar o1⟩
    exact ⟨.convPi h1 h2 d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      h7 h8 h9 h10 d5 d6 (fun ht => (ih7 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih8 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, trivial⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, trivial⟩
    exact ⟨.convPiUnused h1 h2 (hPiAvoidsDown _ hx h3) (hPiAvoidsDown _ hy h4) d1 d2
      (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      d5 d6 (fun ht => (ih7 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih8 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | convNeutral h1 _ ih =>
    intro hLoc ⟨hx, hy⟩
    exact ⟨.convNeutral (hSameHeadDown _ _ h1) (ih hLoc ⟨hx.1, hx.2, hy.2⟩).1, trivial⟩
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    exact ⟨.convProj (fun ht => (ih1 ht hLoc ⟨hx.1, hy.1⟩).1) (fun hf => (ih2 hf hLoc ⟨hy.1, hx.1⟩).1)
      (ih3 hLoc ⟨hx.1, hx.2, hy.2⟩).1, trivial⟩
  | convStrEq h1 h2 =>
    intro _ ⟨h1lt, h2lt⟩
    exact ⟨.convStrEq (hNodeDown h1lt h1) (hNodeDown h2lt h2), trivial⟩
  | convNatZero h1 h2 => intro _ _; exact ⟨.convNatZero h1 h2, trivial⟩
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro hLoc ⟨hx, hy⟩
    have hpx := inBaseVal_natPredV h1 hx
    have hpy := inBaseVal_natPredV h2 hy
    exact ⟨.convNatPred h1 h2 (fun ht => (ih1 ht hLoc ⟨hpx, hpy⟩).1) (fun hf => (ih2 hf hLoc ⟨hpy, hpx⟩).1), trivial⟩
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hy
    exact ⟨.convProof h1 h2 d1 d2 d3 (fun ht => (ih4 ht hLoc ⟨o1, o3⟩).1) (fun hf => (ih5 hf hLoc ⟨o3, o1⟩).1), trivial⟩
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro hLoc ⟨hl, hn⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hn
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hl
    obtain ⟨d4, o4⟩ := ih4 hLoc o2
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨hl, inBaseVal_rigidVar o3⟩
    obtain ⟨d8, o8⟩ := ih8 hLoc ⟨hn, inBaseVal_rigidVar o3⟩
    obtain ⟨d9, o9⟩ := ih9 (localsInBase_rescope hLoc) ⟨inBaseEnv_push hl.2.2 (inBaseVal_rigidVar o3), hl.2.1⟩
    obtain ⟨d10, o10⟩ := ih10 (localsInBase_rescope hLoc) o8
    exact ⟨.convEta d1 d2 h3 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o3, o4⟩).1) (fun hf => (ih6 hf hLoc ⟨o4, o3⟩).1)
      h8 h9 h10 h11 h12 d7 d8 d9 d10
      (fun ht => (ih11 ht hLoc ⟨o9, o10⟩).1) (fun hf => (ih12 hf hLoc ⟨o10, o9⟩).1)
      (fun ht => (ih13 ht hLoc ⟨o7, o8⟩).1) (fun hf => (ih14 hf hLoc ⟨o8, o7⟩).1), trivial⟩
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro hLoc ⟨hn, hl⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hn
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hl
    obtain ⟨d4, o4⟩ := ih4 hLoc o2
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨hl, inBaseVal_rigidVar o3⟩
    obtain ⟨d8, o8⟩ := ih8 hLoc ⟨hn, inBaseVal_rigidVar o3⟩
    obtain ⟨d9, o9⟩ := ih9 (localsInBase_rescope hLoc) ⟨inBaseEnv_push hl.2.2 (inBaseVal_rigidVar o3), hl.2.1⟩
    obtain ⟨d10, o10⟩ := ih10 (localsInBase_rescope hLoc) o8
    exact ⟨.convEtaR d1 d2 h3 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o3, o4⟩).1) (fun hf => (ih6 hf hLoc ⟨o4, o3⟩).1)
      h8 h9 h10 h11 h12 d7 d8 d9 d10
      (fun ht => (ih11 ht hLoc ⟨o9, o10⟩).1) (fun hf => (ih12 hf hLoc ⟨o10, o9⟩).1)
      (fun ht => (ih13 ht hLoc ⟨o7, o8⟩).1) (fun hf => (ih14 hf hLoc ⟨o8, o7⟩).1), trivial⟩
  | convNatL h1 _ ih =>
    intro hLoc ⟨_, hn⟩
    obtain ⟨h10, o1⟩ := hNatCtorP _ _ h1
    exact ⟨.convNatL h10 (ih hLoc ⟨o1, hn⟩).1, trivial⟩
  | convNatR h1 _ ih =>
    intro hLoc ⟨hn, _⟩
    obtain ⟨h10, o1⟩ := hNatCtorP _ _ h1
    exact ⟨.convNatR h10 (ih hLoc ⟨hn, o1⟩).1, trivial⟩
  | convStrL _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hs, hn⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hs
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.convStrL d1 d2 (ih3 hLoc ⟨o2, hn⟩).1, trivial⟩
  | convStrR _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hn, hs⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hs
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.convStrR d1 d2 (ih3 hLoc ⟨hn, o2⟩).1, trivial⟩
  | convStructEta _ ih => intro hLoc hxy; exact ⟨.convStructEta (ih hLoc hxy).1, trivial⟩
  | convStructEtaR _ ih => intro hLoc ⟨hx, hy⟩; exact ⟨.convStructEtaR (ih hLoc ⟨hy, hx⟩).1, trivial⟩
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hy
    exact ⟨.convUnit h1 h2 d1 d2 h5 h6 h7 h8 h9 h10 h11 d3
      (fun ht => (ih4 ht hLoc ⟨o2, o3⟩).1) (fun hf => (ih5 hf hLoc ⟨o3, o2⟩).1), trivial⟩
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    exact ⟨.etaConv h1 h2 h3 h4 h5 d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      (ih5 hLoc ⟨hx, inBaseList_drop _ hy.2⟩).1, trivial⟩
  | etaConvFieldsNil => intro _ _; exact ⟨.etaConvFieldsNil, trivial⟩
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc ⟨hx, ha, hrest⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    exact ⟨.etaConvFieldsCons d1 (fun ht => (ih2 ht hLoc ⟨o1, ha⟩).1) (fun hf => (ih3 hf hLoc ⟨ha, o1⟩).1)
      (ih4 hLoc ⟨hx, hrest⟩).1, trivial⟩
  | spinesNil => intro _ _; exact ⟨.spinesNil, trivial⟩
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have ha := inBaseList_iff.mp hxs _ (List.mem_append_right _ (.head _))
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    have hb := inBaseList_iff.mp hys _ (List.mem_append_right _ (.head _))
    exact ⟨.spinesApp (ih1 hLoc ⟨hh, hxs', hys'⟩).1 (fun ht => (ih2 ht hLoc ⟨ha, hb⟩).1)
      (fun hf => (ih3 hf hLoc ⟨hb, ha⟩).1), trivial⟩
  | spinesProof _ h2 _ ih1 ih2 =>
    intro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    exact ⟨.spinesProof (ih1 hLoc ⟨hh, hxs', hys'⟩).1 h2 (ih2 hLoc trivial).1, trivial⟩
  | spinesAbsent _ h2 h3 ih1 =>
    intro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    exact ⟨.spinesAbsent (ih1 hLoc ⟨hh, hxs', hys'⟩).1 h2 (hAbsentDown _ _ h3), trivial⟩
  | sigArg h1 _ _ ih1 ih2 =>
    intro hLoc _
    obtain ⟨d1, o1⟩ := ih1 hLoc trivial
    exact ⟨.sigArg h1 d1 (ih2 hLoc o1).1, trivial⟩
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.teleHere d1 h2 d2 (ih3 hLoc o2).1 h5, trivial⟩
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o1, inBaseVal_rigidVar o2⟩
    exact ⟨.teleNext h1 d1 h3 d2 h5 h6 d3 (ih4 hLoc o3).1, trivial⟩
  | congRefl => intro _ _; exact ⟨.congRefl, trivial⟩
  | congClosure h1 => intro _ ⟨hx, hy⟩; exact ⟨.congClosure (hSameClosureDown _ _ hx hy h1), trivial⟩
  | congConv _ _ ih1 ih2 =>
    intro hLoc ⟨hx, hy⟩
    exact ⟨.congConv (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1), trivial⟩
  | congOfBody _ ih => intro hLoc hxy; exact ⟨.congOfBody (ih hLoc hxy).1, trivial⟩
  | congNeutral h1 _ ih =>
    intro hLoc ⟨hx, hy⟩; exact ⟨.congNeutral (hSameHeadDown _ _ h1) (ih hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, inBaseVal_rigidVar o1⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, inBaseVal_rigidVar o1⟩
    exact ⟨.congPi d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      h5 h6 h7 h8 d5 d6 (fun ht => (ih7 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih8 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | congArgsNil => intro _ _; exact ⟨.congArgsNil, trivial⟩
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨⟨hx, hxs⟩, ⟨hy, hys⟩⟩
    exact ⟨.congArgsCons (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1)
      (ih3 hLoc ⟨hxs, hys⟩).1, trivial⟩
  | congBodyRefl => intro _ _; exact ⟨.congBodyRefl, trivial⟩
  | congBodyClosure h1 => intro _ ⟨hx, hy⟩; exact ⟨.congBodyClosure (hSameClosureDown _ _ hx hy h1), trivial⟩
  | congBodyNeutral h1 _ ih =>
    intro hLoc ⟨hx, hy⟩; exact ⟨.congBodyNeutral (hSameHeadDown _ _ h1) (ih hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hx, hy⟩
    exact ⟨.congBodyProj (fun ht => (ih1 ht hLoc ⟨hx.1, hy.1⟩).1) (fun hf => (ih2 hf hLoc ⟨hy.1, hx.1⟩).1)
      (ih3 hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hx, hy⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hx
    obtain ⟨d2, o2⟩ := ih2 hLoc hy
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hx, inBaseVal_rigidVar o1⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hy, inBaseVal_rigidVar o1⟩
    exact ⟨.congBodyLam d1 d2 (fun ht => (ih3 ht hLoc ⟨o1, o2⟩).1) (fun hf => (ih4 hf hLoc ⟨o2, o1⟩).1)
      h5 h6 h7 h8 d5 d6 (fun ht => (ih7 ht hLoc ⟨o5, o6⟩).1) (fun hf => (ih8 hf hLoc ⟨o6, o5⟩).1), trivial⟩
  | congBodyPi _ ih => intro hLoc hxy; exact ⟨.congBodyPi (ih hLoc hxy).1, trivial⟩
  | domLam _ ih =>
    intro hLoc hv; obtain ⟨d, o⟩ := ih hLoc ⟨hv.2.2, hv.1⟩; exact ⟨.domLam d, o⟩
  | domPi _ ih =>
    intro hLoc hv; obtain ⟨d, o⟩ := ih hLoc ⟨hv.2.2, hv.1⟩; exact ⟨.domPi d, o⟩
  | domLamType => intro _ hv; exact ⟨.domLamType, hv.1⟩
  | constType h1 h2 h3 _ ih =>
    intro hLoc _
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h3
    obtain ⟨d, o⟩ := ih hLoc ⟨hσ0, hDeclTyLt _ _ h1⟩
    exact ⟨.constType h1 h2 h3 d, o⟩
  | headRigid => intro _ hh; exact ⟨.headRigid, hh⟩
  | headLoc => intro _ hh; exact ⟨.headLoc, hh.1⟩
  | headConst h1 h2 h3 _ ih =>
    intro hLoc _; obtain ⟨d, o⟩ := ih hLoc trivial; exact ⟨.headConst h1 h2 h3 d, o⟩
  | headProj _ _ ih1 ih2 =>
    intro hLoc hh
    obtain ⟨d1, o1⟩ := ih1 hLoc hh
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hh, o1⟩
    exact ⟨.headProj d1 d2, o2⟩
  | inferBound h1 h2 _ ih =>
    intro hLoc ⟨hσ, he⟩
    obtain ⟨d, o⟩ := ih hLoc (inBaseEnv_cell hσ h2)
    exact ⟨.inferBound (hNodeDown he h1) h2 d, o⟩
  | inferFree h1 h2 h3 =>
    intro hLoc ⟨_, he⟩
    exact ⟨.inferFree (hNodeDown he h1) h2 h3, (hLoc _ _ h2).1⟩
  | inferSort h1 h2 h3 =>
    intro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    have hlvLt : _ < L := hSortLvl h10
    exact ⟨.inferSort h10 (by change lv₀ _ = _; rw [← hLvlDown hlvLt]; exact h2)
      (fun hg => ⟨(h3 hg).1, fun hns => hLvlUsesDown ((h3 hg).2 hns) hlvLt⟩), trivial⟩
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    intro hLoc ⟨_, he⟩
    have h10 := hNodeDown he h1
    have husLt := hConstLvls h10
    obtain ⟨d, o⟩ := ih hLoc trivial
    exact ⟨.inferConst h10 (hArgsDown husLt h2) h3 h4
      (fun hg => ⟨(h5 hg).1, (h5 hg).2.1, fun hns j hj => hLvlUsesDown ((h5 hg).2.2 hns j hj) (husLt j hj)⟩)
      d, o⟩
  | inferNat h1 h2 h3 =>
    intro _ ⟨_, he⟩
    obtain ⟨hn3, hb3⟩ := hNamedP _ _ _ h3
    exact ⟨.inferNat (hNodeDown he h1) (hResSafeP _ _ h2) hn3, hb3⟩
  | inferStr h1 _ ih =>
    intro hLoc ⟨_, he⟩
    obtain ⟨d, o⟩ := ih hLoc he
    exact ⟨.inferStr (hNodeDown he h1) d, o⟩
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch.2⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o2, o3⟩
    exact ⟨.appIOUses h10 d1 d2 h4 d3 d4, o4⟩
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o2, trivial⟩
    exact ⟨.appIOAvoids h10 d1 d2 h4 (hPiAvoidsDown _ o2 h5) d3, o3⟩
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨hσ, hch.2⟩
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨hσ, hch.2⟩
    obtain ⟨d8, o8⟩ := ih8 hLoc ⟨o2, o7⟩
    exact ⟨.appFullUses h10 d1 d2 h4 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o3, o4⟩).1) (fun hf => (ih6 hf hLoc ⟨o4, o3⟩).1) d7 d8, o8⟩
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨hσ, hch.2⟩
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨o2, trivial⟩
    exact ⟨.appFullAvoids h10 d1 d2 h4 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o3, o4⟩).1) (fun hf => (ih6 hf hLoc ⟨o4, o3⟩).1)
      (hPiAvoidsDown _ o2 h9) d7, o7⟩
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have h20 := hNodeDown hch.1 h2
    have hch2 := hChildren h20
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch2.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch2.1⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar o3), hch2.2⟩
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hσ, hch.2⟩
    exact ⟨.appFullLamClosed h10 h20 d1 d2 d3 h6 h7 d4 d5
      (fun ht => (ih6 ht hLoc ⟨o3, o5⟩).1) (fun hf => (ih7 hf hLoc ⟨o5, o3⟩).1) h12, o4⟩
  | inferAgree h1 h2 _ ih =>
    intro hLoc ⟨hσ, he⟩
    obtain ⟨d, o⟩ := ih hLoc ⟨inBaseEnv_restricts hσ h2, he⟩
    exact ⟨.inferAgree (hAgreeDown _ _ _ he h1) h2 d, o⟩
  | lamIO h1 _ h3 h4 ih =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d, o⟩ := ih hLoc ⟨hσ, hch.1⟩
    exact ⟨.lamIO h10 d (hAgreeDown _ _ _ he h3) h4, ⟨o, hch.2, inBaseEnv_restricts hσ h4⟩⟩
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d4, _⟩ := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar o3), hch.2⟩
    exact ⟨.lamFull h10 d1 d2 d3 h5 h6 d4 (hAgreeDown _ _ _ he h8) h9,
      ⟨o3, hch.2, inBaseEnv_restricts hσ h9⟩⟩
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar o3), hch.2⟩
    obtain ⟨d5, _⟩ := ih5 hLoc o4
    exact ⟨.inferPi h10 d1 d2 d3 h5 h6 d4 d5, trivial⟩
  | letIO h1 _ _ ih1 ih2 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.2.1⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨inBaseEnv_push hσ o1, hch.2.2⟩
    exact ⟨.letIO h10 d1 d2, o2⟩
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch.2.1⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨hσ, hch.1⟩
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨hσ, hch.2.1⟩
    obtain ⟨d8, o8⟩ := ih8 hLoc ⟨inBaseEnv_push hσ o7, hch.2.2⟩
    exact ⟨.letFull h10 d1 d2 d3 d4
      (fun ht => (ih5 ht hLoc ⟨o4, o3⟩).1) (fun hf => (ih6 hf hLoc ⟨o3, o4⟩).1) d7 d8, o8⟩
  | inferProj h1 _ _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hσ, hch⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o2, o1⟩
    exact ⟨.inferProj h10 d1 d2 d3, o3⟩
  | ioOfFull _ ih =>
    intro hLoc h; obtain ⟨d, o⟩ := ih (localsInBase_rescope hLoc) h; exact ⟨.ioOfFull d, o⟩
  | vSortIO => intro _ _; exact ⟨.vSortIO, trivial⟩
  | vSortFull h1 => intro _ _; exact ⟨.vSortFull h1, trivial⟩
  | vNat h1 h2 =>
    intro _ _; obtain ⟨hn2, hb2⟩ := hNamedP _ _ _ h2; exact ⟨.vNat (hResSafeP _ _ h1) hn2, hb2⟩
  | vStr _ ih => intro hLoc h; obtain ⟨d, o⟩ := ih hLoc h; exact ⟨.vStr d, o⟩
  | vLamIO _ ih =>
    intro hLoc hv; obtain ⟨d, o⟩ := ih hLoc hv; exact ⟨.vLamIO d, ⟨o, hv.2.1, hv.2.2⟩⟩
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hv.2.2, hv.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hv
    obtain ⟨d4, _⟩ := ih4 hLoc ⟨inBaseEnv_push hv.2.2 (inBaseVal_rigidVar o3), hv.2.1⟩
    exact ⟨.vLamFull d1 d2 d3 h4 h5 d4, ⟨o3, hv.2.1, hv.2.2⟩⟩
  | vPiIO h1 _ ih => intro hLoc hv; exact ⟨.vPiIO h1 (ih hLoc hv).1, trivial⟩
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hv.2.2, hv.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc hv
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨inBaseEnv_push hv.2.2 (inBaseVal_rigidVar o3), hv.2.1⟩
    obtain ⟨d5, _⟩ := ih5 hLoc o4
    exact ⟨.vPiFull d1 d2 d3 h4 h5 d4 d5, trivial⟩
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc hv.1
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hv, inBaseVal_rigidVar hv.1⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc o3
    obtain ⟨d5, _⟩ := ih5 hLoc o4
    exact ⟨.vLamTypeFull d1 d2 h3 h4 d3 d4 d5, trivial⟩
  | vNeutral _ _ ih1 ih2 =>
    intro hLoc hv
    obtain ⟨d1, o1⟩ := ih1 hLoc hv.1
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨inBaseVal_bare hv.1, o1, hv.2⟩
    exact ⟨.vNeutral d1 d2, o2⟩
  | vtypeVariant h1 _ ih =>
    intro hLoc hv
    have h10 : TagVariant W₀.ClassFits _ _ := tagRel_imp hClassFitsEq h1
    obtain ⟨d, o⟩ := ih hLoc (inBaseVal_tagVariant h1 hv)
    exact ⟨.vtypeVariant h10 d, o⟩
  | vtypeIOOfFull _ ih =>
    intro hLoc hv; obtain ⟨d, o⟩ := ih (localsInBase_rescope hLoc) hv; exact ⟨.vtypeIOOfFull d, o⟩
  | spineNil => intro _ ⟨_, hT, _⟩; exact ⟨.spineNil, hT⟩
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hc, hT, ha, hargs⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, ha⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨inBaseVal_snocApp hc ha, o2, hargs⟩
    exact ⟨.spineAppIO d1 h2 d2 d3, o3⟩
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc ⟨hc, hT, ha, hargs⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ha
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨o1, ha⟩
    obtain ⟨d7, o7⟩ := ih7 hLoc ⟨inBaseVal_snocApp hc ha, o6, hargs⟩
    exact ⟨.spineAppFull d1 h2 d2 d3
      (fun ht => (ih4 ht hLoc ⟨o2, o3⟩).1) (fun hf => (ih5 hf hLoc ⟨o3, o2⟩).1) d6 d7, o7⟩
  | instPi _ ih =>
    intro hLoc ⟨hp, ha⟩
    obtain ⟨d, o⟩ := ih hLoc ⟨inBaseEnv_push hp.2.2 ha, hp.2.1⟩
    exact ⟨.instPi d, o⟩
  | instLamType _ ih =>
    intro hLoc ⟨hp, ha⟩
    obtain ⟨d, o⟩ := ih hLoc ⟨inBaseEnv_push hp.2.2 ha, hp.2.1⟩
    exact ⟨.instLamType d, o⟩
  | levelSort _ ih => intro hLoc hT; exact ⟨.levelSort (ih hLoc hT).1, trivial⟩
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, _⟩ := ih3 hLoc o2
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o1, inBaseVal_rigidVar o2⟩
    exact ⟨.levelPi d1 h2 d2 d3 h5 h6 d4 (ih5 hLoc o4).1, trivial⟩
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.levelNeutral d1 d2 (ih3 hLoc o2).1, trivial⟩
  | propSort _ ih => intro hLoc hT; exact ⟨.propSort (ih hLoc hT).1, trivial⟩
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨o1, inBaseVal_rigidVar o2⟩
    exact ⟨.propPi d1 h2 d2 h4 h5 d3 (ih4 hLoc o3).1, trivial⟩
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.propYes d1 d2 (ih3 hLoc o2).1 h4, trivial⟩
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    intro hLoc hT
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc o1
    exact ⟨.propNo d1 d2 (ih3 hLoc o2).1 h4, trivial⟩
  | propGuardSkip => intro _ _; exact ⟨.propGuardSkip, trivial⟩
  | propGuardCheck _ ih => intro hLoc hD; exact ⟨.propGuardCheck (ih hLoc hD).1, trivial⟩
  | projPropIO => intro _ _; exact ⟨.projPropIO, trivial⟩
  | projPropDeclared h1 => intro _ _; exact ⟨.projPropDeclared (hProjOwnerDown _ _ h1), trivial⟩
  | projPropCheck h1 _ ih => intro hLoc hst; exact ⟨.projPropCheck (hProjOwnerDown _ _ h1) (ih hLoc hst).1, trivial⟩
  | projType _ h2 h3 h4 h5 h6 _ _ _ _ _ h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hLoc ⟨hs, hst⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hst
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc trivial
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨o3, inBaseList_take _ o1.2⟩
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨hs, o4⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc o5
    obtain ⟨d7, o7⟩ := ih7 hLoc o6
    exact ⟨.projType d1 h2 h3 h4 h5 h6 d2 d3 d4 d5 d6 h12 d7 (ih8 hLoc o7).1, o7⟩
  | projFieldsDone => intro _ ⟨_, hT⟩; exact ⟨.projFieldsDone, hT⟩
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc ⟨hs, hT⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d4, o4⟩ := ih4 hLoc hs
    obtain ⟨d5, o5⟩ := ih5 hLoc ⟨o1, o4⟩
    obtain ⟨d6, o6⟩ := ih6 hLoc ⟨hs, o5⟩
    exact ⟨.projFieldsUses h1 d1 h3
      (fun hp => (ih2 hp hLoc o1).1)
      (fun hp => (ih3 hp hLoc (ih2 hp hLoc o1).2).1) d4 d5 d6, o6⟩
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    intro hLoc ⟨hs, hT⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc hT
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨o1, trivial⟩
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hs, o2⟩
    exact ⟨.projFieldsAvoids h1 d1 h3 (hPiAvoidsDown _ o1 h4) d2 d3, o3⟩
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc ⟨hσ, hv, ht⟩
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hv⟩
    obtain ⟨d2, o2⟩ := ih2 hLoc ⟨hσ, ht⟩
    exact ⟨.checkValueBase d1 d2 (fun h => (ih3 h hLoc ⟨o1, o2⟩).1) (fun h => (ih4 h hLoc ⟨o2, o1⟩).1), trivial⟩
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    intro hLoc ⟨hσ, hv, ht⟩
    have h10 := hNodeDown hv h1
    have h20 := hNodeDown ht h2
    have hch1 := hChildren h10
    have hch2 := hChildren h20
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch1.1⟩
    exact ⟨.checkValueLamSame h10 h20 d1 h4 h5 (ih2 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar o1), hch1.2, hch2.2⟩).1, trivial⟩
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc ⟨hσ, hv, ht⟩
    have h10' := hNodeDown hv h1
    have h20' := hNodeDown ht h2
    have hch1 := hChildren h10'
    have hch2 := hChildren h20'
    obtain ⟨d1, o1⟩ := ih1 hLoc ⟨hσ, hch1.1⟩
    obtain ⟨d2, _⟩ := ih2 hLoc o1
    obtain ⟨d3, o3⟩ := ih3 hLoc ⟨hσ, hch1.1⟩
    obtain ⟨d4, o4⟩ := ih4 hLoc ⟨hσ, hch2.1⟩
    exact ⟨.checkValueLamDiff h10' h20' h3 d1 d2 d3 d4
      (fun h => (ih5 h hLoc ⟨o3, o4⟩).1) (fun h => (ih6 h hLoc ⟨o4, o3⟩).1)
      h10 h11 (ih7 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar o3), hch1.2, hch2.2⟩).1, trivial⟩

private theorem stringTypeSchema_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {e : U32} (he : e.val < arenaLen t₀.scope.nodes)
    (h : (staticWorld t₁ ev ctx kn).StringTypeSchema e) :
    (staticWorld t₀ ev ctx kn).StringTypeSchema e := by
  let W₀ := staticWorld t₀ ev ctx kn
  let W₁ := staticWorld t₁ ev ctx kn
  let N := arenaLen t₀.scope.nodes
  let L := arenaLen t₀.u.levels
  have hDeclTyLt : ∀ n d, W₀.decl n = some d → d.ty.val < N := fun n d hd => by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd
    obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
    exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  obtain ⟨⟨s, hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    hk1, hd1, hs1, hk2, hd2, hs2, hk3, hd3, hs3, hk4, hd4, hs4, hk5, hd5, hs5,
    hk6, hd6, hs6, hk7, hd7, hs7, hk8, hd8, hs8, hk9, hd9, hs9, hk10, hd10, hs10,
    hTyStr, hTyOL, hTyCh, hTyON, hTyList, hTyNil, hTyCons⟩ := h
  have hSchemaTypeOne : ∀ {d : DeclInfo}, d.ty.val < N → W₁.SchemaTypeOne d → W₀.SchemaTypeOne d := by
    intro d hty ⟨hp, l, hnd, hlv⟩
    have hnd0 := node_down hok0.terms.nodesWF hxN hty hnd
    have hlvLt : l.val < L := hok0.terms.levelsIn _ _ hnd0
    exact ⟨hp, l, hnd0, by rw [← staticWorld_level_eq_of_lt hlw0 hxL hlvLt]; exact hlv⟩
  have hSchemaDomain : ∀ {a u : U32}, a.val < N → W₁.SchemaDomain a u → W₀.SchemaDomain a u := by
    intro a u ha ⟨l, hnd, hlv⟩
    have hnd0 := node_down hok0.terms.nodesWF hxN ha hnd
    have hlvLt : l.val < L := hok0.terms.levelsIn _ _ hnd0
    exact ⟨l, hnd0, by rw [← staticWorld_level_eq_of_lt hlw0 hxL hlvLt]; exact hlv⟩
  have hSchemaList : ∀ {nL a u : U32} {k : Nat}, a.val < N → W₁.SchemaListType nL a u k → W₀.SchemaListType nL a u k := by
    intro nL a u k ha ⟨f, arg, us, l, bi, hnd, hf, hus, hl, harg, hbi⟩
    have hnd0 := node_down hok0.terms.nodesWF hxN ha hnd
    have hch := children_lt_of_storeOK hok0 hnd0
    have hf0 := node_down hok0.terms.nodesWF hxN hch.1 hf
    have harg0 := node_down hok0.terms.nodesWF hxN hch.2 harg
    have hus0 := args_down hlw0 hxL (hok0.terms.levelsIn _ _ hf0) hus
    exact ⟨f, arg, us, l, bi, hnd0, hf0, hus0, hl, harg0, hbi⟩
  refine ⟨⟨s, node_down hok0.terms.nodesWF hxN he hs⟩,
    nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    hk1, hd1, hs1, hk2, hd2, hs2, hk3, hd3, hs3, hk4, hd4, hs4, hk5, hd5, hs5,
    hk6, hd6, hs6, hk7, hd7, hs7, hk8, hd8, hs8, hk9, hd9, hs9, hk10, hd10, hs10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSchemaTypeOne (hDeclTyLt _ _ hd1) hTyStr
  · obtain ⟨hp, a, b, f, ch, usL, usC, usS, hpi, happ, hf, huL, hch, huC, hb, huS⟩ := hTyOL
    have hpi0 := node_down hok0.terms.nodesWF hxN (hDeclTyLt _ _ hd2) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    have happ0 := node_down hok0.terms.nodesWF hxN hc1.1 happ
    have hc2 := children_lt_of_storeOK hok0 happ0
    have hf0 := node_down hok0.terms.nodesWF hxN hc2.1 hf
    have hch0 := node_down hok0.terms.nodesWF hxN hc2.2 hch
    have hb0 := node_down hok0.terms.nodesWF hxN hc1.2 hb
    exact ⟨hp, a, b, f, ch, usL, usC, usS, hpi0, happ0, hf0,
      args_down hlw0 hxL (hok0.terms.levelsIn _ _ hf0) huL,
      hch0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hch0) huC,
      hb0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hb0) huS⟩
  · exact hSchemaTypeOne (hDeclTyLt _ _ hd3) hTyCh
  · obtain ⟨hp, a, b, usN, usC, hpi, ha, huN, hb, huC⟩ := hTyON
    have hpi0 := node_down hok0.terms.nodesWF hxN (hDeclTyLt _ _ hd4) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    have ha0 := node_down hok0.terms.nodesWF hxN hc1.1 ha
    have hb0 := node_down hok0.terms.nodesWF hxN hc1.2 hb
    exact ⟨hp, a, b, usN, usC, hpi0, ha0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ ha0) huN,
      hb0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hb0) huC⟩
  · obtain ⟨u, hp, a, b, hpi, ha, hb⟩ := hTyList
    have hpi0 := node_down hok0.terms.nodesWF hxN (hDeclTyLt _ _ hd5) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    exact ⟨u, hp, a, b, hpi0, hSchemaDomain hc1.1 ha, hSchemaDomain hc1.2 hb⟩
  · obtain ⟨u, hp, a, b, hpi, ha, hb⟩ := hTyNil
    have hpi0 := node_down hok0.terms.nodesWF hxN (hDeclTyLt _ _ hd6) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    exact ⟨u, hp, a, b, hpi0, hSchemaDomain hc1.1 ha, hSchemaList hc1.2 hb⟩
  · obtain ⟨u, hp, a1, b1, a2, b2, a3, b3, hpi1, ha1, hpi2, ha2, hpi3, ha3, hb3⟩ := hTyCons
    have hpi10 := node_down hok0.terms.nodesWF hxN (hDeclTyLt _ _ hd7) hpi1
    have hc1 := children_lt_of_storeOK hok0 hpi10
    have hpi20 := node_down hok0.terms.nodesWF hxN hc1.2 hpi2
    have hc2 := children_lt_of_storeOK hok0 hpi20
    have ha20 := node_down hok0.terms.nodesWF hxN hc2.1 ha2
    have hpi30 := node_down hok0.terms.nodesWF hxN hc2.2 hpi3
    have hc3 := children_lt_of_storeOK hok0 hpi30
    exact ⟨u, hp, a1, b1, a2, b2, a3, b3, hpi10, hSchemaDomain hc1.1 ha1, hpi20, ha20, hpi30,
      hSchemaList hc3.1 ha3, hSchemaList hc3.2 hb3⟩

/-- **Downward arena restriction for `Derives`:** if `t₁` extends `t₀` on `nodes` and `levels`
while keeping `(ev, ctx, kn)` fixed (as after `builtins.validate`), every `Derives` derivation in
`staticWorld t₁ ev ctx kn` whose input handles lie in `t₀` restricts directly to
`staticWorld t₀ ev ctx kn` with all output handles also in `t₀`. -/
theorem derives_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels) :
    ∀ {Δ : Ctx} {f : Form},
      Derives (staticWorld t₁ ev ctx kn) Δ f →
      LocalsInBase (arenaLen t₀.scope.nodes) Δ →
      FormInBase (arenaLen t₀.scope.nodes) f →
      Derives (staticWorld t₀ ev ctx kn) Δ f ∧ FormOutInBase (arenaLen t₀.scope.nodes) f := by
  have hW0Eq : staticWorld t₀ ev ctx kn =
      { staticWorld t₁ ev ctx kn with
        node := (staticWorld t₀ ev ctx kn).node
        srcLevel := (staticWorld t₀ ev ctx kn).srcLevel
        level := (staticWorld t₀ ev ctx kn).level } := by
    unfold staticWorld; dsimp only
    congr 1; funext n; apply propext
    rw [nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL]
  have hDeclTyLt : ∀ n d, (staticWorld t₁ ev ctx kn).decl n = some d → d.ty.val < arenaLen t₀.scope.nodes :=
    fun n d hd => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
      exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  have hDeclValLt : ∀ n d val hints, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Definition val hints → val.val < arenaLen t₀.scope.nodes := fun n d val hints hd hk => by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
    obtain ⟨raw, hraw, _⟩ := hE0.valueClosed n r val hints hr hk
    exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  have hDeclRhsLt : ∀ n d np ni nm nmin rules k ind rule, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → rule ∈ rules.val → rule.rhs.val < arenaLen t₀.scope.nodes :=
    fun n d np ni nm nmin rules k ind rule hd hk hmem => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      obtain ⟨raw, hraw, _⟩ := hE0.rhsClosed n r np ni nm nmin rules k ind rule hr hk hmem
      exact rawTermDenotes_lt hok0.terms.nodesWF hraw
  have hDeclResLt : ∀ n d np ni ctors rec refl nst all res idx, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t₀.u.levels :=
    fun n d np ni ctors rec refl nst all res idx hd hk => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      exact hE0.resLevel n r np ni ctors rec refl nst all res idx hr hk
  intro Δ f hDer hLoc hForm
  rw [hW0Eq]
  refine derives_restrict_core (W₁ := staticWorld t₁ ev ctx kn)
    (nd₀ := (staticWorld t₀ ev ctx kn).node)
    (sl₀ := (staticWorld t₀ ev ctx kn).srcLevel)
    (lv₀ := (staticWorld t₀ ev ctx kn).level)
    (N := arenaLen t₀.scope.nodes) (L := arenaLen t₀.u.levels)
    (fun he h => node_down hok0.terms.nodesWF hxN he h)
    (fun {e nd} h => by cases nd <;> exact children_lt_of_storeOK hok0 h)
    (fun h => hok0.terms.levelsIn _ _ h)
    (fun h => hok0.terms.levelsIn _ _ h)
    (fun hl => staticWorld_level_eq_of_lt hlw0 hxL hl)
    (fun hus h => by rw [← hW0Eq]; exact args_down hlw0 hxL hus h)
    (fun h hl => by rw [← hW0Eq]; exact levelUsesOnly_down hlw0 hxL h hl)
    hDeclTyLt hDeclValLt hDeclRhsLt hDeclResLt
    (fun e σ σ' he ⟨hs, hc⟩ => by
      rw [← hW0Eq]
      exact ⟨hs, fun i hna => hc i (fun ha => hna ((avoids_iff_of_lt hok0 hxN he).mpr ha))⟩)
    (fun P hP hp => by
      rw [← hW0Eq]
      cases P with
      | pi _ _ b => exact (avoids_iff_of_lt hok0 hxN hP.2.1).mpr hp
      | lamType _ _ b => exact (avoids_iff_of_lt hok0 hxN hP.2.1).mpr hp
      | _ => cases hp)
    (fun x y hx hy hsc => by
      rw [← hW0Eq]
      cases x <;> cases y <;> simp only [SameClosure] at hsc ⊢
      · obtain ⟨hd, hb, h1, h2, h3⟩ := hsc
        exact ⟨hd, hb, fun i hna => h1 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.1).mpr ha)),
          fun i hna => h2 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.2.1).mpr ha)), h3⟩
      · obtain ⟨hd, hb, h1, h2, h3⟩ := hsc
        exact ⟨hd, hb, fun i hna => h1 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.1).mpr ha)),
          fun i hna => h2 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.2.1).mpr ha)), h3⟩)
    (fun ol ⟨hk, d, val, hints, dom, body, hd, hdk, hsafe, hnd⟩ => by
      rw [← hW0Eq]
      exact ⟨hk, d, val, hints, dom, body, hd, hdk, hsafe,
        node_down hok0.terms.nodesWF hxN (hDeclValLt ol d val hints hd hdk) hnd⟩)
    (fun e he h => by rw [← hW0Eq]; exact stringTypeSchema_restrict_arenas hok0 hlw0 hE0 hxN hxL he h)
    (fun n ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hpos⟩ => by
      rw [← hW0Eq]
      exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk,
        by rw [← staticWorld_level_eq_of_lt hlw0 hxL (hDeclResLt n d np ni ctors rec refl nst all res idx hd hk)]; exact hlv, hpos⟩)
    (fun n b ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ => by
      rw [← hW0Eq]
      exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk,
        by rw [← staticWorld_level_eq_of_lt hlw0 hxL (hDeclResLt n d np ni ctors rec refl nst all res idx hd hk)]; exact hlv, hiff⟩)
    (fun n i h => by rw [← hW0Eq]; exact absentArg_restrict_arenas hok0 hE0 hxN h)
    hDer hLoc hForm

/-! ### 4. Store Reset Arena Restriction (`clear` / `release_values`) -/

private theorem nativeOK_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {s : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hNat1 : NativeOK (staticWorld t₁ ev ctx kn) ⟨s, ev⟩) :
    NativeOK (staticWorld t₀ ev ctx kn) ⟨s, ev⟩ := by
  intro n yes hm
  have h1 := hNat1 n yes hm
  have hAuthEq : (staticWorld t₁ ev ctx kn).authorized n ↔ (staticWorld t₀ ev ctx kn).authorized n := by
    unfold staticWorld; dsimp only
    exact ⟨fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mp b⟩,
           fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mpr b⟩⟩
  exact fun hy => hAuthEq.mp (h1 hy)

private theorem signaturesOK_init_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {s : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hSig1 : SignaturesOK (staticWorld t₁ ev ctx kn) Ghost.init ⟨s, ev⟩) :
    SignaturesOK (staticWorld t₀ ev ctx kn) Ghost.init ⟨s, ev⟩ := by
  intro n sig hm
  obtain ⟨hp, ha⟩ := hSig1 n sig hm
  refine ⟨fun i hi hb => ?_, fun i hi hb => absentArg_restrict_arenas hok0 hE0 hxN (ha i hi hb)⟩
  intro Δ hcur _
  have hLoc : LocalsInBase (arenaLen t₀.scope.nodes) Δ := fun lid l hl => by
    have := hcur lid; rw [hl] at this; cases this
  exact (derives_restrict_arenas hok0 hlw0 hE0 hxN hxL (hp i hi hb Δ hcur trivial) hLoc trivial).1

/-- `Store::clear` restricts `StoreInv` from an extended arena `t₁` back to the base arena `t₀`
while keeping `signatures`, `native`, and `generation`. -/
theorem store_clear_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {G : Ghost} {s s' : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hinv : StoreInv (staticWorld t₁ ev ctx kn) G s ev)
    (h : nbe.Store.clear s = Result.ok s') :
    StoreInv (staticWorld t₀ ev ctx kn) Ghost.init s' ev ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hinv1, hctx, hsig, hnat, hgen⟩ := store_clear_inv hinv h
  obtain ⟨hpost, _, _, _⟩ := store_clear_spec hinv.clearable h
  exact ⟨storeInv_of_post_init hpost hinv1.levels
      (nativeOK_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.native)
      (signaturesOK_init_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.signatures),
    hctx, hsig, hnat, hgen⟩

/-- `Store::release_values` restricts `StoreInv` from an extended arena `t₁` back to the base
arena `t₀` while keeping `signatures`, `native`, and `generation`. -/
theorem store_release_values_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {G : Ghost} {s s' : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hinv : StoreInv (staticWorld t₁ ev ctx kn) G s ev)
    (h : nbe.Store.release_values s = Result.ok s') :
    StoreInv (staticWorld t₀ ev ctx kn) Ghost.init s' ev ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hinv1, hctx, hsig, hnat, hgen⟩ := store_release_values_inv hinv h
  have hpost' : StorePostInit s' := by
    unfold nbe.Store.release_values core.mem.take at h
    obtain ⟨⟨_, _⟩, hhm, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    obtain ⟨⟨_, _⟩, hhm1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hhm1⟩ := bind_eq_ok hhm1
    cases Result.ok_injective hhm1
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hpost, _, _, _⟩ := store_default_spec hs1
    cases hpost with
    | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
      exact ⟨by cases hcl; constructor <;> assumption,
        by cases hemp; constructor <;> assumption,
        hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩
  exact ⟨storeInv_of_post_init hpost' hinv1.levels
      (nativeOK_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.native)
      (signaturesOK_init_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.signatures),
    hctx, hsig, hnat, hgen⟩

#print axioms builtins_validate_priv_ext
#print axioms staticWorld_extends_of_priv_ext
#print axioms derives_restrict_arenas
#print axioms store_clear_restrict_arenas
#print axioms store_release_values_restrict_arenas

end Layered.Check
