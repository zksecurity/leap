import Layered.Check.LocalInv
import Layered.Check.Checker
import Layered.Check.EnvOKSteps
import Layered.Check.WorldPrefix
import Layered.Nbe.Physical.WorldTransport

/-!
# The Engine Invariant across Term Store Writes

Between engine calls, checker code writes the engine's term store: it interns nodes and levels.
The engine's world then grows. `OuterOK` collects what the world of an engine needs to match it: the
term store and environment invariants, the node and metadata overlays, and the facts about native
arithmetic. A term store write that only extends the arenas keeps `OuterOK`, and carries `Inv` from
the engine's world to the world of the written engine.

A name is natively authorized when it matches a reference package, which reads declarations through
the term store. `NativeAuthorizedFrame` states that the names that match are the same on every term
store whose arenas extend one the environment lives in.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The same names match a reference package on a term store whose arenas extend one the
environment's declarations live in. -/
def NativeAuthorizedFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
    (n : U32), StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t ev ctx rows →
    ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
    (NativeMatch t' ev ctx n ↔ NativeMatch t ev ctx n)

/-- What the world of an engine needs to match it. -/
structure OuterOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  nodes : NodeOverlayOK en
  metas : MetaOverlayOK en
  env : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  nat : ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)

theorem OuterOK.world {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en) :
    WorldMatches (engineWorld en) en :=
  engineWorld_matches h.store h.levels h.nodes h.metas h.env h.known h.nat

/-- The world of an engine reads only its terms, environment, context and known constants. -/
theorem engineWorld_congr {en en' : nbe.Engine} (ht : en'.t = en.t) (henv : en'.env = en.env)
    (hctx : en'.context = en.context) (hkn : en'.known = en.known) : engineWorld en' = engineWorld en := by
  have hname : nbe.View.name (engineView en') = nbe.View.name (engineView en) :=
    funext fun _ => view_name_env (show (engineView en').env = (engineView en).env from henv)
  have hdecl : nbe.View.decl (engineView en') = nbe.View.decl (engineView en) :=
    funext fun _ => view_decl_env (show (engineView en').env = (engineView en).env from henv)
  unfold engineWorld
  rw [hname, hdecl, ht, henv, hctx, hkn]

/-- An engine whose arenas extend `en`'s, over the same environment and context, has the same
natively authorized names. -/
theorem NativeAuthorizedFrame.authorized_iff (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} (ho : OuterOK rows en) (hxN : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hxL : ArenaExtends en.t.u.levels en'.t.u.levels) (henv : en'.env = en.env)
    (hctx : en'.context = en.context) (n : U32) :
    (engineWorld en').authorized n ↔ (engineWorld en).authorized n := by
  have hname : nbe.View.name (engineView en') = nbe.View.name (engineView en) :=
    funext fun _ => view_name_env (show (engineView en').env = (engineView en).env from henv)
  have ha := hF en.t en'.t en.env en.context rows n ho.store ho.levels ho.env hxN hxL
  simp only [engineWorld, hname, henv, hctx, ha]

/-- A term store write that extends the arenas, together with appending checker locals, keeps
`OuterOK` and carries `Inv` to the world of the written engine, which extends the world of the
original one. -/
theorem _root_.Layered.Nbe.Physical.Inv.term_step (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms} {lv : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {xs : List (U32 × Option U32)}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hlv : lv.val = en.locals.val ++ xs)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hxN : ArenaExtends en.t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends en.t.u.levels t'.u.levels)
    (hmb : MetaOverlayOK { en with t := t', locals := lv, local_binders := lb }) :
    Inv (engineWorld { en with t := t', locals := lv, local_binders := lb }) G Δ
        { en with t := t', locals := lv, local_binders := lb } ∧
      OuterOK rows { en with t := t', locals := lv, local_binders := lb } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t', locals := lv, local_binders := lb }) := by
  have hiff := hF.authorized_iff (en' := { en with t := t', locals := lv, local_binders := lb }) ho hxN hxL
    rfl rfl
  have hauth : NativeAuthorizedPersists en { en with t := t', locals := lv, local_binders := lb } :=
    fun n h => (hF en.t t' en.env en.context rows n ho.store ho.levels ho.env hxN hxL).mpr h
  have hX : WorldExtends (engineWorld en) (engineWorld { en with t := t', locals := lv, local_binders := lb }) :=
    engineWorld_extends hxN hxL rfl rfl hauth
  have ho' : OuterOK rows { en with t := t', locals := lv, local_binders := lb } :=
    { store := hok
      levels := hlw
      inst := hinst
      nodes := fun k x h => hxN _ _ (ho.nodes k x h)
      metas := hmb
      env := ho.env.grow hxN ho.levels.mem hlw.mem hxL
      known := ho.known
      nat := fun n hn => by
        obtain ⟨hz, hs⟩ := ho.nat n ((hiff n).mp hn)
        refine ⟨fun z hz' => ?_, fun s hs' => ?_⟩
        · rw [hX.known] at hz' ⊢
          exact (hz z hz').mono_world hX
        · rw [hX.known] at hs' ⊢
          exact (hs s hs').mono_world hX }
  have hwM : WorldMatches (engineWorld { en with t := t', locals := lv, local_binders := lb }) en :=
    engineWorld_matches_prefix ho'.world ho.store ho.levels ho.nodes ho.metas ho.env hxN hxL
      rfl rfl rfl hauth
  exact ⟨Inv.withLocals (hinv.mono_world hX hwM) t' lv lb xs hlv ho'.world, ho', hX⟩

#print axioms Layered.Nbe.Physical.Inv.term_step

/-- The world of an engine and `OuterOK` survive an engine call, which keeps the terms, environment,
context, known constants, overlays and checker locals. -/
theorem OuterOK.of_post {rows : U32 → Option env.Decl} {W : World} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} (ho : OuterOK rows en) (hp : EnginePost W G Δ en en' G') :
    OuterOK rows en' ∧ engineWorld en' = engineWorld en := by
  have hW : engineWorld en' = engineWorld en :=
    engineWorld_congr hp.sameT hp.sameEnv hp.sameSynContext hp.sameKnown
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hW⟩
  · rw [hp.sameT]; exact ho.store
  · rw [hp.sameT]; exact ho.levels
  · rw [hp.sameT]; exact ho.inst
  · intro k x hx; rw [hp.sameNodes] at hx; rw [hp.sameT]; exact ho.nodes k x hx
  · intro k x hx; rw [hp.sameMeta] at hx; rw [hp.sameT]; exact ho.metas k x hx
  · rw [hp.sameT, hp.sameEnv, hp.sameSynContext]; exact ho.env
  · rw [hp.sameEnv, hp.sameSynContext, hp.sameKnown]; exact ho.known
  · rw [hW]; exact ho.nat

/-- `Terms::node` writes only the term scope. -/
theorem terms_node_scopeOnly {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨i', _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `Terms::node` on an engine's terms. -/
theorem _root_.Layered.Nbe.Physical.Inv.node_step (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hr : RawOfNode (arenaCell en.t.scope.nodes) n r)
    (h : term.Terms.node en.t n = ok (i, t')) :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) ∧
      ArenaExtends en.t.scope.nodes t'.scope.nodes ∧ ArenaExtends en.t.u.levels t'.u.levels ∧
      ArenaExtends en.t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨hok', hxN, hu, hraw⟩ := terms_node_store_ok ho.store hr h
  obtain ⟨-, -, -, -, hxM, -⟩ := terms_node_spec ho.store.terms.wf h
  have hxL : ArenaExtends en.t.u.levels t'.u.levels := by rw [hu]; exact ArenaExtends.refl _
  have hlw : LevelArenaWF t'.u.levels := by rw [hu]; exact ho.levels
  have hinst : InstOK t' := ho.inst.scope_grow (terms_node_scopeOnly h) hxN
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' hlw hinst hxN hxL (fun k x h => hxM _ _ (ho.metas k x h))
  exact ⟨hinv', ho', hX, hxN, hxL, hxM, hraw⟩

/-- Interning levels into an engine's terms. -/
theorem _root_.Layered.Nbe.Physical.Inv.level_step (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {en : nbe.Engine} {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (h : LevelSteps en.t t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) ∧
      t'.scope = en.t.scope ∧ ArenaExtends en.t.u.levels t'.u.levels := by
  obtain ⟨hs, hok', hlw, hinst, hxL⟩ := h.ok ho.store ho.levels ho.inst
  have hxN : ArenaExtends en.t.scope.nodes t'.scope.nodes := by rw [hs]; exact ArenaExtends.refl _
  have hxM : ArenaExtends en.t.scope.«meta» t'.scope.«meta» := by rw [hs]; exact ArenaExtends.refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' hlw hinst hxN hxL (fun k x h => hxM _ _ (ho.metas k x h))
  exact ⟨hinv', ho', hX, hs, hxL⟩

/-- Changing the engine's binder depth or recursion depth keeps `Inv`. -/
theorem _root_.Layered.Nbe.Physical.Inv.with_depths {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (h : Inv W G Δ en)
    (d depth : U32) : Inv W G Δ { en with d := d, depth := depth } :=
  { h with
    world := h.world.of_same_static rfl rfl rfl rfl rfl rfl
    frame := { h.frame with }
    extra := { h.extra with } }

/-- Changing the engine's reduction budget keeps `Inv`. -/
theorem _root_.Layered.Nbe.Physical.Inv.with_budget {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (h : Inv W G Δ en) (b : limits.Budget) : Inv W G Δ { en with budget := b } :=
  { h with
    world := h.world.of_same_static rfl rfl rfl rfl rfl rfl
    frame := { h.frame with }
    extra := { h.extra with } }

theorem OuterOK.with_budget {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en)
    (b : limits.Budget) : OuterOK rows { en with budget := b } :=
  { h with }

theorem OuterOK.with_depths {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en)
    (d depth : U32) : OuterOK rows { en with d := d, depth := depth } :=
  { h with }

end Layered.Check
