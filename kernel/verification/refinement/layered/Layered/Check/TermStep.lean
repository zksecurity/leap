import Layered.Check.NativeMatches
import Layered.Check.Checker
import Layered.Check.EnvOKSteps
import Layered.Check.WorldPrefix
import Layered.Nbe.Physical.WorldTransport
import Layered.Stateful.Reframe
import Layered.Check.WorldMatches

/-!
# The Engine Invariant across Term Store Writes

Between engine calls, checker code writes the engine's term store: it interns nodes and levels.
The engine's world then grows. `OuterOK` collects what the world of an engine needs to match it: the
term store and environment invariants, the node and metadata overlays, and the facts about native
arithmetic. A term store write that only extends the arenas keeps `OuterOK`, and carries `Inv` from
the engine's world to the world of the written engine.

A verifier receipt transfers along term arena growth and back to a well-formed store containing the environment’s declarations.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem NatReservedOK.mono_world {W W' : World} (hX : WorldExtends W W') (h : NatReservedOK W) : NatReservedOK W' := by
  obtain ⟨hz, hs⟩ := h
  refine ⟨fun z hz' => ?_, fun s hs' => ?_⟩
  · rw [hX.known] at hz' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hz z hz'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩
  · rw [hX.known] at hs' ⊢
    obtain ⟨hk, d, hd, hsafe⟩ := hs s hs'
    exact ⟨hk, d, hX.decl _ _ hd, hsafe⟩

/-- What the world of an engine needs to match it. -/
structure OuterOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  nodes : NodeOverlayOK en
  declMeta : DeclMetaAgrees en.decl_meta en.env
  env : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  nat : ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)

theorem OuterOK.world {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en) :
    WorldMatches (engineWorld en) en := by
  exact engineWorld_matches h.store h.levels h.nodes h.declMeta h.env h.known h.nat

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
theorem NativeAuthorizedFrame.authorized_iff {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} (ho : OuterOK rows en) (hxN : TermArenasExtend en.t.scope en'.t.scope)
    (hxL : ArenaExtends en.t.u.levels en'.t.u.levels) (henv : en'.env = en.env)
    (hctx : en'.context = en.context) (n : U32) :
    (engineWorld en').authorized n ↔ (engineWorld en).authorized n := by
  change NativeMatch en'.t en'.env en'.context n ↔ NativeMatch en.t en.env en.context n
  rw [henv, hctx]
  exact nativeAuthorizedFrame en.t en'.t en.env en.context rows n ho.store ho.levels ho.env hxN hxL

/-- The world of an engine and `OuterOK` survive an engine call, which keeps the terms, environment,
context, known constants, overlays and checker locals. -/
theorem OuterOK.of_post {rows : U32 → Option env.Decl} {W : World} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} (ho : OuterOK rows en) (hp : EnginePost W G Δ en en' G') :
    OuterOK rows en' ∧ engineWorld en' = engineWorld en := by
  have hW : engineWorld en' = engineWorld en :=
    engineWorld_congr hp.sameT hp.sameEnv hp.sameSynContext hp.sameKnown
  have hnodes : NodeOverlayOK en' :=
    ⟨fun k x h => by rw [hp.samePacked] at h; rw [hp.sameT]; exact ho.nodes.1 k x h,
      fun k x h => by rw [hp.sameExtra] at h; rw [hp.sameT]; exact ho.nodes.2 k x h⟩
  refine ⟨⟨by rw [hp.sameT]; exact ho.store, by rw [hp.sameT]; exact ho.levels, by rw [hp.sameT]; exact ho.inst,
    hnodes, by rw [hp.sameDeclMeta, hp.sameEnv]; exact ho.declMeta,
    by rw [hp.sameT, hp.sameEnv, hp.sameSynContext]; exact ho.env,
    by rw [hp.sameEnv, hp.sameSynContext, hp.sameKnown]; exact ho.known, by rw [hW]; exact ho.nat⟩, hW⟩

/-- `Terms::node` writes only the term scope. -/
theorem terms_node_scopeOnly {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = Result.ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨i', _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- Changing the engine's binder depth or recursion depth keeps `Inv`. -/
theorem _root_.Layered.Nbe.Physical.Inv.with_depths {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (h : Inv W G Δ en)
    (d depth : U32) : Inv W G Δ { en with d := d, depth := depth } := by
  have hw : WorldMatches W { en with d := d, depth := depth } :=
    { h.world with
      knownReserved := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with d := d, depth := depth }) (en2 := en) rfl rfl hk
        exact h.world.knownReserved k what n e1 hc he1
      knownDecl := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with d := d, depth := depth }) (en2 := en) rfl rfl hk
        exact h.world.knownDecl k what n e1 hc he1 }
  reframe h using [] with [hw]

/-- Changing the engine's reduction budget keeps `Inv`. -/
theorem _root_.Layered.Nbe.Physical.Inv.with_budget {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (h : Inv W G Δ en) (b : limits.Budget) : Inv W G Δ { en with budget := b } := by
  have hw : WorldMatches W { en with budget := b } :=
    { h.world with
      knownReserved := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with budget := b }) (en2 := en) rfl rfl hk
        exact h.world.knownReserved k what n e1 hc he1
      knownDecl := fun k what n en' hc hk => by
        obtain ⟨e1, he1⟩ := engine_known_ok_of_fields (en1 := { en with budget := b }) (en2 := en) rfl rfl hk
        exact h.world.knownDecl k what n e1 hc he1 }
  reframe h using [] with [hw]

theorem OuterOK.with_budget {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en)
    (b : limits.Budget) : OuterOK rows { en with budget := b } := by
  have hW : engineWorld { en with budget := b } = engineWorld en := engineWorld_congr rfl rfl rfl rfl
  exact ⟨h.store, h.levels, h.inst, h.nodes, h.declMeta, h.env, h.known, by rw [hW]; exact h.nat⟩

theorem OuterOK.with_depths {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en)
    (d depth : U32) : OuterOK rows { en with d := d, depth := depth } := by
  have hW : engineWorld { en with d := d, depth := depth } = engineWorld en := engineWorld_congr rfl rfl rfl rfl
  exact ⟨h.store, h.levels, h.inst, h.nodes, h.declMeta, h.env, h.known, by rw [hW]; exact h.nat⟩

end Layered.Check
