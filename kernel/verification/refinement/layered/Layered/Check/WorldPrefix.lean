import Layered.Check.WorldMatches
import Layered.Nbe.WorldMono

/-!
# A Later Engine's World Matches an Earlier Engine

When engine `F`'s term arenas extend engine `M`'s and both share their environment, context and
known constants, the world of `F` matches `M`: every read through `M`'s view agrees with `F`'s
arenas, and the world of `F` extends the world of `M`. Native arithmetic authorization, which reads
whole declarations through the term store, is a premise: it must keep a positive answer on the
extended store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A level evaluation in an extended arena reads the same cells below the original length. -/
theorem LvlEval.of_extends {a b : verified_arena.Arena level_ast.Univ} (hx : ArenaExtends a b)
    (hw : LevelArenaWF a) : ∀ {l : U32} {u : Lvl}, LvlEval (arenaCell b) l u →
      l.val < arenaLen a → LvlEval (arenaCell a) l u := by
  intro l u h
  induction h with
  | zero hc =>
    intro hlt
    obtain ⟨x, hx'⟩ := arenaCell_of_lt hw.mem hlt
    rw [hx _ _ hx'] at hc
    cases hc
    exact .zero hx'
  | param hc =>
    intro hlt
    obtain ⟨x, hx'⟩ := arenaCell_of_lt hw.mem hlt
    rw [hx _ _ hx'] at hc
    cases hc
    exact .param hx'
  | succ hc _ ih =>
    intro hlt
    obtain ⟨x, hx'⟩ := arenaCell_of_lt hw.mem hlt
    rw [hx _ _ hx'] at hc
    cases hc
    have hear : _ < _ := hw.earlier _ _ hx'
    exact .succ hx' (ih (by omega))
  | max hc _ _ iha ihb =>
    intro hlt
    obtain ⟨x, hx'⟩ := arenaCell_of_lt hw.mem hlt
    rw [hx _ _ hx'] at hc
    cases hc
    obtain ⟨ha, hb⟩ := hw.earlier _ _ hx'
    exact .max hx' (iha (by omega)) (ihb (by omega))
  | imax hc _ _ iha ihb =>
    intro hlt
    obtain ⟨x, hx'⟩ := arenaCell_of_lt hw.mem hlt
    rw [hx _ _ hx'] at hc
    cases hc
    obtain ⟨ha, hb⟩ := hw.earlier _ _ hx'
    exact .imax hx' (iha (by omega)) (ihb (by omega))

theorem view_decl_env {vw1 vw2 : nbe.View} {n : U32} (h : vw1.env = vw2.env) :
    nbe.View.decl vw1 n = nbe.View.decl vw2 n := by
  unfold nbe.View.decl; rw [h]

theorem view_name_env {vw1 vw2 : nbe.View} {n : U32} (h : vw1.env = vw2.env) :
    nbe.View.name vw1 n = nbe.View.name vw2 n := by
  unfold nbe.View.name; rw [h]

theorem view_nonrec_env {vw1 vw2 : nbe.View} {n : U32} (h : vw1.env = vw2.env) :
    nbe.View.nonrec_structure vw1 n = nbe.View.nonrec_structure vw2 n := by
  unfold nbe.View.nonrec_structure; rw [h]

theorem view_known_env {vw1 vw2 : nbe.View} {k : Option U32} {what : Str} (h : vw1.env = vw2.env)
    (hc : vw1.context = vw2.context) :
    nbe.View.impl.known vw1 k what = nbe.View.impl.known vw2 k what := by
  unfold nbe.View.impl.known; simp only [h, hc, view_decl_env h]

theorem engineWorld_decl_env {M F : nbe.Engine} (henv : F.env = M.env) :
    (engineWorld F).decl = (engineWorld M).decl := by
  funext n
  simp only [engineWorld]
  rw [view_decl_env (vw1 := engineView F) (vw2 := engineView M) henv]

/-- Native arithmetic authorization answering yes on `M`'s term store still does on `F`'s. -/
def NativeAuthorizedPersists (M F : nbe.Engine) : Prop :=
  ∀ n, NativeMatch M.t M.env M.context n → NativeMatch F.t F.env F.context n

/-- The world of an engine whose term arenas extend `M`'s, over the same environment and known
constants, extends the world of `M`. -/
theorem engineWorld_extends {M F : nbe.Engine}
    (hxN : ArenaExtends M.t.scope.nodes F.t.scope.nodes) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (henv : F.env = M.env) (hkn : F.known = M.known) (hauth : NativeAuthorizedPersists M F) :
    WorldExtends (engineWorld M) (engineWorld F) where
  node _ _ h := hxN _ _ h
  srcLevel _ _ h := hxL _ _ h
  level _ _ h := engineWorld_level.mpr (LvlEval.mono hxL (engineWorld_level.mp h))
  decl _ _ h := by rw [engineWorld_decl_env henv]; exact h
  known := hkn
  natOp n op h := by
    have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) :=
      funext fun _ => view_name_env (show (engineView F).env = (engineView M).env from henv)
    have hop : (engineWorld F).natOp = (engineWorld M).natOp := by
      funext n; simp only [engineWorld]; rw [hname]
    rw [hop]; exact h
  authorized n h := by
    have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) :=
      funext fun _ => view_name_env (show (engineView F).env = (engineView M).env from henv)
    simp only [engineWorld, hname] at h ⊢
    exact ⟨h.1, hauth n h.2⟩

#print axioms engineWorld_extends

/-- The world of a later engine `F` matches an earlier engine `M` whose term arenas it extends. -/
theorem engineWorld_matches_prefix {M F : nbe.Engine} {rows : U32 → Option env.Decl}
    (hwF : WorldMatches (engineWorld F) F)
    (hok : StoreOK M.t.u.levels M.t.scope) (hlw : LevelArenaWF M.t.u.levels)
    (hnb : NodeOverlayOK M) (hmb : MetaOverlayOK M)
    (hE : EnvOK M.t M.env M.context rows)
    (hxN : ArenaExtends M.t.scope.nodes F.t.scope.nodes) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (henv : F.env = M.env) (hctx : F.context = M.context) (hkn : F.known = M.known)
    (hauth : NativeAuthorizedPersists M F) :
    WorldMatches (engineWorld F) M where
  srcLevels := ⟨hlw.mem, fun _ _ h => engineWorld_level.mpr (LvlEval.mono hxL h),
    fun _ _ hlt h => LvlEval.of_extends hxL hlw (engineWorld_level.mp h) hlt⟩
  node vw e n hvw hn := hxN _ _ (engineWorld_node hok.terms.nodesWF hnb vw e n hvw hn)
  decl vw n d hvw hd := by
    rw [view_eq hvw] at hd
    exact hwF.decl (engineView F) n d rfl (by rw [view_decl_env (show (engineView F).env = (engineView M).env from henv)]; exact hd)
  cls vw n c hvw hc := by
    rw [view_eq hvw] at hc
    exact hwF.cls (engineView F) n c rfl (by rw [view_class_env_only (show (engineView F).env = (engineView M).env from henv)]; exact hc)
  known := hkn.symm.trans hwF.known
  metaHasFree := world_metaHasFree (fun _ _ h => hxN _ _ h) hok.terms hmb
    (fun vw e n hvw hn => arenaCell_some_lt hok.terms.nodesWF (engineWorld_node hok.terms.nodesWF hnb vw e n hvw hn))
  metaHasFreeTrue := world_metaHasFreeTrue (fun _ _ h => hxN _ _ h) hok.terms hmb
  metaShortBound := world_metaShortBound (fun _ _ h => hxN _ _ h) hok.terms hmb
  metaPolymorphic := world_metaPolymorphic (fun _ _ h => hxN _ _ h) hok.terms hmb
    (fun _ _ h => engineWorld_level.mpr (LvlEval.mono hxL h)) (fun _ _ h => hxL _ _ h)
  metaKeySupportClosed := world_metaKeySupportClosed (fun _ _ h => hxN _ _ h) hok.terms hmb
  metaKeySupportMasked := world_metaKeySupportMasked (fun _ _ h => hxN _ _ h) hok.terms hmb
  metaMask := world_metaMask (fun _ _ h => hxN _ _ h) hok.terms hmb
  metaShortBoundLe := world_metaShortBoundLe (fun _ _ h => hxN _ _ h) hok.terms hmb
  levelZero := hwF.levelZero
  levelDefined := hwF.levelDefined
  argsDefined := hwF.argsDefined
  indResLevel n d np ni ctors rec refl nst all resLvl idx hd hk :=
    ⟨(engineWorld_indResLevel hE hlw n d np ni ctors rec refl nst all resLvl idx
      (by rw [← engineWorld_decl_env henv]; exact hd) hk).1,
      (hwF.indResLevel n d np ni ctors rec refl nst all resLvl idx hd hk).2⟩
  declNoFree := hwF.declNoFree
  knownReserved vw k what n hvw hk hres := by
    rw [view_eq hvw] at hres
    exact hwF.knownReserved (engineView F) k what n rfl (by rw [hkn]; exact hk)
      (by rw [view_known_env (show (engineView F).env = (engineView M).env from henv) (show (engineView F).context = (engineView M).context from hctx)]; exact hres)
  knownDecl vw k what n hvw hk hres := by
    rw [view_eq hvw] at hres
    exact hwF.knownDecl (engineView F) k what n rfl (by rw [hkn]; exact hk)
      (by rw [view_known_env (show (engineView F).env = (engineView M).env from henv) (show (engineView F).context = (engineView M).context from hctx)]; exact hres)
  natOpMatch vw n s op hvw hname hop := by
    rw [view_eq hvw] at hname
    exact hwF.natOpMatch (engineView F) n s op rfl (by rw [view_name_env (show (engineView F).env = (engineView M).env from henv)]; exact hname) hop
  nativeAuthorized n op hop h := by
    refine ⟨?_, hauth n (NativeMatch.of_authorized h)⟩
    simp only [engineWorld] at hop
    split at hop
    · rename_i hex; exact hex
    · cases hop
  authorizedNatReserved := hwF.authorizedNatReserved
  stringSchemaSupported hs W₀ hX := engineWorld_stringSchemaSupported hE.table hok.terms.nodesWF hlw hs W₀
    ((engineWorld_extends hxN hxL henv hkn hauth).trans hX)
  nonrecStructure vw n hvw h := by
    rw [view_eq hvw] at h
    exact hwF.nonrecStructure (engineView F) n rfl (by rw [view_nonrec_env (show (engineView F).env = (engineView M).env from henv)]; exact h)
  ctorFieldsFitU32 := hwF.ctorFieldsFitU32
  srcLevelCell _ _ h := hxL _ _ h
  srcLevelArenaWF := hlw
  nodeAvoids := hwF.nodeAvoids

#print axioms engineWorld_matches_prefix


end Layered.Check
