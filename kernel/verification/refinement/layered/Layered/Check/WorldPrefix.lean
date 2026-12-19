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

theorem view_nonrec_env {vw1 vw2 : nbe.View} {n : U32} (h : vw1.env = vw2.env)
    (hm : vw1.decl_meta = vw2.decl_meta) :
    nbe.View.nonrec_structure vw1 n = nbe.View.nonrec_structure vw2 n := by
  unfold nbe.View.nonrec_structure; rw [h, hm]

private theorem res_bind_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem engine_fail_fst {T1 : Type _} (inst : core.convert.Into T1 nbe.Failure)
    (e1 e2 : nbe.Engine) (x : T1) :
    Aeneas.Std.bind (nbe.Engine.fail inst e1 x) (fun p => Result.ok p.1) =
    Aeneas.Std.bind (nbe.Engine.fail inst e2 x) (fun p => Result.ok p.1) := by
  unfold nbe.Engine.fail
  simp only [Aeneas.Std.bind_assoc, bind_ok]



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
    (hxN : TermArenasExtend M.t.scope F.t.scope) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (henv : F.env = M.env) (hkn : F.known = M.known) (hauth : NativeAuthorizedPersists M F) :
    WorldExtends (engineWorld M) (engineWorld F) := by
  refine
    { node := fun _ _ h => hxN.cells _ _ h
      srcLevel := fun _ _ h => hxL _ _ h
      level := fun _ _ h => engineWorld_level.mpr (LvlEval.mono hxL (engineWorld_level.mp h))
      decl := fun _ _ h => by rw [engineWorld_decl_env henv]; exact h
      known := hkn
      natOp := fun n op h => ?_
      authorized := fun n h => ?_ }
  · have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) :=
      funext fun _ => view_name_env (show (engineView F).env = (engineView M).env from henv)
    have hop : (engineWorld F).natOp = (engineWorld M).natOp := by
      funext n; simp only [engineWorld]; rw [hname]
    rw [hop]; exact h
  · have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) :=
      funext fun _ => view_name_env (show (engineView F).env = (engineView M).env from henv)
    simp only [engineWorld, hname] at h ⊢
    exact ⟨h.1, hauth n h.2⟩






end Layered.Check
