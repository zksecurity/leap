import Layered.Check.TermStep
import Layered.Check.VerifierEngine

/-! Term writes by the native verifier extend its world with native authorization disabled. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem verifier_term_step {en : nbe.Engine} {t : term.Terms} {rows : U32 → Option env.Decl} {G Δ}
    (inv : Inv (natFree (engineWorld en)) G Δ en)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels)
    (envOK : EnvOK en.t en.env en.context rows) (known : KnownOK en.env en.context en.known)
    (nodes : NodeOverlayOK en) (declMeta : DeclMetaAgrees en.decl_meta en.env)
    (store' : StoreOK t.u.levels t.scope) (levels' : LevelArenaWF t.u.levels)
    (growN : TermArenasExtend en.t.scope t.scope)
    (growL : ArenaExtends en.t.u.levels t.u.levels) (inst : InstOK en.t) (inst' : InstOK t) :
    Inv (natFree (engineWorld { en with t := t })) G Δ { en with t := t } ∧
      WorldExtends (natFree (engineWorld en)) (natFree (engineWorld { en with t := t })) := by
  obtain ⟨hinv', -, hxw⟩ := Inv.term_stepIn (A := false) (lv := en.locals) (lb := en.local_binders) (xs := [])
    (fun h => nomatch h) inv ⟨store, levels, inst, nodes, declMeta, envOK, known, trivial⟩ (List.append_nil _).symm
    store' levels' inst' growN growL
  exact ⟨hinv', hxw⟩

end Layered.Check
