import Layered.Check.CheckBlockNested
import Layered.Check.EnvOKSteps
import Layered.Check.NativeMatches

/-!
# Native Authorization Frames

A name is natively authorized when it matches one of the embedded reference packages. A match reads
the term store at the handles reachable from the environment's declarations, the environment's name
arenas, resolutions and declarations, and accepts again wherever those reads answer the same. So the
names that match are kept by every step that extends the arenas and keeps the resolutions and
declarations, and are the same over term stores and environments that agree on what a match reads.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- Resolution reads the environment only through its name map. -/
theorem resolve_congr {ev ev' : env.Environment} (hget : ∀ q, nameGet ev' q = nameGet ev q)
    (ctx : synthetic.Context) (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  cases hl : ctx.live
  · exact resolve_dead ev ev' ctx text hl
  · rw [resolve_live_get ev' ctx text hl, resolve_live_get ev ctx text hl, hget]

/-- Resolution keeps every name it finds over a name map that keeps its entries. -/
theorem resolve_keep {ev ev' : env.Environment} (hget : ∀ q a, nameGet ev q = Result.ok (some a) → nameGet ev' q = Result.ok (some a))
    (ctx : synthetic.Context) (text : Str) (m : U32) (h : synthetic.resolve ev ctx text = Result.ok (some m)) :
    synthetic.resolve ev' ctx text = Result.ok (some m) := by
  cases hl : ctx.live
  · rw [resolve_dead ev ev' ctx text hl]; exact h
  · rw [resolve_live_get ev ctx text hl] at h
    rw [resolve_live_get ev' ctx text hl]
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [hget _ _ ho, bind_ok]

theorem arenaExtends_of_cells {α : Type} {a b : verified_arena.Arena α} (hc : ∀ k, arenaCell b k = arenaCell a k) :
    ArenaExtends a b := fun i _ h => (hc i).trans h

theorem nativeAuthorizedFrame : NativeAuthorizedFrame := fun _ _ _ _ _ _ hok hlw hE hxN hxL =>
  ⟨NativeMatch.of_extends hok hlw hE hxN hxL,
    NativeMatch.mono hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ h => h) (fun _ _ h => h)⟩

#print axioms nativeAuthorizedFrame

theorem authorizedMono : AuthorizedMono := by
  intro t t' ev ev' rs rs' n _ _ hE hE' hxN hxL hrs _ hkeep _ hxK hget h
  refine NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends (hkeep hE.namesWF).2)
    (resolve_keep hget _) (fun m d hd => ?_) h
  have hr := hE.table.map m
  rw [hd] at hr
  rw [hE'.table.map m, hrs m d (Result.ok_injective hr).symm]

#print axioms authorizedMono

/-- Native authorization reads the environment only through its declarations and name tables. -/
theorem nativeMatch_env_congr {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context} {n : U32}
    (hd : ev'.decls = ev.decls) (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) : NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n := by
  have hget : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hK : IndexExtends ev.name_keys ev'.name_keys := by rw [hk]; exact IndexExtends.refl _
  have hK' : IndexExtends ev'.name_keys ev.name_keys := by rw [hk]; exact IndexExtends.refl _
  have hM : IndexExtends ev.names ev'.names := by rw [hn]; exact IndexExtends.refl _
  have hM' : IndexExtends ev'.names ev.names := by rw [hn]; exact IndexExtends.refl _
  constructor
  · exact NativeMatch.mono (ArenaExtends.refl _) (ArenaExtends.refl _) hK' hM'
      (fun text m h => (resolve_congr hget ctx text).symm.trans h) (fun m d h => by rw [← hd]; exact h)
  · exact NativeMatch.mono (ArenaExtends.refl _) (ArenaExtends.refl _) hK hM
      (fun text m h => (resolve_congr hget ctx text).trans h) (fun m d h => by rw [hd]; exact h)

theorem authorizedEnvCongr : AuthorizedEnvCongr := fun _ _ _ _ _ hd _ hn hm hk _ => nativeMatch_env_congr hd hn hm hk

#print axioms authorizedEnvCongr

end Layered.Check
