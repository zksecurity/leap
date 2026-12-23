import Layered.Stateful.Native.LiteralDependencies

/-! The initialized verifier at the point where it enters the literal schema.
Dependency checks preserve cells and level one extends the level arena. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {t u out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

theorem LiteralWorld.init {rows after n spelling closure q rest} {o : Option InputId}
    (h : LiteralWorld t ev ctx k kw S g K L P Bl)
    (post : NativeRecordPost t u ev ctx rows after)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (tail : VerifyTailAny u ev ctx n spelling none k closure (some ()) out q rest) :
    ∃ v w G Δ cursor stop,
      VState G Δ v ∧ VWorld v S g K (withTermsLevels L v.en.t) P Bl ∧
      v.en.env = ev ∧ v.en.known = k ∧ k.nat = some v.nat ∧ k.nat_succ = some v.succ ∧
      v.next = 0#u32 ∧ termCell v.en.t.scope = termCell t.scope ∧
      ArenaExtends t.u.levels v.en.t.u.levels ∧ AllReplies (LegalReply pureClosures o) cursor ∧
      VerifyDispatch v ev n spelling none k closure cursor (some (), w) stop := by
  obtain ⟨nat, zero, succ, _, _, _, en, one, built, boolean, checked, _,
    _, _, _, cursor, stop, hn, hz, hs, _, _, blank, engine, level, boolRun, dispatch, _⟩ := tail
  obtain ⟨_, cut1⟩ := body_prefix _ _ blank
  have legal2 := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨_, cut2⟩ := body_prefix _ _ engine
  have legal3 := allReplies_suffix (cut2 ▸ legal2)
  obtain ⟨_, cut3⟩ := body_prefix _ _ level
  have legal4 := allReplies_suffix (cut3 ▸ legal3)
  obtain ⟨_, cut4⟩ := body_prefix _ _ boolRun
  have phys : VerifyPhysOK u ev ctx k := ⟨post.store, post.levels, post.inst, ⟨_, post.env⟩,
    h.phys.nameKeysFlat, h.phys.knownRes, h.phys.declsMap⟩
  have eq : natFreeWorld u ev kw = natFreeWorld t ev kw := by
    unfold natFreeWorld
    rw [post.nodes, post.levelCells]
  have terms : withTerms L u = withTerms L t := by unfold withTerms; rw [post.nodes]
  obtain ⟨G, Δ, st, world⟩ :=
    verifier_init_state_world (S_drop := S) (L := L) (P := P) (Bl := Bl) (g := g) (K₀ := K)
      phys h.known h.ext hn hz hs legal2 engine legal3 level legal4 boolRun
      h.ps h.safe (h.levels.trans post.levelCells.symm)
      (eq.symm ▸ h.sub) (eq.symm ▸ h.clean) (eq.symm ▸ terms.symm ▸ h.agree)
      (eq.symm ▸ h.peano nat zero succ hn hz hs)
      (fun b ff tt hb => by
        obtain ⟨B, choice, fb, ff', ft, db, df, dt⟩ := h.bools b ff tt hb
        obtain ⟨kb, kf, kt⟩ := boolean_kept_of_clean phys.declsMap h.ext h.sub h.clean hb
        exact ⟨B, choice, eq.symm ▸ fb, eq.symm ▸ ff', eq.symm ▸ ft, kb, kf, kt, db, df, dt⟩)
  obtain ⟨_, _, st0, -, -, -, -, -, ht, he, -, hk⟩ :=
    verifier_state_newP post.store post.levels post.inst post.env h.known phys.knownRes legal2 engine
  obtain ⟨_, step, scope, -, -, -, -⟩ := verifier_oneP st0 legal3 level
  have scopeEq : built.scope = u.scope := scope.trans (congrArg term.Terms.scope ht)
  have ext : ArenaExtends u.u.levels built.u.levels := ht ▸ step.levelsExt
  exact ⟨⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩, checked, G, Δ, cursor, stop,
    st, world, he, hk, hn, hs, rfl, (congrArg termCell scopeEq).trans post.nodes,
    fun i x hx => ext i x (post.levelCells.symm ▸ hx), allReplies_suffix (cut4 ▸ legal4), dispatch⟩

end Layered.Stateful.Native
