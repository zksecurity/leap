import Layered.Stateful.Native.LiteralRows

/-!
# Receipts for native literal dependencies

The verifier calls `authorized` in the order of its dependency list. A hit
uses the existing receipt and a miss runs the verifier. Each call restores
the same term and level cells, so the resulting receipts can be read with
the terms at the start of the loop.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check
open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Stateful.Native

def DependencyReceipts (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (closure : native.Closure) (deps : List native.Op) : Prop :=
  ∀ dep ∈ deps, ∃ text m, dep.spelling = .ok text ∧ closure.get text = .ok (some m) ∧
    NativeMatch t ev ctx m

private theorem dependency_receipts {ev : env.Environment} {ctx : synthetic.Context} {closure : native.Closure}
    {deps : List native.Op} {t out : term.Terms} {vs after : NativeVerdicts}
    {q rest : Cursor pureSignature} {owner : Option InputId} {k : nbe.Known}
    {rows : U32 → Option env.Decl}
    (calls : NativeDependencyRuns ev ctx closure deps t vs q out after rest)
    (flat : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (known : nbe.Known.new ev ctx = .ok k) (resolved : KnownResolutions ev ctx k)
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (legal : AllReplies (LegalReply pureClosures owner) q) :
    NativeRecordPost t out ev ctx rows after ∧ DependencyReceipts t ev ctx closure deps := by
  induction calls with
  | nil => exact ⟨.refl store levels inst envOK closed prior, fun _ mem => nomatch mem⟩
  | cons spelling read run _ ih =>
    obtain ⟨step, yes⟩ := authorized_verdictsP store levels inst envOK flat known resolved closed prior legal run
    obtain ⟨_, cut⟩ := body_prefix _ _ run
    obtain ⟨last, tail⟩ := ih step.store step.levels step.inst step.env step.closed step.verdicts
      (allReplies_suffix (cut ▸ legal))
    refine ⟨step.trans last, ?_⟩
    intro dep mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, spelling, read, NativeMatch.of_equal_cells step.arenas.symm
        step.store.terms.store store.terms.store step.levelCells.symm (yes rfl)⟩
    · obtain ⟨text, m, hd, get, receipt⟩ := tail dep later
      exact ⟨text, m, hd, get, NativeMatch.of_equal_cells step.arenas.symm
        step.store.terms.store store.terms.store step.levelCells.symm receipt⟩

/-- Selection, dependency receipts and the schema call refer to the same closure. -/
theorem literal_verifier_tail {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {k : nbe.Known} {vs after : NativeVerdicts} {owner : Option InputId} {q : Cursor pureSignature}
    {n : U32} {s : String} {rows : U32 → Option env.Decl}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows)
    (flat : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (known : nbe.Known.new ev ctx = .ok k) (resolved : KnownResolutions ev ctx k)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (verified : NativeVerifierRun t ev ctx vs n out after owner q)
    (spelling : native.spelling ev n = .ok s) (literal : native.Op.of (toStr s) = .ok none) :
    ∃ closure deps start next terms cursor,
      AllReplies (LegalReply pureClosures owner) start ∧
      LiteralVerifierSelection t ev k n (toStr s) (some closure) deps start next ∧
      DependencyReceipts t ev ctx closure deps.val ∧ NativeRecordPost t terms ev ctx rows after ∧
      AllReplies (LegalReply pureClosures owner) cursor ∧
      VerifyTailAny terms ev ctx n s none k closure (some ()) out cursor List.nil := by
  obtain ⟨printed, text, op, slots, closure, deps, _, _, start, next, printRun, deref, recognized,
      legalRow, newRun, legalKnown, selected, legalLoop, run⟩ :=
    nativeVerify_dependencies_startP verified.legal verified.returns
  have read := native_spelling_srcP flat verified.legal printRun
  obtain rfl := Result.ok_injective (read.symm.trans spelling)
  have txt := verifier_spelling deref recognized (by rintro rfl; exact selected.spelling)
  subst text
  obtain rfl := Result.ok_injective (recognized.symm.trans literal)
  obtain rfl := Result.ok_injective ((Leap.Host.Transfer.nbe.Known.new_src envOK.nameMapFlat
    legalRow newRun).symm.trans known)
  obtain ⟨j, terms, maps, cursor, last, calls, done⟩ := nativeVerifyLoop_dependenciesP 0#usize t vs next run
  obtain ⟨rfl, tail⟩ := nativeVerifyLoop_tailP last done
  obtain ⟨post, receipts⟩ := dependency_receipts calls flat known resolved store levels inst envOK closed prior legalLoop
  exact ⟨closure, deps, start, next, terms, cursor, legalKnown, selected, by simpa using receipts,
    post, calls.legal legalLoop, tail⟩

end Layered.Stateful.Native
