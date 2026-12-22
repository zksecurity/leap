import Layered.Stateful.EngineBackingKeyP
import Layered.Check.VerifierLoopDecompP

/-! # Term-store backing and level-map flat preservation for the native verifier

Proves `Layered.Stateful.native_verify_backingP` and `Layered.Stateful.native_authorized_backingP`
returning `Layered.Stateful.TermsBackingKept t t' ∧ Layered.Session.MapKeep t t'` on any legal
cursor, with no zero-lease, well-formedness, or unpacked-base premise.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Host Leap.Host.Accessors Leap.Statement Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Layered.Check Layered.Stateful Layered.Session Layered.Stateful.BackingKey

set_option autoImplicit false

noncomputable section

namespace Layered.Stateful.BackingKey

derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.c
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.lit
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.prop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.c1
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.hole
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.app
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.arrow
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.konst
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.pi
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bool_lit
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.holds_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.holds
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bool_arrow2
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.eq
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.impl.nat
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.eq_nat
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.typed
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.app2
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.congruence
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.family
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.sig
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.measure
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mu
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.le
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.impl.succ
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.lt
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.rec_ty
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.pair
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.step_context
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_context
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.odd
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.dite
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.not
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.cdite
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.if_true
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_step
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_right
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_on_false
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_body
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.step_abstraction
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.eager
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.start
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_go
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.go_lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_ty
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.step_ty
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.step_lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fun_ty
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_step_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decidable
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_logic_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_measure_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_context
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.descent
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.recursion
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_recursion_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_lemma
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.lt_succ_self
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.reflects_decide
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.reflects
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.intro
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.relation
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decides
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.op_lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.unfolds_to_fix
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.euclid_call
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.euclid_on_false
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.euclid_body
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.euclid_lam
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.euclid_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mod_short
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mod_fits
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mod_branch_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mod_branch
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.impl.zero
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.mod_unfold_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_context
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.base_case
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.on_short
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.step
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.go
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.on_fits
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_step_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.on_zero
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.on_positive
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_entry_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.succ_succ
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.ble
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.beq
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.base
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.shift_right
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.shift_left
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.power
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.sub
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.add
-- Unfolding the four verifier loops for backing-key preservation.
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decides_bool_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.dite_schemas_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bits_function_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decides_bool
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.dite_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fix_common
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.bitwise
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.gcd
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.decides_le
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.fuel_recursion
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.modulo
derive_body_backing Leap.Host.Twin.Body.Kernel.native.Verifier.op

derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.constructor
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.open_else_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.open_else_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.open_else
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.utf8_branch
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.char_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.connective_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.branch_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.pack_bytes
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.string_list_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.bytes
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.string_schemas
derive_body_backing Leap.Host.Twin.Body.Kernel.native.literals.Verifier.byte_schemas

private theorem verifyTailAny_backingP {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {n : U32} {spelling : String} {op : Option native.Op} {slots : nbe.Known} {closure : native.Closure}
    {verdict : Option Unit} {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (tail : VerifyTailAny t ev ctx n spelling op slots closure verdict out q rest) :
    Layered.Stateful.TermsBackingKept t out ∧ Layered.Session.MapKeep t out := by
  obtain ⟨_, _, _, mark, _, hb, en, one, built, boolean, checked, rewindTerms,
    beforeEngine, afterEngine, afterOne, afterBool, afterOp,
    _, _, _, _, _, hdefRun, henRun, hsuccRun, hboolRun, hopRun, hparts, hrwRun⟩ := tail
  obtain ⟨_, cut1⟩ := body_prefix _ _ hdefRun
  have legal2 := allReplies_suffix (cut1 ▸ legal)
  have hEn : Fits.fits (termsBackingKey t) en :=
    Leap.Host.Twin.Body.Kernel.nbe.Engine.without_native.backing_body_frame
      owner (termsBackingKey t) t ev { ctx with «opaque» := none } hb native.DEPTH beforeEngine afterEngine en
      legal2 henRun (TermsFit.self t)
  obtain ⟨_, cut2⟩ := body_prefix _ _ henRun
  have legal3 := allReplies_suffix (cut2 ▸ legal2)
  have hBuilt : Fits.fits (termsBackingKey t) (one, built) :=
    Leap.Host.Twin.Body.Kernel.term.Terms.succ.backing_body_frame
      owner (termsBackingKey t) en.t 0#u32 afterEngine afterOne (one, built)
      legal3 hsuccRun hEn
  obtain ⟨_, cut3⟩ := body_prefix _ _ hsuccRun
  have legal4 := allReplies_suffix (cut3 ▸ legal3)
  obtain ⟨_, cut4⟩ := body_prefix _ _ hboolRun
  have legal5 := allReplies_suffix (cut4 ▸ legal4)
  have hOp : Fits.fits (termsBackingKey t) (verdict, checked) := by
    cases op with
    | some arith =>
      exact Leap.Host.Twin.Body.Kernel.native.Verifier.op.backing_body_frame
        owner (termsBackingKey t) _ arith n ev closure afterBool afterOp (verdict, checked)
        legal5 hopRun hBuilt.2
    | none =>
      rcases hopRun with ⟨_, call⟩ | ⟨_, size, _, call⟩
      · exact Leap.Host.Twin.Body.Kernel.native.literals.Verifier.string_schemas.backing_body_frame
          owner (termsBackingKey t) _ ev slots closure afterBool afterOp (verdict, checked)
          legal5 call hBuilt.2
      · exact Leap.Host.Twin.Body.Kernel.native.literals.Verifier.byte_schemas.backing_body_frame
          owner (termsBackingKey t) _ slots n closure size afterBool afterOp (verdict, checked)
          legal5 call hBuilt.2
  obtain ⟨_, cut5⟩ := hopRun.prefix
  have legal6 := allReplies_suffix (cut5 ▸ legal5)
  obtain ⟨store, hparts⟩ := hparts
  unfold nbe.Engine.into_parts at hparts
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hparts)
  have hOut : Fits.fits (termsBackingKey t) out :=
    Leap.Host.Twin.Body.Kernel.term.Terms.rewind.backing_body_frame
      owner (termsBackingKey t) checked.en.t mark afterOp rest out
      legal6 hrwRun hOp.2
  exact TermsFit.to_kept_map hOut

end Layered.Stateful.BackingKey

namespace Layered.Stateful

/-- Every returning generated `native.verify` run on a legal cursor preserves term-store backing
and the level map's flat base, without any zero-lease or well-formedness premise. -/
theorem native_verify_backingP {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Leap.Host.Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, t', vs'), rest)) :
    Layered.Stateful.TermsBackingKept t t' ∧ Layered.Session.MapKeep t t' :=
  native_verify_indP
    (Pre := fun _ _ => True)
    (P := fun t _ out _ => Layered.Stateful.TermsBackingKept t out ∧ Layered.Session.MapKeep t out)
    (fun _ => ⟨by simp [TermsBackingKept], .refl _⟩)
    (fun _ _ => trivial)
    (fun _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
    (fun _ _ _ h _ => h)
    (fun _ leg tail => BackingKey.verifyTailAny_backingP leg tail)
    trivial legal run

/-- Every returning generated `native.authorized` run on a legal cursor preserves term-store backing
and the level map's flat base, without any zero-lease or well-formedness premise. -/
theorem native_authorized_backingP {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs vs' : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Leap.Host.Twin.Body.Kernel.native.authorized t ev ctx vs n
      body.eval body.entry q = .ok ((accepted, t', vs'), rest)) :
    Layered.Stateful.TermsBackingKept t t' ∧ Layered.Session.MapKeep t t' :=
  native_authorized_indP
    (Pre := fun _ _ => True)
    (P := fun t _ out _ => Layered.Stateful.TermsBackingKept t out ∧ Layered.Session.MapKeep t out)
    (fun _ => ⟨by simp [TermsBackingKept], .refl _⟩)
    (fun _ _ => trivial)
    (fun _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
    (fun _ _ _ h _ => h)
    (fun _ leg tail => BackingKey.verifyTailAny_backingP leg tail)
    trivial legal run

end Layered.Stateful
