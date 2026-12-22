import Layered.Stateful.Native.Core

/-! The opened fallback is used only in the telescope in which it was read.
The typing check and the final dependent conditional both close it there. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {S : Utf8Sem L.E} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start mid out : native.Verifier} {pn nat ch other : U32} {fallback : Expr L.ζ 0 1}

theorem charElseTypedP {ty : U32}
    (st : VState G Δ start) (world : VWorld start drop g K L S.B.P (some S.Bl))
    (tele : VTeles L start drop g K ([(pn, nat)]) (tele1 S.B.P.N))
    (arrowR : VRead L start drop g K ([pn]) (tele1 S.B.P.N) ty
      (arrow (S.L.not (S.validProp (v (k := 1) 0))) S.Ch))
    (opened : VReading .close L start drop g K ([pn]) (tele1 S.B.P.N) other fallback)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let ctx := Array.to_slice (Array.make 1#usize ([(pn, nat)]) rfl)
            let body := Twin.Body.Kernel.native.Verifier.typed start ctx ty other
            body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G', VState G' Δ out ∧ VExt start out ∧ out.next = start.next ∧
      ClosedCheck L.E (tele1 S.B.P.N) (arrow (S.L.not (S.validProp (v 0))) S.Ch)
        fallback fallback := by
  dsimp only at call
  rw [Twin.Body.Kernel.native.Verifier.typed.eq_body] at call
  exact holds_listCheck (use := .close) (Γ := tele1 S.B.P.N)
    (T := arrow (S.L.not (S.validProp (v 0))) S.Ch) (lhsE := fallback) (rhsE := fallback)
    st world rfl rfl tele (VRead.forClose arrowR) opened opened legal call rfl

theorem charDiteP {valid decision pos dite lhs rhs : U32} {aux : Expr L.ζ 0 0}
    {cursor : Cursor pureSignature}
    (st : VState G Δ start) (world : VWorld start drop g K L S.B.P (some S.Bl))
    (tele : VTeles L start drop g K ([(pn, nat)]) (tele1 S.B.P.N))
    (diteEq : S.diteChar = .app S.L.dite S.charTy)
    (fn : VRead L start drop g K ([pn]) (tele1 S.B.P.N) dite (w S.L.dite))
    (charR : VRead L start drop g K ([pn]) (tele1 S.B.P.N) ch S.Ch)
    (propR : VRead L start drop g K ([pn]) (tele1 S.B.P.N) valid (S.validProp (v (k := 1) 0)))
    (decR : VRead L start drop g K ([pn]) (tele1 S.B.P.N) decision (S.validDec (v (k := 1) 0)))
    (thenR : VRead L start drop g K ([pn]) (tele1 S.B.P.N) pos
      (.lam (S.validProp (v (k := 1) 0)) (ap₂ (w aux) (v (k := 2) 0) (v (k := 2) 1))))
    (opened : VReading .close L start drop g K ([pn]) (tele1 S.B.P.N) other fallback)
    (left : VRead L start drop g K ([pn]) (tele1 S.B.P.N) lhs (.app (w S.charOfNat) (v (k := 1) 0)))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (app : let body := Twin.Body.Kernel.native.Verifier.app start dite
             (Array.to_slice (Array.make 5#usize ([ch, valid, decision, pos, other]) rfl))
           body.eval body.entry q = .ok ((rhs, mid), cursor))
    (legal' : AllReplies (LegalReply pureClosures o) cursor)
    (call : let ctx := Array.to_slice (Array.make 1#usize ([(pn, nat)]) rfl)
            let body := Twin.Body.Kernel.native.Verifier.holds mid ctx ch lhs rhs
            body.eval body.entry cursor = .ok ((some (), out), rest)) :
    ∃ G', VState G' Δ out ∧ VExt start out ∧ out.next = start.next ∧
      ClosedCheck L.E (tele1 S.B.P.N) S.Ch (.app (w S.charOfNat) (v 0))
        (S.diteApp (S.validProp (v 0)) (S.validDec (v 0))
          (.lam (S.validProp (v 0)) (ap₂ (w aux) (v 0) (v 1))) fallback) := by
  have bounds : ∀ a ∈ (Array.to_slice (Array.make 5#usize ([ch, valid, decision, pos, other]) rfl)).val,
      a.val < termLen start.en.t.scope := by
    intro a ha
    simp [Array.make, Array.to_slice] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact VRead.lt st charR
    · exact VRead.lt st propR
    · exact VRead.lt st decR
    · exact VRead.lt st thenR
    · exact VReading.inNodes st.storeOK opened
  obtain ⟨st', ext, next, _, spine⟩ := v_app_spine
    (args := Array.to_slice (Array.make 5#usize ([ch, valid, decision, pos, other]) rfl))
    st (VRead.lt st fn) bounds (verifier_app_srcP st.storeOK st.levelsWF legal app)
  let yes : Expr L.ζ 0 1 := .lam (S.validProp (v 0)) (ap₂ (w aux) (v 0) (v 1))
  have read : VReading .close L mid drop g K ([pn]) (tele1 S.B.P.N) rhs
      (S.diteApp (S.validProp (v (k := 1) 0)) (S.validDec (v (k := 1) 0)) yes fallback) := by
    rw [Utf8Sem.diteApp, diteEq, Model.Native.w, Expr.wkClosed_app]
    exact VReading.of_apps (ps := [pn]) (Γ := tele1 S.B.P.N)
      (argsE := [S.Ch, S.validProp (v (k := 1) 0), S.validDec (v (k := 1) 0), yes, fallback])
      spine (VRead.forClose (fn.mono ext))
      (.cons (VRead.forClose (charR.mono ext)) (.cons (VRead.forClose (propR.mono ext))
        (.cons (VRead.forClose (decR.mono ext)) (.cons (VRead.forClose (thenR.mono ext))
          (.cons (opened.mono ext) .nil)))))
  obtain ⟨_, final, grows, next', eq⟩ := holds_listCheck (use := .close) (Γ := tele1 S.B.P.N)
    (T := S.Ch) (lhsE := .app (w S.charOfNat) (v 0))
    (rhsE := S.diteApp (S.validProp (v 0)) (S.validDec (v 0)) yes fallback)
    st' (st.vworld_mono world ext) rfl rfl (tele.mono ext)
    (VRead.forClose (charR.mono ext)) (VRead.forClose (left.mono ext)) read legal' call rfl
  exact ⟨_, final, ext.trans grows, next'.trans next, eq⟩

end Layered.Stateful.Native
