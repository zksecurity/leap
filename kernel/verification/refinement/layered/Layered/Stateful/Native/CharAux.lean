import Layered.Stateful.Native.Core

/-! The arity of Char.ofNatAux comes from its occurrence in the checked
application of String.utf8EncodeChar. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Layered.Terms Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {auxName aux lhs : U32}
  {encode : Expr L.ζ 0 0} {x h : Expr L.ζ 0 ps.length}

/-- Physical evidence for the helper's occurrence, with a reading for each
head the checked occurrence can denote. -/
structure CharLhs (L : LogicalWorld) (start : native.Verifier) (drop : U32 → Bool)
    (g : GenContextC) (K : U32 → Prop) (ps : List U32) (Γ : Metalean.Ctx L.ζ 0 0 ps.length)
    (auxName aux lhs : U32) (encode : Expr L.ζ 0 0) (x h : Expr L.ζ 0 ps.length) : Prop where
  bound : lhs.val < termLen start.en.t.scope
  occurs : SchemaConstArity (fun j => termCell start.en.t.scope j.val) auxName 0 lhs
  read : ∀ f, DenotesHead L auxName 0 f →
    VRead L start drop g K ps Γ aux (ap₂ (w f) x h) ∧
    VRead L start drop g K ps Γ lhs (.app (w encode) (ap₂ (w f) x h))

theorem charLhsP {a b : native.Verifier} {n proof enc encName : U32}
    {q₁ q₂ : Cursor pureSignature}
    (st : VState G Δ start)
    (foot : CFootprint (maskedNatFree start drop) g K auxName) (kept : drop auxName = false)
    (ef : CFootprint (maskedNatFree start drop) g K encName) (ek : drop encName = false)
    (eh : DenotesHead L encName 0 encode)
    (nr : VRead L start drop g K ps Γ n x) (hr : VRead L start drop g K ps Γ proof h)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let body := Twin.Body.Kernel.native.Verifier.app2 start auxName n proof
            body.eval body.entry q = .ok ((aux, a), q₁))
    (l₁ : AllReplies (LegalReply pureClosures o) q₁)
    (fn : let body := Twin.Body.Kernel.native.Verifier.c a encName
          body.eval body.entry q₁ = .ok ((enc, b), q₂))
    (l₂ : AllReplies (LegalReply pureClosures o) q₂)
    (app : let body := Twin.Body.Kernel.native.Verifier.app b enc
             (Array.to_slice (Array.make 1#usize ([aux]) rfl))
           body.eval body.entry q₂ = .ok ((lhs, out), rest)) :
    VState G Δ out ∧ VExt start out ∧ out.next = start.next ∧
    CharLhs L out drop g K ps Γ auxName aux lhs encode x h := by
  obtain ⟨sta, ea, na, ba, use⟩ := v_app2_rawP st (VRead.lt st nr) (VRead.lt st hr) legal call
  obtain ⟨stb, eb, nb, read⟩ := v_cP (Γ := Γ) sta
    ⟨nr.1, fun p hp => Nat.lt_of_lt_of_le (nr.2.1 p hp) ea.nextLe⟩
    (cfootprint_of_vext ef ea) ek eh l₁ fn
  obtain ⟨sto, eo, no, bo, liftUse⟩ := v_app_rawP
    (args := Array.to_slice (Array.make 1#usize ([aux]) rfl)) stb (VRead.lt stb read)
    (by simpa [Array.make, Array.to_slice] using termLen_mono_of_vext sta stb eb ba) l₂ app
  refine ⟨sto, (ea.trans eb).trans eo, no.trans (nb.trans na), bo,
    liftUse auxName 0 (.inr ⟨aux, List.Mem.head _, schemaConstArity_mono (fun j z p => eb.cells j.val z p) use.1⟩), ?_⟩
  intro f head
  obtain ⟨_, _, _, ra⟩ := v_app2P st foot kept head nr hr legal call
  obtain ⟨_, _, _, ro⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([aux]) rfl))
    (argsE := [ap₂ (w f) x h]) stb read
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (ra.mono eb) .nil) l₂ app
  exact ⟨ra.mono (eb.trans eo), ro⟩

/-- The check on the encoded character fixes the helper at zero universe
arguments. The same reading of the helper application is available for the
body of the positive branch of Char.ofNat. -/
theorem CharLhs.check {S : Utf8Sem L.E} {mid : native.Verifier}
    {pn ph nat valid list rhs : U32}
    (built : CharLhs L start drop g K ([pn, ph]) (tele2 S.B.P.N (S.validProp (v 0)))
      auxName aux lhs S.utf8EncodeChar (v (k := 2) 0) (v (k := 2) 1))
    (st : VState G Δ start) (st' : VState G Δ mid) (ext : VExt start mid)
    (world : VWorld mid drop g K L S.B.P (some S.Bl))
    (foot : CFootprint (maskedNatFree mid drop) g K auxName) (kept : drop auxName = false)
    (tele : VTeles L mid drop g K ([(pn, nat), (ph, valid)]) (tele2 S.B.P.N (S.validProp (v 0))))
    (natR : VRead L mid drop g K List.nil .nil nat S.B.P.nat)
    (validR : VRead L mid drop g K ([pn]) (tele1 S.B.P.N) valid (S.validProp (v (k := 1) 0)))
    (listR : VRead L mid drop g K ([pn, ph]) (tele2 S.B.P.N (S.validProp (v 0))) list S.B.U8L)
    (right : VRead L mid drop g K ([pn, ph]) (tele2 S.B.P.N (S.validProp (v 0)))
      rhs (S.utf8IteRhs (v (k := 2) 0)))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : let ctx := Array.to_slice (Array.make 2#usize ([(pn, nat), (ph, valid)]) rfl)
            let body := Twin.Body.Kernel.native.Verifier.holds mid ctx list lhs rhs
            body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G' f, VState G' Δ out ∧ VExt mid out ∧ out.next = mid.next ∧ DenotesHead L auxName 0 f ∧
      VRead L out drop g K ([pn, ph]) (tele2 S.B.P.N (S.validProp (v 0))) aux
        (ap₂ (w f) (v (k := 2) 0) (v (k := 2) 1)) ∧
      ClosedCheck L.E (tele2 S.B.P.N (S.validProp (v 0))) S.B.U8L
        (.app (w S.utf8EncodeChar) (ap₂ (w f) (v 0) (v 1))) (S.utf8IteRhs (v 0)) := by
  have ctx : ∀ p ∈ (Array.to_slice (Array.make 2#usize ([(pn, nat), (ph, valid)]) rfl)).val,
      p.2.val < termLen mid.en.t.scope := by
    intro p hp
    simp [Array.make, Array.to_slice] at hp
    rcases hp with rfl | rfl
    · exact VRead.lt st' natR
    · exact VRead.lt st' validR
  obtain ⟨f, head⟩ := holds_const_arityP
    (ctx := Array.to_slice (Array.make 2#usize ([(pn, nat), (ph, valid)]) rfl))
    st' world foot kept (VRead.lt st' listR) (termLen_mono_of_vext st st' ext built.bound)
    (VRead.lt st' right) ctx
    (.inr (.inl (schemaConstArity_mono (fun j z p => ext.cells j.val z p) built.occurs))) legal call
  obtain ⟨operand, left⟩ := built.read f head
  obtain ⟨G', final, grows, next, check⟩ := holds_listCheck
    (Γ := tele2 S.B.P.N (S.validProp (v 0))) (T := S.B.U8L)
    (lhsE := .app (w S.utf8EncodeChar) (ap₂ (w f) (v 0) (v 1))) (rhsE := S.utf8IteRhs (v 0))
    st' world rfl rfl tele listR (left.mono ext) right legal call rfl
  exact ⟨G', f, final, grows, next, head, operand.mono (ext.trans grows), check⟩

end Layered.Stateful.Native
