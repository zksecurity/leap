import Layered.Stateful.Native.DecideFuel

/-! The first relation check reads Nat.le at zero universe arguments. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

theorem stringLeHeadP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {n : U32} {d op : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (foot : CFootprint (maskedNatFree v S_drop) g K₀ n) (kept : S_drop n = false)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides v l (.Le n) d op).eval
      (Twin.Body.Kernel.native.Verifier.decides v l (.Le n) d op).entry q = .ok ((some (), w), rest)) :
    ∃ f, DenotesHead L n 0 f := by
  rw [Twin.Body.Kernel.native.Verifier.decides.eq_body] at hcall
  obtain ⟨⟨nat, u1⟩, _, hnat, lu1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, u2⟩, _, hprop, lu2, hcall⟩ := body_bind_legal lu1 hcall
  obtain ⟨⟨⟨py, y⟩, u3⟩, _, hh1, lu3, hcall⟩ := body_bind_legal lu2 hcall
  obtain ⟨⟨⟨px, x⟩, u4⟩, _, hh2, lu4, hcall⟩ := body_bind_legal lu3 hcall
  obtain ⟨⟨e, u5⟩, _, hrel1, lu5, hcall⟩ := body_bind_legal lu4 hcall
  obtain ⟨_, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0
  cases Result.ok_injective hs0
  obtain ⟨⟨ot0, u6⟩, _, hty1, _, hcall⟩ := body_bind_legal lu5 hcall
  cases ot0
  case none => cases Result.ok_injective (body_lift_ok hcall).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ lu1 hprop
  obtain ⟨hst3, hx3, hn3, hyB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) lu2 hh1
  obtain ⟨hst4, hx4, _, hxB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) lu3 hh2
  rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at hrel1
  obtain ⟨hst5, hx5, _, heB, used, _⟩ :=
    v_app2_rawP hst4 (termLen_mono_of_vext hst3 hst4 hx4 hyB) hxB lu4 hrel1
  have ext := ((hx2.trans hx3).trans hx4).trans hx5
  have hN5 := VRead.lt hst5 (hrN.mono ext)
  have hP5 := VRead.lt hst5 (hrP.mono ((hx3.trans hx4).trans hx5))
  exact typed_const_arityP (ctx := Array.to_slice (Array.make 2#usize ([(py, nat), (px, nat)]) rfl))
    hst5 (hst.vworld_mono hW (hx1.trans ext)) (cfootprint_of_vext foot (hx1.trans ext)) kept hP5 heB
    (by simp [Array.to_slice, Array.make, hN5]) (.inr (.inl used)) lu5 hty1

end Layered.Stateful.Native
