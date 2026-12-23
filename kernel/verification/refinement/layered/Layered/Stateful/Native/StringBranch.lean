import Layered.Stateful.Native.Bytes

/-!
# Native String Branch Schemas Bridge (`native.literals.Verifier.branch_schemas`)

Twin interpretation of `Kernel.native.literals.Verifier.branch_schemas` (`kernel/src/native/literals.rs`):
1. `string_branch_headsP`: extracts `Bools`, `ite` (`c.get "ite"`), `DenotesHead L i 1 iteH`,
   `DenotesHead L l.dite 1 diteH`, `DenotesHead L l.false_ 0 falseH`, and threads `VState`/`VExt`
   and `w.next.val = v.next.val + 6` through the full run.
2. `StringBranchChecks`: the seven `ClosedCheck` schemas produced by `branch_schemas` matching
   `Utf8Sem.Utf8SchS` (`reflectsCongr`, `reflectsLit`, `introCongr`, `iteCongr`, `iteLit`,
   `diteCongr`, `diteTrue`).
3. `verifier_string_branch_soundP`: soundness of a successful Twin `branch_schemas` run into
   `StringBranchChecks S`.
-/

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native
open scoped Model.ProofParts

namespace Layered.Stateful.Native

/-! ### 1. Hole, raw-builder, slice-packing, and weakening helpers -/

private theorem hole_stepP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {p i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (st : VState G Δ v) (bound : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = .ok (((p, i), w), rest)) :
    VState G Δ w ∧ VExt v w ∧ p = v.next ∧ w.next.val = v.next.val + 1 ∧
      termCell w.en.t.scope i.val = some (.Free p) := by
  obtain ⟨st', ext, hn, -⟩ := v_hole_rawP st bound legal call
  have hp := (Layered.Check.verifier_hole_term st.privBase
    (verifier_hole_srcP st.storeOK st.levelsWF legal call)).1
  exact ⟨st', ext, hp, hn, holeCell st legal call⟩

private theorem vread_wk_to {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p e : U32}
    {D E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e)
    (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (Γ' : Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length) (E_e' : Expr L.ζ 0 (ps ++ [p]).length)
    (hΓ : HEq Γ' (Γ.snoc D) := by rfl)
    (hE : HEq E_e' E_e.wk) :
    VRead L v S_drop g K₀ (ps ++ [p]) Γ' e E_e' := by
  have hwk := VRead.wk (D := D) h hfresh hp
  have hEqΓ : (by simpa [List.length_append] using Γ.snoc D :
      Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length) = Γ' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (Γ.snoc D)).trans hΓ.symm)
  have hEqE : (by simpa [List.length_append] using E_e.wk :
      Expr L.ζ 0 (ps ++ [p]).length) = E_e' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ E_e.wk).trans hE.symm)
  rw [hEqΓ, hEqE] at hwk
  exact hwk

private theorem v_app1_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f a0 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : f.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha0 : a0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 1#usize ([a0])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 1#usize ([a0])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  obtain ⟨hst', hx, hn, hiB, -⟩ := v_app_rawP hst hf (fun z hz => by
    have h1 : z = a0 := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact ha0) legal hcall
  exact ⟨hst', hx, hn, hiB⟩

private theorem v_app5_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f a0 a1 a2 a3 a4 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : f.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha0 : a0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha1 : a1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha2 : a2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha3 : a3.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha4 : a4.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 5#usize ([a0, a1, a2, a3, a4])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 5#usize ([a0, a1, a2, a3, a4])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
    ∀ c k, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k f →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  obtain ⟨hst', hx, hn, hiB, hsc⟩ := v_app_rawP hst hf (fun z hz => by
    have h1 : z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> assumption) legal hcall
  exact ⟨hst', hx, hn, hiB, fun c k h => hsc c k (.inl h)⟩

private theorem v_app5P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 a3 a4 i : U32} {fE e0 e1 e2 e3 e4 : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0)
    (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 e2)
    (h3 : VRead L v S_drop g K₀ ps Γ a3 e3)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 e4)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 5#usize ([a0, a1, a2, a3, a4])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 5#usize ([a0, a1, a2, a3, a4])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1, e2, e3, e4])) :=
  v_appP hst hf
    (by simpa [Array.to_slice, Array.make] using
      List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))))
    legal hcall

private theorem v_typed2_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {p0 t0 p1 t1 ty e : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht0 : t0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht1 : t1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (htyped : (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Array.make 2#usize ([(p0, t0), (p1, t1)]))) ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Array.make 2#usize ([(p0, t0), (p1, t1)]))) ty e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next :=
  v_typed_rawP hst ht he (fun pr hpr => by
    have h1 : pr = (p0, t0) ∨ pr = (p1, t1) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl <;> assumption) legal htyped

private theorem v_typed3_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {p0 t0 p1 t1 p2 t2 ty e : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht0 : t0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht1 : t1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht2 : t2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (htyped : (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Array.make 3#usize ([(p0, t0), (p1, t1), (p2, t2)]))) ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Array.make 3#usize ([(p0, t0), (p1, t1), (p2, t2)]))) ty e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next :=
  v_typed_rawP hst ht he (fun pr hpr => by
    have h1 : pr = (p0, t0) ∨ pr = (p1, t1) ∨ pr = (p2, t2) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl <;> assumption) legal htyped

private theorem ctx4_bounds {v : native.Verifier} {p0 t0 p1 t1 p2 t2 p3 t3 : U32}
    (ht0 : t0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht1 : t1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht2 : t2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht3 : t3.val < Leap.Refinement.Terms.termLen v.en.t.scope) :
    ∀ pr ∈ (Array.make 4#usize ([(p0, t0), (p1, t1), (p2, t2), (p3, t3)])).to_slice.val,
      pr.2.val < Leap.Refinement.Terms.termLen v.en.t.scope := fun pr hpr => by
  have h1 : pr = (p0, t0) ∨ pr = (p1, t1) ∨ pr = (p2, t2) ∨ pr = (p3, t3) := by
    simpa [Array.to_slice, Array.make] using hpr
  rcases h1 with rfl | rfl | rfl | rfl <;> assumption

private theorem v_holds1_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {p0 t0 ty lhs rhs : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hl : lhs.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : rhs.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht0 : t0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.holds v
        (Array.to_slice (Array.make 1#usize ([(p0, t0)]))) ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v
        (Array.to_slice (Array.make 1#usize ([(p0, t0)]))) ty lhs rhs).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next :=
  v_holds_rawP hst ht hl hr (fun pr hpr => by
    have h1 : pr = (p0, t0) := by simpa [Array.to_slice, Array.make] using hpr
    subst h1; exact ht0) legal hcall

private theorem v_holds4_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {p0 t0 p1 t1 p2 t2 p3 t3 ty lhs rhs : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hl : lhs.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : rhs.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht0 : t0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht1 : t1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht2 : t2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht3 : t3.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.holds v
        (Array.to_slice (Array.make 4#usize ([(p0, t0), (p1, t1), (p2, t2), (p3, t3)]))) ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v
        (Array.to_slice (Array.make 4#usize ([(p0, t0), (p1, t1), (p2, t2), (p3, t3)]))) ty lhs rhs).entry q =
      .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next :=
  v_holds_rawP hst ht hl hr (ctx4_bounds ht0 ht1 ht2 ht3) legal hcall

private theorem v_decidable_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decidable v l p).eval
      (Twin.Body.Kernel.native.Verifier.decidable v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hcall
  obtain ⟨⟨cd, v1⟩, _, hcd, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hcdB, -⟩ := v_c_rawP hst legal hcd
  obtain ⟨hst2, hx2, hn2, hiB⟩ := v_app1_rawP hst1 hcdB (termLen_mono_of_vext hst hst1 hx1 hp) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

private theorem v_reflects_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {b p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.reflects v l b p).eval
      (Twin.Body.Kernel.native.Verifier.reflects v l b p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.reflects.eq_body] at hcall
  obtain ⟨hst1, hx1, hn1, hiB, -, -⟩ := v_app2_rawP hst hb hp legal hcall
  exact ⟨hst1, hx1, hn1, hiB⟩

private theorem v_intro_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p b r i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.intro v l p b r).eval
      (Twin.Body.Kernel.native.Verifier.intro v l p b r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.intro.eq_body] at hcall
  obtain ⟨⟨ci, v1⟩, _, hci, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hciB, -⟩ := v_c_rawP hst legal hci
  obtain ⟨hst2, hx2, hn2, hiB, -⟩ := v_app_rawP hst1 hciB (fun z hz => by
    have h1 : z = p ∨ z = b ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst hst1 hx1 hp
    · exact termLen_mono_of_vext hst hst1 hx1 hb
    · exact termLen_mono_of_vext hst hst1 hx1 hr) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

private theorem v_not_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.not v l p).eval
      (Twin.Body.Kernel.native.Verifier.not v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) l.false_ 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.not.eq_body] at hcall
  obtain ⟨⟨cf, v1⟩, _, hcf, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hcfB, hscF⟩ := v_c_rawP hst legal hcf
  obtain ⟨hst2, hx2, hn2, hiB, hscArr⟩ := v_arrow_rawP hst1
    (termLen_mono_of_vext hst hst1 hx1 hp) hcfB l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB, hscArr _ 0 (.inr hscF)⟩

/-! ### 2. Head extraction and full-run raw framing (`string_branch_headsP`) -/

private theorem branch_schemas_raw_step_commonP
    {v v1 v2 v3 v4 v5 v6 : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {bit : Bool}
    {list prop pp p pr r pt t pe e ite np val rt1 p1 dec lhs t1 : U32}
    {o : Option InputId} {q0 q1 q2 q3 q4 q5 r0 r1 r2 r3 r4 r5 : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P (some B))
    (hlist : list.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hprop : prop.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht : t.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hite : ite.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnp : np.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hp1 : p1 = if bit then p else np) (ht1 : t1 = if bit then t else e)
    (l0 : AllReplies (LegalReply pureClosures o) q0)
    (l1 : AllReplies (LegalReply pureClosures o) q1)
    (l2 : AllReplies (LegalReply pureClosures o) q2)
    (l3 : AllReplies (LegalReply pureClosures o) q3)
    (l4 : AllReplies (LegalReply pureClosures o) q4)
    (l5 : AllReplies (LegalReply pureClosures o) q5)
    (hbl : (Twin.Body.Kernel.native.Verifier.bool_lit v bit).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v bit).entry q0 = .ok ((some val, v1), r0))
    (hrt : (Twin.Body.Kernel.native.Verifier.reflects v1 l val p).eval
      (Twin.Body.Kernel.native.Verifier.reflects v1 l val p).entry q1 = .ok ((rt1, v2), r1))
    (hh1 : (Twin.Body.Kernel.native.Verifier.holds v2
        (Array.to_slice (Array.make 1#usize ([(pp, prop)]))) prop rt1 p1).eval
      (Twin.Body.Kernel.native.Verifier.holds v2
        (Array.to_slice (Array.make 1#usize ([(pp, prop)]))) prop rt1 p1).entry q2 = .ok ((some (), v3), r2))
    (hint : (Twin.Body.Kernel.native.Verifier.intro v3 l p val r).eval
      (Twin.Body.Kernel.native.Verifier.intro v3 l p val r).entry q3 = .ok ((dec, v4), r3))
    (happ : (Twin.Body.Kernel.native.Verifier.app v4 ite
        (Array.to_slice (Array.make 5#usize ([list, p, dec, t, e])))).eval
      (Twin.Body.Kernel.native.Verifier.app v4 ite
        (Array.to_slice (Array.make 5#usize ([list, p, dec, t, e])))).entry q4 = .ok ((lhs, v5), r4))
    (hh2 : (Twin.Body.Kernel.native.Verifier.holds v5
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, list), (pe, list)]))) list lhs t1).eval
      (Twin.Body.Kernel.native.Verifier.holds v5
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, list), (pe, list)]))) list lhs t1).entry q5 =
      .ok ((some (), v6), r5)) :
    ∃ G6, VState G6 Δ v6 ∧ VExt v v6 ∧ v6.next = v.next ∧
      rt1.val < Leap.Refinement.Terms.termLen v6.en.t.scope ∧
      dec.val < Leap.Refinement.Terms.termLen v6.en.t.scope := by
  obtain ⟨_, _, hst1, hx1, hn1, hrVal⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ l0 hbl
  have hvalB := hrVal.lt hst1
  obtain ⟨hst2, hx2, hn2, hrtB⟩ :=
    v_reflects_rawP hst1 hvalB (termLen_mono_of_vext hst hst1 hx1 hp) l1 hrt
  have hx02 := hx1.trans hx2
  have hprop2 := termLen_mono_of_vext hst hst2 hx02 hprop
  have hp1B : p1.val < Leap.Refinement.Terms.termLen v2.en.t.scope := by
    subst hp1; cases bit <;> exact termLen_mono_of_vext hst hst2 hx02 (by assumption)
  obtain ⟨G3, hst3, hx3, hn3⟩ := v_holds1_rawP hst2 hprop2 hrtB hp1B hprop2 l2 hh1
  have hx03 := hx02.trans hx3
  obtain ⟨hst4, hx4, hn4, hdecB⟩ := v_intro_rawP hst3
    (termLen_mono_of_vext' hst hst3 hx03 hp)
    (termLen_mono_of_vext' hst1 hst3 (hx2.trans hx3) hvalB)
    (termLen_mono_of_vext' hst hst3 hx03 hr) l3 hint
  have hx04 := hx03.trans hx4
  obtain ⟨hst5, hx5, hn5, hlhsB, -⟩ := v_app5_rawP hst4
    (termLen_mono_of_vext' hst hst4 hx04 hite)
    (termLen_mono_of_vext' hst hst4 hx04 hlist)
    (termLen_mono_of_vext' hst hst4 hx04 hp) hdecB
    (termLen_mono_of_vext' hst hst4 hx04 ht)
    (termLen_mono_of_vext' hst hst4 hx04 he) l4 happ
  have hx05 := hx04.trans hx5
  have hlist5 := termLen_mono_of_vext' hst hst5 hx05 hlist
  have ht1B : t1.val < Leap.Refinement.Terms.termLen v5.en.t.scope := by
    subst ht1; cases bit <;> exact termLen_mono_of_vext' hst hst5 hx05 (by assumption)
  obtain ⟨G6, hst6, hx6, hn6⟩ := v_holds4_rawP hst5 hlist5 hlhsB ht1B
    (termLen_mono_of_vext' hst hst5 hx05 hprop)
    (termLen_mono_of_vext' hst2 hst5 ((hx3.trans hx4).trans hx5) hrtB)
    hlist5 hlist5 l5 hh2
  exact ⟨G6, hst6, hx05.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1],
    termLen_mono_of_vext' hst2 hst6 (((hx3.trans hx4).trans hx5).trans hx6) hrtB,
    termLen_mono_of_vext' hst4 hst6 (hx5.trans hx6) hdecB⟩

private theorem branch_schemas_raw_step_true_diteP
    {v6 v7 v8 v9 : native.Verifier} {G6 : Ghost} {Δ : Layered.Nbe.Ctx}
    {ch prop pp p pr r pt t pe e dite tt et rt1 dec lhs1 rhs : U32}
    {o : Option InputId} {q6 q7 q8 r6 r7 r8 : Cursor pureSignature}
    (hst6 : VState G6 Δ v6)
    (hch : ch.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hprop : prop.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hp : p.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (ht : t.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (he : e.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hdite : dite.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (htt : tt.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (het : et.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hrt1 : rt1.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (hdec : dec.val < Leap.Refinement.Terms.termLen v6.en.t.scope)
    (l6 : AllReplies (LegalReply pureClosures o) q6)
    (l7 : AllReplies (LegalReply pureClosures o) q7)
    (l8 : AllReplies (LegalReply pureClosures o) q8)
    (happ1 : (Twin.Body.Kernel.native.Verifier.app v6 dite
        (Array.to_slice (Array.make 5#usize ([ch, p, dec, t, e])))).eval
      (Twin.Body.Kernel.native.Verifier.app v6 dite
        (Array.to_slice (Array.make 5#usize ([ch, p, dec, t, e])))).entry q6 = .ok ((lhs1, v7), r6))
    (happ2 : (Twin.Body.Kernel.native.Verifier.app v7 t
        (Array.to_slice (Array.make 1#usize ([r])))).eval
      (Twin.Body.Kernel.native.Verifier.app v7 t
        (Array.to_slice (Array.make 1#usize ([r])))).entry q7 = .ok ((rhs, v8), r7))
    (hh3 : (Twin.Body.Kernel.native.Verifier.holds v8
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, tt), (pe, et)]))) ch lhs1 rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v8
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, tt), (pe, et)]))) ch lhs1 rhs).entry q8 =
      .ok ((some (), v9), r8)) :
    ∃ G9, VState G9 Δ v9 ∧ VExt v6 v9 ∧ v9.next = v6.next := by
  obtain ⟨hst7, hx7, hn7, hlhs1B, -⟩ := v_app5_rawP hst6 hdite hch hp hdec ht he l6 happ1
  obtain ⟨hst8, hx8, hn8, hrhsB⟩ := v_app1_rawP hst7
    (termLen_mono_of_vext hst6 hst7 hx7 ht) (termLen_mono_of_vext hst6 hst7 hx7 hr) l7 happ2
  have hx68 := hx7.trans hx8
  obtain ⟨G9, hst9, hx9, hn9⟩ := v_holds4_rawP hst8
    (termLen_mono_of_vext hst6 hst8 hx68 hch)
    (termLen_mono_of_vext hst7 hst8 hx8 hlhs1B) hrhsB
    (termLen_mono_of_vext hst6 hst8 hx68 hprop)
    (termLen_mono_of_vext hst6 hst8 hx68 hrt1)
    (termLen_mono_of_vext hst6 hst8 hx68 htt)
    (termLen_mono_of_vext hst6 hst8 hx68 het) l8 hh3
  exact ⟨G9, hst9, hx68.trans hx9, by rw [hn9, hn8, hn7]⟩

private theorem mutual_spec_inv2 {σ : Signature} {α β γ R : Type}
    (bodies : ∀ (_ : Unit), (α × β × γ) → MBody σ Unit (fun _ => α × β × γ) (fun _ => R) R)
    {a0 : α} {b0 : β} {c0 : γ}
    {spec : α → β → Cursor σ → R → Cursor σ → Prop}
    (hstep : ∀ (a : α) (b : β)
      (calls : ∀ (_ : Unit), (α × β × γ) → Core σ R),
      (∀ (a' : α) (b' : β) q r rest,
        calls () (a', b', c0) q = .ok (r, rest) → spec a' b' q r rest) →
      ∀ q r rest, (bodies () (a, b, c0)).evalWith calls (bodies () (a, b, c0)).entry q = .ok (r, rest) →
        spec a b q r rest)
    {q rest : Cursor σ} {r : R}
    (heval : (Occurrence.Body.mutual bodies () (a0, b0, c0)).eval
      (Occurrence.Body.mutual bodies () (a0, b0, c0)).entry q = .ok (r, rest)) :
    spec a0 b0 q r rest :=
  Occurrence.Body.mutual_spec (spec := fun _ p q r rest => p.2.2 = c0 → spec p.1 p.2.1 q r rest)
    bodies (fun _ p calls ih q r rest hrun hc => by
      rcases p with ⟨a, b, c⟩
      dsimp only at hc hrun
      subst c
      exact hstep a b calls (fun a' b' q' r' rest' hc' => ih () (a', b', c0) q' r' rest' hc' rfl)
        q r rest hrun)
    () (a0, b0, c0) q r rest heval rfl

private structure BranchRawBounds (v : native.Verifier) (list ch prop p r t e ite dite np tt et : U32) : Prop where
  list : list.val < Leap.Refinement.Terms.termLen v.en.t.scope
  ch : ch.val < Leap.Refinement.Terms.termLen v.en.t.scope
  prop : prop.val < Leap.Refinement.Terms.termLen v.en.t.scope
  p : p.val < Leap.Refinement.Terms.termLen v.en.t.scope
  r : r.val < Leap.Refinement.Terms.termLen v.en.t.scope
  t : t.val < Leap.Refinement.Terms.termLen v.en.t.scope
  e : e.val < Leap.Refinement.Terms.termLen v.en.t.scope
  ite : ite.val < Leap.Refinement.Terms.termLen v.en.t.scope
  dite : dite.val < Leap.Refinement.Terms.termLen v.en.t.scope
  np : np.val < Leap.Refinement.Terms.termLen v.en.t.scope
  tt : tt.val < Leap.Refinement.Terms.termLen v.en.t.scope
  et : et.val < Leap.Refinement.Terms.termLen v.en.t.scope

private theorem BranchRawBounds.mono {v w : native.Verifier} {G G' : Ghost} {Δ : Layered.Nbe.Ctx}
    {list ch prop p r t e ite dite np tt et : U32}
    (b : BranchRawBounds v list ch prop p r t e ite dite np tt et)
    (hv : VState G Δ v) (hw : VState G' Δ w) (hx : VExt v w) :
    BranchRawBounds w list ch prop p r t e ite dite np tt et :=
  ⟨termLen_mono_of_vext' hv hw hx b.list, termLen_mono_of_vext' hv hw hx b.ch,
   termLen_mono_of_vext' hv hw hx b.prop, termLen_mono_of_vext' hv hw hx b.p,
   termLen_mono_of_vext' hv hw hx b.r, termLen_mono_of_vext' hv hw hx b.t,
   termLen_mono_of_vext' hv hw hx b.e, termLen_mono_of_vext' hv hw hx b.ite,
   termLen_mono_of_vext' hv hw hx b.dite, termLen_mono_of_vext' hv hw hx b.np,
   termLen_mono_of_vext' hv hw hx b.tt, termLen_mono_of_vext' hv hw hx b.et⟩

start_proof string_branch_headsP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {c : native.Closure} {list ch : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (_hclos : ClosureInFootprint v S_drop g K₀ c)
    (_hfDite : CFootprint (maskedNatFree v S_drop) g K₀ l.dite) (_hkDite : S_drop l.dite = false)
    (_hfFalse : CFootprint (maskedNatFree v S_drop) g K₀ l.false_) (_hkFalse : S_drop l.false_ = false)
    (_hlist : list.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (_hch : ch.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).entry q =
      .ok ((some (), w), rest)) :
    ∃ G' B i iteH diteH falseH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧
      c.get (toStr "ite") = .ok (some i) ∧
      DenotesHead L i 1 iteH ∧ DenotesHead L l.dite 1 diteH ∧ DenotesHead L l.false_ 0 falseH := by
  rw [Twin.Body.Kernel.native.literals.Verifier.branch_schemas.eq_body] at hcall
  -- Part 1: prop, bool_type, boolean, and 6 fresh holes
  obtain ⟨⟨prop, v1⟩, _, hprop, l1, run1⟩ := body_bind_legal legal hcall; clear hcall
  obtain ⟨hst1, hx1, hn1, hrProp⟩ := v_propP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hprop
  clear hprop legal
  obtain ⟨o0, hbt, run2⟩ := body_bind_lift_ok run1; clear run1
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok run2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨B, -, -, hBl, -, -⟩ := v_bool_type (hst.vworld_mono hW hx1) hbt
  subst hBl; clear hbt
  obtain ⟨⟨boolean, v2⟩, _, hbool, l2, run3⟩ := body_bind_legal l1 run2; clear run2
  obtain ⟨hst2, hx2, hn2, hboolB, -⟩ := v_c_rawP hst1 l1 hbool; clear hbool l1
  have hn2v : v2.next.val = v.next.val := by rw [hn2, hn1]
  obtain ⟨⟨⟨pp, p⟩, v3⟩, _, hh1, l3, run4⟩ := body_bind_legal l2 run3; clear run3
  obtain ⟨hst3, hx3, hn3, hpB⟩ := v_hole_rawP hst2
    (by rw [hn2v]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 6) _) hnext) l2 hh1; clear hh1 l2
  have hn3v : v3.next.val = v.next.val + 1 := by rw [hn3, hn2v]
  obtain ⟨⟨⟨pb, beta⟩, v4⟩, _, hh2, l4, run5⟩ := body_bind_legal l3 run4; clear run4
  obtain ⟨hst4, hx4, hn4, hbetaB⟩ := v_hole_rawP hst3
    (by rw [hn3v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 6) _) hnext) l3 hh2; clear hh2 l3
  have hn4v : v4.next.val = v.next.val + 2 := by rw [hn4, hn3v]
  obtain ⟨⟨⟨pr, r⟩, v5⟩, _, hh3, l5, run6⟩ := body_bind_legal l4 run5; clear run5
  obtain ⟨hst5, hx5, hn5, hrB⟩ := v_hole_rawP hst4
    (by rw [hn4v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 6) _) hnext) l4 hh3; clear hh3 l4
  have hn5v : v5.next.val = v.next.val + 3 := by rw [hn5, hn4v]
  obtain ⟨⟨⟨pd, d⟩, v6⟩, _, hh4, l6, run7⟩ := body_bind_legal l5 run6; clear run6
  obtain ⟨hst6, hx6, hn6, hdB⟩ := v_hole_rawP hst5
    (by rw [hn5v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 6) _) hnext) l5 hh4; clear hh4 l5
  have hn6v : v6.next.val = v.next.val + 4 := by rw [hn6, hn5v]
  obtain ⟨⟨⟨pt, t⟩, v7⟩, _, hh5, l7, run8⟩ := body_bind_legal l6 run7; clear run7
  obtain ⟨hst7, hx7, hn7, htB⟩ := v_hole_rawP hst6
    (by rw [hn6v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 5 ≤ 6) _) hnext) l6 hh5; clear hh5 l6
  have hn7v : v7.next.val = v.next.val + 5 := by rw [hn7, hn6v]
  obtain ⟨⟨⟨pe, e⟩, v8⟩, _, hh6, _l8, _run9⟩ := body_bind_legal l7 run8; clear run8
  obtain ⟨hst8, hx8, hn8, _heB⟩ := v_hole_rawP hst7 (by rw [hn7v, Nat.add_assoc]; exact hnext) l7 hh6; clear hh6 l7
  have _hn8v : v8.next.val = v.next.val + 6 := by rw [hn8, hn7v]
  have _hx08 := ((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8
  have _hprop8 := termLen_mono_of_vext hst1 hst8 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8) (hrProp.lt hst1)
  have _hbool8 := termLen_mono_of_vext hst2 hst8 (((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8) hboolB
  have _hp8 := termLen_mono_of_vext hst3 hst8 ((((hx4.trans hx5).trans hx6).trans hx7).trans hx8) hpB
  have _hbeta8 := termLen_mono_of_vext hst4 hst8 (((hx5.trans hx6).trans hx7).trans hx8) hbetaB
  have _hr8 := termLen_mono_of_vext hst5 hst8 ((hx6.trans hx7).trans hx8) hrB
  have _hd8 := termLen_mono_of_vext hst6 hst8 (hx7.trans hx8) hdB
  have _ht8 := termLen_mono_of_vext hst7 hst8 hx8 htB
  clear hst1 hx1 hn1 hrProp hst2 hx2 hn2 hboolB hst3 hx3 hn3 hpB hst4 hx4 hn4 hbetaB
    hst5 hx5 hn5 hrB hst6 hx6 hn6 hdB hst7 hx7 hn7 htB hx8 hn8 hn2v hn3v hn4v hn5v hn6v hn7v hnext

resume_proof string_branch_headsP_parts := by
  -- Part 2: reflectsCongr and introCongr raw checks
  obtain ⟨⟨rt, v9⟩, _, hrt, l9, run10⟩ := body_bind_legal _l8 _run9; clear _run9
  obtain ⟨hst9, hx9, hn9, hrtB⟩ := v_reflects_rawP hst8 _hbeta8 _hp8 _l8 hrt; clear hrt _l8
  obtain ⟨_, hs0, run11⟩ := body_bind_lift_ok run10; clear run10; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v10⟩, _, hty1, l10, run12⟩ := body_bind_legal l9 run11; clear run11
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok run12; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hprop9 := termLen_mono_of_vext hst8 hst9 hx9 _hprop8
  obtain ⟨_, hst10, hx10, hn10⟩ := v_typed2_rawP hst9 hprop9 hrtB hprop9
    (termLen_mono_of_vext hst8 hst9 hx9 _hbool8) l9 hty1; clear hty1 l9
  have hx8_10 := hx9.trans hx10
  obtain ⟨⟨dp, v11⟩, _, hdp, l11, run13⟩ := body_bind_legal l10 run12; clear run12
  obtain ⟨hst11, hx11, hn11, hdpB⟩ := v_decidable_rawP hst10
    (termLen_mono_of_vext' hst8 hst10 hx8_10 _hp8) l10 hdp; clear hdp l10
  obtain ⟨⟨intro, v12⟩, _, hint, l12, run14⟩ := body_bind_legal l11 run13; clear run13
  obtain ⟨hst12, hx12, hn12, hintB⟩ := v_intro_rawP hst11
    (termLen_mono_of_vext' hst8 hst11 (hx8_10.trans hx11) _hp8)
    (termLen_mono_of_vext' hst8 hst11 (hx8_10.trans hx11) _hbeta8)
    (termLen_mono_of_vext' hst8 hst11 (hx8_10.trans hx11) _hr8) l11 hint; clear hint l11
  obtain ⟨_, hs1, run15⟩ := body_bind_lift_ok run14; clear run14; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v13⟩, _, hty2, _l13, _run16⟩ := body_bind_legal l12 run15; clear run15
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok _run16; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx10_12 := hx11.trans hx12
  have hx8_12 := hx8_10.trans hx10_12
  obtain ⟨_G13, hst13, hx13, hn13⟩ := v_typed3_rawP hst12
    (termLen_mono_of_vext hst11 hst12 hx12 hdpB) hintB
    (termLen_mono_of_vext' hst9 hst12 (hx10.trans hx10_12) hprop9)
    (termLen_mono_of_vext' hst8 hst12 hx8_12 _hbool8)
    (termLen_mono_of_vext' hst9 hst12 (hx10.trans hx10_12) hrtB) l12 hty2; clear hty2 l12
  have hx8_13 := hx8_12.trans hx13
  have _hx0_13 := _hx08.trans hx8_13
  have _hn13v : v13.next.val = v.next.val + 6 := by rw [hn13, hn12, hn11, hn10, hn9, _hn8v]
  have _hprop13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _hprop8
  have _hp13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _hp8
  have _hr13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _hr8
  have _hd13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _hd8
  have _ht13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _ht8
  have _he13 := termLen_mono_of_vext' hst8 hst13 hx8_13 _heB
  have _hdp13 := termLen_mono_of_vext' hst11 hst13 (hx12.trans hx13) hdpB
  clear hst8 _hx08 _hn8v _hprop8 _hbool8 _hp8 _hbeta8 _hr8 _hd8 _ht8 _heB
    hst9 hx9 hn9 hrtB hprop9 hst10 hx10 hn10 hx8_10 hst11 hx11 hn11 hdpB
    hst12 hx12 hn12 hintB hx10_12 hx8_12 hx13 hn13 hx8_13

resume_proof string_branch_headsP_parts := by
  -- Part 3: ite/dite/false_ head extraction and iteCongr/diteCongr
  obtain ⟨o3, _hgetIte, run17⟩ := body_bind_lift_ok _run16; clear _run16
  cases o3
  case none => obtain ⟨fin, _⟩ := body_lift_ok run17; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i i
  obtain ⟨⟨ite, v14⟩, _, hite, l14, run18⟩ := body_bind_legal _l13 run17; clear run17
  obtain ⟨hst14, hx14, hn14, hiteB, hscIte⟩ := v_c1_rawP hst13 _l13 hite; clear hite _l13
  obtain ⟨⟨dite, v15⟩, _, hdite, l15, run19⟩ := body_bind_legal l14 run18; clear run18
  obtain ⟨hst15, hx15, hn15, hditeB, hscDite⟩ := v_c1_rawP hst14 l14 hdite; clear hdite l14
  have hx13_15 := hx14.trans hx15
  obtain ⟨⟨np, v16⟩, _, hnp, l16, run20⟩ := body_bind_legal l15 run19; clear run19
  obtain ⟨hst16, hx16, hn16, hnpB, hscF16⟩ := v_not_rawP hst15
    (termLen_mono_of_vext' hst13 hst15 hx13_15 _hp13) l15 hnp; clear hnp l15
  have hx0_16 := _hx0_13.trans (hx13_15.trans hx16)
  have hch16 := termLen_mono_of_vext' hst hst16 hx0_16 _hch
  obtain ⟨⟨tt, v17⟩, _, htt, l17, run21⟩ := body_bind_legal l16 run20; clear run20
  obtain ⟨hst17, hx17, hn17, httB, -⟩ := v_arrow_rawP hst16
    (termLen_mono_of_vext' hst13 hst16 (hx13_15.trans hx16) _hp13) hch16 l16 htt; clear htt l16
  obtain ⟨⟨et, v18⟩, _, het, l18, run22⟩ := body_bind_legal l17 run21; clear run21
  obtain ⟨hst18, hx18, hn18, hetB, hscEt⟩ := v_arrow_rawP hst17
    (termLen_mono_of_vext hst16 hst17 hx17 hnpB) (termLen_mono_of_vext hst16 hst17 hx17 hch16) l17 het; clear het l17
  have hscF18 : SchemaConstArity (fun z => termCell v18.en.t.scope z.val) l.false_ 0 et :=
    hscEt _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx17.cells j.val z hz) hscF16))
  have hx15_18 := (hx16.trans hx17).trans hx18
  have hx13_18 := hx13_15.trans hx15_18
  have hx0_18 := _hx0_13.trans hx13_18
  have hn18v : v18.next.val = v.next.val + 6 := by rw [hn18, hn17, hn16, hn15, hn14, _hn13v]
  have hite18 := termLen_mono_of_vext hst14 hst18 (hx15.trans hx15_18) hiteB
  have hdite18 := termLen_mono_of_vext hst15 hst18 hx15_18 hditeB
  have hnp18 := termLen_mono_of_vext hst16 hst18 (hx17.trans hx18) hnpB
  have htt18 := termLen_mono_of_vext hst17 hst18 hx18 httB
  have hprop18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _hprop13
  have hp18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _hp13
  have hr18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _hr13
  have hd18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _hd13
  have ht18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _ht13
  have he18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _he13
  have hdp18 := termLen_mono_of_vext' hst13 hst18 hx13_18 _hdp13
  have hscIte18 := schemaConstArity_mono (fun j z hz => (hx15.trans hx15_18).cells j.val z hz) hscIte
  have hscDite18 := schemaConstArity_mono (fun j z hz => hx15_18.cells j.val z hz) hscDite
  clear hst13 _hx0_13 _hn13v _hprop13 _hp13 _hr13 _hd13 _ht13 _he13 _hdp13
    hst14 hx14 hn14 hiteB hscIte hst15 hx15 hn15 hditeB hscDite hx13_15
    hst16 hx16 hn16 hnpB hscF16 hx0_16 hch16 hst17 hx17 hn17 httB hx18 hn18 hscEt hx15_18 hx13_18
  obtain ⟨_, hs2, run23⟩ := body_bind_lift_ok run22; clear run22; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨call, v19⟩, _, hcallIte, l19, run24⟩ := body_bind_legal l18 run23; clear run23
  obtain ⟨hst19, hx19, hn19, hcallB, hscCall⟩ := v_app5_rawP hst18 hite18
    (termLen_mono_of_vext' hst hst18 hx0_18 _hlist) hp18 hd18 ht18 he18 l18 hcallIte; clear hcallIte l18
  obtain ⟨_, hs3, run25⟩ := body_bind_lift_ok run24; clear run24; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o4, v20⟩, _, hty3, l20, run26⟩ := body_bind_legal l19 run25; clear run25
  cases o4
  case none => obtain ⟨fin, _⟩ := body_lift_ok run26; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx0_19 := hx0_18.trans hx19
  have hlist19 := termLen_mono_of_vext' hst hst19 hx0_19 _hlist
  have hctx19 := ctx4_bounds (p0 := pp) (p1 := pd) (p2 := pt) (p3 := pe)
    (termLen_mono_of_vext hst18 hst19 hx19 hprop18)
    (termLen_mono_of_vext hst18 hst19 hx19 hdp18) hlist19 hlist19
  obtain ⟨hfIte, hkIte⟩ := _hclos (toStr "ite") i _hgetIte
  obtain ⟨_iteH, _hiteH⟩ := typed_const_arityP hst19 (hst.vworld_mono hW hx0_19)
    (cfootprint_of_vext hfIte hx0_19) hkIte hlist19 hcallB hctx19
    (.inr (.inl (hscCall i 1 hscIte18))) l19 hty3
  obtain ⟨_, hst20, hx20, hn20⟩ := v_typed_rawP hst19 hlist19 hcallB hctx19 l19 hty3; clear hty3 l19
  have hx0_20 := hx0_19.trans hx20
  have hx18_20 := hx19.trans hx20
  obtain ⟨_, hs4, run27⟩ := body_bind_lift_ok run26; clear run26; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨call1, v21⟩, _, hcallDite, l21, run28⟩ := body_bind_legal l20 run27; clear run27
  obtain ⟨hst21, hx21, hn21, hcall1B, hscCall1⟩ := v_app5_rawP hst20
    (termLen_mono_of_vext' hst18 hst20 hx18_20 hdite18)
    (termLen_mono_of_vext' hst hst20 hx0_20 _hch)
    (termLen_mono_of_vext' hst18 hst20 hx18_20 hp18)
    (termLen_mono_of_vext' hst18 hst20 hx18_20 hd18)
    (termLen_mono_of_vext' hst18 hst20 hx18_20 ht18)
    (termLen_mono_of_vext' hst18 hst20 hx18_20 he18) l20 hcallDite; clear hcallDite l20
  obtain ⟨_, hs5, run29⟩ := body_bind_lift_ok run28; clear run28; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o5, v22⟩, _, hty4, _l22, _run30⟩ := body_bind_legal l21 run29; clear run29
  cases o5
  case none => obtain ⟨fin, _⟩ := body_lift_ok _run30; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx0_21 := hx0_20.trans hx21
  have hx18_21 := hx18_20.trans hx21
  have hch21 := termLen_mono_of_vext' hst hst21 hx0_21 _hch
  have hctx21 := ctx4_bounds (p0 := pp) (p1 := pd) (p2 := pt) (p3 := pe)
    (termLen_mono_of_vext' hst18 hst21 hx18_21 hprop18)
    (termLen_mono_of_vext' hst18 hst21 hx18_21 hdp18)
    (termLen_mono_of_vext' hst18 hst21 hx18_21 htt18)
    (termLen_mono_of_vext' hst18 hst21 hx18_21 hetB)
  obtain ⟨_diteH, _hditeH⟩ := typed_const_arityP hst21 (hst.vworld_mono hW hx0_21)
    (cfootprint_of_vext _hfDite hx0_21) _hkDite hch21 hcall1B hctx21
    (.inr (.inl (hscCall1 l.dite 1 (schemaConstArity_mono (fun j z hz => hx18_20.cells j.val z hz) hscDite18)))) l21 hty4
  obtain ⟨_falseH, _hfalseH⟩ := typed_const_arityP hst21 (hst.vworld_mono hW hx0_21)
    (cfootprint_of_vext _hfFalse hx0_21) _hkFalse hch21 hcall1B hctx21
    (.inr (.inr ⟨(pe, et), by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx18_21.cells j.val z hz) hscF18⟩)) l21 hty4
  obtain ⟨_G22, hst22, hx22, hn22⟩ := v_typed_rawP hst21 hch21 hcall1B hctx21 l21 hty4; clear hty4 l21
  have hx0_22 := hx0_21.trans hx22
  have hx18_22 := hx18_21.trans hx22
  have _hn22Val : v22.next.val = v.next.val + 6 := by rw [hn22, hn21, hn20, hn19, hn18v]
  have _hb22 : BranchRawBounds v22 list ch prop p r t e ite dite np tt et :=
    ⟨termLen_mono_of_vext' hst hst22 hx0_22 _hlist,
     termLen_mono_of_vext' hst hst22 hx0_22 _hch,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hprop18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hp18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hr18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 ht18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 he18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hite18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hdite18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hnp18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 htt18,
     termLen_mono_of_vext' hst18 hst22 hx18_22 hetB⟩
  have _hW22 := hst.vworld_mono hW hx0_22
  clear hst18 hx0_18 hn18v hite18 hdite18 hnp18 htt18 hetB hprop18 hp18 hr18 hd18 ht18 he18 hdp18
    hscIte18 hscDite18 hscF18 hst19 hx19 hn19 hcallB hscCall hx0_19 hlist19 hctx19 hfIte hkIte
    hst20 hx20 hn20 hx0_20 hx18_20 hst21 hx21 hn21 hcall1B hscCall1 hx0_21 hx18_21 hch21 hctx21
    hx22 hn22 hx18_22 _hclos _hfDite _hkDite _hfFalse _hkFalse _hlist _hch hW hst

finish_proof string_branch_headsP_parts := by
  -- Part 4: `branch_schemas_loop` via `Body.mutual_spec`
  obtain ⟨iter, _, run31⟩ := body_bind_lift_ok _run30; clear _run30
  obtain ⟨s6, _, hloop, _, hfin⟩ := body_bind_legal _l22 run31; clear run31
  have hnotInrNone : ∀ vFail it f', s6 ≠ Sum.inr (none, vFail, it, f') := by
    intro vFail it f' hs
    rw [hs] at hfin
    obtain ⟨fin, _⟩ := body_lift_ok hfin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  rw [Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop.eq_body] at hloop
  have hSpec := mutual_spec_inv2 _
    (spec := fun _ v0 qc r0 _ =>
      ∀ (G0 : Ghost),
        VState G0 Δ v0 →
        VWorld v0 S_drop g K₀ L P (some B) →
        BranchRawBounds v0 list ch prop p r t e ite dite np tt et →
        AllReplies (LegalReply pureClosures o) qc →
        (∀ vFail it f', r0 ≠ Sum.inr (none, vFail, it, f')) →
        ∃ w0 G', r0 = Sum.inl w0 ∧ VState G' Δ w0 ∧ VExt v0 w0 ∧ w0.next = v0.next)
    ?_ hloop _G22 hst22 _hW22 _hb22 _l22 hnotInrNone
  · obtain ⟨w0, G', rfl, hstw, hxw, hnw⟩ := hSpec
    obtain ⟨fin, _⟩ := body_lift_ok hfin
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨G', B, i, _iteH, _diteH, _falseH, rfl, hstw, hx0_22.trans hxw, by rw [hnw, _hn22Val],
      _hgetIte, _hiteH, _hditeH, _hfalseH⟩
  intro it0 v0 calls ih qc r0 rest0 hrun G0 hst0 hW0 hb0 leg0 hnotNone
  dsimp only at hrun
  obtain ⟨⟨o_it, it1⟩, hnextIt, hl1⟩ := mbody_bind_lift_ok hrun; clear hrun
  cases hrem : it0.remaining with
  | nil =>
    have ho : o_it = none := by
      unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        StdModel.arrayIterator StdModel.arrayNext at hnextIt
      dsimp only at hnextIt
      rw [hrem] at hnextIt
      exact (Prod.mk.inj (Result.ok_injective hnextIt).symm).1
    subst ho
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl1
    exact ⟨v0, G0, (Result.ok_injective f0).symm, hst0, VExt.refl _, rfl⟩
  | cons bit bits =>
    have ho : o_it = some bit ∧ it1 = ⟨bits⟩ := by
      unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        StdModel.arrayIterator StdModel.arrayNext at hnextIt
      dsimp only at hnextIt
      rw [hrem] at hnextIt
      exact Prod.mk.inj (Result.ok_injective hnextIt).symm
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨⟨o1, a1⟩, _, hbl, la1, hl2⟩ := mbody_bind_legal leg0 hl1; clear hl1
    cases o1
    case none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl2
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    rename_i val
    obtain ⟨⟨rt1, a2⟩, _, hrt, la2, hl3⟩ := mbody_bind_legal la1 hl2; clear hl2
    obtain ⟨_, hs64, hl4⟩ := mbody_bind_lift_ok hl3; clear hl3; simp only [lift] at hs64; cases Result.ok_injective hs64
    obtain ⟨p1, hp1, hl5⟩ := mbody_bind_lift_ok hl4; clear hl4
    obtain ⟨⟨o2, a3⟩, _, hh1, la3, hl6⟩ := mbody_bind_legal la2 hl5; clear hl5
    cases o2
    case none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl6
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    obtain ⟨⟨dec, a4⟩, _, hint, la4, hl7⟩ := mbody_bind_legal la3 hl6; clear hl6
    obtain ⟨_, hs65, hl8⟩ := mbody_bind_lift_ok hl7; clear hl7; simp only [lift] at hs65; cases Result.ok_injective hs65
    obtain ⟨⟨lhs, a5⟩, _, happ, la5, hl9⟩ := mbody_bind_legal la4 hl8; clear hl8
    obtain ⟨_, hs66, hl10⟩ := mbody_bind_lift_ok hl9; clear hl9; simp only [lift] at hs66; cases Result.ok_injective hs66
    obtain ⟨t1, ht1, hl11⟩ := mbody_bind_lift_ok hl10; clear hl10
    obtain ⟨⟨o3, a6⟩, _, hh2, la6, hl12⟩ := mbody_bind_legal la5 hl11; clear hl11
    cases o3
    case none =>
      obtain ⟨s67, hs67, hl13⟩ := mbody_bind_lift_ok hl12; clear hl12
      cases Result.ok_injective hs67
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl13
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    have hp1Eq : p1 = if bit then p else np := by cases bit <;> exact (Result.ok_injective hp1).symm
    have ht1Eq : t1 = if bit then t else e := by cases bit <;> exact (Result.ok_injective ht1).symm
    obtain ⟨Ga6, hsta6, hxa6, hna6, hrt1B, hdecB⟩ := branch_schemas_raw_step_commonP hst0 hW0
      hb0.list hb0.prop hb0.p hb0.r hb0.t hb0.e hb0.ite hb0.np hp1Eq ht1Eq
      leg0 la1 la2 la3 la4 la5 hbl hrt hh1 hint happ hh2
    cases bit
    case false =>
      obtain ⟨s67, hs67, hl_call⟩ := mbody_bind_lift_ok hl12; clear hl12
      cases Result.ok_injective hs67
      obtain ⟨w0, G', hr0Eq, hstw, hxw, hnw⟩ := ih _ _ _ r0 rest0 (MBody.evalWith_call_ok hl_call)
        Ga6 hsta6 (hst0.vworld_mono hW0 hxa6) (hb0.mono hst0 hsta6 hxa6) la6 hnotNone
      exact ⟨w0, G', hr0Eq, hstw, hxa6.trans hxw, hnw.trans hna6⟩
    case true =>
      obtain ⟨s67, _, hinner, hl_call⟩ := MBody.evalWith_bind_ok hl12; clear hl12
      obtain ⟨_, hs68, hinner1⟩ := mbody_bind_lift_ok hinner; clear hinner; simp only [lift] at hs68; cases Result.ok_injective hs68
      obtain ⟨⟨lhs1, b7⟩, _, happd, lb7, hinner2⟩ := mbody_bind_legal la6 hinner1; clear hinner1
      obtain ⟨_, hs69, hinner3⟩ := mbody_bind_lift_ok hinner2; clear hinner2; simp only [lift] at hs69; cases Result.ok_injective hs69
      obtain ⟨⟨rhs1, b8⟩, _, happr, lb8, hinner4⟩ := mbody_bind_legal lb7 hinner3; clear hinner3
      obtain ⟨_, hs70, hinner5⟩ := mbody_bind_lift_ok hinner4; clear hinner4; simp only [lift] at hs70; cases Result.ok_injective hs70
      obtain ⟨⟨o4, b9⟩, _, hh3, lb9, hinner6⟩ := mbody_bind_legal lb8 hinner5; clear hinner5
      cases o4
      case none =>
        obtain ⟨f0, rfl⟩ := MBody.evalWith_lift_ok hinner6
        cases Result.ok_injective f0
        obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hl_call
        exact absurd (Result.ok_injective f1).symm (hnotNone _ _ _)
      obtain ⟨f0, rfl⟩ := MBody.evalWith_lift_ok hinner6
      cases Result.ok_injective f0
      have hba6 := hb0.mono hst0 hsta6 hxa6
      obtain ⟨Gb9, hstb9, hxb9, hnb9⟩ := branch_schemas_raw_step_true_diteP hsta6
        hba6.ch hba6.prop hba6.p hba6.r hba6.t hba6.e hba6.dite hba6.tt hba6.et
        hrt1B hdecB la6 lb7 lb8 happd happr hh3
      have hx0b9 := hxa6.trans hxb9
      obtain ⟨w0, G', hr0Eq, hstw, hxw, hnw⟩ := ih _ _ _ r0 rest0 (MBody.evalWith_call_ok hl_call)
        Gb9 hstb9 (hst0.vworld_mono hW0 hx0b9) (hb0.mono hst0 hstb9 hx0b9) lb9 hnotNone
      exact ⟨w0, G', hr0Eq, hstw, hx0b9.trans hxw, by rw [hnw, hnb9, hna6]⟩

/-- Extract `Bools`, `ite` (`c.get "ite"`), `DenotesHead L i 1 iteH`, `DenotesHead L l.dite 1 diteH`,
`DenotesHead L l.false_ 0 falseH`, and the full-run `VState`/`VExt`/`next` frame from a successful
Twin `native.literals.Verifier.branch_schemas` run. -/
theorem string_branch_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {c : native.Closure} {list ch : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hfDite : CFootprint (maskedNatFree v S_drop) g K₀ l.dite) (hkDite : S_drop l.dite = false)
    (hfFalse : CFootprint (maskedNatFree v S_drop) g K₀ l.false_) (hkFalse : S_drop l.false_ = false)
    (hlist : list.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hch : ch.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).entry q =
      .ok ((some (), w), rest)) :
    ∃ G' B i iteH diteH falseH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧
      c.get (toStr "ite") = .ok (some i) ∧
      DenotesHead L i 1 iteH ∧ DenotesHead L l.dite 1 diteH ∧ DenotesHead L l.false_ 0 falseH :=
  string_branch_headsP_parts hst hW hclos hfDite hkDite hfFalse hkFalse hlist hch hnext legal hcall

/-! ### 3. `StringBranchChecks` and soundness (`verifier_string_branch_soundP`) -/

/-- The seven branch-and-reflection schemas checked by `native.literals.Verifier.branch_schemas`,
matching the corresponding fields of `Model.Native.Utf8Sem.Utf8SchS` at `ClosedCheck E`. -/
structure StringBranchChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) : Prop where
  reflectsCongr : ClosedCheck E (tele2 Model.Native.prop S.Bl.B) Model.Native.prop
    (S.L.reflApp (Model.Native.v 1) (Model.Native.v 0))
    (S.L.reflApp (Model.Native.v 1) (Model.Native.v 0))
  reflectsLit : ∀ val : Bool,
    ClosedCheck E (tele1 Model.Native.prop) Model.Native.prop
      (S.L.reflApp (S.Bl.BL val) (Model.Native.v 0))
      (if val then Model.Native.v 0 else S.L.not (Model.Native.v 0))
  introCongr : ClosedCheck E
    (tele3 Model.Native.prop S.Bl.B (S.L.reflApp (Model.Native.v 1) (Model.Native.v 0)))
    (S.L.dec (Model.Native.v 0))
    (S.L.introApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
    (S.L.introApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
  iteCongr : ClosedCheck E
    (tele4 Model.Native.prop (S.L.dec (Model.Native.v 0)) S.B.U8L S.B.U8L) S.B.U8L
    (S.iteApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
    (S.iteApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
  iteLit : ∀ val : Bool,
    ClosedCheck E
      (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL val) (Model.Native.v 0)) S.B.U8L S.B.U8L) S.B.U8L
      (S.iteApp (Model.Native.v 0) (S.L.introApp (Model.Native.v 0) (S.Bl.BL val) (Model.Native.v 1))
        (Model.Native.v 2) (Model.Native.v 3))
      (if val then Model.Native.v 2 else Model.Native.v 3)
  diteCongr : ClosedCheck E
    (tele4 Model.Native.prop (S.L.dec (Model.Native.v 0))
      (arrow (Model.Native.v 0) S.Ch) (arrow (S.L.not (Model.Native.v 0)) S.Ch)) S.Ch
    (S.diteApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
    (S.diteApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
  diteTrue : ClosedCheck E
    (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v 0))
      (arrow (Model.Native.v 0) S.Ch) (arrow (S.L.not (Model.Native.v 0)) S.Ch)) S.Ch
    (S.diteApp (Model.Native.v 0) (S.L.introApp (Model.Native.v 0) (S.Bl.BL true) (Model.Native.v 1))
      (Model.Native.v 2) (Model.Native.v 3))
    (.app (Model.Native.v 2) (Model.Native.v 1))

private theorem ap_iteApp {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) {iteH : Expr ζ 0 0}
    (hiteEq : S.iteU8L = Expr.app iteH S.B.listU8) {n : Nat}
    (p d t e : Expr ζ 0 n) :
    Model.Native.ap (Model.Native.w iteH) ([S.B.U8L, p, d, t, e]) = S.iteApp p d t e := by
  simp [Model.Native.ap, Utf8Sem.iteApp, ap₂, hiteEq, Model.Native.w, Expr.wkClosed_app]

private theorem ap_diteApp {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E)
    (hditeEq : S.diteChar = Expr.app S.L.dite S.charTy) {n : Nat}
    (p d t e : Expr ζ 0 n) :
    Model.Native.ap (Model.Native.w S.L.dite) ([S.Ch, p, d, t, e]) = S.diteApp p d t e := by
  simp [Model.Native.ap, Utf8Sem.diteApp, ap₂, hditeEq, Model.Native.w, Expr.wkClosed_app]

private theorem wkClosed_eq_rename {ζ : Sigs} {n : Nat} (e : Expr ζ 0 0) :
    e.wkClosed (n := n) = e.rename (fun v => v.elim0) := by
  induction n with
  | zero =>
    have h : (fun v : Var 0 => v.elim0) = Ren.id := by funext v; exact v.elim0
    rw [Expr.wkClosed, h, Expr.rename_id]
  | succ k ih =>
    rw [Expr.wkClosed, ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext v; exact v.elim0

private theorem w_rename {ζ : Sigs} {n m : Nat} (e : Expr ζ 0 0) (ρ : Ren n m) :
    (Model.Native.w (n := n) e).rename ρ = Model.Native.w (n := m) e := by
  simp only [Model.Native.w, wkClosed_eq_rename, Expr.rename_rename]
  congr 1; funext x; exact x.elim0

private theorem v0_wk {ζ : Sigs} {n : Nat} :
    (Model.Native.v (ζ := ζ) (k := n + 1) 0 (by omega)).wk =
      Model.Native.v (ζ := ζ) (k := n + 2) 0 (by omega) := by
  change Expr.var (Ren.wkFrom (n + 1) ⟨0, _⟩) = Expr.var ⟨0, _⟩
  simp [Ren.wkFrom]

private theorem dec_v0_wk {ζ : Sigs} {E : Env ζ} (Lh : LogicHeads E) {n : Nat} :
    (Lh.dec (Model.Native.v (k := n + 1) 0 (by omega))).wk =
      Lh.dec (Model.Native.v (k := n + 2) 0 (by omega)) := by
  change Expr.app ((Model.Native.w Lh.decidable).rename _)
      ((Model.Native.v (k := n + 1) 0 (by omega)).wk) = _
  rw [w_rename, v0_wk]; rfl

private theorem arrow_v0_ch_wk {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) {n : Nat} :
    (arrow (Model.Native.v (k := n + 1) 0 (by omega)) S.Ch).wk =
      arrow (Model.Native.v (k := n + 2) 0 (by omega)) S.Ch := by
  change Expr.forallE ((Model.Native.v (k := n + 1) 0 (by omega)).wk)
      ((Model.Native.w S.charTy).wk.rename _) =
    Expr.forallE _ (Model.Native.w S.charTy).wk
  rw [v0_wk, show (Model.Native.w (n := n + 1) S.charTy).wk = Model.Native.w S.charTy from w_rename _ _,
    w_rename, show (Model.Native.w (n := n + 2) S.charTy).wk = Model.Native.w S.charTy from w_rename _ _]

private theorem arrow_not_v0_ch_wk {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) {n : Nat} :
    (arrow (S.L.not (Model.Native.v (k := n + 1) 0 (by omega))) S.Ch).wk =
      arrow (S.L.not (Model.Native.v (k := n + 2) 0 (by omega))) S.Ch := by
  have hnot : (S.L.not (Model.Native.v (k := n + 1) 0 (by omega))).wk =
      S.L.not (Model.Native.v (k := n + 2) 0 (by omega)) := by
    change Expr.forallE ((Model.Native.v (k := n + 1) 0 (by omega)).wk)
        ((Model.Native.w S.L.false_).wk.rename _) =
      Expr.forallE _ (Model.Native.w S.L.false_).wk
    rw [v0_wk, show (Model.Native.w (n := n + 1) S.L.false_).wk = Model.Native.w S.L.false_ from w_rename _ _,
      w_rename, show (Model.Native.w (n := n + 2) S.L.false_).wk = Model.Native.w S.L.false_ from w_rename _ _]
  change Expr.forallE ((S.L.not (Model.Native.v (k := n + 1) 0 (by omega))).wk)
      ((Model.Native.w S.charTy).wk.rename _) =
    Expr.forallE _ (Model.Native.w S.charTy).wk
  rw [hnot, show (Model.Native.w (n := n + 1) S.charTy).wk = Model.Native.w S.charTy from w_rename _ _,
    w_rename, show (Model.Native.w (n := n + 2) S.charTy).wk = Model.Native.w S.charTy from w_rename _ _]

private theorem branch_schemas_step_common_soundP
    {v v1 v2 v3 v4 v5 v6 : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {l : native.Logic} {iteH : Expr L.ζ 0 0} {bit : Bool}
    {list prop pp p pr r pt t pe e ite np val rt1 p1 dec lhs t1 : U32}
    {o : Option InputId} {q0 q1 q2 q3 q4 q5 r0 r1 r2 r3 r4 r5 : Cursor pureSignature}
    (hst : VState G Δ v)
    (hW : VWorld v S_drop g K₀ L S.B.P (some S.Bl))
    (hL : LogicMatch v S_drop g K₀ L l S.L)
    (hiteEq : S.iteU8L = Expr.app iteH S.B.listU8)
    (hrProp : VRead L v S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hrList : VRead L v S_drop g K₀ List.nil .nil list S.B.listU8)
    (hrIte : VRead L v S_drop g K₀ List.nil .nil ite iteH)
    (hrNp : VRead L v S_drop g K₀ ([pp]) (tele1 Model.Native.prop) np (S.L.not (Model.Native.v (k := 1) 0)))
    (hcP : termCell v.en.t.scope p.val = some (.Free pp))
    (hcR : termCell v.en.t.scope r.val = some (.Free pr))
    (hcT : termCell v.en.t.scope t.val = some (.Free pt))
    (hcE : termCell v.en.t.scope e.val = some (.Free pe))
    (hnd4 : ([pp, pr, pt, pe] : List U32).Nodup)
    (hlt4 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v.next.val)
    (hp1 : p1 = if bit then p else np) (ht1 : t1 = if bit then t else e)
    (l0 : AllReplies (LegalReply pureClosures o) q0)
    (l1 : AllReplies (LegalReply pureClosures o) q1)
    (l2 : AllReplies (LegalReply pureClosures o) q2)
    (l3 : AllReplies (LegalReply pureClosures o) q3)
    (l4 : AllReplies (LegalReply pureClosures o) q4)
    (l5 : AllReplies (LegalReply pureClosures o) q5)
    (hbl : (Twin.Body.Kernel.native.Verifier.bool_lit v bit).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v bit).entry q0 = .ok ((some val, v1), r0))
    (hrt : (Twin.Body.Kernel.native.Verifier.reflects v1 l val p).eval
      (Twin.Body.Kernel.native.Verifier.reflects v1 l val p).entry q1 = .ok ((rt1, v2), r1))
    (hh1 : (Twin.Body.Kernel.native.Verifier.holds v2
        (Array.to_slice (Array.make 1#usize ([(pp, prop)]))) prop rt1 p1).eval
      (Twin.Body.Kernel.native.Verifier.holds v2
        (Array.to_slice (Array.make 1#usize ([(pp, prop)]))) prop rt1 p1).entry q2 = .ok ((some (), v3), r2))
    (hint : (Twin.Body.Kernel.native.Verifier.intro v3 l p val r).eval
      (Twin.Body.Kernel.native.Verifier.intro v3 l p val r).entry q3 = .ok ((dec, v4), r3))
    (happ : (Twin.Body.Kernel.native.Verifier.app v4 ite
        (Array.to_slice (Array.make 5#usize ([list, p, dec, t, e])))).eval
      (Twin.Body.Kernel.native.Verifier.app v4 ite
        (Array.to_slice (Array.make 5#usize ([list, p, dec, t, e])))).entry q4 = .ok ((lhs, v5), r4))
    (hh2 : (Twin.Body.Kernel.native.Verifier.holds v5
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, list), (pe, list)]))) list lhs t1).eval
      (Twin.Body.Kernel.native.Verifier.holds v5
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, list), (pe, list)]))) list lhs t1).entry q5 =
      .ok ((some (), v6), r5)) :
    ∃ G6, VState G6 Δ v6 ∧ VExt v v6 ∧ v6.next = v.next ∧
      VRead L v6 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) rt1 (S.L.reflApp (S.Bl.BL bit) (Model.Native.v (k := 1) 0)) ∧
      (∀ (Γ4 : Metalean.Ctx L.ζ 0 0 4),
        VRead L v6 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 dec
          (S.L.introApp (Model.Native.v (k := 4) 0) (S.Bl.BL bit) (Model.Native.v (k := 4) 1))) ∧
      ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop
        (S.L.reflApp (S.Bl.BL bit) (Model.Native.v 0))
        (if bit then Model.Native.v 0 else S.L.not (Model.Native.v 0)) ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL bit) (Model.Native.v 0)) S.B.U8L S.B.U8L) S.B.U8L
        (S.iteApp (Model.Native.v 0) (S.L.introApp (Model.Native.v 0) (S.Bl.BL bit) (Model.Native.v 1))
          (Model.Native.v 2) (Model.Native.v 3))
        (if bit then Model.Native.v 2 else Model.Native.v 3) := by
  have hpp : pp.val < v.next.val := hlt4 pp (by simp)
  have hne_pr : pr ≠ pp := fun h => by simp [h] at hnd4
  have hne_pt_p : pt ≠ pp := fun h => by simp [h] at hnd4
  have hne_pt_r : pt ≠ pr := fun h => by simp [h] at hnd4
  have hne_pe_p : pe ≠ pp := fun h => by simp [h] at hnd4
  have hne_pe_r : pe ≠ pr := fun h => by simp [h] at hnd4
  have hne_pe_t : pe ≠ pt := fun h => by simp [h] at hnd4
  obtain ⟨B', hBeq, hst1, hx1, hn1, hrVal⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ l0 hbl
  cases Option.some.inj hBeq
  have hpp1 : pp.val < v1.next.val := by rw [hn1]; exact hpp
  have hrP1 : VRead L v1 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0) :=
    readHoleAt (hx1.cells _ _ hcP) ⟨List.nodup_singleton _, by simpa using hpp1⟩ (by simp [placeholderMap])
  have hrVal1 : VRead L v1 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) val (S.Bl.BL bit) := by
    simpa [Bools.BL, Model.Native.w] using hrVal.wkClosed (tele1 Model.Native.prop) (List.nodup_singleton _) (by simpa using hpp1)
  obtain ⟨hst2, hx2, hn2, hrRt1⟩ := v_reflectsP hst1 (hL.of_vext hx1) hrVal1 hrP1 l1 hrt
  have hx02 := hx1.trans hx2
  have hpp2 : pp.val < v2.next.val := Nat.lt_of_lt_of_le hpp hx02.nextLe
  have htele1 : VTeles L v2 S_drop g K₀ ([(pp, prop)] : List (U32 × U32)) (tele1 Model.Native.prop) :=
    VTeles.snoc VTeles.nil (by simp) hpp2 (hrProp.mono hx02)
  have hrP1_2 : VRead L v2 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p1
      (if bit then Model.Native.v (k := 1) 0 else S.L.not (Model.Native.v (k := 1) 0)) := by
    subst hp1
    cases bit
    · exact hrNp.mono hx02
    · exact hrP1.mono hx2
  obtain ⟨G3, hst3, hx3, hn3, hReflLit⟩ := holds_listCheck (Γ := tele1 Model.Native.prop) (T := Model.Native.prop)
    hst2 (hst.vworld_mono hW hx02) (by rfl) (by rfl) htele1
    ((hrProp.mono hx02).wkClosed (tele1 Model.Native.prop) (List.nodup_singleton _) (by simpa using hpp2))
    hrRt1 hrP1_2 l2 hh1 rfl
  have hx03 := hx02.trans hx3
  have hlt4_3 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v3.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt4 q hq) hx03.nextLe
  let Γ4 := tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL bit) (Model.Native.v 0)) S.B.U8L S.B.U8L
  have hmapP : placeholderMap ([pp, pr, pt, pe]) pp = some ⟨0, by simp⟩ := by simp [placeholderMap]
  have hmapR : placeholderMap ([pp, pr, pt, pe]) pr = some ⟨1, by simp⟩ := by simp [placeholderMap, hne_pr]
  have hmapT : placeholderMap ([pp, pr, pt, pe]) pt = some ⟨2, by simp⟩ := by simp [placeholderMap, hne_pt_p, hne_pt_r]
  have hmapE : placeholderMap ([pp, pr, pt, pe]) pe = some ⟨3, by simp⟩ := by simp [placeholderMap, hne_pe_p, hne_pe_r, hne_pe_t]
  have hIntroAny : ∀ (Γ4' : Metalean.Ctx L.ζ 0 0 4),
      VState G3 Δ v4 ∧ VExt v3 v4 ∧ v4.next = v3.next ∧
      VRead L v4 S_drop g K₀ ([pp, pr, pt, pe]) Γ4' dec
        (S.L.introApp (Model.Native.v (k := 4) 0) (S.Bl.BL bit) (Model.Native.v (k := 4) 1)) := by
    intro Γ4'
    have hrP4' : VRead L v3 S_drop g K₀ ([pp, pr, pt, pe]) Γ4' p (Model.Native.v (k := 4) 0) :=
      readHoleAt (hx03.cells _ _ hcP) ⟨hnd4, hlt4_3⟩ hmapP
    have hrR4' : VRead L v3 S_drop g K₀ ([pp, pr, pt, pe]) Γ4' r (Model.Native.v (k := 4) 1) :=
      readHoleAt (hx03.cells _ _ hcR) ⟨hnd4, hlt4_3⟩ hmapR
    have hrVal4' : VRead L v3 S_drop g K₀ ([pp, pr, pt, pe]) Γ4' val (S.Bl.BL bit) := by
      simpa [Bools.BL, Model.Native.w] using
        (hrVal.mono (hx2.trans hx3)).wkClosed (ps := [pp, pr, pt, pe]) Γ4' hnd4 hlt4_3
    exact v_introP hst3 (hL.of_vext hx03) hrP4' hrVal4' hrR4' l3 hint
  obtain ⟨hst4, hx4, hn4, hrDec4⟩ := hIntroAny Γ4
  have hx04 := hx03.trans hx4
  have hlt4_4 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v4.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt4 q hq) hx04.nextLe
  have hrP4 : VRead L v4 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 p (Model.Native.v (k := 4) 0) :=
    readHoleAt (hx04.cells _ _ hcP) ⟨hnd4, hlt4_4⟩ hmapP
  have hrT4 : VRead L v4 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 t (Model.Native.v (k := 4) 2) :=
    readHoleAt (hx04.cells _ _ hcT) ⟨hnd4, hlt4_4⟩ hmapT
  have hrE4 : VRead L v4 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 e (Model.Native.v (k := 4) 3) :=
    readHoleAt (hx04.cells _ _ hcE) ⟨hnd4, hlt4_4⟩ hmapE
  obtain ⟨hst5, hx5, hn5, hrLhs⟩ := v_app5P hst4
    ((hrIte.mono hx04).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4_4)
    ((hrList.mono hx04).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4_4)
    hrP4 hrDec4 hrT4 hrE4 l4 happ
  rw [ap_iteApp S hiteEq] at hrLhs
  have hx05 := hx04.trans hx5
  have hlt4_5 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v5.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt4 q hq) hx05.nextLe
  have hnd2 : ([pp, pr] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hne_pr, List.nodup_singleton _⟩
  have hnd3 : ([pp, pr, pt] : List U32).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hne_pr.symm, hne_pt_p.symm], List.nodup_cons.mpr ⟨by simp [hne_pt_r.symm], List.nodup_singleton _⟩⟩
  have htele4 : VTeles L v5 S_drop g K₀
      ([(pp, prop), (pr, rt1), (pt, list), (pe, list)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (hlt4_5 pp (by simp)) (hrProp.mono hx05))
      (by simp [hne_pr]) (hlt4_5 pr (by simp)) (hrRt1.mono ((hx3.trans hx4).trans hx5)))
      (by simp [hne_pt_p, hne_pt_r]) (hlt4_5 pt (by simp))
        ((hrList.mono hx05).wkClosed (ps := [pp, pr]) _ hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact hlt4_5 _ (by simp))))
      (by simp [hne_pe_p, hne_pe_r, hne_pe_t]) (hlt4_5 pe (by simp))
        ((hrList.mono hx05).wkClosed (ps := [pp, pr, pt]) _ hnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> exact hlt4_5 _ (by simp)))
  have hrT1_5 : VRead L v5 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 t1
      (if bit then Model.Native.v (k := 4) 2 else Model.Native.v (k := 4) 3) := by
    subst ht1
    cases bit
    · exact hrE4.mono hx5
    · exact hrT4.mono hx5
  obtain ⟨G6, hst6, hx6, hn6, hIteLit⟩ := holds_listCheck (Γ := Γ4) (T := S.B.U8L)
    hst5 (hst.vworld_mono hW hx05) (by rfl) (by rfl) htele4
    ((hrList.mono hx05).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4_5) hrLhs hrT1_5 l5 hh2 rfl
  exact ⟨G6, hst6, hx05.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1],
    hrRt1.mono (((hx3.trans hx4).trans hx5).trans hx6),
    fun Γ4' => (hIntroAny Γ4').2.2.2.mono (hx5.trans hx6), hReflLit, hIteLit⟩

private theorem branch_schemas_step_true_dite_soundP
    {v6 v7 v8 v9 : native.Verifier} {G6 : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {ch prop pp p pr r pt t pe e dite tt et rt1 dec lhs1 rhs : U32}
    {o : Option InputId} {q6 q7 q8 r6 r7 r8 : Cursor pureSignature}
    (hst6 : VState G6 Δ v6)
    (hW6 : VWorld v6 S_drop g K₀ L S.B.P (some S.Bl))
    (hditeEq : S.diteChar = Expr.app S.L.dite S.charTy)
    (hrProp : VRead L v6 S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hrCh : VRead L v6 S_drop g K₀ List.nil .nil ch S.charTy)
    (hrDite : VRead L v6 S_drop g K₀ List.nil .nil dite S.L.dite)
    (hrTt : VRead L v6 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) tt (arrow (Model.Native.v (k := 1) 0) S.Ch))
    (hrEt : VRead L v6 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) et (arrow (S.L.not (Model.Native.v (k := 1) 0)) S.Ch))
    (hrRt1 : VRead L v6 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) rt1 (S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0)))
    (hrDec : VRead L v6 S_drop g K₀ ([pp, pr, pt, pe])
      (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0))
        (arrow (Model.Native.v (k := 2) 0) S.Ch) (arrow (S.L.not (Model.Native.v (k := 3) 0)) S.Ch))
      dec (S.L.introApp (Model.Native.v (k := 4) 0) (S.Bl.BL true) (Model.Native.v (k := 4) 1)))
    (hcP : termCell v6.en.t.scope p.val = some (.Free pp))
    (hcR : termCell v6.en.t.scope r.val = some (.Free pr))
    (hcT : termCell v6.en.t.scope t.val = some (.Free pt))
    (hcE : termCell v6.en.t.scope e.val = some (.Free pe))
    (hnd4 : ([pp, pr, pt, pe] : List U32).Nodup)
    (hlt4 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v6.next.val)
    (l6 : AllReplies (LegalReply pureClosures o) q6)
    (l7 : AllReplies (LegalReply pureClosures o) q7)
    (l8 : AllReplies (LegalReply pureClosures o) q8)
    (happ1 : (Twin.Body.Kernel.native.Verifier.app v6 dite
        (Array.to_slice (Array.make 5#usize ([ch, p, dec, t, e])))).eval
      (Twin.Body.Kernel.native.Verifier.app v6 dite
        (Array.to_slice (Array.make 5#usize ([ch, p, dec, t, e])))).entry q6 = .ok ((lhs1, v7), r6))
    (happ2 : (Twin.Body.Kernel.native.Verifier.app v7 t
        (Array.to_slice (Array.make 1#usize ([r])))).eval
      (Twin.Body.Kernel.native.Verifier.app v7 t
        (Array.to_slice (Array.make 1#usize ([r])))).entry q7 = .ok ((rhs, v8), r7))
    (hh3 : (Twin.Body.Kernel.native.Verifier.holds v8
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, tt), (pe, et)]))) ch lhs1 rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v8
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt1), (pt, tt), (pe, et)]))) ch lhs1 rhs).entry q8 =
      .ok ((some (), v9), r8)) :
    ∃ G9, VState G9 Δ v9 ∧ VExt v6 v9 ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v 0))
          (arrow (Model.Native.v 0) S.Ch) (arrow (S.L.not (Model.Native.v 0)) S.Ch)) S.Ch
        (S.diteApp (Model.Native.v 0) (S.L.introApp (Model.Native.v 0) (S.Bl.BL true) (Model.Native.v 1))
          (Model.Native.v 2) (Model.Native.v 3))
        (.app (Model.Native.v 2) (Model.Native.v 1)) := by
  have hne_pr : pr ≠ pp := fun h => by simp [h] at hnd4
  have hne_pt_p : pt ≠ pp := fun h => by simp [h] at hnd4
  have hne_pt_r : pt ≠ pr := fun h => by simp [h] at hnd4
  have hne_pe_p : pe ≠ pp := fun h => by simp [h] at hnd4
  have hne_pe_r : pe ≠ pr := fun h => by simp [h] at hnd4
  have hne_pe_t : pe ≠ pt := fun h => by simp [h] at hnd4
  let Γ4 := tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v 0))
    (arrow (Model.Native.v 0) S.Ch) (arrow (S.L.not (Model.Native.v 0)) S.Ch)
  have hmapP : placeholderMap ([pp, pr, pt, pe]) pp = some ⟨0, by simp⟩ := by simp [placeholderMap]
  have hmapR : placeholderMap ([pp, pr, pt, pe]) pr = some ⟨1, by simp⟩ := by simp [placeholderMap, hne_pr]
  have hmapT : placeholderMap ([pp, pr, pt, pe]) pt = some ⟨2, by simp⟩ := by simp [placeholderMap, hne_pt_p, hne_pt_r]
  have hmapE : placeholderMap ([pp, pr, pt, pe]) pe = some ⟨3, by simp⟩ := by simp [placeholderMap, hne_pe_p, hne_pe_r, hne_pe_t]
  have hrP4 : VRead L v6 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 p (Model.Native.v (k := 4) 0) :=
    readHoleAt hcP ⟨hnd4, hlt4⟩ hmapP
  have hrR4 : VRead L v6 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 r (Model.Native.v (k := 4) 1) :=
    readHoleAt hcR ⟨hnd4, hlt4⟩ hmapR
  have hrT4 : VRead L v6 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 t (Model.Native.v (k := 4) 2) :=
    readHoleAt hcT ⟨hnd4, hlt4⟩ hmapT
  have hrE4 : VRead L v6 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 e (Model.Native.v (k := 4) 3) :=
    readHoleAt hcE ⟨hnd4, hlt4⟩ hmapE
  obtain ⟨hst7, hx7, hn7, hrLhs1⟩ := v_app5P hst6
    (hrDite.wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4)
    (hrCh.wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4)
    hrP4 hrDec hrT4 hrE4 l6 happ1
  rw [ap_diteApp S hditeEq] at hrLhs1
  obtain ⟨hst8, hx8, hn8, hrRhs⟩ := v_app1P hst7 (hrT4.mono hx7) (hrR4.mono hx7) l7 happ2
  have hx68 := hx7.trans hx8
  have hlt4_8 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v8.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt4 q hq) hx68.nextLe
  let Γ2 := tele2 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0))
  let Γ3 := tele3 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0))
    (arrow (Model.Native.v (k := 2) 0) S.Ch)
  have hrTt2 : VRead L v8 S_drop g K₀ ([pp, pr]) Γ2 tt (arrow (Model.Native.v (k := 2) 0) S.Ch) :=
    vread_wk_to (D := S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0)) (hrTt.mono hx68)
      (by simp [hne_pr]) (hlt4_8 pr (by simp)) Γ2 (arrow (Model.Native.v (k := 2) 0) S.Ch)
      (by rfl) (by rw [arrow_v0_ch_wk])
  have hrEt2 : VRead L v8 S_drop g K₀ ([pp, pr]) Γ2 et (arrow (S.L.not (Model.Native.v (k := 2) 0)) S.Ch) :=
    vread_wk_to (D := S.L.reflApp (S.Bl.BL true) (Model.Native.v (k := 1) 0)) (hrEt.mono hx68)
      (by simp [hne_pr]) (hlt4_8 pr (by simp)) Γ2 (arrow (S.L.not (Model.Native.v (k := 2) 0)) S.Ch)
      (by rfl) (by rw [arrow_not_v0_ch_wk])
  have hrEt3 : VRead L v8 S_drop g K₀ ([pp, pr, pt]) Γ3 et (arrow (S.L.not (Model.Native.v (k := 3) 0)) S.Ch) :=
    vread_wk_to (D := arrow (Model.Native.v (k := 2) 0) S.Ch) hrEt2
      (by simp [hne_pt_p, hne_pt_r]) (hlt4_8 pt (by simp)) Γ3 (arrow (S.L.not (Model.Native.v (k := 3) 0)) S.Ch)
      (by rfl) (by rw [arrow_not_v0_ch_wk])
  have htele4 : VTeles L v8 S_drop g K₀
      ([(pp, prop), (pr, rt1), (pt, tt), (pe, et)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (hlt4_8 pp (by simp)) (hrProp.mono hx68))
      (by simp [hne_pr]) (hlt4_8 pr (by simp)) (hrRt1.mono hx68))
      (by simp [hne_pt_p, hne_pt_r]) (hlt4_8 pt (by simp)) hrTt2)
      (by simp [hne_pe_p, hne_pe_r, hne_pe_t]) (hlt4_8 pe (by simp)) hrEt3
  obtain ⟨G9, hst9, hx9, -, hDiteTrue⟩ := holds_listCheck (Γ := Γ4) (T := S.Ch)
    hst8 (hst6.vworld_mono hW6 hx68) (by rfl) (by rfl) htele4
    ((hrCh.mono hx68).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 hlt4_8) (hrLhs1.mono hx8) hrRhs l8 hh3 rfl
  exact ⟨G9, hst9, hx68.trans hx9, hDiteTrue⟩

private theorem six_holes_distinct {pp pb pr pd pt pe n next8 : U32}
    (h0 : pp.val = n.val) (h1 : pb.val = n.val + 1) (h2 : pr.val = n.val + 2)
    (h3 : pd.val = n.val + 3) (h4 : pt.val = n.val + 4) (h5 : pe.val = n.val + 5)
    (h6 : next8.val = n.val + 6) :
    ([pp, pb] : List U32).Nodup ∧
    ([pp, pb, pr] : List U32).Nodup ∧
    ([pp, pd] : List U32).Nodup ∧
    ([pp, pd, pt] : List U32).Nodup ∧
    ([pp, pd, pt, pe] : List U32).Nodup ∧
    ([pp, pr, pt, pe] : List U32).Nodup ∧
    (pb ≠ pp ∧ pr ≠ pp ∧ pr ≠ pb ∧ pd ≠ pp ∧ pt ≠ pp ∧ pt ≠ pd ∧ pe ≠ pp ∧ pe ≠ pd ∧ pe ≠ pt) ∧
    (∀ q ∈ ([pp, pb, pr, pd, pt, pe] : List U32), q.val < next8.val) := by
  have hne : ∀ a b : U32, a.val ≠ b.val → a ≠ b := fun _ _ h hEq => h (congrArg UScalar.val hEq)
  refine ⟨by simp [hne pp pb (by omega)],
    by simp [hne pp pb (by omega), hne pp pr (by omega), hne pb pr (by omega)],
    by simp [hne pp pd (by omega)],
    by simp [hne pp pd (by omega), hne pp pt (by omega), hne pd pt (by omega)],
    by simp [hne pp pd (by omega), hne pp pt (by omega), hne pp pe (by omega),
             hne pd pt (by omega), hne pd pe (by omega), hne pt pe (by omega)],
    by simp [hne pp pr (by omega), hne pp pt (by omega), hne pp pe (by omega),
             hne pr pt (by omega), hne pr pe (by omega), hne pt pe (by omega)],
    ⟨hne pb pp (by omega), hne pr pp (by omega), hne pr pb (by omega),
     hne pd pp (by omega), hne pt pp (by omega), hne pt pd (by omega),
     hne pe pp (by omega), hne pe pd (by omega), hne pe pt (by omega)⟩,
    fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                   rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private structure BranchLoopInv {L : LogicalWorld} (S : Utf8Sem L.E)
    (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (l : native.Logic) (iteH : Expr L.ζ 0 0)
    (prop list ch ite dite np tt et pp p pr r pt t pe e : U32) : Prop where
  world : VWorld v S_drop g K₀ L S.B.P (some S.Bl)
  lm : LogicMatch v S_drop g K₀ L l S.L
  rProp : VRead L v S_drop g K₀ List.nil .nil prop Model.Native.prop
  rList : VRead L v S_drop g K₀ List.nil .nil list S.B.listU8
  rCh : VRead L v S_drop g K₀ List.nil .nil ch S.charTy
  rIte : VRead L v S_drop g K₀ List.nil .nil ite iteH
  rDite : VRead L v S_drop g K₀ List.nil .nil dite S.L.dite
  rNp : VRead L v S_drop g K₀ ([pp]) (tele1 Model.Native.prop) np (S.L.not (Model.Native.v (k := 1) 0 (by decide)))
  rTt : VRead L v S_drop g K₀ ([pp]) (tele1 Model.Native.prop) tt (arrow (Model.Native.v (k := 1) 0 (by decide)) S.Ch)
  rEt : VRead L v S_drop g K₀ ([pp]) (tele1 Model.Native.prop) et (arrow (S.L.not (Model.Native.v (k := 1) 0 (by decide))) S.Ch)
  cP : termCell v.en.t.scope p.val = some (.Free pp)
  cR : termCell v.en.t.scope r.val = some (.Free pr)
  cT : termCell v.en.t.scope t.val = some (.Free pt)
  cE : termCell v.en.t.scope e.val = some (.Free pe)
  lt4 : ∀ q ∈ ([pp, pr, pt, pe] : List U32), q.val < v.next.val

private theorem BranchLoopInv.mono {L : LogicalWorld} {S : Utf8Sem L.E}
    {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {l : native.Logic} {iteH : Expr L.ζ 0 0}
    {prop list ch ite dite np tt et pp p pr r pt t pe e : U32}
    (inv : BranchLoopInv S v S_drop g K₀ l iteH prop list ch ite dite np tt et pp p pr r pt t pe e)
    (hv : VState G Δ v) (hx : VExt v w) :
    BranchLoopInv S w S_drop g K₀ l iteH prop list ch ite dite np tt et pp p pr r pt t pe e :=
  ⟨hv.vworld_mono inv.world hx, inv.lm.of_vext hx,
   inv.rProp.mono hx, inv.rList.mono hx, inv.rCh.mono hx, inv.rIte.mono hx, inv.rDite.mono hx,
   inv.rNp.mono hx, inv.rTt.mono hx, inv.rEt.mono hx,
   hx.cells _ _ inv.cP, hx.cells _ _ inv.cR, hx.cells _ _ inv.cT, hx.cells _ _ inv.cE,
   fun q hq => Nat.lt_of_lt_of_le (inv.lt4 q hq) hx.nextLe⟩

start_proof verifier_string_branch_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {l : native.Logic} {c : native.Closure} {list ch i : U32} {iteH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hW : VWorld v S_drop g K₀ L S.B.P (some S.Bl))
    (hL : LogicMatch v S_drop g K₀ L l S.L)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hgetIte : c.get (toStr "ite") = .ok (some i))
    (_hiteH : DenotesHead L i 1 iteH)
    (_hiteEq : S.iteU8L = Expr.app iteH S.B.listU8)
    (_hditeEq : S.diteChar = Expr.app S.L.dite S.charTy)
    (hlist : VRead L v S_drop g K₀ List.nil .nil list S.B.listU8)
    (hch : VRead L v S_drop g K₀ List.nil .nil ch S.charTy)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).entry q =
      .ok ((some (), w), rest)) :
    StringBranchChecks S := by
  rw [Twin.Body.Kernel.native.literals.Verifier.branch_schemas.eq_body] at hcall
  -- Part 1: prop, bool_type, boolean, 6 distinct holes
  obtain ⟨⟨prop, v1⟩, _, hprop, l1, run1⟩ := body_bind_legal legal hcall; clear hcall
  obtain ⟨hst1, hx1, hn1, hrProp⟩ := v_propP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hprop
  clear hprop legal
  obtain ⟨o0, hbt, run2⟩ := body_bind_lift_ok run1; clear run1
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok run2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨B', _, _, hBeq, _, hBM⟩ := v_bool_type (hst.vworld_mono hW hx1) hbt
  cases Option.some.inj hBeq; clear hbt
  obtain ⟨⟨boolean, v2⟩, _, hbool, l2, run3⟩ := body_bind_legal l1 run2; clear run2
  obtain ⟨hst2, hx2, hn2, hrBool⟩ :=
    v_cP (ps := List.nil) (Γ := .nil) hst1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool l1 hbool
  clear hbool l1 hBM
  have hn2v : v2.next.val = v.next.val := by rw [hn2, hn1]
  obtain ⟨⟨⟨pp, p⟩, v3⟩, _, hh1, l3, run4⟩ := body_bind_legal l2 run3; clear run3
  obtain ⟨hst3, hx3, hppEq, hn3, hcP3⟩ := hole_stepP hst2
    (by rw [hn2v]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 6) _) hnext) l2 hh1; clear hh1 l2
  have hn3v : v3.next.val = v.next.val + 1 := by rw [hn3, hn2v]
  obtain ⟨⟨⟨pb, beta⟩, v4⟩, _, hh2, l4, run5⟩ := body_bind_legal l3 run4; clear run4
  obtain ⟨hst4, hx4, hpbEq, hn4, hcB4⟩ := hole_stepP hst3
    (by rw [hn3v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 6) _) hnext) l3 hh2; clear hh2 l3
  have hn4v : v4.next.val = v.next.val + 2 := by rw [hn4, hn3v]
  obtain ⟨⟨⟨pr, r⟩, v5⟩, _, hh3, l5, run6⟩ := body_bind_legal l4 run5; clear run5
  obtain ⟨hst5, hx5, hprEq, hn5, hcR5⟩ := hole_stepP hst4
    (by rw [hn4v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 6) _) hnext) l4 hh3; clear hh3 l4
  have hn5v : v5.next.val = v.next.val + 3 := by rw [hn5, hn4v]
  obtain ⟨⟨⟨pd, d⟩, v6⟩, _, hh4, l6, run7⟩ := body_bind_legal l5 run6; clear run6
  obtain ⟨hst6, hx6, hpdEq, hn6, hcD6⟩ := hole_stepP hst5
    (by rw [hn5v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 6) _) hnext) l5 hh4; clear hh4 l5
  have hn6v : v6.next.val = v.next.val + 4 := by rw [hn6, hn5v]
  obtain ⟨⟨⟨pt, t⟩, v7⟩, _, hh5, l7, run8⟩ := body_bind_legal l6 run7; clear run7
  obtain ⟨hst7, hx7, hptEq, hn7, hcT7⟩ := hole_stepP hst6
    (by rw [hn6v, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 5 ≤ 6) _) hnext) l6 hh5; clear hh5 l6
  have hn7v : v7.next.val = v.next.val + 5 := by rw [hn7, hn6v]
  obtain ⟨⟨⟨pe, e⟩, v8⟩, _, hh6, _l8, _run9⟩ := body_bind_legal l7 run8; clear run8
  obtain ⟨_hst8, hx8, hpeEq, hn8, _hcE8⟩ := hole_stepP hst7 (by rw [hn7v, Nat.add_assoc]; exact hnext) l7 hh6; clear hh6 l7
  have hx08 := ((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8
  have hppV : pp.val = v.next.val := by rw [hppEq, hn2v]
  have hpbV : pb.val = v.next.val + 1 := by rw [hpbEq, hn3v]
  have hprV : pr.val = v.next.val + 2 := by rw [hprEq, hn4v]
  have hpdV : pd.val = v.next.val + 3 := by rw [hpdEq, hn5v]
  have hptV : pt.val = v.next.val + 4 := by rw [hptEq, hn6v]
  have hpeV : pe.val = v.next.val + 5 := by rw [hpeEq, hn7v]
  have hn8V : v8.next.val = v.next.val + 6 := by rw [hn8, hn7v]
  have _hcP8 := ((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).cells _ _ hcP3
  have _hcB8 := (((hx5.trans hx6).trans hx7).trans hx8).cells _ _ hcB4
  have _hcR8 := ((hx6.trans hx7).trans hx8).cells _ _ hcR5
  have _hcD8 := (hx7.trans hx8).cells _ _ hcD6
  have _hcT8 := hx8.cells _ _ hcT7
  have _hrProp8 := hrProp.mono ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8)
  have _hrBool8 := hrBool.mono (((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8)
  have _hW8 := hst.vworld_mono hW hx08
  have _hL8 := hL.of_vext hx08
  have _hlist8 := hlist.mono hx08
  have _hch8 := hch.mono hx08
  obtain ⟨hfIte, _hkIte⟩ := hclos (toStr "ite") i hgetIte
  have _hfIte8 := cfootprint_of_vext hfIte hx08
  obtain ⟨_hnd_pb, _hnd_pbr, _hnd_pd, _hnd_pdt, _hnd_pdte, _hnd_prte,
    ⟨_hne_bp, _hne_rp, _hne_rb, _hne_dp, _hne_tp, _hne_td, _hne_ep, _hne_ed, _hne_et⟩, _hlt8_all⟩ :=
    six_holes_distinct hppV hpbV hprV hpdV hptV hpeV hn8V
  clear hst1 hx1 hn1 hrProp hst2 hx2 hn2 hrBool hst3 hx3 hppEq hn3 hcP3
    hst4 hx4 hpbEq hn4 hcB4 hst5 hx5 hprEq hn5 hcR5 hst6 hx6 hpdEq hn6 hcD6
    hst7 hx7 hptEq hn7 hcT7 hx8 hpeEq hn8 hx08 hfIte hn2v hn3v hn4v hn5v hn6v hn7v
    hppV hpbV hprV hpdV hptV hpeV hn8V hst hW hL hclos hlist hch hnext

resume_proof verifier_string_branch_soundP_parts := by
  -- Part 2: reflectsCongr and introCongr
  let Γ_pb := tele2 Model.Native.prop S.Bl.B
  obtain ⟨⟨rt, v9⟩, _, hrt, l9, run10⟩ := body_bind_legal _l8 _run9; clear _run9
  have hlt_pb8 : ∀ q ∈ ([pp, pb] : List U32), q.val < v8.next.val :=
    fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact _hlt8_all _ (by simp)
  have hrP_pb : VRead L v8 S_drop g K₀ ([pp, pb]) Γ_pb p (Model.Native.v (k := 2) 0 (by decide)) :=
    readHoleAt _hcP8 ⟨_hnd_pb, hlt_pb8⟩ (by simp [placeholderMap])
  have hrB_pb : VRead L v8 S_drop g K₀ ([pp, pb]) Γ_pb beta (Model.Native.v (k := 2) 1 (by decide)) :=
    readHoleAt _hcB8 ⟨_hnd_pb, hlt_pb8⟩ (by simp [placeholderMap, _hne_bp])
  obtain ⟨hst9, hx9, hn9, hrRt⟩ := v_reflectsP _hst8 _hL8 hrB_pb hrP_pb _l8 hrt; clear hrt _l8
  obtain ⟨_, hs0, run11⟩ := body_bind_lift_ok run10; clear run10; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v10⟩, _, hty1, l10, run12⟩ := body_bind_legal l9 run11; clear run11
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok run12; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have htele1 : VTeles L v9 S_drop g K₀ ([(pp, prop), (pb, boolean)] : List (U32 × U32)) Γ_pb :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) (Nat.lt_of_lt_of_le (_hlt8_all pp (by simp)) hx9.nextLe)
      (_hrProp8.mono hx9))
      (by simp [_hne_bp]) (Nat.lt_of_lt_of_le (_hlt8_all pb (by simp)) hx9.nextLe)
      ((_hrBool8.mono hx9).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _)
        (by simpa using Nat.lt_of_lt_of_le (_hlt8_all pp (by simp)) hx9.nextLe))
  obtain ⟨_, hst10, hx10, hn10, _hReflCongr⟩ := typed_listCheck (Γ := Γ_pb) (T := Model.Native.prop)
    hst9 (_hst8.vworld_mono _hW8 hx9) (by rfl) (by rfl) htele1
    ((_hrProp8.mono hx9).wkClosed (ps := [pp, pb]) Γ_pb _hnd_pb
      (fun q hq => Nat.lt_of_lt_of_le (hlt_pb8 q hq) hx9.nextLe))
    hrRt l9 hty1 rfl; clear hty1 l9
  have hx8_10 := hx9.trans hx10
  have hW10 := _hst8.vworld_mono _hW8 hx8_10
  have hL10 := _hL8.of_vext hx8_10
  have hrProp10 := _hrProp8.mono hx8_10
  have hlist10 := _hlist8.mono hx8_10
  have hch10 := _hch8.mono hx8_10
  have hfIte10 := cfootprint_of_vext _hfIte8 hx8_10
  have hcP10 := hx8_10.cells _ _ _hcP8
  have hcB10 := hx8_10.cells _ _ _hcB8
  have hcR10 := hx8_10.cells _ _ _hcR8
  have hcD10 := hx8_10.cells _ _ _hcD8
  have hcT10 := hx8_10.cells _ _ _hcT8
  have hcE10 := hx8_10.cells _ _ _hcE8
  have hlt10_all : ∀ q ∈ ([pp, pb, pr, pd, pt, pe] : List U32), q.val < v10.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (_hlt8_all q hq) hx8_10.nextLe
  have htele1_10 := htele1.mono hx10
  have hrRt10 := hrRt.mono hx10
  dsimp only [Γ_pb] at _hReflCongr htele1_10 hrRt10
  clear _hnd_pb hlt_pb8 _hlt8_all Γ_pb hrP_pb hrB_pb hst9 hx9 hn9 hrRt htele1 hx10 hn10 hx8_10
    _hst8 _hW8 _hL8 _hrProp8 _hrBool8 _hlist8 _hch8 _hfIte8 _hcP8 _hcB8 _hcR8 _hcD8 _hcT8 _hcE8
  -- Check 2: introCongr
  let Γ_pb := tele2 Model.Native.prop S.Bl.B
  obtain ⟨⟨dp, v11⟩, _, hdp, l11, run13⟩ := body_bind_legal l10 run12; clear run12
  have hrP_10 : VRead L v10 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0 (by decide)) :=
    readHoleAt hcP10 ⟨List.nodup_singleton _, by simpa using hlt10_all pp (by simp)⟩ (by simp [placeholderMap])
  obtain ⟨hst11, hx11, hn11, hrDp⟩ := v_decidableP hst10 hL10 hrP_10 l10 hdp; clear hdp l10
  let Γ_pbr := tele3 Model.Native.prop S.Bl.B (S.L.reflApp (Model.Native.v (k := 2) 1 (by decide)) (Model.Native.v (k := 2) 0 (by decide)))
  obtain ⟨⟨intro, v12⟩, _, hint, l12, run14⟩ := body_bind_legal l11 run13; clear run13
  have hlt_pbr11 : ∀ q ∈ ([pp, pb, pr] : List U32), q.val < v11.next.val :=
    fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (hlt10_all _ (by simp)) hx11.nextLe
  have hrP_pbr : VRead L v11 S_drop g K₀ ([pp, pb, pr]) Γ_pbr p (Model.Native.v (k := 3) 0 (by decide)) :=
    readHoleAt (hx11.cells _ _ hcP10) ⟨_hnd_pbr, hlt_pbr11⟩ (by simp [placeholderMap])
  have hrB_pbr : VRead L v11 S_drop g K₀ ([pp, pb, pr]) Γ_pbr beta (Model.Native.v (k := 3) 1 (by decide)) :=
    readHoleAt (hx11.cells _ _ hcB10) ⟨_hnd_pbr, hlt_pbr11⟩ (by simp [placeholderMap, _hne_bp])
  have hrR_pbr : VRead L v11 S_drop g K₀ ([pp, pb, pr]) Γ_pbr r (Model.Native.v (k := 3) 2 (by decide)) :=
    readHoleAt (hx11.cells _ _ hcR10) ⟨_hnd_pbr, hlt_pbr11⟩ (by simp [placeholderMap, _hne_rp, _hne_rb])
  obtain ⟨hst12, hx12, hn12, hrIntro⟩ := v_introP hst11 (hL10.of_vext hx11) hrP_pbr hrB_pbr hrR_pbr l11 hint; clear hint l11
  obtain ⟨_, hs1, run15⟩ := body_bind_lift_ok run14; clear run14; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v13⟩, _, hty2, _l13, _run16⟩ := body_bind_legal l12 run15; clear run15
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok _run16; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx10_12 := hx11.trans hx12
  have hrDp2 : VRead L v12 S_drop g K₀ ([pp, pb]) Γ_pb dp (S.L.dec (Model.Native.v (k := 2) 0 (by decide))) :=
    vread_wk_to (D := S.Bl.B) (hrDp.mono hx12) (by simp [_hne_bp])
      (Nat.lt_of_lt_of_le (hlt10_all pb (by simp)) hx10_12.nextLe) Γ_pb (S.L.dec (Model.Native.v (k := 2) 0 (by decide)))
      (by rfl) (by rw [dec_v0_wk])
  have hrDp3 : VRead L v12 S_drop g K₀ ([pp, pb, pr]) Γ_pbr dp (S.L.dec (Model.Native.v (k := 3) 0 (by decide))) :=
    vread_wk_to (D := S.L.reflApp (Model.Native.v (k := 2) 1 (by decide)) (Model.Native.v (k := 2) 0 (by decide))) hrDp2
      (by simp [_hne_rp, _hne_rb])
      (Nat.lt_of_lt_of_le (hlt10_all pr (by simp)) hx10_12.nextLe) Γ_pbr (S.L.dec (Model.Native.v (k := 3) 0 (by decide)))
      (by rfl) (by rw [dec_v0_wk])
  have htele2 : VTeles L v12 S_drop g K₀ ([(pp, prop), (pb, boolean), (pr, rt)] : List (U32 × U32)) Γ_pbr :=
    VTeles.snoc (htele1_10.mono hx10_12) (by simp [_hne_rp, _hne_rb])
      (Nat.lt_of_lt_of_le (hlt10_all pr (by simp)) hx10_12.nextLe) (hrRt10.mono hx10_12)
  obtain ⟨_G13, _hst13, hx13, hn13, _hIntroCongr⟩ := typed_listCheck (Γ := Γ_pbr) (T := S.L.dec (Model.Native.v (k := 3) 0 (by decide)))
    hst12 (hst10.vworld_mono hW10 hx10_12) (by rfl) (by rfl) htele2 hrDp3 hrIntro l12 hty2 rfl; clear hty2 l12
  have hx10_13 := hx10_12.trans hx13
  have _hW13 := hst10.vworld_mono hW10 hx10_13
  have _hL13 := hL10.of_vext hx10_13
  have _hrProp13 := hrProp10.mono hx10_13
  have _hlist13 := hlist10.mono hx10_13
  have _hch13 := hch10.mono hx10_13
  have _hrDp13 := hrDp.mono (hx12.trans hx13)
  have _hfIte13 := cfootprint_of_vext hfIte10 hx10_13
  have _hcP13 := hx10_13.cells _ _ hcP10
  have _hcR13 := hx10_13.cells _ _ hcR10
  have _hcD13 := hx10_13.cells _ _ hcD10
  have _hcT13 := hx10_13.cells _ _ hcT10
  have _hcE13 := hx10_13.cells _ _ hcE10
  have _hlt13_all : ∀ q ∈ ([pp, pb, pr, pd, pt, pe] : List U32), q.val < v13.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt10_all q hq) hx10_13.nextLe
  dsimp only [Γ_pbr] at _hIntroCongr
  clear _hnd_pbr hlt10_all _hne_bp _hne_rp _hne_rb Γ_pb hrP_10 hst11 hx11 hn11 hrDp Γ_pbr hlt_pbr11
    hrP_pbr hrB_pbr hrR_pbr hst12 hx12 hn12 hrIntro hx10_12 hrDp2 hrDp3 htele2 hx13 hn13 hx10_13
    hst10 hW10 hL10 hrProp10 hlist10 hch10 hfIte10 hcP10 hcB10 hcR10 hcD10 hcT10 hcE10 htele1_10 hrRt10

resume_proof verifier_string_branch_soundP_parts := by
  -- Part 3: build ite, dite, np, tt, et and check iteCongr & diteCongr
  obtain ⟨o3, hgetIte', run17⟩ := body_bind_lift_ok _run16; clear _run16
  cases o3
  case none => obtain ⟨fin, _⟩ := body_lift_ok run17; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i val1
  have hval1Eq : val1 = i := Option.some.inj (Result.ok_injective (hgetIte'.symm.trans hgetIte))
  subst val1; clear hgetIte' hgetIte
  obtain ⟨⟨ite, v14⟩, _, hite, l14, run18⟩ := body_bind_legal _l13 run17; clear run17
  obtain ⟨hst14, hx14, hn14, hrIte⟩ := v_c1P (ps := List.nil) (Γ := .nil) (k := 1#usize)
    _hst13 _hW13 ⟨List.nodup_nil, by simp⟩ _hfIte13 _hkIte _hiteH _l13 hite; clear hite _l13 _hiteH
  change VRead L v14 S_drop g K₀ List.nil .nil ite iteH at hrIte
  obtain ⟨⟨dite, v15⟩, _, hdite, l15, run19⟩ := body_bind_legal l14 run18; clear run18
  obtain ⟨hst15, hx15, hn15, hrDite⟩ := v_c1P (ps := List.nil) (Γ := .nil) (k := 1#usize)
    hst14 (_hst13.vworld_mono _hW13 hx14) ⟨List.nodup_nil, by simp⟩
    (cfootprint_of_vext _hL13.footDite hx14) _hL13.keptDite _hL13.dite l14 hdite; clear hdite l14
  change VRead L v15 S_drop g K₀ List.nil .nil dite S.L.dite at hrDite
  have hx13_15 := hx14.trans hx15
  obtain ⟨⟨np, v16⟩, _, hnp, l16, run20⟩ := body_bind_legal l15 run19; clear run19
  have hrP_15 : VRead L v15 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0 (by decide)) :=
    readHoleAt (hx13_15.cells _ _ _hcP13)
      ⟨List.nodup_singleton _, by simpa using Nat.lt_of_lt_of_le (_hlt13_all pp (by simp)) hx13_15.nextLe⟩
      (by simp [placeholderMap])
  obtain ⟨hst16, hx16, hn16, hrNp⟩ := v_notP hst15 (_hL13.of_vext hx13_15) hrP_15 l15 hnp; clear hnp l15
  have hx13_16 := hx13_15.trans hx16
  have hpp16 : pp.val < v16.next.val := Nat.lt_of_lt_of_le (_hlt13_all pp (by simp)) hx13_16.nextLe
  obtain ⟨⟨tt, v17⟩, _, htt, l17, run21⟩ := body_bind_legal l16 run20; clear run20
  obtain ⟨hst17, hx17, hn17, hrTt⟩ := v_arrowP hst16 (hrP_15.mono hx16)
    ((_hch13.mono hx13_16).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _) (by simpa using hpp16)) l16 htt; clear htt l16
  have hx13_17 := hx13_16.trans hx17
  have hpp17 : pp.val < v17.next.val := Nat.lt_of_lt_of_le hpp16 hx17.nextLe
  obtain ⟨⟨et, v18⟩, _, het, _l18, _run22⟩ := body_bind_legal l17 run21; clear run21
  obtain ⟨_hst18, hx18, hn18, _hrEt⟩ := v_arrowP hst17 (hrNp.mono hx17)
    ((_hch13.mono hx13_17).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _) (by simpa using hpp17)) l17 het; clear het l17
  have hx13_18 := hx13_17.trans hx18
  have _hW18 := _hst13.vworld_mono _hW13 hx13_18
  have _hL18 := _hL13.of_vext hx13_18
  have _hrProp18 := _hrProp13.mono hx13_18
  have _hlist18 := _hlist13.mono hx13_18
  have _hch18 := _hch13.mono hx13_18
  have _hrDp18 := _hrDp13.mono hx13_18
  have _hrIte18 := hrIte.mono (((hx15.trans hx16).trans hx17).trans hx18)
  have _hrDite18 := hrDite.mono ((hx16.trans hx17).trans hx18)
  have _hrNp18 := hrNp.mono (hx17.trans hx18)
  have _hrTt18 := hrTt.mono hx18
  have _hcP18 := hx13_18.cells _ _ _hcP13
  have _hcR18 := hx13_18.cells _ _ _hcR13
  have _hcD18 := hx13_18.cells _ _ _hcD13
  have _hcT18 := hx13_18.cells _ _ _hcT13
  have _hcE18 := hx13_18.cells _ _ _hcE13
  have _hlt18_all : ∀ q ∈ ([pp, pb, pr, pd, pt, pe] : List U32), q.val < v18.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (_hlt13_all q hq) hx13_18.nextLe
  clear hst14 hx14 hn14 hrIte hst15 hx15 hn15 hrDite hx13_15 hrP_15
    hst16 hx16 hn16 hrNp hx13_16 hpp16 hst17 hx17 hn17 hrTt hx13_17 hpp17 hx18 hn18 hx13_18
    _hst13 _hW13 _hL13 _hrProp13 _hlist13 _hch13 _hrDp13 _hfIte13 _hkIte _hcP13 _hcR13 _hcD13 _hcT13 _hcE13 _hlt13_all

resume_proof verifier_string_branch_soundP_parts := by
  -- Part 4: Check 3 (iteCongr) and Check 4 (diteCongr)
  let Γ_ite := tele4 Model.Native.prop (S.L.dec (Model.Native.v (k := 1) 0 (by decide))) S.B.U8L S.B.U8L
  have hlt_pdte18 : ∀ q ∈ ([pp, pd, pt, pe] : List U32), q.val < v18.next.val :=
    fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> exact _hlt18_all _ (by simp)
  have hmapP_d : placeholderMap ([pp, pd, pt, pe]) pp = some ⟨0, by simp⟩ := by simp [placeholderMap]
  have hmapD_d : placeholderMap ([pp, pd, pt, pe]) pd = some ⟨1, by simp⟩ := by simp [placeholderMap, _hne_dp]
  have hmapT_d : placeholderMap ([pp, pd, pt, pe]) pt = some ⟨2, by simp⟩ := by simp [placeholderMap, _hne_tp, _hne_td]
  have hmapE_d : placeholderMap ([pp, pd, pt, pe]) pe = some ⟨3, by simp⟩ := by simp [placeholderMap, _hne_ep, _hne_ed, _hne_et]
  obtain ⟨_, hs2, run23⟩ := body_bind_lift_ok _run22; clear _run22; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨call, v19⟩, _, hcallIte, l19, run24⟩ := body_bind_legal _l18 run23; clear run23
  obtain ⟨hst19, hx19, hn19, hrCallIte⟩ := v_app5P _hst18
    (_hrIte18.wkClosed (ps := [pp, pd, pt, pe]) Γ_ite _hnd_pdte hlt_pdte18)
    (_hlist18.wkClosed (ps := [pp, pd, pt, pe]) Γ_ite _hnd_pdte hlt_pdte18)
    (readHoleAt _hcP18 ⟨_hnd_pdte, hlt_pdte18⟩ hmapP_d)
    (readHoleAt _hcD18 ⟨_hnd_pdte, hlt_pdte18⟩ hmapD_d)
    (readHoleAt _hcT18 ⟨_hnd_pdte, hlt_pdte18⟩ hmapT_d)
    (readHoleAt _hcE18 ⟨_hnd_pdte, hlt_pdte18⟩ hmapE_d) _l18 hcallIte; clear hcallIte _l18
  rw [ap_iteApp S _hiteEq] at hrCallIte
  obtain ⟨_, hs3, run25⟩ := body_bind_lift_ok run24; clear run24; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o4, v20⟩, _, hty3, l20, run26⟩ := body_bind_legal l19 run25; clear run25
  cases o4
  case none => obtain ⟨fin, _⟩ := body_lift_ok run26; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hlt_pdte19 : ∀ q ∈ ([pp, pd, pt, pe] : List U32), q.val < v19.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt_pdte18 q hq) hx19.nextLe
  have htele3 : VTeles L v19 S_drop g K₀
      ([(pp, prop), (pd, dp), (pt, list), (pe, list)] : List (U32 × U32)) Γ_ite :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (hlt_pdte19 pp (by simp)) (_hrProp18.mono hx19))
      (by simp [_hne_dp]) (hlt_pdte19 pd (by simp)) (_hrDp18.mono hx19))
      (by simp [_hne_tp, _hne_td]) (hlt_pdte19 pt (by simp))
      ((_hlist18.mono hx19).wkClosed (ps := [pp, pd]) _ _hnd_pd (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact hlt_pdte19 _ (by simp))))
      (by simp [_hne_ep, _hne_ed, _hne_et]) (hlt_pdte19 pe (by simp))
      ((_hlist18.mono hx19).wkClosed (ps := [pp, pd, pt]) _ _hnd_pdt (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> exact hlt_pdte19 _ (by simp)))
  obtain ⟨_, hst20, hx20, hn20, _hIteCongr⟩ := typed_listCheck (Γ := Γ_ite) (T := S.B.U8L)
    hst19 (_hst18.vworld_mono _hW18 hx19) (by rfl) (by rfl) htele3
    ((_hlist18.mono hx19).wkClosed (ps := [pp, pd, pt, pe]) Γ_ite _hnd_pdte hlt_pdte19) hrCallIte l19 hty3 rfl; clear hty3 l19
  have hx18_20 := hx19.trans hx20
  have hW20 := _hst18.vworld_mono _hW18 hx18_20
  have hL20 := _hL18.of_vext hx18_20
  have hrProp20 := _hrProp18.mono hx18_20
  have hlist20 := _hlist18.mono hx18_20
  have hch20 := _hch18.mono hx18_20
  have hrDp20 := _hrDp18.mono hx18_20
  have hrIte20 := _hrIte18.mono hx18_20
  have hrDite20 := _hrDite18.mono hx18_20
  have hrNp20 := _hrNp18.mono hx18_20
  have hrTt20 := _hrTt18.mono hx18_20
  have hrEt20 := _hrEt.mono hx18_20
  have hcP20 := hx18_20.cells _ _ _hcP18
  have hcR20 := hx18_20.cells _ _ _hcR18
  have hcD20 := hx18_20.cells _ _ _hcD18
  have hcT20 := hx18_20.cells _ _ _hcT18
  have hcE20 := hx18_20.cells _ _ _hcE18
  have hlt20_all : ∀ q ∈ ([pp, pb, pr, pd, pt, pe] : List U32), q.val < v20.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (_hlt18_all q hq) hx18_20.nextLe
  dsimp only [Γ_ite] at _hIteCongr
  clear Γ_ite hlt_pdte18 hst19 hx19 hn19 hrCallIte hlt_pdte19 _hnd_pd _hnd_pdt htele3 hx20 hn20 hx18_20
    _hst18 _hW18 _hL18 _hrProp18 _hlist18 _hch18 _hrDp18 _hrIte18 _hrDite18 _hrNp18 _hrTt18 _hrEt
    _hcP18 _hcR18 _hcD18 _hcT18 _hcE18 _hlt18_all
  -- Check 4: diteCongr
  let Γ_dite := tele4 Model.Native.prop (S.L.dec (Model.Native.v (k := 1) 0 (by decide)))
    (arrow (Model.Native.v (k := 2) 0 (by decide)) S.Ch) (arrow (S.L.not (Model.Native.v (k := 3) 0 (by decide))) S.Ch)
  have hlt_pdte20 : ∀ q ∈ ([pp, pd, pt, pe] : List U32), q.val < v20.next.val :=
    fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> exact hlt20_all _ (by simp)
  obtain ⟨_, hs4, run27⟩ := body_bind_lift_ok run26; clear run26; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨call1, v21⟩, _, hcallDite, l21, run28⟩ := body_bind_legal l20 run27; clear run27
  obtain ⟨hst21, hx21, hn21, hrCallDite⟩ := v_app5P hst20
    (hrDite20.wkClosed (ps := [pp, pd, pt, pe]) Γ_dite _hnd_pdte hlt_pdte20)
    (hch20.wkClosed (ps := [pp, pd, pt, pe]) Γ_dite _hnd_pdte hlt_pdte20)
    (readHoleAt hcP20 ⟨_hnd_pdte, hlt_pdte20⟩ hmapP_d)
    (readHoleAt hcD20 ⟨_hnd_pdte, hlt_pdte20⟩ hmapD_d)
    (readHoleAt hcT20 ⟨_hnd_pdte, hlt_pdte20⟩ hmapT_d)
    (readHoleAt hcE20 ⟨_hnd_pdte, hlt_pdte20⟩ hmapE_d) l20 hcallDite; clear hcallDite l20
  rw [ap_diteApp S _hditeEq] at hrCallDite
  obtain ⟨_, hs5, run29⟩ := body_bind_lift_ok run28; clear run28; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o5, v22⟩, _, hty4, _l22, _run30⟩ := body_bind_legal l21 run29; clear run29
  cases o5
  case none => obtain ⟨fin, _⟩ := body_lift_ok _run30; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hlt_pdte21 : ∀ q ∈ ([pp, pd, pt, pe] : List U32), q.val < v21.next.val :=
    fun q hq => Nat.lt_of_lt_of_le (hlt_pdte20 q hq) hx21.nextLe
  let Γ_pd := tele2 Model.Native.prop (S.L.dec (Model.Native.v (k := 1) 0 (by decide)))
  let Γ_pdt := tele3 Model.Native.prop (S.L.dec (Model.Native.v (k := 1) 0 (by decide))) (arrow (Model.Native.v (k := 2) 0 (by decide)) S.Ch)
  have hrTt_pd : VRead L v21 S_drop g K₀ ([pp, pd]) Γ_pd tt (arrow (Model.Native.v (k := 2) 0 (by decide)) S.Ch) :=
    vread_wk_to (D := S.L.dec (Model.Native.v (k := 1) 0 (by decide))) (hrTt20.mono hx21)
      (by simp [_hne_dp]) (hlt_pdte21 pd (by simp)) Γ_pd (arrow (Model.Native.v (k := 2) 0 (by decide)) S.Ch)
      (by rfl) (by rw [arrow_v0_ch_wk])
  have hrEt_pd : VRead L v21 S_drop g K₀ ([pp, pd]) Γ_pd et (arrow (S.L.not (Model.Native.v (k := 2) 0 (by decide))) S.Ch) :=
    vread_wk_to (D := S.L.dec (Model.Native.v (k := 1) 0 (by decide))) (hrEt20.mono hx21)
      (by simp [_hne_dp]) (hlt_pdte21 pd (by simp)) Γ_pd (arrow (S.L.not (Model.Native.v (k := 2) 0 (by decide))) S.Ch)
      (by rfl) (by rw [arrow_not_v0_ch_wk])
  have hrEt_pdt : VRead L v21 S_drop g K₀ ([pp, pd, pt]) Γ_pdt et (arrow (S.L.not (Model.Native.v (k := 3) 0 (by decide))) S.Ch) :=
    vread_wk_to (D := arrow (Model.Native.v (k := 2) 0 (by decide)) S.Ch) hrEt_pd
      (by simp [_hne_tp, _hne_td]) (hlt_pdte21 pt (by simp))
      Γ_pdt (arrow (S.L.not (Model.Native.v (k := 3) 0 (by decide))) S.Ch) (by rfl) (by rw [arrow_not_v0_ch_wk])
  have htele4 : VTeles L v21 S_drop g K₀
      ([(pp, prop), (pd, dp), (pt, tt), (pe, et)] : List (U32 × U32)) Γ_dite :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (hlt_pdte21 pp (by simp)) (hrProp20.mono hx21))
      (by simp [_hne_dp]) (hlt_pdte21 pd (by simp)) (hrDp20.mono hx21))
      (by simp [_hne_tp, _hne_td]) (hlt_pdte21 pt (by simp)) hrTt_pd)
      (by simp [_hne_ep, _hne_ed, _hne_et]) (hlt_pdte21 pe (by simp)) hrEt_pdt
  obtain ⟨_G22, _hst22, hx22, hn22, _hDiteCongr⟩ := typed_listCheck (Γ := Γ_dite) (T := S.Ch)
    hst21 (hst20.vworld_mono hW20 hx21) (by rfl) (by rfl) htele4
    ((hch20.mono hx21).wkClosed (ps := [pp, pd, pt, pe]) Γ_dite _hnd_pdte hlt_pdte21) hrCallDite l21 hty4 rfl; clear hty4 l21
  have hx20_22 := hx21.trans hx22
  have _hInv22 : BranchLoopInv S v22 S_drop g K₀ l iteH prop list ch ite dite np tt et pp p pr r pt t pe e :=
    ⟨hst20.vworld_mono hW20 hx20_22, hL20.of_vext hx20_22,
     hrProp20.mono hx20_22, hlist20.mono hx20_22, hch20.mono hx20_22,
     hrIte20.mono hx20_22, hrDite20.mono hx20_22,
     hrNp20.mono hx20_22, hrTt20.mono hx20_22, hrEt20.mono hx20_22,
     hx20_22.cells _ _ hcP20, hx20_22.cells _ _ hcR20,
     hx20_22.cells _ _ hcT20, hx20_22.cells _ _ hcE20,
     fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (hlt20_all _ (by simp)) hx20_22.nextLe⟩
  dsimp only [Γ_dite] at _hDiteCongr
  clear _hnd_pdte _hne_dp _hne_tp _hne_td _hne_ep _hne_ed _hne_et hmapP_d hmapD_d hmapT_d hmapE_d
    Γ_dite hlt_pdte20 hst21 hx21 hn21 hrCallDite hlt_pdte21 Γ_pd Γ_pdt hrTt_pd hrEt_pd hrEt_pdt
    htele4 hx22 hn22 hx20_22 hst20 hW20 hL20 hrProp20 hlist20 hch20 hrDp20 hrIte20 hrDite20
    hrNp20 hrTt20 hrEt20 hcP20 hcR20 hcD20 hcT20 hcE20 hlt20_all

finish_proof verifier_string_branch_soundP_parts := by
  -- Part 4: `branch_schemas_loop` via `Body.mutual_spec`
  obtain ⟨iter, hiter, run31⟩ := body_bind_lift_ok _run30; clear _run30
  have hiterEq : iter = ⟨[false, true]⟩ := by
    simpa [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, Array.make] using
      (Result.ok_injective hiter).symm
  subst hiterEq
  obtain ⟨s6, _, hloop, _, hfin⟩ := body_bind_legal _l22 run31; clear run31
  have hnotInrNone : ∀ vFail it f', s6 ≠ Sum.inr (none, vFail, it, f') := by
    intro vFail it f' hs
    rw [hs] at hfin
    obtain ⟨fin, _⟩ := body_lift_ok hfin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  rw [Twin.Body.Kernel.native.literals.Verifier.branch_schemas_loop.eq_body] at hloop
  have hSpec := mutual_spec_inv2 _
    (spec := fun it0 v0 qc r0 _ =>
      ∀ (G0 : Ghost),
        VState G0 Δ v0 →
        BranchLoopInv S v0 S_drop g K₀ l iteH prop list ch ite dite np tt et pp p pr r pt t pe e →
        AllReplies (LegalReply pureClosures o) qc →
        (∀ vFail it f', r0 ≠ Sum.inr (none, vFail, it, f')) →
        ∀ bit ∈ it0.remaining,
          ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop
            (S.L.reflApp (S.Bl.BL bit) (Model.Native.v 0 (by decide)))
            (if bit then Model.Native.v 0 (by decide) else S.L.not (Model.Native.v 0 (by decide))) ∧
          ClosedCheck L.E
            (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL bit) (Model.Native.v 0 (by decide))) S.B.U8L S.B.U8L) S.B.U8L
            (S.iteApp (Model.Native.v 0 (by decide)) (S.L.introApp (Model.Native.v 0 (by decide)) (S.Bl.BL bit) (Model.Native.v 1 (by decide)))
              (Model.Native.v 2 (by decide)) (Model.Native.v 3 (by decide)))
            (if bit then Model.Native.v 2 (by decide) else Model.Native.v 3 (by decide)) ∧
          (bit = true →
            ClosedCheck L.E
              (tele4 Model.Native.prop (S.L.reflApp (S.Bl.BL true) (Model.Native.v 0 (by decide)))
                (arrow (Model.Native.v 0 (by decide)) S.Ch) (arrow (S.L.not (Model.Native.v 0 (by decide))) S.Ch)) S.Ch
              (S.diteApp (Model.Native.v 0 (by decide)) (S.L.introApp (Model.Native.v 0 (by decide)) (S.Bl.BL true) (Model.Native.v 1 (by decide)))
                (Model.Native.v 2 (by decide)) (Model.Native.v 3 (by decide)))
              (.app (Model.Native.v 2 (by decide)) (Model.Native.v 1 (by decide)))))
    ?_ hloop _G22 _hst22 _hInv22 _l22 hnotInrNone
  · exact ⟨_hReflCongr, fun b => (hSpec b (by cases b <;> simp)).1,
      _hIntroCongr, _hIteCongr, fun b => (hSpec b (by cases b <;> simp)).2.1,
      _hDiteCongr, (hSpec true (by simp)).2.2 rfl⟩
  intro it0 v0 calls ih qc r0 rest0 hrun G0 hst0 hInv0 leg0 hnotNone
  dsimp only at hrun
  obtain ⟨⟨o_it, it1⟩, hnextIt, hl1⟩ := mbody_bind_lift_ok hrun; clear hrun
  cases hrem : it0.remaining with
  | nil =>
    intro bit hmem; cases hmem
  | cons bit bits =>
    have ho : o_it = some bit ∧ it1 = ⟨bits⟩ := by
      unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        StdModel.arrayIterator StdModel.arrayNext at hnextIt
      dsimp only at hnextIt
      rw [hrem] at hnextIt
      exact Prod.mk.inj (Result.ok_injective hnextIt).symm
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨⟨o1, a1⟩, _, hbl, la1, hl2⟩ := mbody_bind_legal leg0 hl1; clear hl1
    cases o1
    case none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl2
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    rename_i val
    obtain ⟨⟨rt1, a2⟩, _, hrt, la2, hl3⟩ := mbody_bind_legal la1 hl2; clear hl2
    obtain ⟨_, hs64, hl4⟩ := mbody_bind_lift_ok hl3; clear hl3; simp only [lift] at hs64; cases Result.ok_injective hs64
    obtain ⟨p1, hp1, hl5⟩ := mbody_bind_lift_ok hl4; clear hl4
    obtain ⟨⟨o2, a3⟩, _, hh1, la3, hl6⟩ := mbody_bind_legal la2 hl5; clear hl5
    cases o2
    case none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl6
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    obtain ⟨⟨dec, a4⟩, _, hint, la4, hl7⟩ := mbody_bind_legal la3 hl6; clear hl6
    obtain ⟨_, hs65, hl8⟩ := mbody_bind_lift_ok hl7; clear hl7; simp only [lift] at hs65; cases Result.ok_injective hs65
    obtain ⟨⟨lhs, a5⟩, _, happ, la5, hl9⟩ := mbody_bind_legal la4 hl8; clear hl8
    obtain ⟨_, hs66, hl10⟩ := mbody_bind_lift_ok hl9; clear hl9; simp only [lift] at hs66; cases Result.ok_injective hs66
    obtain ⟨t1, ht1, hl11⟩ := mbody_bind_lift_ok hl10; clear hl10
    obtain ⟨⟨o3, a6⟩, _, hh2, la6, hl12⟩ := mbody_bind_legal la5 hl11; clear hl11
    cases o3
    case none =>
      obtain ⟨s67, hs67, hl13⟩ := mbody_bind_lift_ok hl12; clear hl12
      cases Result.ok_injective hs67
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hl13
      exact absurd (Result.ok_injective f0).symm (hnotNone _ _ _)
    have hp1Eq : p1 = if bit then p else np := by cases bit <;> exact (Result.ok_injective hp1).symm
    have ht1Eq : t1 = if bit then t else e := by cases bit <;> exact (Result.ok_injective ht1).symm
    obtain ⟨Ga6, hsta6, hxa6, -, hrRt1_a6, hrDec_a6, hReflLit, hIteLit⟩ :=
      branch_schemas_step_common_soundP hst0 hInv0.world hInv0.lm _hiteEq
        hInv0.rProp hInv0.rList hInv0.rIte hInv0.rNp hInv0.cP hInv0.cR hInv0.cT hInv0.cE
        _hnd_prte hInv0.lt4 hp1Eq ht1Eq leg0 la1 la2 la3 la4 la5 hbl hrt hh1 hint happ hh2
    cases bit
    case false =>
      obtain ⟨s67, hs67, hl_call⟩ := mbody_bind_lift_ok hl12; clear hl12
      cases Result.ok_injective hs67
      have hRest := ih _ _ _ r0 rest0 (MBody.evalWith_call_ok hl_call)
        Ga6 hsta6 (hInv0.mono hst0 hxa6) la6 hnotNone
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbTail
      · exact ⟨hReflLit, hIteLit, fun h => Bool.noConfusion h⟩
      · exact hRest b hbTail
    case true =>
      obtain ⟨s67, _, hinner, hl_call⟩ := MBody.evalWith_bind_ok hl12; clear hl12
      obtain ⟨_, hs68, hinner1⟩ := mbody_bind_lift_ok hinner; clear hinner; simp only [lift] at hs68; cases Result.ok_injective hs68
      obtain ⟨⟨lhs1, b7⟩, _, happd, lb7, hinner2⟩ := mbody_bind_legal la6 hinner1; clear hinner1
      obtain ⟨_, hs69, hinner3⟩ := mbody_bind_lift_ok hinner2; clear hinner2; simp only [lift] at hs69; cases Result.ok_injective hs69
      obtain ⟨⟨rhs1, b8⟩, _, happr, lb8, hinner4⟩ := mbody_bind_legal lb7 hinner3; clear hinner3
      obtain ⟨_, hs70, hinner5⟩ := mbody_bind_lift_ok hinner4; clear hinner4; simp only [lift] at hs70; cases Result.ok_injective hs70
      obtain ⟨⟨o4, b9⟩, _, hh3, lb9, hinner6⟩ := mbody_bind_legal lb8 hinner5; clear hinner5
      cases o4
      case none =>
        obtain ⟨f0, rfl⟩ := MBody.evalWith_lift_ok hinner6
        cases Result.ok_injective f0
        obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hl_call
        exact absurd (Result.ok_injective f1).symm (hnotNone _ _ _)
      obtain ⟨f0, rfl⟩ := MBody.evalWith_lift_ok hinner6
      cases Result.ok_injective f0
      have hInvA6 := hInv0.mono hst0 hxa6
      obtain ⟨Gb9, hstb9, hxb9, hDiteTrue⟩ :=
        branch_schemas_step_true_dite_soundP hsta6 hInvA6.world _hditeEq
          hInvA6.rProp hInvA6.rCh hInvA6.rDite hInvA6.rTt hInvA6.rEt hrRt1_a6 (hrDec_a6 _)
          hInvA6.cP hInvA6.cR hInvA6.cT hInvA6.cE
          _hnd_prte hInvA6.lt4 la6 lb7 lb8 happd happr hh3
      have hRest := ih _ _ _ r0 rest0 (MBody.evalWith_call_ok hl_call)
        Gb9 hstb9 (hInv0.mono hst0 (hxa6.trans hxb9)) lb9 hnotNone
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbTail
      · exact ⟨hReflLit, hIteLit, fun _ => hDiteTrue⟩
      · exact hRest b hbTail

/-- Soundness of a successful Twin `native.literals.Verifier.branch_schemas` run:
produces all seven `ClosedCheck` schemas of `StringBranchChecks S`. -/
theorem verifier_string_branch_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {l : native.Logic} {c : native.Closure} {list ch i : U32} {iteH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hW : VWorld v S_drop g K₀ L S.B.P (some S.Bl))
    (hL : LogicMatch v S_drop g K₀ L l S.L)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hgetIte : c.get (toStr "ite") = .ok (some i))
    (hiteH : DenotesHead L i 1 iteH)
    (hiteEq : S.iteU8L = Expr.app iteH S.B.listU8)
    (hditeEq : S.diteChar = Expr.app S.L.dite S.charTy)
    (hlist : VRead L v S_drop g K₀ List.nil .nil list S.B.listU8)
    (hch : VRead L v S_drop g K₀ List.nil .nil ch S.charTy)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).eval
      (Twin.Body.Kernel.native.literals.Verifier.branch_schemas v l c list ch).entry q =
      .ok ((some (), w), rest)) :
    StringBranchChecks S :=
  verifier_string_branch_soundP_parts hst hW hL hclos hgetIte hiteH hiteEq hditeEq hlist hch hnext legal hcall

end Layered.Stateful.Native
