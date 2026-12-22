import Layered.Stateful.Native.Bytes
import Layered.Stateful.Native.StringConstructor

/-!
# Native Connective Schemas Bridge (`native.literals.Verifier.connective_schemas`)

Twin interpretation of `Kernel.native.literals.Verifier.connective_schemas`
(`kernel/src/native/literals.rs`) for `Or` (`and = false`) and `And` (`and = true`):
1. `OrChecks S` and `AndChecks S`: the six `Or` / `instDecidableOr` and four `And` /
   `instDecidableAnd` `ClosedCheck` schemas matching `Model.Native.Utf8Sem.Utf8SchS`.
2. `verifier_or_soundP` and `verifier_and_soundP`: soundness of successful Twin
   `connective_schemas` runs, extracting constructor heads (`Or.inl`, `Or.inr` / `And.intro`)
   and threading `VState`/`VExt` and `out.next.val = start.next.val + 4`.
-/

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Check
open Model.Native Model.ProofParts

namespace Layered.Stateful.Native

/-- The six `Or` / `instDecidableOr` schemas checked by `connective_schemas ... false`,
matching the corresponding fields of `Model.Native.Utf8Sem.Utf8SchS` at `ClosedCheck E`. -/
structure OrChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) : Prop where
  orTy : ClosedCheck E (tele2 prop prop) prop (S.orApp (v 0) (v 1)) (S.orApp (v 0) (v 1))
  decOrTy : ClosedCheck E (tele4 prop prop (S.L.dec (v 0)) (S.L.dec (v 1))) (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (v 2) (v 3)) (S.decOrApp (v 0) (v 1) (v 2) (v 3))
  orInlTy : ClosedCheck E (tele3 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)))
    (S.L.reflApp (S.Bl.BL true) (S.orApp (v 0) (v 1)))
    (S.orInlApp (v 0) (v 1) (v 2)) (S.orInlApp (v 0) (v 1) (v 2))
  orInrTy : ClosedCheck E (tele3 prop prop (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.reflApp (S.Bl.BL true) (S.orApp (v 0) (v 1)))
    (S.orInrApp (v 0) (v 1) (v 2)) (S.orInrApp (v 0) (v 1) (v 2))
  decOrTrueL : ClosedCheck E (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
    (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL true) (v 2)) (v 3))
    (S.L.introApp (S.orApp (v 0) (v 1)) (S.Bl.BL true) (S.orInlApp (v 0) (v 1) (v 2)))
  decOrFalseTrue : ClosedCheck E
    (tele4 prop prop (S.L.reflApp (S.Bl.BL false) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL false) (v 2)) (S.L.introApp (v 1) (S.Bl.BL true) (v 3)))
    (S.L.introApp (S.orApp (v 0) (v 1)) (S.Bl.BL true) (S.orInrApp (v 0) (v 1) (v 3)))

/-- The four `And` / `instDecidableAnd` schemas checked by `connective_schemas ... true`,
matching the corresponding fields of `Model.Native.Utf8Sem.Utf8SchS` at `ClosedCheck E`. -/
structure AndChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) : Prop where
  andTy : ClosedCheck E (tele2 prop prop) prop (S.andApp (v 0) (v 1)) (S.andApp (v 0) (v 1))
  decAndTy : ClosedCheck E (tele4 prop prop (S.L.dec (v 0)) (S.L.dec (v 1))) (S.L.dec (S.andApp (v 0) (v 1)))
    (S.decAndApp (v 0) (v 1) (v 2) (v 3)) (S.decAndApp (v 0) (v 1) (v 2) (v 3))
  andIntroTy : ClosedCheck E
    (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.reflApp (S.Bl.BL true) (S.andApp (v 0) (v 1)))
    (S.andIntroApp (v 0) (v 1) (v 2) (v 3)) (S.andIntroApp (v 0) (v 1) (v 2) (v 3))
  decAndTrue : ClosedCheck E
    (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.dec (S.andApp (v 0) (v 1)))
    (S.decAndApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL true) (v 2)) (S.L.introApp (v 1) (S.Bl.BL true) (v 3)))
    (S.L.introApp (S.andApp (v 0) (v 1)) (S.Bl.BL true) (S.andIntroApp (v 0) (v 1) (v 2) (v 3)))

/-! ### 1. Hole distinctness and slice-application helpers -/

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

private theorem four_holes_distinct {pp pq pa pb n next8 : U32}
    (h0 : pp.val = n.val) (h1 : pq.val = n.val + 1) (h2 : pa.val = n.val + 2)
    (h3 : pb.val = n.val + 3) (h4 : next8.val = n.val + 4) :
    ([pp, pq] : List U32).Nodup ∧
    ([pp, pq, pa] : List U32).Nodup ∧
    ([pp, pq, pb] : List U32).Nodup ∧
    ([pp, pq, pa, pb] : List U32).Nodup ∧
    (pq ≠ pp ∧ pa ≠ pp ∧ pa ≠ pq ∧ pb ≠ pp ∧ pb ≠ pq ∧ pb ≠ pa) ∧
    (∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < next8.val) := by
  have hne : ∀ x y : U32, x.val ≠ y.val → x ≠ y := fun _ _ h hEq => h (congrArg UScalar.val hEq)
  refine ⟨by simp [hne pp pq (by omega)],
    by simp [hne pp pq (by omega), hne pp pa (by omega), hne pq pa (by omega)],
    by simp [hne pp pq (by omega), hne pp pb (by omega), hne pq pb (by omega)],
    by simp [hne pp pq (by omega), hne pp pa (by omega), hne pp pb (by omega),
             hne pq pa (by omega), hne pq pb (by omega), hne pa pb (by omega)],
    ⟨hne pq pp (by omega), hne pa pp (by omega), hne pa pq (by omega),
     hne pb pp (by omega), hne pb pq (by omega), hne pb pa (by omega)⟩,
    fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                   rcases hz with rfl | rfl | rfl | rfl <;> omega⟩

private theorem v_app3_spineP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f a0 a1 a2 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : f.val < termLen v.en.t.scope)
    (ha0 : a0.val < termLen v.en.t.scope)
    (ha1 : a1.val < termLen v.en.t.scope)
    (ha2 : a2.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 3#usize ([a0, a1, a2])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 3#usize ([a0, a1, a2])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    PhysApps (fun x => termCell w.en.t.scope x.val) f ([a0, a1, a2]) i ∧
    ∀ c k, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k f →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hargs : ∀ z ∈ (Array.to_slice (Array.make 3#usize ([a0, a1, a2]))).val, z.val < termLen v.en.t.scope := by
    intro z hz
    have h1 : z = a0 ∨ z = a1 ∨ z = a2 := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl <;> assumption
  obtain ⟨hst', hx, hn, hiB, apps⟩ :=
    v_app_spine hst hf hargs (verifier_app_srcP hst.storeOK hst.levelsWF legal hcall)
  have hsc := (v_app_rawP hst hf hargs legal hcall).2.2.2.2
  exact ⟨hst', hx, hn, hiB, by simpa [Array.to_slice, Array.make] using apps, fun c k h => hsc c k (.inl h)⟩

private theorem v_app4_spineP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f a0 a1 a2 a3 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : f.val < termLen v.en.t.scope)
    (ha0 : a0.val < termLen v.en.t.scope)
    (ha1 : a1.val < termLen v.en.t.scope)
    (ha2 : a2.val < termLen v.en.t.scope)
    (ha3 : a3.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 4#usize ([a0, a1, a2, a3])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 4#usize ([a0, a1, a2, a3])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    PhysApps (fun x => termCell w.en.t.scope x.val) f ([a0, a1, a2, a3]) i ∧
    ∀ c k, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k f →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hargs : ∀ z ∈ (Array.to_slice (Array.make 4#usize ([a0, a1, a2, a3]))).val, z.val < termLen v.en.t.scope := by
    intro z hz
    have h1 : z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hst', hx, hn, hiB, apps⟩ :=
    v_app_spine hst hf hargs (verifier_app_srcP hst.storeOK hst.levelsWF legal hcall)
  have hsc := (v_app_rawP hst hf hargs legal hcall).2.2.2.2
  exact ⟨hst', hx, hn, hiB, by simpa [Array.to_slice, Array.make] using apps, fun c k h => hsc c k (.inl h)⟩

private theorem v_app4P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 a3 i : U32} {fE e0 e1 e2 e3 : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : VRead L v drop g K ps Γ f fE)
    (h0 : VRead L v drop g K ps Γ a0 e0)
    (h1 : VRead L v drop g K ps Γ a1 e1)
    (h2 : VRead L v drop g K ps Γ a2 e2)
    (h3 : VRead L v drop g K ps Γ a3 e3)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 4#usize ([a0, a1, a2, a3])))).eval
      (Twin.Body.Kernel.native.Verifier.app v f
        (Array.to_slice (Array.make 4#usize ([a0, a1, a2, a3])))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w drop g K ps Γ i (ap fE ([e0, e1, e2, e3])) :=
  v_appP hst hf
    (by simpa [Array.to_slice, Array.make] using
      List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons h3 .nil))))
    legal hcall

private theorem ctx3_bounds {v : native.Verifier} {p0 t0 p1 t1 p2 t2 : U32}
    (ht0 : t0.val < termLen v.en.t.scope)
    (ht1 : t1.val < termLen v.en.t.scope)
    (ht2 : t2.val < termLen v.en.t.scope) :
    ∀ pr ∈ (Array.to_slice (Array.make 3#usize ([(p0, t0), (p1, t1), (p2, t2)]))).val,
      pr.2.val < termLen v.en.t.scope := fun pr hpr => by
  have h1 : pr = (p0, t0) ∨ pr = (p1, t1) ∨ pr = (p2, t2) := by
    simpa [Array.to_slice, Array.make] using hpr
  rcases h1 with rfl | rfl | rfl <;> assumption

private theorem ctx4_bounds {v : native.Verifier} {p0 t0 p1 t1 p2 t2 p3 t3 : U32}
    (ht0 : t0.val < termLen v.en.t.scope)
    (ht1 : t1.val < termLen v.en.t.scope)
    (ht2 : t2.val < termLen v.en.t.scope)
    (ht3 : t3.val < termLen v.en.t.scope) :
    ∀ pr ∈ (Array.to_slice (Array.make 4#usize ([(p0, t0), (p1, t1), (p2, t2), (p3, t3)]))).val,
      pr.2.val < termLen v.en.t.scope := fun pr hpr => by
  have h1 : pr = (p0, t0) ∨ pr = (p1, t1) ∨ pr = (p2, t2) ∨ pr = (p3, t3) := by
    simpa [Array.to_slice, Array.make] using hpr
  rcases h1 with rfl | rfl | rfl | rfl <;> assumption

/-! ### 2. Branch-specific step helpers (`And.intro`, `Or.inl`, `Or.inr`) -/

private theorem connective_and_tailP
    {v20 v21 v22 v23 v24 v25 out : native.Verifier} {G20 : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E} {l : native.Logic} {connH decH : Expr L.ζ 0 0}
    {inst prop val2 pp p pq q pa a pb b pq_ty ty rp rq rt a_yes b_yes c0 first proof lhs rhs : U32}
    {o : Option InputId} {q20 q21 q22 q23 q24 q25 r20 r21 r22 r23 r24 r25 : Cursor pureSignature}
    (st20 : VState G20 Δ v20) (world20 : VWorld v20 drop g K L S.B.P (some S.Bl))
    (lm20 : LogicMatch v20 drop g K L l S.L)
    (footC0 : CFootprint (maskedNatFree v20 drop) g K c0) (keptC0 : drop c0 = false)
    (rInst : VRead L v20 drop g K ([]) .nil inst decH)
    (rProp : VRead L v20 drop g K ([]) .nil prop Model.Native.prop)
    (rTrue : VRead L v20 drop g K ([]) .nil val2 (S.Bl.lit true))
    (hcP : termCell v20.en.t.scope p.val = some (.Free pp))
    (hcQ : termCell v20.en.t.scope q.val = some (.Free pq))
    (hcA : termCell v20.en.t.scope a.val = some (.Free pa))
    (hcB : termCell v20.en.t.scope b.val = some (.Free pb))
    (nd4 : ([pp, pq, pa, pb] : List U32).Nodup)
    (lt20 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v20.next.val)
    (rPq4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      pq_ty (ap₂ (w connH) (v (k := 4) 0) (v (k := 4) 1)))
    (rTy4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      ty (S.L.dec (ap₂ (w connH) (v (k := 4) 0) (v (k := 4) 1))))
    (rRp2 : VRead L v20 drop g K ([pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
      rp (S.L.reflApp (S.Bl.BL true) (v (k := 2) 0)))
    (rRq3 : VRead L v20 drop g K ([pp, pq, pa])
      (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
      rq (S.L.reflApp (S.Bl.BL true) (v (k := 3) 1)))
    (rRt4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      rt (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v (k := 4) 0) (v (k := 4) 1))))
    (rAYes4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      a_yes (S.L.introApp (v (k := 4) 0) (S.Bl.BL true) (v (k := 4) 2)))
    (rBYes4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      b_yes (S.L.introApp (v (k := 4) 1) (S.Bl.BL true) (v (k := 4) 3)))
    (l20 : AllReplies (LegalReply pureClosures o) q20)
    (l21 : AllReplies (LegalReply pureClosures o) q21)
    (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (l24 : AllReplies (LegalReply pureClosures o) q24)
    (l25 : AllReplies (LegalReply pureClosures o) q25)
    (call21 : (Twin.Body.Kernel.native.Verifier.c v20 c0).eval
      (Twin.Body.Kernel.native.Verifier.c v20 c0).entry q20 = .ok ((first, v21), r20))
    (call22 : (Twin.Body.Kernel.native.Verifier.app v21 first
        (Array.to_slice (Array.make 4#usize ([p, q, a, b])))).eval
      (Twin.Body.Kernel.native.Verifier.app v21 first
        (Array.to_slice (Array.make 4#usize ([p, q, a, b])))).entry q21 = .ok ((proof, v22), r21))
    (call23 : (Twin.Body.Kernel.native.Verifier.typed v22
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, rq)]))) rt proof).eval
      (Twin.Body.Kernel.native.Verifier.typed v22
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, rq)]))) rt proof).entry q22 =
      .ok ((some (), v23), r22))
    (call24 : (Twin.Body.Kernel.native.Verifier.app v23 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_yes, b_yes])))).eval
      (Twin.Body.Kernel.native.Verifier.app v23 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_yes, b_yes])))).entry q23 = .ok ((lhs, v24), r23))
    (call25 : (Twin.Body.Kernel.native.Verifier.intro v24 l pq_ty val2 proof).eval
      (Twin.Body.Kernel.native.Verifier.intro v24 l pq_ty val2 proof).entry q24 = .ok ((rhs, v25), r24))
    (call26 : (Twin.Body.Kernel.native.Verifier.holds v25
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, rq)]))) ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v25
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, rq)]))) ty lhs rhs).entry q25 =
      .ok ((some (), out), r25)) :
    ∃ G' andIntroH, VState G' Δ out ∧ VExt v20 out ∧ out.next = v20.next ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop Model.Native.prop
          (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
        (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
        (ap (w andIntroH) ([v 0, v 1, v 2, v 3])) (ap (w andIntroH) ([v 0, v 1, v 2, v 3])) ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop Model.Native.prop
          (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
        (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
        (ap (w decH) ([v 0, v 1, S.L.introApp (v 0) (S.Bl.BL true) (v 2), S.L.introApp (v 1) (S.Bl.BL true) (v 3)]))
        (S.L.introApp (ap₂ (w connH) (v 0) (v 1)) (S.Bl.BL true) (ap (w andIntroH) ([v 0, v 1, v 2, v 3]))) := by
  have neQP : pq ≠ pp := fun h => by simp [h] at nd4
  have neAP : pa ≠ pp := fun h => by simp [h] at nd4
  have neAQ : pa ≠ pq := fun h => by simp [h] at nd4
  have neBP : pb ≠ pp := fun h => by simp [h] at nd4
  have neBQ : pb ≠ pq := fun h => by simp [h] at nd4
  have neBA : pb ≠ pa := fun h => by simp [h] at nd4
  let Γ4 := tele4 Model.Native.prop Model.Native.prop
    (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1))
  have mpP : placeholderMap ([pp, pq, pa, pb]) pp = some ⟨0, by simp⟩ := by simp [placeholderMap]
  have mpQ : placeholderMap ([pp, pq, pa, pb]) pq = some ⟨1, by simp⟩ := by simp [placeholderMap, neQP]
  have mpA : placeholderMap ([pp, pq, pa, pb]) pa = some ⟨2, by simp⟩ := by simp [placeholderMap, neAP, neAQ]
  have mpB : placeholderMap ([pp, pq, pa, pb]) pb = some ⟨3, by simp⟩ := by simp [placeholderMap, neBP, neBQ, neBA]
  obtain ⟨st21, e21, n21, bFirst, occFirst⟩ := v_c_rawP st20 l20 call21
  have lt21 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v21.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt20 z hz) e21.nextLe
  have rP21 : VRead L v21 drop g K ([pp, pq, pa, pb]) Γ4 p (v (k := 4) 0) :=
    readHoleAt (e21.cells _ _ hcP) ⟨nd4, lt21⟩ mpP
  have rQ21 : VRead L v21 drop g K ([pp, pq, pa, pb]) Γ4 q (v (k := 4) 1) :=
    readHoleAt (e21.cells _ _ hcQ) ⟨nd4, lt21⟩ mpQ
  have rA21 : VRead L v21 drop g K ([pp, pq, pa, pb]) Γ4 a (v (k := 4) 2) :=
    readHoleAt (e21.cells _ _ hcA) ⟨nd4, lt21⟩ mpA
  have rB21 : VRead L v21 drop g K ([pp, pq, pa, pb]) Γ4 b (v (k := 4) 3) :=
    readHoleAt (e21.cells _ _ hcB) ⟨nd4, lt21⟩ mpB
  obtain ⟨st22, e22, n22, bProof, spineProof, occProof⟩ := v_app4_spineP st21 bFirst
    (rP21.lt st21) (rQ21.lt st21) (rA21.lt st21) (rB21.lt st21) l21 call22
  have e20_22 := e21.trans e22
  have bProp22 := VRead.lt st22 (rProp.mono e20_22)
  have ctx22 := ctx4_bounds (p0 := pp) (p1 := pq) (p2 := pa) (p3 := pb)
    bProp22 bProp22 (VRead.lt st22 (rRp2.mono e20_22)) (VRead.lt st22 (rRq3.mono e20_22))
  obtain ⟨andIntroH, hAndIntroH⟩ := typed_const_arityP st22 (st20.vworld_mono world20 e20_22)
    (cfootprint_of_vext footC0 e20_22) keptC0 (VRead.lt st22 (rRt4.mono e20_22)) bProof ctx22
    (.inr (.inl (occProof c0 0 occFirst))) l22 call23
  obtain ⟨_, _, _, rFirst⟩ := v_cP (ps := []) (Γ := .nil) st20 ⟨by simp, by simp⟩ footC0 keptC0 hAndIntroH l20 call21
  change VRead L v21 drop g K ([]) .nil first andIntroH at rFirst
  have lt22 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v22.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt21 z hz) e22.nextLe
  have rProof22 : VRead L v22 drop g K ([pp, pq, pa, pb]) Γ4 proof
      (ap (w andIntroH) ([v (k := 4) 0, v (k := 4) 1, v (k := 4) 2, v (k := 4) 3])) :=
    VReading.of_apps spineProof
      ((rFirst.mono e22).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt22)
      (.cons (rP21.mono e22) (.cons (rQ21.mono e22) (.cons (rA21.mono e22) (.cons (rB21.mono e22) .nil))))
  have tele22 : VTeles L v22 drop g K ([(pp, prop), (pq, prop), (pa, rp), (pb, rq)]) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (lt22 pp (by simp)) (rProp.mono e20_22))
      (by simp [neQP]) (lt22 pq (by simp))
        ((rProp.mono e20_22).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _)
          (by simpa using lt22 pp (by simp))))
      (by simp [neAP, neAQ]) (lt22 pa (by simp)) (rRp2.mono e20_22))
      (by simp [neBP, neBQ, neBA]) (lt22 pb (by simp)) (rRq3.mono e20_22)
  obtain ⟨G23, st23, e23, n23, hAndIntroTy⟩ := typed_listCheck (Γ := Γ4)
    (T := S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
    st22 (st20.vworld_mono world20 e20_22) rfl rfl tele22 (rRt4.mono e20_22) rProof22 l22 call23 rfl
  have e20_23 := e20_22.trans e23
  have lt23 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v23.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt22 z hz) e23.nextLe
  obtain ⟨st24, e24, n24, rLhs⟩ := v_app4P st23
    ((rInst.mono e20_23).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt23)
    (rP21.mono (e22.trans e23)) (rQ21.mono (e22.trans e23))
    (rAYes4.mono e20_23) (rBYes4.mono e20_23) l23 call24
  have e20_24 := e20_23.trans e24
  have lt24 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v24.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt23 z hz) e24.nextLe
  obtain ⟨st25, e25, n25, rRhs⟩ := v_introP st24 (lm20.of_vext e20_24) (rPq4.mono e20_24)
    (by simpa [Bools.BL, Model.Native.w] using (rTrue.mono e20_24).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt24)
    (rProof22.mono (e23.trans e24)) l24 call25
  have e20_25 := e20_24.trans e25
  obtain ⟨G26, st26, e26, n26, hDecAndTrue⟩ := holds_listCheck (Γ := Γ4)
    (T := S.L.dec (ap₂ (w connH) (v 0) (v 1)))
    st25 (st20.vworld_mono world20 e20_25) rfl rfl (tele22.mono ((e23.trans e24).trans e25))
    (rTy4.mono e20_25) (rLhs.mono e25) rRhs l25 call26 rfl
  exact ⟨G26, andIntroH, st26, e20_25.trans e26, by rw [n26, n25, n24, n23, n22, n21],
    hAndIntroTy, hDecAndTrue⟩

private theorem connective_or_inl_stepP
    {v20 v21 v22 v23 v24 v25 v26 : native.Verifier} {G20 : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E} {l : native.Logic} {connH decH : Expr L.ζ 0 0}
    {inst prop val2 pp p pq q pa a pb b pq_ty dq ty rp rt a_yes c0 first proof lhs rhs : U32}
    {o : Option InputId} {q20 q21 q22 q23 q24 q25 r20 r21 r22 r23 r24 r25 : Cursor pureSignature}
    (st20 : VState G20 Δ v20) (world20 : VWorld v20 drop g K L S.B.P (some S.Bl))
    (lm20 : LogicMatch v20 drop g K L l S.L)
    (footC0 : CFootprint (maskedNatFree v20 drop) g K c0) (keptC0 : drop c0 = false)
    (rInst : VRead L v20 drop g K ([]) .nil inst decH)
    (rProp : VRead L v20 drop g K ([]) .nil prop Model.Native.prop)
    (rTrue : VRead L v20 drop g K ([]) .nil val2 (S.Bl.lit true))
    (hcP : termCell v20.en.t.scope p.val = some (.Free pp))
    (hcQ : termCell v20.en.t.scope q.val = some (.Free pq))
    (hcA : termCell v20.en.t.scope a.val = some (.Free pa))
    (hcB : termCell v20.en.t.scope b.val = some (.Free pb))
    (nd3a : ([pp, pq, pa] : List U32).Nodup)
    (nd4 : ([pp, pq, pa, pb] : List U32).Nodup)
    (lt20 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v20.next.val)
    (rPq4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
      pq_ty (ap₂ (w connH) (v (k := 4) 0) (v (k := 4) 1)))
    (rDq3 : VRead L v20 drop g K ([pp, pq, pa])
      (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
      dq (S.L.dec (v (k := 3) 1)))
    (rTy4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
      ty (S.L.dec (ap₂ (w connH) (v (k := 4) 0) (v (k := 4) 1))))
    (rRp2 : VRead L v20 drop g K ([pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
      rp (S.L.reflApp (S.Bl.BL true) (v (k := 2) 0)))
    (rRt3 : VRead L v20 drop g K ([pp, pq, pa])
      (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
      rt (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v (k := 3) 0) (v (k := 3) 1))))
    (rAYes4 : VRead L v20 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
      a_yes (S.L.introApp (v (k := 4) 0) (S.Bl.BL true) (v (k := 4) 2)))
    (l20 : AllReplies (LegalReply pureClosures o) q20)
    (l21 : AllReplies (LegalReply pureClosures o) q21)
    (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (l24 : AllReplies (LegalReply pureClosures o) q24)
    (l25 : AllReplies (LegalReply pureClosures o) q25)
    (call21 : (Twin.Body.Kernel.native.Verifier.c v20 c0).eval
      (Twin.Body.Kernel.native.Verifier.c v20 c0).entry q20 = .ok ((first, v21), r20))
    (call22 : (Twin.Body.Kernel.native.Verifier.app v21 first
        (Array.to_slice (Array.make 3#usize ([p, q, a])))).eval
      (Twin.Body.Kernel.native.Verifier.app v21 first
        (Array.to_slice (Array.make 3#usize ([p, q, a])))).entry q21 = .ok ((proof, v22), r21))
    (call23 : (Twin.Body.Kernel.native.Verifier.typed v22
        (Array.to_slice (Array.make 3#usize ([(pp, prop), (pq, prop), (pa, rp)]))) rt proof).eval
      (Twin.Body.Kernel.native.Verifier.typed v22
        (Array.to_slice (Array.make 3#usize ([(pp, prop), (pq, prop), (pa, rp)]))) rt proof).entry q22 =
      .ok ((some (), v23), r22))
    (call24 : (Twin.Body.Kernel.native.Verifier.app v23 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_yes, b])))).eval
      (Twin.Body.Kernel.native.Verifier.app v23 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_yes, b])))).entry q23 = .ok ((lhs, v24), r23))
    (call25 : (Twin.Body.Kernel.native.Verifier.intro v24 l pq_ty val2 proof).eval
      (Twin.Body.Kernel.native.Verifier.intro v24 l pq_ty val2 proof).entry q24 = .ok ((rhs, v25), r24))
    (call26 : (Twin.Body.Kernel.native.Verifier.holds v25
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, dq)]))) ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v25
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, rp), (pb, dq)]))) ty lhs rhs).entry q25 =
      .ok ((some (), v26), r25)) :
    ∃ G26 inlH, VState G26 Δ v26 ∧ VExt v20 v26 ∧ v26.next = v20.next ∧
      ClosedCheck L.E (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
        (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
        (ap (w inlH) ([v 0, v 1, v 2])) (ap (w inlH) ([v 0, v 1, v 2])) ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
        (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
        (ap (w decH) ([v 0, v 1, S.L.introApp (v 0) (S.Bl.BL true) (v 2), v 3]))
        (S.L.introApp (ap₂ (w connH) (v 0) (v 1)) (S.Bl.BL true) (ap (w inlH) ([v 0, v 1, v 2]))) := by
  have neQP : pq ≠ pp := fun h => by simp [h] at nd4
  have neAP : pa ≠ pp := fun h => by simp [h] at nd4
  have neAQ : pa ≠ pq := fun h => by simp [h] at nd4
  have neBP : pb ≠ pp := fun h => by simp [h] at nd4
  have neBQ : pb ≠ pq := fun h => by simp [h] at nd4
  have neBA : pb ≠ pa := fun h => by simp [h] at nd4
  let Γ3 := tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0))
  let Γ4 := tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1))
  obtain ⟨st21, e21, n21, bFirst, occFirst⟩ := v_c_rawP st20 l20 call21
  have lt21 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v21.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt20 z hz) e21.nextLe
  have lt3_21 : ∀ z ∈ ([pp, pq, pa] : List U32), z.val < v21.next.val :=
    fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact lt21 _ (by simp)
  have rP3_21 : VRead L v21 drop g K ([pp, pq, pa]) Γ3 p (v (k := 3) 0) :=
    readHoleAt (e21.cells _ _ hcP) ⟨nd3a, lt3_21⟩ (by simp [placeholderMap])
  have rQ3_21 : VRead L v21 drop g K ([pp, pq, pa]) Γ3 q (v (k := 3) 1) :=
    readHoleAt (e21.cells _ _ hcQ) ⟨nd3a, lt3_21⟩ (by simp [placeholderMap, neQP])
  have rA3_21 : VRead L v21 drop g K ([pp, pq, pa]) Γ3 a (v (k := 3) 2) :=
    readHoleAt (e21.cells _ _ hcA) ⟨nd3a, lt3_21⟩ (by simp [placeholderMap, neAP, neAQ])
  obtain ⟨st22, e22, n22, bProof, spineProof, occProof⟩ := v_app3_spineP st21 bFirst
    (rP3_21.lt st21) (rQ3_21.lt st21) (rA3_21.lt st21) l21 call22
  have e20_22 := e21.trans e22
  have bProp22 := VRead.lt st22 (rProp.mono e20_22)
  have ctx22 := ctx3_bounds (p0 := pp) (p1 := pq) (p2 := pa)
    bProp22 bProp22 (VRead.lt st22 (rRp2.mono e20_22))
  obtain ⟨inlH, hInlH⟩ := typed_const_arityP st22 (st20.vworld_mono world20 e20_22)
    (cfootprint_of_vext footC0 e20_22) keptC0 (VRead.lt st22 (rRt3.mono e20_22)) bProof ctx22
    (.inr (.inl (occProof c0 0 occFirst))) l22 call23
  obtain ⟨_, _, _, rFirst⟩ := v_cP (ps := []) (Γ := .nil) st20 ⟨by simp, by simp⟩ footC0 keptC0 hInlH l20 call21
  change VRead L v21 drop g K ([]) .nil first inlH at rFirst
  have lt22 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v22.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt21 z hz) e22.nextLe
  have lt3_22 : ∀ z ∈ ([pp, pq, pa] : List U32), z.val < v22.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt3_21 z hz) e22.nextLe
  have rProof3 : VRead L v22 drop g K ([pp, pq, pa]) Γ3 proof
      (ap (w inlH) ([v (k := 3) 0, v (k := 3) 1, v (k := 3) 2])) :=
    VReading.of_apps spineProof
      ((rFirst.mono e22).wkClosed (ps := [pp, pq, pa]) Γ3 nd3a lt3_22)
      (.cons (rP3_21.mono e22) (.cons (rQ3_21.mono e22) (.cons (rA3_21.mono e22) .nil)))
  have tele3_22 : VTeles L v22 drop g K ([(pp, prop), (pq, prop), (pa, rp)]) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (lt22 pp (by simp)) (rProp.mono e20_22))
      (by simp [neQP]) (lt22 pq (by simp))
        ((rProp.mono e20_22).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _)
          (by simpa using lt22 pp (by simp))))
      (by simp [neAP, neAQ]) (lt22 pa (by simp)) (rRp2.mono e20_22)
  obtain ⟨G23, st23, e23, n23, hOrInlTy⟩ := typed_listCheck (Γ := Γ3)
    (T := S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
    st22 (st20.vworld_mono world20 e20_22) rfl rfl tele3_22 (rRt3.mono e20_22) rProof3 l22 call23 rfl
  have e20_23 := e20_22.trans e23
  have lt23 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v23.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt22 z hz) e23.nextLe
  have rP4_23 : VRead L v23 drop g K ([pp, pq, pa, pb]) Γ4 p (v (k := 4) 0) :=
    readHoleAt (e20_23.cells _ _ hcP) ⟨nd4, lt23⟩ (by simp [placeholderMap])
  have rQ4_23 : VRead L v23 drop g K ([pp, pq, pa, pb]) Γ4 q (v (k := 4) 1) :=
    readHoleAt (e20_23.cells _ _ hcQ) ⟨nd4, lt23⟩ (by simp [placeholderMap, neQP])
  have rB4_23 : VRead L v23 drop g K ([pp, pq, pa, pb]) Γ4 b (v (k := 4) 3) :=
    readHoleAt (e20_23.cells _ _ hcB) ⟨nd4, lt23⟩ (by simp [placeholderMap, neBP, neBQ, neBA])
  obtain ⟨st24, e24, n24, rLhs⟩ := v_app4P st23
    ((rInst.mono e20_23).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt23)
    rP4_23 rQ4_23 (rAYes4.mono e20_23) rB4_23 l23 call24
  have e20_24 := e20_23.trans e24
  have lt24 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v24.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt23 z hz) e24.nextLe
  have rA4_24 : VRead L v24 drop g K ([pp, pq, pa, pb]) Γ4 a (v (k := 4) 2) :=
    readHoleAt (e20_24.cells _ _ hcA) ⟨nd4, lt24⟩ (by simp [placeholderMap, neAP, neAQ])
  have rProof4 : VRead L v24 drop g K ([pp, pq, pa, pb]) Γ4 proof
      (ap (w inlH) ([v (k := 4) 0, v (k := 4) 1, v (k := 4) 2])) :=
    VReading.of_apps (verifier_apps_mono (e23.trans e24).cells spineProof)
      ((rFirst.mono ((e22.trans e23).trans e24)).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt24)
      (.cons (rP4_23.mono e24) (.cons (rQ4_23.mono e24) (.cons rA4_24 .nil)))
  obtain ⟨st25, e25, n25, rRhs⟩ := v_introP st24 (lm20.of_vext e20_24) (rPq4.mono e20_24)
    (by simpa [Bools.BL, Model.Native.w] using (rTrue.mono e20_24).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt24)
    rProof4 l24 call25
  have e20_25 := e20_24.trans e25
  have tele4_25 : VTeles L v25 drop g K ([(pp, prop), (pq, prop), (pa, rp), (pb, dq)]) Γ4 :=
    VTeles.snoc (tele3_22.mono ((e23.trans e24).trans e25))
      (by simp [neBP, neBQ, neBA]) (Nat.lt_of_lt_of_le (lt24 pb (by simp)) e25.nextLe)
      (rDq3.mono e20_25)
  obtain ⟨G26, st26, e26, n26, hDecOrTrueL⟩ := holds_listCheck (Γ := Γ4)
    (T := S.L.dec (ap₂ (w connH) (v 0) (v 1)))
    st25 (st20.vworld_mono world20 e20_25) rfl rfl tele4_25
    (rTy4.mono e20_25) (rLhs.mono e25) rRhs l25 call26 rfl
  exact ⟨G26, inlH, st26, e20_25.trans e26, by rw [n26, n25, n24, n23, n22, n21],
    hOrInlTy, hDecOrTrueL⟩

private theorem connective_or_inr_stepP
    {v26 v27 v28 v29 v30 v31 v32 v33 out : native.Verifier} {G26 : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E} {l : native.Logic} {connH decH : Expr L.ζ 0 0}
    {inst prop val2 val3 pp p pq q pa a pb b pq_ty ty rq rt b_yes c1 second proof1 np a_no lhs1 rhs1 : U32}
    {o : Option InputId}
    {q26 q27 q28 q29 q30 q31 q32 q33 r26 r27 r28 r29 r30 r31 r32 r33 : Cursor pureSignature}
    (st26 : VState G26 Δ v26) (world26 : VWorld v26 drop g K L S.B.P (some S.Bl))
    (lm26 : LogicMatch v26 drop g K L l S.L)
    (footC1 : CFootprint (maskedNatFree v26 drop) g K c1) (keptC1 : drop c1 = false)
    (rInst : VRead L v26 drop g K ([]) .nil inst decH)
    (rProp : VRead L v26 drop g K ([]) .nil prop Model.Native.prop)
    (rTrue : VRead L v26 drop g K ([]) .nil val2 (S.Bl.lit true))
    (rFalse : VRead L v26 drop g K ([]) .nil val3 (S.Bl.lit false))
    (hcP : termCell v26.en.t.scope p.val = some (.Free pp))
    (hcQ : termCell v26.en.t.scope q.val = some (.Free pq))
    (hcA : termCell v26.en.t.scope a.val = some (.Free pa))
    (hcB : termCell v26.en.t.scope b.val = some (.Free pb))
    (nd2 : ([pp, pq] : List U32).Nodup)
    (nd3b : ([pp, pq, pb] : List U32).Nodup)
    (nd4 : ([pp, pq, pa, pb] : List U32).Nodup)
    (lt26 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v26.next.val)
    (rPq4 : VRead L v26 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))) (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
      pq_ty (ap₂ (w connH) (v (k := 4) 0 (by decide)) (v (k := 4) 1 (by decide))))
    (rTy4 : VRead L v26 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))) (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
      ty (S.L.dec (ap₂ (w connH) (v (k := 4) 0 (by decide)) (v (k := 4) 1 (by decide)))))
    (rRq2 : VRead L v26 drop g K ([pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
      rq (S.L.reflApp (S.Bl.BL true) (v (k := 2) 1 (by decide))))
    (rRq3 : VRead L v26 drop g K ([pp, pq, pa])
      (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))))
      rq (S.L.reflApp (S.Bl.BL true) (v (k := 3) 1 (by decide))))
    (rRt3b : VRead L v26 drop g K ([pp, pq, pb])
      (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
      rt (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v (k := 3) 0 (by decide)) (v (k := 3) 1 (by decide)))))
    (rBYes4 : VRead L v26 drop g K ([pp, pq, pa, pb])
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))) (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
      b_yes (S.L.introApp (v (k := 4) 1 (by decide)) (S.Bl.BL true) (v (k := 4) 3 (by decide))))
    (l26 : AllReplies (LegalReply pureClosures o) q26)
    (l27 : AllReplies (LegalReply pureClosures o) q27)
    (l28 : AllReplies (LegalReply pureClosures o) q28)
    (l29 : AllReplies (LegalReply pureClosures o) q29)
    (l30 : AllReplies (LegalReply pureClosures o) q30)
    (l31 : AllReplies (LegalReply pureClosures o) q31)
    (l32 : AllReplies (LegalReply pureClosures o) q32)
    (l33 : AllReplies (LegalReply pureClosures o) q33)
    (call27 : (Twin.Body.Kernel.native.Verifier.c v26 c1).eval
      (Twin.Body.Kernel.native.Verifier.c v26 c1).entry q26 = .ok ((second, v27), r26))
    (call28 : (Twin.Body.Kernel.native.Verifier.app v27 second
        (Array.to_slice (Array.make 3#usize ([p, q, b])))).eval
      (Twin.Body.Kernel.native.Verifier.app v27 second
        (Array.to_slice (Array.make 3#usize ([p, q, b])))).entry q27 = .ok ((proof1, v28), r27))
    (call29 : (Twin.Body.Kernel.native.Verifier.typed v28
        (Array.to_slice (Array.make 3#usize ([(pp, prop), (pq, prop), (pb, rq)]))) rt proof1).eval
      (Twin.Body.Kernel.native.Verifier.typed v28
        (Array.to_slice (Array.make 3#usize ([(pp, prop), (pq, prop), (pb, rq)]))) rt proof1).entry q28 =
      .ok ((some (), v29), r28))
    (call30 : (Twin.Body.Kernel.native.Verifier.reflects v29 l val3 p).eval
      (Twin.Body.Kernel.native.Verifier.reflects v29 l val3 p).entry q29 = .ok ((np, v30), r29))
    (call31 : (Twin.Body.Kernel.native.Verifier.intro v30 l p val3 a).eval
      (Twin.Body.Kernel.native.Verifier.intro v30 l p val3 a).entry q30 = .ok ((a_no, v31), r30))
    (call32 : (Twin.Body.Kernel.native.Verifier.app v31 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_no, b_yes])))).eval
      (Twin.Body.Kernel.native.Verifier.app v31 inst
        (Array.to_slice (Array.make 4#usize ([p, q, a_no, b_yes])))).entry q31 = .ok ((lhs1, v32), r31))
    (call33 : (Twin.Body.Kernel.native.Verifier.intro v32 l pq_ty val2 proof1).eval
      (Twin.Body.Kernel.native.Verifier.intro v32 l pq_ty val2 proof1).entry q32 = .ok ((rhs1, v33), r32))
    (call34 : (Twin.Body.Kernel.native.Verifier.holds v33
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, np), (pb, rq)]))) ty lhs1 rhs1).eval
      (Twin.Body.Kernel.native.Verifier.holds v33
        (Array.to_slice (Array.make 4#usize ([(pp, prop), (pq, prop), (pa, np), (pb, rq)]))) ty lhs1 rhs1).entry q33 =
      .ok ((some (), out), r33)) :
    ∃ G' inrH, VState G' Δ out ∧ VExt v26 out ∧ out.next = v26.next ∧
      ClosedCheck L.E (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
        (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0 (by decide)) (v 1 (by decide))))
        (ap (w inrH) ([v 0 (by decide), v 1 (by decide), v 2 (by decide)])) (ap (w inrH) ([v 0 (by decide), v 1 (by decide), v 2 (by decide)])) ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop Model.Native.prop
          (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))) (S.L.reflApp (S.Bl.BL true) (v 1 (by decide))))
        (S.L.dec (ap₂ (w connH) (v 0 (by decide)) (v 1 (by decide))))
        (ap (w decH) ([v 0 (by decide), v 1 (by decide), S.L.introApp (v 0 (by decide)) (S.Bl.BL false) (v 2 (by decide)), S.L.introApp (v 1 (by decide)) (S.Bl.BL true) (v 3 (by decide))]))
        (S.L.introApp (ap₂ (w connH) (v 0 (by decide)) (v 1 (by decide))) (S.Bl.BL true) (ap (w inrH) ([v 0 (by decide), v 1 (by decide), v 3 (by decide)]))) := by
  have neQP : pq ≠ pp := fun h => by simp [h] at nd4
  have neAP : pa ≠ pp := fun h => by simp [h] at nd4
  have neAQ : pa ≠ pq := fun h => by simp [h] at nd4
  have neBP : pb ≠ pp := fun h => by simp [h] at nd4
  have neBQ : pb ≠ pq := fun h => by simp [h] at nd4
  have neBA : pb ≠ pa := fun h => by simp [h] at nd4
  let Γ3b := tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 1 (by decide)))
  let Γ4 := tele4 Model.Native.prop Model.Native.prop
    (S.L.reflApp (S.Bl.BL false) (v 0 (by decide))) (S.L.reflApp (S.Bl.BL true) (v 1 (by decide)))
  obtain ⟨st27, e27, n27, bSecond, occSecond⟩ := v_c_rawP st26 l26 call27
  have lt27 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v27.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt26 z hz) e27.nextLe
  have lt3b_27 : ∀ z ∈ ([pp, pq, pb] : List U32), z.val < v27.next.val :=
    fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact lt27 _ (by simp)
  have rP3_27 : VRead L v27 drop g K ([pp, pq, pb]) Γ3b p (v (k := 3) 0 (by decide)) :=
    readHoleAt (e27.cells _ _ hcP) ⟨nd3b, lt3b_27⟩ (by simp [placeholderMap])
  have rQ3_27 : VRead L v27 drop g K ([pp, pq, pb]) Γ3b q (v (k := 3) 1 (by decide)) :=
    readHoleAt (e27.cells _ _ hcQ) ⟨nd3b, lt3b_27⟩ (by simp [placeholderMap, neQP])
  have rB3_27 : VRead L v27 drop g K ([pp, pq, pb]) Γ3b b (v (k := 3) 2 (by decide)) :=
    readHoleAt (e27.cells _ _ hcB) ⟨nd3b, lt3b_27⟩ (by simp [placeholderMap, neBP, neBQ])
  obtain ⟨st28, e28, n28, bProof1, spineProof1, occProof1⟩ := v_app3_spineP st27 bSecond
    (rP3_27.lt st27) (rQ3_27.lt st27) (rB3_27.lt st27) l27 call28
  have e26_28 := e27.trans e28
  have bProp28 := VRead.lt st28 (rProp.mono e26_28)
  have ctx28 := ctx3_bounds (p0 := pp) (p1 := pq) (p2 := pb)
    bProp28 bProp28 (VRead.lt st28 (rRq2.mono e26_28))
  obtain ⟨inrH, hInrH⟩ := typed_const_arityP st28 (st26.vworld_mono world26 e26_28)
    (cfootprint_of_vext footC1 e26_28) keptC1 (VRead.lt st28 (rRt3b.mono e26_28)) bProof1 ctx28
    (.inr (.inl (occProof1 c1 0 occSecond))) l28 call29
  obtain ⟨_, _, _, rSecond⟩ := v_cP (ps := []) (Γ := .nil) st26 ⟨by simp, by simp⟩ footC1 keptC1 hInrH l26 call27
  change VRead L v27 drop g K ([]) .nil second inrH at rSecond
  have lt28 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v28.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt27 z hz) e28.nextLe
  have lt3b_28 : ∀ z ∈ ([pp, pq, pb] : List U32), z.val < v28.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt3b_27 z hz) e28.nextLe
  have rProof1_3 : VRead L v28 drop g K ([pp, pq, pb]) Γ3b proof1
      (ap (w inrH) ([v (k := 3) 0 (by decide), v (k := 3) 1 (by decide), v (k := 3) 2 (by decide)])) :=
    VReading.of_apps spineProof1
      ((rSecond.mono e28).wkClosed (ps := [pp, pq, pb]) Γ3b nd3b lt3b_28)
      (.cons (rP3_27.mono e28) (.cons (rQ3_27.mono e28) (.cons (rB3_27.mono e28) .nil)))
  have tele2_28 : VTeles L v28 drop g K ([(pp, prop), (pq, prop)]) (tele2 Model.Native.prop Model.Native.prop) :=
    VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) (lt28 pp (by simp)) (rProp.mono e26_28))
      (by simp [neQP]) (lt28 pq (by simp))
        ((rProp.mono e26_28).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _)
          (by simpa using lt28 pp (by simp)))
  have tele3b_28 : VTeles L v28 drop g K ([(pp, prop), (pq, prop), (pb, rq)]) Γ3b :=
    VTeles.snoc tele2_28 (by simp [neBP, neBQ]) (lt28 pb (by simp)) (rRq2.mono e26_28)
  obtain ⟨G29, st29, e29, n29, hOrInrTy⟩ := typed_listCheck (Γ := Γ3b)
    (T := S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0 (by decide)) (v 1 (by decide))))
    st28 (st26.vworld_mono world26 e26_28) rfl rfl tele3b_28 (rRt3b.mono e26_28) rProof1_3 l28 call29 rfl
  have e26_29 := e26_28.trans e29
  have lt29 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v29.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt28 z hz) e29.nextLe
  have lt2_29 : ∀ z ∈ ([pp, pq] : List U32), z.val < v29.next.val :=
    fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact lt29 _ (by simp)
  have rP2_29 : VRead L v29 drop g K ([pp, pq]) (tele2 Model.Native.prop Model.Native.prop) p (v (k := 2) 0 (by decide)) :=
    readHoleAt (e26_29.cells _ _ hcP) ⟨nd2, lt2_29⟩ (by simp [placeholderMap])
  obtain ⟨st30, e30, n30, rNp2⟩ := v_reflectsP st29 (lm26.of_vext e26_29)
    (by simpa [Bools.BL, Model.Native.w] using
      (rFalse.mono e26_29).wkClosed (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop) nd2 lt2_29)
    rP2_29 l29 call30
  have e26_30 := e26_29.trans e30
  have lt30 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v30.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt29 z hz) e30.nextLe
  have rP4_30 : VRead L v30 drop g K ([pp, pq, pa, pb]) Γ4 p (v (k := 4) 0 (by decide)) :=
    readHoleAt (e26_30.cells _ _ hcP) ⟨nd4, lt30⟩ (by simp [placeholderMap])
  have rA4_30 : VRead L v30 drop g K ([pp, pq, pa, pb]) Γ4 a (v (k := 4) 2 (by decide)) :=
    readHoleAt (e26_30.cells _ _ hcA) ⟨nd4, lt30⟩ (by simp [placeholderMap, neAP, neAQ])
  obtain ⟨st31, e31, n31, rANo4⟩ := v_introP st30 (lm26.of_vext e26_30) rP4_30
    (by simpa [Bools.BL, Model.Native.w] using (rFalse.mono e26_30).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt30)
    rA4_30 l30 call31
  have e26_31 := e26_30.trans e31
  have lt31 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v31.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt30 z hz) e31.nextLe
  have rQ4_31 : VRead L v31 drop g K ([pp, pq, pa, pb]) Γ4 q (v (k := 4) 1 (by decide)) :=
    readHoleAt (e26_31.cells _ _ hcQ) ⟨nd4, lt31⟩ (by simp [placeholderMap, neQP])
  obtain ⟨st32, e32, n32, rLhs1⟩ := v_app4P st31
    ((rInst.mono e26_31).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt31)
    (rP4_30.mono e31) rQ4_31 rANo4 (rBYes4.mono e26_31) l31 call32
  have e26_32 := e26_31.trans e32
  have lt32 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v32.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt31 z hz) e32.nextLe
  have rB4_32 : VRead L v32 drop g K ([pp, pq, pa, pb]) Γ4 b (v (k := 4) 3 (by decide)) :=
    readHoleAt (e26_32.cells _ _ hcB) ⟨nd4, lt32⟩ (by simp [placeholderMap, neBP, neBQ, neBA])
  have rProof1_4 : VRead L v32 drop g K ([pp, pq, pa, pb]) Γ4 proof1
      (ap (w inrH) ([v (k := 4) 0 (by decide), v (k := 4) 1 (by decide), v (k := 4) 3 (by decide)])) :=
    VReading.of_apps (verifier_apps_mono (((e29.trans e30).trans e31).trans e32).cells spineProof1)
      ((rSecond.mono ((((e28.trans e29).trans e30).trans e31).trans e32)).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt32)
      (.cons (rP4_30.mono (e31.trans e32)) (.cons (rQ4_31.mono e32) (.cons rB4_32 .nil)))
  obtain ⟨st33, e33, n33, rRhs1⟩ := v_introP st32 (lm26.of_vext e26_32) (rPq4.mono e26_32)
    (by simpa [Bools.BL, Model.Native.w] using (rTrue.mono e26_32).wkClosed (ps := [pp, pq, pa, pb]) Γ4 nd4 lt32)
    rProof1_4 l32 call33
  have e26_33 := e26_32.trans e33
  have lt33 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v33.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt32 z hz) e33.nextLe
  have tele4_33 : VTeles L v33 drop g K ([(pp, prop), (pq, prop), (pa, np), (pb, rq)]) Γ4 :=
    VTeles.snoc (VTeles.snoc (tele2_28.mono ((((e29.trans e30).trans e31).trans e32).trans e33))
      (by simp [neAP, neAQ]) (lt33 pa (by simp)) (rNp2.mono ((e31.trans e32).trans e33)))
      (by simp [neBP, neBQ, neBA]) (lt33 pb (by simp)) (rRq3.mono e26_33)
  obtain ⟨G34, st34, e34, n34, hDecOrFalseTrue⟩ := holds_listCheck (Γ := Γ4)
    (T := S.L.dec (ap₂ (w connH) (v 0 (by decide)) (v 1 (by decide))))
    st33 (st26.vworld_mono world26 e26_33) rfl rfl tele4_33
    (rTy4.mono e26_33) (rLhs1.mono e33) rRhs1 l33 call34 rfl
  exact ⟨G34, inrH, st34, e26_33.trans e34, by rw [n34, n33, n32, n31, n30, n29, n28, n27],
    hOrInrTy, hDecOrFalseTrue⟩

/-! ### 3. Unified `connective_schemas` interpretation and public theorems -/

private def AndTailChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) (connH decH : Expr ζ 0 0) : Prop :=
  ∃ andIntroH : Expr ζ 0 0,
    ClosedCheck E
      (tele4 Model.Native.prop Model.Native.prop
        (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
      (ap (w andIntroH) ([v 0, v 1, v 2, v 3])) (ap (w andIntroH) ([v 0, v 1, v 2, v 3])) ∧
    ClosedCheck E
      (tele4 Model.Native.prop Model.Native.prop
        (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
      (ap (w decH) ([v 0, v 1, S.L.introApp (v 0) (S.Bl.BL true) (v 2), S.L.introApp (v 1) (S.Bl.BL true) (v 3)]))
      (S.L.introApp (ap₂ (w connH) (v 0) (v 1)) (S.Bl.BL true) (ap (w andIntroH) ([v 0, v 1, v 2, v 3])))

private def OrTailChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) (connH decH : Expr ζ 0 0) : Prop :=
  ∃ inlH inrH : Expr ζ 0 0,
    ClosedCheck E (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
      (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
      (ap (w inlH) ([v 0, v 1, v 2])) (ap (w inlH) ([v 0, v 1, v 2])) ∧
    ClosedCheck E (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 1)))
      (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (v 0) (v 1)))
      (ap (w inrH) ([v 0, v 1, v 2])) (ap (w inrH) ([v 0, v 1, v 2])) ∧
    ClosedCheck E
      (tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
      (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
      (ap (w decH) ([v 0, v 1, S.L.introApp (v 0) (S.Bl.BL true) (v 2), v 3]))
      (S.L.introApp (ap₂ (w connH) (v 0) (v 1)) (S.Bl.BL true) (ap (w inlH) ([v 0, v 1, v 2]))) ∧
    ClosedCheck E
      (tele4 Model.Native.prop Model.Native.prop
        (S.L.reflApp (S.Bl.BL false) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
      (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
      (ap (w decH) ([v 0, v 1, S.L.introApp (v 0) (S.Bl.BL false) (v 2), S.L.introApp (v 1) (S.Bl.BL true) (v 3)]))
      (S.L.introApp (ap₂ (w connH) (v 0) (v 1)) (S.Bl.BL true) (ap (w inrH) ([v 0, v 1, v 3])))

start_proof connective_schemas_soundP_parts
    {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {ev : env.Environment} {l : native.Logic} {c : native.Closure}
    {n m : U32} {connH decH : Expr L.ζ 0 0} {conj : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (st0 : VState G Δ start)
    (world : VWorld start drop g K L S.B.P (some S.Bl))
    (_envEq : start.en.env = ev)
    (closure : ClosureInFootprint start drop g K c)
    (_lm : LogicMatch start drop g K L l S.L)
    (getConn : c.get (if conj then toStr "And" else toStr "Or") = .ok (some n))
    (_connHead : DenotesHead L n 0 connH)
    (getDec : c.get (if conj then toStr "instDecidableAnd" else toStr "instDecidableOr") = .ok (some m))
    (decHead : DenotesHead L m 0 decH)
    (bound : start.next.val + 4 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c conj).eval
      (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c conj).entry q =
      .ok ((some (), out), rest)) :
    ∃ G', VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 4 ∧
      ClosedCheck L.E (tele2 Model.Native.prop Model.Native.prop) Model.Native.prop
        (ap₂ (w connH) (v 0) (v 1)) (ap₂ (w connH) (v 0) (v 1)) ∧
      ClosedCheck L.E
        (tele4 Model.Native.prop Model.Native.prop (S.L.dec (v 0)) (S.L.dec (v 1)))
        (S.L.dec (ap₂ (w connH) (v 0) (v 1)))
        (ap (w decH) ([v 0, v 1, v 2, v 3])) (ap (w decH) ([v 0, v 1, v 2, v 3])) ∧
      (if conj then AndTailChecks S connH decH else OrTailChecks S connH decH) := by
  rw [Twin.Body.Kernel.native.literals.Verifier.connective_schemas.eq_body] at run
  -- Phase 1: lookup heads, build inst/prop/true/false and 4 holes
  obtain ⟨sConn, keyConn, run1⟩ := body_bind_lift_ok run; clear run
  have keyConnEq : (if conj then toStr "And" else toStr "Or") = sConn := by
    cases conj <;> exact Result.ok_injective keyConn
  cases keyConnEq; clear keyConn
  obtain ⟨oConn, getConn', run2⟩ := body_bind_lift_ok run1; clear run1
  cases oConn
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run2).1)).1
  rename_i n'
  have hnEq : n' = n := Option.some.inj (Result.ok_injective (getConn'.symm.trans getConn))
  subst n'; clear getConn'
  obtain ⟨sDec, keyDec, run3⟩ := body_bind_lift_ok run2; clear run2
  have keyDecEq : (if conj then toStr "instDecidableAnd" else toStr "instDecidableOr") = sDec := by
    cases conj <;> exact Result.ok_injective keyDec
  cases keyDecEq; clear keyDec
  obtain ⟨oDec, getDec', run4⟩ := body_bind_lift_ok run3; clear run3
  cases oDec
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run4).1)).1
  rename_i m'
  have hmEq : m' = m := Option.some.inj (Result.ok_injective (getDec'.symm.trans getDec))
  subst m'; clear getDec'
  obtain ⟨_footN, _keptN⟩ := closure _ _ getConn
  obtain ⟨footM, keptM⟩ := closure _ _ getDec
  have hnil : ([] : List U32).Nodup ∧ ∀ z ∈ ([] : List U32), z.val < start.next.val :=
    ⟨List.nodup_nil, fun _ h => nomatch h⟩
  obtain ⟨⟨inst, v1⟩, _, call1, l1, run5⟩ := body_bind_legal legal run4; clear run4
  obtain ⟨st1, e1, n1, rInst1⟩ := v_cP (ps := []) (Γ := .nil) st0 hnil footM keptM decHead legal call1
  change VRead L v1 drop g K ([]) .nil inst decH at rInst1; clear call1
  obtain ⟨⟨prop, v2⟩, _, call2, l2, run6⟩ := body_bind_legal l1 run5; clear run5
  obtain ⟨st2, e2, n2, rProp2⟩ := v_propP (ps := []) (Γ := .nil) st1 (st0.vworld_mono world e1)
    ⟨List.nodup_nil, fun _ h => nomatch h⟩ l1 call2
  clear call2 l1
  have x2 := e1.trans e2
  obtain ⟨⟨o2, v3⟩, _, call3, l3, run7⟩ := body_bind_legal l2 run6; clear run6
  cases o2
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run7).1)).1
  rename_i val2
  obtain ⟨B', hBeq, st3, e3, n3, rTrue3⟩ := v_bool_litP (ps := []) (Γ := .nil) st2 (st0.vworld_mono world x2)
    ⟨List.nodup_nil, fun _ h => nomatch h⟩ l2 call3
  cases Option.some.inj hBeq; clear call3 l2
  have x3 := x2.trans e3
  obtain ⟨⟨o3, v4⟩, _, call4, l4, run8⟩ := body_bind_legal l3 run7; clear run7
  cases o3
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run8).1)).1
  rename_i val3
  obtain ⟨B'', hBeq', st4, e4, n4, rFalse4⟩ := v_bool_litP (ps := []) (Γ := .nil) st3 (st0.vworld_mono world x3)
    ⟨List.nodup_nil, fun _ h => nomatch h⟩ l3 call4
  cases Option.some.inj hBeq'; clear call4 l3
  have hn4 : v4.next.val = start.next.val := by rw [n4, n3, n2, n1]
  obtain ⟨⟨⟨pp, p⟩, v5⟩, _, call5, l5, run9⟩ := body_bind_legal l4 run8; clear run8
  obtain ⟨st5, e5, ppEq, n5, hcP5⟩ := hole_stepP st4
    (by rw [hn4]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 4) _) bound) l4 call5
  clear call5 l4
  have hn5 : v5.next.val = start.next.val + 1 := by rw [n5, hn4]
  obtain ⟨⟨⟨pq, qv⟩, v6⟩, _, call6, l6, run10⟩ := body_bind_legal l5 run9; clear run9
  obtain ⟨st6, e6, pqEq, n6, hcQ6⟩ := hole_stepP st5
    (by rw [hn5, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 4) _) bound) l5 call6
  clear call6 l5
  have hn6 : v6.next.val = start.next.val + 2 := by rw [n6, hn5]
  obtain ⟨⟨⟨pa, a⟩, v7⟩, _, call7, l7, run11⟩ := body_bind_legal l6 run10; clear run10
  obtain ⟨st7, e7, paEq, n7, hcA7⟩ := hole_stepP st6
    (by rw [hn6, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 4) _) bound) l6 call7
  clear call7 l6
  have hn7 : v7.next.val = start.next.val + 3 := by rw [n7, hn6]
  obtain ⟨⟨⟨pb, b⟩, v8⟩, _, call8, _l8, _run8⟩ := body_bind_legal l7 run11; clear run11
  obtain ⟨_st8, e8, pbEq, n8, _hcB8⟩ := hole_stepP st7
    (by rw [hn7, Nat.add_assoc]; exact bound) l7 call8
  clear call8 l7 hnil
  have _hn8 : v8.next.val = start.next.val + 4 := by rw [n8, hn7]
  have e4_8 := ((e5.trans e6).trans e7).trans e8
  have _x8 := (x3.trans e4).trans e4_8
  have _rInst8 := rInst1.mono (((e2.trans e3).trans e4).trans e4_8)
  have _rProp8 := rProp2.mono ((e3.trans e4).trans e4_8)
  have _rTrue8 := rTrue3.mono (e4.trans e4_8)
  have _rFalse8 := rFalse4.mono e4_8
  have _hcP8 := ((e6.trans e7).trans e8).cells _ _ hcP5
  have _hcQ8 := (e7.trans e8).cells _ _ hcQ6
  have _hcA8 := e8.cells _ _ hcA7
  have _hppV : pp.val = start.next.val := by rw [ppEq, hn4]
  have _hpqV : pq.val = start.next.val + 1 := by rw [pqEq, hn5]
  have _hpaV : pa.val = start.next.val + 2 := by rw [paEq, hn6]
  have _hpbV : pb.val = start.next.val + 3 := by rw [pbEq, hn7]
  clear footM keptM st1 e1 n1 rInst1 st2 e2 n2 rProp2 x2 st3 e3 n3 rTrue3 x3 st4 e4 n4 rFalse4
    st5 e5 ppEq n5 hcP5 st6 e6 pqEq n6 hcQ6 st7 e7 paEq n7 hcA7 e8 pbEq n8 e4_8 hn4 hn5 hn6 hn7

resume_proof connective_schemas_soundP_parts := by
  -- Phase 2: pq_ty (`orTy` / `andTy`) and dec (`decOrTy` / `decAndTy`)
  obtain ⟨_nd2, _nd3a, _nd3b, _nd4, ⟨_neQP, _neAP, _neAQ, _neBP, _neBQ, _neBA⟩, _lt8⟩ :=
    four_holes_distinct _hppV _hpqV _hpaV _hpbV _hn8
  clear _hppV _hpqV _hpaV _hpbV
  obtain ⟨⟨pq_ty, v9⟩, _, call9, l9, run12⟩ := body_bind_legal _l8 _run8; clear _run8
  have _hPqAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp jq : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v8.next.val) →
      placeholderMap ps pp = some jp → placeholderMap ps pq = some jq →
      VState G Δ v9 ∧ VExt v8 v9 ∧ v9.next = v8.next ∧
      VRead L v9 drop g K ps Γ pq_ty (ap₂ (w connH) (.var jp) (.var jq)) := fun {ps} Γ _ _ hnd hlt hmp hmq =>
    v_app2P _st8 (cfootprint_of_vext _footN _x8) _keptN _connHead
      (readHoleAt _hcP8 ⟨hnd, hlt⟩ hmp) (readHoleAt _hcQ8 ⟨hnd, hlt⟩ hmq) _l8 call9
  clear call9 _l8
  have lt2_8 : ∀ z ∈ ([pp, pq] : List U32), z.val < v8.next.val :=
    fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact _lt8 _ (by simp)
  obtain ⟨st9, e9, n9, rPq2⟩ := _hPqAny (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
    ⟨0, by simp⟩ ⟨1, by simp⟩ _nd2 lt2_8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])
  obtain ⟨_, hs2, run13⟩ := body_bind_lift_ok run12; clear run12; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o4, v10⟩, _, call10, l10, run14⟩ := body_bind_legal l9 run13; clear run13
  cases o4
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run14).1)).1
  have x9 := _x8.trans e9
  have lt9 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v9.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt8 z hz) e9.nextLe
  have tele2_9 : VTeles L v9 drop g K ([(pp, prop), (pq, prop)]) (tele2 Model.Native.prop Model.Native.prop) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) (lt9 pp (by simp)) (_rProp8.mono e9))
      (by simp [_neQP]) (lt9 pq (by simp))
      ((_rProp8.mono e9).wkClosed (ps := [pp]) (tele1 Model.Native.prop) (List.nodup_singleton _)
        (by simpa using lt9 pp (by simp)))
  obtain ⟨G10, st10, e10, n10, _hConnTy⟩ := typed_listCheck (Γ := tele2 Model.Native.prop Model.Native.prop)
    (T := Model.Native.prop) st9 (st0.vworld_mono world x9) rfl rfl tele2_9
    ((_rProp8.mono e9).wkClosed (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop) _nd2
      (fun z hz => Nat.lt_of_lt_of_le (lt2_8 z hz) e9.nextLe)) rPq2 l9 call10 rfl
  clear call10 l9
  have e8_10 := e9.trans e10
  have x10 := _x8.trans e8_10
  have lt10 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v10.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt8 z hz) e8_10.nextLe
  obtain ⟨⟨dp, v11⟩, _, call11, l11, run15⟩ := body_bind_legal l10 run14; clear run14
  have hDpAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v10.next.val) → placeholderMap ps pp = some jp →
      VState G10 Δ v11 ∧ VExt v10 v11 ∧ v11.next = v10.next ∧
      VRead L v11 drop g K ps Γ dp (S.L.dec (.var jp)) := fun {ps} Γ _ hnd hlt hmp =>
    v_decidableP st10 (_lm.of_vext x10) (readHoleAt (e8_10.cells _ _ _hcP8) ⟨hnd, hlt⟩ hmp) l10 call11
  clear call11 l10
  obtain ⟨st11, e11, n11, rDp2⟩ := hDpAny (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
    ⟨0, by simp⟩ _nd2 (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact lt10 _ (by simp)) (by simp [placeholderMap])
  have e8_11 := e8_10.trans e11
  have x11 := _x8.trans e8_11
  have _lt11 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v11.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt10 z hz) e11.nextLe
  obtain ⟨⟨dq, v12⟩, _, call12, l12, run16⟩ := body_bind_legal l11 run15; clear run15
  have _hDqAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jq : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v11.next.val) → placeholderMap ps pq = some jq →
      VState G10 Δ v12 ∧ VExt v11 v12 ∧ v12.next = v11.next ∧
      VRead L v12 drop g K ps Γ dq (S.L.dec (.var jq)) := fun {ps} Γ _ hnd hlt hmq =>
    v_decidableP st11 (_lm.of_vext x11) (readHoleAt (e8_11.cells _ _ _hcQ8) ⟨hnd, hlt⟩ hmq) l11 call12
  clear call12 l11
  obtain ⟨st12, e12, n12, rDq3_dec⟩ := _hDqAny (ps := [pp, pq, pa])
    (tele3 Model.Native.prop Model.Native.prop (S.L.dec (v 0))) ⟨1, by simp⟩ _nd3a
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt11 _ (by simp))
    (by simp [placeholderMap, _neQP])
  have e9_12 := (e10.trans e11).trans e12
  have e8_12 := e9.trans e9_12
  have x12 := _x8.trans e8_12
  obtain ⟨⟨ty, v13⟩, _, call13, l13, run17⟩ := body_bind_legal l12 run16; clear run16
  have _hTyAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp jq : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v8.next.val) →
      placeholderMap ps pp = some jp → placeholderMap ps pq = some jq →
      VState G10 Δ v13 ∧ VExt v12 v13 ∧ v13.next = v12.next ∧
      VRead L v13 drop g K ps Γ ty (S.L.dec (ap₂ (w connH) (.var jp) (.var jq))) := fun {ps} Γ jp jq hnd hlt hmp hmq =>
    v_decidableP st12 (_lm.of_vext x12) ((_hPqAny Γ jp jq hnd hlt hmp hmq).2.2.2.mono e9_12) l12 call13
  clear call13 l12
  let Γ_dec := tele4 Model.Native.prop Model.Native.prop (S.L.dec (v 0)) (S.L.dec (v 1))
  obtain ⟨st13, e13, n13, rTy_dec⟩ := _hTyAny (ps := [pp, pq, pa, pb]) Γ_dec ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8
    (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])
  have e8_13 := e8_12.trans e13
  have lt13 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v13.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt8 z hz) e8_13.nextLe
  obtain ⟨_, hs3, run18⟩ := body_bind_lift_ok run17; clear run17; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨call, v14⟩, _, call14, l14, run19⟩ := body_bind_legal l13 run18; clear run18
  obtain ⟨st14, e14, n14, rCall14⟩ := v_app4P st13
    ((_rInst8.mono e8_13).wkClosed (ps := [pp, pq, pa, pb]) Γ_dec _nd4 lt13)
    (readHoleAt (j := ⟨0, by simp⟩) (e8_13.cells _ _ _hcP8) ⟨_nd4, lt13⟩ (by simp [placeholderMap]))
    (readHoleAt (j := ⟨1, by simp⟩) (e8_13.cells _ _ _hcQ8) ⟨_nd4, lt13⟩ (by simp [placeholderMap, _neQP]))
    (readHoleAt (j := ⟨2, by simp⟩) (e8_13.cells _ _ _hcA8) ⟨_nd4, lt13⟩ (by simp [placeholderMap, _neAP, _neAQ]))
    (readHoleAt (j := ⟨3, by simp⟩) (e8_13.cells _ _ _hcB8) ⟨_nd4, lt13⟩ (by simp [placeholderMap, _neBP, _neBQ, _neBA]))
    l13 call14
  clear call14 l13
  obtain ⟨_, hs4, run20⟩ := body_bind_lift_ok run19; clear run19; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o5, v15⟩, _, call15, _l15, run21⟩ := body_bind_legal l14 run20; clear run20
  cases o5
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run21).1)).1
  have e9_14 := (e9_12.trans e13).trans e14
  have e8_14 := e9.trans e9_14
  have x14 := _x8.trans e8_14
  have lt14 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v14.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt13 z hz) e14.nextLe
  have tele_dec : VTeles L v14 drop g K ([(pp, prop), (pq, prop), (pa, dp), (pb, dq)]) Γ_dec :=
    VTeles.snoc (VTeles.snoc (tele2_9.mono e9_14)
      (by simp [_neAP, _neAQ]) (lt14 pa (by simp)) (rDp2.mono ((e12.trans e13).trans e14)))
      (by simp [_neBP, _neBQ, _neBA]) (lt14 pb (by simp)) (rDq3_dec.mono (e13.trans e14))
  obtain ⟨G15, _st15, e15, n15, _hDecConnTy⟩ := typed_listCheck (Γ := Γ_dec)
    (T := S.L.dec (ap₂ (w connH) (v 0) (v 1)))
    st14 (st0.vworld_mono world x14) rfl rfl tele_dec (rTy_dec.mono e14) rCall14 l14 call15 rfl
  clear call15 l14
  have _e13_15 := e14.trans e15
  have _e12_15 := e13.trans _e13_15
  have _e9_15 := e9_12.trans _e12_15
  have _e8_15 := e9.trans _e9_15
  have _x15 := _x8.trans _e8_15
  have _hn15 : v15.next.val = start.next.val + 4 := by
    rw [n15, n14, n13, n12, n11, n10, n9, _hn8]
  have _lt15 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v15.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt14 z hz) e15.nextLe
  clear rPq2 tele2_9 rDp2 rDq3_dec rTy_dec rCall14 tele_dec hDpAny
    e9_12 e8_12 x12 e8_13 lt13 e9_14 e8_14 x14 lt14
    st9 e9 n9 st10 e10 n10 e8_10 x10 lt10 st11 e11 n11 e8_11 x11 st12 e12 n12
    st13 e13 n13 st14 e14 n14 e15 n15 _hn8 _st8

resume_proof connective_schemas_soundP_parts := by
  -- Phase 3: rp, rq, rt, a_yes, b_yes, constructor 0
  obtain ⟨⟨rp, v16⟩, _, call16, l16, run22⟩ := body_bind_legal _l15 run21; clear run21
  have hRpAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v15.next.val) → placeholderMap ps pp = some jp →
      VState G15 Δ v16 ∧ VExt v15 v16 ∧ v16.next = v15.next ∧
      VRead L v16 drop g K ps Γ rp (S.L.reflApp (S.Bl.BL true) (.var jp)) := fun {ps} Γ _ hnd hlt hmp =>
    v_reflectsP _st15 (_lm.of_vext _x15)
      (by simpa [Bools.BL, Model.Native.w] using (_rTrue8.mono _e8_15).wkClosed (ps := ps) Γ hnd hlt)
      (readHoleAt (_e8_15.cells _ _ _hcP8) ⟨hnd, hlt⟩ hmp) _l15 call16
  clear call16 _l15
  obtain ⟨st16, e16, n16, _rRp2_16⟩ := hRpAny (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
    ⟨0, by simp⟩ _nd2 (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact _lt15 _ (by simp)) (by simp [placeholderMap])
  have e8_16 := _e8_15.trans e16
  have x16 := _x8.trans e8_16
  have _lt16 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v16.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt15 z hz) e16.nextLe
  obtain ⟨⟨rq, v17⟩, _, call17, l17, run23⟩ := body_bind_legal l16 run22; clear run22
  have _hRqAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jq : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v16.next.val) → placeholderMap ps pq = some jq →
      VState G15 Δ v17 ∧ VExt v16 v17 ∧ v17.next = v16.next ∧
      VRead L v17 drop g K ps Γ rq (S.L.reflApp (S.Bl.BL true) (.var jq)) := fun {ps} Γ _ hnd hlt hmq =>
    v_reflectsP st16 (_lm.of_vext x16)
      (by simpa [Bools.BL, Model.Native.w] using (_rTrue8.mono e8_16).wkClosed (ps := ps) Γ hnd hlt)
      (readHoleAt (e8_16.cells _ _ _hcQ8) ⟨hnd, hlt⟩ hmq) l16 call17
  clear call17 l16
  obtain ⟨st17, e17, n17, _rRq2_17⟩ := _hRqAny (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
    ⟨1, by simp⟩ _nd2 (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact _lt16 _ (by simp))
    (by simp [placeholderMap, _neQP])
  have e15_17 := e16.trans e17
  have e9_17 := _e9_15.trans e15_17
  have e8_17 := _e8_15.trans e15_17
  have x17 := _x8.trans e8_17
  have lt17 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v17.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt16 z hz) e17.nextLe
  obtain ⟨⟨rt, v18⟩, _, call18, l18, run24⟩ := body_bind_legal l17 run23; clear run23
  have _hRtAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp jq : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v8.next.val) →
      placeholderMap ps pp = some jp → placeholderMap ps pq = some jq →
      VState G15 Δ v18 ∧ VExt v17 v18 ∧ v18.next = v17.next ∧
      VRead L v18 drop g K ps Γ rt (S.L.reflApp (S.Bl.BL true) (ap₂ (w connH) (.var jp) (.var jq))) := fun {ps} Γ jp jq hnd hlt hmp hmq =>
    v_reflectsP st17 (_lm.of_vext x17)
      (by simpa [Bools.BL, Model.Native.w] using
        (_rTrue8.mono e8_17).wkClosed (ps := ps) Γ hnd (fun z hz => Nat.lt_of_lt_of_le (hlt z hz) e8_17.nextLe))
      ((_hPqAny Γ jp jq hnd hlt hmp hmq).2.2.2.mono e9_17) l17 call18
  clear call18 l17
  obtain ⟨st18, e18, n18, -⟩ := _hRtAny (ps := [pp, pq]) (tele2 Model.Native.prop Model.Native.prop)
    ⟨0, by simp⟩ ⟨1, by simp⟩ _nd2 lt2_8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])
  have e8_18 := e8_17.trans e18
  have x18 := _x8.trans e8_18
  have _lt18 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v18.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (lt17 z hz) e18.nextLe
  obtain ⟨⟨a_yes, v19⟩, _, call19, l19, run25⟩ := body_bind_legal l18 run24; clear run24
  have _hAYesAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jp ja : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v18.next.val) →
      placeholderMap ps pp = some jp → placeholderMap ps pa = some ja →
      VState G15 Δ v19 ∧ VExt v18 v19 ∧ v19.next = v18.next ∧
      VRead L v19 drop g K ps Γ a_yes (S.L.introApp (.var jp) (S.Bl.BL true) (.var ja)) := fun {ps} Γ _ _ hnd hlt hmp hma =>
    v_introP st18 (_lm.of_vext x18)
      (readHoleAt (e8_18.cells _ _ _hcP8) ⟨hnd, hlt⟩ hmp)
      (by simpa [Bools.BL, Model.Native.w] using (_rTrue8.mono e8_18).wkClosed (ps := ps) Γ hnd hlt)
      (readHoleAt (e8_18.cells _ _ _hcA8) ⟨hnd, hlt⟩ hma) l18 call19
  clear call19 l18
  obtain ⟨st19, e19, n19, -⟩ := _hAYesAny (ps := [pp, pq, pa, pb]) Γ_dec ⟨0, by simp⟩ ⟨2, by simp⟩ _nd4 _lt18
    (by simp [placeholderMap]) (by simp [placeholderMap, _neAP, _neAQ])
  have e8_19 := e8_18.trans e19
  have x19 := _x8.trans e8_19
  have _lt19 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v19.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt18 z hz) e19.nextLe
  obtain ⟨⟨b_yes, v20⟩, _, call20, l20, run26⟩ := body_bind_legal l19 run25; clear run25
  have _hBYesAny : ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (jq jb : Var ps.length),
      ps.Nodup → (∀ z ∈ ps, z.val < v19.next.val) →
      placeholderMap ps pq = some jq → placeholderMap ps pb = some jb →
      VState G15 Δ v20 ∧ VExt v19 v20 ∧ v20.next = v19.next ∧
      VRead L v20 drop g K ps Γ b_yes (S.L.introApp (.var jq) (S.Bl.BL true) (.var jb)) := fun {ps} Γ _ _ hnd hlt hmq hmb =>
    v_introP st19 (_lm.of_vext x19)
      (readHoleAt (e8_19.cells _ _ _hcQ8) ⟨hnd, hlt⟩ hmq)
      (by simpa [Bools.BL, Model.Native.w] using (_rTrue8.mono e8_19).wkClosed (ps := ps) Γ hnd hlt)
      (readHoleAt (e8_19.cells _ _ _hcB8) ⟨hnd, hlt⟩ hmb) l19 call20
  clear call20 l19
  obtain ⟨_st20, _e20, n20, -⟩ := _hBYesAny (ps := [pp, pq, pa, pb]) Γ_dec ⟨1, by simp⟩ ⟨3, by simp⟩ _nd4 _lt19
    (by simp [placeholderMap, _neQP]) (by simp [placeholderMap, _neBP, _neBQ, _neBA])
  have _e18_20 := e19.trans _e20
  have _e17_20 := e18.trans _e18_20
  have _e16_20 := e17.trans _e17_20
  have _e15_20 := e15_17.trans _e17_20
  have _e13_20 := _e13_15.trans _e15_20
  have _e12_20 := _e12_15.trans _e15_20
  have _e9_20 := _e9_15.trans _e15_20
  have _e8_20 := _e8_15.trans _e15_20
  have _x20 := _x8.trans _e8_20
  have _hn20 : v20.next.val = start.next.val + 4 := by
    rw [n20, n19, n18, n17, n16, _hn15]
  have _lt20 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v20.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt19 z hz) _e20.nextLe
  obtain ⟨o6, _, callC0, _l20', run27⟩ := body_bind_legal l20 run26; clear run26
  cases o6
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run27).1)).1
  rename_i c0
  have hEnv20 : v20.en.env = ev := _x20.envEq.trans _envEq
  rw [← hEnv20] at callC0
  obtain ⟨_footC0, _keptC0⟩ := literalConstructor _st20 (st0.vworld_mono world _x20)
    (cfootprint_of_vext _footN _x20) _keptN l20 callC0
  clear callC0 l20
  obtain ⟨⟨first, v21⟩, _, _call21, _l21, _run21⟩ := body_bind_legal _l20' run27; clear run27
  dsimp only [Γ_dec] at _hDecConnTy
  clear Γ_dec hRpAny _e13_15 _e12_15 _e9_15 _e8_15 _x15 _lt15 _st15 _hn15 _e15_20
    e8_16 x16 e15_17 e9_17 e8_17 x17 lt17 e8_18 x18 e8_19 x19 hEnv20
    st16 e16 n16 st17 e17 n17 st18 e18 n18 st19 e19 n19 n20 lt2_8

resume_proof connective_schemas_soundP_parts := by
  -- Phase 4: dispatch `And` (`true`) vs `Or` (`false`, constructor 0)
  cases conj
  case true =>
    obtain ⟨_, hs5, r1⟩ := body_bind_lift_ok _run21; clear _run21; simp only [lift] at hs5; cases Result.ok_injective hs5
    obtain ⟨⟨proof, v22⟩, _, call22, l22, r2⟩ := body_bind_legal _l21 r1; clear r1
    obtain ⟨_, hs6, r3⟩ := body_bind_lift_ok r2; clear r2; simp only [lift] at hs6; cases Result.ok_injective hs6
    obtain ⟨⟨o7, v23⟩, _, call23, l23, r4⟩ := body_bind_legal l22 r3; clear r3
    cases o7
    case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok r4).1)).1
    obtain ⟨_, hs7, r5⟩ := body_bind_lift_ok r4; clear r4; simp only [lift] at hs7; cases Result.ok_injective hs7
    obtain ⟨⟨lhs, v24⟩, _, call24, l24, r6⟩ := body_bind_legal l23 r5; clear r5
    obtain ⟨⟨rhs, v25⟩, _, call25, l25, r7⟩ := body_bind_legal l24 r6; clear r6
    obtain ⟨_, hs8, r8⟩ := body_bind_lift_ok r7; clear r7; simp only [lift] at hs8; cases Result.ok_injective hs8
    let Γ_and := tele4 Model.Native.prop Model.Native.prop
      (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1))
    obtain ⟨G', andIntroH, stOut, eOut, nOut, hAndIntroTy, hDecAndTrue⟩ :=
      connective_and_tailP (S := S) (connH := connH) (decH := decH) _st20 (st0.vworld_mono world _x20)
        (_lm.of_vext _x20) _footC0 _keptC0 (_rInst8.mono _e8_20) (_rProp8.mono _e8_20) (_rTrue8.mono _e8_20)
        (_e8_20.cells _ _ _hcP8) (_e8_20.cells _ _ _hcQ8) (_e8_20.cells _ _ _hcA8) (_e8_20.cells _ _ _hcB8)
        _nd4 _lt20
        ((_hPqAny (ps := [pp, pq, pa, pb]) Γ_and ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e9_20)
        ((_hTyAny (ps := [pp, pq, pa, pb]) Γ_and ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e13_20)
        (_rRp2_16.mono _e16_20)
        ((_hRqAny (ps := [pp, pq, pa]) (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
          ⟨1, by simp⟩ _nd3a (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt16 _ (by simp))
          (by simp [placeholderMap, _neQP])).2.2.2.mono _e17_20)
        ((_hRtAny (ps := [pp, pq, pa, pb]) Γ_and ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e18_20)
        ((_hAYesAny (ps := [pp, pq, pa, pb]) Γ_and ⟨0, by simp⟩ ⟨2, by simp⟩ _nd4 _lt18 (by simp [placeholderMap]) (by simp [placeholderMap, _neAP, _neAQ])).2.2.2.mono _e20)
        ((_hBYesAny (ps := [pp, pq, pa, pb]) Γ_and ⟨1, by simp⟩ ⟨3, by simp⟩ _nd4 _lt19 (by simp [placeholderMap, _neQP]) (by simp [placeholderMap, _neBP, _neBQ, _neBA])).2.2.2)
        _l20' _l21 l22 l23 l24 l25 _call21 call22 call23 call24 call25 r8
    exact ⟨G', stOut, _x20.trans eOut, by rw [nOut, _hn20], _hConnTy, _hDecConnTy, ⟨andIntroH, hAndIntroTy, hDecAndTrue⟩⟩
  obtain ⟨_, hs5, r1⟩ := body_bind_lift_ok _run21; clear _run21; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨proof, v22⟩, _, call22, l22, r2⟩ := body_bind_legal _l21 r1; clear r1
  obtain ⟨_, hs6, r3⟩ := body_bind_lift_ok r2; clear r2; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o7, v23⟩, _, call23, l23, r4⟩ := body_bind_legal l22 r3; clear r3
  cases o7
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok r4).1)).1
  obtain ⟨_, hs7, r5⟩ := body_bind_lift_ok r4; clear r4; simp only [lift] at hs7; cases Result.ok_injective hs7
  obtain ⟨⟨lhs, v24⟩, _, call24, l24, r6⟩ := body_bind_legal l23 r5; clear r5
  obtain ⟨⟨rhs, v25⟩, _, call25, l25, r7⟩ := body_bind_legal l24 r6; clear r6
  obtain ⟨_, hs8, r8⟩ := body_bind_lift_ok r7; clear r7; simp only [lift] at hs8; cases Result.ok_injective hs8
  obtain ⟨⟨o8, v26⟩, _, call26, l26, r9⟩ := body_bind_legal l25 r8; clear r8
  cases o8
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok r9).1)).1
  let Γ_tl := tele4 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1))
  obtain ⟨G26, _inlH, _st26, _e20_26, _n20_26, _hOrInlTy, _hDecOrTrueL⟩ :=
    connective_or_inl_stepP (S := S) (connH := connH) (decH := decH) _st20 (st0.vworld_mono world _x20)
      (_lm.of_vext _x20) _footC0 _keptC0 (_rInst8.mono _e8_20) (_rProp8.mono _e8_20) (_rTrue8.mono _e8_20)
      (_e8_20.cells _ _ _hcP8) (_e8_20.cells _ _ _hcQ8) (_e8_20.cells _ _ _hcA8) (_e8_20.cells _ _ _hcB8)
      _nd3a _nd4 _lt20
      ((_hPqAny (ps := [pp, pq, pa, pb]) Γ_tl ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e9_20)
      ((_hDqAny (ps := [pp, pq, pa]) (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
        ⟨1, by simp⟩ _nd3a (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt11 _ (by simp))
        (by simp [placeholderMap, _neQP])).2.2.2.mono _e12_20)
      ((_hTyAny (ps := [pp, pq, pa, pb]) Γ_tl ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e13_20)
      (_rRp2_16.mono _e16_20)
      ((_hRtAny (ps := [pp, pq, pa]) (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 0)))
        ⟨0, by simp⟩ ⟨1, by simp⟩ _nd3a (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt8 _ (by simp))
        (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono _e18_20)
      ((_hAYesAny (ps := [pp, pq, pa, pb]) Γ_tl ⟨0, by simp⟩ ⟨2, by simp⟩ _nd4 _lt18 (by simp [placeholderMap]) (by simp [placeholderMap, _neAP, _neAQ])).2.2.2.mono _e20)
      _l20' _l21 l22 l23 l24 l25 _call21 call22 call23 call24 call25 call26
  have _l26 := l26; have _r9 := r9
  clear _call21 call22 call23 call24 call25 call26 _l20' _l21 l22 l23 l24 l25 l26 r9 Γ_tl
    _footC0 _keptC0 _hDqAny _rRp2_16 _hAYesAny _lt11 _lt18 _e12_20 _e16_20 _st20

finish_proof connective_schemas_soundP_parts := by
  -- Phase 5 (`Or` constructor 1): `Or.inr` and `decOrFalseTrue`
  have x26 := _x20.trans _e20_26
  have e8_26 := _e8_20.trans _e20_26
  have lt26 : ∀ z ∈ ([pp, pq, pa, pb] : List U32), z.val < v26.next.val :=
    fun z hz => Nat.lt_of_lt_of_le (_lt20 z hz) _e20_26.nextLe
  obtain ⟨o9, _, callC1, l26', r10⟩ := body_bind_legal _l26 _r9; clear _r9
  cases o9
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok r10).1)).1
  rename_i c1
  have hEnv26 : v26.en.env = ev := x26.envEq.trans _envEq
  rw [← hEnv26] at callC1
  obtain ⟨footC1, keptC1⟩ := literalConstructor _st26 (st0.vworld_mono world x26)
    (cfootprint_of_vext _footN x26) _keptN _l26 callC1
  clear callC1 _l26
  obtain ⟨⟨second, v27⟩, _, call27, l27, r11⟩ := body_bind_legal l26' r10; clear r10
  obtain ⟨_, hs9, r12⟩ := body_bind_lift_ok r11; clear r11; simp only [lift] at hs9; cases Result.ok_injective hs9
  obtain ⟨⟨proof1, v28⟩, _, call28, l28, r13⟩ := body_bind_legal l27 r12; clear r12
  obtain ⟨_, hs10, r14⟩ := body_bind_lift_ok r13; clear r13; simp only [lift] at hs10; cases Result.ok_injective hs10
  obtain ⟨⟨o10, v29⟩, _, call29, l29, r15⟩ := body_bind_legal l28 r14; clear r14
  cases o10
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok r15).1)).1
  obtain ⟨⟨np, v30⟩, _, call30, l30, r16⟩ := body_bind_legal l29 r15; clear r15
  obtain ⟨⟨a_no, v31⟩, _, call31, l31, r17⟩ := body_bind_legal l30 r16; clear r16
  obtain ⟨_, hs11, r18⟩ := body_bind_lift_ok r17; clear r17; simp only [lift] at hs11; cases Result.ok_injective hs11
  obtain ⟨⟨lhs1, v32⟩, _, call32, l32, r19⟩ := body_bind_legal l31 r18; clear r18
  obtain ⟨⟨rhs1, v33⟩, _, call33, l33, r20⟩ := body_bind_legal l32 r19; clear r19
  obtain ⟨_, hs12, r21⟩ := body_bind_lift_ok r20; clear r20; simp only [lift] at hs12; cases Result.ok_injective hs12
  let Γ_ft := tele4 Model.Native.prop Model.Native.prop
    (S.L.reflApp (S.Bl.BL false) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1))
  obtain ⟨G', inrH, stOut, eOut, nOut, hOrInrTy, hDecOrFalseTrue⟩ :=
    connective_or_inr_stepP (S := S) (connH := connH) (decH := decH) _st26 (st0.vworld_mono world x26)
      (_lm.of_vext x26) footC1 keptC1 (_rInst8.mono e8_26) (_rProp8.mono e8_26)
      (_rTrue8.mono e8_26) (_rFalse8.mono e8_26)
      (e8_26.cells _ _ _hcP8) (e8_26.cells _ _ _hcQ8) (e8_26.cells _ _ _hcA8) (e8_26.cells _ _ _hcB8)
      _nd2 _nd3b _nd4 lt26
      ((_hPqAny (ps := [pp, pq, pa, pb]) Γ_ft ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono (_e9_20.trans _e20_26))
      ((_hTyAny (ps := [pp, pq, pa, pb]) Γ_ft ⟨0, by simp⟩ ⟨1, by simp⟩ _nd4 _lt8 (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono (_e13_20.trans _e20_26))
      (_rRq2_17.mono (_e17_20.trans _e20_26))
      ((_hRqAny (ps := [pp, pq, pa]) (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL false) (v 0)))
        ⟨1, by simp⟩ _nd3a (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt16 _ (by simp))
        (by simp [placeholderMap, _neQP])).2.2.2.mono (_e17_20.trans _e20_26))
      ((_hRtAny (ps := [pp, pq, pb]) (tele3 Model.Native.prop Model.Native.prop (S.L.reflApp (S.Bl.BL true) (v 1)))
        ⟨0, by simp⟩ ⟨1, by simp⟩ _nd3b (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact _lt8 _ (by simp))
        (by simp [placeholderMap]) (by simp [placeholderMap, _neQP])).2.2.2.mono (_e18_20.trans _e20_26))
      ((_hBYesAny (ps := [pp, pq, pa, pb]) Γ_ft ⟨1, by simp⟩ ⟨3, by simp⟩ _nd4 _lt19 (by simp [placeholderMap, _neQP]) (by simp [placeholderMap, _neBP, _neBQ, _neBA])).2.2.2.mono _e20_26)
      l26' l27 l28 l29 l30 l31 l32 l33 call27 call28 call29 call30 call31 call32 call33 r21
  exact ⟨G', stOut, x26.trans eOut, by rw [nOut, _n20_26, _hn20], _hConnTy, _hDecConnTy,
    ⟨_inlH, inrH, _hOrInlTy, hOrInrTy, _hDecOrTrueL, hDecOrFalseTrue⟩⟩

/-- Soundness of a successful Twin `native.literals.Verifier.connective_schemas` run for `Or`
(`and = false`): extracts `Or.inl`/`Or.inr` heads and produces `OrChecks`. -/
theorem verifier_or_soundP {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {ev : env.Environment} {l : native.Logic} {c : native.Closure} {n m : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (st0 : VState G Δ start)
    (world : VWorld start drop g K L S.B.P (some S.Bl))
    (envEq : start.en.env = ev)
    (closure : ClosureInFootprint start drop g K c)
    (lm : LogicMatch start drop g K L l S.L)
    (getConn : c.get (toStr "Or") = .ok (some n))
    (connHead : DenotesHead L n 0 S.orHead)
    (getDec : c.get (toStr "instDecidableOr") = .ok (some m))
    (decHead : DenotesHead L m 0 S.decOr)
    (bound : start.next.val + 4 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c false).eval
      (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c false).entry q =
      .ok ((some (), out), rest)) :
    ∃ G' inlH inrH, VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 4 ∧
      OrChecks { S with orInl := inlH, orInr := inrH } := by
  obtain ⟨G', stOut, eOut, nOut, hOrTy, hDecOrTy, inlH, inrH, hOrInlTy, hOrInrTy, hDecOrTrueL, hDecOrFalseTrue⟩ :=
    connective_schemas_soundP_parts (S := S) (conj := false) st0 world envEq closure lm
      getConn connHead getDec decHead bound legal run
  exact ⟨G', inlH, inrH, stOut, eOut, nOut,
    ⟨hOrTy, hDecOrTy, hOrInlTy, hOrInrTy, hDecOrTrueL, hDecOrFalseTrue⟩⟩

/-- Soundness of a successful Twin `native.literals.Verifier.connective_schemas` run for `And`
(`and = true`): extracts `And.intro` head and produces `AndChecks`. -/
theorem verifier_and_soundP {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {S : Utf8Sem L.E}
    {ev : env.Environment} {l : native.Logic} {c : native.Closure} {n m : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (st0 : VState G Δ start)
    (world : VWorld start drop g K L S.B.P (some S.Bl))
    (envEq : start.en.env = ev)
    (closure : ClosureInFootprint start drop g K c)
    (lm : LogicMatch start drop g K L l S.L)
    (getConn : c.get (toStr "And") = .ok (some n))
    (connHead : DenotesHead L n 0 S.andHead)
    (getDec : c.get (toStr "instDecidableAnd") = .ok (some m))
    (decHead : DenotesHead L m 0 S.decAnd)
    (bound : start.next.val + 4 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c true).eval
      (Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c true).entry q =
      .ok ((some (), out), rest)) :
    ∃ G' andIntroH, VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 4 ∧
      AndChecks { S with andIntro := andIntroH } := by
  obtain ⟨G', stOut, eOut, nOut, hAndTy, hDecAndTy, andIntroH, hAndIntroTy, hDecAndTrue⟩ :=
    connective_schemas_soundP_parts (S := S) (conj := true) st0 world envEq closure lm
      getConn connHead getDec decHead bound legal run
  exact ⟨G', andIntroH, stOut, eOut, nOut, ⟨hAndTy, hDecAndTy, hAndIntroTy, hDecAndTrue⟩⟩

end Layered.Stateful.Native
