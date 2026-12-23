import Layered.Stateful.Native.DecideFuel

/-! The two typing checks at the start of each connective verifier fix the
heads of the proposition and its decision procedure at arity zero. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

start_proof connectiveHeadParts {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {o : Option InputId} {q rest : Cursor pureSignature} {ev : env.Environment}
    {l : native.Logic} {lh : LogicHeads L.E} {c : native.Closure} {conj : Bool}
    (st0 : VState G Δ start) (world : VWorld start drop g K L P Bl)
    (closure : ClosureInFootprint start drop g K c) (_lm : LogicMatch start drop g K L l lh)
    (bound : start.next.val + 4 < 2 ^ 32)
    (l0 : AllReplies (LegalReply pureClosures o) q)
    (_run : let body := Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c conj
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ n instName conn dec,
      c.get (if conj then toStr "And" else toStr "Or") = .ok (some n) ∧ DenotesHead L n 0 conn ∧
      c.get (if conj then toStr "instDecidableAnd" else toStr "instDecidableOr") = .ok (some instName) ∧
      DenotesHead L instName 0 dec := by
  dsimp only at _run
  rw [Twin.Body.Kernel.native.literals.Verifier.connective_schemas.eq_body] at _run
  obtain ⟨selected, key, _run⟩ := body_bind_lift_ok _run
  have keyEq : (if conj then toStr "And" else toStr "Or") = selected := by
    cases conj <;> exact Result.ok_injective key
  cases keyEq
  obtain ⟨found, get, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i n
  obtain ⟨selected, key, _run⟩ := body_bind_lift_ok _run
  have keyEq : (if conj then toStr "instDecidableAnd" else toStr "instDecidableOr") = selected := by
    cases conj <;> exact Result.ok_injective key
  cases keyEq
  obtain ⟨found, getInst, _run⟩ := body_bind_lift_ok _run
  cases found
  case none => cases Result.ok_injective (body_lift_ok _run).1
  rename_i instName
  obtain ⟨_fn, _kn⟩ := closure _ _ get
  obtain ⟨_fi, _ki⟩ := closure _ _ getInst
  obtain ⟨⟨inst, v1⟩, _, call1, l1, _run⟩ := body_bind_legal l0 _run
  obtain ⟨st1, e1, n1, _ib, _occ⟩ := v_c_rawP st0 l0 call1
  obtain ⟨⟨pr, v2⟩, _, call2, l2, _run⟩ := body_bind_legal l1 _run
  obtain ⟨st2, e2, n2, _pr2⟩ := v_propP (ps := []) (Γ := .nil) st1
    (st0.vworld_mono world e1) ⟨by simp, by simp⟩ l1 call2
  have x2 := e1.trans e2
  obtain ⟨⟨yes, v3⟩, _, call3, l3, _run⟩ := body_bind_legal l2 _run
  cases yes
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨_, _, st3, e3, n3, _⟩ := v_bool_litP (ps := []) (Γ := .nil) st2
    (st0.vworld_mono world x2) ⟨by simp, by simp⟩ l2 call3
  obtain ⟨⟨no, v4⟩, _, call4, l4, _run⟩ := body_bind_legal l3 _run
  cases no
  case none => cases Result.ok_injective (body_lift_ok _run).1
  obtain ⟨_, _, st4, _e4, n4, _⟩ := v_bool_litP (ps := []) (Γ := .nil) st3
    (st0.vworld_mono world (x2.trans e3)) ⟨by simp, by simp⟩ l3 call4
  have count4 : v4.next = start.next := by rw [n4, n3, n2, n1]
  obtain ⟨⟨⟨pp, p⟩, v5⟩, _, call5, l5, _run⟩ := body_bind_legal l4 _run
  obtain ⟨st5, _e5, _, _, n5, _, rp⟩ := v_holeP (L := L) (S_drop := drop) (g := g) (K₀ := K)
    (ps := []) (Γ := .nil) (D := prop) st4 ⟨by simp, by simp⟩ (by rw [count4]; omega) l4 call5
  obtain ⟨⟨⟨pq, t⟩, v6⟩, _, call6, l6, _run⟩ := body_bind_legal l5 _run
  obtain ⟨st6, e6, _, fresh, n6, lt, rt⟩ := v_holeP (L := L) (S_drop := drop) (g := g) (K₀ := K)
    (ps := [pp]) (Γ := tele1 prop) (D := prop) st5 ⟨rp.1, rp.2.1⟩
    (by rw [n5, count4]; omega) l5 call6
  have rp6 : VRead L v6 drop g K ([pp, pq]) (tele2 prop prop) p (v (k := 2) 0) :=
    VRead.wk (D := prop) (rp.mono e6) fresh lt
  obtain ⟨⟨⟨pa, a⟩, v7⟩, _, call7, l7, _run⟩ := body_bind_legal l6 _run
  obtain ⟨st7, e7, n7, _ba⟩ := v_hole_rawP st6 (by rw [n6, n5, count4]; omega) l6 call7
  obtain ⟨⟨⟨pb, b⟩, v8⟩, _, call8, _l8, _run⟩ := body_bind_legal l7 _run
  obtain ⟨_st8, e8, _, _bb⟩ := v_hole_rawP st7 (by rw [n7, n6, n5, count4]; omega) l7 call8
  have y8 := e7.trans e8
  have _rp8 := rp6.mono y8
  have _rt8 := rt.mono y8

finish_proof connectiveHeadParts := by
  obtain ⟨⟨both, v9⟩, _, call9, l9, _run⟩ := body_bind_legal _l8 _run
  obtain ⟨st9, e9, _, b9, occ9, _⟩ := v_app2_rawP _st8 (VRead.lt _st8 _rp8) (VRead.lt _st8 _rt8) _l8 call9
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v10⟩, _, call10, l10, _run⟩ := body_bind_legal l9 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  have e2to8 := (((e3.trans _e4).trans _e5).trans e6).trans y8
  have x8 := x2.trans e2to8
  have x9 := x8.trans e9
  have bp := VRead.lt st9 (_pr2.mono (e2to8.trans e9))
  have ctx9 : ∀ i ∈ (Array.to_slice (Array.make 2#usize ([(pp, pr), (pq, pr)]) rfl)).val,
      i.2.val < termLen v9.en.t.scope := by simp [Array.make, Array.to_slice, bp]
  obtain ⟨conn, head⟩ := typed_const_arityP st9 (st0.vworld_mono world x9)
    (cfootprint_of_vext _fn x9) _kn bp b9 ctx9 (.inr (.inl occ9)) l9 call10
  obtain ⟨_, _, _, read9⟩ := v_app2P _st8 (cfootprint_of_vext _fn x8) _kn head _rp8 _rt8 _l8 call9
  obtain ⟨_, st10, e10, _⟩ := v_typed_rawP st9 bp b9 ctx9 l9 call10
  have x10 := x9.trans e10
  obtain ⟨⟨dp, v11⟩, _, call11, l11, _run⟩ := body_bind_legal l10 _run
  obtain ⟨st11, e11, _, dp11⟩ := v_decidableP st10 (_lm.of_vext x10)
    (_rp8.mono (e9.trans e10)) l10 call11
  have x11 := x10.trans e11
  obtain ⟨⟨dt, v12⟩, _, call12, l12, _run⟩ := body_bind_legal l11 _run
  obtain ⟨st12, e12, _, dt12⟩ := v_decidableP st11 (_lm.of_vext x11)
    (_rt8.mono ((e9.trans e10).trans e11)) l11 call12
  have x12 := x11.trans e12
  obtain ⟨⟨ty, v13⟩, _, call13, l13, _run⟩ := body_bind_legal l12 _run
  obtain ⟨st13, e13, _, ty13⟩ := v_decidableP st12 (_lm.of_vext x12)
    (read9.mono ((e10.trans e11).trans e12)) l12 call13
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective sl
  obtain ⟨⟨expr, v14⟩, _, call14, l14, _run⟩ := body_bind_legal l13 _run
  have e8to13 := (e9.trans e10).trans ((e11.trans e12).trans e13)
  have e2to13 := e2to8.trans e8to13
  have e1to13 := e2.trans e2to13
  have args : ∀ i ∈ (Array.to_slice (Array.make 4#usize ([p, t, a, b]) rfl)).val,
      i.val < termLen v13.en.t.scope := by
    intro i hi
    simp [Array.make, Array.to_slice] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact VRead.lt st13 (_rp8.mono e8to13)
    · exact VRead.lt st13 (_rt8.mono e8to13)
    · exact termLen_mono_of_vext' st7 st13 (e8.trans e8to13) _ba
    · exact termLen_mono_of_vext' _st8 st13 e8to13 _bb
  obtain ⟨st14, e14, _, exprBound, occurs⟩ := v_app_rawP st13
    (termLen_mono_of_vext' st1 st13 e1to13 _ib) args l13 call14
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, _⟩, _, call15, _, _run⟩ := body_bind_legal l14 _run
  cases accepted
  case none => cases Result.ok_injective (body_lift_ok _run).1
  have x14 := (x12.trans e13).trans e14
  have ctx14 : ∀ i ∈ (Array.to_slice (Array.make 4#usize ([(pp, pr), (pq, pr), (pa, dp), (pb, dt)]) rfl)).val,
      i.2.val < termLen v14.en.t.scope := by
    intro i hi
    simp [Array.make, Array.to_slice] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact VRead.lt st14 (_pr2.mono (e2to13.trans e14))
    · exact VRead.lt st14 (_pr2.mono (e2to13.trans e14))
    · exact VRead.lt st14 (dp11.mono ((e12.trans e13).trans e14))
    · exact VRead.lt st14 (dt12.mono (e13.trans e14))
  have inCall := occurs instName 0 (.inl (schemaConstArity_mono (fun j z h => e1to13.cells j.val z h) _occ))
  obtain ⟨dec, read⟩ := typed_const_arityP st14 (st0.vworld_mono world x14)
    (cfootprint_of_vext _fi x14) _ki (VRead.lt st14 (ty13.mono e14)) exprBound ctx14
    (.inr (.inl inCall)) l14 call15
  exact ⟨n, instName, conn, dec, get, head, getInst, read⟩

theorem connectiveHeadsP {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {o : Option InputId} {q rest : Cursor pureSignature} {ev : env.Environment}
    {l : native.Logic} {lh : LogicHeads L.E} {c : native.Closure} {conj : Bool}
    (st0 : VState G Δ start) (world : VWorld start drop g K L P Bl)
    (closure : ClosureInFootprint start drop g K c) (lm : LogicMatch start drop g K L l lh)
    (bound : start.next.val + 4 < 2 ^ 32)
    (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.connective_schemas start ev l c conj
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ n instName conn dec,
      c.get (if conj then toStr "And" else toStr "Or") = .ok (some n) ∧ DenotesHead L n 0 conn ∧
      c.get (if conj then toStr "instDecidableAnd" else toStr "instDecidableOr") = .ok (some instName) ∧
      DenotesHead L instName 0 dec :=
  connectiveHeadParts st0 world closure lm bound l0 run

end Layered.Stateful.Native
