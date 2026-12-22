import Layered.Stateful.Native.CharAux
import Layered.Stateful.Native.CharCongruence
import Layered.Stateful.Native.CharDite
import Layered.Stateful.Native.StringOpen
import Layered.Stateful.Native.Utf8Choices

/-! Interpretation of the character encoding and Char.ofNat checks. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.Host.Accessors
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

structure CharChecks {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E) : Prop where
  utf8Char : ClosedCheck E (tele2 S.B.P.N (S.validProp (v 0))) S.B.U8L
    (.app (w S.utf8EncodeChar) (ap₂ (w S.charOfNatAux) (v 0) (v 1))) (S.utf8IteRhs (v 0))
  charOfNatThenTy : ClosedCheck E (tele1 S.B.P.N) (arrow (S.validProp (v 0)) S.Ch)
    (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))
    (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))
  elseFnTy : ClosedCheck E (tele1 S.B.P.N) (arrow (S.L.not (S.validProp (v 0))) S.Ch) S.elseFn S.elseFn
  charOfNatEq : ClosedCheck E (tele1 S.B.P.N) S.Ch (.app (w S.charOfNat) (v 0))
    (S.diteApp (S.validProp (v 0)) (S.validDec (v 0))
      (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1))) S.elseFn)

structure CharHelpers (L : LogicalWorld) (S : Utf8Sem L.E) (c : native.Closure)
    (add div mod : U32) : Prop where
  addGet : c.get (toStr "Nat.add") = .ok (some add)
  addHead : DenotesHead L add 0 S.addOp
  divGet : c.get (toStr "Nat.div") = .ok (some div)
  divHead : DenotesHead L div 0 S.divOp
  modGet : c.get (toStr "Nat.mod") = .ok (some mod)
  modHead : DenotesHead L mod 0 S.modOp
  le : ∃ n, c.get (toStr "Nat.le") = .ok (some n) ∧ DenotesHead L n 0 S.natLe
  dec : ∃ n, c.get (toStr "Nat.decLe") = .ok (some n) ∧ DenotesHead L n 0 S.natDecLe
  andGet : ∃ n, c.get (toStr "And") = .ok (some n) ∧ DenotesHead L n 0 S.andHead
  orGet : ∃ n, c.get (toStr "Or") = .ok (some n) ∧ DenotesHead L n 0 S.orHead
  decAnd : ∃ n, c.get (toStr "instDecidableAnd") = .ok (some n) ∧ DenotesHead L n 0 S.decAnd
  decOr : ∃ n, c.get (toStr "instDecidableOr") = .ok (some n) ∧ DenotesHead L n 0 S.decOr
  encode : ∃ n, c.get (toStr "String.utf8EncodeChar") = .ok (some n) ∧ DenotesHead L n 0 S.utf8EncodeChar
  iteGet : ∃ n f, c.get (toStr "ite") = .ok (some n) ∧ DenotesHead L n 1 f ∧ S.iteU8L = .app f S.B.listU8
  diteEq : S.diteChar = .app S.L.dite S.charTy

private theorem definitionCase.{u} (k : env.Kind) :
    (∃ value hints, k = .Definition value hints) ∨
    ∀ {α : Type u} (miss : α) (hit : U32 → env.Hints → α),
      env.Kind.rec (motive := fun _ => α) miss hit miss
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => miss) (fun _ _ _ => miss)
        (fun _ _ _ _ _ _ _ => miss) (fun _ => miss) k = miss := by
  cases k
  case Definition value hints => exact .inl ⟨value, hints, rfl⟩
  all_goals exact .inr (fun _ _ => rfl)

open scoped Model.ProofParts

start_proof charLoopParts {L : LogicalWorld} {S : Utf8Sem L.E} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {ev : env.Environment} {k : nbe.Known}
  {c : native.Closure} {b : native.literals.Bytes} {ch nat add div mod : U32}
    {l : native.Logic} {D : CharTerms L.E S.B.P}
    (st0 : VState G Δ start) (world : VWorld start drop g K L S.B.P (some S.Bl))
    (_envEq : start.en.env = ev) (_clean : StringKnownClean (maskedNatFree start drop) drop)
    (_slot : LiteralSlot start drop g K L k.char_of_nat List.nil D.ofNat) (_ofEq : D.ofNat = S.charOfNat)
    (closure : ClosureInFootprint start drop g K c) (heads : CharHelpers L S c add div mod)
    (_logic : native.Verifier.logic start c = .ok (some l)) (_lm : LogicMatch start drop g K L l S.L)
    (natR : VRead L start drop g K List.nil .nil nat S.B.P.nat)
    (_charR : VRead L start drop g K List.nil .nil ch S.charTy)
    (_listR : VRead L start drop g K List.nil .nil b.list S.B.listU8)
    (_ofR : VRead L start drop g K List.nil .nil b.of_nat S.B.u8OfNat)
    (_nilR : VRead L start drop g K List.nil .nil b.nil S.B.nilU8)
    (_consR : VRead L start drop g K List.nil .nil b.cons S.B.consU8)
    (bound : start.next.val + 2 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : CharLoop start ev k c b ch nat (Array.make 3#usize ([add, div, mod]) rfl) List.nil q rest out) :
    ∃ G' auxH _fallback, VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 2 ∧
      CharChecks { S with charOfNatAux := auxH, elseFn := _fallback } := by
  obtain ⟨result, _step, done⟩ := run
  rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0.eq_body] at _step
  obtain ⟨_, _, _step⟩ := Body.mutual_local_run _ _step
  obtain ⟨_, next, _step⟩ := mbody_bind_lift_ok _step
  change Result.ok (none, (⟨[]⟩ : core.array.iter.IntoIter U32 3#usize)) = _ at next
  cases Result.ok_injective next
  obtain ⟨⟨⟨pn, n⟩, v1⟩, _, call1, l1, _step⟩ := mbody_bind_legal l0 _step
  obtain ⟨st1, e1, _, _, n1, pn1, r1⟩ := v_holeP (L := L) (S_drop := drop) (g := g) (K₀ := K)
    (ps := []) (Γ := .nil) (D := S.B.P.N) st0 ⟨by simp, by simp⟩ (by omega) l0 call1
  have _nc := holeCell st0 l0 call1
  obtain ⟨⟨⟨ph, h⟩, v2⟩, _, call2, l2, _step⟩ := mbody_bind_legal l1 _step
  obtain ⟨st2, e2, _, fresh, _n2, ph2, _r2⟩ := v_holeP (L := L) (S_drop := drop) (g := g) (K₀ := K)
    (ps := [pn]) (Γ := tele1 S.B.P.N) (D := S.validProp (v (k := 1) 0))
    st1 ⟨by simp, by simpa using pn1⟩ (by omega) l1 call2
  have x2 := e1.trans e2
  have rn : VRead L v2 drop g K ([pn]) (tele1 S.B.P.N) n (v (k := 1) 0) := r1.mono e2
  have _nTwo : VRead L v2 drop g K ([pn, ph]) (tele2 S.B.P.N (S.validProp (v 0))) n (v (k := 2) 0) :=
    VRead.wk rn fresh ph2
  have _tele1n : VTeles L v1 drop g K ([(pn, nat)]) (tele1 S.B.P.N) :=
    .snoc .nil (by simp) pn1 (natR.mono e1)
  obtain ⟨Le, getLe, headLe⟩ := heads.le
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getLe.symm.trans found)
  obtain ⟨footLe, keptLe⟩ := closure _ _ getLe
  obtain ⟨Dec, getDec, _headDec⟩ := heads.dec
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getDec.symm.trans found)
  obtain ⟨_footDec, _keptDec⟩ := closure _ _ getDec
  obtain ⟨⟨succ, v3⟩, _, call3, l3, _step⟩ := mbody_bind_legal l2 _step
  obtain ⟨st3, e3, _n3, r3⟩ := v_succP st2 (st0.vworld_mono world x2) rn l2 call3
  have x3 := x2.trans e3
  obtain ⟨⟨lo, v4⟩, _, call4, l4, _step⟩ := mbody_bind_legal l3 _step
  obtain ⟨st4, e4, _n4, r4⟩ := v_litP (ps := [pn]) (Γ := tele1 S.B.P.N)
    st3 (st0.vworld_mono world x3) ⟨by simp, by simpa using (rn.mono e3).2.1 pn (List.Mem.head _)⟩ l3 call4
  have x4 := x3.trans e4
  obtain ⟨⟨hi, v5⟩, _, call5, l5, _step⟩ := mbody_bind_legal l4 _step
  obtain ⟨st5, e5, _n5, r5⟩ := v_litP (ps := [pn]) (Γ := tele1 S.B.P.N)
    st4 (st0.vworld_mono world x4) ⟨by simp, by simpa using (rn.mono (e3.trans e4)).2.1 pn (List.Mem.head _)⟩ l4 call5
  have x5 := x4.trans e5
  obtain ⟨⟨limit, v6⟩, _, call6, l6, _step⟩ := mbody_bind_legal l5 _step
  obtain ⟨st6, e6, _n6, r6⟩ := v_litP (ps := [pn]) (Γ := tele1 S.B.P.N)
    st5 (st0.vworld_mono world x5) ⟨by simp, by simpa using (rn.mono ((e3.trans e4).trans e5)).2.1 pn (List.Mem.head _)⟩ l5 call6
  have x6 := x5.trans e6
  obtain ⟨⟨low, v7⟩, _, call7, l7, _step⟩ := mbody_bind_legal l6 _step
  obtain ⟨st7, e7, _n7, _r7⟩ := v_app2P st6 (cfootprint_of_vext footLe x6) keptLe
    headLe (r3.mono ((e4.trans e5).trans e6)) (r4.mono (e5.trans e6)) l6 call7
  have x7 := x6.trans e7
  obtain ⟨⟨high, v8⟩, _, call8, l8, _step⟩ := mbody_bind_legal l7 _step
  obtain ⟨st8, e8, _n8, _r8⟩ := v_app2P st7 (cfootprint_of_vext footLe x7) keptLe
    headLe (r5.mono (e6.trans e7)) (rn.mono ((((e3.trans e4).trans e5).trans e6).trans e7)) l7 call8
  have x8 := x7.trans e8
  obtain ⟨⟨upper, v9⟩, _, call9, _l9, _step⟩ := mbody_bind_legal l8 _step
  obtain ⟨_st9, e9, _n9, _r9⟩ := v_app2P st8 (cfootprint_of_vext footLe x8) keptLe
    headLe (r3.mono ((((e4.trans e5).trans e6).trans e7).trans e8)) (r6.mono (e7.trans e8)) l8 call9
  have _x9 := x8.trans e9

resume_proof charLoopParts := by
  obtain ⟨And, getAnd, headAnd⟩ := heads.andGet
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getAnd.symm.trans found)
  obtain ⟨footAnd, keptAnd⟩ := closure _ _ getAnd
  obtain ⟨⟨both, v10⟩, _, call10, l10, _step⟩ := mbody_bind_legal _l9 _step
  obtain ⟨st10, e10, _n10, r10⟩ := v_app2P _st9 (cfootprint_of_vext footAnd _x9) keptAnd
    headAnd (_r8.mono e9) _r9 _l9 call10
  have x10 := _x9.trans e10
  obtain ⟨Or, getOr, headOr⟩ := heads.orGet
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getOr.symm.trans found)
  obtain ⟨footOr, keptOr⟩ := closure _ _ getOr
  obtain ⟨⟨valid, v11⟩, _, call11, l11, _step⟩ := mbody_bind_legal l10 _step
  obtain ⟨st11, e11, _n11, _r11⟩ := v_app2P st10 (cfootprint_of_vext footOr x10) keptOr
    headOr (_r7.mono ((e8.trans e9).trans e10)) r10 l10 call11
  have x11 := x10.trans e11
  obtain ⟨found, getAux, _step⟩ := mbody_bind_lift_ok _step
  cases found
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  rename_i auxName
  obtain ⟨footAux, keptAux⟩ := closure _ _ getAux
  obtain ⟨⟨aux, v12⟩, _, call12, l12, _step⟩ := mbody_bind_legal l11 _step
  obtain ⟨Enc, getEnc, headEnc⟩ := heads.encode
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getEnc.symm.trans found)
  obtain ⟨footEnc, keptEnc⟩ := closure _ _ getEnc
  obtain ⟨⟨enc, v13⟩, _, call13, l13, _step⟩ := mbody_bind_legal l12 _step
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs, v14⟩, _, call14, l14, _step⟩ := mbody_bind_legal l13 _step
  have y11 := ((((((((e3.trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11)
  obtain ⟨st14, e14, _n14, _built⟩ := charLhsP st11 (cfootprint_of_vext footAux x11) keptAux
    (cfootprint_of_vext footEnc x11) keptEnc headEnc (_nTwo.mono y11) (_r2.mono y11)
    l11 call12 l12 call13 l13 call14
  have x14 := x11.trans e14
  have y14 := y11.trans e14
  obtain ⟨iteName, iteH, getIte, headIte, _iteEq⟩ := heads.iteGet
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getIte.symm.trans found)
  obtain ⟨footIte, keptIte⟩ := closure _ _ getIte
  obtain ⟨⟨iteFn, v15⟩, _, call15, _l15, _step⟩ := mbody_bind_legal l14 _step
  have ids := _nTwo.mono y14
  obtain ⟨_st15, e15, _n15, _r15⟩ := v_c1P (ps := [pn, ph]) (Γ := tele2 S.B.P.N (S.validProp (v 0)))
    (k := 1#usize) st14 (st0.vworld_mono world x14) ⟨ids.1, ids.2.1⟩
    (cfootprint_of_vext footIte x14) keptIte headIte l14 call15
  have x15 := x14.trans e15
  have n15r := ids.mono e15
  obtain ⟨_fa, _ka⟩ := closure _ _ heads.addGet
  obtain ⟨_fd, _kd⟩ := closure _ _ heads.divGet
  obtain ⟨_fm, _km⟩ := closure _ _ heads.modGet
  have _of15 := (_ofR.mono x15).wkClosed (ps := [pn, ph])
    (tele2 S.B.P.N (S.validProp (v 0))) n15r.1 n15r.2.1
  have _nil15 := (_nilR.mono x15).wkClosed (ps := [pn, ph])
    (tele2 S.B.P.N (S.validProp (v 0))) n15r.1 n15r.2.1
  have _cons15 := (_consR.mono x15).wkClosed (ps := [pn, ph])
    (tele2 S.B.P.N (S.validProp (v 0))) n15r.1 n15r.2.1
  have _list15 := (_listR.mono x15).wkClosed (ps := [pn, ph])
    (tele2 S.B.P.N (S.validProp (v 0))) n15r.1 n15r.2.1

resume_proof charLoopParts := by
  obtain ⟨⟨rhs4, v16⟩, _, call16, l16, _step⟩ := mbody_bind_legal _l15 _step
  obtain ⟨st16, e16, n16, r16⟩ := v_utf8_branchP (S := S) (len := 4#u32) _st15 (st0.vworld_mono world x15)
    (cfootprint_of_vext _fa x15) _ka heads.addHead (cfootprint_of_vext _fd x15) _kd heads.divHead
    (cfootprint_of_vext _fm x15) _km heads.modHead _of15 _cons15 n15r _nil15 (by decide) _l15 call16
  have x16 := x15.trans e16
  obtain ⟨_, iterator, _step⟩ := mbody_bind_lift_ok _step
  change Result.ok (⟨[(3#u32, 65535#u32), (2#u32, 2047#u32), (1#u32, 127#u32)]⟩ :
    core.array.iter.IntoIter (U32 × U32) 3#usize) = _ at iterator
  cases Result.ok_injective iterator
  obtain ⟨⟨v16', rhs⟩, _, choices, l16', _step⟩ := mbody_bind_legal l16 _step
  obtain ⟨st16', e16', n16', r16'⟩ := v_utf8_choicesP (S := S) st16 (st0.vworld_mono world x16)
    (cfootprint_of_vext _fa x16) _ka heads.addHead (cfootprint_of_vext _fd x16) _kd heads.divHead
    (cfootprint_of_vext _fm x16) _km heads.modHead (_of15.mono e16) (_cons15.mono e16)
    (n15r.mono e16) (_nil15.mono e16) (_list15.mono e16)
    (cfootprint_of_vext footLe x16) keptLe headLe (cfootprint_of_vext _footDec x16) _keptDec _headDec
    (_r15.mono e16) _iteEq r16 l16 choices
  have x16' := x16.trans e16'
  have y16' := (e15.trans e16).trans e16'
  have valid16 := _r11.mono (e14.trans y16')
  have tele16 : VTeles L v16' drop g K ([(pn, nat), (ph, valid)]) (tele2 S.B.P.N (S.validProp (v 0))) :=
    .snoc (_tele1n.mono (e2.trans (y14.trans y16'))) fresh
      (Nat.lt_of_lt_of_le ph2 (y14.trans y16').nextLe) valid16
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v17⟩, _, call17, _l17, _step⟩ := mbody_bind_legal l16' _step
  cases accepted
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  obtain ⟨_, auxH, _st17, e17, n17, _, _ra, _encoding⟩ := CharLhs.check (S := S) _built st14 st16' y16'
    (st0.vworld_mono world x16') (cfootprint_of_vext footAux x16') keptAux tele16 (natR.mono x16')
    valid16 (_list15.mono (e16.trans e16')) r16' l16' call17
  have _x17 := x16'.trans e17
  have y17 := (y14.trans y16').trans e17
  have y11to17 := (e14.trans y16').trans e17
  have _tele17 := _tele1n.mono (e2.trans y17)
  have to6 := ((((e7.trans e8).trans e9).trans e10).trans e11).trans y11to17
  have _succ17 := r3.mono (((e4.trans e5).trans e6).trans to6)
  have _lo17 := r4.mono ((e5.trans e6).trans to6)
  have _hi17 := r5.mono (e6.trans to6)
  have _end17 := r6.mono to6
  have _rn17 := rn.mono y17
  have _low17 := _r7.mono ((((e8.trans e9).trans e10).trans e11).trans y11to17)
  have _high17 := _r8.mono (((e9.trans e10).trans e11).trans y11to17)
  have _upper17 := _r9.mono ((e10.trans e11).trans y11to17)
  have _both17 := r10.mono (e11.trans y11to17)
  have _valid17 := valid16.mono e17
  have _count17 : v17.next.val = start.next.val + 2 := by
    rw [n17, n16', n16, _n15, _n14, _n11, _n10, _n9, _n8, _n7, _n6, _n5, _n4, _n3, _n2, n1]

resume_proof charLoopParts := by
  obtain ⟨⟨dp, v18⟩, _, call18, l18, _step⟩ := mbody_bind_legal _l17 _step
  obtain ⟨st18, e18, _n18, r18⟩ := v_app2P _st17 (cfootprint_of_vext _footDec _x17) _keptDec
    _headDec _succ17 _lo17 _l17 call18
  have x18 := _x17.trans e18
  have y18 := e18
  obtain ⟨⟨dq, v19⟩, _, call19, l19, _step⟩ := mbody_bind_legal l18 _step
  obtain ⟨st19, e19, _n19, r19⟩ := v_app2P st18 (cfootprint_of_vext _footDec x18) _keptDec
    _headDec (_hi17.mono y18) (_rn17.mono y18) l18 call19
  have x19 := x18.trans e19
  have y19 := y18.trans e19
  obtain ⟨⟨dr, v20⟩, _, call20, l20, _step⟩ := mbody_bind_legal l19 _step
  obtain ⟨st20, e20, _n20, r20⟩ := v_app2P st19 (cfootprint_of_vext _footDec x19) _keptDec
    _headDec (_succ17.mono y19) (_end17.mono y19) l19 call20
  have x20 := x19.trans e20
  have y20 := y19.trans e20
  obtain ⟨DecAnd, getDecAnd, headDecAnd⟩ := heads.decAnd
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getDecAnd.symm.trans found)
  obtain ⟨footDecAnd, keptDecAnd⟩ := closure _ _ getDecAnd
  obtain ⟨⟨fnDecAnd, v21⟩, _, call21, l21, _step⟩ := mbody_bind_legal l20 _step
  obtain ⟨st21, e21, _n21, r21⟩ := v_cP (Γ := tele1 S.B.P.N) (ps := [pn]) st20
    ⟨_rn17.1, fun p hp => Nat.lt_of_lt_of_le (_rn17.2.1 p hp) y20.nextLe⟩
    (cfootprint_of_vext footDecAnd x20) keptDecAnd headDecAnd l20 call21
  have x21 := x20.trans e21
  have y21 := y20.trans e21
  obtain ⟨DecOr, getDecOr, headDecOr⟩ := heads.decOr
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  cases Result.ok_injective (getDecOr.symm.trans found)
  obtain ⟨footDecOr, keptDecOr⟩ := closure _ _ getDecOr
  obtain ⟨⟨fnDecOr, v22⟩, _, call22, l22, _step⟩ := mbody_bind_legal l21 _step
  obtain ⟨st22, e22, _n22, r22⟩ := v_cP (Γ := tele1 S.B.P.N) (ps := [pn]) st21
    ⟨_rn17.1, fun p hp => Nat.lt_of_lt_of_le (_rn17.2.1 p hp) y21.nextLe⟩
    (cfootprint_of_vext footDecOr x21) keptDecOr headDecOr l21 call22
  have x22 := x21.trans e22
  have y22 := y21.trans e22
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨dqr, v23⟩, _, call23, l23, _step⟩ := mbody_bind_legal l22 _step
  let z : Expr L.ζ 0 1 := v 0
  obtain ⟨st23, e23, _n23, r23⟩ := v_appP (ps := [pn]) (Γ := tele1 S.B.P.N)
    (args := Array.to_slice (Array.make 4#usize ([high, upper, dq, dr]) rfl))
    (argsE := [S.leApp (S.B.P.L 0xe000) z, S.leApp (S.B.P.S z) (S.B.P.L 0x110000),
      S.decLeApp (S.B.P.L 0xe000) z, S.decLeApp (S.B.P.S z) (S.B.P.L 0x110000)]) st22 (r21.mono e22)
    (by
      simpa [Array.make, Array.to_slice] using! (List.Forall₂.cons (_high17.mono y22)
        (.cons (_upper17.mono y22) (.cons (r19.mono ((e20.trans e21).trans e22)) (.cons (r20.mono (e21.trans e22)) .nil))))) l22 call23
  have x23 := x22.trans e23
  have y23 := y22.trans e23
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨decision, v24⟩, _, call24, _l24, _step⟩ := mbody_bind_legal l23 _step
  let qProp := S.leApp (S.B.P.L 0xe000) z
  let rProp := S.leApp (S.B.P.S z) (S.B.P.L 0x110000)
  obtain ⟨_st24, e24, _n24, _r24⟩ := v_appP (ps := [pn]) (Γ := tele1 S.B.P.N)
    (args := Array.to_slice (Array.make 4#usize ([low, both, dp, dqr]) rfl))
    (argsE := [S.leApp (S.B.P.S z) (S.B.P.L 0xd800), S.andApp qProp rProp,
      S.decLeApp (S.B.P.S z) (S.B.P.L 0xd800), S.decAndApp qProp rProp
        (S.decLeApp (S.B.P.L 0xe000) z) (S.decLeApp (S.B.P.S z) (S.B.P.L 0x110000))]) st23 (r22.mono e23)
    (by
      simpa [Array.make, Array.to_slice] using! (List.Forall₂.cons (_low17.mono y23)
        (.cons (_both17.mono y23) (.cons (r18.mono ((((e19.trans e20).trans e21).trans e22).trans e23)) (.cons (r23) .nil))))) l23 call24
  have _x24 := x23.trans e24
  have _y24 := y23.trans e24
  obtain ⟨_, found, _step⟩ := mbody_bind_lift_ok _step
  have logic24 : native.Verifier.logic v24 c = .ok (some l) := _logic
  cases Result.ok_injective (logic24.symm.trans found)

resume_proof charLoopParts := by
  obtain ⟨⟨positive, v25⟩, _, call25, l25, _step⟩ := mbody_bind_legal _l24 _step
  obtain ⟨st25, e25, _n25, _r25⟩ := v_lamP (ps := [pn]) (Γ := tele1 S.B.P.N) (p := ph) (body := aux) (dE := S.validProp (v (k := 1) 0))
    (bE := ap₂ (w auxH) (v (k := 2) 0) (v (k := 2) 1)) _st24 fresh
    (_valid17.mono _y24) (_ra.mono _y24) _l24 call25
  have x25 := _x24.trans e25
  have y25 := _y24.trans e25
  have char25 := (_charR.mono x25).wkClosed (ps := [pn]) (tele1 S.B.P.N)
    _rn17.1 (fun p hp => Nat.lt_of_lt_of_le (_rn17.2.1 p hp) y25.nextLe)
  obtain ⟨⟨positiveTy, v26⟩, _, call26, _l26, _step⟩ := mbody_bind_legal l25 _step
  obtain ⟨_st26, e26, _n26, _r26⟩ := v_arrowP st25 (_valid17.mono y25) char25 l25 call26
  have _x26 := x25.trans e26
  have _y26 := y25.trans e26
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl

resume_proof charLoopParts := by
  obtain ⟨⟨okPos, v27⟩, _, call27, _l27, _step⟩ := mbody_bind_legal _l26 _step
  cases okPos
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  obtain ⟨_, _st27, e27, _n27, _positiveCheck⟩ := typed_listCheck (xs := [(pn, nat)]) (Γ := tele1 S.B.P.N)
    (ctx := Array.to_slice (Array.make 1#usize ([(pn, nat)]) rfl)) (ty := positiveTy) (e := positive)
    (T := arrow (S.validProp (v 0)) S.Ch)
    (eE := .lam (S.validProp (v 0)) (ap₂ (w auxH) (v 0) (v 1)))
    _st26 (st0.vworld_mono world _x26) rfl rfl (_tele17.mono _y26) _r26 (_r25.mono e26) _l26 call27 rfl
  have _x27 := _x26.trans e27
  have _y27 := _y26.trans e27

resume_proof charLoopParts := by
  obtain ⟨ofNat, ofSlot, ofFoot, ofKept, ofHead⟩ := _slot
  dsimp only at _step
  rw [ofSlot] at _step
  obtain ⟨_, decls, _step⟩ := mbody_bind_lift_ok _step
  change Result.ok ev.decls = _ at decls
  cases Result.ok_injective decls
  obtain ⟨found, _, readDecl, _legalMap, _step⟩ := mbody_bind_legal _l27 _step
  have table := _st27.vs.choose_spec.envOK.declsFlat
  rw [_x27.envEq, _envEq] at table
  have lookup := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl table _l27 readDecl
  cases found
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  rename_i decl
  obtain ⟨_, deref, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift, alloc.sync.Arc.deref] at deref
  cases Result.ok_injective deref
  change lookupDeclInMap ev.decls ofNat = .ok (some decl) at lookup
  rcases definitionCase decl.kind with ⟨value, hints, kind⟩ | reject
  case inr =>
    rw [reject] at _step
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  rw [kind] at _step

resume_proof charLoopParts := by
  obtain ⟨⟨opened, v28⟩, _, call28, l28, _step⟩ := mbody_bind_legal _legalMap _step
  cases opened
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  rename_i other
  have slot27 : LiteralSlot v27 drop g K L (some ofNat) List.nil D.ofNat :=
    ⟨ofNat, rfl, cfootprint_of_vext ofFoot _x27, ofKept, ofHead⟩
  have found27 : lookupDeclInMap v27.en.env.decls ofNat = .ok (some decl) := by
    rw [_x27.envEq, _envEq]
    exact lookup
  have y1to27 := (e2.trans y17).trans _y27
  obtain ⟨st28, e28, _n28, _fallback, _r28⟩ := v_open_elseP (D := D) _st27 (st0.vworld_mono world _x27)
    (StringKnownClean.of_known_eq (W := maskedNatFree start drop) _x27.knownEq _clean) slot27 found27 ⟨hints, kind⟩
    (y1to27.cells _ _ _nc) (Nat.lt_of_lt_of_le pn1 y1to27.nextLe) _legalMap call28
  have x28 := _x27.trans e28
  have y28 := _y27.trans e28
  obtain ⟨⟨invalid, v29⟩, _, call29, l29, _step⟩ := mbody_bind_legal l28 _step
  obtain ⟨st29, e29, _n29, r29⟩ := v_notP st28 (_lm.of_vext x28) (_valid17.mono y28) l28 call29
  have x29 := x28.trans e29
  have y29 := y28.trans e29
  obtain ⟨⟨negativeTy, v30⟩, _, call30, _l30, _step⟩ := mbody_bind_legal l29 _step
  have char29 := char25.mono (((e26.trans e27).trans e28).trans e29)
  obtain ⟨_st30, e30, _n30, _r30⟩ := v_arrowP st29 r29 char29 l29 call30
  have _x30 := x29.trans e30
  have _y30 := y29.trans e30
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl

finish_proof charLoopParts := by
  obtain ⟨⟨okNeg, v31⟩, _, call31, l31, _step⟩ := mbody_bind_legal _l30 _step
  cases okNeg
  case none =>
    obtain ⟨bad, _⟩ := MBody.evalWith_lift_ok _step
    cases Result.ok_injective bad
    cases done
  obtain ⟨_, st31, e31, _n31, _negativeCheck⟩ := charElseTypedP (S := S)
    _st30 (st0.vworld_mono world _x30) (_tele17.mono _y30) _r30 (_r28.mono (e29.trans e30)) _l30 call31
  have x31 := _x30.trans e31
  have y31 := _y30.trans e31
  obtain ⟨⟨ofFn, v32⟩, _, call32, l32, _step⟩ := mbody_bind_legal l31 _step
  have ofDen : DenotesHead L ofNat 0 S.charOfNat := by rw [← _ofEq]; exact ofHead
  have rn31 := _rn17.mono y31
  obtain ⟨st32, e32, _n32, r32⟩ := v_cP (ps := [pn]) (Γ := tele1 S.B.P.N) st31
    ⟨rn31.1, rn31.2.1⟩ (cfootprint_of_vext ofFoot x31) ofKept ofDen l31 call32
  have x32 := x31.trans e32
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨ofApp, v33⟩, _, call33, _l33, _step⟩ := mbody_bind_legal l32 _step
  obtain ⟨_st33, e33, _n33, _r33⟩ := v_appP (ps := [pn]) (Γ := tele1 S.B.P.N)
    (args := Array.to_slice (Array.make 1#usize ([n]) rfl)) (argsE := [v (k := 1) 0])
    st32 r32 (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (rn31.mono e32) .nil) l32 call33
  have _x33 := x32.trans e33

  obtain ⟨⟨diteFn, v34⟩, _, call34, l34, _step⟩ := mbody_bind_legal _l33 _step
  obtain ⟨st34, e34, n34, r34⟩ := v_c1P (ps := [pn]) (Γ := tele1 S.B.P.N) (k := 1#usize)
    _st33 (st0.vworld_mono world _x33) ⟨_r33.1, _r33.2.1⟩
    (cfootprint_of_vext _lm.footDite _x33) _lm.keptDite _lm.dite _l33 call34
  have x34 := _x33.trans e34
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨ofRhs, v35⟩, _, call35, l35, _step⟩ := mbody_bind_legal l34 _step
  obtain ⟨_, sl, _step⟩ := mbody_bind_lift_ok _step
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨res, final⟩, _, call36, _, finish⟩ := mbody_bind_legal l35 _step
  obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
  rw [← Result.ok_injective eq] at done
  change (res, final) = (some (), out) at done
  rw [done] at call36
  have y29to34 := (((e30.trans e31).trans e32).trans e33).trans e34
  have y25to34 := (((e26.trans e27).trans e28).trans e29).trans y29to34
  have y34 := y25.trans y25to34
  obtain ⟨_, finalState, grows, nextOut, ofNatCheck⟩ := charDiteP (S := S) (aux := auxH)
    st34 (st0.vworld_mono world x34) (_tele17.mono y34) heads.diteEq r34 (char29.mono y29to34)
    (_valid17.mono y34) (_r24.mono (e25.trans y25to34)) (_r25.mono y25to34)
    (_r28.mono (e29.trans y29to34)) (_r33.mono e34) l34 call35 l35 call36
  refine ⟨_, auxH, _fallback, finalState, x34.trans grows, ?_,
    _encoding, _positiveCheck, _negativeCheck, ofNatCheck⟩
  rw [nextOut, n34, _n33, _n32, _n31, _n30, _n29, _n28, _n27, _n26, _n25, _n24, _n23, _n22, _n21, _n20, _n19, _n18, _count17]

/-- A successful character verifier allocates two holes per arithmetic check,
then one each for the code point and its validity witness. The two expressions
read from the implementation complete the character schemas. -/
theorem verifier_char_schemas_soundP {L : LogicalWorld} {S : Utf8Sem L.E} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {o : Option InputId} {q rest : Cursor pureSignature}
  {start out : native.Verifier} {ev : env.Environment} {k : nbe.Known}
  {c : native.Closure} {b : native.literals.Bytes} {ch add div mod : U32}
    {l : native.Logic} {D : CharTerms L.E S.B.P}
    (st0 : VState G Δ start) (world : VWorld start drop g K L S.B.P (some S.Bl))
    (envEq : start.en.env = ev) (clean : StringKnownClean (maskedNatFree start drop) drop)
    (slot : LiteralSlot start drop g K L k.char_of_nat List.nil D.ofNat) (ofEq : D.ofNat = S.charOfNat)
    (closure : ClosureInFootprint start drop g K c) (heads : CharHelpers L S c add div mod)
    (logic : native.Verifier.logic start c = .ok (some l)) (lm : LogicMatch start drop g K L l S.L)
    (charR : VRead L start drop g K List.nil .nil ch S.charTy)
    (listR : VRead L start drop g K List.nil .nil b.list S.B.listU8)
    (ofR : VRead L start drop g K List.nil .nil b.of_nat S.B.u8OfNat)
    (nilR : VRead L start drop g K List.nil .nil b.nil S.B.nilU8)
    (consR : VRead L start drop g K List.nil .nil b.cons S.B.consU8)
    (bound : start.next.val + 8 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.char_schemas start ev k c b ch
           body.eval body.entry q = .ok ((some (), out), rest)) :
    ∃ G' auxH fallback, VState G' Δ out ∧ VExt start out ∧ out.next.val = start.next.val + 8 ∧
      CharCongruence S.B.P S.addOp ∧ CharCongruence S.B.P S.divOp ∧ CharCongruence S.B.P S.modOp ∧
      CharChecks { S with charOfNatAux := auxH, elseFn := fallback } := by
  obtain ⟨_, mid, nat, cursor, st, ext, count, natR, ca, cd, cm, legal, tail⟩ :=
    charCongruences st0 world closure heads.addGet heads.addHead heads.divGet heads.divHead
      heads.modGet heads.modHead (by omega) l0 run
  have helpers : ClosureInFootprint mid drop g K c := by
    intro text n get
    obtain ⟨foot, kept⟩ := closure _ _ get
    exact ⟨cfootprint_of_vext foot ext, kept⟩
  have slot' : LiteralSlot mid drop g K L k.char_of_nat List.nil D.ofNat := by
    obtain ⟨n, eq, foot, kept, head⟩ := slot
    exact ⟨n, eq, cfootprint_of_vext foot ext, kept, head⟩
  obtain ⟨G', a, e, final, grows, next, checks⟩ :=
    charLoopParts (D := D) st (st0.vworld_mono world ext) (ext.envEq.trans envEq)
      (StringKnownClean.of_known_eq (W := maskedNatFree start drop) ext.knownEq clean) slot' ofEq helpers heads logic
      (lm.of_vext ext) natR (charR.mono ext) (listR.mono ext) (ofR.mono ext)
      (nilR.mono ext) (consR.mono ext) (by omega) legal tail
  exact ⟨G', a, e, final, ext.trans grows, by rw [next, count], ca, cd, cm, checks⟩

end Layered.Stateful.Native
