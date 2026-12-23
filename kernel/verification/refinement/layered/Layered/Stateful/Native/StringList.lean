import Layered.Stateful.Native.StringSlots
import Layered.Stateful.Native.StringListHeads

/-! Interpretation of the projection of String.ofList, flat-map equations
and append equations checked in the native list verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Check
open Model.Native

namespace Layered.Stateful.Native

structure StringListChecks {ζ : Sigs} {E : Env ζ} (B : ByteTerms E) (D : CharTerms E B.P)
    (flat encode append : Expr ζ 0 0) : Prop where
  flatMapNil : ClosedCheck E tele0 B.U8L
    (.app (w flat) (w (.app D.nil D.char))) (w B.nilU8)
  flatMapCons : ClosedCheck E (tele2 D.char (w (.app D.list D.char))) B.U8L
    (.app (w flat) (ap₂ (w (.app D.cons D.char)) (v 0) (v 1)))
    (ap₂ (w append) (.app (w encode) (v 0)) (.app (w flat) (v 1)))
  utf8CharTy : ClosedCheck E (tele1 D.char) B.U8L
    (.app (w encode) (v 0)) (.app (w encode) (v 0))
  appendTy : ClosedCheck E (tele2 B.U8L B.U8L) B.U8L
    (ap₂ (w append) (v 0) (v 1)) (ap₂ (w append) (v 0) (v 1))
  appendNil : ClosedCheck E (tele1 B.U8L) B.U8L
    (ap₂ (w append) (w B.nilU8) (v 0)) (v 0)
  appendCons : ClosedCheck E (tele3 B.U8 B.U8L B.U8L) B.U8L
    (ap₂ (w append) (ap₂ (w B.consU8) (v 0) (v 1)) (v 2))
    (ap₂ (w B.consU8) (v 0) (ap₂ (w append) (v 1) (v 2)))

open scoped Model.ProofParts

start_proof verifier_string_list_parts {v out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {B : ByteTerms L.E} {D : CharTerms L.E B.P} {Bl : Option (Bools L.E)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {k : nbe.Known} {c : native.Closure} {b : native.literals.Bytes}
    {bytes ch nStr nf ne na : U32} {byteTy flatH encodeH appendH : Expr L.ζ 0 0}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts} {ctor : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {occ : Occurrence} {dec : IndBlockDecor L.E η}
    {u : Metalean.Level 0}
    (st0 : VState G Δ v) (world : VWorld v S g K L B.P Bl)
    (slots : CharSlots v S g K L D k) (closure : ClosureInFootprint v S g K c)
    (br : BytesRead v S g K L B ([]) .nil b)
    (_byteRead : VRead L v S g K ([]) .nil bytes byteTy) (charRead : VRead L v S g K ([]) .nil ch D.char)
    (level0 : ι.nlevels = 0) (params : ι.nparams = 0)
    (str : k.string = some nStr) (res : L.B.resolve nStr = some occ)
    (_coord : L.B.coord occ = some (.ind η so)) (_decor : L.B.indDecor η = some dec)
    (_unique : ∀ c', c' = ctor) (lt : 0 < ι.allCtorArity (.inl so) ctor)
    (_read : denoteCoord L.E L.B (.ind η so) List.nil = some D.str)
    (_proj : GenericProjOK L.E η (Head.here.map L.pre.sigs) so ctor hi
      (fun i => Fin.elim0 (i.cast level0)) u (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩)))
    (getF : c.get (toStr "List.flatMap") = .ok (some nf))
    (getE : c.get (toStr "String.utf8EncodeChar") = .ok (some ne))
    (getA : c.get (toStr "List.append") = .ok (some na))
    (flatSlot : LiteralSlot v S g K L (some nf) ([.zero, .zero]) flatH)
    (encodeHead : DenotesHead L ne 0 encodeH)
    (appendSlot : LiteralSlot v S g K L (some na) ([.zero]) appendH)
    (_next : v.next.val + 5 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (_run : let body := Twin.Body.Kernel.native.literals.Verifier.string_list_schemas v k c b bytes ch
           body.eval body.entry q = .ok ((some (), out), rest)) :
    let flat := Expr.app (ap₂ flatH D.char B.u8) encodeH
    let append := Expr.app appendH B.u8
    ∃ G', VState G' Δ out ∧ VExt v out ∧ out.next.val = v.next.val + 5 ∧
      StringListChecks B D flat encodeH append ∧
      ClosedCheck L.E (tele1 (.app D.list D.char)) (w byteTy)
        (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so ctor hi
          (fun i => Fin.elim0 (i.cast level0)) u (fun i => Fin.elim0 (i.cast params))
          (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩))
          (.app (w D.ofList) (Model.Native.v 0)))
        (ByteHeads.pack B (.app (w flat) (Model.Native.v 0))) := by
  intro flat append
  obtain ⟨listN, listSlot, listFoot, listKept, listHead⟩ := slots.list
  obtain ⟨nilN, nilSlot, nilFoot, nilKept, nilHead⟩ := slots.nil
  obtain ⟨consN, consSlot, consFoot, consKept, consHead⟩ := slots.cons
  obtain ⟨olN, olSlot, olFoot, olKept, olHead⟩ := slots.ofList
  obtain ⟨_, strSlot, strFoot, strKept, _⟩ := slots.str
  obtain rfl := Option.some.inj (strSlot.symm.trans str)
  obtain ⟨_, eqF, flatFoot, flatKept, flatHead⟩ := flatSlot
  obtain rfl := Option.some.inj eqF
  obtain ⟨_, eqA, appendFoot, appendKept, appendHead⟩ := appendSlot
  obtain rfl := Option.some.inj eqA
  obtain ⟨encodeFoot, encodeKept⟩ := closure _ _ getE
  have zero : L.srcLevels 0 = some .Zero := by rw [world.srcLevels]; exact st0.levelZero
  have univ : UnivDenotes L.srcLevels List.nil List.nodup_nil 0#u32 .zero :=
    ⟨.zero, .zero zero, rfl⟩
  have one : List.Forall₂ (UnivDenotes L.srcLevels List.nil List.nodup_nil)
      (Array.to_slice (Array.make 1#usize ([0#u32]) rfl)).val ([.zero]) := .cons univ .nil
  have two : List.Forall₂ (UnivDenotes L.srcLevels List.nil List.nodup_nil)
      (Array.to_slice (Array.repeat 2#usize 0#u32)).val ([.zero, .zero]) :=
    .cons univ (.cons univ .nil)
  dsimp only at _run
  rw [Twin.Body.Kernel.native.literals.Verifier.string_list_schemas.eq_body] at _run
  dsimp only at _run
  rw [listSlot, nilSlot, consSlot, olSlot, str] at _run
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨listFn, t1⟩, _, call1, l1, _run⟩ := body_bind_legal l0 _run
  obtain ⟨st1, e1, r1⟩ := v_constantP (L := L) (ps := []) (Γ := .nil) (h := D.list)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) st0 ⟨by simp, by simp⟩
    listFoot listKept one listHead l0 call1
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨chars, v2⟩, _, call2, l2, _run⟩ := body_bind_legal l1 _run
  obtain ⟨st2, e2, _n2, _r2⟩ := v_specializeP (fE := D.list) (a := D.char)
    (result := .app D.list D.char) st1 r1 (charRead.mono e1) rfl l1 call2
  have x2 := e1.trans e2
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilFn, t3⟩, _, call3, l3, _run⟩ := body_bind_legal l2 _run
  obtain ⟨st3, e3, r3⟩ := v_constantP (L := L) (ps := []) (Γ := .nil) (h := D.nil)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) st2 ⟨by simp, by simp⟩
    (cfootprint_of_vext nilFoot x2) nilKept one nilHead l2 call3
  have x3 := x2.trans e3
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilCh, v4⟩, _, call4, l4, _run⟩ := body_bind_legal l3 _run
  obtain ⟨st4, e4, _n4, _r4⟩ := v_specializeP (fE := D.nil) (a := D.char)
    (result := .app D.nil D.char) st3 r3 (charRead.mono x3) rfl l3 call4
  have x4 := x3.trans e4
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨consFn, t5⟩, _, call5, l5, _run⟩ := body_bind_legal l4 _run
  obtain ⟨st5, e5, _r5⟩ := v_constantP (L := L) (ps := []) (Γ := .nil) (h := D.cons)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) st4 ⟨by simp, by simp⟩
    (cfootprint_of_vext consFoot x4) consKept one consHead l4 call5
  have x5 := x4.trans e5
  obtain ⟨_, found, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective (getF.symm.trans found)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨flatFn, t6⟩, _, call6, l6, _run⟩ := body_bind_legal l5 _run
  obtain ⟨st6, e6, r6⟩ := v_constantP (L := L) (ps := []) (Γ := .nil) (h := flatH)
    (us := Array.to_slice (Array.repeat 2#usize 0#u32)) st5 ⟨by simp, by simp⟩
    (cfootprint_of_vext flatFoot x5) flatKept two flatHead l5 call6
  have x6 := x5.trans e6
  obtain ⟨_, found, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective (getE.symm.trans found)
  obtain ⟨⟨encode, v7⟩, _, call7, l7, _run⟩ := body_bind_legal l6 _run
  obtain ⟨st7, e7, _n7, r7⟩ := v_cP (ps := []) (Γ := .nil) st6 ⟨by simp, by simp⟩
    (cfootprint_of_vext encodeFoot x6) encodeKept encodeHead l6 call7
  have x7 := x6.trans e7
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨flatFnCh, v8⟩, _, call8, l8, _run⟩ := body_bind_legal l7 _run
  obtain ⟨st8, e8, _n8, _r8⟩ := v_appP (args := Array.to_slice (Array.make 3#usize ([ch, b.byte, encode]) rfl))
    (argsE := [D.char, B.u8, encodeH]) st7 (r6.mono e7)
    (by simpa [Array.make, Array.to_slice] using!
        List.Forall₂.cons (charRead.mono x7) (.cons (br.byte.mono x7) (.cons r7 .nil))) l7 call8
  have x8 := x7.trans e8
  obtain ⟨_, found, _run⟩ := body_bind_lift_ok _run
  cases Result.ok_injective (getA.symm.trans found)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨appendFn, t9⟩, _, call9, l9, _run⟩ := body_bind_legal l8 _run
  obtain ⟨st9, e9, r9⟩ := v_constantP (L := L) (ps := []) (Γ := .nil) (h := appendH)
    (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl)) st8 ⟨by simp, by simp⟩
    (cfootprint_of_vext appendFoot x8) appendKept one appendHead l8 call9
  have x9 := x8.trans e9
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨appendB, v10⟩, _, call10, _l10, _run⟩ := body_bind_legal l9 _run
  obtain ⟨_st10, e10, _n10, _r10⟩ := v_specializeP (fE := appendH) (a := B.u8)
    (result := append) st9 r9 (br.byte.mono x9) rfl l9 call10
  have _x10 := x9.trans e10

resume_proof verifier_string_list_parts := by
  obtain ⟨⟨⟨pxs, xs⟩, v11⟩, _, call11, l11, _run⟩ := body_bind_legal _l10 _run
  have start : v10.next = v.next := by rw [_n10, _n8, _n7, _n4, _n2]
  obtain ⟨st11, e11, _, _, _n11, pxs11, r11⟩ :=
    v_holeP (L := L) (S_drop := S) (g := g) (K₀ := K) (ps := []) (Γ := .nil)
      (D := .app D.list D.char) _st10 ⟨by simp, by simp⟩ (by rw [start]; omega) _l10 call11
  have _xsCell := holeCell _st10 _l10 call11
  have ids11 : ∀ p ∈ [pxs], p.val < v11.next.val := by simpa using pxs11
  have y11 := (e9.trans e10).trans e11
  have x11 := x8.trans y11
  have chars11 := _r2.mono ((((((e3.trans e4).trans e5).trans e6).trans e7).trans e8).trans y11)
  have flat11 : VRead L v11 S g K ([]) .nil flatFnCh flat := _r8.mono y11
  have flat1 := flat11.wkClosed (ps := [pxs]) (tele1 (.app D.list D.char)) (by simp) ids11
  have tele11 : VTeles L v11 S g K ([(pxs, chars)]) (tele1 (.app D.list D.char)) :=
    .snoc .nil (by simp) pxs11 chars11
  obtain ⟨⟨ol, v12⟩, _, call12, l12, _run⟩ := body_bind_legal l11 _run
  obtain ⟨st12, e12, _n12, r12⟩ := v_cP (ps := [pxs]) (Γ := tele1 (.app D.list D.char))
    (L := L) (h := D.ofList) st11 ⟨by simp, ids11⟩ (cfootprint_of_vext olFoot x11)
    olKept olHead l11 call12
  have x12 := x11.trans e12
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨major, v13⟩, _, call13, l13, _run⟩ := body_bind_legal l12 _run
  obtain ⟨st13, e13, _n13, r13⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([xs]) rfl))
    (argsE := [(Model.Native.v (k := 1) 0 (by decide))]) st12 r12
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (r11.mono e12) .nil) l12 call13
  have x13 := x12.trans e13
  obtain ⟨⟨lhs0, t14⟩, _, call14, l14, _run⟩ := body_bind_legal l13 _run
  have typed := ofListMajor hi params level0 _read D.listTy D.ofListTy
  obtain ⟨st14, e14, r14⟩ := v_proj_zero st13 r13 typed
    (cfootprint_of_vext strFoot x13) strKept res _coord _decor _unique lt _proj
    (Leap.Host.Transfer.term.Terms.node_src st13.storeOK.terms.store st13.levelsWF.mem l13 call14)
  have y14 := (e12.trans e13).trans e14
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨tail, v15⟩, _, call15, l15, _run⟩ := body_bind_legal l14 _run
  obtain ⟨st15, e15, _n15, _, spine15⟩ := v_app_spine (args := Array.to_slice (Array.make 1#usize ([xs]) rfl))
    st14 (VRead.lt st14 (flat1.mono y14))
    (by simpa [Array.make, Array.to_slice] using VRead.lt st14 (r11.mono y14))
    (verifier_app_srcP st14.storeOK st14.levelsWF l14 call15)
  have y15 := y14.trans e15
  have tail1 : VRead L v15 S g K ([pxs]) (tele1 (.app D.list D.char)) tail
      (.app (w flat) (Model.Native.v (k := 1) 0)) :=
    VReading.of_apps (L := L) (ps := [pxs]) (Γ := tele1 (.app D.list D.char))
        (argsE := [Model.Native.v (k := 1) 0 (by decide)]) spine15
      (flat1.mono y15) (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (r11.mono y15) .nil)
  have arr1 := (br.array.mono x11).wkClosed (ps := [pxs]) (tele1 (.app D.list D.char)) (by simp) ids11
  have mk1 := (br.byteMk.mono x11).wkClosed (ps := [pxs]) (tele1 (.app D.list D.char)) (by simp) ids11
  obtain ⟨⟨rhs0, v16⟩, _, call16, l16, _run⟩ := body_bind_legal l15 _run
  obtain ⟨st16, e16, _n16, r16⟩ := v_pack_bytesP (B := B) st15
    (arr1.mono y15) (mk1.mono y15) tail1 l15 call16
  have y16 := y15.trans e16
  have x16 := x11.trans y16
  have ty1 := (_byteRead.mono x11).wkClosed (ps := [pxs]) (tele1 (.app D.list D.char)) (by simp) ids11
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v17⟩, _, call17, _l17, _run⟩ := body_bind_legal l16 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, _st17, e17, _n17, _projection⟩ := holds_listCheck (use := .close)
    (Γ := tele1 (.app D.list D.char)) (T := w byteTy)
    (lhsE := canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so ctor hi
      (fun i => Fin.elim0 (i.cast level0)) u (fun i => Fin.elim0 (i.cast params))
      (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩))
      (.app (w D.ofList) (Model.Native.v (k := 1) 0)))
    (rhsE := ByteHeads.pack B (.app (w flat) (Model.Native.v (k := 1) 0)))
    st16 (st0.vworld_mono world x16) rfl rfl (tele11.mono y16)
    (VRead.forClose (ty1.mono y16)) (r14.mono (e15.trans e16)) (VRead.forClose r16) l16 call17 rfl
  have y17 := y16.trans e17
  have _x17 := x11.trans y17

resume_proof verifier_string_list_parts := by
  have nil17 := _r4.mono (((((e5.trans e6).trans e7).trans e8).trans y11).trans y17)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilLhs, v18⟩, _, call18, l18, _run⟩ := body_bind_legal _l17 _run
  obtain ⟨st18, e18, n18, r18⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([nilCh]) rfl))
    (argsE := [.app D.nil D.char]) _st17 (flat11.mono y17)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons nil17 .nil) _l17 call18
  have x18 := _x17.trans e18
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v19⟩, _, call19, l19, _run⟩ := body_bind_legal l18 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, st19, e19, n19, _flatNil⟩ := holds_listCheck (xs := []) (Γ := tele0)
    (T := B.U8L) (lhsE := .app flat (.app D.nil D.char)) (rhsE := B.nilU8)
    st18 (st0.vworld_mono world x18) rfl rfl .nil (br.list.mono x18) r18 (br.nil.mono x18) l18 call19 rfl
  have x19 := x18.trans e19
  have next19 : v19.next.val = v.next.val + 1 := by rw [n19, n18, _n17, _n16, _n15, _n13, _n12, _n11, start]
  obtain ⟨⟨⟨pchVar, chVar⟩, v20⟩, _, call20, l20, _run⟩ := body_bind_legal l19 _run
  obtain ⟨st20, e20, pcEq, _, _n20, pc20, r20⟩ :=
    v_holeP (L := L) (S_drop := S) (g := g) (K₀ := K) (ps := []) (Γ := .nil)
      (D := D.char) st19 ⟨by simp, by simp⟩ (by rw [next19]; omega) l19 call20
  have y19 := (y17.trans e18).trans e19
  have pxs19 := Nat.lt_of_lt_of_le pxs11 y19.nextLe
  have ne : pchVar ≠ pxs := by rw [pcEq]; exact fun h => Nat.lt_irrefl _ (h ▸ pxs19)
  have x20 := x19.trans e20
  have y20 := y19.trans e20
  have pxs20 := Nat.lt_of_lt_of_le pxs19 e20.nextLe
  have ids20 : [pchVar, pxs].Nodup ∧ ∀ z ∈ [pchVar, pxs], z.val < v20.next.val := by
    simp [ne, pc20, pxs20]
  have chars20 := chars11.mono y20
  have ch20 := charRead.mono x20
  have tele20 : VTeles L v20 S g K ([(pchVar, ch)]) (tele1 D.char) :=
    .snoc .nil (by simp) pc20 ch20
  have _tele2c : VTeles L v20 S g K ([(pchVar, ch), (pxs, chars)])
      (tele2 D.char (w (.app D.list D.char))) :=
    .snoc tele20 (by simp [Ne.symm ne]) pxs20 (VRead.wk chars20 (by simp) pc20)
  have _chVar2 : VRead L v20 S g K ([pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) chVar
      (Model.Native.v (k := 2) 0) := VRead.wk r20 (by simp [Ne.symm ne]) pxs20
  have xs2 := readHoleAt (L := L) (S_drop := S) (g := g) (K₀ := K) (v := v20)
    (ps := [pchVar, pxs]) (Γ := tele2 D.char (w (.app D.list D.char))) (j := ⟨1, by simp⟩)
    (y20.cells _ _ _xsCell) ids20 (by simp [placeholderMap, Ne.symm ne])
  have flat2 := (flat11.mono y20).wkClosed (ps := [pchVar, pxs])
    (tele2 D.char (w (.app D.list D.char))) ids20.1 ids20.2
  have _tail2 : VRead L v20 S g K ([pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) tail
      (.app (w flat) (Model.Native.v (k := 2) 1)) :=
    VReading.of_apps (L := L) (ps := [pchVar, pxs]) (argsE := [Model.Native.v (k := 2) 1 (by decide)])
      (verifier_apps_mono (((((e16.trans e17).trans e18).trans e19).trans e20).cells) spine15)
      flat2 (.cons xs2 .nil)
  have enc20 := r7.mono ((e8.trans y11).trans y20)
  have enc1 := enc20.wkClosed (ps := [pchVar]) (tele1 D.char) (by simp) (by simpa using pc20)
  have list20 := br.list.mono x20
  have list1 := list20.wkClosed (ps := [pchVar]) (tele1 D.char) (by simp) (by simpa using pc20)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨encoded, v21⟩, _, call21, l21, _run⟩ := body_bind_legal l20 _run
  obtain ⟨st21, e21, _n21, r21⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([chVar]) rfl))
    (argsE := [(Model.Native.v (k := 1) 0 (by decide))]) st20 enc1
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons r20 .nil) l20 call21
  have x21 := x20.trans e21
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v22⟩, _, call22, _l22, _run⟩ := body_bind_legal l21 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, _st22, e22, _n22, _encTy⟩ := typed_listCheck (Γ := tele1 D.char)
    (T := B.U8L) (eE := .app (w encodeH) (Model.Native.v (k := 1) 0))
    st21 (st0.vworld_mono world x21) rfl rfl (tele20.mono e21)
    (list1.mono e21) r21 l21 call22 rfl
  have _x22 := x21.trans e22
  have _z22 := e21.trans e22

resume_proof verifier_string_list_parts := by
  have pc21 := Nat.lt_of_lt_of_le pxs20 e21.nextLe
  have enc2 : VRead L v21 S g K ([pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) encoded
      (.app (w encodeH) (Model.Native.v (k := 2) 0)) := by
    exact VRead.wk (D := w (.app D.list D.char)) r21 (p := pxs) (by simp [Ne.symm ne]) pc21
  have cons20 := _r5.mono ((((e6.trans e7).trans e8).trans y11).trans y20)
  have cons2 := cons20.wkClosed (ps := [pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) ids20.1 ids20.2
  have char2 := ch20.wkClosed (ps := [pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) ids20.1 ids20.2
  have append2 := (_r10.mono (e11.trans y20)).wkClosed (ps := [pchVar, pxs])
    (tele2 D.char (w (.app D.list D.char))) ids20.1 ids20.2
  have list2 := list20.wkClosed (ps := [pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) ids20.1 ids20.2
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨cs, v23⟩, _, call23, l23, _run⟩ := body_bind_legal _l22 _run
  obtain ⟨st23, e23, n23, r23⟩ := v_appP (args := Array.to_slice (Array.make 3#usize ([ch, chVar, xs]) rfl))
    (argsE := [w D.char, (Model.Native.v (k := 2) 0 (by decide)), (Model.Native.v (k := 2) 1 (by decide))]) _st22 (cons2.mono _z22)
    (by simpa [Array.make, Array.to_slice] using!
        List.Forall₂.cons (char2.mono _z22) (.cons (_chVar2.mono _z22) (.cons (xs2.mono _z22) .nil))) _l22 call23
  have x23 := _x22.trans e23
  have z23 := _z22.trans e23
  have csRead : VRead L v23 S g K ([pchVar, pxs]) (tele2 D.char (w (.app D.list D.char))) cs
      (ap₂ (w (.app D.cons D.char)) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)) := by
    rw [Model.Native.w, Expr.wkClosed_app]
    exact r23
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨consLhs, v24⟩, _, call24, l24, _run⟩ := body_bind_legal l23 _run
  obtain ⟨st24, e24, n24, r24⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([cs]) rfl))
    (argsE := [ap₂ (w (.app D.cons D.char)) (Model.Native.v (k := 2) 0 (by decide)) (Model.Native.v (k := 2) 1 (by decide))])
        st23 (flat2.mono z23)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons csRead .nil) l23 call24
  have x24 := x23.trans e24
  have z24 := z23.trans e24
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨consRhs, v25⟩, _, call25, l25, _run⟩ := body_bind_legal l24 _run
  obtain ⟨st25, e25, n25, r25⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([encoded, tail]) rfl))
    (argsE := [.app (w encodeH) (Model.Native.v (k := 2) 0 (by decide)), .app (w flat) (Model.Native.v (k := 2) 1 (by decide))])
        st24 (append2.mono z24)
    (by simpa [Array.make, Array.to_slice] using!
        List.Forall₂.cons (enc2.mono ((e22.trans e23).trans e24)) (.cons (_tail2.mono z24) .nil)) l24 call25
  have x25 := x24.trans e25
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v26⟩, _, call26, _l26, _run⟩ := body_bind_legal l25 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  have z25 := z24.trans e25
  obtain ⟨_, _st26, e26, n26, _flatCons⟩ := holds_listCheck
    (Γ := tele2 D.char (w (.app D.list D.char))) (T := B.U8L)
    (lhsE := .app (w flat) (ap₂ (w (.app D.cons D.char)) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (w append) (.app (w encodeH) (Model.Native.v (k := 2) 0)) (.app (w flat) (Model.Native.v (k := 2) 1)))
    st25 (st0.vworld_mono world x25) rfl rfl (_tele2c.mono z25)
    (list2.mono z25) (r24.mono e25) r25 l25 call26 rfl
  have _x26 := x25.trans e26
  have _next26 : v26.next.val = v.next.val + 2 := by rw [n26, n25, n24, n23, _n22, _n21, _n20, next19]

resume_proof verifier_string_list_parts := by
  obtain ⟨⟨⟨px, x⟩, v27⟩, _, call27, l27, _run⟩ := body_bind_legal _l26 _run
  obtain ⟨st27, e27, _, _, n27, px27, _r27⟩ :=
    v_holeP (L := L) (S_drop := S) (g := g) (K₀ := K) (ps := []) (Γ := .nil)
      (D := B.U8) _st26 ⟨by simp, by simp⟩ (by rw [_next26]; omega) _l26 call27
  obtain ⟨⟨⟨pa, a⟩, v28⟩, _, call28, l28, _run⟩ := body_bind_legal l27 _run
  obtain ⟨st28, e28, paEq, _, n28, pa28, _r28⟩ :=
    v_holeP (L := L) (S_drop := S) (g := g) (K₀ := K) (ps := []) (Γ := .nil)
      (D := B.U8L) st27 ⟨by simp, by simp⟩ (by rw [n27, _next26]; omega) l27 call28
  have _aCell := holeCell st27 l27 call28
  obtain ⟨⟨⟨pys, ys⟩, v29⟩, _, call29, _l29, _run⟩ := body_bind_legal l28 _run
  obtain ⟨_st29, e29, pyEq, fresh, _n29, py29, _r29⟩ :=
    v_holeP (L := L) (S_drop := S) (g := g) (K₀ := K) (ps := [pa]) (Γ := tele1 B.U8L)
      (D := B.U8L) st28 ⟨by simp, by simpa using pa28⟩ (by rw [n28, n27, _next26]; exact _next) l28 call29
  have _ysCell := holeCell st28 l28 call29
  have done := (e27.trans e28).trans e29
  have _x29 := _x26.trans done
  have px28 := Nat.lt_of_lt_of_le px27 e28.nextLe
  have px29 := Nat.lt_of_lt_of_le px28 e29.nextLe
  have pa29 := Nat.lt_of_lt_of_le pa28 e29.nextLe
  have ax : pa ≠ px := by rw [paEq]; exact fun h => Nat.lt_irrefl _ (h ▸ px27)
  have yx : pys ≠ px := by rw [pyEq]; exact fun h => Nat.lt_irrefl _ (h ▸ px28)
  have ya : pys ≠ pa := by simpa using fresh
  have _ids2 : [pa, pys].Nodup ∧ ∀ z ∈ [pa, pys], z.val < v29.next.val := by
    simp [Ne.symm ya, pa29, py29]
  have _ids3 : [px, pa, pys].Nodup ∧ ∀ z ∈ [px, pa, pys], z.val < v29.next.val := by
    simp [Ne.symm ax, Ne.symm yx, Ne.symm ya, px29, pa29, py29]

resume_proof verifier_string_list_parts := by
  have app29 := _r10.mono (((e11.trans y20).trans (z25.trans e26)).trans done)
  have br29 := br.mono _x29
  have teleA : VTeles L v29 S g K ([(pa, b.list), (pys, b.list)]) (tele2 B.U8L B.U8L) :=
    .snoc (.snoc .nil (by simp) pa29 br29.list) fresh py29 (VRead.wk br29.list (by simp) pa29)
  have a2 : VRead L v29 S g K ([pa, pys]) (tele2 B.U8L B.U8L) a (Model.Native.v (k := 2) 0) :=
    VRead.wk (_r28.mono e29) fresh py29
  have app2 := app29.wkClosed (ps := [pa, pys]) (tele2 B.U8L B.U8L) _ids2.1 _ids2.2
  have u8l2 := br29.list.wkClosed (ps := [pa, pys]) (tele2 B.U8L B.U8L) _ids2.1 _ids2.2
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨appVal, v30⟩, _, call30, l30, _run⟩ := body_bind_legal _l29 _run
  obtain ⟨st30, e30, _n30, _, spine30⟩ := v_app_spine (args := Array.to_slice (Array.make 2#usize ([a, ys]) rfl))
    _st29 (VRead.lt _st29 app2)
    (fun z hz => by
      have hz : z = a ∨ z = ys := by simpa [Array.make, Array.to_slice] using hz
      rcases hz with rfl | rfl
      · exact VRead.lt _st29 a2
      · exact VRead.lt _st29 _r29)
    (verifier_app_srcP _st29.storeOK _st29.levelsWF _l29 call30)
  have x30 := _x29.trans e30
  have appRead2 : VRead L v30 S g K ([pa, pys]) (tele2 B.U8L B.U8L) appVal
      (ap₂ (w append) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)) :=
    VReading.of_apps (L := L) (ps := [pa, pys])
        (argsE := [Model.Native.v (k := 2) 0 (by decide), Model.Native.v (k := 2) 1 (by decide)])
      spine30 (app2.mono e30)
        (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (a2.mono e30) (.cons (_r29.mono e30) .nil))
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v31⟩, _, call31, l31, _run⟩ := body_bind_legal l30 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, st31, e31, _n31, _appTy⟩ := typed_listCheck (Γ := tele2 B.U8L B.U8L) (T := B.U8L)
    (eE := ap₂ (w append) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))
    st30 (st0.vworld_mono world x30) rfl rfl (teleA.mono e30) (u8l2.mono e30) appRead2 l30 call31 rfl
  have x31 := x30.trans e31
  have w31 := e30.trans e31
  have onlyY : [pys].Nodup ∧ ∀ z ∈ [pys], z.val < v29.next.val := by simp [py29]
  have ys1 := readHoleAt (L := L) (S_drop := S) (g := g) (K₀ := K) (v := v29)
    (ps := [pys]) (Γ := tele1 B.U8L) (j := ⟨0, by simp⟩) _ysCell onlyY (by simp [placeholderMap])
  have teleY : VTeles L v29 S g K ([(pys, b.list)]) (tele1 B.U8L) := .snoc .nil (by simp) py29 br29.list
  have app1 := app29.wkClosed (ps := [pys]) (tele1 B.U8L) onlyY.1 onlyY.2
  have nil1 := br29.nil.wkClosed (ps := [pys]) (tele1 B.U8L) onlyY.1 onlyY.2
  have u8l1 := br29.list.wkClosed (ps := [pys]) (tele1 B.U8L) onlyY.1 onlyY.2
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨emptyApp, v32⟩, _, call32, l32, _run⟩ := body_bind_legal l31 _run
  obtain ⟨st32, e32, _n32, r32⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([b.nil, ys]) rfl))
    (argsE := [w B.nilU8, (Model.Native.v (k := 1) 0 (by decide))]) st31 (app1.mono w31)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (nil1.mono w31) (.cons (ys1.mono w31) .nil)) l31 call32
  have x32 := x31.trans e32
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v33⟩, _, call33, _l33, _run⟩ := body_bind_legal l32 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  have w32 := w31.trans e32
  obtain ⟨_, _st33, e33, _n33, _appNil⟩ := holds_listCheck (Γ := tele1 B.U8L) (T := B.U8L)
    (lhsE := ap₂ (w append) (w B.nilU8) (Model.Native.v (k := 1) 0)) (rhsE := Model.Native.v (k := 1) 0)
    st32 (st0.vworld_mono world x32) rfl rfl (teleY.mono w32)
    (u8l1.mono w32) r32 (ys1.mono w32) l32 call33 rfl
  have _x33 := x32.trans e33
  have _w33 := w32.trans e33

finish_proof verifier_string_list_parts := by
  have x2r : VRead L v29 S g K ([px, pa]) (tele2 B.U8 B.U8L) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (_r27.mono (e28.trans e29)) (by simp [ax]) pa29
  have x3r : VRead L v29 S g K ([px, pa, pys]) (tele3 B.U8 B.U8L B.U8L) x (Model.Native.v (k := 3) 0) :=
    VRead.wk x2r (by simp [yx, ya]) py29
  have a3 := readHoleAt (L := L) (S_drop := S) (g := g) (K₀ := K) (v := v29)
    (ps := [px, pa, pys]) (Γ := tele3 B.U8 B.U8L B.U8L) (j := ⟨1, by simp⟩)
    (e29.cells _ _ _aCell) _ids3 (by simp [placeholderMap, ax])
  have ys3 := readHoleAt (L := L) (S_drop := S) (g := g) (K₀ := K) (v := v29)
    (ps := [px, pa, pys]) (Γ := tele3 B.U8 B.U8L B.U8L) (j := ⟨2, by simp⟩)
    _ysCell _ids3 (by simp [placeholderMap, yx, ya])
  have app3 := app29.wkClosed (ps := [px, pa, pys]) (tele3 B.U8 B.U8L B.U8L) _ids3.1 _ids3.2
  have cons3 := br29.cons.wkClosed (ps := [px, pa, pys]) (tele3 B.U8 B.U8L B.U8L) _ids3.1 _ids3.2
  have u8l3 := br29.list.wkClosed (ps := [px, pa, pys]) (tele3 B.U8 B.U8L B.U8L) _ids3.1 _ids3.2
  have appRead3 : VRead L v30 S g K ([px, pa, pys]) (tele3 B.U8 B.U8L B.U8L) appVal
      (ap₂ (w append) (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2)) :=
    VReading.of_apps (L := L) (ps := [px, pa, pys])
        (argsE := [Model.Native.v (k := 3) 1 (by decide), Model.Native.v (k := 3) 2 (by decide)])
      spine30 (app3.mono e30)
        (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (a3.mono e30) (.cons (ys3.mono e30) .nil))
  have teleXA : VTeles L v29 S g K ([(px, b.byte), (pa, b.list)]) (tele2 B.U8 B.U8L) :=
    .snoc (.snoc .nil (by simp) px29 br29.byte) (by simp [ax]) pa29 (VRead.wk br29.list (by simp) px29)
  have teleXAY : VTeles L v29 S g K ([(px, b.byte), (pa, b.list), (pys, b.list)])
      (tele3 B.U8 B.U8L B.U8L) :=
    .snoc teleXA (by simp [yx, ya]) py29
      (VRead.wk (VRead.wk br29.list (by simp) px29) (by simp [ax]) pa29)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨xa, v34⟩, _, call34, l34, _run⟩ := body_bind_legal _l33 _run
  obtain ⟨st34, e34, n34, r34⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([x, a]) rfl))
    (argsE := [(Model.Native.v (k := 3) 0 (by decide)), (Model.Native.v (k := 3) 1 (by decide))]) _st33 (cons3.mono _w33)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (x3r.mono _w33) (.cons (a3.mono _w33) .nil)) _l33 call34
  have x34 := _x33.trans e34
  have w34 := _w33.trans e34
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs, v35⟩, _, call35, l35, _run⟩ := body_bind_legal l34 _run
  obtain ⟨st35, e35, n35, r35⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([xa, ys]) rfl))
    (argsE := [ap₂ (w B.consU8) (Model.Native.v (k := 3) 0 (by decide)) (Model.Native.v (k := 3) 1 (by decide)),
        (Model.Native.v (k := 3) 2 (by decide))]) st34 (app3.mono w34)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons r34 (.cons (ys3.mono w34) .nil)) l34 call35
  have x35 := x34.trans e35
  have w35 := w34.trans e35
  have app35 := appRead3.mono ((((e31.trans e32).trans e33).trans e34).trans e35)
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨rhs, v36⟩, _, call36, l36, _run⟩ := body_bind_legal l35 _run
  obtain ⟨st36, e36, n36, r36⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([x, appVal]) rfl))
    (argsE := [(Model.Native.v (k := 3) 0 (by decide)),
        ap₂ (w append) (Model.Native.v (k := 3) 1 (by decide)) (Model.Native.v (k := 3) 2 (by decide))]) st35 (cons3.mono w35)
    (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons (x3r.mono w35) (.cons app35 .nil)) l35 call36
  have x36 := x35.trans e36
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  have w36 := w35.trans e36
  obtain ⟨_, st37, e37, n37, appCons⟩ := holds_listCheck (Γ := tele3 B.U8 B.U8L B.U8L) (T := B.U8L)
    (lhsE := ap₂ (w append) (ap₂ (w B.consU8) (Model.Native.v (k := 3) 0) (Model.Native.v (k := 3) 1)) (Model.Native.v (k := 3) 2))
    (rhsE := ap₂ (w B.consU8) (Model.Native.v (k := 3) 0) (ap₂ (w append) (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2)))
    st36 (st0.vworld_mono world x36) rfl rfl (teleXAY.mono w36)
    (u8l3.mono w36) (r35.mono e36) r36 l36 _run rfl
  exact ⟨_, st37, x36.trans e37,
    by rw [n37, n36, n35, n34, _n33, _n32, _n31, _n30, _n29, n28, n27, _next26],
    ⟨_flatNil, _flatCons, _encTy, _appTy, _appNil, appCons⟩, _projection⟩

/-- A successful list check gives the projection at the installed field,
the two flat-map equations, and the encoder and append checks. -/
theorem verifier_string_list_soundP {v out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {B : ByteTerms L.E} {D : CharTerms L.E B.P} {Bl : Option (Bools L.E)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {k : nbe.Known} {c : native.Closure} {b : native.literals.Bytes}
    {bytes ch nStr nf ne na : U32} {byteTy flatH encodeH appendH : Expr L.ζ 0 0}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts} {ctor : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {occ : Occurrence} {dec : IndBlockDecor L.E η}
    {u : Metalean.Level 0}
    (st0 : VState G Δ v) (world : VWorld v S g K L B.P Bl)
    (slots : CharSlots v S g K L D k) (closure : ClosureInFootprint v S g K c)
    (br : BytesRead v S g K L B ([]) .nil b)
    (byteRead : VRead L v S g K ([]) .nil bytes byteTy) (charRead : VRead L v S g K ([]) .nil ch D.char)
    (level0 : ι.nlevels = 0) (params : ι.nparams = 0)
    (str : k.string = some nStr) (res : L.B.resolve nStr = some occ)
    (coord : L.B.coord occ = some (.ind η so)) (decor : L.B.indDecor η = some dec)
    (unique : ∀ c', c' = ctor) (lt : 0 < ι.allCtorArity (.inl so) ctor)
    (read : denoteCoord L.E L.B (.ind η so) List.nil = some D.str)
    (proj : GenericProjOK L.E η (Head.here.map L.pre.sigs) so ctor hi
      (fun i => Fin.elim0 (i.cast level0)) u (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩)))
    (getF : c.get (toStr "List.flatMap") = .ok (some nf))
    (getE : c.get (toStr "String.utf8EncodeChar") = .ok (some ne))
    (getA : c.get (toStr "List.append") = .ok (some na))
    (flatSlot : LiteralSlot v S g K L (some nf) ([.zero, .zero]) flatH)
    (encodeHead : DenotesHead L ne 0 encodeH)
    (appendSlot : LiteralSlot v S g K L (some na) ([.zero]) appendH)
    (next : v.next.val + 5 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.string_list_schemas v k c b bytes ch
           body.eval body.entry q = .ok ((some (), out), rest)) :
    let flat := Expr.app (ap₂ flatH D.char B.u8) encodeH
    let append := Expr.app appendH B.u8
    ∃ G', VState G' Δ out ∧ VExt v out ∧ out.next.val = v.next.val + 5 ∧
      StringListChecks B D flat encodeH append ∧
      ClosedCheck L.E (tele1 (.app D.list D.char)) (w byteTy)
        (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so ctor hi
          (fun i => Fin.elim0 (i.cast level0)) u (fun i => Fin.elim0 (i.cast params))
          (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩))
          (.app (w D.ofList) (Model.Native.v 0)))
        (ByteHeads.pack B (.app (w flat) (Model.Native.v 0))) :=
  verifier_string_list_parts (hi := hi) st0 world slots closure br byteRead charRead level0 params
    str res coord decor unique lt read proj getF getE getA flatSlot encodeHead appendSlot next l0 run

end Layered.Stateful.Native
