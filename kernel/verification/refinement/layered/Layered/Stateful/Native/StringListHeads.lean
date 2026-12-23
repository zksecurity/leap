import Layered.Stateful.Native.StringBuilders

/-! The three list helpers occur in the checked flat-map cons equation. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

start_proof string_list_heads_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
  {o : Option InputId} {q rest : Cursor pureSignature}
    {k : nbe.Known} {c : native.Closure} {b : native.literals.Bytes}
    {bytes ch : U32}
    (st0 : VState G Δ v) (_world : VWorld v S g K L P Bl)
    (closure : ClosureInFootprint v S g K c)
    (hbyte : b.byte.val < termLen v.en.t.scope) (_hlist : b.list.val < termLen v.en.t.scope)
    (_hnil : b.nil.val < termLen v.en.t.scope) (_harray : b.array.val < termLen v.en.t.scope)
    (_hmk : b.mk.val < termLen v.en.t.scope) (_hbytes : bytes.val < termLen v.en.t.scope)
    (hch : ch.val < termLen v.en.t.scope)
    (_next : v.next.val + 2 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (_run : let body := Twin.Body.Kernel.native.literals.Verifier.string_list_schemas v k c b bytes ch
           body.eval body.entry q = .ok ((some (), w), rest)) :
    ∃ nf ne na flatH encodeH appendH,
      c.get (toStr "List.flatMap") = .ok (some nf) ∧ c.get (toStr "String.utf8EncodeChar") = .ok (some ne) ∧
      c.get (toStr "List.append") = .ok (some na) ∧
      LiteralSlot v S g K L (some nf) ([.zero, .zero]) flatH ∧
      DenotesHead L ne 0 encodeH ∧ LiteralSlot v S g K L (some na) ([.zero]) appendH := by
  dsimp only at _run
  rw [Twin.Body.Kernel.native.literals.Verifier.string_list_schemas.eq_body] at _run
  cases hk : k.list <;> rw [hk] at _run
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨listFn, t1⟩, _, call1, l1, _run⟩ := body_bind_legal l0 _run
  obtain ⟨st1, e1, b1, _⟩ := v_constant_rawP (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl))
    st0 l0 call1
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨chars, v2⟩, _, call2, l2, _run⟩ := body_bind_legal l1 _run
  obtain ⟨st2, e2, n2, b2, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([ch]) rfl))
    st1 b1
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st0 st1 e1 hch)) l1 call2
  have x2 := e1.trans e2
  cases hk : k.list_nil <;> rw [hk] at _run
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilFn, t3⟩, _, call3, l3, _run⟩ := body_bind_legal l2 _run
  obtain ⟨st3, e3, b3, _⟩ := v_constant_rawP (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl))
    st2 l2 call3
  have x3 := x2.trans e3
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilCh, v4⟩, _, call4, l4, _run⟩ := body_bind_legal l3 _run
  obtain ⟨st4, e4, n4, b4, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([ch]) rfl))
    st3 b3
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st0 st3 x3 hch)) l3 call4
  have x4 := x3.trans e4
  cases hk : k.list_cons <;> rw [hk] at _run
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨consFn, t5⟩, _, call5, l5, _run⟩ := body_bind_legal l4 _run
  obtain ⟨st5, e5, _b5, _⟩ := v_constant_rawP (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl))
    st4 l4 call5
  have x5 := x4.trans e5
  obtain ⟨entry, getnf, _run⟩ := body_bind_lift_ok _run
  cases entry
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i nf
  obtain ⟨_footnf, _keptnf⟩ := closure _ _ getnf
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨flatFn, t6⟩, _, call6, l6, _run⟩ := body_bind_legal l5 _run
  obtain ⟨st6, e6, b6, _use6⟩ := v_constant_rawP (us := Array.to_slice (Array.repeat 2#usize 0#u32))
    st5 l5 call6
  have x6 := x5.trans e6
  obtain ⟨entry, getne, _run⟩ := body_bind_lift_ok _run
  cases entry
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i ne
  obtain ⟨_footne, _keptne⟩ := closure _ _ getne
  obtain ⟨⟨encode, v7⟩, _, call7, l7, _run⟩ := body_bind_legal l6 _run
  obtain ⟨st7, e7, _n7, b7, use7⟩ := v_c_rawP st6 l6 call7
  have x7 := x6.trans e7
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨flat, v8⟩, _, call8, l8, _run⟩ := body_bind_legal l7 _run
  obtain ⟨st8, e8, _n8, _b8, _use8⟩ := v_app_rawP (args := Array.to_slice (Array.make 3#usize ([ch, b.byte, encode]) rfl))
    st7 (termLen_mono_of_vext' st6 st7 e7 b6)
    (fun a ha => by
      have ha : a = ch ∨ a = b.byte ∨ a = encode := by simpa [Array.make, Array.to_slice] using ha
      rcases ha with rfl | rfl | rfl
      · exact (termLen_mono_of_vext' st0 st7 x7 hch)
      · exact (termLen_mono_of_vext' st0 st7 x7 hbyte)
      · exact b7) l7 call8
  have x8 := x7.trans e8
  obtain ⟨entry, getna, _run⟩ := body_bind_lift_ok _run
  cases entry
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i na
  obtain ⟨_footna, _keptna⟩ := closure _ _ getna
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨appendFn, t9⟩, _, call9, l9, _run⟩ := body_bind_legal l8 _run
  obtain ⟨st9, e9, b9, _use9⟩ := v_constant_rawP (us := Array.to_slice (Array.make 1#usize ([0#u32]) rfl))
    st8 l8 call9
  have x9 := x8.trans e9
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨appendB, v10⟩, _, call10, _l10, _run⟩ := body_bind_legal l9 _run
  obtain ⟨_st10, e10, _n10, _b10, _use10⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([b.byte]) rfl))
    st9 b9
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st0 st9 x9 hbyte)) l9 call10
  have _x10 := x9.trans e10

-- The specialized list heads feed the projection and recursive checks.
resume_proof string_list_heads_parts := by
  obtain ⟨⟨⟨pxs, xs⟩, v11⟩, _, call11, l11, _run⟩ := body_bind_legal _l10 _run
  obtain ⟨st11, e11, n11, b11⟩ := v_hole_rawP _st10
    (by rw [_n10, _n8, _n7, n4, n2]; exact Nat.lt_of_succ_lt _next) _l10 call11
  have x11 := _x10.trans e11
  cases hk : k.string_of_list <;> rw [hk] at _run
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨⟨ol, v12⟩, _, call12, l12, _run⟩ := body_bind_legal l11 _run
  obtain ⟨st12, e12, _n12, b12, _⟩ := v_c_rawP st11 l11 call12
  have x12 := x11.trans e12
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨major, v13⟩, _, call13, l13, _run⟩ := body_bind_legal l12 _run
  obtain ⟨st13, e13, n13, b13, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([xs]) rfl))
    st12 b12
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st11 st12 e12 b11)) l12 call13
  have x13 := x12.trans e13
  cases hk : k.string <;> rw [hk] at _run
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  obtain ⟨⟨proj, t14⟩, _, call14, l14, _run⟩ := body_bind_legal l13 _run
  obtain ⟨st14, e14, b14⟩ := v_proj_zero_raw st13 b13
    (Leap.Host.Transfer.term.Terms.node_src st13.storeOK.terms.store st13.levelsWF.mem l13 call14)
  have x14 := x13.trans e14
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨tail, v15⟩, _, call15, l15, _run⟩ := body_bind_legal l14 _run
  have from8to14 := (((((e9.trans e10).trans e11).trans e12).trans e13).trans e14)
  obtain ⟨st15, e15, _n15, b15, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([xs]) rfl))
    st14 (termLen_mono_of_vext' st8 st14 from8to14 _b8)
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st11 st14 ((e12.trans e13).trans e14) b11)) l14 call15
  have x15 := x14.trans e15
  obtain ⟨⟨packed, v16⟩, _, call16, l16, _run⟩ := body_bind_legal l15 _run
  obtain ⟨st16, e16, _n16, b16⟩ := v_pack_bytes_rawP (b := b) st15
    (termLen_mono_of_vext' st0 st15 x15 _harray) (termLen_mono_of_vext' st0 st15 x15 _hmk) b15 l15 call16
  have x16 := x15.trans e16
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v17⟩, _, call17, l17, _run⟩ := body_bind_legal l16 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i unitVal
  cases unitVal
  have from2to16 := (((((((((((((e3.trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans e13).trans e14).trans e15).trans e16)
  obtain ⟨_, st17, e17, _n17⟩ := v_holds_rawP st16 (termLen_mono_of_vext' st0 st16 x16 _hbytes) (termLen_mono_of_vext' st14 st16 (e15.trans e16) b14) b16
    (by simpa [Array.to_slice, Array.make] using (termLen_mono_of_vext' st2 st16 from2to16 b2)) l16 call17
  have x17 := x16.trans e17
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨nilLhs, v18⟩, _, call18, l18, _run⟩ := body_bind_legal l17 _run
  have from8to17 := (((from8to14.trans e15).trans e16).trans e17)
  have from4to17 := (((((((e5.trans e6).trans e7).trans e8).trans from8to14).trans e15).trans e16).trans e17)
  obtain ⟨st18, e18, _n18, b18, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([nilCh]) rfl))
    st17 (termLen_mono_of_vext' st8 st17 from8to17 _b8)
    (by simpa [Array.make, Array.to_slice] using (termLen_mono_of_vext' st4 st17 from4to17 b4)) l17 call18
  have x18 := x17.trans e18
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v19⟩, _, call19, _l19, _run⟩ := body_bind_legal l18 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i unitVal
  cases unitVal
  obtain ⟨_, _st19, e19, _n19⟩ := v_holds_rawP st18 (termLen_mono_of_vext' st0 st18 x18 _hlist) b18 (termLen_mono_of_vext' st0 st18 x18 _hnil)
    (by intro pr hpr; cases hpr) l18 call19
  have _x19 := x18.trans e19

-- The character check and cons equation use the same encoder.
finish_proof string_list_heads_parts := by
  obtain ⟨⟨⟨pchVar, chVar⟩, v20⟩, _, call20, l20, _run⟩ := body_bind_legal _l19 _run
  obtain ⟨st20, e20, _n20, b20⟩ := v_hole_rawP _st19
    (by rw [_n19, _n18, _n17, _n16, _n15, n13, _n12, n11, _n10, _n8, _n7, n4, n2]; exact _next) _l19 call20
  have x20 := _x19.trans e20
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨encoded, v21⟩, _, call21, l21, _run⟩ := body_bind_legal l20 _run
  have from7to20 := ((((e8.trans from8to17).trans e18).trans e19).trans e20)
  obtain ⟨st21, e21, _n21, b21, use21⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([chVar]) rfl))
    st20 (termLen_mono_of_vext' st7 st20 from7to20 b7)
    (by simpa [Array.make, Array.to_slice] using b20) l20 call21
  have x21 := x20.trans e21
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v22⟩, _, call22, l22, _run⟩ := body_bind_legal l21 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i unitVal
  cases unitVal
  obtain ⟨_, st22, e22, _n22⟩ := v_typed_rawP st21 (termLen_mono_of_vext' st0 st21 x21 _hlist) b21
    (by simpa [Array.to_slice, Array.make] using (termLen_mono_of_vext' st0 st21 x21 hch)) l21 call22
  have x22 := x21.trans e22
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨cs, v23⟩, _, call23, l23, _run⟩ := body_bind_legal l22 _run
  have from5to22 := ((((((((e6.trans e7).trans e8).trans from8to17).trans e18).trans e19).trans e20).trans e21).trans e22)
  have from11to22 := ((((((((((e12.trans e13).trans e14).trans e15).trans e16).trans e17).trans e18).trans e19).trans e20).trans e21).trans e22)
  obtain ⟨st23, e23, _n23, b23, _⟩ := v_app_rawP (args := Array.to_slice (Array.make 3#usize ([ch, chVar, xs]) rfl))
    st22 (termLen_mono_of_vext' st5 st22 from5to22 _b5)
    (fun a ha => by
      have ha : a = ch ∨ a = chVar ∨ a = xs := by simpa [Array.make, Array.to_slice] using ha
      rcases ha with rfl | rfl | rfl
      · exact (termLen_mono_of_vext' st0 st22 x22 hch)
      · exact (termLen_mono_of_vext' st20 st22 (e21.trans e22) b20)
      · exact (termLen_mono_of_vext' st11 st22 from11to22 b11)) l22 call23
  have x23 := x22.trans e23
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨lhs, v24⟩, _, call24, l24, _run⟩ := body_bind_legal l23 _run
  have from8to23 := ((((((from8to17.trans e18).trans e19).trans e20).trans e21).trans e22).trans e23)
  obtain ⟨st24, e24, _n24, b24, use24⟩ := v_app_rawP (args := Array.to_slice (Array.make 1#usize ([cs]) rfl))
    st23 (termLen_mono_of_vext' st8 st23 from8to23 _b8)
    (by simpa [Array.make, Array.to_slice] using b23) l23 call24
  have x24 := x23.trans e24
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨rhs, v25⟩, _, call25, l25, _run⟩ := body_bind_legal l24 _run
  have from10to24 := (((e11.trans from11to22).trans e23).trans e24)
  have from15to24 := ((((((((e16.trans e17).trans e18).trans e19).trans e20).trans e21).trans e22).trans e23).trans e24)
  obtain ⟨st25, e25, _n25, b25, use25⟩ := v_app_rawP (args := Array.to_slice (Array.make 2#usize ([encoded, tail]) rfl))
    st24 (termLen_mono_of_vext' _st10 st24 from10to24 _b10)
    (fun a ha => by
      have ha : a = encoded ∨ a = tail := by simpa [Array.make, Array.to_slice] using ha
      rcases ha with rfl | rfl
      · exact (termLen_mono_of_vext' st21 st24 ((e22.trans e23).trans e24) b21)
      · exact (termLen_mono_of_vext' st15 st24 from15to24 b15)) l24 call25
  have x25 := x24.trans e25
  obtain ⟨_, sl, _run⟩ := body_bind_lift_ok _run
  simp only [lift] at sl
  cases Result.ok_injective sl
  obtain ⟨⟨accepted, v26⟩, _, call26, _l26, _run⟩ := body_bind_legal l25 _run
  cases accepted
  case none => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok _run).1)).1
  rename_i unitVal
  cases unitVal
  have hty := (termLen_mono_of_vext' st0 st25 x25 _hlist)
  have hlhs := (termLen_mono_of_vext' st24 st25 e25 b24)
  have hch25 := (termLen_mono_of_vext' st0 st25 x25 hch)
  have from2to25 := (((((((((from2to16.trans e17).trans e18).trans e19).trans e20).trans e21).trans e22).trans e23).trans e24).trans e25)
  have hchars25 := (termLen_mono_of_vext' st2 st25 from2to25 b2)
  have context : ∀ p ∈ (Array.to_slice (Array.make 2#usize ([(pchVar, ch), (pxs, chars)]) rfl)).val, p.2.val < termLen v25.en.t.scope := by
    simp [hch25, hchars25]
  have atFlat := _use8 nf 2 (.inl
    (schemaConstArity_mono (fun j z h => e7.cells j.val z h) _use6))
  have atAppend := _use10 na 1 (.inl _use9)
  have headExt := ((e22.trans e23).trans e24)
  have flatUse := use24 nf 2 (.inl
    (schemaConstArity_mono (fun j z h => from8to23.cells j.val z h) atFlat))
  have headUse := use21 ne 0 (.inl
    (schemaConstArity_mono (fun j z h => from7to20.cells j.val z h) use7))
  have encodeUse := use25 ne 0 (.inr ⟨encoded, List.Mem.head _,
    schemaConstArity_mono (fun j z h => headExt.cells j.val z h) headUse⟩)
  have appendUse := use25 na 1 (.inl
    (schemaConstArity_mono (fun j z h => from10to24.cells j.val z h) atAppend))
  have w25 := st0.vworld_mono _world x25
  obtain ⟨_, flatDen⟩ := holds_const_arityP
    (ctx := Array.to_slice (Array.make 2#usize ([(pchVar, ch), (pxs, chars)]) rfl))
    st25 w25 (cfootprint_of_vext _footnf x25) _keptnf
    hty hlhs b25 context (.inr (.inl (schemaConstArity_mono (fun j z h => e25.cells j.val z h)
      flatUse))) l25 call26
  obtain ⟨encodeH, encodeDen⟩ := holds_const_arityP
    (ctx := Array.to_slice (Array.make 2#usize ([(pchVar, ch), (pxs, chars)]) rfl))
    st25 w25 (cfootprint_of_vext _footne x25) _keptne
    hty hlhs b25 context (.inr (.inr (.inl encodeUse))) l25 call26
  obtain ⟨_, appendDen⟩ := holds_const_arityP
    (ctx := Array.to_slice (Array.make 2#usize ([(pchVar, ch), (pxs, chars)]) rfl))
    st25 w25 (cfootprint_of_vext _footna x25) _keptna
    hty hlhs b25 context (.inr (.inr (.inl appendUse))) l25 call26
  obtain ⟨flatH, flatSlot⟩ := flatDen.atLevels _world _footnf _keptnf ([.zero, .zero]) rfl
  obtain ⟨appendH, appendSlot⟩ := appendDen.atLevels _world _footna _keptna ([.zero]) rfl
  exact ⟨nf, ne, na, flatH, encodeH, appendH, getnf, getne, getna, flatSlot, encodeDen, appendSlot⟩

variable {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
  {o : Option InputId} {q rest : Cursor pureSignature}

/-- The declarations and universe arguments of the three helpers are fixed by
the closure lookups and their occurrence in the successful cons check. -/
theorem string_list_headsP {k : nbe.Known} {c : native.Closure} {b : native.literals.Bytes}
    {bytes ch : U32}
    (st0 : VState G Δ v) (world : VWorld v S g K L P Bl)
    (closure : ClosureInFootprint v S g K c)
    (hbyte : b.byte.val < termLen v.en.t.scope) (hlist : b.list.val < termLen v.en.t.scope)
    (hnil : b.nil.val < termLen v.en.t.scope) (harray : b.array.val < termLen v.en.t.scope)
    (hmk : b.mk.val < termLen v.en.t.scope) (hbytes : bytes.val < termLen v.en.t.scope)
    (hch : ch.val < termLen v.en.t.scope)
    (next : v.next.val + 2 < 2 ^ 32) (l0 : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.string_list_schemas v k c b bytes ch
           body.eval body.entry q = .ok ((some (), w), rest)) :
    ∃ nf ne na flatH encodeH appendH,
      c.get (toStr "List.flatMap") = .ok (some nf) ∧ c.get (toStr "String.utf8EncodeChar") = .ok (some ne) ∧
      c.get (toStr "List.append") = .ok (some na) ∧
      LiteralSlot v S g K L (some nf) ([.zero, .zero]) flatH ∧
      DenotesHead L ne 0 encodeH ∧ LiteralSlot v S g K L (some na) ([.zero]) appendH :=
  string_list_heads_parts st0 world closure hbyte hlist hnil harray hmk hbytes hch next l0 run

end Layered.Stateful.Native
