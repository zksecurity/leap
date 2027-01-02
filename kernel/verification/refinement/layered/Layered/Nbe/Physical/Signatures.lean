import Model.ProofParts
import Layered.Nbe.Probe
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch E (2/4): Signatures, Proof Irrelevance, and Spine Conversion (`Signatures.lean`)

Proves step preservation on `Proof.Core` for the 12 signature, proof-irrelevance, and spine
conversion components:
- `nbe.Engine.telescope_signature.closure.call_once` (`TelescopeSignatureClosureSpec`),
- `nbe.Engine.telescope_signature` (`TelescopeSignatureSpec`),
- `nbe.Engine.declared_signature` (`DeclaredSignatureSpec`),
- `nbe.Engine.signature` (`SignatureSpec`),
- `nbe.Engine.static_proof` (`StaticProofSpec`),
- `nbe.Engine.proof_irrelevant` (`ProofIrrelevantSpec`),
- `nbe.Engine.conv_spines_loop` (`ConvSpinesLoopSpec`),
- `nbe.Engine.conv_spines` (`ConvSpinesSpec`),
- `nbe.Engine.scoped_spines` (`ConvSpinesSpec`),
- `nbe.Engine.retry_argument` (`ConvTypesSpec`),
- `nbe.Engine.probe_spines_loop` (`ProbeSpinesLoopSpec`),
- `nbe.Engine.probe_spines` (`ConvSpinesSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem origin_join_refines_sg {o o₁ o₂ : LocalOrigin}
    (h1 : UsableBy o o₁) (h2 : UsableBy o o₂) : (o₁.join o₂).Refines o := fun Δ' hΔ =>
  (LocalOrigin.join_allows_refines (h1 Δ' hΔ) (h2 Δ' hΔ)).1

private theorem usize_cast_u32_val_sg (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem vec_index_usize_sg {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem range_next_usize_sg {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1)) :
    (o = none ∧ iter.start.val ≥ iter.«end».val) ∨
    (o = some iter.start ∧ iter.start.val < iter.«end».val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨ho, hlt, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, _⟩ := hs.2 hge
    exact .inl ⟨ho, hge⟩

private theorem spine_handles_get_sg {R : Rd} {sp : U32} {nd : nbe.Spine} {vs : List nbe.V}
    (hsp : R.s.spines.val[sp.val]? = some nd) (hH : SpineHandles R sp vs) :
    vs.length = nd.len.val ∧ ∀ j < nd.len.val, R.s.spine_args.val[nd.start.val + j]? = vs[j]? := by
  obtain ⟨nd', hsp', hlen, hget⟩ := hH
  rw [hsp] at hsp'; cases hsp'
  exact ⟨hlen, fun j hj => by
    have hj' : j < vs.length := hlen.symm ▸ hj
    rw [List.getElem?_eq_getElem hj']; exact hget j hj'⟩

private theorem forall₂_mem_reads_sg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) : ∀ {u}, u ∈ xs → ∃ a, P u a := by
  induction h with
  | nil => intro u hu; cases hu
  | cons h1 _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, h1⟩
    · exact ih hu'

private theorem forall₂_get_sg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {i : Nat} (hi : i < xs.length) :
    P (xs[i]'hi) (ys[i]'(h.length_eq ▸ hi)) := by
  induction h generalizing i with
  | nil => cases hi
  | cons h1 _ ih =>
    cases i with
    | zero => exact h1
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem neu_spine_info_sg {W G Δ en x hx sp ch xs}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal x = some (.Neutral hx sp))
    (hr : ReadsVal (EngineRd en) x (.neutral ch xs)) :
    ∃ vs, SpineHandles (EngineRd en) sp vs ∧
      List.Forall₂ (ReadsVal (EngineRd en)) vs xs ∧
      (∀ u ∈ vs, UsableBy (G.handles.val x) (G.handles.val u)) ∧
      (∀ k, (CVal.neutral ch xs).Below k → ∀ a ∈ xs, a.Below k) := by
  cases hr with
  | neutral hsv' _ hsp =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨vs, hvsH, hfor⟩ := SpineHandles.of_reads hsp
    obtain ⟨_, huVs, _⟩ := hinv.neuOrigin x hx sp vs hsv hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hbel => ?_⟩
    cases hbel with
    | neutral _ hargs => exact hargs

private theorem neutral_spine_loop_args_sg {W : World} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {v : nbe.V} {head : nbe.Head} {sp : U32}
    {ch : CHead} {xs : List CVal} {origin : LocalOrigin}
    {slot start length : Usize} {node : nbe.Spine}
    (post : EnginePost W G Δ en en' G') (inv : Inv W G Δ en)
    (readSlot : (EngineRd en).slotVal v = some (.Neutral head sp))
    (reads : ReadsVal (EngineRd en) v (.neutral ch xs))
    (below : (CVal.neutral ch xs).Below en.d.val)
    (usable : UsableBy origin (G.handles.val v))
    (castSlot : lift (UScalar.cast .Usize sp) = ok slot)
    (readSpine : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Spine) en.s.spines slot = ok node)
    (castStart : lift (UScalar.cast .Usize node.start) = ok start)
    (castLength : lift (UScalar.cast .Usize node.len) = ok length) :
    ∃ vs : List nbe.V, length.val = xs.length ∧
      (∀ j < length.val, en'.s.spine_args.val[start.val + j]? = vs[j]?) ∧
      List.Forall₂ (ReadsVal (EngineRd en')) vs xs ∧
      (∀ a ∈ xs, a.Below en'.d.val) ∧ (∀ u ∈ vs, UsableBy origin (G'.handles.val u)) := by
  obtain ⟨vs, handles, related, use, scope⟩ := neu_spine_info_sg inv readSlot reads
  have castVal {i : U32} {out : Usize} (eq : lift (UScalar.cast .Usize i) = ok out) :
      out.val = i.val := by
    rw [← Result.ok_injective eq]
    exact usize_cast_u32_val_sg i
  have lookup : en.s.spines.val[sp.val]? = some node := by
    rw [← castVal castSlot]
    exact vec_index_usize_sg readSpine
  obtain ⟨len, args⟩ := spine_handles_get_sg (post.ext.spines _ _ lookup) (handles.mono post.ext)
  refine ⟨vs, ?_, ?_, related.imp (fun _ _ read => read.mono post.ext),
    fun a ha => post.sameD.symm ▸ scope _ below a ha, ?_⟩
  · rw [castVal castLength, ← len, related.length_eq]
  · intro j hj
    rw [castVal castStart]
    exact args j (castVal castLength ▸ hj)
  · intro u hu
    obtain ⟨a, read⟩ := forall₂_mem_reads_sg related hu
    rw [post.ghost.valOrigin read]
    exact (use u hu).trans usable

private theorem u64_shiftLeft_u32_testBit {k : U32} {sh : U64}
    (hk : k.val < 64) (hsh : lift (U64.wrapping_shl 1#u64 k) = ok sh) :
    ∀ j, j < 64 → sh.val.testBit j = decide (j = k.val) := by
  intro j _
  rw [← Result.ok_injective hsh, u64_shift_one_val hk, Nat.testBit_two_pow]
  by_cases he : j = k.val
  · subst j; rfl
  · simp [he, Ne.symm he]

private theorem u64_shiftLeft_usize_testBit {i : Usize} {sh : U64}
    (hi : i.val < 64) (hsh : lift (UScalar.wrapping_shl_UScalar 1#u64 i) = ok sh) :
    ∀ j, j < 64 → sh.val.testBit j = decide (j = i.val) := by
  intro j _
  rw [← Result.ok_injective hsh]
  have hv : (UScalar.wrapping_shl_UScalar 1#u64 i).val = 2 ^ i.val := by
    change (UScalar.wrapping_shl_UScalar 1#u64 i).bv.toNat = _
    rw [UScalar.wrapping_shl_UScalar_bv_eq]
    change (((1#u64).bv) <<< (i.val % 64)).toNat = _
    rw [Nat.mod_eq_of_lt hi, BitVec.toNat_shiftLeft]
    change (1 <<< i.val) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi)]
  rw [hv, Nat.testBit_two_pow]
  by_cases he : j = i.val
  · subst j; rfl
  · simp [he, Ne.symm he]

private theorem u64_or_testBit (a b : U64) (j : Nat) (hj : j < 64) :
    (a ||| b).val.testBit j = (a.val.testBit j || b.val.testBit j) := by
  change (BitVec.toNat (a.bv ||| b.bv)).testBit j = _
  rw [← BitVec.getElem_eq_testBit_toNat (h := hj), BitVec.getElem_or,
      BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  rfl

private theorem u64_and_bit_ne_zero {m sh : U64} {i : Usize}
    (hi : i.val < 64) (hsh : lift (UScalar.wrapping_shl_UScalar 1#u64 i) = ok sh)
    (hne : (m &&& sh) ≠ 0#u64) : m.val.testBit i.val = true := by
  by_contra hf
  have hm0 : m.val.testBit i.val = false := Bool.eq_false_iff.mpr hf
  apply hne
  apply UScalar.eq_of_val_eq
  change (m.bv &&& sh.bv).toNat = (0#u64).bv.toNat
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_and]
  have hshJ := u64_shiftLeft_usize_testBit hi hsh j hj
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  change (m.val.testBit j && sh.val.testBit j) = (0#u64).bv[j]
  rw [hshJ]
  have hz : (0#u64).bv[j] = false := by simp
  rw [hz]
  by_cases hji : j = i.val
  · subst hji; simp [hm0]
  · simp [hji]

private theorem u64_zero_testBit (j : Nat) : (0#u64).val.testBit j = false := by
  change (0 : Nat).testBit j = false
  simp

private theorem evidence_of_extends {W T o f} {Δ' : Ctx}
    (h : Evidence W T o f) (hext : LocalsExtends (T Δ'.context) Δ'.locals) (hal : o.Allows Δ') :
    Derives W Δ' f :=
  (h { Δ' with locals := T Δ'.context } (fun _ => rfl) (by cases o <;> exact hal)).mono_locals hext

private theorem convEvidence_of_extends {W T o a b} {Δ' : Ctx}
    (h : ConversionEvidence W T o a b) (hext : LocalsExtends (T Δ'.context) Δ'.locals)
    (hal : o.Allows Δ') :
    Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) := by
  rcases h { Δ' with locals := T Δ'.context } (fun _ => rfl) (by cases o <;> exact hal) with h1 | h2
  · exact .inl (h1.mono_locals hext)
  · exact .inr (h2.mono_locals hext)

private theorem localsExtends_of_grows {T₁ T₂ : LocalTable} {Δ' : Ctx}
    (hg : LocalTable.Grows T₁ T₂) (hext : LocalsExtends (T₂ Δ'.context) Δ'.locals) :
    LocalsExtends (T₁ Δ'.context) Δ'.locals :=
  fun i l hl => hext i l (hg Δ'.context i l hl)

private theorem take_succ_append_sg {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      rw [ih (Nat.lt_of_succ_lt_succ hi)]

private theorem view_is_pi_true_sg {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_pi vw v = ok true) : IsPi a := by
  unfold nbe.View.is_pi at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  have hsv := view_val_slot hvw hval
  cases val with
  | Pi _ _ _ =>
    cases hr with
    | pi hsv' _ => trivial
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType _ _ _ =>
    cases hr with
    | lamType hsv' _ _ => trivial
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Neutral _ _ | Lam _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
    cases Result.ok_injective h

private theorem sig_default_eq {sig : nbe.Signature}
    (h : nbe.Signature.Insts.CoreDefaultDefault.default = ok sig) :
    sig.argument_props = 0#u64 := by
  unfold nbe.Signature.Insts.CoreDefaultDefault.default at h
  cases Result.ok_injective h; rfl

private theorem view_spine_spec_sg {en : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    {hd : nbe.Head} {sp : U32}
    (hvw : nbe.Engine.view en = ok vw) (h : nbe.View.spine vw v = ok (hd, sp)) :
    (EngineRd en).slotVal v = some (.Neutral hd sp) := by
  unfold nbe.View.spine at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  have hsv := view_val_slot hvw hval
  cases val with
  | Neutral h0 sp0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hsv
  | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
    simp at h

/-! ### 1. `telescope_signature.closure` -/

theorem telescope_signature_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    TelescopeSignatureClosureSpec W
      (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once
        (Proof.Core.body fs)) := by
  unfold TelescopeSignatureClosureSpec
  intro G Δ p x k en en' P vx o r hinv hpR hpi hxR hPB hvxB hoA huP huX hkLt h
  rw [Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.eq_body] at h
  core_opaque dsimp only [Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.body] at h
  obtain ⟨⟨r1, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstPost⟩ := ih.instantiate hinv hpR hpi hxR hPB hvxB (huP Δ hoA) (huX Δ hoA) hinst
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok valB =>
    obtain ⟨B, hBR, hBSc, hBU, hBEv⟩ := hinstPost
    obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
    have hk1Val : k1.val = k.val + 1 := by
      rw [← Result.ok_injective hk1]
      apply Leap.Refinement.Models.u32_wrapping_add_val
      change k.val + 1 < 2 ^ 32
      omega
    have hJoin : ((G.handles.val p).join (G.handles.val x)).Refines o :=
      origin_join_refines_sg huP huX
    have huB1 : UsableBy o (G1.handles.val valB) := hBU.trans hJoin
    obtain ⟨G2, hp2, htelePost⟩ := ih.telescope_signature hp1.inv hBR
      (hp1.sameD.symm ▸ hBSc en.d.val ⟨hPB, hvxB⟩) (huB1 Δ hoA) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok sig =>
      refine ⟨B, fun Δ' hcur hal => (Evidence.mono_locals hp2.ghost.locals hBEv) Δ' hcur (hJoin Δ' hal),
        fun j hj hbit => ?_⟩
      obtain ⟨hle, hev⟩ := htelePost j hj hbit
      rw [hk1Val] at hle hev
      exact ⟨hle, fun Δ' hcur hal => hev Δ' hcur (huB1 Δ' hal)⟩

/-! ### 2. `telescope_signature` -/

theorem telescope_signature_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    TelescopeSignatureSpec W (Proof.Core.telescope_signature (Proof.Core.body fs)) := by
  unfold TelescopeSignatureSpec
  intro G Δ en en' t k T r hinv htR hTB htA h
  rw [Proof.Core.telescope_signature.eq_body] at h
  core_opaque dsimp only [Proof.Core.telescope_signature.body] at h
  obtain ⟨sig0, hsig0, h⟩ := bind_eq_ok h
  have hsig0Arg := sig_default_eq hsig0
  by_cases hge : k ≥ 64#u32
  · simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G, EnginePost.refl hinv, fun j _ hbit => ?_⟩
    rw [hsig0Arg, u64_zero_testBit] at hbit; cases hbit
  · simp only [hge, ↓reduceIte] at h
    have hkLt : k.val < 64 := by
      have : ¬ (64 ≤ k.val) := hge
      omega
    obtain ⟨⟨r0, self1⟩, htl0, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, htl0Post⟩ := ih.type_level hinv htR hTB htA htl0
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, htl0Post⟩
    | Ok l0 =>
      obtain ⟨u0, hu0R, _⟩ := htl0Post
      obtain ⟨⟨b0, self2⟩, hleq0, h⟩ := bind_eq_ok h
      obtain ⟨hp2, _, _⟩ := Inv.of_level_eq hp1.inv hu0R (LvlEval.zero_of_wf hp1.inv.levels) hleq0
      have hp12 := hp1.trans hp2
      obtain ⟨⟨self3, sig1⟩, hsig1, hRest⟩ := bind_eq_ok h
      have hself3Eq : self3 = self2 ∧ sig1.argument_props = 0#u64 := by
        cases b0 with
        | true =>
          simp only [↓reduceIte] at hsig1
          obtain ⟨_, _, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨_, _, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨_, _, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨_, _, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig1)
          exact ⟨rfl, hsig0Arg⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hsig1
          obtain ⟨b1, _, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨s0, hs0, hsig1⟩ := bind_eq_ok hsig1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig1)
          cases b1 with
          | true =>
            simp only [↓reduceIte] at hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            cases Result.ok_injective hs0
            exact ⟨rfl, hsig0Arg⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs0
            cases Result.ok_injective hs0
            exact ⟨rfl, hsig0Arg⟩
      rcases hself3Eq with ⟨hself3Eq, hsig1Arg⟩
      rw [hself3Eq] at hRest
      have htA2 : (G1.handles.val t).Allows Δ := by rw [hp12.ghost.valOrigin htR]; exact htA
      obtain ⟨⟨r1, self4⟩, hwh, h⟩ := bind_eq_ok hRest
      obtain ⟨G4, hp4, hwhPost⟩ := ih.whnf hp2.inv (htR.mono hp12.ext) (hp12.sameD.symm ▸ hTB) htA2 hwh
      have hp14 := hp12.trans hp4
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G4, hp14, hwhPost⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
        have hG1t : G1.handles.val t = G.handles.val t := hp12.ghost.valOrigin htR
        rw [hG1t] at hPU hPEv
        obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
        obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
        cases bPi with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G4, hp14, fun j _ hbit => ?_⟩
          rw [hsig1Arg, u64_zero_testBit] at hbit; cases hbit
        | true =>
          have hIsPi : IsPi P := view_is_pi_true_sg hvw hPR hbPi
          have hPB4 : P.Below self4.d.val := hp14.sameD.symm ▸ hPSc en.d.val hTB
          obtain ⟨⟨r2, self5⟩, hdom, h⟩ := bind_eq_ok h
          obtain ⟨G5, hp5, hdomPost⟩ := ih.lam_domain hp4.inv hPR (.inr hIsPi) hPB4 (hPU Δ htA) hdom
          have hp15 := hp14.trans hp5
          cases r2 with
          | Err e2 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G5, hp15, hdomPost⟩
          | Ok val2 =>
            obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
            have hDUt : UsableBy (G.handles.val t) (G5.handles.val val2) := hDU.trans hPU
            have hDB5 : D.Below self5.d.val := hp5.sameD.symm ▸ hDSc self4.d.val hPB4
            obtain ⟨⟨r3, self6⟩, htlD, h⟩ := bind_eq_ok h
            obtain ⟨G6, hp6, htlDPost⟩ := ih.type_level hp5.inv hDR hDB5 (hDUt Δ htA) htlD
            have hp16 := hp15.trans hp6
            cases r3 with
            | Err e3 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G6, hp16, htlDPost⟩
            | Ok val3 =>
              obtain ⟨uD, huDR, huDEv⟩ := htlDPost
              obtain ⟨⟨b2, self7⟩, hleqD, h⟩ := bind_eq_ok h
              obtain ⟨hp7, hleqTrue, _⟩ := Inv.of_level_eq hp6.inv huDR (LvlEval.zero_of_wf hp6.inv.levels) hleqD
              have hp17 := hp16.trans hp7
              obtain ⟨sig2, hsig2, h⟩ := bind_eq_ok h
              have hsig2Spec : ∀ j, j < 64 → sig2.argument_props.val.testBit j = true →
                  j = k.val ∧ b2 = true := by
                cases b2 with
                | false =>
                  cases Result.ok_injective hsig2
                  intro j _ hbit
                  rw [hsig1Arg, u64_zero_testBit] at hbit; cases hbit
                | true =>
                  obtain ⟨sh, hsh, hsig2⟩ := bind_eq_ok hsig2
                  obtain ⟨orV, horV, hsig2⟩ := bind_eq_ok hsig2
                  cases Result.ok_injective hsig2
                  simp only [lift] at horV; cases Result.ok_injective horV
                  intro j hj hbit
                  rw [u64_or_testBit _ _ j hj, hsig1Arg, u64_zero_testBit, Bool.false_or,
                      u64_shiftLeft_u32_testBit hkLt hsh j hj] at hbit
                  exact ⟨of_decide_eq_true hbit, rfl⟩
              obtain ⟨⟨r4, self8⟩, hunder, h⟩ := bind_eq_ok h
              have hdomV : ValAt G5 Δ (EngineRd self5) self5.d val2 := ⟨D, hDR, hDB5, hDUt Δ htA⟩
              obtain ⟨G7a, en7a, xv, d7, r0', en7b, hp7a, hxvR, hG7xv, hd7Val, hinv7d, hcall, hunderWrap⟩ :=
                under_spec hp7.inv (hDR.mono (hp6.ext.trans hp7.ext)) hunder
              have hPUs7 : UsableBy (G.handles.val t) (G7a.handles.val val1) := by
                rw [(hp5.trans (hp6.trans (hp7.trans hp7a))).ghost.valOrigin hPR]; exact hPU
              have hXvUs7 : UsableBy (G.handles.val t) (G7a.handles.val xv) := by
                rw [hG7xv, (hp6.trans hp7).ghost.valOrigin hDR]; exact hDUt
              have hPB7d : P.Below d7.val := by
                rw [hd7Val, hp7.sameD, hp6.sameD, hp5.sameD]
                exact CVal.Below.mono (Nat.le_succ _) hPB4
              have hDB7 : D.Below self7.d.val := (hp6.trans hp7).sameD.symm ▸ hDB5
              have hXvB7d : (CVal.rigidVar self7.d.val D).Below d7.val := by
                rw [hd7Val]
                exact .neutral (.rigid (Nat.lt_succ_self _) (CVal.Below.mono (Nat.le_succ _) hDB7))
                  (fun _ hm => by cases hm)
              obtain ⟨G8, hp8, hcallPost⟩ := ih.telescope_signature_c hinv7d
                (hPR.mono ((hp5.ext.trans hp6.ext).trans (hp7.ext.trans hp7a.ext))) hIsPi
                hxvR hPB7d hXvB7d htA hPUs7 hXvUs7 hkLt hcall
              obtain ⟨hp78, _, hr0Match⟩ := hunderWrap G8 hp8
              have hp18 := hp17.trans hp78
              cases r0' with
              | Err _ =>
                obtain ⟨e4, rfl, hbf⟩ := hr0Match
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hdom8 : ValAt G8 Δ (EngineRd en7b) self7.d val2 := by
                  have h7a := ValAt.post hp7a (ValAt.post (hp6.trans hp7) hdomV)
                  rw [hp7a.sameD] at h7a
                  exact ValAt.mono hp8.ext hp8.ghost h7a
                exact ⟨G8, hp18, binder_failure_failureIn (en := { en7b with d := self7.d }) (u0 := ())
                  (FailureIn.of_rd_failure (en := en7b) (u := ()) (u' := ()) rfl rfl hcallPost) hdom8 hbf⟩
              | Ok val4 =>
                subst hr0Match
                obtain ⟨B, hBEv, hval4Bits⟩ := hcallPost
                obtain ⟨iArg, hiArg, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                simp only [lift] at hiArg; cases Result.ok_injective hiArg
                refine ⟨G8, hp18, fun j hj hbit => ?_⟩
                rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
                have hG48 : LocalTable.Grows G4.locals G8.locals :=
                  (hp5.trans (hp6.trans (hp7.trans hp78))).ghost.locals
                have hG58 : LocalTable.Grows G5.locals G8.locals :=
                  (hp6.trans (hp7.trans hp78)).ghost.locals
                have hG68 : LocalTable.Grows G6.locals G8.locals :=
                  (hp7.trans hp78).ghost.locals
                rcases hbit with hbit2 | hbit4
                · obtain ⟨rfl, hb2True⟩ := hsig2Spec j hj hbit2
                  have huDEq : uD = Lvl.zero := hleqTrue hb2True
                  refine ⟨Nat.le_refl _, fun Δ' hcur hal => ?_⟩
                  exact .teleHere
                    ((Evidence.mono_locals hG48 hPEv) Δ' hcur hal)
                    hIsPi
                    ((Evidence.mono_locals hG58 hDEv) Δ' hcur (hPU Δ' hal))
                    ((Evidence.mono_locals hG68 huDEv) Δ' hcur (hDUt Δ' hal))
                    huDEq
                · obtain ⟨hle4, hteleB⟩ := hval4Bits j hj hbit4
                  have hltKJ : k.val < j := by omega
                  refine ⟨by omega, fun Δ' hcur hal => ?_⟩
                  exact .teleNext hltKJ
                    ((Evidence.mono_locals hG48 hPEv) Δ' hcur hal)
                    hIsPi
                    ((Evidence.mono_locals hG58 hDEv) Δ' hcur (hPU Δ' hal))
                    ((hp5.trans (hp6.trans hp7)).sameD.symm ▸ hPB4)
                    hDB7
                    (hBEv Δ' hcur hal)
                    (hteleB Δ' hcur hal)

/-! ### 3. `declared_signature` -/

theorem declared_signature_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    DeclaredSignatureSpec W (Proof.Core.declared_signature (Proof.Core.body fs)) := by
  unfold DeclaredSignatureSpec
  intro G Δ en en' n r hinv h
  rw [Proof.Core.declared_signature.eq_body] at h
  core_opaque dsimp only [Proof.Core.declared_signature.body] at h
  obtain ⟨⟨rDecl, en1⟩, hrDecl, h⟩ := bind_eq_ok h
  obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
  cases rDecl with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, hpD, (by receipt)⟩
  | Ok d =>
    obtain ⟨hen1, hget⟩ := hokD d rfl
    subst en1
    obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
    have hrDecl' : nbe.View.decl vw n = ok (some d) := by
      unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
    obtain ⟨di, hdW, hdiPar, _⟩ := hinv.world.decl vw n d hvw hrDecl'
    obtain ⟨⟨levels, u'⟩, hpl, h⟩ := bind_eq_ok h
    obtain ⟨hp1, hplReads⟩ := Inv.of_param_levels hinv hpl
    obtain ⟨⟨l, self1⟩, hlist, h⟩ := bind_eq_ok h
    have hplReads' : List.Forall₂ (EngineRd { en with s := { en.s with u := u' } }).LvlReads
        (alloc.vec.Vec.deref levels).val (paramLevels di.params) := by
      have hparEq : (alloc.vec.Vec.deref d.params).val = di.params := by
        simpa [alloc.vec.Vec.deref] using hdiPar.symm
      rw [← hparEq]
      simpa [alloc.vec.Vec.deref] using hplReads
    obtain ⟨hp2, hlvlsR⟩ := Inv.of_list hp1.inv hplReads' hlist
    have hp12 := hp1.trans hp2
    obtain ⟨⟨r1, self2⟩, hct, h⟩ := bind_eq_ok h
    obtain ⟨G3, hp3, hctPost⟩ := ih.const_type hp2.inv hlvlsR hct
    have hp13 := hp12.trans hp3
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G3, hp13, hctPost⟩
    | Ok val1 =>
      obtain ⟨T, hTR, hTCl, hG3v, hctEv⟩ := hctPost
      obtain ⟨G4, hp4, htelePost⟩ := ih.telescope_signature hp3.inv hTR (hTCl _)
        (by rw [hG3v]; trivial) h
      have hp14 := hp13.trans hp4
      refine ⟨G4, hp14, ?_⟩
      cases r with
      | Err _ => exact htelePost
      | Ok sig =>
        intro j hj hbit
        obtain ⟨_, hteleEv⟩ := htelePost j hj hbit
        rw [hG3v] at hteleEv
        intro Δ' hcur _
        exact .sigArg hdW
          ((Evidence.mono_locals hp4.ghost.locals hctEv) Δ' hcur trivial)
          (hteleEv Δ' hcur trivial)

/-! ### 4. `signature` -/

theorem signature_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    SignatureSpec W (Proof.Core.signature (Proof.Core.body fs)) := by
  unfold SignatureSpec
  intro G Δ en en' n r hinv h
  rw [Proof.Core.signature.eq_body] at h
  core_opaque dsimp only [Proof.Core.signature.body] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some sig =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨k, hk, hmem⟩ := hashmap_get_some_mem borrow_spec_u32 ho
    have hkn : k = n := hk
    subst hkn
    exact ⟨G, EnginePost.refl hinv, hinv.extra.signatures k sig hmem⟩
  | none =>
    obtain ⟨⟨r1, self1⟩, hds, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hdsPost⟩ := ih.declared_signature hinv hds
    cases r1 with
    | Ok sig =>
      obtain ⟨⟨absMask, self2⟩, habs, h2⟩ := bind_eq_ok h
      obtain ⟨hself2Eq, habsSound⟩ := Inv.of_absent_arguments hp1.inv habs
      rw [hself2Eq] at h2
      obtain ⟨⟨_, hm⟩, hhm, h3⟩ := bind_eq_ok h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
      have hpIns := Inv.setSignature hp1.inv hhm hdsPost habsSound
      exact ⟨G1, hp1.trans hpIns, hdsPost, habsSound⟩
    | Err e1 =>
      change (if core.option.Option.is_some self1.aborted = true then _ else _) = ok (r, en') at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      · obtain ⟨spent, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, (by receipt)⟩
        · obtain ⟨sig0, hsig0, h2⟩ := bind_eq_ok h
          have hsig0Arg := sig_default_eq hsig0
          obtain ⟨⟨absMask, self2⟩, habs, h3⟩ := bind_eq_ok h2
          have hpN := EnginePost.of_failure (o := none) hp1.inv
          obtain ⟨hself2Eq, habsSound⟩ := Inv.of_absent_arguments hpN.inv habs
          rw [hself2Eq] at h3
          obtain ⟨⟨_, hm⟩, hhm, h4⟩ := bind_eq_ok h3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
          have hVac : ∀ j, j < 64 → sig0.argument_props.val.testBit j = true →
              Evidence W G1.locals .independent (.sigArg n j) := fun j _ hbit => by
            rw [hsig0Arg, u64_zero_testBit] at hbit; cases hbit
          have hpIns := Inv.setSignature hpN.inv hhm hVac habsSound
          exact ⟨G1, (hp1.trans hpN).trans hpIns, hVac, habsSound⟩

/-! ### 5. `static_proof` -/

theorem static_proof_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    StaticProofSpec W (Proof.Core.static_proof (Proof.Core.body fs)) := by
  unfold StaticProofSpec
  intro G Δ en en' v r hinv h
  rw [Proof.Core.static_proof.eq_body] at h
  core_opaque dsimp only [Proof.Core.static_proof.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v2, _, h⟩ := bind_eq_ok h
  cases v2 with
  | Neutral hd sp =>
    cases hd with
    | Var _ ty | Let _ ty =>
      dsimp only at h
      split at h
      · obtain ⟨v3, _, h⟩ := bind_eq_ok h
        obtain ⟨b, _, h⟩ := bind_eq_ok h
        cases b <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩
    | Const n _ _ =>
      obtain ⟨k, _, h⟩ := bind_eq_ok h
      by_cases hge : k ≥ 64#u32
      · simp only [hge, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩
      · simp only [hge, ↓reduceIte] at h
        obtain ⟨⟨r1, self1⟩, hsig, h⟩ := bind_eq_ok h
        obtain ⟨G1, hp1, _⟩ := ih.signature hinv hsig
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, fun _ hf => by cases hf; receipt⟩
        | Ok val =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, fun _ hf => by cases hf⟩
    | Local _ | Proj _ _ _ | Stuck _ =>
      dsimp only at h
      split at h <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩)
  | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩

/-! ### 6. `proof_irrelevant` -/

theorem proof_irrelevant_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ProofIrrelevantSpec W (Proof.Core.proof_irrelevant (Proof.Core.body fs)) := by
  unfold ProofIrrelevantSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.proof_irrelevant.eq_body] at h
  core_opaque dsimp only [Proof.Core.proof_irrelevant.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨bx, hbx, h⟩ := bind_eq_ok h
  cases bx with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | false =>
    have hnotX : ¬ IsTypeOrLit ax := view_is_type_or_literal_spec hvw hxR hbx
    obtain ⟨by_, hby, h⟩ := bind_eq_ok h
    cases by_ with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      have hnotY : ¬ IsTypeOrLit ay := view_is_type_or_literal_spec hvw hyR hby
      obtain ⟨⟨r1, self1⟩, hsp1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hspR1⟩ := ih.static_proof hinv hsp1
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, hspR1 _ rfl⟩
      | Ok val =>
        obtain ⟨b2, _, h⟩ := bind_eq_ok h
        cases b2 with
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, fun hc => by cases hc⟩
        | false =>
          obtain ⟨⟨r2, self2⟩, hsp2, h⟩ := bind_eq_ok h
          obtain ⟨G2, hp2, hspR2⟩ := ih.static_proof hp1.inv hsp2
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, hspR2 _ rfl⟩
          | Ok val1 =>
            obtain ⟨b3, _, h⟩ := bind_eq_ok h
            cases b3 with
            | true =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, fun hc => by cases hc⟩
            | false =>
              have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
              have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
              obtain ⟨⟨r3, self3⟩, hvtX, h⟩ := bind_eq_ok h
              obtain ⟨G3, hp3, hvtXPost⟩ := ih.value_type hp2.inv (hxR.mono hp12.ext)
                (hp12.sameD.symm ▸ haxB) (hG2x ▸ hxA) hvtX
              have hp13 := hp12.trans hp3
              cases r3 with
              | Err _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G3, hp13, hvtXPost⟩
              | Ok txV =>
                obtain ⟨tx, htxR, htxSc, htxU, htxEv⟩ := hvtXPost
                rw [hG2x] at htxU htxEv
                have htxB3 : tx.Below self3.d.val := hp13.sameD.symm ▸ htxSc en.d.val haxB
                obtain ⟨⟨r4, self4⟩, hprop, h⟩ := bind_eq_ok h
                obtain ⟨G4, hp4, hpropPost⟩ := ih.is_prop_type hp3.inv htxR htxB3 (htxU Δ hxA) hprop
                have hp14 := hp13.trans hp4
                cases r4 with
                | Err _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G4, hp14, hpropPost⟩
                | Ok isP =>
                  cases isP with
                  | false =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G4, hp14, fun hc => by cases hc⟩
                  | true =>
                    have hG4y : G4.handles.val y = G.handles.val y := hp14.ghost.valOrigin hyR
                    obtain ⟨⟨r5, self5⟩, hvtY, h⟩ := bind_eq_ok h
                    obtain ⟨G5, hp5, hvtYPost⟩ := ih.value_type hp4.inv (hyR.mono hp14.ext)
                      (hp14.sameD.symm ▸ hayB) (hG4y ▸ hyA) hvtY
                    have hp15 := hp14.trans hp5
                    cases r5 with
                    | Err _ =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G5, hp15, hvtYPost⟩
                    | Ok tyV =>
                      obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtYPost
                      rw [hG4y] at htyU htyEv
                      have htxU5 : UsableBy (G.handles.val x) (G5.handles.val txV) := by
                        rw [(hp4.trans hp5).ghost.valOrigin htxR]; exact htxU
                      have htyB5 : ty.Below self5.d.val := hp15.sameD.symm ▸ htySc en.d.val hayB
                      obtain ⟨⟨r6, self6⟩, hconv, h⟩ := bind_eq_ok h
                      obtain ⟨r7, hr7, h⟩ := bind_eq_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      obtain ⟨G6, hp6, hconvPost⟩ := ih.conv_types hp5.inv
                        (htxR.mono (hp4.ext.trans hp5.ext)) htyR
                        ((hp4.trans hp5).sameD.symm ▸ htxB3) htyB5
                        (htxU5 Δ hxA) (htyU Δ hyA) hconv
                      have hp16 := hp15.trans hp6
                      unfold core.result.Result.map at hr7
                      cases r6 with
                      | Err e6 =>
                        cases Result.ok_injective hr7
                        exact ⟨G6, hp16, hconvPost⟩
                      | Ok bEq =>
                        unfold core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
                          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr7
                        simp only [bind_ok] at hr7
                        cases Result.ok_injective hr7
                        refine ⟨G6, hp16, fun hsome => ?_⟩
                        have hbEq : bEq = true := Option.some.inj hsome
                        subst hbEq
                        obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                        have hJoinT : ((G5.handles.val txV).join (G5.handles.val tyV)).Refines
                            ((G.handles.val x).join (G.handles.val y)) :=
                          origin_join_refines_sg (htxU5.trans huX) (htyU.trans huY)
                        have htxEv6 := Evidence.mono_locals (hp4.trans (hp5.trans hp6)).ghost.locals htxEv
                        have hpropEv6 := Evidence.mono_locals (hp5.trans hp6).ghost.locals hpropPost
                        have htyEv6 := Evidence.mono_locals hp6.ghost.locals htyEv
                        have hConvT := hconvPost rfl
                        intro Δ' hcur hal
                        have hxD := htxEv6 Δ' hcur (huX Δ' hal)
                        have hpD := hpropEv6 Δ' hcur (htxU Δ' (huX Δ' hal))
                        have hyD := htyEv6 Δ' hcur (huY Δ' hal)
                        rcases hConvT Δ' hcur (hJoinT Δ' hal) with h1 | h2
                        · exact .inl (.convProof (dir := true) hnotX hnotY hxD hpD hyD
                            (fun _ => h1) (fun h => by cases h))
                        · exact .inl (.convProof (dir := false) hnotX hnotY hxD hpD hyD
                            (fun h => by cases h) (fun _ => h2))

/-! ### 7. `conv_spines_loop` -/

theorem conv_spines_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvSpinesLoopSpec W (Proof.Core.conv_spines_loop (Proof.Core.body fs)) := by
  unfold ConvSpinesLoopSpec
  intro G Δ iter en x y sx sy ax lenx ay leny ignorable e1 c s s1 sdm e2 c1
    hx xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn h
  rw [Proof.Core.conv_spines_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_spines_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_sg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    refine ⟨fun en' hc => ?_, fun _ _ _ _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun Δ' _ _ hprev => by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hprev
      exact hprev⟩
  · obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hltXVs : iter.start.val < xVs.length := by rw [hforX.length_eq]; omega
    have hltYVs : iter.start.val < yVs.length := by rw [hforY.length_eq]; omega
    have hltXs : iter.start.val < xs.length := by omega
    have hltYs : iter.start.val < ys.length := by omega
    have htakeX : xs.take (iter.start.val + 1) = xs.take iter.start.val ++ [xs[iter.start.val]'hltXs] :=
      take_succ_append_sg hltXs
    have htakeY : ys.take (iter.start.val + 1) = ys.take iter.start.val ++ [ys[iter.start.val]'hltYs] :=
      take_succ_append_sg hltYs
    have htakeLen : (xs.take iter.start.val).length = iter.start.val :=
      List.length_take_of_le (by omega)
    have hs2Spec :
        (∀ it2, s2 = .inl it2 → it2 = iter1) ∧
        (∀ t, s2 = .inr t →
          iter.start.val < 64 ∧ ignorable.val.testBit iter.start.val = true ∧
          t = (en, x, y, sx, sy, ax, lenx, ay, leny, ignorable, iter1, e1, c, s, s1, sdm, e2, c1)) := by
      by_cases hi64 : iter.start < 64#usize
      · simp only [hi64, ↓reduceIte] at hs2
        have hi64v : iter.start.val < 64 := hi64
        obtain ⟨sh, hsh, hs2⟩ := bind_eq_ok hs2
        obtain ⟨andV, handV, hs2⟩ := bind_eq_ok hs2
        simp only [lift] at handV; cases Result.ok_injective handV
        by_cases hne0 : (ignorable &&& sh) = 0#u64
        · simp only [hne0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact ⟨(fun _ hc => by cases hc; rfl), (fun _ hc => by cases hc)⟩
        · have hneB : ((ignorable &&& sh) != 0#u64) = true := bne_iff_ne.mpr hne0
          simp only [hneB, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact ⟨(fun _ hc => by cases hc),
            (fun _ hc => by cases hc; exact ⟨hi64v, u64_and_bit_ne_zero hi64v hsh hne0, rfl⟩)⟩
      · simp only [hi64, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        exact ⟨(fun _ hc => by cases hc; rfl), (fun _ hc => by cases hc)⟩
    cases s2 with
    | inr t =>
      obtain ⟨hi64, hbit, rfl⟩ := hs2Spec.2 t rfl
      obtain ⟨n, us, cls, rfl, hIgnEntry⟩ := hIgn iter.start.val hi64 hbit
      have hrec := ih.conv_spines_loop hinv (by rw [hiter1S, hiter1E]; omega)
        (hiter1E ▸ hEndX) (hiter1E ▸ hEndY)
        (fun j hj => hXArgs j (hiter1E ▸ hj)) (fun j hj => hYArgs j (hiter1E ▸ hj))
        hforX hforY hxB hyB hoA hxU hyU hIgn h
      refine ⟨fun en' hc => ?_, fun r' en' it' bk hc => hrec.2 r' en' it' bk hc⟩
      obtain ⟨G', hp', hcont⟩ := hrec.1 en' hc
      refine ⟨G', hp', fun Δ' hext hal hprev => ?_⟩
      rw [hiter1S, htakeX, htakeY] at hcont
      apply hcont Δ' hext hal
      rcases hIgnEntry with hsigEv | habs
      · exact .spinesProof hprev (by rw [htakeLen]; exact hi64)
          (by rw [htakeLen]; exact evidence_of_extends (Evidence.mono_locals hp'.ghost.locals hsigEv) hext trivial)
      · exact .spinesAbsent hprev (by rw [htakeLen]; exact hi64) (by rw [htakeLen]; exact habs)
    | inl it2 =>
      rw [hs2Spec.1 it2 rfl] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨aV, haIdx, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨bV, hbIdx, h⟩ := bind_eq_ok h
      obtain ⟨bne, hbne, h⟩ := bind_eq_ok h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
      have hi1Val : i1.val = ax.val + iter.start.val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
          (by rw [hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs])
      have hi2Val : i2.val = ay.val + iter.start.val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
          (by rw [hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs])
      have haGet := vec_index_usize_sg haIdx
      rw [hi1Val, hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs, Option.some.injEq] at haGet
      have hbGet := vec_index_usize_sg hbIdx
      rw [hi2Val, hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs, Option.some.injEq] at hbGet
      have haR : ReadsVal (EngineRd en) aV (xs[iter.start.val]'hltXs) := by
        rw [← haGet]; exact forall₂_get_sg hforX hltXVs
      have hbR : ReadsVal (EngineRd en) bV (ys[iter.start.val]'hltYs) := by
        rw [← hbGet]; exact forall₂_get_sg hforY hltYVs
      have haMem : aV ∈ xVs := by rw [← haGet]; exact List.getElem_mem hltXVs
      have hbMem : bV ∈ yVs := by rw [← hbGet]; exact List.getElem_mem hltYVs
      have hs3Spec :
          (∀ self1, s3 = .inl self1 →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              ConversionEvidence W G1.locals o (xs[iter.start.val]'hltXs) (ys[iter.start.val]'hltYs)) ∧
          (∀ r' self1 it bk, s3 = .inr (r', self1, it, bk) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ val, r' = .Ok val → val = false) ∧
          (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) := by
        cases bne with
        | false =>
          cases Result.ok_injective hs3
          have habEq : aV = bV := by
            unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbne
            by_contra hne
            simp [nbe.V.Insts.CoreCmpPartialEqV.eq, hne] at hbne
          subst habEq
          have hValEq : xs[iter.start.val]'hltXs = ys[iter.start.val]'hltYs := haR.functional hbR
          exact ⟨fun _ hc => by
              cases hc
              exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .inl (hValEq ▸ .convRefl)⟩,
            fun _ _ _ _ hc => by cases hc⟩
        | true =>
          obtain ⟨⟨rConv, self1⟩, hconv, hs3⟩ := bind_eq_ok hs3
          obtain ⟨G1, hp1, hconvPost⟩ := ih.conv hinv haR hbR
            (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
            (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) hconv
          cases rConv with
          | Err eConv =>
            cases Result.ok_injective hs3
            exact ⟨(fun _ hc => by cases hc),
              (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; receipt)⟩)⟩
          | Ok bConv =>
            cases bConv with
            | false =>
              cases Result.ok_injective hs3
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
            | true =>
              cases Result.ok_injective hs3
              have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
              exact ⟨(fun _ hc => by
                  cases hc
                  exact ⟨G1, hp1, fun Δ' hcur hal => hconvPost rfl Δ' hcur (hJoin Δ' hal)⟩),
                (fun _ _ _ _ hc => by cases hc)⟩
      cases s3 with
      | inr p =>
        rcases p with ⟨r', self1, it, bk⟩
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact hs3Spec.2 r' self1 it bk rfl)⟩
      | inl self1 =>
        obtain ⟨G1, hp1, hConvStep⟩ := hs3Spec.1 self1 rfl
        have hXArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ax.val + j]? = xVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
          have hg0 := hXArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hYArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ay.val + j]? = yVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
          have hg0 := hYArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact hxU u hu
        have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact hyU u hu
        have hIgn1 : ∀ j, j < 64 → ignorable.val.testBit j = true →
            ∃ n us cls, hx = .const n us cls ∧
              (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j) := by
          intro j hj hbit
          obtain ⟨n, us, cls, hhx, hdisj⟩ := hIgn j hj hbit
          exact ⟨n, us, cls, hhx, hdisj.imp (Evidence.mono_locals hp1.ghost.locals) id⟩
        have hrec := ih.conv_spines_loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
          hoA hxU1 hyU1 hIgn1 h
        refine ⟨fun en' hc => ?_, fun r' en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hcont⟩ := hrec.1 en' hc
          refine ⟨G2, hp1.trans hp2, fun Δ' hext hal hprev => ?_⟩
          rw [hiter1S, htakeX, htakeY] at hcont
          apply hcont Δ' hext hal
          rcases convEvidence_of_extends (ConversionEvidence.mono_locals hp2.ghost.locals hConvStep) hext hal with h1 | h2
          · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
          · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

/-! ### 8. `conv_spines` -/

theorem conv_spines_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvSpinesSpec W (Proof.Core.conv_spines (Proof.Core.body fs)) := by
  unfold ConvSpinesSpec
  intro G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h
  rw [Proof.Core.conv_spines.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_spines.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨⟨hdx, sx⟩, hspX, h⟩ := bind_eq_ok h
  obtain ⟨_, hViewY, h⟩ := bind_eq_ok h
  obtain ⟨⟨hdy, sy⟩, hspY, h⟩ := bind_eq_ok h
  have hslotX := view_spine_spec_sg hvw hspX
  have hslotY := view_spine_spec_sg hViewY hspY
  by_cases hsxy : sx = sy
  · subst hsxy
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hxsys : xs = ys := by
      cases hxR with | neutral hsv1 _ hs1 =>
        cases hyR with | neutral hsv2 _ hs2 =>
          rw [hslotX] at hsv1; cases hsv1
          rw [hslotY] at hsv2; cases hsv2
          exact hs1.functional hs2
    subst hxsys
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => Derives.spines_refl _⟩
  · simp [hsxy] at h
    obtain ⟨ix, hix, h⟩ := bind_eq_ok h
    obtain ⟨spX, hspXIdx, h⟩ := bind_eq_ok h
    obtain ⟨axU, haxU, h⟩ := bind_eq_ok h
    obtain ⟨lenx, hlenx, h⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h⟩ := bind_eq_ok h
    obtain ⟨spY, hspYIdx, h⟩ := bind_eq_ok h
    obtain ⟨ayU, hayU, h⟩ := bind_eq_ok h
    obtain ⟨leny, hleny, h⟩ := bind_eq_ok h
    split at h
    · rename_i hlenValEq
      have hlenEq : lenx = leny := UScalar.eq_of_val_eq hlenValEq
      subst hlenEq
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hv2Eq : v2 = .Neutral hdx sx :=
        Option.some.inj ((view_val_slot hvw1 hv2).symm.trans hslotX)
      rw [hv2Eq] at hs2
      have hs2Spec :
          (∀ self1 ign, s2 = .inl (self1, ign) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              ∀ j, j < 64 → ign.val.testBit j = true →
                ∃ n us cls, hx = .const n us cls ∧
                  (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) ∧
          (∀ r' self1, s2 = .inr (r', self1) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ ∃ e, r' = .Err e ∧ FailureIn W G1 Δ self1 e) := by
        cases hdx with
        | Const n lvls cls =>
          obtain ⟨⟨rSig, self1⟩, hsig, hs2⟩ := bind_eq_ok hs2
          obtain ⟨G1, hp1, hsigPost⟩ := ih.signature hinv hsig
          cases rSig with
          | Err eSig =>
            cases Result.ok_injective hs2
            exact ⟨(fun _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G1, hp1, eSig, rfl, hsigPost⟩)⟩
          | Ok sig =>
            obtain ⟨ign, hign, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            unfold nbe.Signature.ignorable at hign
            cases Result.ok_injective hign
            obtain ⟨us, rfl⟩ : ∃ us, hx = .const n us cls := by
              cases hxR with | neutral hsv hhd _ =>
                rw [hslotX] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
            refine ⟨fun _ _ hc => ?_, fun _ _ hc => by cases hc⟩
            cases hc
            refine ⟨G1, hp1, fun j hj hbit => ?_⟩
            rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
            rcases hbit with hp | ha
            · exact ⟨n, us, cls, rfl, .inl (hsigPost.1 j hj hp)⟩
            · exact ⟨n, us, cls, rfl, .inr (hsigPost.2 j hj ha)⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          cases Result.ok_injective hs2
          exact ⟨fun _ _ hc => by
              cases hc
              exact ⟨G, EnginePost.refl hinv, fun j _ hbit => by rw [u64_zero_testBit] at hbit; cases hbit⟩,
            fun _ _ hc => by cases hc⟩
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', self1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, hp1, e, rfl, hfe⟩ := hs2Spec.2 r' self1 rfl
        exact ⟨G1, hp1, hfe⟩
      | inl p2 =>
        rcases p2 with ⟨self1, ign⟩
        obtain ⟨G1, hp1, hIgn⟩ := hs2Spec.1 self1 ign rfl
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        obtain ⟨xVs, hxH, hforX, huXVs, hxsBel⟩ := neu_spine_info_sg hinv hslotX hxR
        obtain ⟨yVs, hyH, hforY, huYVs, hysBel⟩ := neu_spine_info_sg hinv hslotY hyR
        have hspXGet : en.s.spines.val[sx.val]? = some spX := by
          have hixV : ix.val = sx.val := by
            simp only [lift] at hix; cases Result.ok_injective hix; exact usize_cast_u32_val_sg sx
          rw [← hixV]; exact vec_index_usize_sg hspXIdx
        have hspYGet : en.s.spines.val[sy.val]? = some spY := by
          have hiyV : iy.val = sy.val := by
            simp only [lift] at hiy; cases Result.ok_injective hiy; exact usize_cast_u32_val_sg sy
          rw [← hiyV]; exact vec_index_usize_sg hspYIdx
        obtain ⟨hxVsLen, hxArgsGet⟩ := spine_handles_get_sg (hp1.ext.spines _ _ hspXGet) (hxH.mono hp1.ext)
        obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_sg (hp1.ext.spines _ _ hspYGet) (hyH.mono hp1.ext)
        have haxUVal : axU.val = spX.start.val := by
          simp only [lift] at haxU; cases Result.ok_injective haxU; exact usize_cast_u32_val_sg spX.start
        have hayUVal : ayU.val = spY.start.val := by
          simp only [lift] at hayU; cases Result.ok_injective hayU; exact usize_cast_u32_val_sg spY.start
        have hlenxVal : lenx.val = spX.len.val := by
          simp only [lift] at hlenx; cases Result.ok_injective hlenx; exact usize_cast_u32_val_sg spX.len
        have hlenyVal : lenx.val = spY.len.val := by
          simp only [lift] at hleny; cases Result.ok_injective hleny; exact usize_cast_u32_val_sg spY.len
        have hEndX : lenx.val = xs.length := by rw [hlenxVal, ← hxVsLen, hforX.length_eq]
        have hEndY : lenx.val = ys.length := by rw [hlenyVal, ← hyVsLen, hforY.length_eq]
        let oJoin := (G.handles.val x).join (G.handles.val y)
        obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
        have huXVs1 : ∀ u ∈ xVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact (huXVs u hu).trans huX
        have huYVs1 : ∀ u ∈ yVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact (huYVs u hu).trans huY
        have hloop := ih.conv_spines_loop hp1.inv (Nat.zero_le _) hEndX hEndY
          (fun j hj => by rw [haxUVal]; exact hxArgsGet j (hlenxVal ▸ hj))
          (fun j hj => by rw [hayUVal]; exact hyArgsGet j (hlenyVal ▸ hj))
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxsBel _ hxB a ha)
          (fun b hb => hp1.sameD.symm ▸ hysBel _ hyB b hb)
          hoJoinA huXVs1 huYVs1 hIgn hs3
        cases s3 with
        | inl e2 =>
          obtain ⟨G2, hp2, hcont⟩ := hloop.1 e2 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G2, hp1.trans hp2, fun _ Δ' hcur hal => ?_⟩
          exact hcont Δ' (fun i l hl => by rw [hcur i]; exact hl) hal .spinesNil
        | inr p3 =>
          rcases p3 with ⟨r', e2, it, bk⟩
          obtain ⟨G2, hp2, hfalse⟩ := hloop.2 r' e2 it bk rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G2, hp1.trans hp2, ?_⟩
          cases r' with
          | Err _ => exact hfalse.2 _ rfl
          | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-- A scoped child that returns its result keeps its evidence. A local refusal
can only return an undecided comparison. -/
theorem scoped_spines_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvSpinesSpec W (Proof.Core.scoped_spines (Proof.Core.body fs)) := by
  intro G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h
  rw [Proof.Core.scoped_spines.eq_body] at h
  core_opaque dsimp only [Proof.Core.scoped_spines.body] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨child, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun h => by cases h⟩
  have start := hinv.withProbe (some child)
  obtain ⟨⟨res, out⟩, call, h⟩ := bind_eq_ok h
  obtain ⟨G', post, evidence⟩ := ih.conv_spines start.inv hxR hyR hxB hyB hxA hyA call
  have base := start.trans post
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨remaining, _, h⟩ := bind_eq_ok h
  obtain ⟨failed, _, h⟩ := bind_eq_ok h
  have keep : ∀ ab, ok (res, { out with probe := some remaining, aborted := ab }) = ok (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match (generalizing := false) r with
        | .Err f => FailureIn W G' Δ en' f
        | .Ok b => b = true → Evidence W G'.locals ((G.handles.val x).join (G.handles.val y)) (.spines hx xs ys) := by
    intro ab result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact ⟨G', base.trans (post.inv.withProbeAborted (some remaining) ab), by cases res <;> exact evidence⟩
  split at h
  · obtain ⟨⟨ab, refused⟩, _, h⟩ := bind_eq_ok h
    change (if refused = true then _ else _) = _ at h
    split at h
    · change (if core.option.Option.is_none out.wanted = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · exact keep ab h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have cleared := post.inv.withProbeAborted (some remaining) none
          exact ⟨G', (base.trans cleared).trans (EnginePost.of_failure cleared.inv), fun h => by cases h⟩
      · exact keep ab h
    · exact keep ab h
  · exact keep out.aborted h

theorem Inv.setSearchProbe {W G Δ} {en : nbe.Engine} (inv : Inv W G Δ en)
    (mode : nbe.SpineSearch) (probe : Option U32) (ab : Option nbe.ProbeAbort) :
    EnginePost W G Δ en { en with spine_search := mode, probe := probe, aborted := ab } G :=
  inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.trialEvals

/-- Only the recursive conversion supplies positive evidence for a retry. -/
theorem retry_argument_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.retry_argument (Proof.Core.body fs)) := by
  intro G Δ en en' x y ax ay r hinv hxR hyR hxB hyB hxA hyA h
  rw [Proof.Core.retry_argument.eq_body] at h
  core_opaque dsimp only [Proof.Core.retry_argument.body] at h
  have mark := hinv.setDiverged
  have start := mark.trans (mark.inv.setSearchProbe .Scoped (some nbe.PROBE_BUDGET) en.aborted)
  obtain ⟨⟨res, out⟩, call, h⟩ := bind_eq_ok h
  obtain ⟨G', post, evidence⟩ := ih.conv start.inv (hxR.mono start.ext) (hyR.mono start.ext)
    hxB hyB hxA hyA call
  have reset := (start.trans post).trans (post.inv.setSearchProbe en.spine_search none none)
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G', reset.trans (EnginePost.of_failure reset.inv), fun h => by cases h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G', reset, by cases res <;> exact evidence⟩

/-! ### 9. `probe_spines_loop` -/

/-- The credit register selects a budget. Its saved handles need no slot readings. -/
theorem Inv.setRetry {W G Δ} {en : nbe.Engine} (inv : Inv W G Δ en)
    (credit : Option (nbe.V × nbe.V × U32)) :
    EnginePost W G Δ en { en with retry := credit } G :=
  inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.trialEvals

theorem EnginePost.pooledAbort {W G G' Δ} {en out : nbe.Engine}
    (post : EnginePost W G Δ en out G') (credit : Option (nbe.V × nbe.V × U32)) :
    EnginePost W G Δ en { out with
      s := { out.s with speculative := true }, retry := credit, failure := none } G' := by
  have clear := post.trans (EnginePost.of_failure (o := none) post.inv)
  have mark := clear.trans clear.inv.setSpeculative
  exact mark.trans (mark.inv.setRetry credit)

private theorem probe_mask {iter iter1 : core.ops.range.Range Usize} {en : nbe.Engine}
    {ignorable : U64} {decided : Bool}
    {s2 : core.ops.range.Range Usize ⊕ (nbe.Engine × Bool × core.ops.range.Range Usize)}
    (hs2 : (if iter.start < 64#usize then do
      let sh ← lift (UScalar.wrapping_shl_UScalar 1#u64 iter.start)
      let bits ← lift (ignorable &&& sh)
      if bits != 0#u64 then ok (Sum.inr (en, decided, iter1)) else ok (Sum.inl iter1)
    else ok (Sum.inl iter1)) = ok s2) :
    (∀ it2, s2 = .inl it2 → it2 = iter1) ∧
    (∀ e' dec' it2, s2 = .inr (e', dec', it2) →
      iter.start.val < 64 ∧ ignorable.val.testBit iter.start.val = true ∧
      e' = en ∧ dec' = decided ∧ it2 = iter1) := by
  by_cases hi64 : iter.start < 64#usize
  · simp only [hi64, ↓reduceIte] at hs2
    have hi64v : iter.start.val < 64 := hi64
    obtain ⟨sh, hsh, hs2⟩ := bind_eq_ok hs2
    obtain ⟨andV, handV, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at handV; cases Result.ok_injective handV
    by_cases hne0 : (ignorable &&& sh) = 0#u64
    · simp only [hne0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs2
      cases Result.ok_injective hs2
      exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ _ hc => by cases hc)⟩
    · have hneB : ((ignorable &&& sh) != 0#u64) = true := bne_iff_ne.mpr hne0
      simp only [hneB, ↓reduceIte] at hs2
      cases Result.ok_injective hs2
      exact ⟨(fun _ hc => by cases hc),
        (fun _ _ _ hc => by cases hc; exact ⟨hi64v, u64_and_bit_ne_zero hi64v hsh hne0, rfl, rfl, rfl⟩)⟩
  · simp only [hi64, ↓reduceIte] at hs2
    cases Result.ok_injective hs2
    exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ _ hc => by cases hc)⟩

/-- Both ways of advancing a probe transport the same argument readings,
origins and proof of conversion for the prefix already visited. -/
private theorem probe_resume {W : World} {fn} (loop : ProbeSpinesLoopSpec W fn)
    {G G1 : Ghost} {Δ : Ctx} {iter iter1 : core.ops.range.Range Usize} {en e3 : nbe.Engine}
    {x y : nbe.V} {dec3 : Bool}
    {sx sy : U32} {ax lenx ay leny : Usize} {ignorable : U64} {decided : Bool}
    {e1 : env.Environment} {c : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c1 : synthetic.Context}
    {hx : CHead} {xVs yVs : List nbe.V} {xs ys : List CVal} {o : LocalOrigin}
    {out : _root_.Sum (Bool × nbe.Engine) ProbeSpinesErrRet}
    (hp1 : EnginePost W G Δ en e3 G1)
    (hlt : iter.start.val < iter.«end».val) (hiter1S : iter1.start.val = iter.start.val + 1)
    (hiter1E : iter1.«end» = iter.«end»)
    (hEndX : iter.«end».val = xs.length) (hEndY : iter.«end».val = ys.length)
    (hXArgs : ∀ j < iter.«end».val, en.s.spine_args.val[ax.val + j]? = xVs[j]?)
    (hYArgs : ∀ j < iter.«end».val, en.s.spine_args.val[ay.val + j]? = yVs[j]?)
    (hforX : List.Forall₂ (ReadsVal (EngineRd en)) xVs xs)
    (hforY : List.Forall₂ (ReadsVal (EngineRd en)) yVs ys)
    (hxB : ∀ a ∈ xs, a.Below en.d.val) (hyB : ∀ b ∈ ys, b.Below en.d.val)
    (hoA : o.Allows Δ)
    (hxU : ∀ u ∈ xVs, UsableBy o (G.handles.val u)) (hyU : ∀ u ∈ yVs, UsableBy o (G.handles.val u))
    (hIgn : ∀ j, j < 64 → ignorable.val.testBit j = true →
      ∃ n us cls, hx = .const n us cls ∧ (Evidence W G.locals .independent (.sigArg n j) ∨ AbsentArg W n j))
    (hstep : dec3 = true → decided = true ∧
      ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals → o.Allows Δ' →
        Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
        Derives W Δ' (.spines hx (xs.take (iter.start.val + 1)) (ys.take (iter.start.val + 1))))
    (h : fn iter1 e3 x y sx sy ax lenx ay leny ignorable dec3 e1 c s s1 s2 e2 c1 = ok out) :
    (∀ b en', out = .inl (b, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        (b = true → decided = true ∧
          ∀ Δ', LocalsExtends (G'.locals Δ'.context) Δ'.locals → o.Allows Δ' →
            Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
            Derives W Δ' (.spines hx xs ys))) ∧
    (∀ t, out = .inr t →
      ∃ G', EnginePost W G Δ en t.2 G' ∧ (∀ val, t.1 = .Ok val → val = false) ∧
        ∀ f, t.1 = .Err f → FailureIn W G' Δ t.2 f) := by
  have hXArgs1 : ∀ j < iter1.«end».val, e3.s.spine_args.val[ax.val + j]? = xVs[j]? := by
    intro j hj
    have hj' : j < iter.«end».val := hiter1E ▸ hj
    have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
    have hg0 := hXArgs j hj'
    rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
    exact hp1.ext.spine_args _ _ hg0
  have hYArgs1 : ∀ j < iter1.«end».val, e3.s.spine_args.val[ay.val + j]? = yVs[j]? := by
    intro j hj
    have hj' : j < iter.«end».val := hiter1E ▸ hj
    have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
    have hg0 := hYArgs j hj'
    rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
    exact hp1.ext.spine_args _ _ hg0
  have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforX hu
    rw [hp1.ghost.valOrigin hru]; exact hxU u hu
  have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforY hu
    rw [hp1.ghost.valOrigin hru]; exact hyU u hu
  have hIgn1 : ∀ j, j < 64 → ignorable.val.testBit j = true →
      ∃ n us cls, hx = .const n us cls ∧
        (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j) := by
    intro j hj hbit
    obtain ⟨n, us, cls, hhx, hdisj⟩ := hIgn j hj hbit
    exact ⟨n, us, cls, hhx, hdisj.imp (Evidence.mono_locals hp1.ghost.locals) id⟩
  have hrec := loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
    (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
    (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
    (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
    (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
    hoA hxU1 hyU1 hIgn1 h
  refine ⟨fun b en' hc => ?_, fun t hc => ?_⟩
  · obtain ⟨G2, hp2, hcont⟩ := hrec.1 b en' hc
    refine ⟨G2, hp1.trans hp2, fun hb => ?_⟩
    obtain ⟨hdec3, hcont'⟩ := hcont hb
    obtain ⟨hdec, hstep'⟩ := hstep hdec3
    rw [hiter1S] at hcont'
    exact ⟨hdec, fun Δ' hext hal hprev =>
      hcont' Δ' hext hal
        (hstep' Δ' (localsExtends_of_grows hp2.ghost.locals hext) hal hprev)⟩
  · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 t hc
    exact ⟨G2, hp1.trans hp2, hfalse⟩

private theorem probe_arg {en : nbe.Engine} {vs : List nbe.V} {xs : List CVal}
    {start base i : Usize} {v : nbe.V}
    (reads : List.Forall₂ (ReadsVal (EngineRd en)) vs xs) (lt : start.val < xs.length)
    (args : en.s.spine_args.val[base.val + start.val]? = vs[start.val]?)
    (add : lift (Usize.wrapping_add base start) = ok i)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) en.s.spine_args i = ok v) :
    ReadsVal (EngineRd en) v (xs[start.val]'lt) ∧ v ∈ vs := by
  have bound : start.val < vs.length := reads.length_eq.symm ▸ lt
  have pos := usize_wrapping_add_index_val (slots := en.s.spine_args) add
    (by rw [args, List.getElem?_eq_getElem bound])
  have eq := vec_index_usize_sg read
  rw [pos, args, List.getElem?_eq_getElem bound, Option.some.injEq] at eq
  subst v
  exact ⟨forall₂_get_sg reads bound, List.getElem_mem bound⟩

open scoped Model.ProofParts in
start_proof probe_spines_loop_step_parts {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ProbeSpinesLoopSpec W (Proof.Core.probe_spines_loop (Proof.Core.body fs)) := by
  unfold ProbeSpinesLoopSpec
  intro G Δ iter en x y sx sy ax lenx ay leny ignorable decided e1 c s s1 sdm e2 c1
    hx xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn h
  rw [Proof.Core.probe_spines_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.probe_spines_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_sg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    refine ⟨fun b en' hc => ?_, fun _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun hb => ⟨hb, fun Δ' _ _ hprev => by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hprev
      exact hprev⟩⟩
  case' inr =>
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hltXs : iter.start.val < xs.length := hEndX ▸ hlt
    have hltYs : iter.start.val < ys.length := hEndY ▸ hlt
    have htakeX : xs.take (iter.start.val + 1) = xs.take iter.start.val ++ [xs[iter.start.val]'hltXs] :=
      take_succ_append_sg hltXs
    have htakeY : ys.take (iter.start.val + 1) = ys.take iter.start.val ++ [ys[iter.start.val]'hltYs] :=
      take_succ_append_sg hltYs
    have htakeLen : (xs.take iter.start.val).length = iter.start.val :=
      List.length_take_of_le (Nat.le_of_lt hltXs)
    have hs2Spec := probe_mask (iter := iter) hs2
    suffices hs3Spec :
        (∀ e3 dec3 it3, s3 = .inl (e3, dec3, it3) →
          it3 = iter1 ∧ ∃ G1, EnginePost W G Δ en e3 G1 ∧
            (dec3 = true → decided = true ∧
              ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals → o.Allows Δ' →
                Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
                Derives W Δ' (.spines hx (xs.take (iter.start.val + 1)) (ys.take (iter.start.val + 1))))) ∧
        (∀ t, s3 = .inr (.inl t) →
          ∃ G1 e3, EnginePost W G Δ en e3 G1 ∧
            t = (e3, x, y, sx, sy, ax, lenx, ay, leny, ignorable, decided, iter1, e1, c, s, s1, sdm, e2, c1) ∧
            ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals → o.Allows Δ' →
              Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
              Derives W Δ' (.spines hx (xs.take (iter.start.val + 1)) (ys.take (iter.start.val + 1)))) ∧
        (∀ t, s3 = .inr (.inr t) →
          ∃ G1, EnginePost W G Δ en t.2 G1 ∧ (∀ val, t.1 = .Ok val → val = false) ∧
          (∀ f, t.1 = .Err f → FailureIn W G1 Δ t.2 f)) by
      cases s3 with
      | inl p =>
        rcases p with ⟨e3, dec3, it3⟩
        obtain ⟨hit3Eq, G1, hp1, hstep⟩ := hs3Spec.1 e3 dec3 it3 rfl
        subst it3
        exact probe_resume (fn := Proof.Core.probe_spines_loop fs) ih.probe_spines_loop hp1 hlt hiter1S hiter1E hEndX hEndY
          hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn hstep h
      | inr s4 =>
        cases s4 with
        | inr t =>
          cases Result.ok_injective h
          exact ⟨(fun _ _ hc => by cases hc),
            (fun _ hc => by cases hc; exact hs3Spec.2.2 t rfl)⟩
        | inl t =>
          obtain ⟨G1, e3, hp1, rfl, hstep'⟩ := hs3Spec.2.1 t rfl
          exact probe_resume (fn := Proof.Core.probe_spines_loop fs) ih.probe_spines_loop hp1 hlt hiter1S hiter1E hEndX hEndY
            hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn (fun hdec => ⟨hdec, hstep'⟩) h
    cases s2
    case inr p =>
      rcases p with ⟨e', dec', it2⟩
      obtain ⟨hi64, hbit, rfl, rfl, rfl⟩ := hs2Spec.2 e' dec' it2 rfl
      cases Result.ok_injective hs3
      obtain ⟨n, us, cls, rfl, hIgnEntry⟩ := hIgn iter.start.val hi64 hbit
      refine ⟨fun _ _ _ hc => ?_, (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
      cases hc
      refine ⟨rfl, G, EnginePost.refl hinv, fun hdec => ⟨hdec, fun Δ' hext _ hprev => ?_⟩⟩
      rw [htakeX, htakeY]
      rcases hIgnEntry with hsigEv | habs
      · exact .spinesProof hprev (by rw [htakeLen]; exact hi64)
          (by rw [htakeLen]; exact evidence_of_extends hsigEv hext trivial)
      · exact .spinesAbsent hprev (by rw [htakeLen]; exact hi64) (by rw [htakeLen]; exact habs)
    case' inl it2 =>
      have hit := hs2Spec.1 it2 rfl
      subst it2
      obtain ⟨i1, hi1, hs3⟩ := bind_eq_ok hs3
      obtain ⟨aV, haIdx, hs3⟩ := bind_eq_ok hs3
      obtain ⟨i2, hi2, hs3⟩ := bind_eq_ok hs3
      obtain ⟨bV, hbIdx, hs3⟩ := bind_eq_ok hs3
      obtain ⟨beq, hbeq, hs3⟩ := bind_eq_ok hs3
      obtain ⟨haR, _⟩ := probe_arg hforX hltXs (hXArgs _ hlt) hi1 haIdx
      obtain ⟨hbR, _⟩ := probe_arg hforY hltYs (hYArgs _ hlt) hi2 hbIdx
      obtain ⟨choice, hs3, route⟩ := bind_eq_ok hs3
      cases beq
      case true =>
        cases Result.ok_injective hs3
        cases Result.ok_injective route
        have habEq : aV = bV := by
          unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hbeq
          exact of_decide_eq_true (Result.ok_injective hbeq)
        subst habEq
        have hValEq : xs[iter.start.val]'hltXs = ys[iter.start.val]'hltYs := haR.functional hbR
        refine ⟨fun _ _ _ hc => ?_, (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
        cases hc
        refine ⟨rfl, G, EnginePost.refl hinv, fun hdec => ⟨hdec, fun Δ' _ _ hprev => ?_⟩⟩
        rw [htakeX, htakeY, hValEq]
        exact .spinesApp (dir := true) hprev (fun _ => .convRefl) (fun h => by cases h)

open scoped Model.ProofParts in
resume_proof probe_spines_loop_step_parts := by
  have haMem := (probe_arg hforX hltXs (hXArgs _ hlt) hi1 haIdx).2
  have hbMem := (probe_arg hforY hltYs (hYArgs _ hlt) hi2 hbIdx).2
  obtain ⟨⟨credit, allowance⟩, _, hs3⟩ := bind_eq_ok hs3
  have reset := hinv.setRetry credit
  have hpProbe := reset.trans (reset.inv.withProbe (some allowance))
  obtain ⟨⟨rConv, self1⟩, hconv, hs4⟩ := bind_eq_ok hs3
  obtain ⟨G1, hp1, hconvPost⟩ := ih.conv hpProbe.inv haR hbR
    (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
    (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) hconv
  obtain ⟨exhausted, _, hs4⟩ := bind_eq_ok hs4
  obtain ⟨step, inspect, finish⟩ := bind_eq_ok hs4
  have hp01 : EnginePost W G Δ en { self1 with probe := none, aborted := none } G1 :=
    (hpProbe.trans hp1).trans (hp1.inv.withProbeAborted none none)
  cases reasonEq : self1.aborted
  case none =>
    rw [reasonEq] at inspect
    cases rConv with
    | Err eConv =>
      cases Result.ok_injective inspect
      cases Result.ok_injective finish
      cases Result.ok_injective route
      exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
        (fun _ hc => by cases hc; exact ⟨G1, hp01, fun _ h => (by cases h), fun _ hf => by
            cases hf
            exact FailureIn.of_rd_failure (en := self1) (u := eConv) rfl rfl hconvPost⟩)⟩
    | Ok val =>
      cases val with
      | false =>
        cases Result.ok_injective inspect
        cases Result.ok_injective finish
        cases Result.ok_injective route
        exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
          (fun _ hc => by cases hc; exact ⟨G1, hp01, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
      | true =>
        cases Result.ok_injective inspect
        cases Result.ok_injective finish
        cases Result.ok_injective route
        have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
        refine ⟨(fun _ _ _ hc => by cases hc), fun _ hc => ?_, (fun _ hc => by cases hc)⟩
        cases hc
        refine ⟨G1, { self1 with probe := none, aborted := none }, hp01, rfl, fun Δ' hext hal hprev => ?_⟩
        rw [htakeX, htakeY]
        rcases convEvidence_of_extends (hconvPost rfl) hext (hJoin Δ' hal) with h1 | h2
        · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
        · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)

open scoped Model.ProofParts in
resume_proof probe_spines_loop_step_parts := by
  rename_i reason
  rw [reasonEq] at inspect
  obtain ⟨⟨mode, pooled⟩, read, inspect⟩ := bind_eq_ok inspect
  have same := pooled_search_eq (before := self1.spine_search) read
  subst mode
  obtain ⟨⟨store, credit', tag⟩, update, inspect⟩ := bind_eq_ok inspect
  let ready := { self1 with s := store, retry := credit', probe := none, aborted := none, failure := none }
  have hpReady : EnginePost W G Δ en ready G1 := by
    change (if pooled = true then _ else _) = _ at update
    cases pooled
    · cases Result.ok_injective update
      exact hp01.trans (EnginePost.of_failure hp01.inv)
    · obtain ⟨⟨_, _⟩, _, update⟩ := bind_eq_ok update
      cases Result.ok_injective update
      exact hp01.pooledAbort _
  obtain ⟨retry, attempt, inspect⟩ := bind_eq_ok inspect
  obtain ⟨result, decideEq, inspect⟩ := bind_eq_ok inspect
  obtain ⟨dispatch, routeEq, inspect⟩ := bind_eq_ok inspect
  have retrySpec :
      (∀ next, retry = .inl next → ∃ G2, EnginePost W G Δ en next G2) ∧
      (∀ r next, retry = .inr (.inl (r, next)) → ∃ G2 f, r = .Err f ∧
        EnginePost W G Δ en next G2 ∧ FailureIn W G2 Δ next f) ∧
      (∀ next bit, retry = .inr (.inr (next, bit)) → bit = decided ∧
        ∃ G2, EnginePost W G Δ en next G2 ∧
        ConversionEvidence W G2.locals ((G.handles.val aV).join (G.handles.val bV))
          (xs[iter.start.val]'hltXs) (ys[iter.start.val]'hltYs)) := by
    by_cases enabled : self1.config.scoped = true
    case neg =>
      rw [ite_eq_right enabled] at attempt
      cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    rw [ite_eq_left enabled] at attempt
    obtain ⟨nested, _, attempt⟩ := bind_eq_ok attempt
    split at attempt
    case isFalse =>
      cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    change (if core.option.Option.is_none self1.wanted = true then _ else _) = _ at attempt
    split at attempt
    case isFalse =>
      cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    obtain ⟨_, _, attempt⟩ := bind_eq_ok attempt
    split at attempt
    · cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    obtain ⟨⟨answer, next⟩, call, attempt⟩ := bind_eq_ok attempt
    obtain ⟨G2, post, evidence⟩ := ih.retry_argument hpReady.inv (haR.mono hpReady.ext)
      (hbR.mono hpReady.ext) (by rw [hpReady.sameD]; exact hxB _ (List.getElem_mem hltXs))
      (by rw [hpReady.sameD]; exact hyB _ (List.getElem_mem hltYs))
      (by rw [hpReady.ghost.valOrigin haR]; exact hxU aV haMem Δ hoA)
      (by rw [hpReady.ghost.valOrigin hbR]; exact hyU bV hbMem Δ hoA) call
    have hp := hpReady.trans post
    cases answer with
    | Err f =>
      cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨_, _, rfl, hp, evidence⟩),
        fun _ _ h => by cases h⟩
    | Ok b =>
      cases b
      · cases Result.ok_injective attempt
        exact ⟨(fun _ h => by cases h; exact ⟨_, hp⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      cases Result.ok_injective attempt
      refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ hcase => ?_⟩
      cases hcase
      refine ⟨rfl, _, hp, ?_⟩
      rw [hpReady.ghost.valOrigin haR, hpReady.ghost.valOrigin hbR] at evidence
      exact evidence rfl
  cases retry
  case inl next =>
    obtain ⟨G2, hp⟩ := retrySpec.1 next rfl
    cases pooled <;> cases Result.ok_injective decideEq <;> cases Result.ok_injective routeEq <;>
      cases Result.ok_injective inspect <;> cases Result.ok_injective finish <;> cases Result.ok_injective route
    · exact ⟨(fun _ _ _ hc => by cases hc; exact ⟨rfl, _, hp, fun h => by cases h⟩),
        (fun _ hc => by cases hc), fun _ hc => by cases hc⟩
    · exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
        (fun _ hc => by cases hc; exact ⟨_, hp, (fun _ h => by cases h; rfl), fun _ h => by cases h⟩)⟩

open scoped Model.ProofParts in
finish_proof probe_spines_loop_step_parts := by
  rename_i branch
  cases branch with
  | inl pair =>
    obtain ⟨G2, f, eq, hp, hf⟩ := retrySpec.2.1 pair.1 pair.2 rfl
    cases Result.ok_injective decideEq
    cases Result.ok_injective routeEq
    cases Result.ok_injective inspect
    cases Result.ok_injective finish
    cases Result.ok_injective route
    refine ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc), fun _ hc => ?_⟩
    cases hc
    exact ⟨_, hp, (fun _ h => by rw [eq] at h; cases h), fun _ h => by rw [eq] at h; cases h; exact hf⟩
  | inr pair =>
    obtain ⟨bit, G2, hp, ev⟩ := retrySpec.2.2 pair.1 pair.2 rfl
    cases Result.ok_injective decideEq
    cases Result.ok_injective routeEq
    cases Result.ok_injective inspect
    cases Result.ok_injective finish
    cases Result.ok_injective route
    refine ⟨fun _ _ _ hc => ?_, (fun _ hc => by cases hc), fun _ hc => by cases hc⟩
    cases hc
    refine ⟨rfl, _, hp, fun hb => ⟨bit.symm.trans hb, fun Δ' hext hal hprev => ?_⟩⟩
    rw [htakeX, htakeY]
    have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
    rcases convEvidence_of_extends ev hext (hJoin Δ' hal) with h1 | h2
    · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
    · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)

theorem probe_spines_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ProbeSpinesLoopSpec W (Proof.Core.probe_spines_loop (Proof.Core.body fs)) :=
  probe_spines_loop_step_parts ih

/-! ### 10. `probe_spines` -/

open scoped Model.ProofParts in
start_proof probe_spines_step_parts {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvSpinesSpec W (Proof.Core.probe_spines (Proof.Core.body fs)) := by
  unfold ConvSpinesSpec
  intro G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h
  rw [Proof.Core.probe_spines.eq_body] at h
  core_opaque dsimp only [Proof.Core.probe_spines.body] at h
  obtain ⟨⟨mode, isScoped⟩, read, h⟩ := bind_eq_ok h
  have same := scoped_search_eq (before := en.spine_search) read
  subst mode
  change (if isScoped = true then _ else _) = _ at h
  split at h
  · exact ih.scoped_spines hinv hxR hyR hxB hyB hxA hyA h
  obtain ⟨route, step, h⟩ := bind_eq_ok h
  cases route
  case inl search =>
    have start := hinv.setSearchProbe search en.probe en.aborted
    obtain ⟨⟨res, out⟩, call, h⟩ := bind_eq_ok h
    obtain ⟨G', post, evidence⟩ := ih.conv_spines start.inv hxR hyR hxB hyB hxA hyA call
    have base := start.trans post
    obtain ⟨failed, _, h⟩ := bind_eq_ok h
    split at h
    · change (if core.option.Option.is_some out.probe = true then _ else _) = _ at h
      split at h
      · obtain ⟨⟨ab, refused⟩, _, h⟩ := bind_eq_ok h
        change (if refused = true then _ else _) = _ at h
        split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G', base.trans (post.inv.withAborted (some .NestedRefusal)), by cases res <;> exact evidence⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G', base.trans (post.inv.withAborted ab), by cases res <;> exact evidence⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G', base, evidence⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G', base, evidence⟩

open scoped Model.ProofParts in
finish_proof probe_spines_step_parts := by
  cases Result.ok_injective h
  split at step
  · cases Result.ok_injective step
  obtain ⟨_, _, step⟩ := bind_eq_ok step
  obtain ⟨inner, _, h⟩ := bind_eq_ok step
  cases inner
  case inr => cases Result.ok_injective h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨⟨hdx, sx⟩, hspX, h⟩ := bind_eq_ok h
  obtain ⟨_, hViewY, h⟩ := bind_eq_ok h
  obtain ⟨⟨hdy, sy⟩, hspY, h⟩ := bind_eq_ok h
  have hslotX := view_spine_spec_sg hvw hspX
  have hslotY := view_spine_spec_sg hViewY hspY
  by_cases hsxy : sx = sy
  · subst hsxy
    simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
    have hxsys : xs = ys := by
      cases hxR with | neutral hsv1 _ hs1 =>
        cases hyR with | neutral hsv2 _ hs2 =>
          rw [hslotX] at hsv1; cases hsv1
          rw [hslotY] at hsv2; cases hsv2
          exact hs1.functional hs2
    subst hxsys
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => Derives.spines_refl _⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, hsxy, ↓reduceIte] at h
    obtain ⟨ix, hix, h⟩ := bind_eq_ok h
    obtain ⟨spX, hspXIdx, h⟩ := bind_eq_ok h
    obtain ⟨axU, haxU, h⟩ := bind_eq_ok h
    obtain ⟨lenx, hlenx, h⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h⟩ := bind_eq_ok h
    obtain ⟨spY, hspYIdx, h⟩ := bind_eq_ok h
    obtain ⟨ayU, hayU, h⟩ := bind_eq_ok h
    obtain ⟨leny, hleny, h⟩ := bind_eq_ok h
    by_cases hlenEq : lenx = leny
    · rw [ite_eq_right (show ¬ (lenx != leny) = true from fun h => bne_iff_ne.mp h hlenEq)] at h
      subst hlenEq
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hv2Eq : v2 = .Neutral hdx sx :=
        Option.some.inj ((view_val_slot hvw1 hv2).symm.trans hslotX)
      rw [hv2Eq] at hs2
      have hs2Spec :
          (∀ self1 ign, s2 = .inl (self1, ign) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              ∀ j, j < 64 → ign.val.testBit j = true →
                ∃ n us cls, hx = .const n us cls ∧
                  (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) ∧
          (∀ r' self1, s2 = .inr (r', self1) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ ∃ e, r' = .Err e ∧ FailureIn W G1 Δ self1 e) := by
        cases hdx with
        | Const n lvls cls =>
          obtain ⟨⟨rSig, self1⟩, hsig, hs2⟩ := bind_eq_ok hs2
          obtain ⟨G1, hp1, hsigPost⟩ := ih.signature hinv hsig
          cases rSig with
          | Err eSig =>
            cases Result.ok_injective hs2
            exact ⟨(fun _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G1, hp1, eSig, rfl, hsigPost⟩)⟩
          | Ok sig =>
            obtain ⟨ign, hign, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            unfold nbe.Signature.ignorable at hign
            cases Result.ok_injective hign
            obtain ⟨us, rfl⟩ : ∃ us, hx = .const n us cls := by
              cases hxR with | neutral hsv hhd _ =>
                rw [hslotX] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
            refine ⟨fun _ _ hc => ?_, fun _ _ hc => by cases hc⟩
            cases hc
            refine ⟨G1, hp1, fun j hj hbit => ?_⟩
            rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
            rcases hbit with hp | ha
            · exact ⟨n, us, cls, rfl, .inl (hsigPost.1 j hj hp)⟩
            · exact ⟨n, us, cls, rfl, .inr (hsigPost.2 j hj ha)⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          cases Result.ok_injective hs2
          exact ⟨fun _ _ hc => by
              cases hc
              exact ⟨G, EnginePost.refl hinv, fun j _ hbit => by rw [u64_zero_testBit] at hbit; cases hbit⟩,
            fun _ _ hc => by cases hc⟩
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', self1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
        obtain ⟨G1, hp1, e, rfl, hfe⟩ := hs2Spec.2 r' self1 rfl
        exact ⟨G1, hp1, hfe⟩
      | inl p2 =>
        rcases p2 with ⟨self1, ign⟩
        obtain ⟨G1, hp1, hIgn⟩ := hs2Spec.1 self1 ign rfl
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
        obtain ⟨xVs, hEndX, hxArgs, hforX, hxsBelow, huXVs1⟩ :=
          neutral_spine_loop_args_sg hp1 hinv hslotX hxR hxB huX hix hspXIdx haxU hlenx
        obtain ⟨yVs, hEndY, hyArgs, hforY, hysBelow, huYVs1⟩ :=
          neutral_spine_loop_args_sg hp1 hinv hslotY hyR hyB huY hiy hspYIdx hayU hleny
        have hloop := ih.probe_spines_loop hp1.inv (Nat.zero_le _) hEndX hEndY
          hxArgs hyArgs hforX hforY hxsBelow hysBelow hoJoinA huXVs1 huYVs1 hIgn hs3
        cases s3 with
        | inl p3 =>
          rcases p3 with ⟨b1, e2⟩
          obtain ⟨G2, hp2, hcont⟩ := hloop.1 b1 e2 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
          refine ⟨G2, hp1.trans hp2, fun hb1 Δ' hcur hal => ?_⟩
          exact (hcont hb1).2 Δ' (fun i l hl => by rw [hcur i]; exact hl) hal .spinesNil
        | inr t =>
          obtain ⟨G2, hp2, hfalse⟩ := hloop.2 t rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
          refine ⟨G2, hp1.trans hp2, ?_⟩
          cases ht1 : t.1 with
          | Err _ => exact hfalse.2 _ ht1
          | Ok b => intro hb; exact absurd (hfalse.1 b ht1) (by rw [hb]; decide)
    · rw [ite_eq_left (bne_iff_ne.mpr hlenEq)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

theorem probe_spines_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvSpinesSpec W (Proof.Core.probe_spines (Proof.Core.body fs)) :=
  probe_spines_step_parts ih

end Layered.Nbe.Physical

/-! ### Pure-run replay (`L014_0` twin members) -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i, In i → Core pureSignature (Out i)

/-! #### 1. `telescope_signature.closure` -/

private noncomputable abbrev telescopeSignatureClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member

/-- `telescope_signature_closure_step` over the twin's pure member. -/
theorem telescope_signature_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, p, x)))
    (hTele : ∀ q, AllReplies (LegalReply cl own) q →
      TelescopeSignatureSpec W (fun en t k =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.index) q (en, t, k))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TelescopeSignatureClosureSpec W (fun c arg =>
        atCursor (fun p => (telescopeSignatureClosureMember p).evalWith cc (telescopeSignatureClosureMember p).entry) q (c, arg)) := by
  intro q hleg G Δ p x k en en' P vx o r hinv hpR hpi hxR hPB hvxB hoA huP huX hkLt h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [telescopeSignatureClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r1, en1⟩, q1, hinst, h⟩ := bind_call_ok h
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinst; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstPost⟩ := hInst q hleg hinv hpR hpi hxR hPB hvxB (huP Δ hoA) (huX Δ hoA) (atCursor_of hinst)
  cases r1 with
  | Err e1 =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok valB =>
    obtain ⟨B, hBR, hBSc, hBU, hBEv⟩ := hinstPost
    obtain ⟨k1, hk1, h⟩ := bind_lift_ok h
    have hk1Val : k1.val = k.val + 1 := by
      rw [← Result.ok_injective hk1]
      apply Leap.Refinement.Models.u32_wrapping_add_val
      change k.val + 1 < 2 ^ 32
      omega
    have hJoin : ((G.handles.val p).join (G.handles.val x)).Refines o :=
      origin_join_refines_sg huP huX
    have huB1 : UsableBy o (G1.handles.val valB) := hBU.trans hJoin
    obtain ⟨G2, hp2, htelePost⟩ := hTele q1 hq1 hp1.inv hBR
      (hp1.sameD.symm ▸ hBSc en.d.val ⟨hPB, hvxB⟩) (huB1 Δ hoA) (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok sig =>
      refine ⟨B, fun Δ' hcur hal => (Evidence.mono_locals hp2.ghost.locals hBEv) Δ' hcur (hJoin Δ' hal),
        fun j hj hbit => ?_⟩
      obtain ⟨hle, hev⟩ := htelePost j hj hbit
      rw [hk1Val] at hle hev
      exact ⟨hle, fun Δ' hcur hal => hev Δ' hcur (huB1 Δ' hal)⟩

/-! #### 2. `telescope_signature` -/

private noncomputable abbrev telescopeSignatureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.member

/-- `telescope_signature_step` over the twin's pure member. -/
theorem telescope_signature_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hLevelEqSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (v, mid) →
        nbe.Engine.level_eq en a b = ok v)
    (hTypeLevel : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hTeleC : ∀ q, AllReplies (LegalReply cl own) q →
      TelescopeSignatureClosureSpec W (fun c arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) q (c, arg))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TelescopeSignatureSpec W (fun en t k =>
        atCursor (fun arg => (telescopeSignatureMember arg).evalWith cc (telescopeSignatureMember arg).entry) q (en, t, k)) := by
  intro q hleg G Δ en en' t k T r hinv htR hTB htA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [telescopeSignatureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.member.eq_body] at h
  dsimp only at h
  obtain ⟨sig0, hsig0, h⟩ := bind_lift_ok h
  have hsig0Arg := sig_default_eq hsig0
  by_cases hge : k ≥ 64#u32
  · rw [evalWith_dite_pos (p := (k ≥ 64#u32)) hge] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    refine ⟨G, EnginePost.refl hinv, fun j _ hbit => ?_⟩
    rw [hsig0Arg, u64_zero_testBit] at hbit; cases hbit
  · rw [evalWith_dite_neg (p := (k ≥ 64#u32)) hge] at h
    have hkLt : k.val < 64 := by
      have : ¬ (64 ≤ k.val) := hge
      omega
    obtain ⟨⟨r0, self1⟩, q1, htl0, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htl0; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, htl0Post⟩ := hTypeLevel q hleg hinv htR hTB htA (atCursor_of htl0)
    cases r0 with
    | Err e0 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, htl0Post⟩
    | Ok l0 =>
      obtain ⟨u0, hu0R, _⟩ := htl0Post
      obtain ⟨⟨b0, self2⟩, q2, hleq0T, h⟩ := bind_body_ok h
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hleq0T; exact allReplies_suffix hq1
      have hleq0 := hLevelEqSrc q1 self1 l0 0#u32 hp1.inv hq1 _ _ hleq0T
      obtain ⟨hp2, _, _⟩ := Inv.of_level_eq hp1.inv hu0R (LvlEval.zero_of_wf hp1.inv.levels) hleq0
      have hp12 := hp1.trans hp2
      obtain ⟨⟨self3, sig1⟩, qSig1, hsig1, hRest⟩ := MBody.evalWith_bind_ok h
      have hself3Eq : AllReplies (LegalReply cl own) qSig1 ∧ self3 = self2 ∧ sig1.argument_props = 0#u64 := by
        cases b0 with
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hsig1
          obtain ⟨hsig1', hqS1⟩ := MBody.evalWith_lift_ok hsig1
          obtain ⟨_, _, hsig1'⟩ := bind_eq_ok hsig1'
          obtain ⟨_, _, hsig1'⟩ := bind_eq_ok hsig1'
          obtain ⟨_, _, hsig1'⟩ := bind_eq_ok hsig1'
          obtain ⟨_, _, hsig1'⟩ := bind_eq_ok hsig1'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig1')
          exact ⟨hqS1 ▸ hq2, rfl, hsig0Arg⟩
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hsig1
          obtain ⟨b1, qPos, hposT, hsig1⟩ := bind_body_ok hsig1
          have hqPos : AllReplies (LegalReply cl own) qPos := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hposT; exact allReplies_suffix hq2
          obtain ⟨hsig1', hqS1⟩ := MBody.evalWith_lift_ok hsig1
          obtain ⟨s0, hs0, hsig1'⟩ := bind_eq_ok hsig1'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig1')
          cases b1 with
          | true =>
            simp only [↓reduceIte] at hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            cases Result.ok_injective hs0
            exact ⟨hqS1 ▸ hqPos, rfl, hsig0Arg⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs0
            cases Result.ok_injective hs0
            exact ⟨hqS1 ▸ hqPos, rfl, hsig0Arg⟩
      rcases hself3Eq with ⟨hqSig1, hself3Eq, hsig1Arg⟩
      rw [hself3Eq] at hRest
      have htA2 : (G1.handles.val t).Allows Δ := by rw [hp12.ghost.valOrigin htR]; exact htA
      obtain ⟨⟨r1, self4⟩, q3, hwh, h⟩ := bind_call_ok hRest
      have hq3 : AllReplies (LegalReply cl own) q3 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hqSig1
      obtain ⟨G4, hp4, hwhPost⟩ := hWhnf qSig1 hqSig1 hp2.inv (htR.mono hp12.ext) (hp12.sameD.symm ▸ hTB) htA2 (atCursor_of hwh)
      have hp14 := hp12.trans hp4
      cases r1 with
      | Err e1 =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G4, hp14, hwhPost⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
        have hG1t : G1.handles.val t = G.handles.val t := hp12.ghost.valOrigin htR
        rw [hG1t] at hPU hPEv
        obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
        obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
        cases bPi with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          refine ⟨G4, hp14, fun j _ hbit => ?_⟩
          rw [hsig1Arg, u64_zero_testBit] at hbit; cases hbit
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at h
          have hIsPi : IsPi P := view_is_pi_true_sg hvw hPR hbPi
          have hPB4 : P.Below self4.d.val := hp14.sameD.symm ▸ hPSc en.d.val hTB
          obtain ⟨⟨r2, self5⟩, q4, hdom, h⟩ := bind_call_ok h
          have hq4 : AllReplies (LegalReply cl own) q4 := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdom; exact allReplies_suffix hq3
          obtain ⟨G5, hp5, hdomPost⟩ := hLamDom q3 hq3 hp4.inv hPR (.inr hIsPi) hPB4 (hPU Δ htA) (atCursor_of hdom)
          have hp15 := hp14.trans hp5
          cases r2 with
          | Err e2 =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G5, hp15, hdomPost⟩
          | Ok val2 =>
            obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
            have hDUt : UsableBy (G.handles.val t) (G5.handles.val val2) := hDU.trans hPU
            have hDB5 : D.Below self5.d.val := hp5.sameD.symm ▸ hDSc self4.d.val hPB4
            obtain ⟨⟨r3, self6⟩, q5, htlD, h⟩ := bind_call_ok h
            have hq5 : AllReplies (LegalReply cl own) q5 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htlD; exact allReplies_suffix hq4
            obtain ⟨G6, hp6, htlDPost⟩ := hTypeLevel q4 hq4 hp5.inv hDR hDB5 (hDUt Δ htA) (atCursor_of htlD)
            have hp16 := hp15.trans hp6
            cases r3 with
            | Err e3 =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G6, hp16, htlDPost⟩
            | Ok val3 =>
              obtain ⟨uD, huDR, huDEv⟩ := htlDPost
              obtain ⟨⟨b2, self7⟩, q6, hleqDT, h⟩ := bind_body_ok h
              have hq6 : AllReplies (LegalReply cl own) q6 := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hleqDT; exact allReplies_suffix hq5
              have hleqD := hLevelEqSrc q5 self6 val3 0#u32 hp6.inv hq5 _ _ hleqDT
              obtain ⟨hp7, hleqTrue, _⟩ := Inv.of_level_eq hp6.inv huDR (LvlEval.zero_of_wf hp6.inv.levels) hleqD
              have hp17 := hp16.trans hp7
              obtain ⟨sig2, hsig2, h⟩ := bind_lift_ok h
              have hsig2Spec : ∀ j, j < 64 → sig2.argument_props.val.testBit j = true →
                  j = k.val ∧ b2 = true := by
                cases b2 with
                | false =>
                  cases Result.ok_injective hsig2
                  intro j _ hbit
                  rw [hsig1Arg, u64_zero_testBit] at hbit; cases hbit
                | true =>
                  obtain ⟨sh, hsh, hsig2⟩ := bind_eq_ok hsig2
                  obtain ⟨orV, horV, hsig2⟩ := bind_eq_ok hsig2
                  cases Result.ok_injective hsig2
                  simp only [lift] at horV; cases Result.ok_injective horV
                  intro j hj hbit
                  rw [u64_or_testBit _ _ j hj, hsig1Arg, u64_zero_testBit, Bool.false_or,
                      u64_shiftLeft_u32_testBit hkLt hsh j hj] at hbit
                  exact ⟨of_decide_eq_true hbit, rfl⟩
              obtain ⟨⟨r4, self8⟩, q7, hunder, h⟩ := MBody.evalWith_bind_ok h
              have hdomV : ValAt G5 Δ (EngineRd self5) self5.d val2 := ⟨D, hDR, hDB5, hDUt Δ htA⟩
              obtain ⟨G7a, en7a, xv, d7, r0', en7b, qMid, hp7a, hxvR, hG7xv, hd7Val, hinv7d, hcall, hunderWrap⟩ :=
                under_evalWith_spec (cc := cc)
                  (call := fun e d xv => MBody.call (In := In) (Out := Out)
                    Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index
                    ((val1, k), { e with d := d }, xv))
                  hp7.inv (hDR.mono (hp6.ext.trans hp7.ext)) hunder
              have hPUs7 : UsableBy (G.handles.val t) (G7a.handles.val val1) := by
                rw [(hp5.trans (hp6.trans (hp7.trans hp7a))).ghost.valOrigin hPR]; exact hPU
              have hXvUs7 : UsableBy (G.handles.val t) (G7a.handles.val xv) := by
                rw [hG7xv, (hp6.trans hp7).ghost.valOrigin hDR]; exact hDUt
              have hPB7d : P.Below d7.val := by
                rw [hd7Val, hp7.sameD, hp6.sameD, hp5.sameD]
                exact CVal.Below.mono (Nat.le_succ _) hPB4
              have hDB7 : D.Below self7.d.val := (hp6.trans hp7).sameD.symm ▸ hDB5
              have hXvB7d : (CVal.rigidVar self7.d.val D).Below d7.val := by
                rw [hd7Val]
                exact .neutral (.rigid (Nat.lt_succ_self _) (CVal.Below.mono (Nat.le_succ _) hDB7))
                  (fun _ hm => by cases hm)
              obtain ⟨G8, hp8, hcallPost⟩ := hTeleC q6 hq6 hinv7d
                (hPR.mono ((hp5.ext.trans hp6.ext).trans (hp7.ext.trans hp7a.ext))) hIsPi
                hxvR hPB7d hXvB7d htA hPUs7 hXvUs7 hkLt (atCursor_of (MBody.evalWith_call_ok hcall))
              obtain ⟨hp78, _, hr0Match⟩ := hunderWrap G8 hp8
              have hp18 := hp17.trans hp78
              cases r0' with
              | Err _ =>
                obtain ⟨e4, rfl, hbf⟩ := hr0Match
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                have hdom8 : ValAt G8 Δ (EngineRd en7b) self7.d val2 := by
                  have h7a := ValAt.post hp7a (ValAt.post (hp6.trans hp7) hdomV)
                  rw [hp7a.sameD] at h7a
                  exact ValAt.mono hp8.ext hp8.ghost h7a
                exact ⟨G8, hp18, binder_failure_failureIn (en := { en7b with d := self7.d }) (u0 := ())
                  (FailureIn.of_rd_failure (en := en7b) (u := ()) (u' := ()) rfl rfl hcallPost) hdom8 hbf⟩
              | Ok val4 =>
                subst hr0Match
                obtain ⟨B, hBEv, hval4Bits⟩ := hcallPost
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨iArg, hiArg, h'⟩ := bind_eq_ok h'
                obtain ⟨_, _, h'⟩ := bind_eq_ok h'
                obtain ⟨_, _, h'⟩ := bind_eq_ok h'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                simp only [lift] at hiArg; cases Result.ok_injective hiArg
                refine ⟨G8, hp18, fun j hj hbit => ?_⟩
                rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
                have hG48 : LocalTable.Grows G4.locals G8.locals :=
                  (hp5.trans (hp6.trans (hp7.trans hp78))).ghost.locals
                have hG58 : LocalTable.Grows G5.locals G8.locals :=
                  (hp6.trans (hp7.trans hp78)).ghost.locals
                have hG68 : LocalTable.Grows G6.locals G8.locals :=
                  (hp7.trans hp78).ghost.locals
                rcases hbit with hbit2 | hbit4
                · obtain ⟨rfl, hb2True⟩ := hsig2Spec j hj hbit2
                  have huDEq : uD = Lvl.zero := hleqTrue hb2True
                  refine ⟨Nat.le_refl _, fun Δ' hcur hal => ?_⟩
                  exact .teleHere
                    ((Evidence.mono_locals hG48 hPEv) Δ' hcur hal)
                    hIsPi
                    ((Evidence.mono_locals hG58 hDEv) Δ' hcur (hPU Δ' hal))
                    ((Evidence.mono_locals hG68 huDEv) Δ' hcur (hDUt Δ' hal))
                    huDEq
                · obtain ⟨hle4, hteleB⟩ := hval4Bits j hj hbit4
                  have hltKJ : k.val < j := by omega
                  refine ⟨by omega, fun Δ' hcur hal => ?_⟩
                  exact .teleNext hltKJ
                    ((Evidence.mono_locals hG48 hPEv) Δ' hcur hal)
                    hIsPi
                    ((Evidence.mono_locals hG58 hDEv) Δ' hcur (hPU Δ' hal))
                    ((hp5.trans (hp6.trans hp7)).sameD.symm ▸ hPB4)
                    hDB7
                    (hBEv Δ' hcur hal)
                    (hteleB Δ' hcur hal)

/-! #### 3. `declared_signature` -/

private noncomputable abbrev declaredSignatureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.declared_signature.member

/-- `declared_signature_step` over the twin's pure member. -/
theorem declared_signature_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hParamLevelsSrc : ∀ {G Δ} q en ps, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).eval
        (Leap.Host.Twin.Body.Kernel.term.Universes.param_levels en.s.u ps).entry q = ok (v, mid) →
        term.Universes.param_levels en.s.u ps = ok v)
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n lvls =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, lvls)))
    (hTele : ∀ q, AllReplies (LegalReply cl own) q →
      TelescopeSignatureSpec W (fun en t k =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.telescope_signature.index) q (en, t, k))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      DeclaredSignatureSpec W (fun en n =>
        atCursor (fun arg => (declaredSignatureMember arg).evalWith cc (declaredSignatureMember arg).entry) q (en, n)) := by
  intro q hleg G Δ en en' n r hinv h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [declaredSignatureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.declared_signature.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨rDecl, en1⟩, q1, hrDeclT, h⟩ := bind_body_ok h
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hrDeclT; exact allReplies_suffix hleg
  have hrDecl := hDeclSrc q en n hinv hleg _ _ hrDeclT
  obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
  cases rDecl with
  | Err e =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, hpD, (by receipt)⟩
  | Ok d =>
    obtain ⟨hen1, hget⟩ := hokD d rfl
    subst en1
    dsimp only at h
    obtain ⟨vw, hvw⟩ : ∃ vw, nbe.Engine.view en = ok vw := ⟨_, rfl⟩
    have hrDecl' : nbe.View.decl vw n = ok (some d) := by
      unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
    obtain ⟨di, hdW, hdiPar, _⟩ := hinv.world.decl vw n d hvw hrDecl'
    obtain ⟨⟨levels, u'⟩, q2, hplT, h⟩ := bind_body_ok h
    have hq2 : AllReplies (LegalReply cl own) q2 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hplT; exact allReplies_suffix hq1
    have hpl := hParamLevelsSrc q1 en (alloc.vec.Vec.deref d.params) hinv hq1 _ _ hplT
    obtain ⟨hp1, hplReads⟩ := Inv.of_param_levels hinv hpl
    obtain ⟨⟨l, self1⟩, hlist, h⟩ := bind_lift_ok h
    have hplReads' : List.Forall₂ (EngineRd { en with s := { en.s with u := u' } }).LvlReads
        (alloc.vec.Vec.deref levels).val (paramLevels di.params) := by
      have hparEq : (alloc.vec.Vec.deref d.params).val = di.params := by
        simpa [alloc.vec.Vec.deref] using hdiPar.symm
      rw [← hparEq]
      simpa [alloc.vec.Vec.deref] using hplReads
    obtain ⟨hp2, hlvlsR⟩ := Inv.of_list hp1.inv hplReads' hlist
    have hp12 := hp1.trans hp2
    obtain ⟨⟨r1, self2⟩, q3, hct, h⟩ := bind_call_ok h
    have hq3 : AllReplies (LegalReply cl own) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hq2
    obtain ⟨G3, hp3, hctPost⟩ := hConstType q2 hq2 hp2.inv hlvlsR (atCursor_of hct)
    have hp13 := hp12.trans hp3
    cases r1 with
    | Err e1 =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G3, hp13, (by receipt)⟩
    | Ok val1 =>
      obtain ⟨T, hTR, hTCl, hG3v, hctEv⟩ := hctPost
      obtain ⟨G4, hp4, htelePost⟩ := hTele q3 hq3 hp3.inv hTR (hTCl _)
        (by rw [hG3v]; trivial) (atCursor_of (MBody.evalWith_call_ok h))
      have hp14 := hp13.trans hp4
      refine ⟨G4, hp14, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok sig =>
        intro j hj hbit
        obtain ⟨_, hteleEv⟩ := htelePost j hj hbit
        rw [hG3v] at hteleEv
        intro Δ' hcur _
        exact .sigArg hdW
          ((Evidence.mono_locals hp4.ghost.locals hctEv) Δ' hcur trivial)
          (hteleEv Δ' hcur trivial)

/-! #### 4. `signature` -/

private noncomputable abbrev signatureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.member

/-- `signature_step` over the twin's pure member. -/
theorem signature_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hAbsentSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = ok (v, mid) →
        nbe.Engine.absent_arguments en n = ok v)
    (hDeclSig : ∀ q, AllReplies (LegalReply cl own) q →
      DeclaredSignatureSpec W (fun en n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.declared_signature.index) q (en, n))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SignatureSpec W (fun en n =>
        atCursor (fun arg => (signatureMember arg).evalWith cc (signatureMember arg).entry) q (en, n)) := by
  intro q hleg G Δ en en' n r hinv h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [signatureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.member.eq_body] at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_lift_ok h
  cases o with
  | some sig =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    obtain ⟨k, hk, hmem⟩ := hashmap_get_some_mem borrow_spec_u32 ho
    have hkn : k = n := hk
    subst hkn
    exact ⟨G, EnginePost.refl hinv, hinv.extra.signatures k sig hmem⟩
  | none =>
    obtain ⟨⟨r1, self1⟩, q1, hds, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hds; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hdsPost⟩ := hDeclSig q hleg hinv (atCursor_of hds)
    cases r1 with
    | Ok sig =>
      obtain ⟨⟨absMask, self2⟩, q2, habsT, h2⟩ := bind_body_ok h
      have habs := hAbsentSrc q1 self1 n hp1.inv hq1 _ _ habsT
      obtain ⟨hself2Eq, habsSound⟩ := Inv.of_absent_arguments hp1.inv habs
      rw [hself2Eq] at h2
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨⟨_, hm⟩, hhm, h3⟩ := bind_eq_ok h2'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
      have hpIns := Inv.setSignature hp1.inv hhm hdsPost habsSound
      exact ⟨G1, hp1.trans hpIns, hdsPost, habsSound⟩
    | Err e1 =>
      by_cases hab : core.option.Option.is_some self1.aborted = true
      · rw [evalWith_dite_pos (p := (core.option.Option.is_some self1.aborted = true)) hab] at h
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G1, hp1, (by receipt)⟩
      · rw [evalWith_dite_neg (p := (core.option.Option.is_some self1.aborted = true)) hab] at h
        obtain ⟨spent, _, h⟩ := bind_lift_ok h
        cases spent with
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1, (by receipt)⟩
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
          obtain ⟨sig0, hsig0, h2⟩ := bind_lift_ok h
          have hsig0Arg := sig_default_eq hsig0
          obtain ⟨⟨absMask, self2⟩, q2, habsT, h3⟩ := bind_body_ok h2
          have hpN := EnginePost.of_failure (o := none) hp1.inv
          have habs := hAbsentSrc q1 { self1 with failure := none } n hpN.inv hq1 _ _ habsT
          obtain ⟨hself2Eq, habsSound⟩ := Inv.of_absent_arguments hpN.inv habs
          rw [hself2Eq] at h3
          obtain ⟨h3', _⟩ := MBody.evalWith_lift_ok h3
          obtain ⟨⟨_, hm⟩, hhm, h4⟩ := bind_eq_ok h3'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
          have hVac : ∀ j, j < 64 → sig0.argument_props.val.testBit j = true →
              Evidence W G1.locals .independent (.sigArg n j) := fun j _ hbit => by
            rw [hsig0Arg, u64_zero_testBit] at hbit; cases hbit
          have hpIns := Inv.setSignature hpN.inv hhm hVac habsSound
          exact ⟨G1, (hp1.trans hpN).trans hpIns, hVac, habsSound⟩

/-! #### 5. `static_proof` -/

private noncomputable abbrev staticProofMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.static_proof.member

/-- `static_proof_step` over the twin's pure member. -/
theorem static_proof_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hSig : ∀ q, AllReplies (LegalReply cl own) q →
      SignatureSpec W (fun en n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.index) q (en, n))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StaticProofSpec W (fun en v =>
        atCursor (fun arg => (staticProofMember arg).evalWith cc (staticProofMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v r hinv h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [staticProofMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.static_proof.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v2, _, h⟩ := bind_lift_ok h
  cases v2 with
  | Neutral hd sp =>
    cases hd with
    | Var _ ty | Let _ ty =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      split at h'
      · obtain ⟨_, _, h'⟩ := bind_eq_ok h'
        obtain ⟨_, _, h'⟩ := bind_eq_ok h'
        obtain ⟨b, _, h'⟩ := bind_eq_ok h'
        cases b <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h'); exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩
    | Const n _ _ =>
      obtain ⟨vw2, _, h⟩ := bind_lift_ok h
      obtain ⟨k, _, h⟩ := bind_lift_ok h
      by_cases hge : k ≥ 64#u32
      · rw [evalWith_dite_pos (p := (k ≥ 64#u32)) hge] at h
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩
      · rw [evalWith_dite_neg (p := (k ≥ 64#u32)) hge] at h
        obtain ⟨⟨r1, self1⟩, q1, hsig, h⟩ := bind_call_ok h
        obtain ⟨G1, hp1, _⟩ := hSig q hleg hinv (atCursor_of hsig)
        cases r1 with
        | Err _ =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1, fun _ hf => by cases hf; receipt⟩
        | Ok val =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨_, _, h'⟩ := bind_eq_ok h'
          obtain ⟨_, _, h'⟩ := bind_eq_ok h'
          obtain ⟨_, _, h'⟩ := bind_eq_ok h'
          obtain ⟨_, _, h'⟩ := bind_eq_ok h'
          obtain ⟨_, _, h'⟩ := bind_eq_ok h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1, fun _ hf => by cases hf⟩
    | Local _ | Proj _ _ _ | Stuck _ =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      split at h' <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h'); exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩)
  | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, EnginePost.refl hinv, fun _ hf => by cases hf⟩

/-! #### 6. `proof_irrelevant` -/

private noncomputable abbrev proofIrrelevantMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.member

/-- `proof_irrelevant_step` over the twin's pure member. -/
theorem proof_irrelevant_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hStaticProof : ∀ q, AllReplies (LegalReply cl own) q →
      StaticProofSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.static_proof.index) q (en, v)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hIsPropType : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProofIrrelevantSpec W (fun en x y =>
        atCursor (fun arg => (proofIrrelevantMember arg).evalWith cc (proofIrrelevantMember arg).entry) q (en, x, y)) := by
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [proofIrrelevantMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.proof_irrelevant.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨bx, hbx, h⟩ := bind_lift_ok h
  cases bx with
  | true =>
    rw [evalWith_dite_pos (p := (true = true)) rfl] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | false =>
    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
    have hnotX : ¬ IsTypeOrLit ax := view_is_type_or_literal_spec hvw hxR hbx
    obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
    have hvwEq : vw2 = vw := (Result.ok_injective (hvw.symm.trans hvw2)).symm
    subst vw2
    obtain ⟨by_, hby, h⟩ := bind_lift_ok h
    cases by_ with
    | true =>
      rw [evalWith_dite_pos (p := (true = true)) rfl] at h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
      have hnotY : ¬ IsTypeOrLit ay := view_is_type_or_literal_spec hvw hyR hby
      obtain ⟨⟨r1, self1⟩, q1, hsp1, h⟩ := bind_call_ok h
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsp1; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hspR1⟩ := hStaticProof q hleg hinv (atCursor_of hsp1)
      cases r1 with
      | Err _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G1, hp1, hspR1 _ rfl⟩
      | Ok val =>
        obtain ⟨b2, _, h⟩ := bind_lift_ok h
        cases b2 with
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1, fun hc => by cases hc⟩
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
          obtain ⟨⟨r2, self2⟩, q2, hsp2, h⟩ := bind_call_ok h
          have hq2 : AllReplies (LegalReply cl own) q2 := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsp2; exact allReplies_suffix hq1
          obtain ⟨G2, hp2, hspR2⟩ := hStaticProof q1 hq1 hp1.inv (atCursor_of hsp2)
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err _ =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G2, hp12, hspR2 _ rfl⟩
          | Ok val1 =>
            obtain ⟨b3, _, h⟩ := bind_lift_ok h
            cases b3 with
            | true =>
              rw [evalWith_dite_pos (p := (true = true)) rfl] at h
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G2, hp12, fun hc => by cases hc⟩
            | false =>
              rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
              have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
              obtain ⟨⟨r3, self3⟩, q3, hvtX, h⟩ := bind_call_ok h
              have hq3 : AllReplies (LegalReply cl own) q3 := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtX; exact allReplies_suffix hq2
              obtain ⟨G3, hp3, hvtXPost⟩ := hValueType q2 hq2 hp2.inv (hxR.mono hp12.ext)
                (hp12.sameD.symm ▸ haxB) (hG2x ▸ hxA) (atCursor_of hvtX)
              have hp13 := hp12.trans hp3
              cases r3 with
              | Err _ =>
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                exact ⟨G3, hp13, hvtXPost⟩
              | Ok txV =>
                obtain ⟨tx, htxR, htxSc, htxU, htxEv⟩ := hvtXPost
                rw [hG2x] at htxU htxEv
                have htxB3 : tx.Below self3.d.val := hp13.sameD.symm ▸ htxSc en.d.val haxB
                obtain ⟨⟨r4, self4⟩, q4, hprop, h⟩ := bind_call_ok h
                have hq4 : AllReplies (LegalReply cl own) q4 := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hprop; exact allReplies_suffix hq3
                obtain ⟨G4, hp4, hpropPost⟩ := hIsPropType q3 hq3 hp3.inv htxR htxB3 (htxU Δ hxA) (atCursor_of hprop)
                have hp14 := hp13.trans hp4
                cases r4 with
                | Err _ =>
                  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                  exact ⟨G4, hp14, hpropPost⟩
                | Ok isP =>
                  cases isP with
                  | false =>
                    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
                    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                    exact ⟨G4, hp14, fun hc => by cases hc⟩
                  | true =>
                    rw [evalWith_dite_pos (p := (true = true)) rfl] at h
                    have hG4y : G4.handles.val y = G.handles.val y := hp14.ghost.valOrigin hyR
                    obtain ⟨⟨r5, self5⟩, q5, hvtY, h⟩ := bind_call_ok h
                    have hq5 : AllReplies (LegalReply cl own) q5 := by
                      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtY; exact allReplies_suffix hq4
                    obtain ⟨G5, hp5, hvtYPost⟩ := hValueType q4 hq4 hp4.inv (hyR.mono hp14.ext)
                      (hp14.sameD.symm ▸ hayB) (hG4y ▸ hyA) (atCursor_of hvtY)
                    have hp15 := hp14.trans hp5
                    cases r5 with
                    | Err _ =>
                      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                      exact ⟨G5, hp15, hvtYPost⟩
                    | Ok tyV =>
                      obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtYPost
                      rw [hG4y] at htyU htyEv
                      have htxU5 : UsableBy (G.handles.val x) (G5.handles.val txV) := by
                        rw [(hp4.trans hp5).ghost.valOrigin htxR]; exact htxU
                      have htyB5 : ty.Below self5.d.val := hp15.sameD.symm ▸ htySc en.d.val hayB
                      obtain ⟨⟨r6, self6⟩, q6, hconv, h⟩ := bind_call_ok h
                      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨r7, hr7, h'⟩ := bind_eq_ok h'
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                      obtain ⟨G6, hp6, hconvPost⟩ := hConvTypes q5 hq5 hp5.inv
                        (htxR.mono (hp4.ext.trans hp5.ext)) htyR
                        ((hp4.trans hp5).sameD.symm ▸ htxB3) htyB5
                        (htxU5 Δ hxA) (htyU Δ hyA) (atCursor_of hconv)
                      have hp16 := hp15.trans hp6
                      unfold core.result.Result.map at hr7
                      cases r6 with
                      | Err e6 =>
                        cases Result.ok_injective hr7
                        exact ⟨G6, hp16, hconvPost⟩
                      | Ok bEq =>
                        unfold core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
                          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr7
                        simp only [bind_ok] at hr7
                        cases Result.ok_injective hr7
                        refine ⟨G6, hp16, fun hsome => ?_⟩
                        have hbEq : bEq = true := Option.some.inj hsome
                        subst hbEq
                        obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                        have hJoinT : ((G5.handles.val txV).join (G5.handles.val tyV)).Refines
                            ((G.handles.val x).join (G.handles.val y)) :=
                          origin_join_refines_sg (htxU5.trans huX) (htyU.trans huY)
                        have htxEv6 := Evidence.mono_locals (hp4.trans (hp5.trans hp6)).ghost.locals htxEv
                        have hpropEv6 := Evidence.mono_locals (hp5.trans hp6).ghost.locals hpropPost
                        have htyEv6 := Evidence.mono_locals hp6.ghost.locals htyEv
                        have hConvT := hconvPost rfl
                        intro Δ' hcur hal
                        have hxD := htxEv6 Δ' hcur (huX Δ' hal)
                        have hpD := hpropEv6 Δ' hcur (htxU Δ' (huX Δ' hal))
                        have hyD := htyEv6 Δ' hcur (huY Δ' hal)
                        rcases hConvT Δ' hcur (hJoinT Δ' hal) with h1 | h2
                        · exact .inl (.convProof (dir := true) hnotX hnotY hxD hpD hyD
                            (fun _ => h1) (fun h => by cases h))
                        · exact .inl (.convProof (dir := false) hnotX hnotY hxD hpD hyD
                            (fun h => by cases h) (fun _ => h2))

/-! #### 7. `conv_spines_loop` -/

private noncomputable abbrev convSpinesLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines_loop.member

/-- `conv_spines_loop_step` over the twin's pure member. -/
theorem conv_spines_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 =>
        atCursor (fun arg => (convSpinesLoopMember arg).evalWith cc (convSpinesLoopMember arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18)) := by
  intro q hleg G Δ iter en x y sx sy ax lenx ay leny ignorable e1 c s s1 sdm e2 c1
    hx xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convSpinesLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_usize_sg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    refine ⟨fun en' hc => ?_, fun _ _ _ _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun Δ' _ _ hprev => by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hprev
      exact hprev⟩
  · obtain ⟨s2, qs2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
    obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
    have hltXVs : iter.start.val < xVs.length := by rw [hforX.length_eq]; omega
    have hltYVs : iter.start.val < yVs.length := by rw [hforY.length_eq]; omega
    have hltXs : iter.start.val < xs.length := by omega
    have hltYs : iter.start.val < ys.length := by omega
    have htakeX : xs.take (iter.start.val + 1) = xs.take iter.start.val ++ [xs[iter.start.val]'hltXs] :=
      take_succ_append_sg hltXs
    have htakeY : ys.take (iter.start.val + 1) = ys.take iter.start.val ++ [ys[iter.start.val]'hltYs] :=
      take_succ_append_sg hltYs
    have htakeLen : (xs.take iter.start.val).length = iter.start.val :=
      List.length_take_of_le (by omega)
    have hs2Spec :
        (∀ it2, s2 = .inl it2 → it2 = iter1) ∧
        (∀ t, s2 = .inr t →
          iter.start.val < 64 ∧ ignorable.val.testBit iter.start.val = true ∧
          t = (en, x, y, sx, sy, ax, lenx, ay, leny, ignorable, iter1, e1, c, s, s1, sdm, e2, c1)) := by
      by_cases hi64 : iter.start < 64#usize
      · simp only [hi64, ↓reduceIte] at hs2'
        have hi64v : iter.start.val < 64 := hi64
        obtain ⟨sh, hsh, hs2'⟩ := bind_eq_ok hs2'
        obtain ⟨andV, handV, hs2'⟩ := bind_eq_ok hs2'
        simp only [lift] at handV; cases Result.ok_injective handV
        by_cases hne0 : (ignorable &&& sh) = 0#u64
        · simp only [hne0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs2'
          cases Result.ok_injective hs2'
          exact ⟨(fun _ hc => by cases hc; rfl), (fun _ hc => by cases hc)⟩
        · have hneB : ((ignorable &&& sh) != 0#u64) = true := bne_iff_ne.mpr hne0
          simp only [hneB, ↓reduceIte] at hs2'
          cases Result.ok_injective hs2'
          exact ⟨(fun _ hc => by cases hc),
            (fun _ hc => by cases hc; exact ⟨hi64v, u64_and_bit_ne_zero hi64v hsh hne0, rfl⟩)⟩
      · simp only [hi64, ↓reduceIte] at hs2'
        cases Result.ok_injective hs2'
        exact ⟨(fun _ hc => by cases hc; rfl), (fun _ hc => by cases hc)⟩
    cases s2 with
    | inr t =>
      obtain ⟨hi64, hbit, rfl⟩ := hs2Spec.2 t rfl
      have hrec := hLoop qs2 (hqs2Eq ▸ hleg) hinv (by rw [hiter1S, hiter1E]; omega)
        (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) (fun j hj => hXArgs j (hiter1E ▸ hj))
        (fun j hj => hYArgs j (hiter1E ▸ hj)) hforX hforY hxB hyB hoA hxU hyU hIgn
        (atCursor_of (MBody.evalWith_call_ok h_after_s2))
      refine ⟨fun en' hc => ?_, fun r' en' it' bk hc => hrec.2 r' en' it' bk hc⟩
      obtain ⟨G', hp', hcont⟩ := hrec.1 en' hc
      refine ⟨G', hp', fun Δ' hext hal hprev => ?_⟩
      rw [hiter1S] at hcont
      apply hcont Δ' hext hal
      rw [htakeX, htakeY]
      obtain ⟨n, us, cls, rfl, hIgnEntry⟩ := hIgn iter.start.val hi64 hbit
      rcases hIgnEntry with hsigEv | habs
      · exact .spinesProof hprev (by rw [htakeLen]; exact hi64)
          (by rw [htakeLen]; exact evidence_of_extends (Evidence.mono_locals hp'.ghost.locals hsigEv) hext trivial)
      · exact .spinesAbsent hprev (by rw [htakeLen]; exact hi64) (by rw [htakeLen]; exact habs)
    | inl it2 =>
      rw [hs2Spec.1 it2 rfl] at h_after_s2
      obtain ⟨i1, hi1, h_after_s2⟩ := bind_lift_ok h_after_s2
      obtain ⟨aV, haIdx, h_after_s2⟩ := bind_lift_ok h_after_s2
      obtain ⟨i2, hi2, h_after_s2⟩ := bind_lift_ok h_after_s2
      obtain ⟨bV, hbIdx, h_after_s2⟩ := bind_lift_ok h_after_s2
      obtain ⟨bne, hbne, h_after_s2⟩ := bind_lift_ok h_after_s2
      have hi1Val : i1.val = ax.val + iter.start.val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
          (by rw [hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs])
      have hi2Val : i2.val = ay.val + iter.start.val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
          (by rw [hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs])
      have haGet := vec_index_usize_sg haIdx
      rw [hi1Val, hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs, Option.some.injEq] at haGet
      have hbGet := vec_index_usize_sg hbIdx
      rw [hi2Val, hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs, Option.some.injEq] at hbGet
      have haR : ReadsVal (EngineRd en) aV (xs[iter.start.val]'hltXs) := by
        rw [← haGet]; exact forall₂_get_sg hforX hltXVs
      have hbR : ReadsVal (EngineRd en) bV (ys[iter.start.val]'hltYs) := by
        rw [← hbGet]; exact forall₂_get_sg hforY hltYVs
      have haMem : aV ∈ xVs := by rw [← haGet]; exact List.getElem_mem hltXVs
      have hbMem : bV ∈ yVs := by rw [← hbGet]; exact List.getElem_mem hltYVs
      obtain ⟨s3, qs3, hs3, h_after_s3⟩ := MBody.evalWith_bind_ok h_after_s2
      have hs3Spec :
          AllReplies (LegalReply cl own) qs3 ∧
          (∀ self1, s3 = .inl self1 →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              ConversionEvidence W G1.locals o (xs[iter.start.val]'hltXs) (ys[iter.start.val]'hltYs)) ∧
          (∀ r' self1 it bk, s3 = .inr (r', self1, it, bk) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ val, r' = .Ok val → val = false) ∧
            (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) := by
        cases bne with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs3
          obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok hs3
          cases Result.ok_injective hs3'
          have habEq : aV = bV := by
            unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hbne
            by_contra hne
            simp [nbe.V.Insts.CoreCmpPartialEqV.eq, hne] at hbne
          subst habEq
          have hValEq : xs[iter.start.val]'hltXs = ys[iter.start.val]'hltYs := haR.functional hbR
          exact ⟨by rw [hqs3Eq, hqs2Eq]; exact hleg,
            fun _ hc => by
              cases hc
              exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .inl (hValEq ▸ .convRefl)⟩,
            fun _ _ _ _ hc => by cases hc⟩
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs3
          obtain ⟨⟨rConv, self1⟩, qC, hconv, hs3⟩ := bind_call_ok hs3
          have hqC : AllReplies (LegalReply cl own) qC := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix (hqs2Eq ▸ hleg)
          obtain ⟨G1, hp1, hconvPost⟩ := hConv qs2 (hqs2Eq ▸ hleg) hinv haR hbR
            (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
            (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) (atCursor_of hconv)
          cases rConv with
          | Err _ =>
            obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok hs3
            cases Result.ok_injective hs3'
            exact ⟨hqs3Eq ▸ hqC, (fun _ hc => by cases hc),
              (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; receipt)⟩)⟩
          | Ok bConv =>
            cases bConv with
            | false =>
              obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok hs3
              cases Result.ok_injective hs3'
              exact ⟨hqs3Eq ▸ hqC, (fun _ hc => by cases hc),
                (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
            | true =>
              obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok hs3
              cases Result.ok_injective hs3'
              have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
              exact ⟨hqs3Eq ▸ hqC, fun _ hc => by
                  cases hc
                  exact ⟨G1, hp1, fun Δ' hcur hal => hconvPost rfl Δ' hcur (hJoin Δ' hal)⟩,
                fun _ _ _ _ hc => by cases hc⟩
      obtain ⟨hqs3Leg, hs3Spec1, hs3Spec2⟩ := hs3Spec
      cases s3 with
      | inr p =>
        rcases p with ⟨r', self1, it, bk⟩
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
        cases Result.ok_injective h'
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact hs3Spec2 r' self1 it bk rfl)⟩
      | inl self1 =>
        obtain ⟨G1, hp1, hConvStep⟩ := hs3Spec1 self1 rfl
        have hXArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ax.val + j]? = xVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
          have hg0 := hXArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hYArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ay.val + j]? = yVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
          have hg0 := hYArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact hxU u hu
        have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact hyU u hu
        have hIgn1 : ∀ j, j < 64 → ignorable.val.testBit j = true →
            ∃ n us cls, hx = .const n us cls ∧
              (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j) := by
          intro j hj hbit
          obtain ⟨n, us, cls, hhx, hdisj⟩ := hIgn j hj hbit
          exact ⟨n, us, cls, hhx, hdisj.imp (Evidence.mono_locals hp1.ghost.locals) id⟩
        have hrec := hLoop qs3 hqs3Leg hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
          hoA hxU1 hyU1 hIgn1 (atCursor_of (MBody.evalWith_call_ok h_after_s3))
        refine ⟨fun en' hc => ?_, fun r' en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hcont⟩ := hrec.1 en' hc
          refine ⟨G2, hp1.trans hp2, fun Δ' hext hal hprev => ?_⟩
          rw [hiter1S] at hcont
          apply hcont Δ' hext hal
          rw [htakeX, htakeY]
          rcases convEvidence_of_extends (ConversionEvidence.mono_locals hp2.ghost.locals hConvStep) hext hal with h1 | h2
          · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
          · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

/-! #### 8. `conv_spines` -/

private noncomputable abbrev convSpinesMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.member

/-- `conv_spines_step` over the twin's pure member. -/
theorem conv_spines_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSig : ∀ q, AllReplies (LegalReply cl own) q →
      SignatureSpec W (fun en n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.index) q (en, n)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (fun arg => (convSpinesMember arg).evalWith cc (convSpinesMember arg).entry) q (en, x, y)) := by
  intro q hleg G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convSpinesMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨⟨hdx, sx⟩, hspX, h⟩ := bind_lift_ok h
  obtain ⟨_, hViewY, h⟩ := bind_lift_ok h
  obtain ⟨⟨hdy, sy⟩, hspY, h⟩ := bind_lift_ok h
  have hslotX := view_spine_spec_sg hvw hspX
  have hslotY := view_spine_spec_sg hViewY hspY
  by_cases hsxy : sx = sy
  · subst hsxy
    rw [evalWith_dite_pos (p := (sx = sx)) rfl] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hxsys : xs = ys := by
      cases hxR with | neutral hsv1 _ hs1 =>
        cases hyR with | neutral hsv2 _ hs2 =>
          rw [hslotX] at hsv1; cases hsv1
          rw [hslotY] at hsv2; cases hsv2
          exact hs1.functional hs2
    subst hxsys
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => Derives.spines_refl _⟩
  · rw [evalWith_dite_neg (p := (sx = sy)) hsxy] at h
    obtain ⟨ix, hix, h⟩ := bind_lift_ok h
    obtain ⟨spX, hspXIdx, h⟩ := bind_lift_ok h
    obtain ⟨axU, haxU, h⟩ := bind_lift_ok h
    obtain ⟨lenx, hlenx, h⟩ := bind_lift_ok h
    obtain ⟨iy, hiy, h⟩ := bind_lift_ok h
    obtain ⟨spY, hspYIdx, h⟩ := bind_lift_ok h
    obtain ⟨ayU, hayU, h⟩ := bind_lift_ok h
    obtain ⟨leny, hleny, h⟩ := bind_lift_ok h
    by_cases hne : (lenx != leny) = true
    · rw [evalWith_dite_pos (p := ((lenx != leny) = true)) hne] at h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · rw [evalWith_dite_neg (p := ((lenx != leny) = true)) hne] at h
      have hlenEq : lenx = leny := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
      subst hlenEq
      obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
      obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
      obtain ⟨s2, qs2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
      have hv2Eq : v2 = .Neutral hdx sx :=
        Option.some.inj ((view_val_slot hvw1 hv2).symm.trans hslotX)
      rw [hv2Eq] at hs2
      dsimp only at hs2
      have hs2Spec :
          AllReplies (LegalReply cl own) qs2 ∧
          (∀ self1 ign, s2 = .inl (self1, ign) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              ∀ j, j < 64 → ign.val.testBit j = true →
                ∃ n us cls, hx = .const n us cls ∧
                  (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) ∧
          (∀ r' self1, s2 = .inr (r', self1) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ ∃ e, r' = .Err e ∧ FailureIn W G1 Δ self1 e) := by
        cases hdx with
        | Const n lvls cls =>
          obtain ⟨⟨rSig, self1⟩, qSig, hsig, hs2⟩ := bind_call_ok hs2
          have hqSig : AllReplies (LegalReply cl own) qSig := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsig; exact allReplies_suffix hleg
          obtain ⟨G1, hp1, hsigPost⟩ := hSig q hleg hinv (atCursor_of hsig)
          cases rSig with
          | Err eSig =>
            obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
            cases Result.ok_injective hs2'
            exact ⟨hqs2Eq ▸ hqSig, (fun _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G1, hp1, eSig, rfl, hsigPost⟩)⟩
          | Ok sig =>
            obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
            obtain ⟨ign, hign, hs2'⟩ := bind_eq_ok hs2'
            cases Result.ok_injective hs2'
            cases Result.ok_injective hign
            have hhxConst : ∃ us, hx = .const n us cls := by
              cases hxR with | neutral hsv hhd _ =>
                rw [hslotX] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
            refine ⟨hqs2Eq ▸ hqSig, fun _ _ hc => ?_, fun _ _ hc => by cases hc⟩
            cases hc
            refine ⟨G1, hp1, fun j hj hbit => ?_⟩
            obtain ⟨us, rfl⟩ := hhxConst
            rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
            rcases hbit with hp | ha
            · exact ⟨n, us, cls, rfl, .inl (hsigPost.1 j hj hp)⟩
            · exact ⟨n, us, cls, rfl, .inr (hsigPost.2 j hj ha)⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
          cases Result.ok_injective hs2'
          exact ⟨hqs2Eq ▸ hleg, fun _ _ hc => by
              cases hc
              exact ⟨G, EnginePost.refl hinv, fun j _ hbit => by rw [u64_zero_testBit] at hbit; cases hbit⟩,
            fun _ _ hc => by cases hc⟩
      obtain ⟨hqs2Leg, hs2Spec1, hs2Spec2⟩ := hs2Spec
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', self1⟩
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        obtain ⟨G1, hp1, e, rfl, hfe⟩ := hs2Spec2 r' self1 rfl
        exact ⟨G1, hp1, hfe⟩
      | inl p2 =>
        rcases p2 with ⟨self1, ign⟩
        obtain ⟨G1, hp1, hIgn⟩ := hs2Spec1 self1 ign rfl
        obtain ⟨s3, qs3, hs3, h_after_s3⟩ := bind_call_ok h_after_s2
        obtain ⟨xVs, hxH, hforX, huXVs, hxsBel⟩ := neu_spine_info_sg hinv hslotX hxR
        obtain ⟨yVs, hyH, hforY, huYVs, hysBel⟩ := neu_spine_info_sg hinv hslotY hyR
        have hspXGet : en.s.spines.val[sx.val]? = some spX := by
          have hixV : ix.val = sx.val := by
            simp only [lift] at hix; cases Result.ok_injective hix; exact usize_cast_u32_val_sg sx
          rw [← hixV]; exact vec_index_usize_sg hspXIdx
        have hspYGet : en.s.spines.val[sy.val]? = some spY := by
          have hiyV : iy.val = sy.val := by
            simp only [lift] at hiy; cases Result.ok_injective hiy; exact usize_cast_u32_val_sg sy
          rw [← hiyV]; exact vec_index_usize_sg hspYIdx
        obtain ⟨hxVsLen, hxArgsGet⟩ := spine_handles_get_sg (hp1.ext.spines _ _ hspXGet) (hxH.mono hp1.ext)
        obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_sg (hp1.ext.spines _ _ hspYGet) (hyH.mono hp1.ext)
        have haxUVal : axU.val = spX.start.val := by
          simp only [lift] at haxU; cases Result.ok_injective haxU; exact usize_cast_u32_val_sg spX.start
        have hayUVal : ayU.val = spY.start.val := by
          simp only [lift] at hayU; cases Result.ok_injective hayU; exact usize_cast_u32_val_sg spY.start
        have hlenxVal : lenx.val = spX.len.val := by
          simp only [lift] at hlenx; cases Result.ok_injective hlenx; exact usize_cast_u32_val_sg spX.len
        have hlenyVal : lenx.val = spY.len.val := by
          simp only [lift] at hleny; cases Result.ok_injective hleny; exact usize_cast_u32_val_sg spY.len
        have hEndX : lenx.val = xs.length := by rw [hlenxVal, ← hxVsLen, hforX.length_eq]
        have hEndY : lenx.val = ys.length := by rw [hlenyVal, ← hyVsLen, hforY.length_eq]
        let oJoin := (G.handles.val x).join (G.handles.val y)
        obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
        have huXVs1 : ∀ u ∈ xVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact (huXVs u hu).trans huX
        have huYVs1 : ∀ u ∈ yVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_sg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact (huYVs u hu).trans huY
        have hloop := hLoop qs2 hqs2Leg hp1.inv (Nat.zero_le _) hEndX hEndY
          (fun j hj => by rw [haxUVal]; exact hxArgsGet j (hlenxVal ▸ hj))
          (fun j hj => by rw [hayUVal]; exact hyArgsGet j (hlenyVal ▸ hj))
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxsBel _ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hysBel _ hyB b hb)
          hoJoinA huXVs1 huYVs1 hIgn (atCursor_of hs3)
        cases s3 with
        | inl e2 =>
          obtain ⟨G2, hp2, hcont⟩ := hloop.1 e2 rfl
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          refine ⟨G2, hp1.trans hp2, fun _ Δ' hcur hal => ?_⟩
          exact hcont Δ' (fun i l hl => by rw [hcur i]; exact hl) hal .spinesNil
        | inr p3 =>
          rcases p3 with ⟨r', e2, it, bk⟩
          obtain ⟨G2, hp2, hfalse⟩ := hloop.2 r' e2 it bk rfl
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          refine ⟨G2, hp1.trans hp2, ?_⟩
          cases r' with
          | Err _ => exact hfalse.2 _ rfl
          | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)


/-! #### 9. `probe_spines_loop` -/

private noncomputable abbrev scoped_spinesMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.scoped_spines.member

theorem scoped_spines_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (childSpec : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (fun arg => (scoped_spinesMember arg).evalWith cc (scoped_spinesMember arg).entry) q (en, x, y)) := by
  intro q hleg G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [scoped_spinesMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.scoped_spines.member.eq_body] at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨child, _, h⟩ := bind_lift_ok h
  by_cases zero : child = 0#u32
  · replace h := (evalWith_dite_pos zero).symm.trans h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun h => by cases h⟩
  replace h := (evalWith_dite_neg zero).symm.trans h
  have start := hinv.withProbe (some child)
  obtain ⟨⟨res, out⟩, mid, step, h⟩ := MBody.evalWith_bind_ok h
  have call := atCursor_of (MBody.evalWith_call_ok step)
  obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨G', post, evidence⟩ := childSpec q hleg start.inv hxR hyR hxB hyB hxA hyA call
  have base := start.trans post
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨remaining, _, h⟩ := bind_eq_ok h
  obtain ⟨failed, _, h⟩ := bind_eq_ok h
  have keep : ∀ ab, ok (res, { out with probe := some remaining, aborted := ab }) = ok (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match (generalizing := false) r with
        | .Err f => FailureIn W G' Δ en' f
        | .Ok b => b = true → Evidence W G'.locals ((G.handles.val x).join (G.handles.val y)) (.spines hx xs ys) := by
    intro ab result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact ⟨G', base.trans (post.inv.withProbeAborted (some remaining) ab), by cases res <;> exact evidence⟩
  split at h
  · obtain ⟨⟨ab, refused⟩, _, h⟩ := bind_eq_ok h
    change (if refused = true then _ else _) = _ at h
    split at h
    · change (if core.option.Option.is_none out.wanted = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · exact keep ab h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have cleared := post.inv.withProbeAborted (some remaining) none
          exact ⟨G', (base.trans cleared).trans (EnginePost.of_failure cleared.inv), fun h => by cases h⟩
      · exact keep ab h
    · exact keep ab h
  · exact keep out.aborted h

private noncomputable abbrev retry_argumentMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.retry_argument.member

theorem retry_argument_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (childSpec : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (fun arg => (retry_argumentMember arg).evalWith cc (retry_argumentMember arg).entry) q (en, x, y)) := by
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR hxB hyB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [retry_argumentMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.retry_argument.member.eq_body] at h
  dsimp only at h
  have mark := hinv.setDiverged
  have start := mark.trans (mark.inv.setSearchProbe .Scoped (some nbe.PROBE_BUDGET) en.aborted)
  obtain ⟨⟨res, out⟩, mid, step, h⟩ := MBody.evalWith_bind_ok h
  have call := atCursor_of (MBody.evalWith_call_ok step)
  obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨G', post, evidence⟩ := childSpec q hleg start.inv (hxR.mono start.ext) (hyR.mono start.ext)
    hxB hyB hxA hyA call
  have reset := (start.trans post).trans (post.inv.setSearchProbe en.spine_search none none)
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G', reset.trans (EnginePost.of_failure reset.inv), fun h => by cases h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G', reset, by cases res <;> exact evidence⟩

private noncomputable abbrev probeSpinesLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.member

open scoped Model.ProofParts in
start_proof probe_spines_loop_stepP_parts {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hRetry : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.retry_argument.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (fun arg => (probeSpinesLoopMember arg).evalWith cc (probeSpinesLoopMember arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19)) := by
  intro q hleg G Δ iter en x y sx sy ax lenx ay leny ignorable decided e1 c s s1 sdm e2 c1
    hx xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [probeSpinesLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_usize_sg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    refine ⟨fun b en' hc => ?_, fun _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun hb => ⟨hb, fun Δ' _ _ hprev => by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hprev
      exact hprev⟩⟩
  case' inr =>
    obtain ⟨s2, qs2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
    obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
    obtain ⟨s3, qs3, hs3, h_after_s3⟩ := MBody.evalWith_bind_ok h_after_s2
    have hltXs : iter.start.val < xs.length := hEndX ▸ hlt
    have hltYs : iter.start.val < ys.length := hEndY ▸ hlt
    have htakeX : xs.take (iter.start.val + 1) = xs.take iter.start.val ++ [xs[iter.start.val]'hltXs] :=
      take_succ_append_sg hltXs
    have htakeY : ys.take (iter.start.val + 1) = ys.take iter.start.val ++ [ys[iter.start.val]'hltYs] :=
      take_succ_append_sg hltYs
    have htakeLen : (xs.take iter.start.val).length = iter.start.val :=
      List.length_take_of_le (Nat.le_of_lt hltXs)
    have hs2Spec := probe_mask (iter := iter) hs2'
    suffices hs3Spec :
        AllReplies (LegalReply cl own) qs3 ∧
        (∀ e3 dec3 it3, s3 = .inl (e3, dec3, it3) →
          it3 = iter1 ∧ ∃ G1, EnginePost W G Δ en e3 G1 ∧
            (dec3 = true → decided = true ∧
              ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals → o.Allows Δ' →
                Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
                Derives W Δ' (.spines hx (xs.take (iter.start.val + 1)) (ys.take (iter.start.val + 1))))) ∧
        (∀ t, s3 = .inr (.inl t) →
          ∃ G1 e3, EnginePost W G Δ en e3 G1 ∧
            t = (e3, x, y, sx, sy, ax, lenx, ay, leny, ignorable, decided, iter1, e1, c, s, s1, sdm, e2, c1) ∧
            ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals → o.Allows Δ' →
              Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
              Derives W Δ' (.spines hx (xs.take (iter.start.val + 1)) (ys.take (iter.start.val + 1)))) ∧
        (∀ t, s3 = .inr (.inr t) →
          ∃ G1, EnginePost W G Δ en t.2 G1 ∧ (∀ val, t.1 = .Ok val → val = false) ∧
          (∀ f, t.1 = .Err f → FailureIn W G1 Δ t.2 f)) by
      obtain ⟨hqs3Leg, hs3Spec1, hs3Spec2, hs3Spec3⟩ := hs3Spec
      let loop := fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.index) qs3
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19)
      cases s3 with
      | inl p =>
        rcases p with ⟨e3, dec3, it3⟩
        obtain ⟨hit3, G1, hp1, hstep⟩ := hs3Spec1 e3 dec3 it3 rfl
        subst it3
        exact probe_resume (fn := loop) (hLoop qs3 hqs3Leg) hp1 hlt hiter1S hiter1E hEndX hEndY
          hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn hstep (atCursor_of (MBody.evalWith_call_ok h_after_s3))
      | inr s4 =>
        cases s4 with
        | inr t =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
          cases Result.ok_injective h'
          exact ⟨(fun _ _ hc => by cases hc),
            (fun _ hc => by cases hc; exact hs3Spec3 t rfl)⟩
        | inl t =>
          obtain ⟨G1, e3, hp1, rfl, hstep'⟩ := hs3Spec2 t rfl
          exact probe_resume (fn := loop) (hLoop qs3 hqs3Leg) hp1 hlt hiter1S hiter1E hEndX hEndY
            hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU hIgn (fun hdec => ⟨hdec, hstep'⟩) (atCursor_of (MBody.evalWith_call_ok h_after_s3))
    cases s2
    case inr p =>
        rcases p with ⟨e', dec', it2⟩
        obtain ⟨hi64, hbit, rfl, rfl, rfl⟩ := hs2Spec.2 e' dec' it2 rfl
        obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok hs3
        cases Result.ok_injective hs3'
        obtain ⟨n, us, cls, rfl, hIgnEntry⟩ := hIgn iter.start.val hi64 hbit
        refine ⟨by rw [hqs3Eq, hqs2Eq]; exact hleg, fun _ _ _ hc => ?_, (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
        cases hc
        refine ⟨rfl, G, EnginePost.refl hinv, fun hdec => ⟨hdec, fun Δ' hext _ hprev => ?_⟩⟩
        rw [htakeX, htakeY]
        rcases hIgnEntry with hsigEv | habs
        · exact .spinesProof hprev (by rw [htakeLen]; exact hi64)
            (by rw [htakeLen]; exact evidence_of_extends hsigEv hext trivial)
        · exact .spinesAbsent hprev (by rw [htakeLen]; exact hi64) (by rw [htakeLen]; exact habs)
    case' inl it2 =>
        have hit := hs2Spec.1 it2 rfl
        subst it2
        obtain ⟨i1, hi1, hs3⟩ := bind_lift_ok hs3
        obtain ⟨aV, haIdx, hs3⟩ := bind_lift_ok hs3
        obtain ⟨i2, hi2, hs3⟩ := bind_lift_ok hs3
        obtain ⟨bV, hbIdx, hs3⟩ := bind_lift_ok hs3
        obtain ⟨beq, hbeq, hs3⟩ := bind_lift_ok hs3
        obtain ⟨haR, _⟩ := probe_arg hforX hltXs (hXArgs _ hlt) hi1 haIdx
        obtain ⟨hbR, _⟩ := probe_arg hforY hltYs (hYArgs _ hlt) hi2 hbIdx
        obtain ⟨choice, qChoice, choiceRun, route⟩ := MBody.evalWith_bind_ok hs3
        obtain ⟨routeEq, same⟩ := MBody.evalWith_lift_ok route
        subst qs3
        cases beq
        case true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at choiceRun
          obtain ⟨hs3', hqs3Eq⟩ := MBody.evalWith_lift_ok choiceRun
          cases Result.ok_injective hs3'
          cases Result.ok_injective routeEq
          have habEq : aV = bV := by
            unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hbeq
            exact of_decide_eq_true (Result.ok_injective hbeq)
          subst habEq
          have hValEq : xs[iter.start.val]'hltXs = ys[iter.start.val]'hltYs := haR.functional hbR
          refine ⟨by rw [hqs3Eq, hqs2Eq]; exact hleg, fun _ _ _ hc => ?_, (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
          cases hc
          refine ⟨rfl, G, EnginePost.refl hinv, fun hdec => ⟨hdec, fun Δ' _ _ hprev => ?_⟩⟩
          rw [htakeX, htakeY, hValEq]
          exact .spinesApp (dir := true) hprev (fun _ => .convRefl) (fun h => by cases h)
        revert hpre hConv hRetry

open scoped Model.ProofParts in
resume_proof probe_spines_loop_stepP_parts := by
  have haMem := (probe_arg hforX hltXs (hXArgs _ hlt) hi1 haIdx).2
  have hbMem := (probe_arg hforY hltYs (hYArgs _ hlt) hi2 hbIdx).2
  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at choiceRun
  obtain ⟨⟨credit, allowance⟩, _, hs3⟩ := bind_lift_ok choiceRun
  have reset := hinv.setRetry credit
  have hpProbe := reset.trans (reset.inv.withProbe (some allowance))
  obtain ⟨⟨rConv, self1⟩, qC, hconv, hs4⟩ := bind_call_ok hs3
  have hqC : AllReplies (LegalReply cl own) qC := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix (hqs2Eq ▸ hleg)
  obtain ⟨G1, hp1, hconvPost⟩ := hConv qs2 (hqs2Eq ▸ hleg) hpProbe.inv haR hbR
    (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
    (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) (atCursor_of hconv)
  obtain ⟨_, cut⟩ := member_prefix hpre _ _ hs4
  refine ⟨allReplies_suffix (cut ▸ hqC), ?_⟩
  obtain ⟨_, _, hs4⟩ := bind_lift_ok hs4
  obtain ⟨step, mid, inspect, finish⟩ := MBody.evalWith_bind_ok hs4
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok finish
  have hp01 : EnginePost W G Δ en { self1 with probe := none, aborted := none } G1 :=
    (hpProbe.trans hp1).trans (hp1.inv.withProbeAborted none none)
  dsimp only [core.option.Option.take] at inspect
  cases reasonEq : self1.aborted
  case none =>
    rw [reasonEq] at inspect
    obtain ⟨inspect, _⟩ := MBody.evalWith_lift_ok inspect
    cases rConv with
    | Err eConv =>
      cases Result.ok_injective inspect
      cases Result.ok_injective finish
      cases Result.ok_injective routeEq
      exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
        (fun _ hc => by cases hc; exact ⟨G1, hp01, fun _ h => (by cases h), fun _ hf => by
            cases hf
            exact FailureIn.of_rd_failure (en := self1) (u := eConv) rfl rfl hconvPost⟩)⟩
    | Ok val =>
      cases val with
      | false =>
        cases Result.ok_injective inspect
        cases Result.ok_injective finish
        cases Result.ok_injective routeEq
        exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
          (fun _ hc => by cases hc; exact ⟨G1, hp01, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
      | true =>
        cases Result.ok_injective inspect
        cases Result.ok_injective finish
        cases Result.ok_injective routeEq
        have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
        refine ⟨(fun _ _ _ hc => by cases hc), fun _ hc => ?_, (fun _ hc => by cases hc)⟩
        cases hc
        refine ⟨G1, { self1 with probe := none, aborted := none }, hp01, rfl, fun Δ' hext hal hprev => ?_⟩
        rw [htakeX, htakeY]
        rcases convEvidence_of_extends (hconvPost rfl) hext (hJoin Δ' hal) with h1 | h2
        · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
        · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)


open scoped Model.ProofParts in
resume_proof probe_spines_loop_stepP_parts := by
  rename_i reason
  rw [reasonEq] at inspect
  obtain ⟨⟨mode, pooled⟩, read, inspect⟩ := bind_lift_ok inspect
  have same := pooled_search_eq (before := self1.spine_search) read
  subst mode
  obtain ⟨⟨store, credit', tag⟩, update, inspect⟩ := bind_lift_ok inspect
  let ready := { self1 with s := store, retry := credit', probe := none, aborted := none, failure := none }
  have hpReady : EnginePost W G Δ en ready G1 := by
    change (if pooled = true then _ else _) = _ at update
    cases pooled
    · cases Result.ok_injective update
      exact hp01.trans (EnginePost.of_failure hp01.inv)
    · obtain ⟨⟨_, _⟩, _, update⟩ := bind_eq_ok update
      cases Result.ok_injective update
      exact hp01.pooledAbort _
  obtain ⟨retry, _, attempt, rawTail⟩ := MBody.evalWith_bind_ok inspect
  obtain ⟨tail, _⟩ := MBody.evalWith_lift_ok rawTail
  clear rawTail
  obtain ⟨result, decideEq, tail⟩ := bind_eq_ok tail
  obtain ⟨dispatch, routeStep, inspect⟩ := bind_eq_ok tail
  have retrySpec :
      (∀ next, retry = .inl next → ∃ G2, EnginePost W G Δ en next G2) ∧
      (∀ r next, retry = .inr (.inl (r, next)) → ∃ G2 f, r = .Err f ∧
        EnginePost W G Δ en next G2 ∧ FailureIn W G2 Δ next f) ∧
      (∀ next bit, retry = .inr (.inr (next, bit)) → bit = decided ∧
        ∃ G2, EnginePost W G Δ en next G2 ∧
        ConversionEvidence W G2.locals ((G.handles.val aV).join (G.handles.val bV))
          (xs[iter.start.val]'hltXs) (ys[iter.start.val]'hltYs)) := by
    by_cases enabled : self1.config.scoped = true
    case neg =>
      replace attempt := (evalWith_dite_neg enabled).symm.trans attempt
      cases Result.ok_injective (MBody.evalWith_lift_ok attempt).1
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    replace attempt := (evalWith_dite_pos enabled).symm.trans attempt
    obtain ⟨nested, _, attempt⟩ := bind_lift_ok attempt
    by_cases test : nested = true
    case neg =>
      replace attempt := (evalWith_dite_neg test).symm.trans attempt
      cases Result.ok_injective (MBody.evalWith_lift_ok attempt).1
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    replace attempt := (evalWith_dite_pos test).symm.trans attempt
    by_cases test : core.option.Option.is_none self1.wanted = true
    case neg =>
      replace attempt := (evalWith_dite_neg test).symm.trans attempt
      cases Result.ok_injective (MBody.evalWith_lift_ok attempt).1
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    replace attempt := (evalWith_dite_pos test).symm.trans attempt
    obtain ⟨spent, _, attempt⟩ := bind_lift_ok attempt
    by_cases over : spent = true
    · replace attempt := (evalWith_dite_pos over).symm.trans attempt
      cases Result.ok_injective (MBody.evalWith_lift_ok attempt).1
      exact ⟨(fun _ h => by cases h; exact ⟨_, hpReady⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    replace attempt := (evalWith_dite_neg over).symm.trans attempt
    obtain ⟨⟨answer, next⟩, _, raw, attempt⟩ := bind_call_ok attempt
    have call := atCursor_of raw
    obtain ⟨attempt, _⟩ := MBody.evalWith_lift_ok attempt
    obtain ⟨G2, post, evidence⟩ := hRetry qC hqC hpReady.inv (haR.mono hpReady.ext)
      (hbR.mono hpReady.ext) (by rw [hpReady.sameD]; exact hxB _ (List.getElem_mem hltXs))
      (by rw [hpReady.sameD]; exact hyB _ (List.getElem_mem hltYs))
      (by rw [hpReady.ghost.valOrigin haR]; exact hxU aV haMem Δ hoA)
      (by rw [hpReady.ghost.valOrigin hbR]; exact hyU bV hbMem Δ hoA) call
    have hp := hpReady.trans post
    cases answer with
    | Err f =>
      cases Result.ok_injective attempt
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact ⟨_, _, rfl, hp, evidence⟩),
        fun _ _ h => by cases h⟩
    | Ok b =>
      cases b
      · cases Result.ok_injective attempt
        exact ⟨(fun _ h => by cases h; exact ⟨_, hp⟩), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      cases Result.ok_injective attempt
      refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun _ _ hcase => ?_⟩
      cases hcase
      refine ⟨rfl, _, hp, ?_⟩
      rw [hpReady.ghost.valOrigin haR, hpReady.ghost.valOrigin hbR] at evidence
      exact evidence rfl
  cases retry
  case inl next =>
    obtain ⟨G2, hp⟩ := retrySpec.1 next rfl
    cases pooled <;> cases Result.ok_injective decideEq <;> cases Result.ok_injective routeStep <;>
      cases Result.ok_injective inspect <;> cases Result.ok_injective finish <;> cases Result.ok_injective routeEq
    · exact ⟨(fun _ _ _ hc => by cases hc; exact ⟨rfl, _, hp, fun h => by cases h⟩),
        (fun _ hc => by cases hc), fun _ hc => by cases hc⟩
    · exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
        (fun _ hc => by cases hc; exact ⟨_, hp, (fun _ h => by cases h; rfl), fun _ h => by cases h⟩)⟩

open scoped Model.ProofParts in
finish_proof probe_spines_loop_stepP_parts := by
  rename_i branch
  cases branch with
  | inl pair =>
    obtain ⟨G2, f, eq, hp, hf⟩ := retrySpec.2.1 pair.1 pair.2 rfl
    cases Result.ok_injective decideEq
    cases Result.ok_injective routeStep
    cases Result.ok_injective inspect
    cases Result.ok_injective finish
    cases Result.ok_injective routeEq
    refine ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc), fun _ hc => ?_⟩
    cases hc
    exact ⟨_, hp, (fun _ h => by rw [eq] at h; cases h), fun _ h => by rw [eq] at h; cases h; exact hf⟩
  | inr pair =>
    obtain ⟨bit, G2, hp, ev⟩ := retrySpec.2.2 pair.1 pair.2 rfl
    cases Result.ok_injective decideEq
    cases Result.ok_injective routeStep
    cases Result.ok_injective inspect
    cases Result.ok_injective finish
    cases Result.ok_injective routeEq
    refine ⟨fun _ _ _ hc => ?_, (fun _ hc => by cases hc), fun _ hc => by cases hc⟩
    cases hc
    refine ⟨rfl, _, hp, fun hb => ⟨bit.symm.trans hb, fun Δ' hext hal hprev => ?_⟩⟩
    rw [htakeX, htakeY]
    have hJoin := origin_join_refines_sg (hxU aV haMem) (hyU bV hbMem)
    rcases convEvidence_of_extends ev hext (hJoin Δ' hal) with h1 | h2
    · exact .spinesApp (dir := true) hprev (fun _ => h1) (fun h => by cases h)
    · exact .spinesApp (dir := false) hprev (fun h => by cases h) (fun _ => h2)

theorem probe_spines_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hRetry : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.retry_argument.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (fun arg => (probeSpinesLoopMember arg).evalWith cc (probeSpinesLoopMember arg).entry) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19)) :=
  probe_spines_loop_stepP_parts hpre hConv hRetry hLoop

/-! #### 10. `probe_spines` -/

private noncomputable abbrev probeSpinesMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines.member

open scoped Model.ProofParts in
start_proof probe_spines_stepP_parts {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hScoped : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.scoped_spines.index) q (en, x, y)))
    (hSig : ∀ q, AllReplies (LegalReply cl own) q →
      SignatureSpec W (fun en n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.index) q (en, n)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (fun arg => (probeSpinesMember arg).evalWith cc (probeSpinesMember arg).entry) q (en, x, y)) := by
  intro q hleg G Δ en en' x y hx hy xs ys r hinv hxR hyR hxB hyB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [probeSpinesMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨mode, isScoped⟩, read, h⟩ := bind_lift_ok h
  have same := scoped_search_eq (before := en.spine_search) read
  subst mode
  by_cases active : isScoped = true
  · replace h := (evalWith_dite_pos active).symm.trans h
    exact hScoped q hleg hinv hxR hyR hxB hyB hxA hyA (atCursor_of (MBody.evalWith_call_ok h))
  replace h := (evalWith_dite_neg active).symm.trans h
  obtain ⟨route, cursor, step, h⟩ := MBody.evalWith_bind_ok h
  cases route
  case inl search =>
    obtain ⟨_, cut⟩ := member_prefix hpre _ _ step
    have legal := allReplies_suffix (cut ▸ hleg)
    have start := hinv.setSearchProbe search en.probe en.aborted
    obtain ⟨⟨res, out⟩, _, raw, h⟩ := bind_call_ok h
    have call := atCursor_of raw
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨G', post, evidence⟩ := hConvSpines cursor legal start.inv hxR hyR hxB hyB hxA hyA call
    have base := start.trans post
    obtain ⟨failed, _, h⟩ := bind_eq_ok h
    split at h
    · change (if core.option.Option.is_some out.probe = true then _ else _) = _ at h
      split at h
      · obtain ⟨⟨ab, refused⟩, _, h⟩ := bind_eq_ok h
        change (if refused = true then _ else _) = _ at h
        split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G', base.trans (post.inv.withAborted (some .NestedRefusal)), by cases res <;> exact evidence⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G', base.trans (post.inv.withAborted ab), by cases res <;> exact evidence⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G', base, evidence⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G', base, evidence⟩
  revert hSig hLoop

open scoped Model.ProofParts in
resume_proof probe_spines_stepP_parts := by
  cases Result.ok_injective (MBody.evalWith_lift_ok h).1
  by_cases probing : core.option.Option.is_some en.probe = true
  · replace step := (evalWith_dite_pos probing).symm.trans step
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
  replace step := (evalWith_dite_neg probing).symm.trans step
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨inner, start, route, h⟩ := MBody.evalWith_bind_ok step
  cases inner
  case inr => cases Result.ok_injective (MBody.evalWith_lift_ok h).1
  obtain ⟨_, cut⟩ := member_prefix hpre _ _ route
  have hleg := allReplies_suffix (cut ▸ hleg)
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨⟨hdx, sx⟩, hspX, h⟩ := bind_lift_ok h
  obtain ⟨_, hViewY, h⟩ := bind_lift_ok h
  obtain ⟨⟨hdy, sy⟩, hspY, h⟩ := bind_lift_ok h
  have hslotX := view_spine_spec_sg hvw hspX
  have hslotY := view_spine_spec_sg hViewY hspY
  by_cases hsxy : sx = sy
  · subst hsxy
    rw [evalWith_dite_pos (p := (sx = sx)) rfl] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h'))
    have hxsys : xs = ys := by
      cases hxR with | neutral hsv1 _ hs1 =>
        cases hyR with | neutral hsv2 _ hs2 =>
          rw [hslotX] at hsv1; cases hsv1
          rw [hslotY] at hsv2; cases hsv2
          exact hs1.functional hs2
    subst hxsys
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => Derives.spines_refl _⟩
  case' neg =>
    rw [evalWith_dite_neg (p := (sx = sy)) hsxy] at h
    obtain ⟨ix, hix, h⟩ := bind_lift_ok h
    obtain ⟨spX, hspXIdx, h⟩ := bind_lift_ok h
    obtain ⟨axU, haxU, h⟩ := bind_lift_ok h
    obtain ⟨lenx, hlenx, h⟩ := bind_lift_ok h
    obtain ⟨iy, hiy, h⟩ := bind_lift_ok h
    obtain ⟨spY, hspYIdx, h⟩ := bind_lift_ok h
    obtain ⟨ayU, hayU, h⟩ := bind_lift_ok h
    obtain ⟨leny, hleny, h⟩ := bind_lift_ok h
    by_cases hne : (lenx != leny) = true
    · rw [evalWith_dite_pos (p := ((lenx != leny) = true)) hne] at h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h'))
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    case' neg =>
      rw [evalWith_dite_neg (p := ((lenx != leny) = true)) hne] at h
      have hlenEq : lenx = leny := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
      subst hlenEq
      revert hleg hix hspXIdx haxU hlenx hiy hspYIdx hayU

open scoped Model.ProofParts in
finish_proof probe_spines_stepP_parts := by
  obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
  obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
  obtain ⟨s2, qs2, hs2, h_after_s2⟩ := MBody.evalWith_bind_ok h
  have hv2Eq : v2 = .Neutral hdx sx :=
    Option.some.inj ((view_val_slot hvw1 hv2).symm.trans hslotX)
  rw [hv2Eq] at hs2
  dsimp only at hs2
  have hs2Spec :
      AllReplies (LegalReply cl own) qs2 ∧
      (∀ self1 ign, s2 = .inl (self1, ign) →
        ∃ G1, EnginePost W G Δ en self1 G1 ∧
          ∀ j, j < 64 → ign.val.testBit j = true →
            ∃ n us cls, hx = .const n us cls ∧
              (Evidence W G1.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) ∧
      (∀ r' self1, s2 = .inr (r', self1) →
        ∃ G1, EnginePost W G Δ en self1 G1 ∧ ∃ e, r' = .Err e ∧ FailureIn W G1 Δ self1 e) := by
    cases hdx with
    | Const n lvls cls =>
      obtain ⟨⟨rSig, self1⟩, qSig, hsig, hs2⟩ := bind_call_ok hs2
      have hqSig : AllReplies (LegalReply cl own) qSig := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsig; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hsigPost⟩ := hSig start hleg hinv (atCursor_of hsig)
      cases rSig with
      | Err eSig =>
        obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
        cases Result.ok_injective hs2'
        exact ⟨hqs2Eq ▸ hqSig, (fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G1, hp1, eSig, rfl, hsigPost⟩)⟩
      | Ok sig =>
        obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
        obtain ⟨ign, hign, hs2'⟩ := bind_eq_ok hs2'
        cases Result.ok_injective hs2'
        cases Result.ok_injective hign
        have hhxConst : ∃ us, hx = .const n us cls := by
          cases hxR with | neutral hsv hhd _ =>
            rw [hslotX] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
        refine ⟨hqs2Eq ▸ hqSig, fun _ _ hc => ?_, fun _ _ hc => by cases hc⟩
        cases hc
        refine ⟨G1, hp1, fun j hj hbit => ?_⟩
        obtain ⟨us, rfl⟩ := hhxConst
        rw [u64_or_testBit _ _ j hj, Bool.or_eq_true] at hbit
        rcases hbit with hp | ha
        · exact ⟨n, us, cls, rfl, .inl (hsigPost.1 j hj hp)⟩
        · exact ⟨n, us, cls, rfl, .inr (hsigPost.2 j hj ha)⟩
    | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
      obtain ⟨hs2', hqs2Eq⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      exact ⟨hqs2Eq ▸ hleg, fun _ _ hc => by
          cases hc
          exact ⟨G, EnginePost.refl hinv, fun j _ hbit => by rw [u64_zero_testBit] at hbit; cases hbit⟩,
        fun _ _ hc => by cases hc⟩
  obtain ⟨hqs2Leg, hs2Spec1, hs2Spec2⟩ := hs2Spec
  cases s2 with
  | inr p2 =>
    rcases p2 with ⟨r', self1⟩
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h'))
    obtain ⟨G1, hp1, e, rfl, hfe⟩ := hs2Spec2 r' self1 rfl
    exact ⟨G1, hp1, hfe⟩
  | inl p2 =>
    rcases p2 with ⟨self1, ign⟩
    obtain ⟨G1, hp1, hIgn⟩ := hs2Spec1 self1 ign rfl
    obtain ⟨s3, qs3, hs3, h_after_s3⟩ := bind_call_ok h_after_s2
    obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
    obtain ⟨xVs, hEndX, hxArgs, hforX, hxsBelow, huXVs1⟩ :=
      neutral_spine_loop_args_sg hp1 hinv hslotX hxR hxB huX hix hspXIdx haxU hlenx
    obtain ⟨yVs, hEndY, hyArgs, hforY, hysBelow, huYVs1⟩ :=
      neutral_spine_loop_args_sg hp1 hinv hslotY hyR hyB huY hiy hspYIdx hayU hleny
    have hloop := hLoop qs2 hqs2Leg hp1.inv (Nat.zero_le _) hEndX hEndY
      hxArgs hyArgs hforX hforY hxsBelow hysBelow hoJoinA huXVs1 huYVs1 hIgn (atCursor_of hs3)
    cases s3 with
    | inl p3 =>
      rcases p3 with ⟨b1, e2⟩
      obtain ⟨G2, hp2, hcont⟩ := hloop.1 b1 e2 rfl
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h'))
      refine ⟨G2, hp1.trans hp2, fun hb1 Δ' hcur hal => ?_⟩
      exact (hcont hb1).2 Δ' (fun i l hl => by rw [hcur i]; exact hl) hal .spinesNil
    | inr t =>
      obtain ⟨G2, hp2, hfalse⟩ := hloop.2 t rfl
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h'))
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases ht1 : t.1 with
      | Err _ => exact hfalse.2 _ ht1
      | Ok b => intro hb; exact absurd (hfalse.1 b ht1) (by rw [hb]; decide)


theorem probe_spines_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hConvSpines : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_spines.index) q (en, x, y)))
    (hScoped : ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.scoped_spines.index) q (en, x, y)))
    (hSig : ∀ q, AllReplies (LegalReply cl own) q →
      SignatureSpec W (fun en n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.signature.index) q (en, n)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProbeSpinesLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.probe_spines_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvSpinesSpec W (fun en x y =>
        atCursor (fun arg => (probeSpinesMember arg).evalWith cc (probeSpinesMember arg).entry) q (en, x, y)) :=
  probe_spines_stepP_parts hpre hConvSpines hScoped hSig hLoop

end Layered.Nbe.Physical.PureTrial
