import Layered.Stateful.Native.DecideFuel
import Layered.Terms.MetaInline

/-! The UTF-8 verifier builds continuation bytes from right to left,
then prepends the leading byte. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.Refinement.Terms Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {S : Utf8Sem L.E} {G : Ghost} {Δ : Layered.Nbe.Ctx}
  {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
  {o : Option InputId} {q rest : Cursor pureSignature}

private theorem scaleVal {i : U32} (hi : i.val < 4) :
    (U32.wrapping_shl 1#u32 (U32.wrapping_mul 6#u32 i)).val = 2 ^ (6 * i.val) := by
  have mul : (U32.wrapping_mul 6#u32 i).val = 6 * i.val := by
    rw [U32.wrapping_mul_val_eq, UScalar.size_def]
    change 6 * i.val % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [u32_shl_one_val (by omega), mul]

private theorem prefixVals {len i bits tag : U32} (hi : i.val < len.val) (hl : len.val ≤ 4)
    (step : (if U32.wrapping_add i 1#u32 = len then do
      let k ← lift (U32.wrapping_sub 7#u32 len)
      let j ← lift (U32.wrapping_sub 8#u32 len)
      let m ← lift (U32.wrapping_shl 1#u32 j)
      let t ← lift (U32.wrapping_sub 256#u32 m)
      Result.ok (k, t)
    else Result.ok (6#u32, 128#u32)) = .ok (bits, tag)) :
    (U32.wrapping_shl 1#u32 bits).val = (if i.val + 1 = len.val then 2 ^ (7 - len.val) else 64) ∧
    tag.val = (if i.val + 1 = len.val then 256 - 2 ^ (8 - len.val) else 128) := by
  have next := u32_add_one_val (i := i) (by omega)
  split at step
  next h =>
    simp only [lift, bind_ok] at step
    cases Result.ok_injective step
    have last : i.val + 1 = len.val := next.symm.trans (congrArg UScalar.val h)
    have k : (U32.wrapping_sub 7#u32 len).val = 7 - len.val :=
      uscalar_wrapping_sub_val _ _ (by change len.val ≤ 7; omega)
    have j : (U32.wrapping_sub 8#u32 len).val = 8 - len.val :=
      uscalar_wrapping_sub_val _ _ (by change len.val ≤ 8; omega)
    have power := u32_shl_one_val (i := U32.wrapping_sub 8#u32 len) (by omega)
    have fit : 2 ^ (8 - len.val) ≤ 256 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 8 len.val)
    rw [ite_eq_left last, ite_eq_left last, u32_shl_one_val (by omega), k]
    refine ⟨rfl, ?_⟩
    rw [← j, ← power]
    exact uscalar_wrapping_sub_val _ _ (by change _ ≤ 256; rw [power, j]; exact fit)
  next h =>
    cases Result.ok_injective step
    have tail : i.val + 1 ≠ len.val := fun e => h (UScalar.eq_of_val_eq (next.trans e))
    rw [ite_eq_right tail, ite_eq_right tail]
    exact ⟨rfl, rfl⟩

private def utf8Part {ζ : Sigs} {E : Env ζ} (s : Utf8Sem E) {k : Nat}
    (x : Expr ζ 0 k) (i : Nat) : Expr ζ 0 k :=
  if i = 0 then x else ap₂ (w s.divOp) x (s.B.P.L (2 ^ (6 * i)))

private def utf8Byte {ζ : Sigs} {E : Env ζ} (s : Utf8Sem E) {k : Nat}
    (x : Expr ζ 0 k) (len i : Nat) : Expr ζ 0 k :=
  if len = 1 then x else
    let modulus := if i + 1 = len then 2 ^ (7 - len) else 64
    let tag := if i + 1 = len then 256 - 2 ^ (8 - len) else 128
    ap₂ (w s.addOp) (ap₂ (w s.modOp) (utf8Part s x i) (s.B.P.L modulus)) (s.B.P.L tag)

def utf8BranchBytes {ζ : Sigs} {E : Env ζ} (s : Utf8Sem E) {k : Nat}
    (x : Expr ζ 0 k) (len : Nat) : Nat → List (Expr ζ 0 k)
  | 0 => []
  | i + 1 => utf8Byte s x len i :: utf8BranchBytes s x len i

private theorem utf8_branch_loop_read {v out : native.Verifier} {b : native.literals.Bytes}
    {n len add div mod xs i result : U32} {x : Expr L.ζ 0 ps.length}
    (st : VState G Δ v) (world : VWorld v drop g K L S.B.P (some S.Bl))
    (hadd : CFootprint (maskedNatFree v drop) g K add) (kadd : drop add = false)
    (addH : DenotesHead L add 0 S.addOp)
    (hdiv : CFootprint (maskedNatFree v drop) g K div) (kdiv : drop div = false)
    (divH : DenotesHead L div 0 S.divOp)
    (hmod : CFootprint (maskedNatFree v drop) g K mod) (kmod : drop mod = false)
    (modH : DenotesHead L mod 0 S.modOp)
    (ofNat : VRead L v drop g K ps Γ b.of_nat (w S.B.u8OfNat))
    (cons : VRead L v drop g K ps Γ b.cons (w S.B.consU8))
    (input : VRead L v drop g K ps Γ n x)
    (prior : VRead L v drop g K ps Γ xs (S.u8ListExpr (utf8BranchBytes S x len.val i.val)))
    (small : len.val ≤ 4) (upto : i.val ≤ len.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop v b n len add div mod xs i
           body.eval body.entry q = .ok ((result, out), rest)) :
    VState G Δ out ∧ VExt v out ∧ out.next = v.next ∧
    VRead L out drop g K ps Γ result (S.u8ListExpr (utf8BranchBytes S x len.val len.val)) := by
  induction rem : len.val - i.val using Nat.strongRecOn generalizing v i xs q with
  | ind rem ih =>
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop.eq_body] at run
  obtain ⟨_, recur, step⟩ := Body.mutual_local_run _ run
  dsimp only at step
  by_cases less : i < len
  · rw [dite_eq_left less] at step
    change i.val < len.val at less
    obtain ⟨⟨mid, value⟩, cursor, valStep, tail⟩ := MBody.evalWith_bind_ok step
    have readVal : VState G Δ mid ∧ VExt v mid ∧ mid.next = v.next ∧
        AllReplies (LegalReply pureClosures o) cursor ∧
        VRead L mid drop g K ps Γ value (utf8Byte S x len.val i.val) := by
      by_cases single : len = 1#u32
      · rw [dite_eq_left single] at valStep
        obtain ⟨same, rfl⟩ := MBody.evalWith_lift_ok valStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
        rw [utf8Byte, ite_eq_left (show len.val = 1 from congrArg UScalar.val single)]
        exact ⟨st, .refl _, rfl, legal, input⟩
      rw [dite_eq_right single] at valStep
      obtain ⟨⟨v1, part⟩, q1, shift, valStep⟩ := MBody.evalWith_bind_ok valStep
      have readPart : VState G Δ v1 ∧ VExt v v1 ∧ v1.next = v.next ∧
          AllReplies (LegalReply pureClosures o) q1 ∧
          VRead L v1 drop g K ps Γ part (utf8Part S x i.val) := by
        by_cases first : i = 0#u32
        · rw [dite_eq_left first] at shift
          obtain ⟨same, rfl⟩ := MBody.evalWith_lift_ok shift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
          rw [utf8Part, ite_eq_left (show i.val = 0 from congrArg UScalar.val first)]
          exact ⟨st, .refl _, rfl, legal, input⟩
        rw [dite_eq_right first] at shift
        obtain ⟨_, mul, shift⟩ := mbody_bind_lift_ok shift
        cases Result.ok_injective mul
        obtain ⟨_, power, shift⟩ := mbody_bind_lift_ok shift
        cases Result.ok_injective power
        obtain ⟨⟨_, vA⟩, _, lit, lA, shift⟩ := mbody_bind_legal legal shift
        obtain ⟨stA, eA, nA, rA⟩ := v_litP (Γ := Γ) st world ⟨input.1, input.2.1⟩ legal lit
        rw [scaleVal (by omega)] at rA
        obtain ⟨⟨_, _⟩, _, divide, lB, shift⟩ := mbody_bind_legal lA shift
        obtain ⟨same, rfl⟩ := MBody.evalWith_lift_ok shift
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
        obtain ⟨stB, eB, nB, rB⟩ := v_app2P stA (cfootprint_of_vext hdiv eA) kdiv divH
          (input.mono eA) rA lA divide
        rw [utf8Part, ite_eq_right (show i.val ≠ 0 from fun eq => first (UScalar.eq_of_val_eq eq))]
        exact ⟨stB, eA.trans eB, nB.trans nA, lB, rB⟩
      obtain ⟨st1, e1, n1, l1, r1⟩ := readPart
      obtain ⟨_, plus, valStep⟩ := mbody_bind_lift_ok valStep
      cases Result.ok_injective plus
      obtain ⟨⟨bits, tag⟩, mask, valStep⟩ := mbody_bind_lift_ok valStep
      obtain ⟨modulus, tagVal⟩ := prefixVals less small mask
      obtain ⟨_, power, valStep⟩ := mbody_bind_lift_ok valStep
      cases Result.ok_injective power
      obtain ⟨⟨_, _⟩, _, lit, l2, valStep⟩ := mbody_bind_legal l1 valStep
      obtain ⟨st2, e2, n2, r2⟩ := v_litP (Γ := Γ) st1 (st.vworld_mono world e1)
        ⟨r1.1, r1.2.1⟩ l1 lit
      rw [modulus] at r2
      obtain ⟨⟨_, _⟩, _, modulo, l3, valStep⟩ := mbody_bind_legal l2 valStep
      obtain ⟨st3, e3, n3, r3⟩ := v_app2P st2 (cfootprint_of_vext hmod (e1.trans e2)) kmod modH
        (r1.mono e2) r2 l2 modulo
      obtain ⟨⟨_, _⟩, _, lit, l4, valStep⟩ := mbody_bind_legal l3 valStep
      have x3 := (e1.trans e2).trans e3
      obtain ⟨st4, e4, n4, r4⟩ := v_litP (Γ := Γ) st3 (st.vworld_mono world x3)
        ⟨r3.1, r3.2.1⟩ l3 lit
      rw [tagVal] at r4
      obtain ⟨⟨_, _⟩, _, plus, l5, valStep⟩ := mbody_bind_legal l4 valStep
      obtain ⟨same, rfl⟩ := MBody.evalWith_lift_ok valStep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
      obtain ⟨st5, e5, n5, r5⟩ := v_app2P st4 (cfootprint_of_vext hadd (x3.trans e4)) kadd addH
        (r3.mono e4) r4 l4 plus
      rw [utf8Byte, ite_eq_right (show len.val ≠ 1 from fun eq => single (UScalar.eq_of_val_eq eq))]
      exact ⟨st5, (x3.trans e4).trans e5, by rw [n5, n4, n3, n2, n1], l5, r5⟩
    obtain ⟨st5, e5, n5, l5, r5⟩ := readVal
    obtain ⟨_, sl, tail⟩ := mbody_bind_lift_ok tail
    cases Result.ok_injective sl
    obtain ⟨⟨byte, v6⟩, _, ofNatCall, l6, tail⟩ := mbody_bind_legal l5 tail
    obtain ⟨st6, e6, n6, r6⟩ := v_appP (args := Array.to_slice (Array.make 1#usize ([value]) rfl))
      (argsE := [utf8Byte S x len.val i.val]) st5 (ofNat.mono e5)
      (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons r5 .nil) l5 ofNatCall
    obtain ⟨_, sl, tail⟩ := mbody_bind_lift_ok tail
    cases Result.ok_injective sl
    obtain ⟨⟨xs', v7⟩, _, consCall, l7, tail⟩ := mbody_bind_legal l6 tail
    have x6 := e5.trans e6
    obtain ⟨st7, e7, n7, r7⟩ := v_appP (args := Array.to_slice (Array.make 2#usize ([byte, xs]) rfl))
      (argsE := [.app (w S.B.u8OfNat) (utf8Byte S x len.val i.val),
        S.u8ListExpr (utf8BranchBytes S x len.val i.val)]) st6 (cons.mono x6)
      (by simpa [Array.make, Array.to_slice] using! List.Forall₂.cons r6 (.cons (prior.mono x6) .nil))
      l6 consCall
    obtain ⟨_, inc, tail⟩ := mbody_bind_lift_ok tail
    cases Result.ok_injective inc
    have recCall := recur () _ _ _ _ (MBody.evalWith_call_ok tail)
    rw [← Twin.Body.Kernel.native.literals.Verifier.utf8_branch_loop.eq_body] at recCall
    have incVal := u32_add_one_val (i := i) (by omega)
    have x7 := x6.trans e7
    have hr : VRead L v7 drop g K ps Γ xs'
        (S.u8ListExpr (utf8BranchBytes S x len.val (U32.wrapping_add i 1#u32).val)) := by
      rw [incVal, utf8BranchBytes, Utf8Sem.u8ListExpr]
      exact r7
    obtain ⟨st8, e8, n8, r8⟩ := ih (len.val - (U32.wrapping_add i 1#u32).val) (by omega)
      st7 (st.vworld_mono world x7) (cfootprint_of_vext hadd x7)
      (cfootprint_of_vext hdiv x7) (cfootprint_of_vext hmod x7)
      (ofNat.mono x7) (cons.mono x7) (input.mono x7) hr (by omega) l7 recCall rfl
    exact ⟨st8, x7.trans e8, by rw [n8, n7, n6, n5], r8⟩
  · rw [dite_eq_right less] at step
    obtain ⟨same, _⟩ := MBody.evalWith_lift_ok step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    change ¬i.val < len.val at less
    rw [show i.val = len.val by omega] at prior
    exact ⟨st, .refl _, rfl, prior⟩

/-- Starting with the empty list, the verifier uses each of the three named
arithmetic operations in its array position and prepends exactly len bytes. -/
theorem v_utf8_branchP {v out : native.Verifier} {b : native.literals.Bytes}
    {n len add div mod result : U32} {x : Expr L.ζ 0 ps.length}
    (st : VState G Δ v) (world : VWorld v drop g K L S.B.P (some S.Bl))
    (hadd : CFootprint (maskedNatFree v drop) g K add) (kadd : drop add = false)
    (addH : DenotesHead L add 0 S.addOp)
    (hdiv : CFootprint (maskedNatFree v drop) g K div) (kdiv : drop div = false)
    (divH : DenotesHead L div 0 S.divOp)
    (hmod : CFootprint (maskedNatFree v drop) g K mod) (kmod : drop mod = false)
    (modH : DenotesHead L mod 0 S.modOp)
    (ofNat : VRead L v drop g K ps Γ b.of_nat (w S.B.u8OfNat))
    (cons : VRead L v drop g K ps Γ b.cons (w S.B.consU8))
    (input : VRead L v drop g K ps Γ n x)
    (nil : VRead L v drop g K ps Γ b.nil (w S.B.nilU8))
    (small : len.val ≤ 4) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.utf8_branch v b n len
             (Array.make 3#usize ([add, div, mod]) rfl)
           body.eval body.entry q = .ok ((result, out), rest)) :
    VState G Δ out ∧ VExt v out ∧ out.next = v.next ∧
    VRead L out drop g K ps Γ result (S.u8ListExpr (utf8BranchBytes S x len.val len.val)) := by
  dsimp only at run
  rw [Twin.Body.Kernel.native.literals.Verifier.utf8_branch.eq_body] at run
  obtain ⟨_, addEq, run⟩ := body_bind_lift_ok run
  obtain ⟨_, divEq, run⟩ := body_bind_lift_ok run
  obtain ⟨_, modEq, run⟩ := body_bind_lift_ok run
  change Result.ok add = _ at addEq
  change Result.ok div = _ at divEq
  change Result.ok mod = _ at modEq
  cases Result.ok_injective addEq
  cases Result.ok_injective divEq
  cases Result.ok_injective modEq
  exact utf8_branch_loop_read (S := S) (i := 0#u32) (len := len) st world
    hadd kadd addH hdiv kdiv divH hmod kmod modH ofNat cons input nil small (Nat.zero_le _) legal run

end Layered.Stateful.Native
