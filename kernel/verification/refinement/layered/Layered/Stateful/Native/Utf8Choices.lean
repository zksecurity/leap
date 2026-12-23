import Layered.Stateful.Native.Utf8Branch

/-! The three character bounds select progressively shorter UTF-8 branches. -/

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

private def chooseByteCount {ζ : Sigs} {E : Env ζ} (s : Utf8Sem E) {k : Nat}
    (x acc : Expr ζ 0 k) (test : U32 × U32) : Expr ζ 0 k :=
  let limit := s.B.P.L test.2.val
  s.iteApp (s.leApp x limit) (s.decLeApp x limit)
    (s.u8ListExpr (utf8BranchBytes s x test.1.val test.1.val)) acc

private theorem utf8ChoicesLoop {v out : native.Verifier} {b : native.literals.Bytes}
    {n add div mod le dec ite rhs result : U32} {x : Expr L.ζ 0 ps.length}
    {iteH : Expr L.ζ 0 0}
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
    (list : VRead L v drop g K ps Γ b.list S.B.U8L)
    (hle : CFootprint (maskedNatFree v drop) g K le) (kle : drop le = false)
    (leH : DenotesHead L le 0 S.natLe)
    (hdec : CFootprint (maskedNatFree v drop) g K dec) (kdec : drop dec = false)
    (decH : DenotesHead L dec 0 S.natDecLe)
    (iteR : VRead L v drop g K ps Γ ite (w iteH))
    (iteEq : S.iteU8L = .app iteH S.B.listU8)
    {tests : List (U32 × U32)} {acc : Expr L.ζ 0 ps.length}
    (short : ∀ t ∈ tests, t.1.val ≤ 4)
    (right : VRead L v drop g K ps Γ rhs acc)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0
             ⟨tests⟩ v b (Array.make 3#usize ([add, div, mod]) rfl) n le dec ite rhs
           body.eval body.entry q = .ok ((out, result), rest)) :
    VState G Δ out ∧ VExt v out ∧ out.next = v.next ∧
    VRead L out drop g K ps Γ result (tests.foldl (chooseByteCount S x) acc) := by
  induction tests generalizing v rhs acc q with
  | nil =>
    dsimp only at run
    rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0.eq_body] at run
    obtain ⟨_, _, step⟩ := Body.mutual_local_run _ run
    obtain ⟨_, next, step⟩ := mbody_bind_lift_ok step
    change Result.ok (none, (⟨[]⟩ : core.array.iter.IntoIter (U32 × U32) 3#usize)) = _ at next
    cases Result.ok_injective next
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    exact ⟨st, .refl _, rfl, right⟩
  | cons test tail ih =>
    obtain ⟨len, bound⟩ := test
    dsimp only at run
    rw [Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0.eq_body] at run
    obtain ⟨_, recur, step⟩ := Body.mutual_local_run _ run
    obtain ⟨_, next, step⟩ := mbody_bind_lift_ok step
    change Result.ok (some (len, bound), (⟨tail⟩ : core.array.iter.IntoIter (U32 × U32) 3#usize)) = _ at next
    cases Result.ok_injective next
    obtain ⟨⟨limit, v1⟩, _, lit, l1, step⟩ := mbody_bind_legal legal step
    obtain ⟨st1, e1, n1, r1⟩ := v_litP (Γ := Γ) st world ⟨input.1, input.2.1⟩ legal lit
    obtain ⟨⟨cond, v2⟩, _, leCall, l2, step⟩ := mbody_bind_legal l1 step
    obtain ⟨st2, e2, n2, r2⟩ := v_app2P st1 (cfootprint_of_vext hle e1) kle leH (input.mono e1) r1 l1 leCall
    have x2 := e1.trans e2
    obtain ⟨⟨decision, v3⟩, _, decCall, l3, step⟩ := mbody_bind_legal l2 step
    obtain ⟨st3, e3, n3, r3⟩ := v_app2P st2 (cfootprint_of_vext hdec x2) kdec decH
      (input.mono x2) (r1.mono e2) l2 decCall
    have x3 := x2.trans e3
    obtain ⟨⟨branch, v4⟩, _, branchCall, l4, step⟩ := mbody_bind_legal l3 step
    obtain ⟨st4, e4, n4, r4⟩ := v_utf8_branchP (S := S) (len := len) st3 (st.vworld_mono world x3)
      (cfootprint_of_vext hadd x3) kadd addH (cfootprint_of_vext hdiv x3) kdiv divH
      (cfootprint_of_vext hmod x3) kmod modH (ofNat.mono x3) (cons.mono x3)
      (input.mono x3) (nil.mono x3) (short _ (List.Mem.head _)) l3 branchCall
    have x4 := x3.trans e4
    obtain ⟨_, sl, step⟩ := mbody_bind_lift_ok step
    cases Result.ok_injective sl
    obtain ⟨⟨val, v5⟩, _, app, l5, step⟩ := mbody_bind_legal l4 step
    obtain ⟨st5, e5, n5, r5⟩ := v_appP
      (args := Array.to_slice (Array.make 5#usize ([b.list, cond, decision, branch, rhs]) rfl))
      (argsE := [S.B.U8L, S.leApp x (S.B.P.L bound.val), S.decLeApp x (S.B.P.L bound.val),
        S.u8ListExpr (utf8BranchBytes S x len.val len.val), acc]) st4 (iteR.mono x4)
      (by
        simpa [Array.make, Array.to_slice] using! (List.Forall₂.cons (list.mono x4)
          (.cons (r2.mono (e3.trans e4)) (.cons (r3.mono e4) (.cons r4 (.cons (right.mono x4) .nil))))))
      l4 app
    have x5 := x4.trans e5
    have chosen : VRead L v5 drop g K ps Γ val (chooseByteCount S x acc (len, bound)) := by
      rw [chooseByteCount, Utf8Sem.iteApp, iteEq, Model.Native.w, Expr.wkClosed_app]
      exact r5
    have recCall := recur () _ _ _ _ (MBody.evalWith_call_ok step)
    rw [← Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0.eq_body] at recCall
    obtain ⟨st6, e6, n6, r6⟩ := ih st5 (st.vworld_mono world x5)
      (cfootprint_of_vext hadd x5) (cfootprint_of_vext hdiv x5) (cfootprint_of_vext hmod x5)
      (ofNat.mono x5) (cons.mono x5) (input.mono x5) (nil.mono x5) (list.mono x5)
      (cfootprint_of_vext hle x5) (cfootprint_of_vext hdec x5) (iteR.mono x5)
      (fun z hz => short z (List.Mem.tail _ hz)) chosen l5 recCall
    exact ⟨st6, x5.trans e6, by rw [n6, n5, n4, n3, n2, n1], r6⟩

theorem v_utf8_choicesP {v out : native.Verifier} {b : native.literals.Bytes}
    {n add div mod le dec ite rhs result : U32} {x : Expr L.ζ 0 ps.length}
    {iteH : Expr L.ζ 0 0}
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
    (list : VRead L v drop g K ps Γ b.list S.B.U8L)
    (hle : CFootprint (maskedNatFree v drop) g K le) (kle : drop le = false)
    (leH : DenotesHead L le 0 S.natLe)
    (hdec : CFootprint (maskedNatFree v drop) g K dec) (kdec : drop dec = false)
    (decH : DenotesHead L dec 0 S.natDecLe)
    (iteR : VRead L v drop g K ps Γ ite (w iteH))
    (iteEq : S.iteU8L = .app iteH S.B.listU8)
    (right : VRead L v drop g K ps Γ rhs (S.u8ListExpr (utf8BranchBytes S x 4 4)))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.char_schemas_loop0_loop0
             ⟨[(3#u32, 65535#u32), (2#u32, 2047#u32), (1#u32, 127#u32)]⟩ v b
             (Array.make 3#usize ([add, div, mod]) rfl) n le dec ite rhs
           body.eval body.entry q = .ok ((out, result), rest)) :
    VState G Δ out ∧ VExt v out ∧ out.next = v.next ∧
    VRead L out drop g K ps Γ result (S.utf8IteRhs x) := by
  have short : ∀ t ∈ ([(3#u32, 65535#u32), (2#u32, 2047#u32), (1#u32, 127#u32)] : List (U32 × U32)),
      t.1.val ≤ 4 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  exact utf8ChoicesLoop (S := S) st world hadd kadd addH hdiv kdiv divH hmod kmod modH
    ofNat cons input nil list hle kle leH hdec kdec decH iteR iteEq short right legal run

end Layered.Stateful.Native
