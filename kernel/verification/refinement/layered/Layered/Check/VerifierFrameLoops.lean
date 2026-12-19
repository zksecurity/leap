import Layered.Check.VerifierFrameMethods

/-! Frames of the verifier's loops, by induction on their fixed points. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check.VF

/-- The slice of a packed store's extra pairs, as the verifier loops take it. Naming it once keeps the
loop statements, which repeat it for every captured store, cheap to elaborate. -/
abbrev ExtraSlice : Type := Slice (Array Std.U32 2#usize)

private abbrev BitsFunctionLoopContract (rows : U32 → Option env.Decl) (Δ : Ctx)
    (run : type_of% native.Verifier.bits_function_schemas_loop) : Prop :=
    ∀ (self : native.Verifier) (b : native.Bits) (function : Std.U32) (values : Array Bool 4#usize) (f : native.Fix) (nat : Std.U32) (val : Std.U32) (boolean : Std.U32) (val1 : Std.U32) (pg : Std.U32) (g_ : Std.U32) (pu : Std.U32) (u : Std.U32) (pv : Std.U32) (v : Std.U32) (e : Std.U32) (pa : Std.U32) (a : Std.U32) (pc : Std.U32) (cc : Std.U32) (p : Std.U32) (d : Std.U32) (e1 : Std.U32) (py : Std.U32) (y : Std.U32) (pz : Std.U32) (z : Std.U32) (p1 : Std.U32) (d1 : Std.U32) (lhs : Std.U32) (rhs : Std.U32) (i : Std.Usize) (a1 : Array (Std.U32 × Std.U32) 0#usize) (s : Slice scope_backend.PackedNode) (s_x : ExtraSlice) (s_m : Slice env.DeclMeta) (e2 : env.Environment) (c : synthetic.Context) (s2 : Slice scope_backend.PackedNode) (s2_x : ExtraSlice) (s2_m : Slice env.DeclMeta) (e3 : env.Environment) (c1 : synthetic.Context) (s4 : Slice scope_backend.PackedNode) (s4_x : ExtraSlice) (s4_m : Slice env.DeclMeta) (e4 : env.Environment) (c2 : synthetic.Context) (s6 : Slice scope_backend.PackedNode) (s6_x : ExtraSlice) (s6_m : Slice env.DeclMeta) (e5 : env.Environment) (c3 : synthetic.Context) (s8 : Slice scope_backend.PackedNode) (s8_x : ExtraSlice) (s8_m : Slice env.DeclMeta) (e6 : env.Environment) (c4 : synthetic.Context) (s10 : Slice scope_backend.PackedNode) (s10_x : ExtraSlice) (s10_m : Slice env.DeclMeta) (e7 : env.Environment) (c5 : synthetic.Context) (s12 : Slice scope_backend.PackedNode) (s12_x : ExtraSlice) (s12_m : Slice env.DeclMeta) (e8 : env.Environment) (c6 : synthetic.Context) (s14 : Slice scope_backend.PackedNode) (s14_x : ExtraSlice) (s14_m : Slice env.DeclMeta) (e9 : env.Environment) (c7 : synthetic.Context) (s16 : Slice scope_backend.PackedNode) (s16_x : ExtraSlice) (s16_m : Slice env.DeclMeta) (e10 : env.Environment) (c8 : synthetic.Context) (s18 : Slice scope_backend.PackedNode) (s18_x : ExtraSlice) (s18_m : Slice env.DeclMeta) (e11 : env.Environment) (c9 : synthetic.Context) (s20 : Slice scope_backend.PackedNode) (s20_x : ExtraSlice) (s20_m : Slice env.DeclMeta) (e12 : env.Environment) (c10 : synthetic.Context) (s22 : Slice scope_backend.PackedNode) (s22_x : ExtraSlice) (s22_m : Slice env.DeclMeta) (e13 : env.Environment) (c11 : synthetic.Context) (s24 : Slice scope_backend.PackedNode) (s24_x : ExtraSlice) (s24_m : Slice env.DeclMeta) (e14 : env.Environment) (c12 : synthetic.Context) (s26 : Slice scope_backend.PackedNode) (s26_x : ExtraSlice) (s26_m : Slice env.DeclMeta) (e15 : env.Environment) (c13 : synthetic.Context) (s28 : Slice scope_backend.PackedNode) (s28_x : ExtraSlice) (s28_m : Slice env.DeclMeta) (e16 : env.Environment) (c14 : synthetic.Context) (s30 : Slice scope_backend.PackedNode) (s30_x : ExtraSlice) (s30_m : Slice env.DeclMeta) (e17 : env.Environment) (c15 : synthetic.Context) (s32 : Slice scope_backend.PackedNode) (s32_x : ExtraSlice) (s32_m : Slice env.DeclMeta) (e18 : env.Environment) (c16 : synthetic.Context) (s34 : Slice scope_backend.PackedNode) (s34_x : ExtraSlice) (s34_m : Slice env.DeclMeta) (e19 : env.Environment) (c17 : synthetic.Context) (s36 : Slice scope_backend.PackedNode) (s36_x : ExtraSlice) (s36_m : Slice env.DeclMeta) (e20 : env.Environment) (c18 : synthetic.Context) (s38 : Slice scope_backend.PackedNode) (s38_x : ExtraSlice) (s38_m : Slice env.DeclMeta) (e21 : env.Environment) (c19 : synthetic.Context) (s40 : Slice scope_backend.PackedNode) (s40_x : ExtraSlice) (s40_m : Slice env.DeclMeta) (e22 : env.Environment) (c20 : synthetic.Context) (s42 : Slice scope_backend.PackedNode) (s42_x : ExtraSlice) (s42_m : Slice env.DeclMeta) (e23 : env.Environment) (c21 : synthetic.Context) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      run self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 = Result.ok res → VS rows Δ self → Live self function → Live self boolean →
      LoopPost rows Δ self res

open Lean Elab Tactic Meta in
/-- Use one pointwise admissibility rule per loop input. -/
local elab "bits_loop_admissible" : tactic => withMainContext do
  let goal ← getMainGoal
  let_expr Lean.Order.admissible _ _ motive := ← goal.getType
    | throwError "expected admissibility"
  lambdaTelescope motive fun functions body => do
    let #[run] := functions | throwError "expected a loop motive"
    forallTelescope body fun inputs tail => do
      let callIndex := inputs.size - 4
      let result := inputs[callIndex - 1]!
      let args := inputs.extract 0 (callIndex - 1)
      let some (_, lhs, rhs) := (← inferType inputs[callIndex]!).eq?
        | throwError "expected the loop run equation"
      unless lhs.getAppFn == run && lhs.getAppArgs == args && rhs.isAppOf ``Result.ok do
        throwError "expected a loop run at the quantified inputs"
      let post ← mkForallFVars (inputs.extract (callIndex + 1) inputs.size) tail
      let proof ← mkAppM ``admissible_eq_ok #[post, result]
      let_expr Lean.Order.admissible resultType order predicate := ← inferType proof
        | throwError "expected admissibility of a loop result"
      let predicate ← withLocalDeclD `value resultType fun value =>
        mkLambdaFVars #[value, result] (predicate.beta #[value])
      let mut proof ← mkAppOptM ``Lean.Order.admissible_pi
        #[some resultType, some order, some (← inferType result), some predicate,
          some (← mkLambdaFVars #[result] proof)]
      let mut predicate ← withLocalDeclD `value resultType fun value => do
        let body ← mkForallFVars #[result] (predicate.beta #[value, result])
        mkLambdaFVars #[value] body
      let mut functionType := resultType
      let mut instanceTerm := order
      let levels := [.succ .zero, .succ .zero]
      for arg in args.reverse do
        let inputType ← inferType arg
        let family ← mkLambdaFVars #[arg] functionType
        let instances ← mkLambdaFVars #[arg] instanceTerm
        proof := mkAppN (mkConst ``Lean.Order.admissible_pi_apply levels)
          #[inputType, family, instances, ← mkLambdaFVars #[arg] predicate,
            ← mkLambdaFVars #[arg] proof]
        functionType ← mkForallFVars #[arg] functionType
        instanceTerm := mkAppN (mkConst ``Lean.Order.instCCPOPi levels) #[inputType, family, instances]
        predicate ← withLocalDeclD `f functionType fun fn => do
          let body ← mkForallFVars #[arg] (predicate.beta #[mkApp fn arg])
          mkLambdaFVars #[fn] body
      goal.assign proof
      replaceMainGoal []

private theorem bits_function_schemas_loop_ind {rows Δ} (hF : HoldsRefusalFrame rows) :
    BitsFunctionLoopContract rows Δ native.Verifier.bits_function_schemas_loop := by
  refine native.Verifier.bits_function_schemas_loop.fixpoint_induct
    (BitsFunctionLoopContract rows Δ) ?_ ?_
  · unfold BitsFunctionLoopContract
    bits_loop_admissible
  intro rec ih self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 res h hv h_function h_boolean
  unfold BitsFunctionLoopContract at ih
  beta_reduce at h
  by_cases hi : i < 4#usize
  case neg =>
    rw [ite_eq_right hi] at h
    cases Result.ok_injective h
    exact ⟨fun _ hp => (by cases hp), fun _ hw => by cases hw; exact ⟨Step.refl hv, hv⟩⟩
  rw [ite_eq_left hi] at h
  obtain ⟨⟨o, self1⟩, hbl1, h⟩ := bind_eq_ok h
  obtain ⟨g1, hv1, ho⟩ := VF.bool_lit hv hbl1
  obtain ⟨s66, hs66, hcont⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective hs66
    cases Result.ok_injective hcont
    exact ⟨fun _ hp => by cases hp; exact ⟨g1, fun h => by cases h⟩, fun _ hw => (by cases hw)⟩
  | some val2 =>
    have hval2 := ho val2 rfl
    obtain ⟨i1, -, hs66⟩ := bind_eq_ok hs66
    obtain ⟨⟨o1, self2⟩, hbl2, hs66⟩ := bind_eq_ok hs66
    obtain ⟨g2, hv2, ho1⟩ := VF.bool_lit hv1 hbl2
    have g12 := g1.trans g2
    cases o1 with
    | none =>
      cases Result.ok_injective hs66
      cases Result.ok_injective hcont
      exact ⟨fun _ hp => by cases hp; exact ⟨g12, fun h => by cases h⟩, fun _ hw => (by cases hw)⟩
    | some val3 =>
      have hval3 := ho1 val3 rfl
      obtain ⟨b1, -, hs66⟩ := bind_eq_ok hs66
      obtain ⟨⟨o2, self3⟩, hbl3, hs66⟩ := bind_eq_ok hs66
      obtain ⟨g3, hv3, ho2⟩ := VF.bool_lit hv2 hbl3
      have g13 := g12.trans g3
      cases o2 with
      | none =>
        cases Result.ok_injective hs66
        cases Result.ok_injective hcont
        exact ⟨fun _ hp => by cases hp; exact ⟨g13, fun h => by cases h⟩, fun _ hw => (by cases hw)⟩
      | some val4 =>
        have hval4 := ho2 val4 rfl
        obtain ⟨s67, hs67, hs66⟩ := bind_eq_ok hs66
        simp only [lift] at hs67
        cases Result.ok_injective hs67
        obtain ⟨⟨lhs1, self4⟩, happ, hs66⟩ := bind_eq_ok hs66
        obtain ⟨g4, hv4, hlhs1⟩ := VF.app hv3 happ (h_function.lift g13) (by
          intro x hx
          simp only [Array.to_slice, Slice.from_val, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hval2.lift (g2.trans g3)
          · exact hval3.lift g3)
        have g14 := g13.trans g4
        obtain ⟨s68, hs68, hs66⟩ := bind_eq_ok hs66
        simp only [lift] at hs68
        cases Result.ok_injective hs68
        obtain ⟨⟨o3, self5⟩, hholds, hs66⟩ := bind_eq_ok hs66
        obtain ⟨g5, hv5⟩ := VF.holds hv4 hholds hF (h_boolean.lift g14) hlhs1 (hval4.lift g4) (by
          intro x hx
          simp only [Array.to_slice, Slice.from_val, Std.Array.empty] at hx
          cases hx)
        have g15 := g14.trans g5
        cases o3 with
        | none =>
          cases Result.ok_injective hs66
          cases Result.ok_injective hcont
          exact ⟨fun _ hp => by cases hp; exact ⟨g15, fun h => by cases h⟩, fun _ hw => (by cases hw)⟩
        | some u3 =>
          cases u3
          obtain ⟨i2, -, hs66⟩ := bind_eq_ok hs66
          cases Result.ok_injective hs66
          exact (ih self5 b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i2 a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 res hcont (hv5 rfl) (h_function.lift g15) (h_boolean.lift g15)).pre g15

theorem bits_function_schemas_loop {rows Δ} {self : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {f : native.Fix} {nat : Std.U32} {val : Std.U32} {boolean : Std.U32} {val1 : Std.U32} {pg : Std.U32} {g_ : Std.U32} {pu : Std.U32} {u : Std.U32} {pv : Std.U32} {v : Std.U32} {e : Std.U32} {pa : Std.U32} {a : Std.U32} {pc : Std.U32} {cc : Std.U32} {p : Std.U32} {d : Std.U32} {e1 : Std.U32} {py : Std.U32} {y : Std.U32} {pz : Std.U32} {z : Std.U32} {p1 : Std.U32} {d1 : Std.U32} {lhs : Std.U32} {rhs : Std.U32} {i : Std.Usize} {a1 : Array (Std.U32 × Std.U32) 0#usize} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e2 : env.Environment} {c : synthetic.Context} {s2 : Slice scope_backend.PackedNode} {s2_x : ExtraSlice} {s2_m : Slice env.DeclMeta} {e3 : env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode} {s4_x : ExtraSlice} {s4_m : Slice env.DeclMeta} {e4 : env.Environment} {c2 : synthetic.Context} {s6 : Slice scope_backend.PackedNode} {s6_x : ExtraSlice} {s6_m : Slice env.DeclMeta} {e5 : env.Environment} {c3 : synthetic.Context} {s8 : Slice scope_backend.PackedNode} {s8_x : ExtraSlice} {s8_m : Slice env.DeclMeta} {e6 : env.Environment} {c4 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s10_x : ExtraSlice} {s10_m : Slice env.DeclMeta} {e7 : env.Environment} {c5 : synthetic.Context} {s12 : Slice scope_backend.PackedNode} {s12_x : ExtraSlice} {s12_m : Slice env.DeclMeta} {e8 : env.Environment} {c6 : synthetic.Context} {s14 : Slice scope_backend.PackedNode} {s14_x : ExtraSlice} {s14_m : Slice env.DeclMeta} {e9 : env.Environment} {c7 : synthetic.Context} {s16 : Slice scope_backend.PackedNode} {s16_x : ExtraSlice} {s16_m : Slice env.DeclMeta} {e10 : env.Environment} {c8 : synthetic.Context} {s18 : Slice scope_backend.PackedNode} {s18_x : ExtraSlice} {s18_m : Slice env.DeclMeta} {e11 : env.Environment} {c9 : synthetic.Context} {s20 : Slice scope_backend.PackedNode} {s20_x : ExtraSlice} {s20_m : Slice env.DeclMeta} {e12 : env.Environment} {c10 : synthetic.Context} {s22 : Slice scope_backend.PackedNode} {s22_x : ExtraSlice} {s22_m : Slice env.DeclMeta} {e13 : env.Environment} {c11 : synthetic.Context} {s24 : Slice scope_backend.PackedNode} {s24_x : ExtraSlice} {s24_m : Slice env.DeclMeta} {e14 : env.Environment} {c12 : synthetic.Context} {s26 : Slice scope_backend.PackedNode} {s26_x : ExtraSlice} {s26_m : Slice env.DeclMeta} {e15 : env.Environment} {c13 : synthetic.Context} {s28 : Slice scope_backend.PackedNode} {s28_x : ExtraSlice} {s28_m : Slice env.DeclMeta} {e16 : env.Environment} {c14 : synthetic.Context} {s30 : Slice scope_backend.PackedNode} {s30_x : ExtraSlice} {s30_m : Slice env.DeclMeta} {e17 : env.Environment} {c15 : synthetic.Context} {s32 : Slice scope_backend.PackedNode} {s32_x : ExtraSlice} {s32_m : Slice env.DeclMeta} {e18 : env.Environment} {c16 : synthetic.Context} {s34 : Slice scope_backend.PackedNode} {s34_x : ExtraSlice} {s34_m : Slice env.DeclMeta} {e19 : env.Environment} {c17 : synthetic.Context} {s36 : Slice scope_backend.PackedNode} {s36_x : ExtraSlice} {s36_m : Slice env.DeclMeta} {e20 : env.Environment} {c18 : synthetic.Context} {s38 : Slice scope_backend.PackedNode} {s38_x : ExtraSlice} {s38_m : Slice env.DeclMeta} {e21 : env.Environment} {c19 : synthetic.Context} {s40 : Slice scope_backend.PackedNode} {s40_x : ExtraSlice} {s40_m : Slice env.DeclMeta} {e22 : env.Environment} {c20 : synthetic.Context} {s42 : Slice scope_backend.PackedNode} {s42_x : ExtraSlice} {s42_m : Slice env.DeclMeta} {e23 : env.Environment} {c21 : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_function : Live self function := by vlive) (h_boolean : Live self boolean := by vlive) :
    LoopPost rows Δ self res := by
  exact bits_function_schemas_loop_ind hF self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 res call hv h_function h_boolean

theorem decides_bool_loop0_loop0_ind {rows Δ} {b : Std.U32} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (i : Std.I32) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.decides_bool_loop0_loop0 self b i = Result.ok res → VS rows Δ self → Live self b →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.decides_bool_loop0_loop0
  intro rec ih self i res h hv h_b
  have g0 := Step.refl hv
  dsimp only at h
  vrun

theorem decides_bool_loop0_loop0 {rows Δ} {self : native.Verifier} {b : Std.U32} {i : Std.I32} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.decides_bool_loop0_loop0 self b i = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_b : Live self b := by vlive) :
    LoopPost rows Δ self res :=
  decides_bool_loop0_loop0_ind hF self i res call hv h_b

theorem decides_bool_loop0_ind {rows Δ} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (l : native.Logic) (eq : Std.U32) (dec_eq_bool : Std.U32) (prop : Std.U32) (b : Std.U32) (b1 : Std.U32) (i : Std.I32) (s : Slice scope_backend.PackedNode) (s_x : ExtraSlice) (s_m : Slice env.DeclMeta) (e : env.Environment) (c : synthetic.Context) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c = Result.ok res → VS rows Δ self → Live self prop → Live self b1 →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.decides_bool_loop0
  intro rec ih self l eq dec_eq_bool prop b b1 i s s_x s_m e c res h hv h_prop h_b1
  have g0 := Step.refl hv
  dsimp only at h
  vrun

theorem decides_bool_loop0 {rows Δ} {self : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {prop : Std.U32} {b : Std.U32} {b1 : Std.U32} {i : Std.I32} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e : env.Environment} {c : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_prop : Live self prop := by vlive) (h_b1 : Live self b1 := by vlive) :
    LoopPost rows Δ self res := by
  exact decides_bool_loop0_ind hF self l eq dec_eq_bool prop b b1 i s s_x s_m e c res call hv h_prop h_b1

theorem dite_schemas_loop_ind {rows Δ} {l : native.Logic} {nat : Std.U32} {prop : Std.U32} (hF : HoldsRefusalFrame rows) :
    ∀ (self : native.Verifier) (i : Std.I32) (res : _root_.Sum (Option Unit × native.Verifier) native.Verifier),
      native.Verifier.dite_schemas_loop self l nat prop i = Result.ok res → VS rows Δ self → Live self nat → Live self prop →
      LoopPost rows Δ self res := by
  partial_induct native.Verifier.dite_schemas_loop
  intro rec ih self i res h hv h_nat h_prop
  have g0 := Step.refl hv
  dsimp only at h
  vrun

theorem dite_schemas_loop {rows Δ} {self : native.Verifier} {l : native.Logic} {nat : Std.U32} {prop : Std.U32} {i : Std.I32} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    (hv : VS rows Δ self) (call : native.Verifier.dite_schemas_loop self l nat prop i = Result.ok res)
    (hF : HoldsRefusalFrame rows := by assumption) (h_nat : Live self nat := by vlive) (h_prop : Live self prop := by vlive) :
    LoopPost rows Δ self res :=
  dite_schemas_loop_ind hF self i res call hv h_nat h_prop

end Layered.Check.VF
