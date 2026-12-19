import Layered.Check.VerifierOpMethodsP

/-! Run-level frames of the verifier's four loops, by `Body.mutual_spec` and `vrunLoopP`. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check.VFP

/-- The slice of a packed store's extra pairs, as the verifier loops take it. -/
abbrev ExtraSlice : Type := Slice (Array Std.U32 2#usize)

begin_verifier_frameP bits_function_schemas_loop 0 :
  ∀ {rows Δ} {self : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {f : native.Fix} {nat : Std.U32} {val : Std.U32} {boolean : Std.U32} {val1 : Std.U32} {pg : Std.U32} {g_ : Std.U32} {pu : Std.U32} {u : Std.U32} {pv : Std.U32} {v : Std.U32} {e : Std.U32} {pa : Std.U32} {a : Std.U32} {pc : Std.U32} {cc : Std.U32} {p : Std.U32} {d : Std.U32} {e1 : Std.U32} {py : Std.U32} {y : Std.U32} {pz : Std.U32} {z : Std.U32} {p1 : Std.U32} {d1 : Std.U32} {lhs : Std.U32} {rhs : Std.U32} {i : Std.Usize} {a1 : Array (Std.U32 × Std.U32) 0#usize} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e2 : env.Environment} {c : synthetic.Context} {s2 : Slice scope_backend.PackedNode} {s2_x : ExtraSlice} {s2_m : Slice env.DeclMeta} {e3 : env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode} {s4_x : ExtraSlice} {s4_m : Slice env.DeclMeta} {e4 : env.Environment} {c2 : synthetic.Context} {s6 : Slice scope_backend.PackedNode} {s6_x : ExtraSlice} {s6_m : Slice env.DeclMeta} {e5 : env.Environment} {c3 : synthetic.Context} {s8 : Slice scope_backend.PackedNode} {s8_x : ExtraSlice} {s8_m : Slice env.DeclMeta} {e6 : env.Environment} {c4 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s10_x : ExtraSlice} {s10_m : Slice env.DeclMeta} {e7 : env.Environment} {c5 : synthetic.Context} {s12 : Slice scope_backend.PackedNode} {s12_x : ExtraSlice} {s12_m : Slice env.DeclMeta} {e8 : env.Environment} {c6 : synthetic.Context} {s14 : Slice scope_backend.PackedNode} {s14_x : ExtraSlice} {s14_m : Slice env.DeclMeta} {e9 : env.Environment} {c7 : synthetic.Context} {s16 : Slice scope_backend.PackedNode} {s16_x : ExtraSlice} {s16_m : Slice env.DeclMeta} {e10 : env.Environment} {c8 : synthetic.Context} {s18 : Slice scope_backend.PackedNode} {s18_x : ExtraSlice} {s18_m : Slice env.DeclMeta} {e11 : env.Environment} {c9 : synthetic.Context} {s20 : Slice scope_backend.PackedNode} {s20_x : ExtraSlice} {s20_m : Slice env.DeclMeta} {e12 : env.Environment} {c10 : synthetic.Context} {s22 : Slice scope_backend.PackedNode} {s22_x : ExtraSlice} {s22_m : Slice env.DeclMeta} {e13 : env.Environment} {c11 : synthetic.Context} {s24 : Slice scope_backend.PackedNode} {s24_x : ExtraSlice} {s24_m : Slice env.DeclMeta} {e14 : env.Environment} {c12 : synthetic.Context} {s26 : Slice scope_backend.PackedNode} {s26_x : ExtraSlice} {s26_m : Slice env.DeclMeta} {e15 : env.Environment} {c13 : synthetic.Context} {s28 : Slice scope_backend.PackedNode} {s28_x : ExtraSlice} {s28_m : Slice env.DeclMeta} {e16 : env.Environment} {c14 : synthetic.Context} {s30 : Slice scope_backend.PackedNode} {s30_x : ExtraSlice} {s30_m : Slice env.DeclMeta} {e17 : env.Environment} {c15 : synthetic.Context} {s32 : Slice scope_backend.PackedNode} {s32_x : ExtraSlice} {s32_m : Slice env.DeclMeta} {e18 : env.Environment} {c16 : synthetic.Context} {s34 : Slice scope_backend.PackedNode} {s34_x : ExtraSlice} {s34_m : Slice env.DeclMeta} {e19 : env.Environment} {c17 : synthetic.Context} {s36 : Slice scope_backend.PackedNode} {s36_x : ExtraSlice} {s36_m : Slice env.DeclMeta} {e20 : env.Environment} {c18 : synthetic.Context} {s38 : Slice scope_backend.PackedNode} {s38_x : ExtraSlice} {s38_m : Slice env.DeclMeta} {e21 : env.Environment} {c19 : synthetic.Context} {s40 : Slice scope_backend.PackedNode} {s40_x : ExtraSlice} {s40_m : Slice env.DeclMeta} {e22 : env.Environment} {c20 : synthetic.Context} {s42 : Slice scope_backend.PackedNode} {s42_x : ExtraSlice} {s42_m : Slice env.DeclMeta} {e23 : env.Environment} {c21 : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
    ((Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21).eval
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21).entry q = Result.ok (res, rest)) →
    Live self function → Live self boolean →
    LoopPost rows Δ self res =>
  intro rows Δ self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21 res o q rest hv legal call h_function h_boolean
  rw [Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop.eq_body] at call
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.1 p.2.2.1 → Live p.1 p.2.2.2.2.2.2.2.1 →
      LoopPost rows Δ p.1 r)
    _ ?_ () _ q res rest call hv legal h_function h_boolean
  clear * - rows Δ o
  intro _ ⟨self, b, function, values, f, nat, val, boolean, val1, pg, g_, pu, u, pv, v, e, pa, a, pc, cc, p, d, e1, py, y, pz, z, p1, d1, lhs, rhs, i, a1, s, s_x, s_m, e2, c, s2, s2_x, s2_m, e3, c1, s4, s4_x, s4_m, e4, c2, s6, s6_x, s6_m, e5, c3, s8, s8_x, s8_m, e6, c4, s10, s10_x, s10_m, e7, c5, s12, s12_x, s12_m, e8, c6, s14, s14_x, s14_m, e9, c7, s16, s16_x, s16_m, e10, c8, s18, s18_x, s18_m, e11, c9, s20, s20_x, s20_m, e12, c10, s22, s22_x, s22_m, e13, c11, s24, s24_x, s24_m, e14, c12, s26, s26_x, s26_m, e15, c13, s28, s28_x, s28_m, e16, c14, s30, s30_x, s30_m, e17, c15, s32, s32_x, s32_m, e18, c16, s34, s34_x, s34_m, e19, c17, s36, s36_x, s36_m, e20, c18, s38, s38_x, s38_m, e21, c19, s40, s40_x, s40_m, e22, c20, s42, s42_x, s42_m, e23, c21⟩ calls ih qc res rest h hv legal h_function h_boolean
  guard_hyp ih : _
  guard_hyp legal : AllReplies (LegalReply pureSessionProgram.closures o) qc
  dsimp only at h hv h_function h_boolean ⊢
  have g0 := Step.refl hv
  guard_hyp g0 : Step self self

split_verifier_frameP bits_function_schemas_loop 1
split_verifier_frameP bits_function_schemas_loop 4
split_verifier_frameP bits_function_schemas_loop 4
split_verifier_frameP bits_function_schemas_loop 4
split_verifier_frameP bits_function_schemas_loop 4

theorem bits_function_schemas_loop {rows Δ} {self : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {f : native.Fix} {nat : Std.U32} {val : Std.U32} {boolean : Std.U32} {val1 : Std.U32} {pg : Std.U32} {g_ : Std.U32} {pu : Std.U32} {u : Std.U32} {pv : Std.U32} {v : Std.U32} {e : Std.U32} {pa : Std.U32} {a : Std.U32} {pc : Std.U32} {cc : Std.U32} {p : Std.U32} {d : Std.U32} {e1 : Std.U32} {py : Std.U32} {y : Std.U32} {pz : Std.U32} {z : Std.U32} {p1 : Std.U32} {d1 : Std.U32} {lhs : Std.U32} {rhs : Std.U32} {i : Std.Usize} {a1 : Array (Std.U32 × Std.U32) 0#usize} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e2 : env.Environment} {c : synthetic.Context} {s2 : Slice scope_backend.PackedNode} {s2_x : ExtraSlice} {s2_m : Slice env.DeclMeta} {e3 : env.Environment} {c1 : synthetic.Context} {s4 : Slice scope_backend.PackedNode} {s4_x : ExtraSlice} {s4_m : Slice env.DeclMeta} {e4 : env.Environment} {c2 : synthetic.Context} {s6 : Slice scope_backend.PackedNode} {s6_x : ExtraSlice} {s6_m : Slice env.DeclMeta} {e5 : env.Environment} {c3 : synthetic.Context} {s8 : Slice scope_backend.PackedNode} {s8_x : ExtraSlice} {s8_m : Slice env.DeclMeta} {e6 : env.Environment} {c4 : synthetic.Context} {s10 : Slice scope_backend.PackedNode} {s10_x : ExtraSlice} {s10_m : Slice env.DeclMeta} {e7 : env.Environment} {c5 : synthetic.Context} {s12 : Slice scope_backend.PackedNode} {s12_x : ExtraSlice} {s12_m : Slice env.DeclMeta} {e8 : env.Environment} {c6 : synthetic.Context} {s14 : Slice scope_backend.PackedNode} {s14_x : ExtraSlice} {s14_m : Slice env.DeclMeta} {e9 : env.Environment} {c7 : synthetic.Context} {s16 : Slice scope_backend.PackedNode} {s16_x : ExtraSlice} {s16_m : Slice env.DeclMeta} {e10 : env.Environment} {c8 : synthetic.Context} {s18 : Slice scope_backend.PackedNode} {s18_x : ExtraSlice} {s18_m : Slice env.DeclMeta} {e11 : env.Environment} {c9 : synthetic.Context} {s20 : Slice scope_backend.PackedNode} {s20_x : ExtraSlice} {s20_m : Slice env.DeclMeta} {e12 : env.Environment} {c10 : synthetic.Context} {s22 : Slice scope_backend.PackedNode} {s22_x : ExtraSlice} {s22_m : Slice env.DeclMeta} {e13 : env.Environment} {c11 : synthetic.Context} {s24 : Slice scope_backend.PackedNode} {s24_x : ExtraSlice} {s24_m : Slice env.DeclMeta} {e14 : env.Environment} {c12 : synthetic.Context} {s26 : Slice scope_backend.PackedNode} {s26_x : ExtraSlice} {s26_m : Slice env.DeclMeta} {e15 : env.Environment} {c13 : synthetic.Context} {s28 : Slice scope_backend.PackedNode} {s28_x : ExtraSlice} {s28_m : Slice env.DeclMeta} {e16 : env.Environment} {c14 : synthetic.Context} {s30 : Slice scope_backend.PackedNode} {s30_x : ExtraSlice} {s30_m : Slice env.DeclMeta} {e17 : env.Environment} {c15 : synthetic.Context} {s32 : Slice scope_backend.PackedNode} {s32_x : ExtraSlice} {s32_m : Slice env.DeclMeta} {e18 : env.Environment} {c16 : synthetic.Context} {s34 : Slice scope_backend.PackedNode} {s34_x : ExtraSlice} {s34_m : Slice env.DeclMeta} {e19 : env.Environment} {c17 : synthetic.Context} {s36 : Slice scope_backend.PackedNode} {s36_x : ExtraSlice} {s36_m : Slice env.DeclMeta} {e20 : env.Environment} {c18 : synthetic.Context} {s38 : Slice scope_backend.PackedNode} {s38_x : ExtraSlice} {s38_m : Slice env.DeclMeta} {e21 : env.Environment} {c19 : synthetic.Context} {s40 : Slice scope_backend.PackedNode} {s40_x : ExtraSlice} {s40_m : Slice env.DeclMeta} {e22 : env.Environment} {c20 : synthetic.Context} {s42 : Slice scope_backend.PackedNode} {s42_x : ExtraSlice} {s42_m : Slice env.DeclMeta} {e23 : env.Environment} {c21 : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21).eval
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop self b function values f nat val boolean val1 pg g_ pu u pv v e pa a pc cc p d e1 py y pz z p1 d1 lhs rhs i a1 s s_x s_m e2 c s2 s2_x s2_m e3 c1 s4 s4_x s4_m e4 c2 s6 s6_x s6_m e5 c3 s8 s8_x s8_m e6 c4 s10 s10_x s10_m e7 c5 s12 s12_x s12_m e8 c6 s14 s14_x s14_m e9 c7 s16 s16_x s16_m e10 c8 s18 s18_x s18_m e11 c9 s20 s20_x s20_m e12 c10 s22 s22_x s22_m e13 c11 s24 s24_x s24_m e14 c12 s26 s26_x s26_m e15 c13 s28 s28_x s28_m e16 c14 s30 s30_x s30_m e17 c15 s32 s32_x s32_m e18 c16 s34 s34_x s34_m e19 c17 s36 s36_x s36_m e20 c18 s38 s38_x s38_m e21 c19 s40 s40_x s40_m e22 c20 s42 s42_x s42_m e23 c21).entry q = Result.ok (res, rest))
    (h_function : Live self function := by vlive) (h_boolean : Live self boolean := by vlive) :
    LoopPost rows Δ self res := by
  finish_verifier_frameP bits_function_schemas_loop

theorem decides_bool_loop0_loop0 {rows Δ} {self : native.Verifier} {b : Std.U32} {i : Std.I32}
    {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0 self b i).eval
      (Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0 self b i).entry q = Result.ok (res, rest))
    (h_b : Live self b := by vlive) :
    LoopPost rows Δ self res := by
  rw [Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0.eq_body] at call
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.1 p.2.1 → LoopPost rows Δ p.1 r)
    _ ?_ () _ q res rest call hv legal h_b
  intro _ ⟨self, b, i⟩ calls ih qc res rest h hv legal h_b
  have g0 := Step.refl hv
  dsimp only at h
  vrunLoopP

begin_verifier_frameP decides_bool_loop0 4 :
  ∀ {rows Δ} {self : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {prop : Std.U32} {b : Std.U32} {b1 : Std.U32} {i : Std.I32} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e : env.Environment} {c : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
    ((Twin.Body.Kernel.native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c).eval
      (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c).entry q = Result.ok (res, rest)) →
    Live self prop → Live self b1 →
    LoopPost rows Δ self res =>
  intro rows Δ self l eq dec_eq_bool prop b b1 i s s_x s_m e c res o q rest hv legal call h_prop h_b1
  rw [Twin.Body.Kernel.native.Verifier.decides_bool_loop0.eq_body] at call
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.1 p.2.2.2.2.1 → Live p.1 p.2.2.2.2.2.2.1 →
      LoopPost rows Δ p.1 r)
    _ ?_ () _ q res rest call hv legal h_prop h_b1
  intro _ ⟨self, l, eq, dec_eq_bool, prop, b, b1, i, s, s_x, s_m, e, c⟩ calls ih qc res rest h hv legal h_prop h_b1
  guard_hyp ih : _
  have g0 := Step.refl hv
  dsimp only at h

split_verifier_frameP decides_bool_loop0 4
split_verifier_frameP decides_bool_loop0 4
split_verifier_frameP decides_bool_loop0 4

theorem decides_bool_loop0 {rows Δ} {self : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {prop : Std.U32} {b : Std.U32} {b1 : Std.U32} {i : Std.I32} {s : Slice scope_backend.PackedNode} {s_x : ExtraSlice} {s_m : Slice env.DeclMeta} {e : env.Environment} {c : synthetic.Context} {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c).eval
      (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 self l eq dec_eq_bool prop b b1 i s s_x s_m e c).entry q = Result.ok (res, rest))
    (h_prop : Live self prop := by vlive) (h_b1 : Live self b1 := by vlive) :
    LoopPost rows Δ self res := by
  finish_verifier_frameP decides_bool_loop0

begin_verifier_frameP dite_schemas_loop 6 :
  ∀ {rows Δ} {self : native.Verifier} {l : native.Logic}
    {nat : Std.U32} {prop : Std.U32} {i : Std.I32}
    {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature},
    VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
    ((Twin.Body.Kernel.native.Verifier.dite_schemas_loop self l nat prop i).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas_loop self l nat prop i).entry q = Result.ok (res, rest)) →
    Live self nat → Live self prop →
    LoopPost rows Δ self res =>
  intro rows Δ self l nat prop i res o q rest hv legal call h_nat h_prop
  rw [Twin.Body.Kernel.native.Verifier.dite_schemas_loop.eq_body] at call
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc r _ =>
      VS rows Δ p.1 → AllReplies (LegalReply pureSessionProgram.closures o) qc →
      Live p.1 p.2.2.1 → Live p.1 p.2.2.2.1 → LoopPost rows Δ p.1 r)
    _ ?_ () _ q res rest call hv legal h_nat h_prop
  intro _ ⟨self, l, nat, prop, i⟩ calls ih qc res rest h hv legal h_nat h_prop
  guard_hyp ih : _
  have g0 := Step.refl hv
  dsimp only at h

split_verifier_frameP dite_schemas_loop 6
split_verifier_frameP dite_schemas_loop 6
split_verifier_frameP dite_schemas_loop 6
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4
split_verifier_frameP dite_schemas_loop 4

theorem dite_schemas_loop {rows Δ} {self : native.Verifier} {l : native.Logic}
    {nat : Std.U32} {prop : Std.U32} {i : Std.I32}
    {res : _root_.Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.dite_schemas_loop self l nat prop i).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas_loop self l nat prop i).entry q = Result.ok (res, rest))
    (h_nat : Live self nat := by vlive) (h_prop : Live self prop := by vlive) :
    LoopPost rows Δ self res := by
  finish_verifier_frameP dite_schemas_loop

end Layered.Check.VFP
