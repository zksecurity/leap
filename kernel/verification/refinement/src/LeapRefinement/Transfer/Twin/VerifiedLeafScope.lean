module

public import LeapRefinement.Transfer.Twin.VerifiedLevelScope

/-! Transfers for the `verified_leaf_scope` sources. `parameters_loop` is a tail-recursive loop over the
parameter list whose only read is `verified_level_scope::allowed` on the universes arena. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `verified_leaf_scope::parameters_loop` on a cursor of legal replies gives the source
equation. The loop carries its whole state in the tuple and recurses in tail position, so the plain
`Body.mutual_spec` spec closes without a consumed-prefix conjunct. -/
theorem verified_leaf_scope.parameters_loop_src {source : verified_arena.Arena level_ast.Univ}
    {params levels : Slice U32} {index : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {w : Sum Unit Unit}
    (hw : ArenaWF source)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters_loop source params levels index).eval
      (Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters_loop source params levels index).entry q =
      ok (w, rest)) :
    verified_leaf_scope.parameters_loop source params levels index = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := Function.const Unit fun (x : verified_arena.Arena level_ast.Univ × Slice U32 × Slice U32 × Usize)
      (q : Cursor pureSignature) (w : Sum Unit Unit) _ => ArenaWF x.1 →
      AllReplies (LegalReply pureClosures own) q →
      verified_leaf_scope.parameters_loop x.1 x.2.1 x.2.2.1 x.2.2.2 = ok w)
    _ ?_ () (source, params, levels, index) q w rest h hw hq
  rintro ⟨⟩ ⟨src', ps, ls, ix⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [verified_leaf_scope.parameters_loop]
  by_cases hi : ix < Slice.len ls
  · replace hrun := (evalWith_dite_pos hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    obtain ⟨i1, h1, hrun⟩ := bind_lift_ok hrun
    rw [h1, bind_ok]
    obtain ⟨b, mid, hall, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hall
    have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu1 ▸ hq')
    have hall' : verified_level_scope.allowed src' i1 ps = ok b :=
      verified_level_scope.allowed_src hw' hq' hall
    rw [hall', bind_ok]
    by_cases hb : b = true
    · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
      simp only [hb, ↓reduceIte]
      obtain ⟨ix1, h2, hrun⟩ := bind_lift_ok hrun
      rw [h2, bind_ok]
      exact hcall () (src', ps, ls, ix1) mid w' mid' (MBody.evalWith_call_ok hrun) hw' hqm
    · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1
  · replace hrun := (evalWith_dite_neg hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning twin run of `verified_leaf_scope::parameters` is the source's parameter check: a `Sort` consults
the level scope and negates it, a `Const` runs the parameter loop over its universe arguments, and everything
else passes. -/
theorem verified_leaf_scope.parameters_src {own : Option InputId} {node : expr_ast.Node}
    {source : verified_arena.Arena level_ast.Univ} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF source)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters node source).eval
      (Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters node source).entry q = ok (r, rest)) :
    verified_leaf_scope.parameters node source = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_leaf_scope.parameters.eq_body] at h
  unfold verified_leaf_scope.parameters
  obtain ⟨ps, hps, h⟩ := body_bind_lift_ok h
  rw [hps, bind_ok]
  cases node with
  | Bound a =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Free a =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | «Sort» idx =>
    dsimp only at h ⊢
    obtain ⟨b, mid, hb, h⟩ := body_bind_ok h
    have hb' : verified_level_scope.allowed source idx ps = ok b :=
      verified_level_scope.allowed_src hw hq hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Const n idx =>
    dsimp only at h ⊢
    obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
    rw [hsl, bind_ok]
    obtain ⟨s, mid, hs, h⟩ := body_bind_ok h
    have hs' : verified_leaf_scope.parameters_loop source ps sl 0#usize = ok s :=
      verified_leaf_scope.parameters_loop_src hw hq hs
    rw [hs', bind_ok]
    exact (body_lift_ok h).1
  | _ =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
