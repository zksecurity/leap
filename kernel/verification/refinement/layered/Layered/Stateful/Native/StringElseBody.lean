import Layered.Stateful.Native.StringSlots

/-! The operand selected by the character verifier is read in the
one-variable Nat context, even when the lambda domain is a synonym. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.SessionTheory
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {L : LogicalWorld} {P : Peano L.E} {D : CharTerms L.E P}
  {nodes : Nat → Option expr_ast.Node} {value dom body head other : U32}

private theorem charLambdaOperand {e : Expr L.ζ 0 0}
    (lam : nodes value.val = some (.Lam dom body))
    (app : nodes body.val = some (.App head other))
    (den : ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil
      .nil (fun _ => none) value e)
    (tele : ExprProjTeleOK L.E L.B nodes value e)
    (typed : L.E[.nil] ⊢ e : arrow P.nat D.char) :
    ∃ a : Expr L.ζ 0 1,
      ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil
        (localTeleOfCtx (tele1 P.nat)) (liftFree (fun _ => none)) other a ∧
      ExprProjTeleOK L.E L.B nodes other a := by
  cases den with
  | @lam _ _ _ _ _ _ _ A b cell _ bodyDen =>
    rw [lam] at cell
    cases cell
    obtain ⟨f, a, rfl, _, operand⟩ := exprDenotes_app_inv app bodyDen
    have guard := (exprProjTeleOK_app_inv app (exprProjTeleOK_lam_inv lam tele).2).2
    obtain ⟨_, bodyTy, eq⟩ := Defeq.lam_inv typed .nil
    obtain ⟨_, _, _, argTy, _⟩ := Defeq.app_inv bodyTy
    have domain := (TypeEq.forallE_inj L.hE .nil eq).1
    have empty : (LocalContext.nil : LocalContext L.ζ 0 0 0).letSubst = Subst.id :=
      funext fun i => i.elim0
    have single : (LocalContext.nil.snocVar A).letSubst = Subst.id := by
      rw [LocalContext.letSubst, empty, Subst.lift_id]
    refine ⟨a, exprDenotes_ctxEquiv_toLeft operand rfl ?_ ?_ ?_, guard⟩
    · simp only [localTeleOfCtx, tele1, LocalContext.toCtx, empty, Expr.subst_id]
      exact .snoc .nil domain
    · simp only [LocalContext.toCtx, empty, Expr.subst_id]
      exact .snoc .nil domain.right
    · simp only [LocalContext.toCtx, empty, single, Expr.subst_id]
      exact ⟨_, argTy⟩
  | _ => simp_all

/-- The selected Char.ofNat definition supplies the operand reading.
The type of its binder follows from the type of the very same head. -/
theorem charElseOperand {v : native.Verifier} {S : U32 → Bool} {g : GenContextC}
    {K : U32 → Prop} {Bl : Option (Bools L.E)} {n : U32} {d : DeclInfo}
    (world : VWorld v S g K L P Bl)
    (slot : LiteralSlot v S g K L (some n) List.nil D.ofNat)
    (row : (maskedNatFree v S).decl n = some d)
    (kind : ∃ hints, d.kind = .Definition value hints)
    (lam : termCell v.en.t.scope value.val = some (.Lam dom body))
    (app : termCell v.en.t.scope body.val = some (.App head other)) :
    ∃ a : Expr L.ζ 0 1,
      ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil
        (localTeleOfCtx (tele1 P.nat)) (liftFree (fun _ => none)) other a ∧
      ExprProjTeleOK L.E L.B (termCell v.en.t.scope) other a := by
  obtain ⟨_, eq, _, _, occ, rc, resolve, coord, reading⟩ := slot
  cases Option.some.inj eq
  obtain ⟨_, _, _, _, agree⟩ := world.world
  obtain ⟨d', row', safe⟩ := agree.resolveSafe n occ resolve
  have sameRow := Option.some.inj (row'.symm.trans row)
  subst d'
  obtain ⟨ps, ty, dk, unsafeFlag, partialFlag⟩ := d
  obtain ⟨rc', _, T, _, coord', _, _, _, headTy, valTy, _⟩ :=
    agree.declSound n _ occ row resolve
  change L.B.coord occ = some rc' at coord'
  have sameCoord := Option.some.inj (coord.symm.trans coord')
  subst rc'
  obtain ⟨_, full, _⟩ := headTy (ℓ := 0) (List.replicate ps.length .zero) (by simp)
  have lengthEq := denoteCoord_length_unique reading full
  rw [List.length_replicate] at lengthEq
  obtain rfl := List.length_eq_zero_iff.mp lengthEq.symm
  obtain ⟨hints, defn⟩ := kind
  obtain ⟨e, den, tele, typed, _⟩ := valTy value hints defn safe
  obtain ⟨f, same, tyF⟩ := headTy (ℓ := 0) List.nil rfl
  change denoteCoord L.E L.B rc List.nil = some f at same
  obtain rfl := Option.some.inj (reading.symm.trans same)
  have inst : ∀ l : Param 0 → Metalean.Level 0, T{l} = T := by
    intro l
    have eqL : l = Metalean.Level.param := funext fun i => i.elim0
    rw [eqL, Expr.instL_param]
  rw [inst] at tyF
  exact charLambdaOperand (D := D) lam app den tele
    (TypeEq.conv (Defeq.uniqTy L.hE .nil tyF D.ofNatTy) typed)

end Layered.Stateful.Native
