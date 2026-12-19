module

public import Metalean

@[expose] public section

/-!
# The Telescopes of the Head Specifications at Given Arguments

The telescope of a family's, constructor's or recursor's head specification, instantiated at the arguments of a
saturated node, has at each position the type that the node's formation rule gives that argument.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

theorem indHeadSpec_get_subst (E : Env ζ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (q : Fin (ι.nparams + ι.nindices s)) :
    ((indHeadSpec E η s ls).tele.get q).subst (Fin.append ps is) =
      Fin.append (fun p => (E.get η).block.paramType ls ps p)
        (fun i => (E.get η).block.indexType ls s ps is i) q := by
  refine Fin.addCases (fun p => ?_) (fun i => ?_) q
  · dsimp only [indHeadSpec, Inductive.argTele]
    rw [Ctx.instL_append, Ctx.get_append, Fin.append_left]
    rw [Inductive.params_get, Expr.wkN_eq_subst, Expr.subst_subst]
    dsimp only [Inductive.paramType]
    rw [Expr.subst_subst]
    congr 1
    funext v
    dsimp only [Subst.comp, Subst.precomp, Ren.wkN]
    rw [Expr.subst_var, Subst.comp, Expr.subst_var]
    exact Fin.append_left ps is _
  · change ((((E.get η).block.argTele s){ls}).get (Fin.natAdd ι.nparams i)).subst (Fin.append ps is) = _
    rw [Ctx.get_subst _ _ _ (ι.nparams + i.val) (by omega) rfl]
    simp only [Inductive.argTele, Ctx.instL_append, Fin.append_right]
    rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega), ← Ctx.entry_instL]
    simp only [Inductive.indexType, Ctx.proj_eq_entry]
    congr 1
    funext w
    refine Fin.addCases (fun p => ?_) (fun j => ?_) w
    · rw [Fin.append_left]
      exact Fin.append_left ps is _
    · rw [Fin.append_right]
      exact Fin.append_right ps is (Fin.castLE (by omega) j)

theorem tele_entry_castEnd {a b₁ b₂ q : Nat} (h : b₁ = b₂) (Δ : Ctx ζ ℓ a b₁)
    (ha : a ≤ q) (hq : q < b₂) :
    Ctx.entry (Δ.castEnd h) ha hq = Ctx.entry Δ ha (h ▸ hq) := by
  subst h; rfl

theorem canonCtorHeadSpec_get_subst (E : Env ζ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)
    (q : Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) :
    ((canonCtorHeadSpec E η s c ls).tele.get q).subst (Fin.append ps (Fin.append fds recFds)) =
      Fin.append (fun p => (E.get η).block.paramType ls ps p)
        (Fin.append
          (fun f => (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
            (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
          (fun r => (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls ps
            (Fin.append ps fds))) q := by
  refine Fin.addCases (fun p => ?_) (fun j => ?_) q
  · dsimp only [canonCtorHeadSpec, ctorHeadSpec]
    rw [Ctx.get_append, Fin.append_left, Inductive.params_get,
      Expr.wkN_eq_subst, Expr.subst_subst]
    dsimp only [Inductive.paramType]
    rw [Expr.subst_subst]
    congr 1
    funext v
    dsimp only [Subst.comp, Subst.precomp, Ren.wkN]
    rw [Expr.subst_var, Subst.comp, Expr.subst_var]
    exact Fin.append_left ps _ _
  · rw [Fin.append_right]
    refine Fin.addCases (fun f => ?_) (fun r => ?_) j
    · dsimp only [canonCtorHeadSpec, ctorHeadSpec]
      rw [Ctx.get_subst _ _ _ (ι.nparams + f.val) (by omega) (by simp),
        Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega), tele_entry_castEnd, Ctor.fieldTele,
        Ctx.entry_append_left _ _ (by omega) (by omega), Fin.append_left]
      simp only [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_entry, Expr.subst_subst]
      congr 1
      funext w
      rw [Subst.comp, Subst.liftN_eq_append]
      refine Fin.addCases (fun p => ?_) (fun g => ?_) w
      · rw [Fin.append_left, Fin.append_left, Expr.var_wkN, Expr.subst_var]
        exact Fin.append_left ps _ (Fin.castLE (by omega) p)
      · rw [Fin.append_right, Fin.append_right]
        dsimp only [Expr.boundVars]
        rw [Expr.subst_var]
        rw [show (Fin.castLE (by omega) ((Fin.natAdd ι.nparams g).castAdd 0) : Fin (ι.nparams +
            ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
            Fin.natAdd ι.nparams (Fin.castAdd _ (Fin.castLE f.isLt.le g)) from Fin.ext rfl,
          Fin.append_right, Fin.append_left]
    · dsimp only [canonCtorHeadSpec, ctorHeadSpec]
      rw [Ctx.get_subst _ _ _ (ι.nparams + (ι.ctors s c).nfields + r.val) (by omega) (by simp; omega),
        Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega), tele_entry_castEnd, Ctor.fieldTele,
        Ctx.entry_append_right _ _ (by omega) (by omega), Fin.append_right]
      simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes, Expr.wkN_eq_subst, Expr.subst_subst,
        RecField.instantiatedType_subst, Fin.castLE_refl]
      congr 1
      · funext i
        dsimp only [Subst.comp, Ren.wkN]
        rw [Expr.subst_var]
        exact Fin.append_left ps _ (Fin.castLE (by omega) i)
      · funext w
        refine Fin.addCases (fun p => ?_) (fun g => ?_) w
        · dsimp only [Subst.comp, Ren.wkN]
          rw [Fin.append_left, Fin.append_left, Expr.subst_var, Expr.subst_var, Expr.subst_var]
          exact Fin.append_left ps _ (Fin.castLE (by omega) p)
        · dsimp only [Subst.comp, Ren.wkN]
          rw [Fin.append_right, Fin.append_right]
          dsimp only [Expr.boundVars]
          rw [Expr.subst_var, Expr.subst_var]
          rw [show (Fin.castLE (by omega) (Fin.castAdd r.val ((Fin.natAdd ι.nparams g).castAdd 0)) :
              Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) =
              Fin.natAdd ι.nparams (Fin.castAdd _ g) from Fin.ext rfl,
            Fin.append_right, Fin.append_left]

theorem canonCtorHeadSpec_ret_subst (E : Env ζ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    (canonCtorHeadSpec E η s c ls).ret.subst (Fin.append ps (Fin.append fds recFds)) =
      .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i := by
  dsimp only [canonCtorHeadSpec, ctorHeadSpec]
  rw [Expr.subst_ind]
  congr 1
  · funext q
    rw [Expr.subst_var]
    exact Fin.append_left ps _ q
  · funext i
    rw [Ctor.targetIndex_subst]
    congr 1
    · funext q
      rw [Expr.subst_var]
      exact Fin.append_left ps _ q
    · funext f
      dsimp only [Perm.id]
      rw [Expr.subst_var]
      exact (Fin.append_right ps _ (Fin.castAdd _ f)).trans (Fin.append_left fds recFds f)

end Leap.SessionTheory
