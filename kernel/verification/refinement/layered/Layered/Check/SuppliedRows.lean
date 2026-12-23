import Layered.Check.SuppliedRecs
import Layered.Check.Iter

/-!
# Supplied Recursor Rows

`declare_supplied` installs each supplied recursor in place of the generated one of the same name. The
supplied row's universe parameters are the generated row's renamed position by position, and its type
and rule right-hand sides read as the generated ones instantiated at that renaming. So the supplied row
reads in the logical world exactly as the generated row does, with every level instantiated at the
renaming: `RowReadsAsC` transports from the generated row to the supplied one.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Sound Metalean Metalean.Checker.Value
open CategoryTheory

namespace Layered.Check

/-- `ExprProjTeleOK` depends only on the shape of the raw term, which a level relation keeps. -/
theorem exprProjTeleOK_rename {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {R : U32 → U32 → Prop}
    {ℓ n : Nat} {h₂ : U32} {e : Expr ζ ℓ n} (hpt : ExprProjTeleOK E B nodes h₂ e) :
    ∀ (h₁ : U32) (raw₁ raw₂ : RawTerm), RawTermDenotes nodes h₁ raw₁ → RawTermDenotes nodes h₂ raw₂ →
      RawLvlMap R raw₁ raw₂ → ExprProjTeleOK E B nodes h₁ e := by
  induction hpt with
  | bound hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    obtain ⟨i, hc₁, -⟩ := rtd_bound_cell hr₁ rfl
    exact .bound hc₁
  | free hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | free hc₁ => exact .free hc₁
  | sort hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | sort hc₁ => exact .sort hc₁
  | const hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | const hc₁ => exact .const hc₁
  | natLit hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    obtain ⟨k₁, hc₁, -⟩ := rtd_natLit_cell hr₁ rfl
    exact .natLit hc₁
  | strLit hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | strLit hc₁ => exact .strLit hc₁
  | byteArrayLit hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    generalize heq : RawTerm.byteArrayLit _ = raw at hr₁
    cases hr₁ <;> try contradiction
    case byteArrayLit hc₁ => exact .byteArrayLit hc₁
  | app hc _ _ ihf iha =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr₂
    cases hmap with
    | app hmf hma =>
      cases hr₁ with
      | app hc₁ hf₁ ha₁ => exact .app hc₁ (ihf _ _ _ hf₁ hf hmf) (iha _ _ _ ha₁ ha hma)
  | lam hc _ _ iht ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | lam hmt hmb =>
      cases hr₁ with
      | lam hc₁ ht₁ hb₁ => exact .lam hc₁ (iht _ _ _ ht₁ ht hmt) (ihb _ _ _ hb₁ hb hmb)
  | pi hc _ _ iht ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | pi hmt hmb =>
      cases hr₁ with
      | pi hc₁ ht₁ hb₁ => exact .pi hc₁ (iht _ _ _ ht₁ ht hmt) (ihb _ _ _ hb₁ hb hmb)
  | letE hc _ _ _ iht ihv ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | letE hmt hmv hmb =>
      cases hr₁ with
      | letE hc₁ ht₁ hv₁ hb₁ =>
        exact .letE hc₁ (iht _ _ _ ht₁ ht hmt) (ihv _ _ _ hv₁ hv hmv) (ihb _ _ _ hb₁ hb hmb)
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr₂
    cases hmap with
    | proj hms =>
      cases hr₁ with
      | proj hc₁ hs₁ => exact .proj hc₁ hres hco hdec huniq hlt hfi (ihs _ _ _ hs₁ hs hms) hpt





end Layered.Check
