import Layered.Check.QueryReclose

/-!
# Readings Below an Arena Prefix

An arena stores every node after its children. So the readings of a handle (`ExprDenotes`,
`ExprProjTeleOK`, `RawTermDenotes`) only look at nodes below it, and they are the same in any node
table that agrees with the arena below a bound above the handle: in particular in the arena cut back
to a prefix, as `Terms::rewind_nodes` does.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Check

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

variable {nodes₀ nodes₁ : Nat → Option expr_ast.Node} {N : Nat}

theorem exprDenotes_shrink {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {levels : Nat → Option level_ast.Univ}
    (hagree : ∀ i, i < N → nodes₁ i = nodes₀ i)
    (hcb : ∀ i x, nodes₀ i = some x → NodeChildrenBefore x i)
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hden : ExprDenotes E K B nodes₀ levels ps hnodup Ξ φ e e') :
    e.val < N → ExprDenotes E K B nodes₁ levels ps hnodup Ξ φ e e' := by
  induction hden with
  | bound hlt hc => exact fun hN => .bound hlt ((hagree _ hN).trans hc)
  | free hc hfv => exact fun hN => .free ((hagree _ hN).trans hc) hfv
  | sort hc hu => exact fun hN => .sort ((hagree _ hN).trans hc) hu
  | const hc hres hco hls hdt => exact fun hN => .const ((hagree _ hN).trans hc) hres hco hls hdt
  | app hc _ _ ihf iha =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .app ((hagree _ hN).trans hc) (ihf (by omega)) (iha (by omega))
  | lam hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .lam ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | pi hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .pi ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .letE ((hagree _ hN).trans hc) (iht (by omega)) (ihv (by omega)) (ihb (by omega))
  | natLit hc hlit => exact fun hN => .natLit ((hagree _ hN).trans hc) hlit
  | strLit hc hlit => exact fun hN => .strLit ((hagree _ hN).trans hc) hlit
  | proj hc hres hco hdec huniq hlt hfi _ hsty hK hgp ihs =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .proj ((hagree _ hN).trans hc) hres hco hdec huniq hlt hfi (ihs (by omega)) hsty hK hgp

theorem exprProjTeleOK_shrink {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    (hagree : ∀ i, i < N → nodes₁ i = nodes₀ i)
    (hcb : ∀ i x, nodes₀ i = some x → NodeChildrenBefore x i)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes₀ e e') :
    e.val < N → ExprProjTeleOK E B nodes₁ e e' := by
  induction hpt with
  | bound hc => exact fun hN => .bound ((hagree _ hN).trans hc)
  | free hc => exact fun hN => .free ((hagree _ hN).trans hc)
  | sort hc => exact fun hN => .sort ((hagree _ hN).trans hc)
  | const hc => exact fun hN => .const ((hagree _ hN).trans hc)
  | app hc _ _ ihf iha =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .app ((hagree _ hN).trans hc) (ihf (by omega)) (iha (by omega))
  | lam hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .lam ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | pi hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .pi ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .letE ((hagree _ hN).trans hc) (iht (by omega)) (ihv (by omega)) (ihb (by omega))
  | natLit hc => exact fun hN => .natLit ((hagree _ hN).trans hc)
  | strLit hc => exact fun hN => .strLit ((hagree _ hN).trans hc)
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .proj ((hagree _ hN).trans hc) hres hco hdec huniq hlt hfi (ihs (by omega)) hpt

theorem rawTermDenotes_shrink (hagree : ∀ i, i < N → nodes₁ i = nodes₀ i)
    (hcb : ∀ i x, nodes₀ i = some x → NodeChildrenBefore x i) {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes₀ e r) : e.val < N → RawTermDenotes nodes₁ e r := by
  induction h with
  | bound hc => exact fun hN => .bound ((hagree _ hN).trans hc)
  | free hc => exact fun hN => .free ((hagree _ hN).trans hc)
  | sort hc => exact fun hN => .sort ((hagree _ hN).trans hc)
  | const hc => exact fun hN => .const ((hagree _ hN).trans hc)
  | app hc _ _ ihf iha =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .app ((hagree _ hN).trans hc) (ihf (by omega)) (iha (by omega))
  | lam hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .lam ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | pi hc _ _ iht ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .pi ((hagree _ hN).trans hc) (iht (by omega)) (ihb (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .letE ((hagree _ hN).trans hc) (iht (by omega)) (ihv (by omega)) (ihb (by omega))
  | proj hc _ ihs =>
    intro hN
    have := hcb _ _ hc
    simp only [NodeChildrenBefore] at this
    exact .proj ((hagree _ hN).trans hc) (ihs (by omega))
  | natLit hc => exact fun hN => .natLit ((hagree _ hN).trans hc)
  | strLit hc => exact fun hN => .strLit ((hagree _ hN).trans hc)

end

#print axioms exprDenotes_shrink
#print axioms exprProjTeleOK_shrink
#print axioms rawTermDenotes_shrink

end Layered.Check
