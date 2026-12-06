import Layered.Check.VerifyRecs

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

#print axioms exprProjTeleOK_rename

theorem forall₂_left_exists {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr hs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_left_exists hs x h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- The positional renaming between two parameter lists of the same length. -/
def posRename {n m : Nat} (h : n = m) : Param n → Level m := fun j => Level.param (Fin.cast h j)

/-- A generated recursor row transports to a supplied row of the same arity whose type and rule
right-hand sides are the generated ones up to a level relation `R` that carries level readings along
the positional renaming, provided the supplied terms' levels have readings under its parameters: the
supplied row reads as the generated one with every level instantiated at the renaming. -/
theorem rowReadsAsC_supplied {L : LogicalWorld} {d_g d_s : DeclInfo} {occ : Occurrence}
    (hg : RowReadsAsC L d_g occ) (hlen : d_g.params.length = d_s.params.length) (hnd : d_s.params.Nodup)
    {R : U32 → U32 → Prop}
    (hR : ∀ (hndg : d_g.params.Nodup) l₁ l₂ u₂, R l₁ l₂ → UnivDenotes L.srcLevels d_g.params hndg l₂ u₂ →
      (∃ u, UnivDenotes L.srcLevels d_s.params hnd l₁ u) →
      UnivDenotes L.srcLevels d_s.params hnd l₁ (u₂{posRename hlen}))
    (hty : ∃ raw₁ raw₂, RawTermDenotes L.nodes d_s.ty raw₁ ∧ RawTermDenotes L.nodes d_g.ty raw₂ ∧
      RawLvlMap R raw₁ raw₂ ∧ raw₁.LevelsOK (fun l => ∃ u, UnivDenotes L.srcLevels d_s.params hnd l u))
    (hkind : ∃ (np ni nm nmin : Usize) (rules_s rules_g : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32),
      d_s.kind = .Recursor np ni nm nmin rules_s k ind ∧ d_g.kind = .Recursor np ni nm nmin rules_g k ind ∧
      List.Forall₂ (fun (r_s r_g : env.Rule) => r_s.ctor = r_g.ctor ∧ r_s.nfields = r_g.nfields ∧
        ∃ raw₁ raw₂, RawTermDenotes L.nodes r_s.rhs raw₁ ∧ RawTermDenotes L.nodes r_g.rhs raw₂ ∧
          RawLvlMap R raw₁ raw₂ ∧ raw₁.LevelsOK (fun l => ∃ u, UnivDenotes L.srcLevels d_s.params hnd l u))
        rules_s.val rules_g.val) :
    RowReadsAsC L d_s occ := by
  obtain ⟨rc, hndg, ty₀, u, hco, hden, hpt, htyp, hcoord, -, -, -, hrec, -⟩ := hg
  obtain ⟨rt₁, rt₂, hrt₁, hrt₂, hmt, hLt⟩ := hty
  obtain ⟨np, ni, nm, nmin, rules_s, rules_g, k, ind, hks, hkg, hrules⟩ := hkind
  have hR' := hR hndg
  refine ⟨rc, hnd, ty₀{posRename hlen}, u{posRename hlen}, hco,
    exprDenotes_rename (posRename hlen) hR' hden d_s.ty rt₁ rt₂ hrt₁ hrt₂ hmt hLt,
    Layered.Nbe.Sound.ExprProjTeleOK.instL (posRename hlen) (exprProjTeleOK_rename hpt d_s.ty rt₁ rt₂ hrt₁ hrt₂ hmt),
    (by simpa using htyp.instLevel (posRename hlen)), fun {ℓ} ls hls => ?_,
    fun _ _ hk _ => (by rw [hks] at hk; cases hk),
    fun _ _ _ _ _ _ _ _ _ hk => (by rw [hks] at hk; cases hk),
    fun _ _ _ hk => (by rw [hks] at hk; cases hk), fun np' ni' nm' nmin' rules k' ind' hk => ?_,
    fun _ hk => (by rw [hks] at hk; cases hk)⟩
  · obtain ⟨t, hdc, ht⟩ := hcoord ls (hls.trans hlen.symm)
    refine ⟨t, hdc, ?_⟩
    convert ht using 2
    rw [Expr.instL_instL]
    congr 1
  · rw [hks] at hk
    cases hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, hrc, hdec, hres, hcoI, hnp, hni, hnm, hnmin, hk, hrl⟩ :=
      hrec _ _ _ _ _ _ _ hkg
    refine ⟨ι, η, sSort, dec, occInd, hlen.symm.trans hpsLen, hrc, hdec, hres, hcoI, hnp, hni, hnm, hnmin, hk, ?_⟩
    dsimp only at hrl ⊢
    intro r hr
    obtain ⟨r_g, hrg, hctor, hnf, raw₁, raw₂, hr1, hr2, hm, hL⟩ := forall₂_left_exists hrules r hr
    obtain ⟨c, occC, rhs₀, hnfc, hresC, hcoC, hdenR, hptR, htyR, hdefR⟩ := hrl r_g hrg
    refine ⟨c, occC, rhs₀{posRename hlen}, by rw [hnf]; exact hnfc, by rw [hctor]; exact hresC, hcoC,
      exprDenotes_rename (posRename hlen) hR' hdenR r.rhs raw₁ raw₂ hr1 hr2 hm hL,
      Layered.Nbe.Sound.ExprProjTeleOK.instL (posRename hlen) (exprProjTeleOK_rename hptR r.rhs raw₁ raw₂ hr1 hr2 hm),
      ?_, ?_⟩
    · have h1 := htyR.instLevel (posRename hlen)
      rw [publicRuleRedexPiType_instL] at h1
      convert h1 using 2
      all_goals first
        | rfl
        | (funext i; split <;> simp [posRename])
        | (split <;> simp [posRename])
    · have h1 := hdefR.instLevel (posRename hlen)
      rw [publicRuleRedexCtx_instL, publicRuleSaturatedRedex_instL, publicRuleRedexRet_instL] at h1
      simp only [Expr.instL_apps, Expr.instL_wkClosed, InstLevel.inst_tuple, Expr.inst_var] at h1
      convert h1 using 2
      all_goals first
        | (funext i; split <;> simp [posRename])
        | (split <;> simp [posRename])

#print axioms rowReadsAsC_supplied

end Layered.Check
