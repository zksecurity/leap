/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CaseFnDenotes
import all Batteries.Data.Fin.Coding
import Metalean.Typing.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env
import Metalean.Typing.Quot
import Metalean.Typing.Telescope
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Unique

/-!
# Unified Named-Head Soundness (`HeadType`)

Proves the four general theorems that collapse all seven non-constant named head families
(`.ind`, `.ctor`, `.recr`, `.quot`, `.quotMk`, `.quotLift`, `.quotInd`) plus arbitrary-arity
`.head` into ONE uniform case in `Soundness.lean`:

1. `checkHeadValid_sound`: `checkHeadValid kE ℓ ρls kh = true` produces a `HeadSpec` denoting `kh`
   whose instantiated telescope and body are well-formed.
2. `headTypeKExpr_denotes`: `headTypeKExpr kE kh = some (lsEnv, tyKExpr)` denotes `H.type` for the
   `HeadSpec` `H` denoted by `kh`.
3. `KExpr.asHeadApp_denotes_forward` & `KExpr.asHeadApp_denotes_backward`: relates `.head` and all
   seven saturated constructors to `applySpine (H.term.wkClosed) _` in both evaluation/inference
   directions.
4. `splitHeadArgs_rep`: splits a neutral `.head` spine at saturation arity `H.arity` and β-reduces
   `H.term.wkClosed.apps args'` to `H.body.subst args'`.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

private theorem expr_wkN_var {ζ : Sigs} {ℓ n d : Nat} (v : Var n) :
    (Expr.var v : Expr ζ ℓ n).wkN d = .var (v.castAdd d) := by
  rw [Expr.wkN_eq_rename]; rfl

/-! ### Helpers: `apps`/`applySpine`, `Ctx.pi` append, `Fin.encodeSigma` bridge, `HeadSpec` saturation -/

private theorem allRecrTele_instL {ζ : Sigs} (E : Env ζ) {ℓ ℓ' : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ls' : Param ℓ → Level ℓ') :
    (E.allRecrTele η s ls l){ls'} = E.allRecrTele η s ls{ls'} l{ls'} := by
  unfold Env.allRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    Env.primaryCaseBinders Env.auxCaseBinders
  change Tele.snoc (InstLevel.inst ls' (_ : Ctx ζ ℓ 0 _)) _ = Tele.snoc _ _
  simp only [Ctx.instL_append, Ctx.instL_instL, Ctx.ofTypes_instL,
    Env.allMotiveType_instL, Env.allCaseFnType_instL, Env.allIndexTele_instL,
    Inductive.sortType_instL, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

private theorem ctx_pi_append {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi e = Δ₁.pi (Δ₂.pi e) :=
  Tele.foldr_append Expr.forallE e Δ₁ Δ₂

private theorem ctx_lam_append {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).lam e = Δ₁.lam (Δ₂.lam e) :=
  Tele.foldr_append Expr.lam e Δ₁ Δ₂

theorem apps_eq_applySpine_reverse {ζ : Sigs} {ℓ n k : Nat}
    (h : Expr ζ ℓ n) (xs : Fin k → Expr ζ ℓ n) :
    h.apps xs = applySpine h (List.ofFn xs).reverse := by
  induction k with
  | zero => simp [Expr.apps]
  | succ m ih =>
    rw [Expr.apps_last, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, applySpine, ih]

private def finPrefixSum {n : Nat} (f : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => finPrefixSum f k + if h : k < n then f ⟨k, h⟩ else 0

private theorem finPrefixSum_mono {n : Nat} (f : Fin n → Nat) {a b : Nat} (h : a ≤ b) :
    finPrefixSum f a ≤ finPrefixSum f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [finPrefixSum]; omega

private theorem finPrefixSum_succ_shift {n : Nat} (f : Fin (n + 1) → Nat) :
    ∀ k, k ≤ n → finPrefixSum f (k + 1) = f 0 + finPrefixSum (fun i : Fin n => f i.succ) k
  | 0, _ => by simp [finPrefixSum]
  | k + 1, hk => by
    have ih := finPrefixSum_succ_shift f k (by omega)
    have h1 : finPrefixSum f (k + 1 + 1) = finPrefixSum f (k + 1) + f ⟨k + 1, by omega⟩ := by
      simp [finPrefixSum, show k + 1 < n + 1 by omega]
    have h2 : finPrefixSum (fun i : Fin n => f i.succ) (k + 1) =
        finPrefixSum (fun i : Fin n => f i.succ) k + f ⟨k + 1, by omega⟩ := by
      simp [finPrefixSum, show k < n by omega]
    omega

private theorem finPrefixSum_eq_sum {n : Nat} (f : Fin n → Nat) :
    finPrefixSum f n = Fin.sum f := by
  induction n with
  | zero => simp [finPrefixSum]
  | succ n ih =>
    rw [finPrefixSum_succ_shift f n le_rfl, ih (fun i => f i.succ), Fin.sum_succ]

private theorem encodeSigma_val {n : Nat} (f : Fin n → Nat) (i : Fin n) (j : Fin (f i)) :
    (Fin.encodeSigma f ⟨i, j⟩).val = finPrefixSum f i.val + j.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    match i with
    | ⟨0, _⟩ => simp [Fin.encodeSigma, finPrefixSum]
    | ⟨i + 1, hi⟩ =>
      have hih := ih (fun p => f p.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j
      have hsh := finPrefixSum_succ_shift f i (by omega)
      simp only [Fin.encodeSigma, hih, hsh]
      omega

private theorem primaryMinorOffset_eq_prefixSum (ι : IndSig) :
    ∀ k, ι.primaryMinorOffset k = finPrefixSum ι.nctors k
  | 0 => rfl
  | k + 1 => by simp [IndSig.primaryMinorOffset, finPrefixSum, primaryMinorOffset_eq_prefixSum ι k]

private theorem primaryMinorOffset_nsorts_eq (ι : IndSig) :
    ι.primaryMinorOffset ι.nsorts = Fin.sum ι.nctors := by
  rw [primaryMinorOffset_eq_prefixSum, finPrefixSum_eq_sum]

private theorem auxMinorOffset_eq_prefixSum (ι : IndSig) :
    ∀ k, ι.auxMinorOffset k = Fin.sum ι.nctors + finPrefixSum ι.auxNctors k
  | 0 => by simp [IndSig.auxMinorOffset, finPrefixSum, primaryMinorOffset_nsorts_eq]
  | k + 1 => by
    simp [IndSig.auxMinorOffset, finPrefixSum, auxMinorOffset_eq_prefixSum ι k]; omega

theorem minorCount_eq_finSum (ι : IndSig) :
    ι.minorCount = Fin.sum ι.nctors + Fin.sum ι.auxNctors := by
  change ι.auxMinorOffset ι.nnested = _
  rw [auxMinorOffset_eq_prefixSum, finPrefixSum_eq_sum]

theorem recrBinder_case_resolve_val (ι : IndSig) (s t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (IndSig.RecrBinder.case (s := s) t c).resolve.val =
      ι.nparams + ι.motiveCount + ι.minorIdx t c := by
  cases t with
  | inl t =>
    simp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.motiveCount,
      IndSig.minorIdx, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
      encodeSigma_val, primaryMinorOffset_eq_prefixSum]
    omega
  | inr a =>
    simp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.motiveCount,
      IndSig.minorIdx, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
      encodeSigma_val, auxMinorOffset_eq_prefixSum]
    omega

private theorem pi_wkClosed_apps_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ : Ctx ζ ℓ 0 (0 + k)) (ret : Expr ζ ℓ (0 + k))
    {f : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ) :
    E[Γ] ⊢ f.apps xs : ret.subst (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (fun v : Var 0 => xs ⟨v.val, by omega⟩) = Fin.elim0 := funext fun v => v.elim0
    rw [hsub, Expr.subst_closed]
    dsimp only [Ctx.pi, Tele.foldr, Expr.apps]
    exact hf
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last]
    have ⟨hΔ₀, ⟨u, ht⟩⟩ : E[Δ₀] ⊢ ok ∧ E[Δ₀] ⊢ t typ := by
      cases hTele with | snoc h1 h2 => exact ⟨h1, h2⟩
    have ⟨v, hret⟩ := hRet
    have hPiRet : E[Δ₀] ⊢ .forallE t ret typ := ⟨_, .forallEDF ht hret hret⟩
    have hxs0 : E[Γ] ⊢ (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) ⊣ Δ₀ := by
      intro w
      have hw := hxs w.castSucc
      have hget : Ctx.get w.castSucc (Δ₀.snoc t) = (Ctx.get w Δ₀).wk :=
        Ctx.get_castSucc Δ₀ t w
      rw [hget, Expr.wk_subst] at hw
      exact hw
    have hfn := ih (.forallE t ret) (fun p : Fin m => xs p.castSucc) hΔ₀ hPiRet hf hxs0
    dsimp only [Expr.subst] at hfn
    have hlast : E[Γ] ⊢ xs (Fin.last m) :
        t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) := by
      have hw := hxs (Fin.last (0 + m))
      rw [Ctx.get_last, Expr.wk_subst] at hw
      dsimp only at hw
      have h1 : xs ⟨(Fin.last (0 + m)).val, by omega⟩ = xs (Fin.last m) :=
        congrArg xs (Fin.ext (by dsimp only [Fin.last]; omega))
      rw [h1] at hw
      exact hw
    have ht_sub : E[Γ] ⊢ t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) : .sort u :=
      ht.substitution hxs0
    have hret_sub : E[Γ.snoc (t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))] ⊢
        ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc)) : .sort v :=
      hret.substitution (hxs0.lift ⟨u, ht⟩)
    have happ := Defeq.appDF ht_sub hret_sub hfn hlast (hret_sub.inst_congr hlast)
    have hinst : (ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))).inst
        (xs (Fin.last m)) = ret.subst (fun v : Var (0 + m + 1) => xs ⟨v.val, by omega⟩) := by
      rw [Expr.inst_subst_lift]
      congr 1; funext w
      cases w using Fin.lastCases with
      | last =>
        simp only [Subst.extend_last]; congr 1; apply Fin.ext; simp
      | cast w =>
        simp only [Subst.extend_castSucc]; congr 1
    rwa [hinst] at happ

theorem HeadSpec.term_apps_hasType {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (H : HeadSpec ζ ℓ) {xs : Fin H.arity → Expr ζ ℓ n}
    (hTele : E[H.tele] ⊢ ok) (hBody : E[H.tele] ⊢ H.body : H.ret)
    (hxs : E[Γ] ⊢ xs ⊣ H.tele) :
    E[Γ] ⊢ H.term.wkClosed.apps xs : H.ret.subst xs := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + H.arity) (Δ : Ctx ζ ℓ 0 m)
      (body ret : Expr ζ ℓ m),
      E[Δ] ⊢ ok → E[Δ] ⊢ body : ret →
      E[Γ] ⊢ (fun v : Var m => xs ⟨v.val, by omega⟩) ⊣ Δ →
      E[Γ] ⊢ (Δ.lam body).wkClosed.apps xs : ret.subst (fun v : Var m => xs ⟨v.val, by omega⟩) := by
    rintro _ rfl Δ body ret hT hB hσ
    have hf : E[Γ] ⊢ (Δ.lam body).wkClosed : (Δ.pi ret).wkClosed :=
      (Ctx.lam_congr (Γ := .nil) (Δ := Δ) (by simpa using hT) (by simpa using hB)).wkClosed
    exact pi_wkClosed_apps_aux Δ ret xs hT hB.regular hf hσ
  have hxs' : E[Γ] ⊢ (fun v : Var H.arity => xs ⟨v.val, by omega⟩) ⊣ H.tele := hxs
  have hres := hgen H.arity (Nat.zero_add H.arity).symm H.tele H.body H.ret hTele hBody hxs'
  exact hres

theorem HeadSpec.body_defeq_apps {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (H : HeadSpec ζ ℓ) {xs : Fin H.arity → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hTele : E[H.tele] ⊢ ok) (hBody : E[H.tele] ⊢ H.body : H.ret)
    (hxs : E[Γ] ⊢ xs ⊣ H.tele)
    (ht : E[Γ] ⊢ H.body.subst xs : T) :
    E[Γ] ⊢ H.body.subst xs ≡ H.term.wkClosed.apps xs : T := by
  have happ := H.term_apps_hasType hTele hBody hxs
  have hbeta := H.term_saturate_defeq hE hΓ happ
  exact Defeq.retype hE hΓ hbeta.symm ht

/-! ### Theorem 1: `checkHeadValid_sound` -/

theorem checkHeadValid_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ ℓ₀ : Nat}
    {ρls : Array FLevel} {ls : Fin ℓ₀ → RawLevel ℓ} {kh : KHead}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hρls : ρls.size = ℓ₀)
    (hdρls : ∀ j : Fin ℓ₀, FLevel.Denotes (ρls[j.val]'(hρls.symm ▸ j.isLt)) (ls j))
    (hvalid : checkHeadValid kE ℓ ρls kh = true) :
    ∃ H₀ : HeadSpec ζ ℓ₀,
      KHead.Denotes E ℓ₀ kh H₀ ∧
      E[(H₀.instL fun j => ⟦ls j⟧).tele] ⊢ ok ∧
      E[(H₀.instL fun j => ⟦ls j⟧).tele] ⊢
        (H₀.instL fun j => ⟦ls j⟧).body : (H₀.instL fun j => ⟦ls j⟧).ret := by
  cases kh with
  | ind pos s fls =>
    cases hget : kE[pos]? with
    | none => simp [checkHeadValid, hget] at hvalid
    | some ent =>
      cases ent with
      | «inductive» kI =>
        simp only [checkHeadValid, hget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
        obtain ⟨⟨hs, hsz⟩, hlv⟩ := hvalid
        obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
        have hs' : s < ι.nsorts := by rw [← hden.indicesSize]; exact hs
        have hfls : fls.size = ι.nlevels := by rw [hsz, hden.nlevelsEq]
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hfls (hρls ▸ hlv)
        have hhd : KHead.Denotes E ℓ₀ (.ind pos s fls) (indHeadSpec E η ⟨s, hs'⟩ fun j => ⟦rls j⟧) :=
          .ind hs' hlu hfls hdrls
        have hspec : (indHeadSpec E η ⟨s, hs'⟩ fun j => ⟦rls j⟧).instL (fun i => ⟦ls i⟧) =
            indHeadSpec E η ⟨s, hs'⟩ fun j => ⟦(rls j){ls}⟧ :=
          (hhd.instL hρls hdρls).unique (.ind hs' hlu (by simpa using hfls)
            (fun j => by simp only [Array.getElem_map]; exact (hdrls j).inst hρls hdρls))
        refine ⟨_, hhd, ?_⟩
        rw [hspec]
        exact indHeadSpec_wf hE
      | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «def» _ _ _ _ | quot _ _ =>
        simp [checkHeadValid, hget] at hvalid
  | ctor pos s c fls =>
    cases hget : kE[pos]? with
    | none => simp [checkHeadValid, hget] at hvalid
    | some ent =>
      cases ent with
      | «inductive» kI =>
        simp only [checkHeadValid, hget, Bool.and_eq_true, beq_iff_eq] at hvalid
        obtain ⟨⟨hcs, hsz⟩, hlv⟩ := hvalid
        obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
        have hs' : s < ι.nsorts := by
          by_contra hge
          have hge' : kI.ctors.size ≤ s := by rw [hden.ctorsSize]; omega
          simp [Array.getElem?_eq_none hge'] at hcs
        have hc' : c < ι.nctors ⟨s, hs'⟩ := by
          have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs'
          rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some] at hcs
          by_contra hge
          have hge' : kI.ctors[s].size ≤ c := by rw [hden.ctorsRow ⟨s, hs'⟩]; omega
          simp [Array.getElem?_eq_none hge'] at hcs
        have hfls : fls.size = ι.nlevels := by rw [hsz, hden.nlevelsEq]
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hfls (hρls ▸ hlv)
        have hhd : KHead.Denotes E ℓ₀ (.ctor pos s c fls)
            (canonCtorHeadSpec E η ⟨s, hs'⟩ ⟨c, hc'⟩ fun j => ⟦rls j⟧) :=
          .ctor hs' hc' hlu hfls hdrls
        have hspec : (canonCtorHeadSpec E η ⟨s, hs'⟩ ⟨c, hc'⟩ fun j => ⟦rls j⟧).instL (fun i => ⟦ls i⟧) =
            canonCtorHeadSpec E η ⟨s, hs'⟩ ⟨c, hc'⟩ fun j => ⟦(rls j){ls}⟧ :=
          (hhd.instL hρls hdρls).unique (.ctor hs' hc' hlu (by simpa using hfls)
            (fun j => by simp only [Array.getElem_map]; exact (hdrls j).inst hρls hdρls))
        refine ⟨_, hhd, ?_⟩
        rw [hspec]
        exact canonCtorHeadSpec_wf hE
      | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «def» _ _ _ _ | quot _ _ =>
        simp [checkHeadValid, hget] at hvalid
  | recr pos sNat fls fl =>
    cases hget : kE[pos]? with
    | none => simp [checkHeadValid, hget] at hvalid
    | some ent =>
      cases ent with
      | «inductive» kI =>
        simp only [checkHeadValid, hget, Bool.and_eq_true, beq_iff_eq] at hvalid
        obtain ⟨⟨⟨⟨hsz, hlv⟩, hl⟩, hrecAl⟩, hsOk⟩ := hvalid
        obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
        have hfls : fls.size = ι.nlevels := by rw [hsz, hden.nlevelsEq]
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hfls (hρls ▸ hlv)
        obtain ⟨rl, hdrl⟩ := checkLevelValid_sound (hρls ▸ hl)
        have hsEx : ∃ s : ι.SortIdx, sNat = Sum.map Fin.val Fin.val s := by
          cases sNat with
          | inl s₀ =>
            have hs₀ : s₀ < ι.nsorts := by rw [← hden.indicesSize]; simpa using hsOk
            exact ⟨.inl ⟨s₀, hs₀⟩, rfl⟩
          | inr a =>
            have ha : a < ι.nnested := by rw [← hden.auxSize]; simpa using hsOk
            exact ⟨.inr ⟨a, ha⟩, rfl⟩
        obtain ⟨s, hsEq⟩ := hsEx
        have hhd : KHead.Denotes E ℓ₀ (.recr pos sNat fls fl)
            (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧) :=
          .recr hlu hsEq hfls hdrls hdrl
        have hallow : (E.get η).block.RecAllowed (fun j => ⟦(rls j){ls}⟧) ⟦rl{ls}⟧ :=
          KInductive.recAllowed_sound hden (by simp [hfls])
            (fun j => by simp only [Array.getElem_map]; exact (hdrls j).inst hρls hdρls)
            (hdrl.inst hρls hdρls) hrecAl
        have hspec : (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).instL (fun i => ⟦ls i⟧) =
            recrHeadSpec E η s (fun j => ⟦(rls j){ls}⟧) ⟦rl{ls}⟧ := by
          have hinst := hhd.instL hρls hdρls
          exact hinst.unique (.recr hlu hsEq (by simpa using hfls)
            (fun j => by simp only [Array.getElem_map]; exact (hdrls j).inst hρls hdρls)
            (hdrl.inst hρls hdρls))
        refine ⟨_, hhd, ?_⟩
        rw [hspec]
        exact recrHeadSpec_wf hE hallow
      | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «def» _ _ _ _ | quot _ _ =>
        simp [checkHeadValid, hget] at hvalid
  | quot pos kind fls =>
    cases hget : kE[pos]? with
    | none => simp [checkHeadValid, hget] at hvalid
    | some ent =>
      cases ent with
      | quot eqPos _ =>
        simp only [checkHeadValid, hget, Bool.and_eq_true, beq_iff_eq] at hvalid
        obtain ⟨hlv, hsz⟩ := hvalid
        obtain ⟨η, hlu, _⟩ := hkE.getQuot hget
        obtain ⟨rls', hdrls'⟩ := checkLevelsValid_sound rfl (hρls ▸ hlv)
        have hquotEx : ∃ (rls : List (RawLevel ℓ₀)) (H₀ : HeadSpec ζ ℓ₀) (hlen : fls.size = rls.length),
            (∀ (j : Nat) (hj : j < rls.length), FLevel.Denotes (fls[j]'(hlen.symm ▸ hj)) (rls[j]'hj)) ∧
            quotHeadSpec E η kind (rls.map Quotient.mk') = some H₀ := by
          cases kind with
          | lift =>
            simp only at hsz
            refine ⟨[rls' ⟨0, by omega⟩, rls' ⟨1, by omega⟩], _, by simp [hsz], fun j hj => ?_, rfl⟩
            match j, hj with
            | 0, _ => exact hdrls' ⟨0, by omega⟩
            | 1, _ => exact hdrls' ⟨1, by omega⟩
          | type | mk | ind =>
            simp only at hsz
            refine ⟨[rls' ⟨0, by omega⟩], _, by simp [hsz], fun j hj => ?_, rfl⟩
            match j, hj with
            | 0, _ => exact hdrls' ⟨0, by omega⟩
        obtain ⟨rls, H₀, hlen, hdrls, hH₀⟩ := hquotEx
        have hhd : KHead.Denotes E ℓ₀ (.quot pos kind fls) H₀ := .quot hlu hlen hdrls hH₀
        have hinst := hhd.instL hρls hdρls
        cases hinst with | quot _ _ _ hH' => exact ⟨_, hhd, quotHeadSpec_wf hE hH'⟩
      | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «def» _ _ _ _ | «inductive» _ =>
        simp [checkHeadValid, hget] at hvalid

/-! ### Theorem 2: `headTypeKExpr_denotes` -/

private theorem headTypeKExpr_ind_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos s : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {fls : Array FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hkE : KEnv.Denotes kE E) (hs : s < ι.nsorts)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hty : headTypeKExpr kE (.ind pos s fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).type := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hs
  simp only [headTypeKExpr, hget, Array.getElem?_eq_getElem hs_lt, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  refine ⟨ι.nlevels, rls, ((E.get η).block.params.pi (((E.get η).block.indices ⟨s, hs⟩).pi (.sort (E.get η).block.level))),
    hls, hdls, ?_, ?_⟩
  · obtain ⟨rl, hrl, hrlEq⟩ := hden.level
    rw [← hrlEq]
    exact kPiTele_denotes hden.params (kPiTele_denotes (hden.indices ⟨s, hs⟩) (.sort hrl))
  · unfold HeadSpec.type indHeadSpec Inductive.argTele
    rw [Ctx.pi_instL, Ctx.pi_instL, Expr.inst_sort, ← ctx_pi_append, ← Ctx.instL_append]

private theorem ctorHeadTeles_denotes {ζ : Sigs} {E : Env ζ} {pos s c : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block) :
    let hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
    let hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
    let kc := kI.ctors[s][c]
    let ordTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η Level.param .var
    let recTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η Level.param
      (fun p => (Expr.var p).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
      (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
      (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl
    KTele.Denotes E ι.nlevels ι.nparams (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
      (kc.ordinary.map (·.type)) ordTele ∧
    KTele.Denotes E ι.nlevels
      (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
      (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
      (Array.ofFn fun r : Fin kc.recursive.size =>
        (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r]).lift 0 r.val) recTele := by
  intro hs_lt hc_lt kc ordTele recTele
  have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
  have hnf : kc.ordinary.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := hcden.ordinarySize
  have hnr : kc.recursive.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hcden.recursiveSize
  refine ⟨?_, ?_⟩
  · refine ⟨by simp [hnf], fun j hj => ?_⟩
    have hj' : j < (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by omega
    simp only [Array.getElem_map, ordTele]
    unfold Ctor.ordinaryFieldTele
    rw [Ctor.ordinaryFieldTeleAux_entry (f := ⟨j, hj'⟩), Expr.instL_param]
    have hsub : Subst.liftN (Expr.var : Subst ζ ι.nlevels ι.nparams ι.nparams) j = Subst.id := by
      funext v; rw [subst_liftN_apply_bd]; split <;> simp [Subst.id]
      apply Fin.ext; dsimp; omega
    rw [hsub, Expr.subst_id]
    exact (hcden.ordinary ⟨j, hj'⟩).type
  · refine ⟨by simp [hnr], fun r hr => ?_⟩
    have hr' : r < (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := by omega
    simp only [Array.getElem_ofFn, recTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes (f := ⟨r, hr'⟩)]
    have hbase := kRecFieldTypeExpr_denotes_base hlu hden ⟨r, hr'⟩
    have hbase' : KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
        (kRecFieldTypeExpr pos kI kc.ordinary.size (kc.recursive[r]'(by omega)))
        (recFieldBaseType E η ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr'⟩) := by
      rw [hnf]; exact hbase
    have hwk := KExpr.lift0_denotes (d := r) hbase'
    have heq : recFieldBaseType E η ⟨s, hs⟩ ⟨c, hc⟩ ⟨r, hr'⟩ =
        (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive (Fin.castLE le_rfl ⟨r, hr'⟩)).instantiatedType
          (E.get η).block η Level.param
          (fun p => (Expr.var p).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
          (Fin.append (fun p => (Expr.var p).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
            (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)) := by
      change (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive ⟨r, hr'⟩).instantiatedType
          (E.get η).block η Level.param
          (fun p => Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields p)) Subst.id = _
      congr 1
      · funext p; simp [Expr.wkN_eq_rename, Ren.wkN]
      · funext v
        cases v using Fin.addCases with
        | left p => simp [Fin.append_left, Subst.id, Expr.wkN_eq_rename, Ren.wkN]
        | right f => simp [Fin.append_right, Subst.id, Expr.boundVars]
    rw [heq] at hwk
    exact hwk

private theorem headTypeKExpr_ctor_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos s c : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {fls : Array FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hkE : KEnv.Denotes kE E) (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hty : headTypeKExpr kE (.ctor pos s c fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).type := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
  simp only [headTypeKExpr, hget, Array.getElem?_eq_getElem hs_lt, Option.bind_some,
    Array.getElem?_eq_getElem hc_lt, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  set kc := kI.ctors[s][c]
  have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnf : kc.ordinary.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := hcden.ordinarySize
  have hnr : kc.recursive.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hcden.recursiveSize
  obtain ⟨hordDen, hrecDen⟩ := ctorHeadTeles_denotes hs hc hlu hden
  let ordTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η Level.param .var
  let recTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η Level.param
    (fun p => (Expr.var p).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
    (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
    (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl
  let ret' : Expr ζ ι.nlevels (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) :=
    .ind η ⟨s, hs⟩ Level.param
      (fun p => .var ⟨p.val, by omega⟩)
      (fun i => (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
  have hretDen : KExpr.Denotes E ι.nlevels
      (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
      (KExpr.ind pos s (FLevel.params kI.nlevels)
        (kBlockVars (kc.ordinary.size + kc.recursive.size) kI.params.size)
        (kc.targetIndices.map (·.lift 0 kc.recursive.size))) ret' := by
    refine .ind hs hlu (by simp [hden.nlevelsEq])
      (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
      (by simp [kBlockVars, hnp])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (base := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (count := ι.nparams) (by omega) p
        have hidx : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields -
            ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) - ι.nparams + p.val = p.val := by omega
        simpa [hnp, hnf, hnr, hidx] using h)
      (by rw [Array.size_map, hcden.targetSize])
      (fun i => by
        simp only [Array.getElem_map, hnr]
        exact KExpr.lift0_denotes (d := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) (hcden.targetIndices i))
  refine ⟨ι.nlevels, rls, (E.get η).block.params.pi (ordTele.pi (recTele.pi ret')), hls, hdls,
    kPiTele_denotes hden.params (kPiTele_denotes hordDen (kPiTele_denotes hrecDen hretDen)), ?_⟩
  unfold HeadSpec.type canonCtorHeadSpec ctorHeadSpec
  rw [Ctx.pi_instL, Ctx.pi_instL, Ctx.pi_instL, ctx_pi_append]
  congr 1
  have hcast : ∀ {a b b' : Nat} (h : b = b') (Δ : Ctx ζ ℓ a b) (e₁ : Expr ζ ℓ b) (e₂ : Expr ζ ℓ b'),
      e₁ ≍ e₂ → Ctx.pi e₂ (Δ.castEnd h) = Ctx.pi e₁ Δ := by
    rintro a b _ rfl Δ e₁ e₂ he; cases eq_of_heq he; rfl
  have hft : (ordTele ++ recTele){fun j => (⟦rls j⟧ : Level ℓ)} =
      ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η (fun j => ⟦rls j⟧) .var := by
    change (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η Level.param .var){fun j => (⟦rls j⟧ : Level ℓ)} = _
    rw [Ctor.fieldTele_instL]; simp [InstLevel.inst_tuple, Level.inst_param]
  rw [← ctx_pi_append, ← Ctx.instL_append, hft]
  symm
  refine hcast (Nat.add_assoc ..) _ (ret'{fun j => ⟦rls j⟧}) _ ?_
  simp only [ret', Expr.inst_ind, InstLevel.inst_tuple, Level.inst_param, Expr.inst_var,
    Expr.wkN_instL, Perm.id]
  have hadd : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields =
      ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) :=
    Nat.add_assoc ..
  have hps : (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))) ≍
      (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)))) :=
    Function.hfunext rfl fun p₁ p₂ hp => by
      cases eq_of_heq hp
      exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 rfl))
  have his : (fun i : Fin (ι.nindices ⟨s, hs⟩) =>
      ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i){fun j => (⟦rls j⟧ : Level ℓ)}).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) ≍
      (fun i : Fin (ι.nindices ⟨s, hs⟩) =>
        ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => (⟦rls j⟧ : Level ℓ))
          (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))))
          (fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields => (Expr.var ⟨ι.nparams + f.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)))) i) :=
    Function.hfunext rfl fun i₁ i₂ hi => by
      cases eq_of_heq hi
      simp only [Ctor.targetIndex, Expr.wkN_eq_rename, ← Expr.subst_vars]
      have hsub : (fun v : Var (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields) =>
          (Expr.var (Ren.wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields v) : Expr ζ ℓ (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))) ≍
          (Fin.append (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))))
            (fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields => .var ⟨ι.nparams + f.val, by omega⟩)) :=
        Function.hfunext rfl fun v₁ v₂ hv => by
          cases eq_of_heq hv
          cases v₁ using Fin.addCases with
          | left p =>
            simp only [Fin.append_left, Ren.wkN]
            exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 rfl))
          | right f =>
            simp only [Fin.append_right, Ren.wkN]
            exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 rfl))
      exact congr(Expr.subst (n := $hadd) $hsub $rfl)
  exact congr(Expr.ind (n := $hadd) $rfl $rfl $rfl $hps $his)

private theorem kRecrPrimaryCaseTys_denotes {ζ : Sigs} {E : Env ζ} {pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block) :
    KTele.Denotes E (ι.nlevels + 1) ι.motivesEnd (ι.motivesEnd + Fin.sum ι.nctors)
      (kRecrPrimaryCaseTys pos kI)
      (E.primaryCaseBinders η (fun j : Fin ι.nlevels => Level.param j.castSucc)) := by
  have hns : kI.nsorts = ι.nsorts := hden.nsorts_eq
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hStep : ∀ (m : Nat) (hm : m ≤ ι.nsorts),
      let arr := (List.range m).foldl (fun acc s₀ =>
        match kI.ctors[s₀]? with
        | some cs =>
          (List.range cs.size).foldl (fun acc c =>
            let caseIdx := acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kPrimaryCaseFnTypeExpr pos s₀ c kI).instSubst (FLevel.params kI.nlevels) sub 0))
            acc
        | none => acc) #[]
      arr.size = ι.primaryMinorOffset m ∧
      ∀ (j : Nat) (hj : j < arr.size) (hj' : j < Fin.sum ι.nctors),
        KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + j) (arr[j]'hj)
          ((E.primaryCaseBinders η (fun p : Fin ι.nlevels => Level.param p.castSucc)).entry
            (Nat.le_add_right _ _) (by omega)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, fun _ hj _ => by simp at hj⟩
    | succ s ih =>
      intro hs
      have hs_lt : s < ι.nsorts := by omega
      have hs_kt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs_lt
      have hcs_sz : kI.ctors[s].size = ι.nctors ⟨s, hs_lt⟩ := hden.ctorsRow ⟨s, hs_lt⟩
      obtain ⟨hszPrev, hdenPrev⟩ := ih (by omega)
      set prev := (List.range s).foldl (fun acc s₀ =>
        match kI.ctors[s₀]? with
        | some cs =>
          (List.range cs.size).foldl (fun acc c =>
            let caseIdx := acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kPrimaryCaseFnTypeExpr pos s₀ c kI).instSubst (FLevel.params kI.nlevels) sub 0))
            acc
        | none => acc) #[]
      have hInner : ∀ (c : Nat) (hc : c ≤ kI.ctors[s].size),
          let arr := (List.range c).foldl (fun acc c₀ =>
            let caseIdx := acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kPrimaryCaseFnTypeExpr pos s c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
            prev
          arr.size = prev.size + c ∧
          ∀ (j : Nat) (hj : j < arr.size) (hj' : j < Fin.sum ι.nctors),
            KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + j) (arr[j]'hj)
              ((E.primaryCaseBinders η (fun p : Fin ι.nlevels => Level.param p.castSucc)).entry
                (Nat.le_add_right _ _) (by omega)) := by
        intro c
        induction c with
        | zero => intro _; exact ⟨by simp, fun j hj hj' => hdenPrev j hj hj'⟩
        | succ c ihc =>
          intro hc
          obtain ⟨hszC, hdenC⟩ := ihc (by omega)
          set cur := (List.range c).foldl (fun acc c₀ =>
            let caseIdx := acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kPrimaryCaseFnTypeExpr pos s c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
            prev
          have hstep : (List.range (c + 1)).foldl (fun acc c₀ =>
              let caseIdx := acc.size
              let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
              acc.push ((kPrimaryCaseFnTypeExpr pos s c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
              prev = cur.push ((kPrimaryCaseFnTypeExpr pos s c kI).instSubst (FLevel.params kI.nlevels)
                (kBlockVars cur.size kI.motiveCount ++ kBlockVars (cur.size + kI.motiveCount) kI.params.size) 0) := by
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep]
          refine ⟨by simp [hszC]; omega, fun j hj hj' => ?_⟩
          by_cases hlt : j < cur.size
          · rw [Array.getElem_push_lt hlt]; exact hdenC j hlt hj'
          · have hjeq : j = cur.size := by simp at hj; omega
            subst hjeq
            rw [Array.getElem_push_eq]
            have hc_fin : c < ι.nctors ⟨s, hs_lt⟩ := by omega
            have htag_lt : cur.size < Fin.sum ι.nctors := hj'
            have hdec : Fin.decodeSigma ι.nctors ⟨cur.size, htag_lt⟩ = ⟨⟨s, hs_lt⟩, ⟨c, hc_fin⟩⟩ := by
              have henc : Fin.encodeSigma ι.nctors ⟨⟨s, hs_lt⟩, ⟨c, hc_fin⟩⟩ = ⟨cur.size, htag_lt⟩ := by
                apply Fin.ext
                rw [encodeSigma_val, ← primaryMinorOffset_eq_prefixSum]
                simp [hszC, hszPrev]
              rw [← henc, Fin.decodeSigma_encodeSigma]
            simp only [Env.primaryCaseBinders, Ctx.entry_ofTypes (f := ⟨cur.size, htag_lt⟩)]
            rw [hdec]
            let ps : Fin ι.nparams → Expr ζ ι.nlevels (ι.motivesEnd + cur.size) :=
              fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
            let ms : ι.SortIdx → Expr ζ ι.nlevels (ι.motivesEnd + cur.size) :=
              fun t => .var ⟨ι.nparams + ι.motiveIdx t, by
                have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩
            obtain ⟨e', hde', heq⟩ := kPrimaryCaseFnTypeExpr_spec hlu hden ⟨s, hs_lt⟩ ⟨c, hc_fin⟩
              Level.param ps ms
            have hsubSz : (kBlockVars cur.size kI.motiveCount ++
                kBlockVars (cur.size + kI.motiveCount) kI.params.size).size = ι.motiveCount + ι.nparams := by
              simp [kBlockVars, hnm, hnp]
            have hsubDen : ∀ i : Fin (ι.motiveCount + ι.nparams),
                KExpr.Denotes E ι.nlevels (ι.motivesEnd + cur.size)
                  ((kBlockVars cur.size kI.motiveCount ++
                    kBlockVars (cur.size + kI.motiveCount) kI.params.size)[i.val]'(by omega))
                  (Fin.append (flattenMotives ms) ps i) := by
              intro i
              cases i using Fin.addCases with
              | left m =>
                rw [Fin.append_left, Array.getElem_append_left (by simp [kBlockVars, hnm])]
                have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels) (k := ι.motivesEnd + cur.size)
                  (base := cur.size) (count := ι.motiveCount)
                  (by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega) m
                have hval : flattenMotives ms m = .var ⟨ι.nparams + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ := by
                  unfold flattenMotives
                  split
                  · simp [ms, IndSig.motiveIdx]
                  · simp only [ms, IndSig.motiveIdx]; congr 1; apply Fin.ext; dsimp; omega
                have hidx : (⟨ι.motivesEnd + cur.size - cur.size - ι.motiveCount + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ : Var (ι.motivesEnd + cur.size)) =
                    ⟨ι.nparams + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ := by
                  apply Fin.ext; dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega
                rw [hval, ← hidx]; simpa [hnm] using h
              | right p =>
                rw [Fin.append_right, Array.getElem_append_right (by simp [kBlockVars, hnm])]
                have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels) (k := ι.motivesEnd + cur.size)
                  (base := cur.size + ι.motiveCount) (count := ι.nparams)
                  (by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega) p
                have hidx : (⟨ι.motivesEnd + cur.size - (cur.size + ι.motiveCount) - ι.nparams + p.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ : Var (ι.motivesEnd + cur.size)) =
                    ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩ := by
                  apply Fin.ext; dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega
                have hgetR : (kBlockVars (cur.size + kI.motiveCount) kI.params.size)[(Fin.natAdd ι.motiveCount p).val - (kBlockVars cur.size kI.motiveCount).size]'(by simp [kBlockVars, hnm, hnp]) =
                    (kBlockVars (cur.size + ι.motiveCount) ι.nparams)[p.val]'(by simp [kBlockVars]) := by
                  simp only [hnm, hnp]; congr 1; simp [kBlockVars]
                rw [hgetR]; rw [hidx] at h; exact h
            have hinst := KExpr.instSubst_denotes (ℓ₁ := ι.nlevels) (fls := FLevel.params kI.nlevels)
              (by simp [hden.nlevelsEq])
              (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
              hsubSz hsubDen (c := 0) hde'
            have hinst' : KExpr.Denotes E ι.nlevels (ι.motivesEnd + cur.size)
                ((kPrimaryCaseFnTypeExpr pos s c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars cur.size kI.motiveCount ++ kBlockVars (cur.size + kI.motiveCount) kI.params.size) 0)
                (E.allCaseFnType η Level.param ps ms (.inl ⟨s, hs_lt⟩) ⟨c, hc_fin⟩) := by
              rw [← heq]
              exact hinst
            have hwk : KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + cur.size)
                ((kPrimaryCaseFnTypeExpr pos s c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars cur.size kI.motiveCount ++ kBlockVars (cur.size + kI.motiveCount) kI.params.size) 0)
                ((E.allCaseFnType η Level.param ps ms (.inl ⟨s, hs_lt⟩) ⟨c, hc_fin⟩){fun j : Fin ι.nlevels => Level.param j.castSucc}) :=
              hinst'.wkLevel
            rw [Env.allCaseFnType_instL] at hwk
            have hEq : E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                (fun p => (Expr.var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩ : Expr ζ (ι.nlevels + 1) (ι.motivesEnd + cur.size)))
                (fun t => (Expr.var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ : Expr ζ (ι.nlevels + 1) (ι.motivesEnd + cur.size)))
                (.inl ⟨s, hs_lt⟩) ⟨c, hc_fin⟩ =
                (E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                  (fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested))
                  (fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
                       | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts)))
                  (.inl ⟨s, hs_lt⟩) ⟨c, hc_fin⟩).wkN cur.size := by
              rw [Env.allCaseFnType_wkN]
              congr 1
              · funext p; rw [expr_wkN_var]; rfl
              · funext t
                cases t with
                | inl t =>
                  rw [expr_wkN_var]; rfl
                | inr a =>
                  rw [expr_wkN_var]; congr 1; apply Fin.ext
                  simp only [IndSig.motiveIdx, Fin.val_castAdd, Fin.val_natAdd]; omega
            have hwk' : KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + cur.size)
                ((kPrimaryCaseFnTypeExpr pos s c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars cur.size kI.motiveCount ++ kBlockVars (cur.size + kI.motiveCount) kI.params.size) 0)
                (E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                  (fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩)
                  (fun t => .var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩)
                  (.inl ⟨s, hs_lt⟩) ⟨c, hc_fin⟩) := by
              have hmsInst : ms{fun j : Fin ι.nlevels => Level.param j.castSucc} =
                  fun t => .var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ :=
                funext fun t => by simp [ms, InstLevel.inst]
              rw [hmsInst] at hwk
              simpa only [InstLevel.inst_tuple, Level.inst_param, Expr.inst_var, ps] using hwk
            rw [hEq] at hwk'
            exact hwk'
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Array.getElem?_eq_getElem hs_kt]
      obtain ⟨hsz', hden'⟩ := hInner kI.ctors[s].size le_rfl
      refine ⟨?_, hden'⟩
      rw [hsz', hszPrev, hcs_sz, primaryMinorOffset_succ_lt ι hs_lt]
  obtain ⟨hsz, hdenAll⟩ := hStep ι.nsorts le_rfl
  have hfoldEq : kRecrPrimaryCaseTys pos kI = (List.range ι.nsorts).foldl (fun acc s₀ =>
      match kI.ctors[s₀]? with
      | some cs =>
        (List.range cs.size).foldl (fun acc c =>
          let caseIdx := acc.size
          let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
          acc.push ((kPrimaryCaseFnTypeExpr pos s₀ c kI).instSubst (FLevel.params kI.nlevels) sub 0))
          acc
      | none => acc) #[] := by
    unfold kRecrPrimaryCaseTys; rw [hns]; rfl
  rw [hfoldEq]
  refine ⟨by rw [hsz, primaryMinorOffset_nsorts_eq]; omega, fun j hj => ?_⟩
  exact hdenAll j (by rw [hsz, primaryMinorOffset_nsorts_eq]; omega) (by omega)

private theorem kRecrAuxCaseTys_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hkE : KEnv.Denotes kE E) (hden : KInductive.Denotes E η kI (E.get η).block) :
    KTele.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors) ι.casesEnd
      (kRecrAuxCaseTys kE pos kI)
      (E.auxCaseBinders η (fun j : Fin ι.nlevels => Level.param j.castSucc)) := by
  have hnn : kI.nnested = ι.nnested := hden.nnested_eq
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hbase : kI.primaryMinorOffset kI.nsorts = Fin.sum ι.nctors := by
    rw [hden.nsorts_eq, hden.primaryMinorOffset_eq _ le_rfl, primaryMinorOffset_nsorts_eq]
  have hStep : ∀ (m : Nat) (hm : m ≤ ι.nnested),
      let arr := (List.range m).foldl (fun acc a =>
        match kI.auxSorts[a]? with
        | some kaux =>
          (List.range kaux.ctors.size).foldl (fun acc c =>
            let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels) sub 0))
            acc
        | none => acc) #[]
      arr.size = finPrefixSum ι.auxNctors m ∧
      ∀ (j : Nat) (hj : j < arr.size) (hj' : j < Fin.sum ι.auxNctors),
        KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + j) (arr[j]'hj)
          ((E.auxCaseBinders η (fun p : Fin ι.nlevels => Level.param p.castSucc)).entry
            (Nat.le_add_right _ _) (by dsimp [IndSig.casesEnd]; omega)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, fun _ hj _ => by simp at hj⟩
    | succ a ih =>
      intro ha
      have ha_lt : a < ι.nnested := by omega
      have ha_kt : a < kI.auxSorts.size := by rw [hden.auxSize]; exact ha_lt
      have hcs_sz : (kI.auxSorts[a]).ctors.size = ι.auxNctors ⟨a, ha_lt⟩ := (hden.auxSorts ⟨a, ha_lt⟩).ctorsSize
      obtain ⟨hszPrev, hdenPrev⟩ := ih (by omega)
      set prev := (List.range a).foldl (fun acc a₀ =>
        match kI.auxSorts[a₀]? with
        | some kaux =>
          (List.range kaux.ctors.size).foldl (fun acc c =>
            let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kAuxCaseFnTypeExpr kE pos a₀ c kI).instSubst (FLevel.params kI.nlevels) sub 0))
            acc
        | none => acc) #[]
      have hInner : ∀ (c : Nat) (hc : c ≤ (kI.auxSorts[a]).ctors.size),
          let arr := (List.range c).foldl (fun acc c₀ =>
            let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kAuxCaseFnTypeExpr kE pos a c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
            prev
          arr.size = prev.size + c ∧
          ∀ (j : Nat) (hj : j < arr.size) (hj' : j < Fin.sum ι.auxNctors),
            KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + j) (arr[j]'hj)
              ((E.auxCaseBinders η (fun p : Fin ι.nlevels => Level.param p.castSucc)).entry
                (Nat.le_add_right _ _) (by dsimp [IndSig.casesEnd]; omega)) := by
        intro c
        induction c with
        | zero => intro _; exact ⟨by simp, fun j hj hj' => hdenPrev j hj hj'⟩
        | succ c ihc =>
          intro hc
          obtain ⟨hszC, hdenC⟩ := ihc (by omega)
          set cur := (List.range c).foldl (fun acc c₀ =>
            let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
            let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
            acc.push ((kAuxCaseFnTypeExpr kE pos a c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
            prev
          have hstep : (List.range (c + 1)).foldl (fun acc c₀ =>
              let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
              let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
              acc.push ((kAuxCaseFnTypeExpr kE pos a c₀ kI).instSubst (FLevel.params kI.nlevels) sub 0))
              prev = cur.push ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels)
                (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                  kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size) 0) := by
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep]
          refine ⟨by simp [hszC]; omega, fun j hj hj' => ?_⟩
          by_cases hlt : j < cur.size
          · rw [Array.getElem_push_lt hlt]; exact hdenC j hlt hj'
          · have hjeq : j = cur.size := by simp at hj; omega
            subst hjeq
            rw [Array.getElem_push_eq]
            have hc_fin : c < ι.auxNctors ⟨a, ha_lt⟩ := by omega
            have htag_lt : cur.size < Fin.sum ι.auxNctors := hj'
            have hdec : Fin.decodeSigma ι.auxNctors ⟨cur.size, htag_lt⟩ = ⟨⟨a, ha_lt⟩, ⟨c, hc_fin⟩⟩ := by
              have henc : Fin.encodeSigma ι.auxNctors ⟨⟨a, ha_lt⟩, ⟨c, hc_fin⟩⟩ = ⟨cur.size, htag_lt⟩ := by
                apply Fin.ext
                rw [encodeSigma_val]
                simp [hszC, hszPrev]
              rw [← henc, Fin.decodeSigma_encodeSigma]
            simp only [Env.auxCaseBinders, Ctx.entry_ofTypes (f := ⟨cur.size, htag_lt⟩)]
            rw [hdec]
            let ps : Fin ι.nparams → Expr ζ ι.nlevels (ι.motivesEnd + Fin.sum ι.nctors + cur.size) :=
              fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
            let ms : ι.SortIdx → Expr ζ ι.nlevels (ι.motivesEnd + Fin.sum ι.nctors + cur.size) :=
              fun t => .var ⟨ι.nparams + ι.motiveIdx t, by
                have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩
            obtain ⟨e', hde', heq⟩ := kAuxCaseFnTypeExpr_spec (pos := pos) hkE hden ⟨a, ha_lt⟩ ⟨c, hc_fin⟩
              Level.param ps ms
            have hsubSz : (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size).size =
                ι.motiveCount + ι.nparams := by
              simp [kBlockVars, hnm, hnp]
            have hsubDen : ∀ i : Fin (ι.motiveCount + ι.nparams),
                KExpr.Denotes E ι.nlevels (ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                  ((kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                    kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size)[i.val]'(by omega))
                  (Fin.append (flattenMotives ms) ps i) := by
              intro i
              cases i using Fin.addCases with
              | left m =>
                rw [Fin.append_left, Array.getElem_append_left (by simp [kBlockVars, hnm])]
                have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
                  (k := ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                  (base := Fin.sum ι.nctors + cur.size) (count := ι.motiveCount)
                  (by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega) m
                have hval : flattenMotives ms m = .var ⟨ι.nparams + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ := by
                  unfold flattenMotives
                  split
                  · simp [ms, IndSig.motiveIdx]
                  · simp only [ms, IndSig.motiveIdx]; congr 1; apply Fin.ext; dsimp; omega
                have hidx : (⟨ι.motivesEnd + Fin.sum ι.nctors + cur.size - (Fin.sum ι.nctors + cur.size) - ι.motiveCount + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ : Var (ι.motivesEnd + Fin.sum ι.nctors + cur.size)) =
                    ⟨ι.nparams + m.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ := by
                  apply Fin.ext; dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega
                rw [hval, ← hidx]; simpa [hbase, hnm] using h
              | right p =>
                rw [Fin.append_right, Array.getElem_append_right (by simp [kBlockVars, hnm])]
                have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
                  (k := ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                  (base := Fin.sum ι.nctors + cur.size + ι.motiveCount) (count := ι.nparams)
                  (by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega) p
                have hidx : (⟨ι.motivesEnd + Fin.sum ι.nctors + cur.size - (Fin.sum ι.nctors + cur.size + ι.motiveCount) - ι.nparams + p.val, by dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega⟩ : Var (ι.motivesEnd + Fin.sum ι.nctors + cur.size)) =
                    ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩ := by
                  apply Fin.ext; dsimp [IndSig.motivesEnd, IndSig.motiveCount]; omega
                have hgetR : (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size)[(Fin.natAdd ι.motiveCount p).val - (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount).size]'(by simp [kBlockVars, hnm, hnp]) =
                    (kBlockVars (Fin.sum ι.nctors + cur.size + ι.motiveCount) ι.nparams)[p.val]'(by simp [kBlockVars]) := by
                  simp only [hbase, hnm, hnp]; congr 1; simp [kBlockVars]
                rw [hgetR]; rw [hidx] at h; exact h
            have hinst := KExpr.instSubst_denotes (ℓ₁ := ι.nlevels) (fls := FLevel.params kI.nlevels)
              (by simp [hden.nlevelsEq])
              (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
              hsubSz hsubDen (c := 0) hde'
            have hinst' : KExpr.Denotes E ι.nlevels (ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                    kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size) 0)
                (E.allCaseFnType η Level.param ps ms (.inr ⟨a, ha_lt⟩) ⟨c, hc_fin⟩) := by
              rw [← heq]
              exact hinst
            have hwk : KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                    kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size) 0)
                ((E.allCaseFnType η Level.param ps ms (.inr ⟨a, ha_lt⟩) ⟨c, hc_fin⟩){fun j : Fin ι.nlevels => Level.param j.castSucc}) :=
              hinst'.wkLevel
            rw [Env.allCaseFnType_instL] at hwk
            have hEq : E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                (fun p => (Expr.var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩ : Expr ζ (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + cur.size)))
                (fun t => (Expr.var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ : Expr ζ (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + cur.size)))
                (.inr ⟨a, ha_lt⟩) ⟨c, hc_fin⟩ =
                (E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                  (fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)))
                  (fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
                       | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors)))
                  (.inr ⟨a, ha_lt⟩) ⟨c, hc_fin⟩).wkN cur.size := by
              rw [Env.allCaseFnType_wkN]
              congr 1
              · funext p; rw [expr_wkN_var]; rfl
              · funext t
                cases t with
                | inl t =>
                  rw [expr_wkN_var]; rfl
                | inr b =>
                  rw [expr_wkN_var]; congr 1; apply Fin.ext
                  simp only [IndSig.motiveIdx, Fin.val_castAdd, Fin.val_natAdd]; omega
            have hwk' : KExpr.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors + cur.size)
                ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels)
                  (kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size) kI.motiveCount ++
                    kBlockVars (kI.primaryMinorOffset kI.nsorts + cur.size + kI.motiveCount) kI.params.size) 0)
                (E.allCaseFnType η (fun p : Fin ι.nlevels => Level.param p.castSucc)
                  (fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩)
                  (fun t => .var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩)
                  (.inr ⟨a, ha_lt⟩) ⟨c, hc_fin⟩) := by
              have hmsInst : ms{fun j : Fin ι.nlevels => Level.param j.castSucc} =
                  fun t => .var ⟨ι.nparams + ι.motiveIdx t, by have := ι.motiveIdx_lt t; dsimp [IndSig.motivesEnd, IndSig.motiveCount] at *; omega⟩ :=
                funext fun t => by simp [ms, InstLevel.inst]
              rw [hmsInst] at hwk
              simpa only [InstLevel.inst_tuple, Level.inst_param, Expr.inst_var, ps] using hwk
            rw [hEq] at hwk'
            exact hwk'
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Array.getElem?_eq_getElem ha_kt]
      obtain ⟨hsz', hden'⟩ := hInner (kI.auxSorts[a]).ctors.size le_rfl
      refine ⟨?_, hden'⟩
      rw [hsz', hszPrev, hcs_sz]; simp [finPrefixSum, ha_lt]
  obtain ⟨hsz, hdenAll⟩ := hStep ι.nnested le_rfl
  have hfoldEq : kRecrAuxCaseTys kE pos kI = (List.range ι.nnested).foldl (fun acc a =>
      match kI.auxSorts[a]? with
      | some kaux =>
        (List.range kaux.ctors.size).foldl (fun acc c =>
          let caseIdx := kI.primaryMinorOffset kI.nsorts + acc.size
          let sub := kBlockVars caseIdx kI.motiveCount ++ kBlockVars (caseIdx + kI.motiveCount) kI.params.size
          acc.push ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels) sub 0))
          acc
      | none => acc) #[] := by
    unfold kRecrAuxCaseTys; rw [hnn]; rfl
  rw [hfoldEq]
  refine ⟨by rw [hsz, finPrefixSum_eq_sum]; dsimp [IndSig.casesEnd]; omega, fun j hj => ?_⟩
  exact hdenAll j (by rw [hsz, finPrefixSum_eq_sum]; dsimp [IndSig.casesEnd] at hj; omega) (by dsimp [IndSig.casesEnd] at hj; omega)

private theorem recrHeadTeles_majDen {ζ : Sigs} {E : Env ζ} {pos : Nat}
    {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {kI : KInductive} {idxTys : Array KExpr}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hs : sNat = Sum.map Fin.val Fin.val s)
    (hnidx : idxTys.size = ι.allNindices s) :
    let liftLvl : Fin ι.nlevels → Level (ι.nlevels + 1) := fun j => Level.param j.castSucc
    let psCases : Fin ι.nparams → Expr ζ (ι.nlevels + 1) ι.casesEnd :=
      fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.allNindices s)
      (kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
        (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)
        (kBlockVars 0 idxTys.size))
      ((E.get η).block.sortType η s liftLvl
        (fun p => (psCases p).wkN (ι.allNindices s))
        (fun i => .var ⟨ι.casesEnd + i.val, by omega⟩)) := by
  intro liftLvl psCases
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hnmin : kI.minorCount = ι.minorCount := hden.minorCount_eq
  have hcasesEq : ι.casesEnd = ι.nparams + ι.motiveCount + ι.minorCount := by
    have := minorCount_eq_finSum ι
    dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
  cases s with
  | inl s₀ =>
    simp only [Sum.map_inl] at hs; subst hs
    simp only [kSortTypeExpr, Inductive.sortType_inl]
    refine .ind s₀.isLt hlu (by simp [hden.nlevelsEq])
      (fun j => by simp only [FLevel.params, Array.getElem_ofFn]; exact .param (Nat.lt_succ_of_lt j.isLt))
      (by simp [kBlockVars, hnp])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.casesEnd + ι.nindices s₀)
          (base := ι.motiveCount + ι.minorCount + ι.nindices s₀) (count := ι.nparams)
          (by rw [hcasesEq]; omega) p
        have hidx : ι.casesEnd + ι.nindices s₀ - (ι.motiveCount + ι.minorCount + ι.nindices s₀) - ι.nparams + p.val = p.val := by
          rw [hcasesEq]; omega
        have hfin : (⟨ι.casesEnd + ι.nindices s₀ - (ι.motiveCount + ι.minorCount + ι.nindices s₀) - ι.nparams + p.val, by omega⟩ : Fin (ι.casesEnd + ι.nindices s₀)) =
            Fin.castAdd (ι.nindices s₀) (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) p) :=
          Fin.ext (by simp [hidx])
        rw [hfin] at h
        have hke : (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)[p.val]'(by simp [kBlockVars, hnp]) =
            (kBlockVars (ι.motiveCount + ι.minorCount + ι.nindices s₀) ι.nparams)[p.val]'(by simp [kBlockVars]) := by
          simp only [hnm, hnmin, hnidx, hnp]
        rw [hke]; dsimp only [psCases]; rw [expr_wkN_var]
        exact h)
      (by simp [kBlockVars, hnidx])
      (fun i => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.casesEnd + ι.nindices s₀)
          (base := 0) (count := ι.nindices s₀) (by omega) i
        have hidx : ι.casesEnd + ι.nindices s₀ - 0 - ι.nindices s₀ + i.val = ι.casesEnd + i.val := by omega
        simpa [hnidx, hidx] using h)
  | inr a =>
    simp only [Sum.map_inr] at hs; subst hs
    have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
    have hauxden := hden.auxSorts a
    let aux := (E.get η).block.auxSorts a
    choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
    simp only [kSortTypeExpr, ha_lt, ↓reduceDIte, Inductive.sortType_inr]
    have hsort_lt : (kI.auxSorts[a.val]'ha_lt).sort < aux.containerSig.nsorts := by
      rw [hauxden.sortEq]; exact aux.sort.isLt
    have hsort_eq : (⟨(kI.auxSorts[a.val]'ha_lt).sort, hsort_lt⟩ : Fin aux.containerSig.nsorts) = aux.sort :=
      Fin.ext hauxden.sortEq
    have hauxLvls : (E.get η).block.auxLevels a liftLvl =
        fun k => ⟦(rlsAux k).inst fun p => RawLevel.param p.castSucc⟧ := by
      funext k; simp only [Inductive.auxLevels, ← hrlAuxEq k]
      exact (Level.mk_inst (fun p => RawLevel.param p.castSucc) (rlsAux k)).symm
    have hfl_id : ∀ {fl : FLevel} {rl : RawLevel ι.nlevels}, FLevel.Denotes fl rl →
        fl.inst (FLevel.params ι.nlevels) = fl := by
      intro fl rl hfl; induction hfl with
      | zero => rfl | succ _ ih => simp [FLevel.inst, ih]
      | max _ _ ih₁ ih₂ => simp [FLevel.inst, ih₁, ih₂]
      | imax _ _ ih₁ ih₂ => simp [FLevel.inst, ih₁, ih₂]
      | param hlt => simp [FLevel.inst, FLevel.params, hlt]
    have hni_s' : aux.containerSig.nindices ⟨(kI.auxSorts[a.val]'ha_lt).sort, hsort_lt⟩ = ι.auxNindices a := by
      rw [hsort_eq, aux.nindices_eq]
    have hdenInd : KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.auxNindices a)
        (.ind (kI.auxSorts[a.val]'ha_lt).containerPos (kI.auxSorts[a.val]'ha_lt).sort
          ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst (FLevel.params kI.nlevels)))
          ((kI.auxSorts[a.val]'ha_lt).params.map (·.instSubst (FLevel.params kI.nlevels)
            (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size) 0))
          (kBlockVars 0 idxTys.size))
        (.ind aux.head ⟨(kI.auxSorts[a.val]'ha_lt).sort, hsort_lt⟩
          ((E.get η).block.auxLevels a liftLvl)
          ((E.get η).block.auxParams η a liftLvl fun p => (psCases p).wkN (ι.auxNindices a))
          (fun i => .var ⟨ι.casesEnd + (i.cast hni_s').val, by omega⟩)) := by
      rw [hauxLvls]
      refine .ind hsort_lt hauxden.containerLookup (by simp [hauxden.levelsSize, aux])
        (fun k => by
          simp only [Array.getElem_map, hden.nlevelsEq, hfl_id (hrlsAux k)]
          exact flevel_denotes_wkLevel (hrlsAux k))
        (by simp [hauxden.paramsSize, aux])
        (fun q => by
          simp only [Array.getElem_map]
          have hpsDen : ∀ p : Fin ι.nparams,
              KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.auxNindices a)
                ((kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)[p.val]'(by simp [kBlockVars, hnp]))
                ((psCases p).wkN (ι.auxNindices a)) := fun p => by
            have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.casesEnd + ι.auxNindices a)
              (base := ι.motiveCount + ι.minorCount + ι.auxNindices a) (count := ι.nparams)
              (by rw [hcasesEq]; omega) p
            have hidx : ι.casesEnd + ι.auxNindices a - (ι.motiveCount + ι.minorCount + ι.auxNindices a) - ι.nparams + p.val = p.val := by
              rw [hcasesEq]; omega
            have hfin : (⟨ι.casesEnd + ι.auxNindices a - (ι.motiveCount + ι.minorCount + ι.auxNindices a) - ι.nparams + p.val, by omega⟩ : Fin (ι.casesEnd + ι.auxNindices a)) =
                Fin.castAdd (ι.auxNindices a) (Fin.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega) p) :=
              Fin.ext (by simp [hidx])
            rw [hfin] at h
            have hke : (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)[p.val]'(by simp [kBlockVars, hnp]) =
                (kBlockVars (ι.motiveCount + ι.minorCount + ι.auxNindices a) ι.nparams)[p.val]'(by simp [kBlockVars]) := by
              simp only [hnm, hnmin, hnidx, hnp]
            rw [hke]; dsimp only [psCases]; rw [expr_wkN_var]
            exact h
          have hfls_sz : (FLevel.params kI.nlevels).size = ι.nlevels := by simp [FLevel.params, hden.nlevelsEq]
          have hinst := KExpr.instSubst_denotes hfls_sz
            (fun j => by simp only [FLevel.params, Array.getElem_ofFn]; exact .param (Nat.lt_succ_of_lt j.isLt))
            (by simp [kBlockVars, hnp]) hpsDen (c := 0) (hauxden.params q)
          have hlift0 : ∀ {a b : Nat} (σ : Subst ζ (ι.nlevels + 1) a b), Subst.liftN σ 0 = σ := fun _ => rfl
          rw [hlift0] at hinst
          exact hinst)
        (by simp [kBlockVars, hnidx]; exact hni_s'.symm)
        (fun i => by
          have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.casesEnd + ι.auxNindices a)
            (base := 0) (count := ι.auxNindices a) (by omega) (i.cast hni_s')
          have hidx : ι.casesEnd + ι.auxNindices a - 0 - ι.auxNindices a + i.val = ι.casesEnd + i.val := by omega
          simpa [hnidx, hidx] using h)
    have hfinCast : ∀ (ke : KExpr) (s' : Fin aux.containerSig.nsorts) (heq : s' = aux.sort)
        (hni : aux.containerSig.nindices s' = ι.auxNindices a),
        KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.auxNindices a) ke
          (.ind aux.head s' ((E.get η).block.auxLevels a liftLvl)
            ((E.get η).block.auxParams η a liftLvl fun p => (psCases p).wkN (ι.auxNindices a))
            (fun i => .var ⟨ι.casesEnd + (i.cast hni).val, by omega⟩)) →
        KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.auxNindices a) ke
          (.ind aux.head aux.sort ((E.get η).block.auxLevels a liftLvl)
            ((E.get η).block.auxParams η a liftLvl fun p => (psCases p).wkN (ι.auxNindices a))
            (fun i => .var ⟨ι.casesEnd + (i.cast aux.nindices_eq).val, by omega⟩)) := by
      rintro _ _ rfl _ h; exact h
    exact hfinCast _ _ hsort_eq hni_s' hdenInd

private theorem recrHeadTeles_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {pos : Nat}
    {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {kI : KInductive} {auxMotiveTys idxTys : Array KExpr}
    (hkE : KEnv.Denotes kE E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hs : sNat = Sum.map Fin.val Fin.val s)
    (hauxM : (Array.ofFn fun a : Fin kI.nnested => a).mapM (fun a =>
      let kaux : KAuxSort := kI.auxSorts[a]
      match kE[kaux.containerPos]? with
      | some (KEntry.inductive kIa) =>
        (kIa.indices[kaux.sort]?).map fun idxTele =>
          ((kMotiveTypeExpr kaux.containerPos kaux.sort kIa.nlevels kIa.params.size idxTele).instSubst
            (kaux.levels.push (.param kI.nlevels)) kaux.params 0).lift 0 (kI.nsorts + a.val)
      | _ => none) = some auxMotiveTys)
    (hidxM : (match sNat with
      | .inl s₀ => (kI.indices[s₀]?).map fun idxTele => kTeleLift idxTele (kI.motiveCount + kI.minorCount)
      | .inr a =>
        match kI.auxSorts[a]? with
        | some (kaux : KAuxSort) =>
          match kE[kaux.containerPos]? with
          | some (KEntry.inductive kIa) =>
            (kIa.indices[kaux.sort]?).map fun (idxTele : Array KExpr) =>
              Array.ofFn fun j : Fin idxTele.size =>
                idxTele[j].instSubst kaux.levels
                  (kaux.params.map (fun x : KExpr => x.lift 0 (kI.motiveCount + kI.minorCount))) j.val
          | _ => none
        | none => none) = some idxTys) :
    let liftLvl : Fin ι.nlevels → Level (ι.nlevels + 1) := fun j => Level.param j.castSucc
    let lastLvl : Level (ι.nlevels + 1) := Level.param (Fin.last ι.nlevels)
    let psCases : Fin ι.nparams → Expr ζ (ι.nlevels + 1) ι.casesEnd :=
      fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
    KTele.Denotes E (ι.nlevels + 1) ι.nparams (ι.nparams + ι.nsorts)
      (Array.ofFn fun s₀ : Fin kI.nsorts =>
        let idxTele := kI.indices[s₀.val]?.getD #[]
        (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size idxTele).lift 0 s₀.val)
      (E.primaryMotiveBinders η liftLvl lastLvl) ∧
    KTele.Denotes E (ι.nlevels + 1) (ι.nparams + ι.nsorts) ι.motivesEnd
      auxMotiveTys (E.auxMotiveBinders η liftLvl lastLvl) ∧
    KTele.Denotes E (ι.nlevels + 1) ι.motivesEnd (ι.motivesEnd + Fin.sum ι.nctors)
      (kRecrPrimaryCaseTys pos kI) (E.primaryCaseBinders η liftLvl) ∧
    KTele.Denotes E (ι.nlevels + 1) (ι.motivesEnd + Fin.sum ι.nctors) ι.casesEnd
      (kRecrAuxCaseTys kE pos kI) (E.auxCaseBinders η liftLvl) ∧
    KTele.Denotes E (ι.nlevels + 1) ι.casesEnd (ι.casesEnd + ι.allNindices s)
      idxTys (E.allIndexTele η liftLvl s psCases) ∧
    KExpr.Denotes E (ι.nlevels + 1) (ι.casesEnd + ι.allNindices s)
      (kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
        (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)
        (kBlockVars 0 idxTys.size))
      ((E.get η).block.sortType η s liftLvl
        (fun p => (psCases p).wkN (ι.allNindices s))
        (fun i => .var ⟨ι.casesEnd + i.val, by omega⟩)) := by
  intro liftLvl lastLvl psCases
  have hns : kI.nsorts = ι.nsorts := hden.nsorts_eq
  have hnn : kI.nnested = ι.nnested := hden.nnested_eq
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hnmin : kI.minorCount = ι.minorCount := hden.minorCount_eq
  have hcasesEq : ι.casesEnd = ι.nparams + ι.motiveCount + ι.minorCount := by
    have h1 := minorCount_eq_finSum ι
    dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
  -- 1. Primary motives
  have hprimM : KTele.Denotes E (ι.nlevels + 1) ι.nparams (ι.nparams + ι.nsorts)
      (Array.ofFn fun s₀ : Fin kI.nsorts =>
        let idxTele := kI.indices[s₀.val]?.getD #[]
        (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size idxTele).lift 0 s₀.val)
      (E.primaryMotiveBinders η liftLvl lastLvl) := by
    refine ⟨by simp [hns], fun j hj => ?_⟩
    have hj' : j < ι.nsorts := by omega
    simp only [Array.getElem_ofFn, Env.primaryMotiveBinders, Ctx.entry_ofTypes (f := ⟨j, hj'⟩),
      Env.allMotiveType_inl]
    have hs_lt : j < kI.indices.size := by rw [hden.indicesSize]; exact hj'
    simp only [Array.getElem?_eq_getElem hs_lt, Option.getD_some]
    obtain ⟨e', hde', heq⟩ := kMotiveTypeExpr_spec hlu hden ⟨j, hj'⟩ liftLvl lastLvl .var
    have hsnoc : snocFn liftLvl lastLvl = Level.param := by
      funext v; cases v using Fin.lastCases <;> simp [liftLvl, lastLvl]
    rw [hsnoc] at heq
    have hparam : e'.instL Level.param = e' := Expr.instL_param e'
    rw [hparam] at heq
    change Expr.subst Subst.id e' = _ at heq
    rw [Expr.subst_id] at heq
    rw [← heq]
    exact KExpr.lift0_denotes (d := j) hde'
  -- 2. Auxiliary motives
  obtain ⟨hauxSz, hauxElem⟩ := array_mapM_eq_some hauxM
  have hauxM_den : KTele.Denotes E (ι.nlevels + 1) (ι.nparams + ι.nsorts) ι.motivesEnd
      auxMotiveTys (E.auxMotiveBinders η liftLvl lastLvl) := by
    refine ⟨by dsimp [IndSig.motivesEnd]; rw [hauxSz, Array.size_ofFn, hnn]; omega, fun j hj => ?_⟩
    have hj' : j < ι.nnested := by dsimp [IndSig.motivesEnd] at hj; omega
    have hj_k : j < kI.nnested := by rw [hnn]; exact hj'
    have helem := hauxElem j (by simp [hj_k]) (by rw [hauxSz, Array.size_ofFn]; exact hj_k)
    simp only [Array.getElem_ofFn] at helem
    have hauxden := hden.auxSorts ⟨j, hj'⟩
    let aux := (E.get η).block.auxSorts ⟨j, hj'⟩
    obtain ⟨kIa, hkIa_eq, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
    have hse : (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).sort = aux.sort.val := hauxden.sortEq
    have hsort_lt : (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).sort < kIa.indices.size := by
      rw [hkIa_den.indicesSize, hse]; exact aux.sort.isLt
    have hkIa_eq' : kE[(kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).containerPos]? = some (.inductive kIa) := hkIa_eq
    simp only [Fin.getElem_fin, hkIa_eq', Array.getElem?_eq_getElem hsort_lt, Option.map_some] at helem
    injection helem with helem
    rw [← helem]
    simp only [Env.auxMotiveBinders, Ctx.entry_ofTypes (f := ⟨j, hj'⟩), allMotiveType_inr_eq_motiveType]
    have hsortEq : kIa.indices[(kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).sort]'hsort_lt =
        kIa.indices[aux.sort.val]'(hkIa_den.indicesSize.symm ▸ aux.sort.isLt) := by
      simp [hse]
    choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
    have hauxLvls : (E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl =
        fun k => ⟦(rlsAux k).inst fun p => RawLevel.param p.castSucc⟧ := by
      funext k
      simp only [Inductive.auxLevels, ← hrlAuxEq k]
      exact (Level.mk_inst (fun p => RawLevel.param p.castSucc) (rlsAux k)).symm
    let rlsExt : Fin (aux.containerSig.nlevels + 1) → RawLevel (ι.nlevels + 1) :=
      snocFn (fun k => (rlsAux k).inst fun p => RawLevel.param p.castSucc) (RawLevel.param (Fin.last ι.nlevels))
    have hpsEq : (E.get η).block.auxParams η ⟨j, hj'⟩ liftLvl (fun p => .var (p.castAdd ι.nsorts)) =
        fun q => (((aux.params q).instSelf η){liftLvl}).wkN ι.nsorts := by
      funext q
      simp only [Inductive.auxParams, Expr.wkN_eq_rename, ← Expr.subst_vars]
      rfl
    obtain ⟨e', hde', heq⟩ := kMotiveTypeExpr_spec hauxden.containerLookup hkIa_den aux.sort
      ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl) lastLvl
      (fun q => ((aux.params q).instSelf η){liftLvl})
    have hwk_wk : ∀ {a b c : Nat} (e : Expr ζ (ι.nlevels + 1) a),
        e.wkN (b + c) ≍ (e.wkN b).wkN c := by
      intro a b c e
      have hadd : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm
      simp only [Expr.wkN_eq_rename, Expr.rename_rename]
      have hr : Ren.wkN (b + c) (n := a) ≍ (Ren.wkN c).comp (Ren.wkN b (n := a)) :=
        Function.hfunext rfl fun v₁ v₂ hv => by
          cases eq_of_heq hv
          exact (Fin.heq_ext_iff hadd).2 rfl
      exact congr(Expr.rename (target := $hadd) $hr $rfl)
    have heq_wk : ((e'.instL (fun k => ⟦rlsExt k⟧)).subst fun q => ((aux.params q).instSelf η){liftLvl}).wkN (ι.nsorts + j) ≍
        ((E.get aux.head).block.motiveType aux.head ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl)
          ((E.get η).block.auxParams η ⟨j, hj'⟩ liftLvl fun p => .var (p.castAdd ι.nsorts)) lastLvl aux.sort).wkN j := by
      have hsn : (fun k => (⟦rlsExt k⟧ : Level (ι.nlevels + 1))) =
          snocFn ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl) lastLvl := by
        funext k; cases k using Fin.lastCases
        · change ⟦rlsExt (Fin.last aux.containerSig.nlevels)⟧ =
            snocFn ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl) lastLvl (Fin.last _)
          rw [snocFn_last]; simp only [rlsExt, snocFn_last, lastLvl]; rfl
        · rw [snocFn_castSucc]; simp only [rlsExt, snocFn_castSucc, hauxLvls]
      rw [hsn, heq]
      have h1 : Inductive.motiveType (E.get aux.head).block aux.head
          ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl)
          (fun q => (((aux.params q).instSelf η){liftLvl}).wkN ι.nsorts) lastLvl aux.sort =
          (Inductive.motiveType (E.get aux.head).block aux.head
            ((E.get η).block.auxLevels ⟨j, hj'⟩ liftLvl)
            (fun q => ((aux.params q).instSelf η){liftLvl}) lastLvl aux.sort).wkN ι.nsorts := by
        simp [Inductive.motiveType_wkN]
      rw [hpsEq, h1]
      exact hwk_wk _
    have hlp : FLevel.Denotes (.param kI.nlevels) (RawLevel.param (Fin.last ι.nlevels)) := by
      rw [hden.nlevelsEq]; exact .param (Nat.lt_succ_self _)
    have hde'' : KExpr.Denotes E (aux.containerSig.nlevels + 1) (aux.containerSig.nparams + 0)
        (kMotiveTypeExpr (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).containerPos
          (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).sort kIa.nlevels kIa.params.size
          (kIa.indices[(kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).sort]'hsort_lt)) e' := by
      rw [hsortEq, hse]; exact hde'
    have hinst := KExpr.instSubst_denotes
      (fls := (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).levels.push (.param kI.nlevels))
      (sub := (kI.auxSorts[j]'(by rw [hden.auxSize]; exact hj')).params)
      (by simp [hauxden.levelsSize])
      (denotes_push_level hauxden.levelsSize (fun k => flevel_denotes_wkLevel (hrlsAux k)) hlp)
      hauxden.paramsSize (fun q => (hauxden.params q).wkLevel) (c := 0) hde''
    have hwk := KExpr.lift0_denotes (d := ι.nsorts + j) hinst
    have hcast : ι.nparams + (ι.nsorts + j) = ι.nparams + ι.nsorts + j := by omega
    rw [hns]
    exact hwk.heqCast hcast heq_wk
  -- 3. Primary + Aux cases
  have hprimC := kRecrPrimaryCaseTys_denotes hlu hden
  have hauxC := kRecrAuxCaseTys_denotes (pos := pos) hkE hden
  -- 4. Indices + Major
  have hidxDen : KTele.Denotes E (ι.nlevels + 1) ι.casesEnd (ι.casesEnd + ι.allNindices s)
      idxTys (E.allIndexTele η liftLvl s psCases) := by
    cases s with
    | inl s₀ =>
      simp only [Sum.map_inl] at hs; subst hs
      have hs_lt : s₀.val < kI.indices.size := by rw [hden.indicesSize]; exact s₀.isLt
      simp only [Array.getElem?_eq_getElem hs_lt, Option.map_some, Option.some.injEq] at hidxM
      subst hidxM
      have hlift := ((hden.indices s₀).wkLevel).lift (d := ι.motiveCount + ι.minorCount)
      have hteleEq : Ctx.liftTele (ι.motiveCount + ι.minorCount) ((E.get η).block.indices s₀){liftLvl} ≍
          E.allIndexTele η liftLvl (.inl s₀) psCases := by
        have h1 : E.allIndexTele η liftLvl (.inl s₀) psCases =
            Ctx.substN psCases (ι.nindices s₀) ((E.get η).block.indices s₀){liftLvl} := rfl
        rw [h1]
        have hsub := Ctx.substN_wkN_vars (m := 0) (d := ι.motiveCount + ι.minorCount)
          ((E.get η).block.indices s₀){liftLvl}
        have hwk0 : Ctx.wkLeft 0 ((E.get η).block.indices s₀){liftLvl} ≍ ((E.get η).block.indices s₀){liftLvl} := by
          have hgen : ∀ (k : Nat) (Δ : Ctx ζ (ι.nlevels + 1) ι.nparams (ι.nparams + k)),
              Ctx.wkLeft 0 Δ ≍ Δ := by
            intro k Δ; induction Δ using Tele.addInduction with
            | nil =>
              have hz : 0 + ι.nparams = ι.nparams := Nat.zero_add _
              exact congr(Tele.nil (a := $hz))
            | snoc k Δ t ih =>
              have hz : 0 + ι.nparams = ι.nparams := Nat.zero_add _
              have hzk : 0 + ι.nparams + k = ι.nparams + k := by omega
              have hren : addLeftRen 0 ι.nparams k ≍ (Ren.id : Ren (ι.nparams + k) (ι.nparams + k)) :=
                Function.hfunext rfl fun v₁ v₂ hv => by
                  cases eq_of_heq hv; exact (Fin.heq_ext_iff hzk).2 (by simp [addLeftRen, Ren.id])
              have ht1 : t.rename (addLeftRen 0 ι.nparams k) ≍ t.rename Ren.id :=
                congr(Expr.rename (target := $hzk) $hren $rfl)
              have ht : t.rename (addLeftRen 0 ι.nparams k) ≍ t :=
                ht1.trans (heq_of_eq (Expr.rename_id t))
              exact congr(Tele.snoc (a := $hz) (b := $hzk) $ih $ht)
          exact hgen _ _
        have hce : 0 + ι.nparams + (ι.motiveCount + ι.minorCount) = ι.casesEnd := by
          rw [hcasesEq]; omega
        have hps_heq : (fun v : Var ι.nparams => (Expr.var ⟨0 + v.val, by omega⟩ : Expr ζ (ι.nlevels + 1) (0 + ι.nparams + (ι.motiveCount + ι.minorCount)))) ≍
            psCases := Function.hfunext rfl fun v₁ v₂ hv => by
          cases eq_of_heq hv
          exact congr(Expr.var (n := $hce) $((Fin.heq_ext_iff hce).2 (by simp)))
        have h0p : ι.nparams = 0 + ι.nparams := (Nat.zero_add _).symm
        have hs1 : Ctx.liftTele (ι.motiveCount + ι.minorCount) ((E.get η).block.indices s₀){liftLvl} ≍
            Ctx.liftTele (ι.motiveCount + ι.minorCount) (Ctx.wkLeft 0 ((E.get η).block.indices s₀){liftLvl}) :=
          congr(Ctx.liftTele (a := $h0p) (ι.motiveCount + ι.minorCount) $hwk0.symm)
        have hs3 : Ctx.substN (fun v : Var ι.nparams => (Expr.var ⟨0 + v.val, by omega⟩ : Expr ζ (ι.nlevels + 1) (0 + ι.nparams + (ι.motiveCount + ι.minorCount))))
              (ι.nindices s₀) ((E.get η).block.indices s₀){liftLvl} ≍
            Ctx.substN psCases (ι.nindices s₀) ((E.get η).block.indices s₀){liftLvl} :=
          congr(Ctx.substN (n := $hce) $hps_heq (ι.nindices s₀) $rfl)
        exact hs1.trans ((heq_of_eq hsub.symm).trans hs3)
      rw [hnm, hnmin]
      exact hlift.heqCast (by rw [hcasesEq]; omega)
        (by rw [hcasesEq]; dsimp [IndSig.allNindices]; omega) hteleEq
    | inr a =>
      simp only [Sum.map_inr] at hs; subst hs
      have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
      have hauxden := hden.auxSorts a
      let aux := (E.get η).block.auxSorts a
      obtain ⟨kIa, hkIa_eq, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
      have hsort_lt : (kI.auxSorts[a.val]'ha_lt).sort < kIa.indices.size := by
        rw [hkIa_den.indicesSize, hauxden.sortEq]; exact aux.sort.isLt
      simp only [Array.getElem?_eq_getElem ha_lt, hkIa_eq, Array.getElem?_eq_getElem hsort_lt,
        Option.map_some, Option.some.injEq] at hidxM
      subst hidxM
      have hsortEq : kIa.indices[(kI.auxSorts[a.val]'ha_lt).sort] =
          kIa.indices[aux.sort.val]'(hkIa_den.indicesSize.symm ▸ aux.sort.isLt) := by
        congr 1; exact hauxden.sortEq
      have hidxSz : (kIa.indices[(kI.auxSorts[a.val]'ha_lt).sort]).size = aux.containerSig.nindices aux.sort := by
        rw [hsortEq]; have := (hkIa_den.indices aux.sort).size; dsimp only [aux] at *; omega
      choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
      have hcastEnd : ∀ {b b' : Nat} (hb : b = b') (Δ : Ctx ζ (ι.nlevels + 1) ι.casesEnd b) (ks : Array KExpr),
          KTele.Denotes E (ι.nlevels + 1) ι.casesEnd b ks Δ →
          KTele.Denotes E (ι.nlevels + 1) ι.casesEnd b' ks (Δ.castEnd hb) := by
        rintro _ _ rfl _ _ h; exact h
      change KTele.Denotes E (ι.nlevels + 1) ι.casesEnd (ι.casesEnd + ι.auxNindices a) _
        (((E.get aux.head).block.indexTele ((E.get η).block.auxLevels a liftLvl) aux.sort
          ((E.get η).block.auxParams η a liftLvl psCases)).castEnd _)
      refine hcastEnd _ _ _ ⟨by simp [hidxSz], fun j hj => ?_⟩
      have hj' : j < aux.containerSig.nindices aux.sort := by omega
      simp only [Array.getElem_ofFn, Inductive.indexTele]
      rw [Ctx.entry_substN _ _ _ j (by omega) (by omega) (by omega) (by omega)]
      have hdenJ := (hkIa_den.indices aux.sort).entries j (by dsimp only [aux] at *; omega)
      have hpsDen : ∀ q : Fin aux.containerSig.nparams,
          KExpr.Denotes E (ι.nlevels + 1) ι.casesEnd
            (((kI.auxSorts[a.val]'ha_lt).params.map (·.lift 0 (kI.motiveCount + kI.minorCount)))[q.val]'(by simp [hauxden.paramsSize, aux]))
            ((E.get η).block.auxParams η a liftLvl psCases q) := fun q => by
        simp only [Array.getElem_map]
        have hwk := KExpr.lift0_denotes (d := ι.motiveCount + ι.minorCount) (hauxden.params q).wkLevel
        have hce : ι.nparams + (ι.motiveCount + ι.minorCount) = ι.casesEnd := by
          rw [hcasesEq]; omega
        have heq : (((aux.params q).instSelf η){liftLvl}).wkN (ι.motiveCount + ι.minorCount) ≍
            (E.get η).block.auxParams η a liftLvl psCases q := by
          simp only [Inductive.auxParams, Expr.wkN_eq_rename, ← Expr.subst_vars]
          have hsub : (fun p : Var ι.nparams => (Expr.var (Ren.wkN (ι.motiveCount + ι.minorCount) p) : Expr ζ (ι.nlevels + 1) (ι.nparams + (ι.motiveCount + ι.minorCount)))) ≍
              psCases := Function.hfunext rfl fun p₁ p₂ hp => by
            cases eq_of_heq hp
            exact congr(Expr.var (n := $hce) $((Fin.heq_ext_iff hce).2 (by simp [Ren.wkN])))
          exact congr(Expr.subst (n := $hce) $hsub $rfl)
        rw [hnm, hnmin]
        exact hwk.heqCast hce heq
      have hinst := KExpr.instSubst_denotes hauxden.levelsSize (fun k => flevel_denotes_wkLevel (hrlsAux k))
        (by simp [hauxden.paramsSize, aux]) hpsDen (c := j) hdenJ
      have hauxLvls : (E.get η).block.auxLevels a liftLvl =
          fun k => ⟦(rlsAux k).inst fun p => RawLevel.param p.castSucc⟧ := by
        funext k; simp only [Inductive.auxLevels, ← hrlAuxEq k]
        exact (Level.mk_inst (fun p => RawLevel.param p.castSucc) (rlsAux k)).symm
      rw [hauxLvls, ← Ctx.entry_instL]
      change KExpr.Denotes _ _ _ _ (Expr.subst _ (Expr.instL _ _))
      simp only [Fin.getElem_fin]
      have helemEq : kIa.indices[(kI.auxSorts[a.val]'ha_lt).sort][j]'(by omega) =
          (kIa.indices[aux.sort.val]'(hkIa_den.indicesSize.symm ▸ aux.sort.isLt))[j]'(by rw [← hsortEq]; omega) := by
        congr 1
      rw [helemEq]; exact hinst
  have hnidx : idxTys.size = ι.allNindices s := by have := hidxDen.size; omega
  exact ⟨hprimM, hauxM_den, hprimC, hauxC, hidxDen, recrHeadTeles_majDen hlu hden hs hnidx⟩

private theorem headTypeKExpr_recr_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos : Nat}
    {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hkE : KEnv.Denotes kE E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hs : sNat = Sum.map Fin.val Fin.val s)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hty : headTypeKExpr kE (.recr pos sNat fls fl) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).type := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  let liftLvl : Fin ι.nlevels → Level (ι.nlevels + 1) := fun j => Level.param j.castSucc
  let lastLvl : Level (ι.nlevels + 1) := Level.param (Fin.last ι.nlevels)
  have hns : kI.nsorts = ι.nsorts := hden.nsorts_eq
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hnmin : kI.minorCount = ι.minorCount := hden.minorCount_eq
  dsimp only [headTypeKExpr] at hty
  rw [hget] at hty
  simp only [Bind.bind, Option.bind_eq_some_iff] at hty
  obtain ⟨auxMotiveTys, hauxM, hty⟩ := hty
  cases hidxM : (match sNat with
      | .inl s₀ => (kI.indices[s₀]?).map fun idxTele => kTeleLift idxTele (kI.motiveCount + kI.minorCount)
      | .inr a =>
        match kI.auxSorts[a]? with
        | some (kaux : KAuxSort) =>
          match kE[kaux.containerPos]? with
          | some (KEntry.inductive kIa) =>
            (kIa.indices[kaux.sort]?).map fun (idxTele : Array KExpr) =>
              Array.ofFn fun j : Fin idxTele.size =>
                idxTele[j].instSubst kaux.levels
                  (kaux.params.map (fun x : KExpr => x.lift 0 (kI.motiveCount + kI.minorCount))) j.val
          | _ => none
        | none => none) with
  | none =>
    cases sNat with
    | inl s₀ => simp [hidxM] at hty
    | inr a =>
      simp only at hidxM hty
      cases hax : kI.auxSorts[a]? with
      | none => simp [hax] at hty
      | some kaux =>
        simp only [hax] at hidxM hty
        cases hcont : kE[kaux.containerPos]? with
        | none => simp [hcont] at hty
        | some ent =>
          cases ent with
          | «inductive» kIa =>
            simp only [hcont] at hidxM hty
            simp only [Option.bind_eq_some_iff] at hty
            rcases hty with ⟨_, h1, _⟩
            rw [hidxM] at h1; cases h1
          | _ => simp [hcont] at hty
  | some idxTys =>
    have hty' : some (fls.push fl, kPiTele kI.params (kPiTele
        (Array.ofFn fun s₀ : Fin kI.nsorts =>
          (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size (kI.indices[s₀.val]?.getD #[])).lift 0 s₀.val)
        (kPiTele auxMotiveTys (kPiTele (kRecrPrimaryCaseTys pos kI) (kPiTele (kRecrAuxCaseTys kE pos kI)
          (kPiTele idxTys (.forallE
            (kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
              (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)
              (kBlockVars 0 idxTys.size))
            (.app (kApps (.bvar (1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat)))
              (kBlockVars 1 idxTys.size)) (.bvar 0))))))))) = some (lsEnv, tyKExpr) := by
      cases sNat with
      | inl s₀ =>
        simp only [Option.bind_eq_some_iff] at hty
        rcases hty with ⟨_, h1, h2⟩
        dsimp only at hidxM; rw [hidxM] at h1; cases h1; exact h2
      | inr a =>
        simp only at hidxM hty
        cases hax : kI.auxSorts[a]? with
        | none => simp [hax] at hidxM
        | some kaux =>
          simp only [hax] at hidxM hty
          cases hcont : kE[kaux.containerPos]? with
          | none => simp [hcont] at hidxM
          | some ent =>
            cases ent with
            | «inductive» kIa =>
              simp only [hcont] at hidxM hty
              simp only [Option.bind_eq_some_iff] at hty
              rcases hty with ⟨_, h1, h2⟩
              rw [hidxM] at h1; cases h1; exact h2
            | _ => simp [hcont] at hidxM
    cases Option.some.inj hty' with
    | refl =>
      obtain ⟨hprimM, hauxM_den, hprimC, hauxC, hidxDen, hmajDen⟩ :=
        recrHeadTeles_denotes hkE hlu hden hs hauxM hidxM
      have hnidx : idxTys.size = ι.allNindices s := by have := hidxDen.size; omega
      have hcasesEq : ι.casesEnd = ι.nparams + ι.motiveCount + ι.minorCount := by
        have h1 := minorCount_eq_finSum ι
        dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
      have hretDen : KExpr.Denotes E (ι.nlevels + 1) (ι.recrEnd s)
          (KExpr.app (kApps (.bvar (1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat)))
            (kBlockVars 1 idxTys.size)) (.bvar 0))
          (ι.recrBody s) := by
        have hrecrEnd : ι.recrEnd s = ι.casesEnd + ι.allNindices s + 1 := rfl
        have hmIdx : kI.motiveIdx sNat = ι.motiveIdx s := by
          cases s <;> simp [hs, KInductive.motiveIdx, IndSig.motiveIdx, hns]
        have hmVar : KExpr.Denotes E (ι.nlevels + 1) (ι.recrEnd s)
            (.bvar (1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat)))
            (.var (IndSig.RecrBinder.motive s).resolve) := by
          have hlt : 1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat) < ι.recrEnd s := by
            have := ι.motiveIdx_lt s
            dsimp [IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount] at *
            omega
          have hfin : (IndSig.RecrBinder.motive (s := s) s).resolve =
              ⟨ι.recrEnd s - 1 - (1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat)),
                by dsimp [IndSig.recrEnd]; omega⟩ := by
            apply Fin.ext
            have := ι.motiveIdx_lt s
            cases s <;> simp [IndSig.RecrBinder.resolve, IndSig.motiveIdx, hnm, hnmin, hnidx, hmIdx] <;>
              (dsimp [IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount] at *; omega)
          rw [hfin]; exact .bvar hlt
        have happs : KExpr.Denotes E (ι.nlevels + 1) (ι.recrEnd s)
            (kApps (.bvar (1 + idxTys.size + kI.minorCount + (kI.motiveCount - 1 - kI.motiveIdx sNat)))
              (kBlockVars 1 idxTys.size))
            (Expr.apps (.var (IndSig.RecrBinder.motive s).resolve) fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve) := by
          refine kApps_denotes hmVar (by simp [kBlockVars, hnidx]) fun i => ?_
          have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.recrEnd s)
            (base := 1) (count := ι.allNindices s) (by omega) i
          have hfin : (IndSig.RecrBinder.index (s := s) i).resolve =
              ⟨ι.recrEnd s - 1 - ι.allNindices s + i.val, by omega⟩ := by
            apply Fin.ext; simp [IndSig.RecrBinder.resolve]
          rw [hfin]; simpa [hnidx] using h
        have hmajVar : KExpr.Denotes E (ι.nlevels + 1) (ι.recrEnd s) (.bvar 0)
            (.var (IndSig.RecrBinder.major (s := s)).resolve) := by
          have hfin : (IndSig.RecrBinder.major (s := s)).resolve = ⟨ι.recrEnd s - 1 - 0, by omega⟩ := by
            apply Fin.ext; simp [IndSig.RecrBinder.resolve, hrecrEnd]
          rw [hfin]; exact .bvar (by omega)
        exact .app happs hmajVar
      refine ⟨ι.nlevels + 1, snocFn rls rl, (E.allRecrTele η s liftLvl lastLvl).pi (ι.recrBody s),
        by simp [hls], denotes_push_level hls hdls hdl, ?_, ?_⟩
      · unfold Env.allRecrTele
        change KExpr.Denotes E (ι.nlevels + 1) 0 _
          (Ctx.pi (.forallE _ (ι.recrBody s)) (_ ++ _ ++ _ ++ _ ++ _ ++ _))
        rw [ctx_pi_append, ctx_pi_append, ctx_pi_append, ctx_pi_append, ctx_pi_append]
        exact kPiTele_denotes hden.params.wkLevel
          (kPiTele_denotes hprimM
            (kPiTele_denotes hauxM_den
              (kPiTele_denotes hprimC
                (kPiTele_denotes hauxC
                  (kPiTele_denotes hidxDen (.forallE hmajDen hretDen))))))
      · unfold HeadSpec.type recrHeadSpec
        rw [Ctx.pi_instL, allRecrTele_instL]
        have hlv1 : liftLvl{fun j => (⟦snocFn rls rl j⟧ : Level ℓ)} = fun j => (⟦rls j⟧ : Level ℓ) := by
          funext j; simp [liftLvl, Level.inst_param]
        have hlv2 : lastLvl{fun j => (⟦snocFn rls rl j⟧ : Level ℓ)} = (⟦rl⟧ : Level ℓ) := by
          simp [lastLvl, Level.inst_param]
        rw [hlv1, hlv2]
        congr 1
        simp [IndSig.recrBody, Inductive.motiveResult_instL, Expr.inst_var]

private theorem headTypeKExpr_quot_type {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos eqPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {u : RawLevel ℓ} {H : HeadSpec ζ ℓ}
    {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hgetQ : kE[pos]? = some (.quot eqPos qr))
    (hls : fls.size = 1)
    (hdls : ∀ (j : Nat) (hj : j < 1), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) ([u][j]'hj))
    (hH : quotHeadSpec E η .type [⟦u⟧] = some H)
    (hty : headTypeKExpr kE (.quot pos .type fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = H.type := by
  simp only [headTypeKExpr, hgetQ, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
  refine ⟨1, ![u], .forallE (.sort (.param 0))
    (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort (qr.level (.param 0)))),
    hls, fun j => by match j with | ⟨0, _⟩ => exact hdls 0 (by simp),
      .forallE (.sort (.param (by omega))) (.forallE kQuotRelTypeExpr_denotes ?_), ?_⟩
  · cases qr with
    | legacy => exact .sort (.param (by omega))
    | raised => exact .sort (.max (.succ .zero) (.param (by omega)))
  dsimp only [HeadSpec.type, Ctx.pi, Tele.foldr, Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
  simp only [Expr.inst_forallE, Expr.inst_sort, Expr.inst_var, Level.inst_param, Level.inst_zero, QuotRule.inst_level, Matrix.cons_val_zero]

private theorem headTypeKExpr_quot_mk {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos eqPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {u : RawLevel ℓ} {H : HeadSpec ζ ℓ}
    {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hgetQ : kE[pos]? = some (.quot eqPos qr))
    (hls : fls.size = 1)
    (hdls : ∀ (j : Nat) (hj : j < 1), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) ([u][j]'hj))
    (hH : quotHeadSpec E η .mk [⟦u⟧] = some H)
    (hty : headTypeKExpr kE (.quot pos .mk fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = H.type := by
  simp only [headTypeKExpr, hgetQ, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
  refine ⟨1, ![u],
    .forallE (.sort (.param 0)) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
      (.forallE (.var ⟨0, by omega⟩) (.quot η (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)))),
    hls, fun j => by match j with | ⟨0, _⟩ => exact hdls 0 (by simp),
    .forallE (.sort (.param (by omega))) (.forallE kQuotRelTypeExpr_denotes
      (.forallE (.bvar (by omega)) (.quot hlu (.param (by omega)) (.bvar (by omega)) (.bvar (by omega))))), ?_⟩
  dsimp only [HeadSpec.type, Ctx.pi, Tele.foldr, Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
  simp only [Expr.inst_forallE, Expr.inst_sort, Expr.inst_var, Expr.inst_quot, Level.inst_param, Level.inst_zero, Matrix.cons_val_zero]

private theorem headTypeKExpr_quot_lift {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos eqPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {u v : RawLevel ℓ} {H : HeadSpec ζ ℓ}
    {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hgetQ : kE[pos]? = some (.quot eqPos qr))
    (heqLu : ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩)
    (hls : fls.size = 2)
    (hdls : ∀ (j : Nat) (hj : j < 2), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) ([u, v][j]'hj))
    (hH : quotHeadSpec E η .lift [⟦u⟧, ⟦v⟧] = some H)
    (hty : headTypeKExpr kE (.quot pos .lift fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = H.type := by
  simp only [headTypeKExpr, hgetQ, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
  refine ⟨2, ![u, v],
    .forallE (.sort (.param 0)) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
      (.forallE (.sort (.param 1))
        (.forallE (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
          (.forallE (Quot.compatType (E.get η).eqHead (.param 1)
            (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩))
            (.forallE (.quot η (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩)))))),
    hls,
    fun j => by match j with | ⟨0, _⟩ => exact hdls 0 (by simp) | ⟨1, _⟩ => exact hdls 1 (by simp),
    .forallE (.sort (.param (by omega))) (.forallE (kQuotRelTypeExpr_denotes.wkLevel)
      (.forallE (.sort (.param (by omega)))
        (.forallE (.forallE (.bvar (by omega)) (.bvar (by omega)))
          (.forallE (kQuotCompatTypeExpr_denotes heqLu)
            (.forallE (.quot hlu (.param (by omega)) (.bvar (by omega)) (.bvar (by omega))) (.bvar (by omega))))))), ?_⟩
  dsimp only [HeadSpec.type, Ctx.pi, Tele.foldr, Quot.relType, Quot.compatType, Quot.eqApp,
    Expr.appList, List.foldl, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
  simp only [Expr.inst_forallE, Expr.inst_sort, Expr.inst_var, Expr.instL_app, Expr.inst_ind, Expr.inst_quot,
    InstLevel.inst_tuple, Level.inst_param, Level.inst_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.fun_vecCons, Fin.fun_vecEmpty]

private theorem headTypeKExpr_quot_ind {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos eqPos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fls : Array FLevel} {u : RawLevel ℓ} {H : HeadSpec ζ ℓ}
    {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hgetQ : kE[pos]? = some (.quot eqPos qr))
    (hls : fls.size = 1)
    (hdls : ∀ (j : Nat) (hj : j < 1), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) ([u][j]'hj))
    (hH : quotHeadSpec E η .ind [⟦u⟧] = some H)
    (hty : headTypeKExpr kE (.quot pos .ind fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = H.type := by
  simp only [headTypeKExpr, hgetQ, Option.some.injEq, Prod.mk.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
  refine ⟨1, ![u],
    .forallE (.sort (.param 0)) (.forallE (Quot.relType (.var ⟨0, by omega⟩))
      (.forallE (Quot.motiveType η (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
        (.forallE (Quot.minorType η (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))
          (.forallE (.quot η (.param 0) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
            (.app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩)))))),
    hls, fun j => by match j with | ⟨0, _⟩ => exact hdls 0 (by simp),
    .forallE (.sort (.param (by omega))) (.forallE kQuotRelTypeExpr_denotes
      (.forallE (kQuotMotiveTypeExpr_denotes hlu)
        (.forallE (kQuotMinorTypeExpr_denotes hlu)
          (.forallE (.quot hlu (.param (by omega)) (.bvar (by omega)) (.bvar (by omega)))
            (.app (.bvar (by omega)) (.bvar (by omega))))))), ?_⟩
  dsimp only [HeadSpec.type, Ctx.pi, Tele.foldr, Quot.relType, Quot.motiveType, Quot.minorType,
    Quot.minorQuotMk, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
  simp only [Expr.inst_forallE, Expr.inst_sort, Expr.inst_var, Expr.instL_app, Expr.inst_quot, Expr.inst_quotMk,
    Level.inst_param, Level.inst_zero, Matrix.cons_val_zero]

private theorem headTypeKExpr_quot_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {kind : KQuotKind} {fls : Array FLevel}
    {rls : List (RawLevel ℓ)} {H : HeadSpec ζ ℓ} {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hkE : KEnv.Denotes kE E)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hls : fls.size = rls.length)
    (hdls : ∀ (j : Nat) (hj : j < rls.length), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) (rls[j]'hj))
    (hH : quotHeadSpec E η kind (rls.map Quotient.mk') = some H)
    (hty : headTypeKExpr kE (.quot pos kind fls) = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = H.type := by
  have hget : ∃ eqPos, kE[pos]? = some (.quot eqPos qr) ∧ ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩ := by
    have hlt : pos < kE.size := by
      rw [hkE.size]
      have hgo : ∀ {ζ' : Sigs} {p : Nat} {r : (s : Sig) × Head ζ' s}, ζ'.lookup p = some r → p < ζ'.length := by
        intro ζ'; induction ζ' with
        | nil => intro _ _ h; cases h
        | snoc ζ' _ ih =>
          intro p r h; simp only [Sigs.lookup, Sigs.length] at h ⊢
          split at h
          · omega
          · cases h' : ζ'.lookup p with
            | none => rw [h'] at h; cases h
            | some _ => have := ih h'; omega
      exact hgo hlu
    have hent := hkE.entries pos hlt
    generalize hke : kE[pos] = ent at hent
    cases hent with
    | quot hlu' heq' =>
      cases Option.some.inj (hlu.symm.trans hlu')
      exact ⟨_, by rw [Array.getElem?_eq_getElem hlt, hke], heq'⟩
    | «axiom» hlu' | «theorem» hlu' | «opaque» hlu' | «def» hlu' | «inductive» hlu' =>
      rw [hlu] at hlu'; cases hlu'
  obtain ⟨eqPos, hgetQ, heqLu⟩ := hget
  cases kind with
  | type =>
    rcases rls with _ | ⟨u, _ | _⟩
    · cases hH
    · exact headTypeKExpr_quot_type hgetQ hls hdls hH hty
    · cases hH
  | mk =>
    rcases rls with _ | ⟨u, _ | _⟩
    · cases hH
    · exact headTypeKExpr_quot_mk hlu hgetQ hls hdls hH hty
    · cases hH
  | lift =>
    rcases rls with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · cases hH
    · cases hH
    · exact headTypeKExpr_quot_lift hlu hgetQ heqLu hls hdls hH hty
    · cases hH
  | ind =>
    rcases rls with _ | ⟨u, _ | _⟩
    · cases hH
    · exact headTypeKExpr_quot_ind hlu hgetQ hls hdls hH hty
    · cases hH

/-- Unified head-type denotation: `headTypeKExpr` denotes `H.type` for every `KHead`. -/
theorem headTypeKExpr_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ : Nat}
    {kh : KHead} {H : HeadSpec ζ ℓ} {lsEnv : Array FLevel} {tyKExpr : KExpr}
    (hkE : KEnv.Denotes kE E)
    (hd : KHead.Denotes E ℓ kh H)
    (hty : headTypeKExpr kE kh = some (lsEnv, tyKExpr)) :
    ∃ (ℓ₀ : Nat) (rls : Fin ℓ₀ → RawLevel ℓ) (ty' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls j)) ∧
      KExpr.Denotes E ℓ₀ 0 tyKExpr ty' ∧
      ty'{fun j => (⟦rls j⟧ : Level ℓ)} = H.type := by
  cases hd with
  | ind hs hlu hls hdls => exact headTypeKExpr_ind_denotes hkE hs hlu hls hdls hty
  | ctor hs hc hlu hls hdls => exact headTypeKExpr_ctor_denotes hkE hs hc hlu hls hdls hty
  | recr hlu hs hls hdls hdl => exact headTypeKExpr_recr_denotes hkE hlu hs hls hdls hdl hty
  | quot hlu hls hdls hH => exact headTypeKExpr_quot_denotes hkE hlu hls hdls hH hty

/-! ### Theorem 2b: `headTermKExpr_denotes` -/

private theorem headTermKExpr_ind_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos s : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {fls : Array FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {lsEnv : Array FLevel} {tmKExpr : KExpr}
    (hkE : KEnv.Denotes kE E) (hs : s < ι.nsorts)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (htm : headTermKExpr kE (.ind pos s fls) = some (lsEnv, tmKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (tm' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tmKExpr tm' ∧
      tm'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).term := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hs
  simp only [headTermKExpr, hget, Array.getElem?_eq_getElem hs_lt, Option.some.injEq, Prod.mk.injEq] at htm
  obtain ⟨rfl, rfl⟩ := htm
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hni : kI.indices[s].size = ι.nindices ⟨s, hs⟩ := by
    have := (hden.indices ⟨s, hs⟩).size; dsimp only at this; omega
  let body' : Expr ζ ι.nlevels (ι.nparams + ι.nindices ⟨s, hs⟩) :=
    .ind η ⟨s, hs⟩ Level.param (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩)
  have hbodyDen : KExpr.Denotes E ι.nlevels (ι.nparams + ι.nindices ⟨s, hs⟩)
      (KExpr.ind pos s (FLevel.params kI.nlevels)
        (kBlockVars kI.indices[s].size kI.params.size) (kBlockVars 0 kI.indices[s].size)) body' := by
    refine .ind hs hlu (by simp [hden.nlevelsEq])
      (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
      (by simp [kBlockVars, hnp])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels) (k := ι.nparams + ι.nindices ⟨s, hs⟩)
          (base := ι.nindices ⟨s, hs⟩) (count := ι.nparams) (by omega) p
        have hidx : ι.nparams + ι.nindices ⟨s, hs⟩ - ι.nindices ⟨s, hs⟩ - ι.nparams + p.val = p.val := by omega
        simpa [hni, hnp, hidx] using h)
      (by simp [kBlockVars, hni])
      (fun i => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels) (k := ι.nparams + ι.nindices ⟨s, hs⟩)
          (base := 0) (count := ι.nindices ⟨s, hs⟩) (by omega) i
        have hidx : ι.nparams + ι.nindices ⟨s, hs⟩ - 0 - ι.nindices ⟨s, hs⟩ + i.val = ι.nparams + i.val := by omega
        simpa [hni, hidx] using h)
  refine ⟨ι.nlevels, rls, ((E.get η).block.params.lam (((E.get η).block.indices ⟨s, hs⟩).lam body')),
    hls, hdls, kLamTele_denotes hden.params (kLamTele_denotes (hden.indices ⟨s, hs⟩) hbodyDen), ?_⟩
  unfold HeadSpec.term indHeadSpec Inductive.argTele
  rw [Ctx.lam_instL, Ctx.lam_instL, ← ctx_lam_append, ← Ctx.instL_append]
  simp [body', Expr.inst_ind, InstLevel.inst_tuple, Level.inst_param, Expr.inst_var]

private theorem headTermKExpr_ctor_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos s c : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {fls : Array FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {lsEnv : Array FLevel} {tmKExpr : KExpr}
    (hkE : KEnv.Denotes kE E) (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (htm : headTermKExpr kE (.ctor pos s c fls) = some (lsEnv, tmKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (tm' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tmKExpr tm' ∧
      tm'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).term := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
  simp only [headTermKExpr, hget, Array.getElem?_eq_getElem hs_lt, Option.bind_some,
    Array.getElem?_eq_getElem hc_lt, Option.some.injEq, Prod.mk.injEq] at htm
  obtain ⟨rfl, rfl⟩ := htm
  set kc := kI.ctors[s][c]
  have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnf : kc.ordinary.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := hcden.ordinarySize
  have hnr : kc.recursive.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hcden.recursiveSize
  obtain ⟨hordDen, hrecDen⟩ := ctorHeadTeles_denotes hs hc hlu hden
  let ordTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η Level.param .var
  let recTele := ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η Level.param
    (fun p => (Expr.var p).wkN (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
    (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
    (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl
  let body' : Expr ζ ι.nlevels (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) :=
    .ctor η ⟨s, hs⟩ ⟨c, hc⟩ Level.param
      (fun p => .var ⟨p.val, by omega⟩)
      (fun f => .var ⟨ι.nparams + f.val, by omega⟩)
      (fun r => .var ⟨ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val, by omega⟩)
  have hbodyDen : KExpr.Denotes E ι.nlevels
      (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
      (KExpr.ctor pos s c (FLevel.params kI.nlevels)
        (kBlockVars (kc.ordinary.size + kc.recursive.size) kI.params.size)
        (kBlockVars kc.recursive.size kc.ordinary.size)
        (kBlockVars 0 kc.recursive.size)) body' := by
    refine .ctor hs hc hlu (by simp [hden.nlevelsEq])
      (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
      (by simp [kBlockVars, hnp])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (base := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (count := ι.nparams) (by omega) p
        have hidx : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields -
            ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) - ι.nparams + p.val = p.val := by omega
        simpa [hnp, hnf, hnr, hidx] using h)
      (by simp [kBlockVars, hnf])
      (fun f => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (base := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (count := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields) (by omega) f
        have hidx : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields -
            (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + f.val = ι.nparams + f.val := by omega
        simpa [hnf, hnr, hidx] using h)
      (by simp [kBlockVars, hnr])
      (fun r => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
          (k := ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
          (base := 0) (count := (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) (by omega) r
        have hidx : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields -
            0 - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields + r.val =
            ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val := by omega
        simpa [hnr, hidx] using h)
  refine ⟨ι.nlevels, rls, (E.get η).block.params.lam (ordTele.lam (recTele.lam body')), hls, hdls,
    kLamTele_denotes hden.params (kLamTele_denotes hordDen (kLamTele_denotes hrecDen hbodyDen)), ?_⟩
  unfold HeadSpec.term canonCtorHeadSpec ctorHeadSpec
  rw [Ctx.lam_instL, Ctx.lam_instL, Ctx.lam_instL, ctx_lam_append]
  congr 1
  have hcast : ∀ {a b b' : Nat} (h : b = b') (Δ : Ctx ζ ℓ a b) (e₁ : Expr ζ ℓ b) (e₂ : Expr ζ ℓ b'),
      e₁ ≍ e₂ → Ctx.lam e₂ (Δ.castEnd h) = Ctx.lam e₁ Δ := by
    rintro a b _ rfl Δ e₁ e₂ he; cases eq_of_heq he; rfl
  have hft : (ordTele ++ recTele){fun j => (⟦rls j⟧ : Level ℓ)} =
      ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η (fun j => ⟦rls j⟧) .var := by
    change (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η Level.param .var){fun j => (⟦rls j⟧ : Level ℓ)} = _
    rw [Ctor.fieldTele_instL]; simp [InstLevel.inst_tuple, Level.inst_param]
  rw [← ctx_lam_append, ← Ctx.instL_append, hft]
  symm
  refine hcast (Nat.add_assoc ..) _ (body'{fun j => ⟦rls j⟧}) _ ?_
  simp only [body', Expr.inst_ctor, InstLevel.inst_tuple, Level.inst_param, Expr.inst_var, Perm.id]
  have hadd : ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields =
      ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) :=
    Nat.add_assoc ..
  have hps : (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))) ≍
      (fun p : Fin ι.nparams => (Expr.var ⟨p.val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)))) :=
    Function.hfunext rfl fun p₁ p₂ hp => by
      cases eq_of_heq hp
      exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 rfl))
  have hfds : (fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields => (Expr.var ⟨ι.nparams + f.val, by omega⟩ : Expr ζ ℓ (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))) ≍
      (fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields => (Expr.var ⟨ι.nparams + (f.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields).val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)))) :=
    Function.hfunext rfl fun f₁ f₂ hf => by
      cases eq_of_heq hf
      exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 rfl))
  have hrecs : (fun r : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields => (Expr.var ⟨ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val, by omega⟩ : Expr ζ ℓ (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields))) ≍
      (fun r : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields => (Expr.var ⟨ι.nparams + (Fin.natAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields r).val, by omega⟩ : Expr ζ ℓ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)))) :=
    Function.hfunext rfl fun r₁ r₂ hr => by
      cases eq_of_heq hr
      exact congr(Expr.var (n := $hadd) $((Fin.heq_ext_iff hadd).2 (by simp [Nat.add_assoc])))
  exact congr(Expr.ctor (n := $hadd) $rfl $rfl $rfl $rfl $hps $hfds $hrecs)

private theorem headTermKExpr_recr_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ pos : Nat}
    {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {lsEnv : Array FLevel} {tmKExpr : KExpr}
    (hkE : KEnv.Denotes kE E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hs : sNat = Sum.map Fin.val Fin.val s)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (htm : headTermKExpr kE (.recr pos sNat fls fl) = some (lsEnv, tmKExpr)) :
    ∃ (ℓ₀ : Nat) (rls₀ : Fin ℓ₀ → RawLevel ℓ) (tm' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls₀ j)) ∧
      KExpr.Denotes E ℓ₀ 0 tmKExpr tm' ∧
      tm'{fun j => (⟦rls₀ j⟧ : Level ℓ)} = (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).term := by
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  let liftLvl : Fin ι.nlevels → Level (ι.nlevels + 1) := fun j => Level.param j.castSucc
  let lastLvl : Level (ι.nlevels + 1) := Level.param (Fin.last ι.nlevels)
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hnm : kI.motiveCount = ι.motiveCount := hden.motiveCount_eq
  have hnmin : kI.minorCount = ι.minorCount := hden.minorCount_eq
  have hcasesEq : ι.casesEnd = ι.nparams + ι.motiveCount + ι.minorCount := by
    have h1 := minorCount_eq_finSum ι
    dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
  dsimp only [headTermKExpr] at htm
  rw [hget] at htm
  simp only [Bind.bind, Option.bind_eq_some_iff] at htm
  obtain ⟨auxMotiveTys, hauxM, htm⟩ := htm
  cases hidxM : (match sNat with
      | .inl s₀ => (kI.indices[s₀]?).map fun idxTele => kTeleLift idxTele (kI.motiveCount + kI.minorCount)
      | .inr a =>
        match kI.auxSorts[a]? with
        | some (kaux : KAuxSort) =>
          match kE[kaux.containerPos]? with
          | some (KEntry.inductive kIa) =>
            (kIa.indices[kaux.sort]?).map fun (idxTele : Array KExpr) =>
              Array.ofFn fun j : Fin idxTele.size =>
                idxTele[j].instSubst kaux.levels
                  (kaux.params.map (fun x : KExpr => x.lift 0 (kI.motiveCount + kI.minorCount))) j.val
          | _ => none
        | none => none) with
  | none =>
    cases sNat with
    | inl s₀ => simp [hidxM] at htm
    | inr a =>
      simp only at hidxM htm
      cases hax : kI.auxSorts[a]? with
      | none => simp [hax] at htm
      | some kaux =>
        simp only [hax] at hidxM htm
        cases hcont : kE[kaux.containerPos]? with
        | none => simp [hcont] at htm
        | some ent =>
          cases ent with
          | «inductive» kIa =>
            simp only [hcont] at hidxM htm
            simp only [Option.bind_eq_some_iff] at htm
            rcases htm with ⟨_, h1, _⟩
            rw [hidxM] at h1; cases h1
          | _ => simp [hcont] at htm
  | some idxTys =>
    have htm' : some (fls.push fl, kLamTele kI.params (kLamTele
        (Array.ofFn fun s₀ : Fin kI.nsorts =>
          (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size (kI.indices[s₀.val]?.getD #[])).lift 0 s₀.val)
        (kLamTele auxMotiveTys (kLamTele (kRecrPrimaryCaseTys pos kI) (kLamTele (kRecrAuxCaseTys kE pos kI)
          (kLamTele idxTys (.lam
            (kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
              (kBlockVars (kI.motiveCount + kI.minorCount + idxTys.size) kI.params.size)
              (kBlockVars 0 idxTys.size))
            (KExpr.recr pos sNat (FLevel.params kI.nlevels) (.param kI.nlevels)
              (kBlockVars (1 + idxTys.size + kI.minorCount + kI.motiveCount) kI.params.size)
              (kBlockVars (1 + idxTys.size + kI.minorCount) kI.motiveCount)
              (kBlockVars (1 + idxTys.size) kI.minorCount)
              (kBlockVars 1 idxTys.size)
              (.bvar 0))))))))) = some (lsEnv, tmKExpr) := by
      cases sNat with
      | inl s₀ =>
        simp only [Option.bind_eq_some_iff] at htm
        rcases htm with ⟨_, h1, h2⟩
        dsimp only at hidxM; rw [hidxM] at h1; cases h1; exact h2
      | inr a =>
        simp only at hidxM htm
        cases hax : kI.auxSorts[a]? with
        | none => simp [hax] at hidxM
        | some kaux =>
          simp only [hax] at hidxM htm
          cases hcont : kE[kaux.containerPos]? with
          | none => simp [hcont] at hidxM
          | some ent =>
            cases ent with
            | «inductive» kIa =>
              simp only [hcont] at hidxM htm
              simp only [Option.bind_eq_some_iff] at htm
              rcases htm with ⟨_, h1, h2⟩
              rw [hidxM] at h1; cases h1; exact h2
            | _ => simp [hcont] at hidxM
    cases Option.some.inj htm' with
    | refl =>
      obtain ⟨hprimM, hauxM_den, hprimC, hauxC, hidxDen, hmajDen⟩ :=
        recrHeadTeles_denotes hkE hlu hden hs hauxM hidxM
      have hnidx : idxTys.size = ι.allNindices s := by have := hidxDen.size; omega
      have hcasesEq : ι.casesEnd = ι.nparams + ι.motiveCount + ι.minorCount := by
        have h1 := minorCount_eq_finSum ι
        dsimp [IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
      have hrecrEnd : ι.recrEnd s = ι.casesEnd + ι.allNindices s + 1 := rfl
      have hbodyDen : KExpr.Denotes E (ι.nlevels + 1) (ι.recrEnd s)
          (KExpr.recr pos sNat (FLevel.params kI.nlevels) (.param kI.nlevels)
            (kBlockVars (1 + idxTys.size + kI.minorCount + kI.motiveCount) kI.params.size)
            (kBlockVars (1 + idxTys.size + kI.minorCount) kI.motiveCount)
            (kBlockVars (1 + idxTys.size) kI.minorCount)
            (kBlockVars 1 idxTys.size)
            (.bvar 0))
          ((recrHeadSpec E η s liftLvl lastLvl).body) := by
        refine .recr hlu (by cases s <;> simpa [IndSig.sortIdxToSum] using hs)
          (by simp [hden.nlevelsEq])
          (fun j => by simp only [FLevel.params, Array.getElem_ofFn]; exact .param (Nat.lt_succ_of_lt j.isLt))
          (by rw [hden.nlevelsEq]; exact .param (Nat.lt_succ_self _))
          (by simp [kBlockVars, hnp])
          (fun p => by
            have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.recrEnd s)
              (base := 1 + ι.allNindices s + ι.minorCount + ι.motiveCount) (count := ι.nparams)
              (by omega) p
            have hfin : (IndSig.RecrBinder.param (s := s) p).resolve =
                ⟨ι.recrEnd s - (1 + ι.allNindices s + ι.minorCount + ι.motiveCount) - ι.nparams + p.val, by omega⟩ := by
              apply Fin.ext; simp [IndSig.RecrBinder.resolve]; omega
            rw [hfin]; simpa [hnidx, hnmin, hnm, hnp] using h)
          (by simp [kBlockVars, hnm])
          (fun t => by
            have ht := ι.motiveIdx_lt t
            have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.recrEnd s)
              (base := 1 + ι.allNindices s + ι.minorCount) (count := ι.motiveCount)
              (by omega) ⟨ι.motiveIdx t, ht⟩
            have hfin : (IndSig.RecrBinder.motive (s := s) t).resolve =
                ⟨ι.recrEnd s - (1 + ι.allNindices s + ι.minorCount) - ι.motiveCount + ι.motiveIdx t, by omega⟩ := by
              apply Fin.ext
              cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motiveIdx] <;> omega
            rw [hfin]; simpa [hnidx, hnmin, hnm] using h)
          (by simp [kBlockVars, hnmin])
          (fun t c => by
            have htc := ι.minorIdx_lt t c
            have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.recrEnd s)
              (base := 1 + ι.allNindices s) (count := ι.minorCount)
              (by omega) ⟨ι.minorIdx t c, htc⟩
            have hfin : (IndSig.RecrBinder.case (s := s) t c).resolve =
                ⟨ι.recrEnd s - (1 + ι.allNindices s) - ι.minorCount + ι.minorIdx t c, by omega⟩ := by
              apply Fin.ext; rw [recrBinder_case_resolve_val]; dsimp only; omega
            rw [hfin]; simpa [hnidx, hnmin] using h)
          (by simp [kBlockVars, hnidx])
          (fun i => by
            have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.recrEnd s)
              (base := 1) (count := ι.allNindices s) (by omega) i
            have hfin : (IndSig.RecrBinder.index (s := s) i).resolve =
                ⟨ι.recrEnd s - 1 - ι.allNindices s + i.val, by omega⟩ := by
              apply Fin.ext; simp [IndSig.RecrBinder.resolve]
            rw [hfin]; simpa [hnidx] using h)
          (by
            have hfin : (IndSig.RecrBinder.major (s := s)).resolve = ⟨ι.recrEnd s - 1 - 0, by omega⟩ := by
              apply Fin.ext; simp [IndSig.RecrBinder.resolve, hrecrEnd]
            rw [hfin]; exact .bvar (by omega))
      refine ⟨ι.nlevels + 1, snocFn rls rl,
        (E.allRecrTele η s liftLvl lastLvl).lam (recrHeadSpec E η s liftLvl lastLvl).body,
        by simp [hls], denotes_push_level hls hdls hdl, ?_, ?_⟩
      · unfold Env.allRecrTele
        change KExpr.Denotes E (ι.nlevels + 1) 0 _
          (Ctx.lam (.lam _ (recrHeadSpec E η s liftLvl lastLvl).body) (_ ++ _ ++ _ ++ _ ++ _ ++ _))
        rw [ctx_lam_append, ctx_lam_append, ctx_lam_append, ctx_lam_append, ctx_lam_append]
        exact kLamTele_denotes hden.params.wkLevel
          (kLamTele_denotes hprimM
            (kLamTele_denotes hauxM_den
              (kLamTele_denotes hprimC
                (kLamTele_denotes hauxC
                  (kLamTele_denotes hidxDen (.lam hmajDen hbodyDen))))))
      · unfold HeadSpec.term recrHeadSpec
        rw [Ctx.lam_instL, allRecrTele_instL]
        have hlv1 : liftLvl{fun j => (⟦snocFn rls rl j⟧ : Level ℓ)} = fun j => (⟦rls j⟧ : Level ℓ) := by
          funext j; simp [liftLvl, Level.inst_param]
        have hlv2 : lastLvl{fun j => (⟦snocFn rls rl j⟧ : Level ℓ)} = (⟦rl⟧ : Level ℓ) := by
          simp [lastLvl, Level.inst_param]
        rw [hlv1, hlv2]
        congr 1
        simp only [Expr.inst_recr, hlv1, hlv2, Expr.inst_var]
        congr 1

/-- Unified head-term denotation: `headTermKExpr` denotes `H.term` for every inductive `KHead`. -/
theorem headTermKExpr_denotes {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ : Nat}
    {kh : KHead} {H : HeadSpec ζ ℓ} {lsEnv : Array FLevel} {tmKExpr : KExpr}
    (hkE : KEnv.Denotes kE E)
    (hd : KHead.Denotes E ℓ kh H)
    (htm : headTermKExpr kE kh = some (lsEnv, tmKExpr)) :
    ∃ (ℓ₀ : Nat) (rls : Fin ℓ₀ → RawLevel ℓ) (tm' : Expr ζ ℓ₀ 0) (hlsEnv : lsEnv.size = ℓ₀),
      (∀ j : Fin ℓ₀, FLevel.Denotes (lsEnv[j.val]'(hlsEnv.symm ▸ j.isLt)) (rls j)) ∧
      KExpr.Denotes E ℓ₀ 0 tmKExpr tm' ∧
      tm'{fun j => (⟦rls j⟧ : Level ℓ)} = H.term := by
  cases hd with
  | ind hs hlu hls hdls => exact headTermKExpr_ind_denotes hkE hs hlu hls hdls htm
  | ctor hs hc hlu hls hdls => exact headTermKExpr_ctor_denotes hkE hs hc hlu hls hdls htm
  | recr hlu hs hls hdls hdl => exact headTermKExpr_recr_denotes hkE hlu hs hls hdls hdl htm
  | quot => simp [headTermKExpr] at htm

/-! ### Theorem 3: `asHeadApp` Forward & Backward -/

private theorem sortIdxToSum_eq_map {ι : IndSig} (s : ι.SortIdx) :
    IndSig.sortIdxToSum s = Sum.map Fin.val Fin.val s := by
  cases s <;> rfl

private theorem asHeadApp_forward_ind {ζ : Sigs} {E : Env ζ} {ℓ k pos s : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {flsL : Array FLevel} {ps is : Array KExpr}
    {rls : Fin ι.nlevels → RawLevel ℓ}
    {ps' : Fin ι.nparams → Expr ζ ℓ k} {hs : s < ι.nsorts}
    {is' : Fin (ι.nindices ⟨s, hs⟩) → Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : flsL.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (flsL[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hps : ps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (his : is.size = ι.nindices ⟨s, hs⟩)
    (hdis : ∀ i : Fin (ι.nindices ⟨s, hs⟩), KExpr.Denotes E ℓ k (is[i.val]'(his.symm ▸ i.isLt)) (is' i)) :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin (ps ++ is).size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.ind pos s flsL) H ∧
      (∀ i : Fin (ps ++ is).size, KExpr.Denotes E ℓ k (ps ++ is)[i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin (ps ++ is).size => (args' i){ls}.subst σ).reverse : T) := by
  let H := indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦rls j⟧)
  have hsz : (ps ++ is).size = ι.nparams + ι.nindices ⟨s, hs⟩ := by simp [hps, his]
  let args' : Fin (ps ++ is).size → Expr ζ ℓ k := fun i =>
    Fin.append ps' is' (i.cast hsz)
  refine ⟨H, args', .ind hs hlu hls hdls, fun i => ?_, fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  · by_cases hlt : i.val < ps.size
    · rw [Array.getElem_append_left hlt]
      have hfin : i.cast hsz = Fin.castAdd (ι.nindices ⟨s, hs⟩) ⟨i.val, by omega⟩ := Fin.ext rfl
      dsimp only [args']; rw [hfin, Fin.append_left]
      exact hdps ⟨i.val, by omega⟩
    · rw [Array.getElem_append_right (by omega)]
      have hi_lt : i.val - ps.size < ι.nindices ⟨s, hs⟩ := by have := i.isLt; simp [hps, his] at this; omega
      have hfin : i.cast hsz = Fin.natAdd ι.nparams ⟨i.val - ps.size, hi_lt⟩ := Fin.ext (by simp; omega)
      dsimp only [args']; rw [hfin, Fin.append_right]
      exact hdis ⟨i.val - ps.size, hi_lt⟩
  · rw [← apps_eq_applySpine_reverse]
    have hHinst : H.instL ls = indHeadSpec E η ⟨s, hs⟩ (fun j => (⟦rls j⟧ : Level ℓ){ls}) := by
      unfold H HeadSpec.instL indHeadSpec
      simp [Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Expr.inst_var, Level.inst_inst, InstLevel.inst_tuple]
    have ⟨hTele, hBody⟩ := hHinst ▸ indHeadSpec_wf (η := η) (s := ⟨s, hs⟩) (ls := fun j => (⟦rls j⟧ : Level ℓ){ls}) hE
    have hxs_eq : (fun i : Fin (ps ++ is).size => (args' i){ls}.subst σ) =
        (fun i : Fin (ι.nparams + ι.nindices ⟨s, hs⟩) => (Fin.append (fun p => (ps' p){ls}.subst σ) (fun idx => (is' idx){ls}.subst σ) i)) ∘ Fin.cast hsz := by
      funext i; simp only [Function.comp, args']
      cases hi : i.cast hsz using Fin.addCases with
      | left p => rw [Fin.append_left, Fin.append_left]
      | right idx => rw [Fin.append_right, Fin.append_right]
    have happs_cast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (f : Expr ζ ℓ' n) (g : Fin m₂ → Expr ζ ℓ' n),
        f.apps (g ∘ Fin.cast hm) = f.apps g := by rintro _ _ rfl _ _; rfl
    rw [hxs_eq, happs_cast hsz]
    obtain ⟨ps₁, is₁, hps', his', _⟩ := Defeq.ind_inv (by dsimp only [Expr.inst_ind, Expr.subst] at ht; exact ht)
    have hB : InductiveWF E η := hE.inductiveWF η
    have hse := hB.indexSubstEq (ls := fun j => (⟦rls j⟧ : Level ℓ){ls}) (s := ⟨s, hs⟩) hps' his'
    have hxsWF : E[Γ] ⊢ Fin.append (fun p => (ps' p){ls}.subst σ) (fun idx => (is' idx){ls}.subst σ) ⊣
        (H.instL ls).tele := by
      intro v
      have hTele' : E[((E.get η).block.params ++ (E.get η).block.indices ⟨s, hs⟩){fun j => (⟦rls j⟧ : Level ℓ){ls}}] ⊢ ok := by
        simpa [H, HeadSpec.instL, indHeadSpec, Inductive.argTele, Ctx.instL_instL, Level.inst_inst, InstLevel.inst_tuple] using hTele
      have ⟨u, hty⟩ := hTele'.get v
      have hcongr := Defeq.substitution_congr hTele' hse hty
      have hv := Defeq.defeqDF hcongr (hse v).right
      simpa [H, HeadSpec.instL, indHeadSpec, Inductive.argTele, Ctx.instL_instL, Level.inst_inst, InstLevel.inst_tuple] using hv
    have hbodyEq : ((H.instL ls).body).subst (Fin.append (fun p => (ps' p){ls}.subst σ) (fun idx => (is' idx){ls}.subst σ)) =
        ((Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is'){ls}).subst σ := by
      dsimp only [H, HeadSpec.instL, indHeadSpec, Expr.inst_ind, Expr.subst, Expr.inst_var, InstLevel.inst_tuple]
      congr 1
      · funext p; have : (⟨p.val, by omega⟩ : Fin (ι.nparams + ι.nindices ⟨s, hs⟩)) = Fin.castAdd _ p := rfl
        rw [this, Fin.append_left]
      · funext i; have : (⟨ι.nparams + i.val, by omega⟩ : Fin (ι.nparams + ι.nindices ⟨s, hs⟩)) = Fin.natAdd _ i := rfl
        rw [this, Fin.append_right]
    rw [← hbodyEq] at ht ⊢
    exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem asHeadApp_forward_ctor {ζ : Sigs} {E : Env ζ} {ℓ k pos s c : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {flsL : Array FLevel} {ps fds recFds : Array KExpr}
    {rls : Fin ι.nlevels → RawLevel ℓ}
    {ps' : Fin ι.nparams → Expr ζ ℓ k} {hs : s < ι.nsorts} {hc : c < ι.nctors ⟨s, hs⟩}
    {fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ k}
    {recFds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hls : flsL.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (flsL[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hps : ps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hfds : fds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
    (hdfds : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields, KExpr.Denotes E ℓ k (fds[f.val]'(hfds.symm ▸ f.isLt)) (fds' f))
    (hrec : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
    (hdrec : ∀ r : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields, KExpr.Denotes E ℓ k (recFds[r.val]'(hrec.symm ▸ r.isLt)) (recFds' r)) :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin (ps ++ fds ++ recFds).size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.ctor pos s c flsL) H ∧
      (∀ i : Fin (ps ++ fds ++ recFds).size, KExpr.Denotes E ℓ k (ps ++ fds ++ recFds)[i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin (ps ++ fds ++ recFds).size => (args' i){ls}.subst σ).reverse : T) := by
  let H := canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧)
  have hsz : (ps ++ fds ++ recFds).size = H.arity := by
    simp [H, canonCtorHeadSpec, ctorHeadSpec, hps, hfds, hrec]
  let mkArg : Fin H.arity → Expr ζ ℓ k := fun i =>
    if h1 : i.val < ι.nparams then ps' ⟨i.val, h1⟩
    else if h2 : i.val < ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields then
      fds' ⟨i.val - ι.nparams, by omega⟩
    else recFds' ⟨i.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields, by
      have := i.isLt; dsimp [H, canonCtorHeadSpec, ctorHeadSpec] at this; omega⟩
  let args' : Fin (ps ++ fds ++ recFds).size → Expr ζ ℓ k := fun i => mkArg (i.cast hsz)
  refine ⟨H, args', .ctor hs hc hlu hls hdls, fun i => ?_, fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  · by_cases h1 : i.val < ps.size
    · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left h1]
      have h1' : i.val < ι.nparams := by omega
      simpa [args', mkArg, h1'] using hdps ⟨i.val, h1'⟩
    · by_cases h2 : i.val < ps.size + fds.size
      · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
        have h1' : ¬ (i.val < ι.nparams) := by omega
        have h2' : i.val < ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by omega
        simpa [args', mkArg, hps, h1', h2'] using hdfds ⟨i.val - ps.size, by omega⟩
      · rw [Array.getElem_append_right (by simp; omega)]
        have h1' : ¬ (i.val < ι.nparams) := by omega
        have h2' : ¬ (i.val < ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields) := by omega
        have hr_lt : i.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields < (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := by
          have := i.isLt; simp [hps, hfds, hrec] at this; omega
        have hsub : i.val - (ps ++ fds).size = i.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by
          simp [hps, hfds]; omega
        simp only [args', mkArg, Fin.val_cast, h1', h2', ↓reduceDIte]
        have hget : recFds[i.val - (ps ++ fds).size]'(by simp [hps, hfds, hrec]; omega) =
            recFds[i.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields]'(by omega) := by
          congr 1
        rw [hget]
        exact hdrec ⟨i.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields, hr_lt⟩
  · rw [← apps_eq_applySpine_reverse]
    have hHinst : H.instL ls = canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => (⟦rls j⟧ : Level ℓ){ls}) := by
      unfold H HeadSpec.instL canonCtorHeadSpec ctorHeadSpec
      simp only [Ctx.instL_append, Ctx.instL_instL, Expr.inst_ctor, Expr.inst_ind, Expr.inst_var,
        Ctor.targetIndex_instL, InstLevel.inst_tuple]
      congr 1; congr 1
      change Tele.map _ (Tele.castEnd _ _) = Tele.castEnd _ _
      rw [Tele.map_castEnd]; congr 1
      change (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η (fun j => ⟦rls j⟧) .var){ls} = _
      rw [Ctor.fieldTele_instL]; simp [InstLevel.inst_tuple, Expr.inst_var]
    have ⟨hTele, hBody⟩ := hHinst ▸ canonCtorHeadSpec_wf (η := η) (s := ⟨s, hs⟩) (c := ⟨c, hc⟩)
      (ls := fun j => (⟦rls j⟧ : Level ℓ){ls}) hE
    have hxs_eq : (fun i : Fin (ps ++ fds ++ recFds).size => (args' i){ls}.subst σ) =
        (fun i : Fin H.arity => (mkArg i){ls}.subst σ) ∘ Fin.cast hsz := rfl
    have happs_cast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (f : Expr ζ ℓ' n) (g : Fin m₂ → Expr ζ ℓ' n),
        f.apps (g ∘ Fin.cast hm) = f.apps g := by rintro _ _ rfl _ _; rfl
    rw [hxs_eq, happs_cast hsz]
    obtain ⟨ps₁, fds₁, rec₁, hps₁, hfds₁, hrec₁, _⟩ :=
      Defeq.ctor_inv (by dsimp only [Expr.inst_ctor, Expr.subst] at ht; exact ht)
    have hxsWF : E[Γ] ⊢ (fun i : Fin H.arity => (mkArg i){ls}.subst σ) ⊣ (H.instL ls).tele := by
      let ls' : Fin ι.nlevels → Level ℓ' := fun j => (⟦rls j⟧ : Level ℓ){ls}
      have hB : InductiveWF E η := hE.inductiveWF η
      have hΓp : E[(E.get η).block.params{ls'}] ⊢ ok := by
        simpa using TeleWF.appendCtxWF (hB.params.instLevel (Q := fun _ => True) ls' fun _ => trivial) .nil
      have hvarp : ∀ p, E[(E.get η).block.params{ls'}] ⊢ (.var p : Expr ζ ℓ' ι.nparams) :
          (E.get η).block.paramType ls' .var p := fun p => by
        simpa using hΓp.var p
      have htele_f := hB.fieldTele ⟨s, hs⟩ ⟨c, hc⟩ hΓp hvarp
      have hord_tele := hB.ordinaryFieldTele ⟨s, hs⟩ ⟨c, hc⟩ hvarp
      have hrec_tele := (TeleWF.of_append (by simpa [Ctor.fieldTele] using htele_f)).2
      have h1 : E[Γ] ⊢ Fin.append ps₁ fds₁ ≡
          Fin.append (fun p => (ps' p){ls}.subst σ) (fun f => (fds' f){ls}.subst σ) ⊣
          (E.get η).block.params{ls'} ++
            ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η ls' .var := by
        refine SubstEq.extendFamily hord_tele (Inductive.paramSubstEq hps₁) fun f => ?_
        rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
          Ctx.entry_substN _ _ _ f.val (by omega) (by omega) (by omega) (by omega),
          ← Ctx.entry_instL]
        have hcomp_v : Subst.comp Expr.var ps₁ = ps₁ := rfl
        simpa [ls', InstLevel.inst_tuple, hcomp_v, Ctor.ordinaryFieldExpr, Expr.subst_subst] using hfds₁ f
      have hse := SubstEq.extendFamily hrec_tele h1 fun r => by
        rw [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes]
        have hwk_app : ∀ (e : Expr ζ ℓ' (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)),
            (e.wkN r.val).subst (Fin.append (Fin.append ps₁ fds₁) fun previous : Fin r.val => rec₁ (previous.castLE r.isLt.le)) =
            e.subst (Fin.append ps₁ fds₁) := fun e => by
          rw [Expr.wkN_eq_subst, Expr.subst_subst]
          congr 1; funext v; simp [Subst.comp, Ren.wkN, Fin.append_left]
        rw [hwk_app, RecField.instantiatedType_subst]
        have hcomp_p : Subst.comp (fun i : Fin ι.nparams => (Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields i) : Expr ζ ℓ' _))
            (Fin.append ps₁ fds₁) = ps₁ := by
          funext p; simp [Subst.comp, Fin.append_left]
        have hcomp_b : Subst.comp (Fin.append (fun i : Fin ι.nparams => (Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields i) : Expr ζ ℓ' _))
            (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)) (Fin.append ps₁ fds₁) = Fin.append ps₁ fds₁ := by
          funext v; cases v using Fin.addCases with
          | left p => simp [Subst.comp, Fin.append_left]
          | right f => simp [Subst.comp, Fin.append_right, Expr.boundVars]
        simpa [ls', InstLevel.inst_tuple, hcomp_p, hcomp_b, Ctor.recursiveFieldExpr] using hrec₁ r
      have hfullCtx := TeleWF.appendCtxWF hrec_tele (TeleWF.appendCtxWF hord_tele hΓp)
      have hrecWF : E[Γ] ⊢ Fin.append (Fin.append (fun p => (ps' p){ls}.subst σ) (fun f => (fds' f){ls}.subst σ))
          (fun r => (recFds' r){ls}.subst σ) ⊣
          ((E.get η).block.params{ls'} ++
            ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η ls' .var) ++
            ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η ls'
              (fun i => Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields i))
              (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
              (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl := by
        intro v
        have ⟨u, hty⟩ := hfullCtx.get v
        exact Defeq.defeqDF (Defeq.substitution_congr hfullCtx hse hty) (hse v).right
      have hmk : ∀ v : Fin H.arity, (mkArg v){ls}.subst σ =
          Fin.append (Fin.append (fun p => (ps' p){ls}.subst σ) (fun f => (fds' f){ls}.subst σ))
            (fun r => (recFds' r){ls}.subst σ) (v.cast (Nat.add_assoc ..).symm) := fun v => by
        have hv := v.isLt
        dsimp only [H, canonCtorHeadSpec, ctorHeadSpec] at hv
        dsimp [mkArg]
        by_cases h1 : v.val < ι.nparams
        · simp [h1]; have : v.cast (Nat.add_assoc ..).symm = Fin.castAdd _ (Fin.castAdd _ ⟨v.val, h1⟩) := Fin.ext rfl
          rw [this, Fin.append_left, Fin.append_left]
        · by_cases h2 : v.val < ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields
          · simp [h1, h2]
            have : v.cast (Nat.add_assoc ..).symm = Fin.castAdd _ (Fin.natAdd _ ⟨v.val - ι.nparams, by omega⟩) :=
              Fin.ext (by change v.val = _; simp; omega)
            rw [this, Fin.append_left, Fin.append_right]
          · simp [h1, h2]
            have : v.cast (Nat.add_assoc ..).symm = Fin.natAdd _ ⟨v.val - ι.nparams - (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields, by omega⟩ :=
              Fin.ext (by change v.val = _; simp; omega)
            rw [this, Fin.append_right]
      have hcastWF : ∀ {b b' : Nat} (hm : b = b') (Γ₁ : Ctx ζ ℓ' 0 b) (Γ₂ : Ctx ζ ℓ' 0 b')
          (hΓeq : Γ₁ ≍ Γ₂) (τ₁ : Subst ζ ℓ' b n) (τ₂ : Subst ζ ℓ' b' n)
          (hτ : ∀ w : Var b', τ₂ w = τ₁ (w.cast hm.symm)),
          E[Γ] ⊢ τ₁ ⊣ Γ₁ → E[Γ] ⊢ τ₂ ⊣ Γ₂ := by
        rintro b _ rfl Γ₁ Γ₂ hΓeq τ₁ τ₂ hτ hwf
        cases eq_of_heq hΓeq
        have : τ₂ = τ₁ := funext hτ
        rwa [this]
      refine hcastWF (Nat.add_assoc ..) _ _ ?_ _ _ hmk hrecWF
      have h1cast : ∀ {a b b' : Nat} (hm : b = b') (Δ : Ctx ζ ℓ' a b), Δ ≍ Δ.castEnd hm := by
        rintro _ _ _ rfl _; rfl
      have hTeleHEq : ((E.get η).block.params{ls'} ++
            ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η ls' .var) ++
            ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η ls'
              (fun i => Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields i))
              (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
              (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl ≍
          (canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ ls').tele := by
        have hassoc : ((E.get η).block.params{ls'} ++
                ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldTele η ls' .var) ++
              ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldTeleAux (E.get η).block η ls'
                (fun i => Expr.var (Fin.castAdd (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields i))
                (Expr.boundVars ι.nparams (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields 0)
                (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields le_rfl =
            (E.get η).block.params{ls'} ++
              ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η ls' .var := by
          dsimp only [Ctor.fieldTele]
          simp only [expr_wkN_var]
          exact Tele.append_assoc ..
        rw [hassoc]
        exact congr(Tele.append (c := $(Nat.add_assoc ..)) $rfl $(h1cast (Nat.add_assoc ..) _))
      have hEqTele : ∀ {A B : HeadSpec ζ ℓ'}, A = B → B.tele ≍ A.tele := by
        rintro _ _ rfl; rfl
      exact hTeleHEq.trans (hEqTele hHinst)
    have hbodyEq : ((H.instL ls).body).subst (fun i : Fin H.arity => (mkArg i){ls}.subst σ) =
        ((Expr.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds'){ls}).subst σ := by
      dsimp only [H, HeadSpec.instL, canonCtorHeadSpec, ctorHeadSpec, Perm.id,
        Expr.subst, Expr.inst_ctor, Expr.inst_var, InstLevel.inst_tuple]
      congr 1
      · funext p; simp [mkArg, p.isLt]
      · funext f; simp [mkArg, show ¬ (ι.nparams + f.val < ι.nparams) by omega, f.isLt]
      · funext r
        simp only [mkArg, id, Fin.val_natAdd,
          show ¬ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val) < ι.nparams) by omega,
          show ¬ (ι.nparams + ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields + r.val) < ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields) by omega,
          ↓reduceDIte]
        congr 3; apply Fin.ext; simp
    rw [← hbodyEq] at ht ⊢
    exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem asHeadApp_forward_recr_args {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}
    {ι : IndSig} {s : ι.SortIdx}
    {fps fms fmins fis : Array KExpr} {fmaj : KExpr}
    {ps' : Fin ι.nparams → Expr ζ ℓ k}
    {ms' : ι.SortIdx → Expr ζ ℓ k}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ k}
    {is' : Fin (ι.allNindices s) → Expr ζ ℓ k}
    {maj' : Expr ζ ℓ k}
    (hps : fps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (fps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : fms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, KExpr.Denotes E ℓ k (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : fmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      KExpr.Denotes E ℓ k (fmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : fis.size = ι.allNindices s)
    (hdis : ∀ i : Fin (ι.allNindices s), KExpr.Denotes E ℓ k (fis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : KExpr.Denotes E ℓ k fmaj maj')
    (hsz : (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size = ι.recrEnd s)
    (i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size) :
    KExpr.Denotes E ℓ k (fps ++ fms ++ fmins ++ fis ++ #[fmaj])[i.val]
      ((fun j : Fin (ι.recrEnd s) =>
        if h1 : j.val < ι.nparams then ps' ⟨j.val, h1⟩
        else if h2 : j.val < ι.nparams + ι.motiveCount then
          flattenMotives ms' ⟨j.val - ι.nparams, by omega⟩
        else if h3 : j.val < ι.nparams + ι.motiveCount + ι.minorCount then
          flattenMinors mins' ⟨j.val - ι.nparams - ι.motiveCount, by omega⟩
        else if h4 : j.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s then
          is' ⟨j.val - ι.nparams - ι.motiveCount - ι.minorCount, by omega⟩
        else maj') (i.cast hsz)) := by
  dsimp only
  by_cases h1 : i.val < fps.size
  · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
      Array.getElem_append_left (by simp; omega), Array.getElem_append_left h1]
    have h1' : i.val < ι.nparams := by omega
    simpa [h1'] using hdps ⟨i.val, h1'⟩
  · by_cases h2 : i.val < fps.size + fms.size
    · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
        Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
      have h1' : ¬ (i.val < ι.nparams) := by omega
      have h2' : i.val < ι.nparams + ι.motiveCount := by omega
      simp only [Fin.val_cast, h1', h2', ↓reduceDIte]
      by_cases hms_s : i.val - ι.nparams < ι.nsorts
      · have hd := hdms (.inl ⟨i.val - ι.nparams, hms_s⟩)
        simpa [flattenMotives, hms_s, IndSig.motiveIdx, hps] using hd
      · have ha_lt : i.val - ι.nparams - ι.nsorts < ι.nnested := by
          dsimp [IndSig.motiveCount] at h2'; omega
        have hd := hdms (.inr ⟨i.val - ι.nparams - ι.nsorts, ha_lt⟩)
        have hidx : ι.motiveIdx (.inr ⟨i.val - ι.nparams - ι.nsorts, ha_lt⟩) = i.val - fps.size := by
          simp [IndSig.motiveIdx, hps]; omega
        simpa [flattenMotives, hms_s, hidx] using hd
    · by_cases h3 : i.val < fps.size + fms.size + fmins.size
      · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
          Array.getElem_append_right (by simp; omega)]
        have h1' : ¬ (i.val < ι.nparams) := by omega
        have h2' : ¬ (i.val < ι.nparams + ι.motiveCount) := by omega
        have h3' : i.val < ι.nparams + ι.motiveCount + ι.minorCount := by omega
        simp only [Fin.val_cast, h1', h2', h3', ↓reduceDIte, flattenMinors]
        set mIdx : Fin ι.minorCount := ⟨i.val - ι.nparams - ι.motiveCount, by omega⟩
        have hd := hdmins (decodeMinorIdx ι mIdx).1 (decodeMinorIdx ι mIdx).2
        have hidx : ι.minorIdx (decodeMinorIdx ι mIdx).1 (decodeMinorIdx ι mIdx).2 = i.val - (fps ++ fms).size := by
          rw [minorIdx_decodeMinorIdx]; simp [mIdx, hps, hms]; omega
        simpa [hidx] using hd
      · by_cases h4 : i.val < fps.size + fms.size + fmins.size + fis.size
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by simp; omega)]
          have h1' : ¬ (i.val < ι.nparams) := by omega
          have h2' : ¬ (i.val < ι.nparams + ι.motiveCount) := by omega
          have h3' : ¬ (i.val < ι.nparams + ι.motiveCount + ι.minorCount) := by omega
          have h4' : i.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s := by omega
          have hsub : i.val - (fps ++ fms ++ fmins).size = i.val - ι.nparams - ι.motiveCount - ι.minorCount := by
            simp [hps, hms, hmins]; omega
          simp only [Fin.val_cast, h1', h2', h3', h4', ↓reduceDIte]
          have hgetI : fis[i.val - (fps ++ fms ++ fmins).size]'(by simp; omega) =
              fis[i.val - ι.nparams - ι.motiveCount - ι.minorCount]'(by omega) := by
            congr 1
          rw [hgetI]
          exact hdis ⟨i.val - ι.nparams - ι.motiveCount - ι.minorCount, by omega⟩
        · rw [Array.getElem_append_right (by simp; omega)]
          have h0 : i.val - (fps ++ fms ++ fmins ++ fis).size = 0 := by
            have := i.isLt; simp at this; simp; omega
          have h1' : ¬ (i.val < ι.nparams) := by omega
          have h2' : ¬ (i.val < ι.nparams + ι.motiveCount) := by omega
          have h3' : ¬ (i.val < ι.nparams + ι.motiveCount + ι.minorCount) := by omega
          have h4' : ¬ (i.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s) := by omega
          simpa [h1', h2', h3', h4', h0] using hdmaj

private theorem asHeadApp_forward_recr_subEq {ζ : Sigs} {ℓ ℓ' k n : Nat}
    {ι : IndSig} {s : ι.SortIdx}
    {ps' : Fin ι.nparams → Expr ζ ℓ k}
    {ms' : ι.SortIdx → Expr ζ ℓ k}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ k}
    {is' : Fin (ι.allNindices s) → Expr ζ ℓ k}
    {maj' : Expr ζ ℓ k}
    (ls : Fin ℓ → Level ℓ') (σ : Subst ζ ℓ' k n) :
    (fun i : Fin (ι.recrEnd s) =>
      (if h1 : i.val < ι.nparams then ps' ⟨i.val, h1⟩
       else if h2 : i.val < ι.nparams + ι.motiveCount then
         flattenMotives ms' ⟨i.val - ι.nparams, by omega⟩
       else if h3 : i.val < ι.nparams + ι.motiveCount + ι.minorCount then
         flattenMinors mins' ⟨i.val - ι.nparams - ι.motiveCount, by omega⟩
       else if h4 : i.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s then
         is' ⟨i.val - ι.nparams - ι.motiveCount - ι.minorCount, by omega⟩
       else maj'){ls}.subst σ) =
    Inductive.recrSubst (s := s)
      (fun p => (ps' p){ls}.subst σ) (fun t => (ms' t){ls}.subst σ)
      (fun t c => (mins' t c){ls}.subst σ) (fun i => (is' i){ls}.subst σ) (maj'{ls}.subst σ) := by
  funext i
  obtain ⟨b, hb⟩ := IndSig.RecrBinder.resolve_surjective i
  rw [← hb]
  cases b with
  | param p =>
    rw [Inductive.recrSubst_param]
    simp [IndSig.RecrBinder.resolve, p.isLt]
  | motive t =>
    rw [Inductive.recrSubst_motive]
    have ht1 : ¬ ((IndSig.RecrBinder.motive (s := s) t).resolve.val < ι.nparams) := by
      cases t <;> simp [IndSig.RecrBinder.resolve]
      omega
    have ht2 : (IndSig.RecrBinder.motive (s := s) t).resolve.val < ι.nparams + ι.motiveCount := by
      cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motiveCount] <;> omega
    simp only [ht1, ht2, ↓reduceDIte]
    cases t with
    | inl s₀ => simp [IndSig.RecrBinder.resolve, flattenMotives, s₀.isLt]
    | inr a =>
      have hna : ¬ (ι.nparams + ι.nsorts + a.val - ι.nparams < ι.nsorts) := by omega
      simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
        flattenMotives, hna, ↓reduceDIte]
      congr 4; apply Fin.ext; dsimp; omega
  | case t c =>
    rw [Inductive.recrSubst_case]
    have hc1 : ¬ ((IndSig.RecrBinder.case (s := s) t c).resolve.val < ι.nparams) := by
      cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd] <;> omega
    have hc2 : ¬ ((IndSig.RecrBinder.case (s := s) t c).resolve.val < ι.nparams + ι.motiveCount) := by
      cases t <;> simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.motiveCount] <;> omega
    have hc3 : (IndSig.RecrBinder.case (s := s) t c).resolve.val < ι.nparams + ι.motiveCount + ι.minorCount := by
      have hmc' := minorCount_eq_finSum ι
      cases t with
      | inl s₀ =>
        have hlt := (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt
        simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
          IndSig.motivesEnd, IndSig.motiveCount]
        omega
      | inr a =>
        have hlt := (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt
        simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
          IndSig.motivesEnd, IndSig.motiveCount]
        omega
    simp only [hc1, hc2, hc3, ↓reduceDIte, flattenMinors]
    have hmi : (⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val - ι.nparams - ι.motiveCount, by omega⟩ : Fin ι.minorCount) =
        ⟨ι.minorIdx t c, ι.minorIdx_lt t c⟩ := by
      apply Fin.ext
      cases t with
      | inl s₀ =>
        simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
          IndSig.motivesEnd, IndSig.motiveCount, IndSig.minorIdx, encodeSigma_val,
          primaryMinorOffset_eq_prefixSum]
        omega
      | inr a =>
        simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
          IndSig.motivesEnd, IndSig.motiveCount, IndSig.minorIdx, encodeSigma_val,
          auxMinorOffset_eq_prefixSum]
        omega
    rw [hmi, decodeMinorIdx_minorIdx]
  | index idx =>
    rw [Inductive.recrSubst_index]
    have hi1 := minorCount_eq_finSum ι
    have h1' : ¬ ((IndSig.RecrBinder.index (s := s) idx).resolve.val < ι.nparams) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd, IndSig.casesEnd, IndSig.motivesEnd]; omega
    have h2' : ¬ ((IndSig.RecrBinder.index (s := s) idx).resolve.val < ι.nparams + ι.motiveCount) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    have h3' : ¬ ((IndSig.RecrBinder.index (s := s) idx).resolve.val < ι.nparams + ι.motiveCount + ι.minorCount) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    have h4' : (IndSig.RecrBinder.index (s := s) idx).resolve.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    simp only [h1', h2', h3', h4', ↓reduceDIte]
    congr 3; apply Fin.ext
    simp only [IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]
    omega
  | major =>
    rw [Inductive.recrSubst_major]
    have hi1 := minorCount_eq_finSum ι
    have h1' : ¬ ((IndSig.RecrBinder.major (s := s)).resolve.val < ι.nparams) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_last, IndSig.casesEnd, IndSig.motivesEnd]; omega
    have h2' : ¬ ((IndSig.RecrBinder.major (s := s)).resolve.val < ι.nparams + ι.motiveCount) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_last, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    have h3' : ¬ ((IndSig.RecrBinder.major (s := s)).resolve.val < ι.nparams + ι.motiveCount + ι.minorCount) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_last, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    have h4' : ¬ ((IndSig.RecrBinder.major (s := s)).resolve.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s) := by
      simp only [IndSig.RecrBinder.resolve, Fin.val_last, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]; omega
    simp only [h1', h2', h3', h4', ↓reduceDIte]

private theorem asHeadApp_forward_recr {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat}
    {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : ι.SortIdx}
    {flsL : Array FLevel} {fl : FLevel}
    {fps fms fmins fis : Array KExpr} {fmaj : KExpr}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {ps' : Fin ι.nparams → Expr ζ ℓ k}
    {ms' : ι.SortIdx → Expr ζ ℓ k}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ k}
    {is' : Fin (ι.allNindices s) → Expr ζ ℓ k}
    {maj' : Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hs : sNat = IndSig.sortIdxToSum s)
    (hls : flsL.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (flsL[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : fps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (fps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : fms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, KExpr.Denotes E ℓ k (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : fmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      KExpr.Denotes E ℓ k (fmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : fis.size = ι.allNindices s)
    (hdis : ∀ i : Fin (ι.allNindices s), KExpr.Denotes E ℓ k (fis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : KExpr.Denotes E ℓ k fmaj maj') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.recr pos sNat flsL fl) H ∧
      (∀ i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size,
        KExpr.Denotes E ℓ k (fps ++ fms ++ fmins ++ fis ++ #[fmaj])[i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size => (args' i){ls}.subst σ).reverse : T) := by
  let H := recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧
  have hmc := minorCount_eq_finSum ι
  have hsz : (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size = H.arity := by
    simp only [Array.size_append, Array.size_singleton, H, recrHeadSpec, hps, hms, hmins, his,
      IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]
    omega
  let mkArg : Fin H.arity → Expr ζ ℓ k := fun i =>
    if h1 : i.val < ι.nparams then ps' ⟨i.val, h1⟩
    else if h2 : i.val < ι.nparams + ι.motiveCount then
      flattenMotives ms' ⟨i.val - ι.nparams, by omega⟩
    else if h3 : i.val < ι.nparams + ι.motiveCount + ι.minorCount then
      flattenMinors mins' ⟨i.val - ι.nparams - ι.motiveCount, by omega⟩
    else if h4 : i.val < ι.nparams + ι.motiveCount + ι.minorCount + ι.allNindices s then
      is' ⟨i.val - ι.nparams - ι.motiveCount - ι.minorCount, by omega⟩
    else maj'
  let args' : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size → Expr ζ ℓ k := fun i => mkArg (i.cast hsz)
  rw [sortIdxToSum_eq_map] at hs
  refine ⟨H, args', .recr hlu hs hls hdls hdl,
    fun i => asHeadApp_forward_recr_args hps hdps hms hdms hmins hdmins his hdis hdmaj hsz i,
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  rw [← apps_eq_applySpine_reverse]
  have hHinst : H.instL ls = recrHeadSpec E η s (fun j => (⟦rls j⟧ : Level ℓ){ls}) ((⟦rl⟧ : Level ℓ){ls}) := by
    unfold H HeadSpec.instL recrHeadSpec
    rw [allRecrTele_instL]
    simp only [IndSig.recrBody, Inductive.motiveResult_instL, Expr.inst_recr, Expr.inst_var, InstLevel.inst_tuple]
    rfl
  have hxs_eq : (fun i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size => (args' i){ls}.subst σ) =
      (fun i : Fin H.arity => (mkArg i){ls}.subst σ) ∘ Fin.cast hsz := rfl
  have happs_cast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (f : Expr ζ ℓ' n) (g : Fin m₂ → Expr ζ ℓ' n),
      f.apps (g ∘ Fin.cast hm) = f.apps g := by rintro _ _ rfl _ _; rfl
  rw [hxs_eq, happs_cast hsz]
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallow, hps₁, hms₁, hmins₁, his₁, hmaj₁, _, _⟩ :=
    Defeq.recr_inv (by dsimp only [Expr.inst_recr, Expr.subst] at ht; exact ht)
  have ⟨hTele, hBody⟩ := hHinst ▸ recrHeadSpec_wf (η := η) (s := s) hE hallow
  have hsubEq : (fun i : Fin H.arity => (mkArg i){ls}.subst σ) =
      Inductive.recrSubst (s := s)
        (fun p => (ps' p){ls}.subst σ) (fun t => (ms' t){ls}.subst σ)
        (fun t c => (mins' t c){ls}.subst σ) (fun i => (is' i){ls}.subst σ) (maj'{ls}.subst σ) :=
    asHeadApp_forward_recr_subEq ls σ
  have hxsWF : E[Γ] ⊢ (fun i : Fin H.arity => (mkArg i){ls}.subst σ) ⊣ (H.instL ls).tele := by
    rw [hsubEq]
    have hTele' : E[E.allRecrTele η s (fun j => (⟦rls j⟧ : Level ℓ){ls}) ((⟦rl⟧ : Level ℓ){ls})] ⊢ ok := by
      dsimp only [H, HeadSpec.instL, recrHeadSpec] at hTele
      rwa [allRecrTele_instL] at hTele
    have hse : E[Γ] ⊢ Inductive.recrSubst (s := s) ps₁ ms₁ mins₁ is₁ maj₁ ≡
        Inductive.recrSubst (s := s)
          (fun p => (ps' p){ls}.subst σ) (fun t => (ms' t){ls}.subst σ)
          (fun t c => (mins' t c){ls}.subst σ) (fun i => (is' i){ls}.subst σ) (maj'{ls}.subst σ) ⊣
        E.allRecrTele η s (fun j => (⟦rls j⟧ : Level ℓ){ls}) ((⟦rl⟧ : Level ℓ){ls}) := by
      intro v
      obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
      rw [E.allRecrTele_get_subst]
      cases b with
      | param p =>
        rw [Inductive.recrSubst_param, Inductive.recrSubst_param]
        simpa only [Env.recrBinderType, InstLevel.inst_tuple] using hps₁ p
      | motive t =>
        rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]
        simpa only [Env.recrBinderType, InstLevel.inst_tuple, InstLevel.inst] using hms₁ t
      | case t c =>
        rw [Inductive.recrSubst_case, Inductive.recrSubst_case]
        simpa only [Env.recrBinderType, InstLevel.inst_tuple, InstLevel.inst] using hmins₁ t c
      | index i =>
        rw [Inductive.recrSubst_index, Inductive.recrSubst_index]
        simpa only [Env.recrBinderType, InstLevel.inst_tuple] using his₁ i
      | major =>
        rw [Inductive.recrSubst_major, Inductive.recrSubst_major]
        simpa only [Env.recrBinderType, InstLevel.inst_tuple] using hmaj₁
    intro v
    dsimp only [H, HeadSpec.instL, recrHeadSpec]
    rw [allRecrTele_instL]
    have ⟨u, hty⟩ := hTele'.get v
    exact Defeq.defeqDF (Defeq.substitution_congr hTele' hse hty) (hse v).right
  have hbodyEq : ((H.instL ls).body).subst (fun i : Fin H.arity => (mkArg i){ls}.subst σ) =
      ((Expr.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj'){ls}).subst σ := by
    rw [hsubEq]
    dsimp only [H, HeadSpec.instL, recrHeadSpec, Expr.subst, Expr.inst_recr, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    · funext p; exact Inductive.recrSubst_param _ _ _ _ _ p
    · funext t; exact Inductive.recrSubst_motive _ _ _ _ _ t
    · funext t c; exact Inductive.recrSubst_case _ _ _ _ _ t c
    · funext i; exact Inductive.recrSubst_index _ _ _ _ _ i
    · exact Inductive.recrSubst_major _ _ _ _ _
  rw [← hbodyEq] at ht ⊢
  exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem substWF_of_headSpec_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {A B : HeadSpec ζ ℓ} (h : A = B)
    {σ : Fin B.arity → Expr ζ ℓ n}
    (hwf : E[Γ] ⊢ σ ⊣ B.tele) :
    E[Γ] ⊢ (fun i : Fin A.arity => σ (i.cast (congrArg HeadSpec.arity h))) ⊣ A.tele := by
  subst h; exact hwf

private theorem substEq_of_headSpec_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {A B : HeadSpec ζ ℓ} (h : A = B)
    {σ₁ σ₂ : Fin B.arity → Expr ζ ℓ n}
    (hse : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ B.tele) :
    E[Γ] ⊢ (fun i : Fin A.arity => σ₁ (i.cast (congrArg HeadSpec.arity h))) ≡
      (fun i : Fin A.arity => σ₂ (i.cast (congrArg HeadSpec.arity h))) ⊣ A.tele := by
  subst h; exact hse

private theorem asHeadApp_forward_quot {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fl : FLevel} {rl : RawLevel ℓ} {fα fr : KExpr} {α' r' : Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl rl)
    (hα : KExpr.Denotes E ℓ k fα α')
    (hr : KExpr.Denotes E ℓ k fr r') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin #[fα, fr].size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.quot pos .type #[fl]) H ∧
      (∀ i : Fin #[fα, fr].size, KExpr.Denotes E ℓ k #[fα, fr][i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.quot η ⟦rl⟧ α' r'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.quot η ⟦rl⟧ α' r'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin #[fα, fr].size => (args' i){ls}.subst σ).reverse : T) := by
  let H := (quotHeadSpec E η .type [⟦rl⟧]).get rfl
  refine ⟨H, ![α', r'], .quot hlu (rls := [rl]) rfl (fun j hj => by match j, hj with | 0, _ => exact hl) rfl,
    fun i => by match i with | ⟨0, _⟩ => exact hα | ⟨1, _⟩ => exact hr, fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  rw [← apps_eq_applySpine_reverse]
  have hHinst : H.instL ls = (quotHeadSpec E η .type [(⟦rl⟧ : Level ℓ){ls}]).get rfl := by
    dsimp only [H, quotHeadSpec, Option.get, HeadSpec.instL, Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
    simp only [Ctx.inst_nil, Ctx.inst_snoc, Expr.inst_sort, Expr.inst_forallE, Expr.inst_var, Expr.inst_quot, Level.inst_zero, QuotRule.inst_level]
  have ⟨hTele0, hBody0⟩ := quotHeadSpec_wf (η := η) (kind := .type) (ls := [(⟦rl⟧ : Level ℓ){ls}]) hE rfl
  have hTele : E[(H.instL ls).tele] ⊢ ok := hHinst ▸ hTele0
  have hBody : E[(H.instL ls).tele] ⊢ (H.instL ls).body : (H.instL ls).ret := hHinst ▸ hBody0
  obtain ⟨hαt, hrt⟩ := Defeq.quot_formation_inv (by dsimp only [Expr.inst_quot, Expr.subst] at ht; exact ht)
  have hxsWF : E[Γ] ⊢ (fun i : Fin 2 => (![α', r'] i){ls}.subst σ) ⊣ (H.instL ls).tele := by
    refine substWF_of_headSpec_eq (σ := fun i : Fin 2 => (![α', r'] i){ls}.subst σ) hHinst (fun v => ?_)
    dsimp only [quotHeadSpec, Option.get]
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) v
    · rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, Ctx.get_castSucc, Ctx.get_last,
        Expr.wk_subst, Expr.wk_subst]
      exact hαt
    · rw [show Fin.succ (0 : Fin 1) = Fin.last 1 from rfl, Ctx.get_last, Expr.wk_subst]
      dsimp only [Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
      exact hrt
  have hbodyEq : (H.instL ls).body.subst (fun i : Fin 2 => (![α', r'] i){ls}.subst σ) =
      ((Expr.quot η ⟦rl⟧ α' r'){ls}).subst σ := by
    dsimp only [H, HeadSpec.instL, quotHeadSpec, Option.get, Expr.subst, Expr.inst_quot, Expr.inst_var]
    rfl
  rw [← hbodyEq] at ht ⊢
  exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem asHeadApp_forward_quotMk {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fl : FLevel} {rl : RawLevel ℓ} {fα fr fa : KExpr} {α' r' a' : Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl rl)
    (hα : KExpr.Denotes E ℓ k fα α')
    (hr : KExpr.Denotes E ℓ k fr r')
    (ha : KExpr.Denotes E ℓ k fa a') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin #[fα, fr, fa].size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.quot pos .mk #[fl]) H ∧
      (∀ i : Fin #[fα, fr, fa].size, KExpr.Denotes E ℓ k #[fα, fr, fa][i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.quotMk η ⟦rl⟧ α' r' a'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.quotMk η ⟦rl⟧ α' r' a'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin #[fα, fr, fa].size => (args' i){ls}.subst σ).reverse : T) := by
  let H := (quotHeadSpec E η .mk [⟦rl⟧]).get rfl
  refine ⟨H, ![α', r', a'], .quot hlu (rls := [rl]) rfl (fun j hj => by match j, hj with | 0, _ => exact hl) rfl,
    fun i => by match i with | ⟨0, _⟩ => exact hα | ⟨1, _⟩ => exact hr | ⟨2, _⟩ => exact ha,
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  rw [← apps_eq_applySpine_reverse]
  have hHinst : H.instL ls = (quotHeadSpec E η .mk [(⟦rl⟧ : Level ℓ){ls}]).get rfl := by
    dsimp only [H, quotHeadSpec, Option.get, HeadSpec.instL, Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
    simp only [Ctx.inst_nil, Ctx.inst_snoc, Expr.inst_sort, Expr.inst_forallE, Expr.inst_var, Expr.inst_quot, Expr.inst_quotMk, Level.inst_zero]
  have ⟨hTele0, hBody0⟩ := quotHeadSpec_wf (η := η) (kind := .mk) (ls := [(⟦rl⟧ : Level ℓ){ls}]) hE rfl
  have hTele : E[(H.instL ls).tele] ⊢ ok := hHinst ▸ hTele0
  have hBody : E[(H.instL ls).tele] ⊢ (H.instL ls).body : (H.instL ls).ret := hHinst ▸ hBody0
  obtain ⟨α₁, r₁, a₁, hαt, hrt, hat, _⟩ := Defeq.quotMk_prem (by dsimp only [Expr.inst_quotMk, Expr.subst] at ht; exact ht)
  have hse : E[Γ] ⊢ ![α₁, r₁, a₁] ≡ (fun i : Fin 3 => (![α', r', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := by
    refine substEq_of_headSpec_eq (σ₁ := ![α₁, r₁, a₁]) (σ₂ := fun i : Fin 3 => (![α', r', a'] i){ls}.subst σ) hHinst (fun v => ?_)
    dsimp only [quotHeadSpec, Option.get]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)) v
    · rw [show (0 : Fin 3) = (Fin.last 0).castSucc.castSucc from rfl, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
        Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
      exact hαt
    · rw [show Fin.succ (0 : Fin 2) = (Fin.last 1).castSucc from rfl, Ctx.get_castSucc, Ctx.get_last,
        Expr.wk_subst, Expr.wk_subst]
      dsimp only [Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
      exact hrt
    · rw [show Fin.succ (Fin.succ (0 : Fin 1)) = Fin.last 2 from rfl, Ctx.get_last, Expr.wk_subst]
      exact hat
  have hxsWF : E[Γ] ⊢ (fun i : Fin 3 => (![α', r', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := fun v => by
    have ⟨u, hty⟩ := hTele.get v
    exact Defeq.defeqDF (Defeq.substitution_congr hTele hse hty) (hse v).right
  have hbodyEq : (H.instL ls).body.subst (fun i : Fin 3 => (![α', r', a'] i){ls}.subst σ) =
      ((Expr.quotMk η ⟦rl⟧ α' r' a'){ls}).subst σ := by
    dsimp only [H, HeadSpec.instL, quotHeadSpec, Option.get, Expr.subst, Expr.inst_quotMk, Expr.inst_var]
    rfl
  rw [← hbodyEq] at ht ⊢
  exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem expr_wk_var_lt {ζ : Sigs} {ℓ n : Nat} (v : Var n) :
    (Expr.var v : Expr ζ ℓ n).wk = .var v.castSucc := by
  dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
  rw [dite_eq_left v.isLt]

private theorem subst_lift_last_eq {ζ : Sigs} {ℓ n m : Nat} (σ : Subst ζ ℓ n m) :
    σ.lift (Fin.last n) = .var (Fin.last m) := by
  dsimp only [Subst.lift]
  rw [dite_eq_right (by dsimp only [Fin.last]; omega)]

private theorem subst_lift_castSucc_eq {ζ : Sigs} {ℓ n m : Nat} (σ : Subst ζ ℓ n m) (v : Var n) :
    σ.lift v.castSucc = (σ v).wk := by
  dsimp only [Subst.lift]
  rw [dite_eq_left (by dsimp only [Fin.castSucc]; exact v.isLt)]
  rfl

private theorem quotLift_compat_subst {ζ : Sigs} {ℓ' n : Nat}
    (ηeq : Head ζ (.inductive Eq.sig)) (v : Level ℓ')
    (α₁ r₁ β₁ f₁ h₁ a₁ : Expr ζ ℓ' n) :
    (Quot.compatType ηeq v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
        (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)).subst
          (Subst.wk.comp (Subst.wk.comp ![α₁, r₁, β₁, f₁, h₁, a₁])) =
      Quot.compatType ηeq v α₁ r₁ β₁ f₁ := by
  have hcomp : Subst.wk.comp (Subst.wk.comp ![α₁, r₁, β₁, f₁, h₁, a₁]) = ![α₁, r₁, β₁, f₁] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))) i
  rw [hcomp]
  dsimp only [Quot.compatType, Quot.eqApp, Expr.appList, List.foldl, Expr.prop, Expr.subst]
  simp only [subst_lift_last_eq, subst_lift_castSucc_eq, expr_wk_var_lt]
  congr 3; congr 2
  · funext a
    refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) a
    · dsimp only [Matrix.cons_val_zero, Expr.subst]
      rw [subst_lift_castSucc_eq, subst_lift_castSucc_eq, subst_lift_castSucc_eq]; rfl
    · rw [Matrix.cons_val_succ, Matrix.cons_val_succ]
      dsimp only [Matrix.cons_val_zero, Expr.subst]
      rw [subst_lift_castSucc_eq, subst_lift_castSucc_eq, subst_lift_castSucc_eq,
        subst_lift_castSucc_eq, subst_lift_castSucc_eq, subst_lift_last_eq,
        expr_wk_var_lt, expr_wk_var_lt]; rfl
  · funext a
    refine Fin.cases ?_ (fun j => j.elim0) a
    dsimp only [Matrix.cons_val_zero, Expr.subst]
    rw [subst_lift_castSucc_eq, subst_lift_castSucc_eq, subst_lift_castSucc_eq,
      subst_lift_castSucc_eq, subst_lift_last_eq, expr_wk_var_lt]; rfl

private theorem asHeadApp_forward_quotLift_se {ζ : Sigs} {E : Env ζ} {ℓ' n : Nat}
    {Γ : Ctx ζ ℓ' 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)} {u v : Level ℓ'}
    {α₁ r₁ β₁ f₁ h₁ a₁ α₂ r₂ β₂ f₂ h₂ a₂ : Expr ζ ℓ' n}
    (hαt : E[Γ] ⊢ α₁ ≡ α₂ : .sort u)
    (hrt : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβt : E[Γ] ⊢ β₁ ≡ β₂ : .sort v)
    (hft : E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hht : E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead v α₁ r₁ β₁ f₁)
    (hat : E[Γ] ⊢ a₁ ≡ a₂ : .quot η u α₁ r₁) :
    E[Γ] ⊢ ![α₁, r₁, β₁, f₁, h₁, a₁] ≡ ![α₂, r₂, β₂, f₂, h₂, a₂] ⊣
      ((quotHeadSpec E η .lift [u, v]).get rfl).tele := by
  intro w; dsimp only [quotHeadSpec, Option.get]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))) w
  · rw [show (0 : Fin 6) = (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    exact hαt
  · rw [show Fin.succ (0 : Fin 5) = (Fin.last 1).castSucc.castSucc.castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    dsimp only [Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
    exact hrt
  · rw [show Fin.succ (Fin.succ (0 : Fin 4)) = (Fin.last 2).castSucc.castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    exact hβt
  · rw [show Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))) = (Fin.last 3).castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
    exact hft
  · rw [show Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (Fin.last 4).castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_last, Expr.wk_subst, Expr.wk_subst,
      quotLift_compat_subst]
    exact hht
  · rw [show Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = Fin.last 5 from rfl,
      Ctx.get_last, Expr.wk_subst]
    exact hat

private theorem asHeadApp_forward_quotLift {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fl₁ fl₂ : FLevel} {rl₁ rl₂ : RawLevel ℓ}
    {fα fr fβ ff fh fa : KExpr} {α' r' β' f' h' a' : Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl₁ : FLevel.Denotes fl₁ rl₁)
    (hl₂ : FLevel.Denotes fl₂ rl₂)
    (hα : KExpr.Denotes E ℓ k fα α')
    (hr : KExpr.Denotes E ℓ k fr r')
    (hβ : KExpr.Denotes E ℓ k fβ β')
    (hf : KExpr.Denotes E ℓ k ff f')
    (hh : KExpr.Denotes E ℓ k fh h')
    (ha : KExpr.Denotes E ℓ k fa a') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin #[fα, fr, fβ, ff, fh, fa].size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.quot pos .lift #[fl₁, fl₂]) H ∧
      (∀ i : Fin #[fα, fr, fβ, ff, fh, fa].size, KExpr.Denotes E ℓ k #[fα, fr, fβ, ff, fh, fa][i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin #[fα, fr, fβ, ff, fh, fa].size => (args' i){ls}.subst σ).reverse : T) := by
  let H := (quotHeadSpec E η .lift [⟦rl₁⟧, ⟦rl₂⟧]).get rfl
  refine ⟨H, ![α', r', β', f', h', a'],
    .quot hlu (rls := [rl₁, rl₂]) rfl (fun j hj => by match j, hj with | 0, _ => exact hl₁ | 1, _ => exact hl₂) rfl,
    fun i => by match i with
      | ⟨0, _⟩ => exact hα | ⟨1, _⟩ => exact hr | ⟨2, _⟩ => exact hβ
      | ⟨3, _⟩ => exact hf | ⟨4, _⟩ => exact hh | ⟨5, _⟩ => exact ha,
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  rw [← apps_eq_applySpine_reverse]
  have hHinst : H.instL ls = (quotHeadSpec E η .lift [(⟦rl₁⟧ : Level ℓ){ls}, (⟦rl₂⟧ : Level ℓ){ls}]).get rfl := by
    dsimp only [H, quotHeadSpec, Option.get, HeadSpec.instL, Quot.relType, Quot.compatType, Quot.eqApp,
      Expr.appList, List.foldl, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
    simp only [Ctx.inst_nil, Ctx.inst_snoc, Expr.inst_sort, Expr.inst_forallE, Expr.inst_var, Expr.instL_app,
      Expr.inst_ind, Expr.inst_quot, Expr.inst_quotLift, InstLevel.inst_tuple, Level.inst_zero,
      Fin.fun_vecCons, Fin.fun_vecEmpty]
  have ⟨hTele0, hBody0⟩ := quotHeadSpec_wf (η := η) (kind := .lift)
    (ls := [(⟦rl₁⟧ : Level ℓ){ls}, (⟦rl₂⟧ : Level ℓ){ls}]) hE rfl
  have hTele : E[(H.instL ls).tele] ⊢ ok := hHinst ▸ hTele0
  have hBody : E[(H.instL ls).tele] ⊢ (H.instL ls).body : (H.instL ls).ret := hHinst ▸ hBody0
  obtain ⟨α₁, r₁, β₁, f₁, h₁, a₁, hαt, hrt, hβt, hft, hht, hat, _⟩ :=
    Defeq.quotLift_prem (by dsimp only [Expr.inst_quotLift, Expr.subst] at ht; exact ht)
  have hse : E[Γ] ⊢ ![α₁, r₁, β₁, f₁, h₁, a₁] ≡ (fun i : Fin 6 => (![α', r', β', f', h', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := by
    have hfun : (fun i : Fin 6 => (![α', r', β', f', h', a'] i){ls}.subst σ) =
        ![(α'{ls}).subst σ, (r'{ls}).subst σ, (β'{ls}).subst σ, (f'{ls}).subst σ, (h'{ls}).subst σ, (a'{ls}).subst σ] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))))) i
    rw [hfun]
    exact substEq_of_headSpec_eq hHinst (asHeadApp_forward_quotLift_se hαt hrt hβt hft hht hat)
  have hxsWF : E[Γ] ⊢ (fun i : Fin 6 => (![α', r', β', f', h', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := fun v => by
    have ⟨u, hty⟩ := hTele.get v
    exact Defeq.defeqDF (Defeq.substitution_congr hTele hse hty) (hse v).right
  have hbodyEq : (H.instL ls).body.subst (fun i : Fin 6 => (![α', r', β', f', h', a'] i){ls}.subst σ) =
      ((Expr.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a'){ls}).subst σ := by
    dsimp only [H, HeadSpec.instL, quotHeadSpec, Option.get, Expr.subst, Expr.inst_quotLift, Expr.inst_var]
    rfl
  rw [← hbodyEq] at ht ⊢
  exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

private theorem asHeadApp_forward_quotInd_se {ζ : Sigs} {E : Env ζ} {ℓ' n : Nat}
    {Γ : Ctx ζ ℓ' 0 n} {qr : QuotRule} {η : Head ζ (.quot qr)} {u : Level ℓ'}
    {α₁ r₁ β₁ f₁ a₁ α₂ r₂ β₂ f₂ a₂ : Expr ζ ℓ' n}
    (hαt : E[Γ] ⊢ α₁ ≡ α₂ : .sort u)
    (hrt : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβt : E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η u α₁ r₁)
    (hft : E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η u α₁ r₁ β₁)
    (hat : E[Γ] ⊢ a₁ ≡ a₂ : .quot η u α₁ r₁) :
    E[Γ] ⊢ ![α₁, r₁, β₁, f₁, a₁] ≡ ![α₂, r₂, β₂, f₂, a₂] ⊣
      ((quotHeadSpec E η .ind [u]).get rfl).tele := by
  intro w; dsimp only [quotHeadSpec, Option.get]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))) w
  · rw [show (0 : Fin 5) = (Fin.last 0).castSucc.castSucc.castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    exact hαt
  · rw [show Fin.succ (0 : Fin 4) = (Fin.last 1).castSucc.castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    dsimp only [Quot.relType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
    exact hrt
  · rw [show Fin.succ (Fin.succ (0 : Fin 3)) = (Fin.last 2).castSucc.castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_castSucc, Ctx.get_last,
      Expr.wk_subst, Expr.wk_subst, Expr.wk_subst]
    dsimp only [Quot.motiveType, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst]
    exact hβt
  · rw [show Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))) = (Fin.last 3).castSucc from rfl,
      Ctx.get_castSucc, Ctx.get_last, Expr.wk_subst, Expr.wk_subst]
    dsimp only [Quot.minorType, Quot.minorQuotMk, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename, Expr.subst, Subst.lift]
    exact hft
  · rw [show Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) = Fin.last 4 from rfl,
      Ctx.get_last, Expr.wk_subst]
    exact hat

private theorem asHeadApp_forward_quotInd {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat}
    {qr : QuotRule} {η : Head ζ (.quot qr)} {fl : FLevel} {rl : RawLevel ℓ}
    {fα fr fβ ff fa : KExpr} {α' r' β' f' a' : Expr ζ ℓ k}
    (hE : EnvWF E)
    (hlu : ζ.lookup pos = some ⟨.quot qr, η⟩)
    (hl : FLevel.Denotes fl rl)
    (hα : KExpr.Denotes E ℓ k fα α')
    (hr : KExpr.Denotes E ℓ k fr r')
    (hβ : KExpr.Denotes E ℓ k fβ β')
    (hf : KExpr.Denotes E ℓ k ff f')
    (ha : KExpr.Denotes E ℓ k fa a') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin #[fα, fr, fβ, ff, fa].size → Expr ζ ℓ k),
      KHead.Denotes E ℓ (.quot pos .ind #[fl]) H ∧
      (∀ i : Fin #[fα, fr, fβ, ff, fa].size, KExpr.Denotes E ℓ k #[fα, fr, fβ, ff, fa][i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((Expr.quotInd η ⟦rl⟧ α' r' β' f' a'){ls}).subst σ : T →
        E[Γ] ⊢ ((Expr.quotInd η ⟦rl⟧ α' r' β' f' a'){ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin #[fα, fr, fβ, ff, fa].size => (args' i){ls}.subst σ).reverse : T) := by
  let H := (quotHeadSpec E η .ind [⟦rl⟧]).get rfl
  refine ⟨H, ![α', r', β', f', a'],
    .quot hlu (rls := [rl]) rfl (fun j hj => by match j, hj with | 0, _ => exact hl) rfl,
    fun i => by match i with
      | ⟨0, _⟩ => exact hα | ⟨1, _⟩ => exact hr | ⟨2, _⟩ => exact hβ
      | ⟨3, _⟩ => exact hf | ⟨4, _⟩ => exact ha,
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  rw [← apps_eq_applySpine_reverse]
  have hHinst : H.instL ls = (quotHeadSpec E η .ind [(⟦rl⟧ : Level ℓ){ls}]).get rfl := by
    dsimp only [H, quotHeadSpec, Option.get, HeadSpec.instL, Quot.relType, Quot.motiveType,
      Quot.minorType, Quot.minorQuotMk, Expr.prop, Expr.wk, Expr.wkFrom, Expr.rename]
    simp only [Ctx.inst_nil, Ctx.inst_snoc, Expr.inst_sort, Expr.inst_forallE, Expr.inst_var, Expr.instL_app,
      Expr.inst_quot, Expr.inst_quotMk, Expr.inst_quotInd, Level.inst_zero]
  have ⟨hTele0, hBody0⟩ := quotHeadSpec_wf (η := η) (kind := .ind) (ls := [(⟦rl⟧ : Level ℓ){ls}]) hE rfl
  have hTele : E[(H.instL ls).tele] ⊢ ok := hHinst ▸ hTele0
  have hBody : E[(H.instL ls).tele] ⊢ (H.instL ls).body : (H.instL ls).ret := hHinst ▸ hBody0
  obtain ⟨α₁, r₁, β₁, f₁, a₁, hαt, hrt, hβt, hft, hat, _, _⟩ :=
    Defeq.quotInd_prem (by dsimp only [Expr.inst_quotInd, Expr.subst] at ht; exact ht)
  have hse : E[Γ] ⊢ ![α₁, r₁, β₁, f₁, a₁] ≡ (fun i : Fin 5 => (![α', r', β', f', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := by
    have hfun : (fun i : Fin 5 => (![α', r', β', f', a'] i){ls}.subst σ) =
        ![(α'{ls}).subst σ, (r'{ls}).subst σ, (β'{ls}).subst σ, (f'{ls}).subst σ, (a'{ls}).subst σ] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))) i
    rw [hfun]
    exact substEq_of_headSpec_eq hHinst (asHeadApp_forward_quotInd_se hαt hrt hβt hft hat)
  have hxsWF : E[Γ] ⊢ (fun i : Fin 5 => (![α', r', β', f', a'] i){ls}.subst σ) ⊣ (H.instL ls).tele := fun v => by
    have ⟨u, hty⟩ := hTele.get v
    exact Defeq.defeqDF (Defeq.substitution_congr hTele hse hty) (hse v).right
  have hbodyEq : (H.instL ls).body.subst (fun i : Fin 5 => (![α', r', β', f', a'] i){ls}.subst σ) =
      ((Expr.quotInd η ⟦rl⟧ α' r' β' f' a'){ls}).subst σ := by
    dsimp only [H, HeadSpec.instL, quotHeadSpec, Option.get, Expr.subst, Expr.inst_quotInd, Expr.inst_var]
    rfl
  rw [← hbodyEq] at ht ⊢
  exact (H.instL ls).body_defeq_apps hE hΓ hTele hBody hxsWF ht

/-- Forward decomposition of any `.head` or saturated inductive/quotient `KExpr` into its
`HeadSpec` `H`, argument array `args'`, and definitional equality with `H.term.wkClosed.apps`. -/
theorem KExpr.asHeadApp_denotes_forward {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}
    {e : KExpr} {e' : Expr ζ ℓ k} {kh : KHead} {args : Array KExpr}
    (hE : EnvWF E)
    (has : e.asHeadApp = some (kh, args))
    (he : KExpr.Denotes E ℓ k e e') :
    ∃ (H : HeadSpec ζ ℓ) (args' : Fin args.size → Expr ζ ℓ k),
      KHead.Denotes E ℓ kh H ∧
      (∀ i : Fin args.size, KExpr.Denotes E ℓ k args[i.val] (args' i)) ∧
      (∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ (e'{ls}).subst σ : T →
        E[Γ] ⊢ (e'{ls}).subst σ ≡
          applySpine ((H.instL ls).term.wkClosed)
            (List.ofFn fun i : Fin args.size => (args' i){ls}.subst σ).reverse : T) := by
  cases he with
  | head hd =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    refine ⟨_, Fin.elim0, hd, fun i => i.elim0, fun {ℓ' n Γ ls σ T} _ ht => ?_⟩
    simpa [applySpine, Expr.wkClosed_instL, Expr.wkClosed_subst, HeadSpec.term_instL] using ht
  | @ind _ _ s ι η _ ps is rls ps' hs is' hlu hls hdls hps hdps his hdis =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_ind hE hlu hls hdls hps hdps his hdis
  | @ctor _ _ s c ι η _ ps fds recFds rls ps' hs hc fds' recFds' hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_ctor hE hlu hls hdls hps hdps hfds hdfds hrec hdrec
  | @recr _ _ _ ι η s _ _ fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
      hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_recr hE hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj
  | @quot _ _ _ η fl rl fα fr α' r' hlu hl hα hr =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_quot hE hlu hl hα hr
  | @quotMk _ _ _ η fl rl fα fr fa α' r' a' hlu hl hα hr ha =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_quotMk hE hlu hl hα hr ha
  | @quotLift _ _ _ η fl₁ fl₂ rl₁ rl₂ fα fr fβ ff fh fa α' r' β' f' h' a' hlu hl₁ hl₂ hα hr hβ hf hh ha =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_quotLift hE hlu hl₁ hl₂ hα hr hβ hf hh ha
  | @quotInd _ _ _ η fl rl fα fr fβ ff fa α' r' β' f' a' hlu hl hα hr hβ hf ha =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_forward_quotInd hE hlu hl hα hr hβ hf ha
  | bvar _ | sort _ | const _ _ _ | natLit _ | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _
  | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ => simp [KExpr.asHeadApp] at has

private theorem apps_cast_fn {ζ : Sigs} {ℓ n m₁ m₂ : Nat} (hm : m₁ = m₂)
    (f : Expr ζ ℓ n) (g : Fin m₁ → Expr ζ ℓ n) :
    f.apps g = f.apps (fun i : Fin m₂ => g (i.cast hm.symm)) := by
  subst hm; rfl

private theorem asHeadApp_backward_ind {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ k pos s : Nat}
    {fls : Array FLevel} {ps is : Array KExpr} {H : HeadSpec ζ ℓ}
    {args' : Fin (ps ++ is).size → Expr ζ ℓ k}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hsizes : (KExpr.ind pos s fls ps is).headArgSizesOk kE = true)
    (hhd : KHead.Denotes E ℓ (.ind pos s fls) H)
    (hargs : ∀ i : Fin (ps ++ is).size, KExpr.Denotes E ℓ k (ps ++ is)[i.val] (args' i)) :
    ∃ e' : Expr ζ ℓ k,
      KExpr.Denotes E ℓ k (.ind pos s fls ps is) e' ∧
      ∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((H.instL ls).term.wkClosed).apps (fun i : Fin (ps ++ is).size => (args' i){ls}.subst σ) : T →
        E[Γ] ⊢ (e'{ls}).subst σ : T := by
  cases hhd with | @ind _ _ ι η _ rls hs hlu hls hdls =>
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hs
  simp only [KExpr.headArgSizesOk, hget, Array.getElem?_eq_getElem hs_lt,
    Bool.and_eq_true, beq_iff_eq] at hsizes
  have hps : ps.size = ι.nparams := by have := hden.params.size; rw [hsizes.1]; omega
  have his : is.size = ι.nindices ⟨s, hs⟩ := by have := (hden.indices ⟨s, hs⟩).size; dsimp at this; rw [hsizes.2]; omega
  let ps' : Fin ι.nparams → Expr ζ ℓ k := fun p => args' ⟨p.val, by simp [hps]; omega⟩
  let is' : Fin (ι.nindices ⟨s, hs⟩) → Expr ζ ℓ k := fun i => args' ⟨ps.size + i.val, by simp [his]⟩
  refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
    .ind hs hlu hls hdls hps
      (fun p => by
        have h := hargs ⟨p.val, by simp [hps]; omega⟩
        rw [Array.getElem_append_left (show p.val < ps.size by omega)] at h
        exact h)
      his
      (fun i => by
        have h := hargs ⟨ps.size + i.val, by simp [his]⟩
        rw [Array.getElem_append_right (Nat.le_add_right ps.size i.val)] at h
        simpa [Nat.add_sub_cancel_left] using h),
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  have hsz : (ps ++ is).size = ((indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).instL ls).arity := by
    simp [HeadSpec.instL, indHeadSpec, hps, his]
  have ht' := apps_cast_fn hsz ((indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).instL ls).term.wkClosed
    (fun i => (args' i){ls}.subst σ) ▸ ht
  have hbeta := ((indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).instL ls).term_saturate_defeq hE hΓ ht'
  have heq : ((indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧).instL ls).body.subst
      (fun i => (args' (i.cast hsz.symm)){ls}.subst σ) =
      ((Expr.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is'){ls}).subst σ := by
    dsimp only [HeadSpec.instL, indHeadSpec, Expr.inst_ind, Expr.subst, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    funext i
    exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by simp [Fin.cast, hps]))
  exact heq ▸ hbeta.right

private theorem asHeadApp_backward_ctor {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ k pos s c : Nat}
    {fls : Array FLevel} {ps fds recFds : Array KExpr} {H : HeadSpec ζ ℓ}
    {args' : Fin (ps ++ fds ++ recFds).size → Expr ζ ℓ k}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hsizes : (KExpr.ctor pos s c fls ps fds recFds).headArgSizesOk kE = true)
    (hhd : KHead.Denotes E ℓ (.ctor pos s c fls) H)
    (hargs : ∀ i : Fin (ps ++ fds ++ recFds).size, KExpr.Denotes E ℓ k (ps ++ fds ++ recFds)[i.val] (args' i)) :
    ∃ e' : Expr ζ ℓ k,
      KExpr.Denotes E ℓ k (.ctor pos s c fls ps fds recFds) e' ∧
      ∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((H.instL ls).term.wkClosed).apps (fun i : Fin (ps ++ fds ++ recFds).size => (args' i){ls}.subst σ) : T →
        E[Γ] ⊢ (e'{ls}).subst σ : T := by
  cases hhd with | @ctor _ _ _ ι η _ rls hs hc hlu hls hdls =>
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
  have hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
  simp only [KExpr.headArgSizesOk, hget, Array.getElem?_eq_getElem hs_lt, Option.bind_some,
    Array.getElem?_eq_getElem hc_lt, Bool.and_eq_true, beq_iff_eq] at hsizes
  have hps : ps.size = ι.nparams := by have := hden.params.size; rw [hsizes.1.1]; omega
  have hfds : fds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by rw [hsizes.1.2, (hden.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinarySize]
  have hrec : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := by rw [hsizes.2, (hden.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveSize]
  let ps' : Fin ι.nparams → Expr ζ ℓ k := fun p => args' ⟨p.val, by simp [hps]; omega⟩
  let fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ k := fun f => args' ⟨ps.size + f.val, by simp [hfds]; omega⟩
  let recFds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ k := fun r => args' ⟨ps.size + fds.size + r.val, by simp [hrec]; omega⟩
  refine ⟨.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
    .ctor hs hc hlu hls hdls hps
      (fun p => by
        have h := hargs ⟨p.val, by simp [hps]; omega⟩
        rw [Array.getElem_append_left (by dsimp; simp [hps]; omega),
          Array.getElem_append_left (by dsimp; omega)] at h
        exact h)
      hfds
      (fun f => by
        have h := hargs ⟨ps.size + f.val, by simp [hfds]; omega⟩
        rw [Array.getElem_append_left (by simp [hfds]), Array.getElem_append_right (Nat.le_add_right ps.size f.val)] at h
        simpa [Nat.add_sub_cancel_left] using h)
      hrec
      (fun r => by
        have h := hargs ⟨ps.size + fds.size + r.val, by simp [hrec]; omega⟩
        rw [Array.getElem_append_right (by simp)] at h
        simpa [Nat.add_sub_cancel_left] using h),
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  have hsz : (ps ++ fds ++ recFds).size = ((canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).instL ls).arity := by
    simp [HeadSpec.instL, canonCtorHeadSpec, ctorHeadSpec, hps, hfds, hrec]
  have ht' := apps_cast_fn hsz ((canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).instL ls).term.wkClosed
    (fun i => (args' i){ls}.subst σ) ▸ ht
  have hbeta := ((canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).instL ls).term_saturate_defeq hE hΓ ht'
  have heq : ((canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧).instL ls).body.subst
      (fun i => (args' (i.cast hsz.symm)){ls}.subst σ) =
      ((Expr.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds'){ls}).subst σ := by
    dsimp only [HeadSpec.instL, canonCtorHeadSpec, ctorHeadSpec, Perm.id,
      Expr.inst_ctor, Expr.subst, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    · funext f; exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by simp [Fin.cast, hps]))
    · funext r; exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by simp [Fin.cast, hps, hfds]; omega))
  exact heq ▸ hbeta.right

private theorem asHeadApp_backward_recr {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ k pos : Nat}
    {sNat : Sum Nat Nat} {fls : Array FLevel} {fl : FLevel}
    {fps fms fmins fis : Array KExpr} {fmaj : KExpr} {H : HeadSpec ζ ℓ}
    {args' : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size → Expr ζ ℓ k}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hsizes : (KExpr.recr pos sNat fls fl fps fms fmins fis fmaj).headArgSizesOk kE = true)
    (hhd : KHead.Denotes E ℓ (.recr pos sNat fls fl) H)
    (hargs : ∀ i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size,
      KExpr.Denotes E ℓ k (fps ++ fms ++ fmins ++ fis ++ #[fmaj])[i.val] (args' i)) :
    ∃ e' : Expr ζ ℓ k,
      KExpr.Denotes E ℓ k (.recr pos sNat fls fl fps fms fmins fis fmaj) e' ∧
      ∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((H.instL ls).term.wkClosed).apps (fun i : Fin (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size => (args' i){ls}.subst σ) : T →
        E[Γ] ⊢ (e'{ls}).subst σ : T := by
  cases hhd with | @recr _ _ ι η s _ _ rls rl hlu hs hls hdls hdl =>
  subst hs
  obtain ⟨kI, hget, hden⟩ := hkE.getInd_of_lookup hlu
  have hszAll : fps.size = kI.params.size ∧ fms.size = kI.motiveCount ∧
      fmins.size = kI.minorCount ∧ fis.size = ι.allNindices s := by
    dsimp only [KExpr.headArgSizesOk] at hsizes
    rw [hget] at hsizes
    cases s with
    | inl s₀ =>
      have hs_lt : s₀.val < kI.indices.size := by rw [hden.indicesSize]; exact s₀.isLt
      have hni := (hden.indices s₀).size
      simp only [Sum.map_inl, Array.getElem?_eq_getElem hs_lt, Option.map_some,
        Bool.and_eq_true, beq_iff_eq] at hsizes
      exact ⟨hsizes.1.1.1, hsizes.1.1.2, hsizes.1.2, by dsimp [IndSig.allNindices]; omega⟩
    | inr a =>
      have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
      have hni := (hden.auxSorts a).nindicesEq
      simp only [Sum.map_inr, Array.getElem?_eq_getElem ha_lt, Option.map_some,
        Bool.and_eq_true, beq_iff_eq] at hsizes
      exact ⟨hsizes.1.1.1, hsizes.1.1.2, hsizes.1.2, by dsimp [IndSig.allNindices]; omega⟩
  have hps : fps.size = ι.nparams := by have := hden.params.size; rw [hszAll.1]; omega
  have hms : fms.size = ι.motiveCount := by rw [hszAll.2.1, hden.motiveCount_eq]
  have hmins : fmins.size = ι.minorCount := by rw [hszAll.2.2.1, hden.minorCount_eq]
  have his : fis.size = ι.allNindices s := hszAll.2.2.2
  let ps' : Fin ι.nparams → Expr ζ ℓ k := fun p => args' ⟨p.val, by simp [hps]; omega⟩
  let ms' : ι.SortIdx → Expr ζ ℓ k := fun t => args' ⟨fps.size + ι.motiveIdx t, by have := ι.motiveIdx_lt t; simp [hms]; omega⟩
  let mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ k := fun t c =>
    args' ⟨fps.size + fms.size + ι.minorIdx t c, by have := ι.minorIdx_lt t c; simp [hmins]; omega⟩
  let is' : Fin (ι.allNindices s) → Expr ζ ℓ k := fun i =>
    args' ⟨fps.size + fms.size + fmins.size + i.val, by simp [his]; omega⟩
  let maj' : Expr ζ ℓ k := args' ⟨fps.size + fms.size + fmins.size + fis.size, by simp; omega⟩
  refine ⟨.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj',
    .recr hlu (sortIdxToSum_eq_map s).symm hls hdls hdl hps
      (fun p => by
        have h := hargs ⟨p.val, by simp [hps]; omega⟩
        rw [Array.getElem_append_left (by dsimp; simp [hps]; omega),
          Array.getElem_append_left (by dsimp; simp [hps]; omega),
          Array.getElem_append_left (by dsimp; simp [hps]; omega),
          Array.getElem_append_left (by dsimp; omega)] at h
        exact h)
      hms
      (fun t => by
        have hlt := ι.motiveIdx_lt t
        have h := hargs ⟨fps.size + ι.motiveIdx t, by simp [hms]; omega⟩
        rw [Array.getElem_append_left (by dsimp; simp [hms]; omega),
          Array.getElem_append_left (by dsimp; simp [hms]; omega),
          Array.getElem_append_left (by dsimp; simp [hms]; omega),
          Array.getElem_append_right (Nat.le_add_right _ _)] at h
        simpa [ms', Nat.add_sub_cancel_left] using h)
      hmins
      (fun t c => by
        have hlt := ι.minorIdx_lt t c
        have h := hargs ⟨fps.size + fms.size + ι.minorIdx t c, by simp [hmins]; omega⟩
        rw [Array.getElem_append_left (by dsimp; simp [hmins]; omega),
          Array.getElem_append_left (by dsimp; simp [hmins]; omega),
          Array.getElem_append_right (by dsimp; simp)] at h
        simpa [mins', Nat.add_sub_cancel_left] using h)
      his
      (fun i => by
        have h := hargs ⟨fps.size + fms.size + fmins.size + i.val, by simp [his]; omega⟩
        rw [Array.getElem_append_left (by dsimp; simp [his]; omega),
          Array.getElem_append_right (by dsimp; simp; omega)] at h
        have hidx : fps.size + fms.size + fmins.size + i.val - (fps.size + (fms.size + fmins.size)) = i.val := by omega
        simpa [is', hidx] using h)
      (by
        have h := hargs ⟨fps.size + fms.size + fmins.size + fis.size, by simp; omega⟩
        rw [Array.getElem_append_right (by dsimp; simp; omega)] at h
        simpa [maj', Nat.sub_self] using h),
    fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
  have hmc := minorCount_eq_finSum ι
  have hsz : (fps ++ fms ++ fmins ++ fis ++ #[fmaj]).size =
      ((recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).instL ls).arity := by
    simp only [Array.size_append, Array.size_singleton, HeadSpec.instL, recrHeadSpec,
      hps, hms, hmins, his, IndSig.recrEnd, IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount]
    omega
  have ht' := apps_cast_fn hsz ((recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).instL ls).term.wkClosed
    (fun i => (args' i){ls}.subst σ) ▸ ht
  have hbeta := ((recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).instL ls).term_saturate_defeq hE hΓ ht'
  have heq : ((recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧).instL ls).body.subst
      (fun i => (args' (i.cast hsz.symm)){ls}.subst σ) =
      ((Expr.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj'){ls}).subst σ := by
    dsimp only [HeadSpec.instL, recrHeadSpec, Expr.inst_recr, Expr.subst, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    · funext t
      exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by
        cases t <;> simp [Fin.cast, IndSig.RecrBinder.resolve, IndSig.motiveIdx, hps]
        omega))
    · funext t c
      exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by
        cases t with
        | inl s₀ =>
          simp [Fin.cast, IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.motiveCount,
            IndSig.minorIdx, encodeSigma_val, primaryMinorOffset_eq_prefixSum, hps, hms]
          omega
        | inr a =>
          simp [Fin.cast, IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.motiveCount,
            IndSig.minorIdx, encodeSigma_val, auxMinorOffset_eq_prefixSum, hps, hms]
          omega))
    · funext i
      exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by
        simp only [Fin.cast, Fin.val_castSucc, Fin.val_natAdd,
          IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd,
          IndSig.motiveCount, hps, hms, hmins]
        omega))
    · exact congrArg (fun x => (args' x){ls}.subst σ) (Fin.ext (by
        simp only [Fin.cast, Fin.val_last, IndSig.RecrBinder.resolve, IndSig.recrEnd,
          IndSig.casesEnd, IndSig.motivesEnd, IndSig.motiveCount, hps, hms, hmins, his]
        omega))
  exact heq ▸ hbeta.right

/-- Backward reconstruction for `infer_step`: given `e.asHeadApp = some (kh, args)`,
`e.headArgSizesOk kE = true`, `KHead.Denotes E ℓ kh H`, and denotations of `args`, builds `e'`
denoting `e` such that whenever `(H.instL ls).term.wkClosed.apps args_inst` has type `T`, so does
`(e'{ls}).subst σ`. -/
theorem KExpr.asHeadApp_denotes_backward {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ k : Nat}
    {e : KExpr} {kh : KHead} {args : Array KExpr} {H : HeadSpec ζ ℓ}
    {args' : Fin args.size → Expr ζ ℓ k}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (has : e.asHeadApp = some (kh, args))
    (hsizes : e.headArgSizesOk kE = true)
    (hhd : KHead.Denotes E ℓ kh H)
    (hargs : ∀ i : Fin args.size, KExpr.Denotes E ℓ k args[i.val] (args' i)) :
    ∃ e' : Expr ζ ℓ k,
      KExpr.Denotes E ℓ k e e' ∧
      ∀ {ℓ' n : Nat} {Γ : Ctx ζ ℓ' 0 n} {ls : Fin ℓ → Level ℓ'} {σ : Subst ζ ℓ' k n} {T : Expr ζ ℓ' n},
        E[Γ] ⊢ ok →
        E[Γ] ⊢ ((H.instL ls).term.wkClosed).apps (fun i : Fin args.size => (args' i){ls}.subst σ) : T →
        E[Γ] ⊢ (e'{ls}).subst σ : T := by
  cases e with
  | head kh₀ =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    refine ⟨H.term.wkClosed, .head hhd, fun _ ht => ?_⟩
    simpa [Expr.apps, Expr.wkClosed_instL, Expr.wkClosed_subst, HeadSpec.term_instL] using ht
  | ind pos s fls ps is =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_backward_ind hE hkE hsizes hhd hargs
  | ctor pos s c fls ps fds recFds =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_backward_ctor hE hkE hsizes hhd hargs
  | recr pos sNat fls fl fps fms fmins fis fmaj =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    exact asHeadApp_backward_recr hE hkE hsizes hhd hargs
  | quot pos fl fα fr =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    cases hhd with | @quot _ _ η _ _ rls _ hlu hls hdls hH =>
    cases rls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [List.map, quotHeadSpec, Option.some.injEq] at hH; subst hH
        refine ⟨.quot η ⟦u⟧ (args' 0) (args' 1),
          .quot hlu (hdls 0 (by simp)) (hargs 0) (hargs 1),
          fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
        have hbeta := HeadSpec.term_saturate_defeq _ hE hΓ ht
        dsimp only [HeadSpec.instL, Expr.inst_quot, Expr.inst_var, Expr.subst] at hbeta
        exact hbeta.right
  | quotMk pos fl fα fr fa =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    cases hhd with | @quot _ _ η _ _ rls _ hlu hls hdls hH =>
    cases rls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [List.map, quotHeadSpec, Option.some.injEq] at hH; subst hH
        refine ⟨.quotMk η ⟦u⟧ (args' 0) (args' 1) (args' 2),
          .quotMk hlu (hdls 0 (by simp)) (hargs 0) (hargs 1) (hargs 2),
          fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
        have hbeta := HeadSpec.term_saturate_defeq _ hE hΓ ht
        dsimp only [HeadSpec.instL, Expr.inst_quotMk, Expr.inst_var, Expr.subst] at hbeta
        exact hbeta.right
  | quotLift pos fl₁ fl₂ fα fr fβ ff fh fa =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    cases hhd with | @quot _ _ η _ _ rls _ hlu hls hdls hH =>
    cases rls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH; subst hH
          refine ⟨.quotLift η ⟦u⟧ ⟦v⟧ (args' 0) (args' 1) (args' 2) (args' 3) (args' 4) (args' 5),
            .quotLift hlu (hdls 0 (by simp)) (hdls 1 (by simp))
              (hargs 0) (hargs 1) (hargs 2) (hargs 3) (hargs 4) (hargs 5),
            fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
          have hbeta := HeadSpec.term_saturate_defeq _ hE hΓ ht
          dsimp only [HeadSpec.instL, Expr.inst_quotLift, Expr.inst_var, Expr.subst] at hbeta
          exact hbeta.right
  | quotInd pos fl fα fr fβ ff fa =>
    simp only [KExpr.asHeadApp, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    cases hhd with | @quot _ _ η _ _ rls _ hlu hls hdls hH =>
    cases rls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [List.map, quotHeadSpec, Option.some.injEq] at hH; subst hH
        refine ⟨.quotInd η ⟦u⟧ (args' 0) (args' 1) (args' 2) (args' 3) (args' 4),
          .quotInd hlu (hdls 0 (by simp))
            (hargs 0) (hargs 1) (hargs 2) (hargs 3) (hargs 4),
          fun {ℓ' n Γ ls σ T} hΓ ht => ?_⟩
        have hbeta := HeadSpec.term_saturate_defeq _ hE hΓ ht
        dsimp only [HeadSpec.instL, Expr.inst_quotInd, Expr.inst_var, Expr.subst] at hbeta
        exact hbeta.right
  | bvar _ | sort _ | const _ _ | natLit _ _ | strLit _ _ | proj _ _ _ _ _
  | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ => simp [KExpr.asHeadApp] at has

/-! ### Theorem 4: `splitHeadArgs_rep` + Neutral Spine Saturation -/

/-- Split a neutral `.head kh` value at saturation arity `H.arity`: extracts `Val.Rep` for
`vargs` (in application order) and `rest` (remaining snoc spine), and β-reduces the saturated
head application to `applySpine (H.body.subst args') rest'`. -/
theorem splitHeadArgs_rep {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {kh : KHead} {H : HeadSpec ζ ℓ} {sp : List Val} {vargs : Array Val} {rest : List Val}
    {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hhd : KHead.Denotes E ℓ kh H)
    (hv : Val.Rep E Γ (.neutral (.head kh) sp) e)
    (hsplit : splitHeadArgs sp H.arity = some (vargs, rest)) :
    ∃ (args' : Fin H.arity → Expr ζ ℓ n) (rest' : List (Expr ζ ℓ n))
      (hvsz : vargs.size = H.arity) (hrlen : rest.length = rest'.length),
      (∀ i : Fin H.arity, Val.Rep E Γ (vargs[i.val]'(hvsz.symm ▸ i.isLt)) (args' i)) ∧
      (∀ (i : Nat) (hi : i < rest.length), Val.Rep E Γ rest[i] (rest'[i]'(hrlen ▸ hi))) ∧
      e = applySpine (H.term.wkClosed.apps args') rest' ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ applySpine (H.body.subst args') rest' : T := by
  dsimp only [splitHeadArgs] at hsplit
  split at hsplit
  · cases hsplit
  · rename_i hge
    simp only [Nat.not_lt] at hge
    simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl⟩ := hsplit
    cases hv with | @neutral _ _ _ sp' hh hlen hsp =>
    cases hh with | head hhd' =>
    cases hhd'.unique hhd
    let k := sp.length - H.arity
    let rest' : List (Expr ζ ℓ n) := sp'.take k
    let argsRev' : List (Expr ζ ℓ n) := sp'.drop k
    have hdropLen : (sp.drop k).length = H.arity := by simp [k]; omega
    have hdropLen' : argsRev'.length = H.arity := by simp [argsRev', k, ← hlen]; omega
    have htakeLen : rest'.length = k := by simp [rest', k, ← hlen]
    let args' : Fin H.arity → Expr ζ ℓ n := fun i =>
      argsRev'[H.arity - 1 - i.val]'(by rw [hdropLen']; omega)
    refine ⟨args', rest', by simp; omega, by simp [k, htakeLen], fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · change Val.Rep E Γ ((sp.drop k).reverse[i.val]'(by simp [hdropLen])) (args' i)
      simp only [List.getElem_reverse, List.getElem_drop, args', argsRev']
      have h1 : sp.length - k = H.arity := by omega
      simpa [h1] using hsp (k + (H.arity - 1 - i.val)) (by omega)
    · simp only [rest', List.getElem_take]
      have hik : i < k := by simp at hi; omega
      exact hsp i (by omega)
    · have hspSplit : sp' = rest' ++ argsRev' := (List.take_append_drop k sp').symm
      rw [hspSplit, applySpine_append, apps_eq_applySpine_reverse]
      congr 2
      apply List.ext_get (by simp [hdropLen'])
      intro j hj₁ hj₂
      simp [args', List.getElem_reverse]
      congr 1; omega
    · intro T ht
      have hspSplit : sp' = rest' ++ argsRev' := (List.take_append_drop k sp').symm
      have heq : applySpine H.term.wkClosed sp' = applySpine (H.term.wkClosed.apps args') rest' := by
        rw [hspSplit, applySpine_append, apps_eq_applySpine_reverse]
        congr 2
        apply List.ext_get (by simp [hdropLen'])
        intro j hj₁ hj₂
        simp [args', List.getElem_reverse]
        congr 1; omega
      rw [heq] at ht ⊢
      exact applySpine_head_defeq hE hΓ (fun h1 => H.term_saturate_defeq hE hΓ h1) ht

end Metalean.Checker.Value
