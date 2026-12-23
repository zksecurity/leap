import Model.ProofParts
import Model.Inductive.Admission
import Layered.Check.AddTyped
import Layered.Check.CtorRecFields
import Layered.Check.CtorWorld
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness
import Layered.Check.ValidateAllDeps
import Layered.Check.RecursorRowBind
import Layered.Check.ShapeRead
import Layered.Check.GenerateInnerOk
import Layered.Check.MetaStore
import Layered.Check.DeclareFrames
import Layered.Check.InductiveObligations
import Layered.Check.LitCerts
import Layered.Check.InductiveFront
import Layered.Check.StageTransport
import SessionTheory.ListLemmas

/-!
# Inductive Gadgets, Universe, and Former-Walk Bridges (`InductiveEndToEnd`)

Shared certificate bridges for inductive-block verification:

1. **Canonical Gadgets Bridge (§1, wired to `inductive.Gadgets.find`):**
   - `denoteCoord_level_arity_unique`, `unary_gadget_exprDenotes`, `binary_gadget_exprDenotes`,
     `gadgetsSound_of_rows`, `gadgetsSound_of_gadgetsOK` and `gadgetsSound_of_gadgetsInv`
     proving `GadgetsSound` directly from `Unannotate.gadgets_find_ok` / `GadgetsInv` +
     `WorldAgreesC` + `unary_gadget_beta` / `binary_gadget_beta`.
2. **Universe and Type-Former Bridges (§2):**
   - `level_eq_zero_of_terms_level_eq`: `universe.Terms.level_eq t res 0#u32 = Result.ok true` +
     `LvlEval` + `LvlDenotes` → `∀ ν, lv.eval ν = 0`.
   - `one_le_of_terms_positive`: `term.Terms.positive t res = Result.ok true` + `LvlEval` +
     `LvlDenotes` → `Level.one ≤ lv`.
   - `former_binder_lit` and `formers_of_selected_walks`: read each selected Phase 1 telescope
     in the masked world, unify the parameter contexts and retain the local map and domain
     reading of each index.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_toLeft ctxEquiv_symm typeEq_ctxEquiv_toLeft)

namespace Layered.Check

/-! ### 1. Canonical Gadgets Bridge (`Gadgets.find` / `GadgetsOK` → `GadgetsSound`) -/

/-- `listToFinFun` succeeds only when the input list has exact length `n`. -/
private theorem listToFinFun_some_length {α : Type} {xs : List α} {n : Nat} {f : Fin n → α}
    (h : Leap.EndStatement.listToFinFun xs n = some f) : xs.length = n := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

/-- `quotHeadSpec` succeeds only at the fixed universe arity of each `KQuotKind`. -/
private theorem quotHeadSpec_some_length {ζ : Sigs} {E : Env ζ} {qr : QuotRule} {η : Head ζ (.quot qr)}
    {qk : KQuotKind} {ℓ : Nat} {ls : List (Level ℓ)} {H : HeadSpec ζ ℓ}
    (h : quotHeadSpec E η qk ls = some H) :
    ls.length = match qk with | .type => 1 | .mk => 1 | .lift => 2 | .ind => 1 := by
  cases qk <;> cases ls with
  | nil => simp [quotHeadSpec] at h
  | cons u rest =>
    cases rest with
    | nil => simp [quotHeadSpec] at h ⊢
    | cons v rest' =>
      cases rest' with
      | nil => simp [quotHeadSpec] at h ⊢
      | cons _ _ => simp [quotHeadSpec] at h

/-- Any `RoleCoord` accepts universe argument lists of a single fixed arity: if `denoteCoord`
succeeds at both `ls₁` and `ls₂`, then `ls₁.length = ls₂.length`. -/
theorem denoteCoord_level_arity_unique {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {rc : RoleCoord (ζ := ζ)} {ℓ₁ ℓ₂ : Nat}
    {ls₁ : List (Level ℓ₁)} {ls₂ : List (Level ℓ₂)}
    {t₁ : Expr ζ ℓ₁ 0} {t₂ : Expr ζ ℓ₂ 0}
    (h₁ : denoteCoord E B rc ls₁ = some t₁)
    (h₂ : denoteCoord E B rc ls₂ = some t₂) :
    ls₁.length = ls₂.length := by
  cases rc with
  | const _ nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ctor η s c =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨_, _, f₁, hf₁, _⟩ := h₁
    obtain ⟨_, _, f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | recr η s =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨d₁, hd₁, h₁⟩ := h₁
    obtain ⟨d₂, hd₂, h₂⟩ := h₂
    rw [hd₁] at hd₂
    cases Option.some.inj hd₂
    cases hop : d₁.onlyProp with
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h₁ h₂
      obtain ⟨f₁, hf₁, _⟩ := h₁
      obtain ⟨f₂, hf₂, _⟩ := h₂
      exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      cases ls₁ with
      | nil => cases h₁
      | cons _ r₁ =>
        cases ls₂ with
        | nil => cases h₂
        | cons _ r₂ =>
          simp only [Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h₁ h₂
          obtain ⟨f₁, hf₁, _⟩ := h₁
          obtain ⟨f₂, hf₂, _⟩ := h₂
          simp [listToFinFun_some_length hf₁, listToFinFun_some_length hf₂]
  | quotTy η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotMk η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotLift η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotInd η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm

/-- Inverting `UnivDenotes` on a single-parameter `Param p` level yields `.param ⟨0, _⟩`. -/
private theorem univDenotes_singleton_param {levels : Nat → Option level_ast.Univ}
    {p l : U32} {hnd : ([p] : List U32).Nodup} {u : Level ([p] : List U32).length}
    (hl : levels l.val = some (.Param p))
    (hu : UnivDenotes levels ([p] : List U32) hnd l u) :
    u = .param ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨r, hr, rfl⟩ := hu
  cases hr with
  | zero h0 => rw [hl] at h0; cases h0
  | succ h0 _ => rw [hl] at h0; cases h0
  | max h0 _ _ => rw [hl] at h0; cases h0
  | imax h0 _ _ => rw [hl] at h0; cases h0
  | @param _ _ i h0 _ =>
    rw [hl] at h0
    have hlt : i.val < 1 := i.isLt
    have hi0 : i.val = 0 := by omega
    have hiEq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hi0
    subst hiEq
    rfl

/-- Structural inversion of `ExprDenotes` on a canonical unary gadget value
`fun (α : Sort p) => α` (`GadgetOK` with `binary = false`). -/
theorem unary_gadget_exprDenotes {L : LogicalWorld} {p value sort body l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.var ⟨0, Nat.zero_lt_one⟩) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | bound _ h3 =>
        rw [hBody] at h3; cases h3
        rfl
      | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | lam h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | byteArrayLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | byteArrayLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | byteArrayLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Structural inversion of `ExprDenotes` on a canonical binary gadget value
`fun (α : Sort p) (_ : B) => α` (`GadgetOK` with `binary = true`). -/
theorem binary_gadget_exprDenotes {L : LogicalWorld} {p value sort body a b l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    ∃ B : Expr L.ζ ([p] : List U32).length 1,
      v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.lam B (.var ⟨0, by decide⟩)) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | lam h3 _ hR =>
        rw [hBody] at h3; cases h3
        cases hR with
        | bound _ h4 =>
          rw [hRet] at h4; cases h4
          exact ⟨_, rfl⟩
        | free h4 _ | sort h4 _ | const h4 _ _ _ _ | app h4 _ _ | lam h4 _ _ | pi h4 _ _
          | letE h4 _ _ _ | natLit h4 _ | strLit h4 _ | byteArrayLit h4 _ | proj h4 _ _ _ _ _ _ _ =>
          rw [hRet] at h4; cases h4
      | bound _ h3 | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | byteArrayLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | byteArrayLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | byteArrayLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Helper: instantiate a unary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem unary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
      Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
        (.var ⟨0, Nat.zero_lt_one⟩) := by
  subst hps
  have hv0 := unary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hDen
  rw [hv0]
  rfl

/-- Helper: instantiate a binary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem binary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body a b l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    ∃ B : Expr L.ζ ℓ 1,
      v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
        Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
          (.lam B (.var ⟨0, by decide⟩)) := by
  subst hps
  obtain ⟨B0, hv0⟩ := binary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hRet hDen
  refine ⟨B0{fun i : Param ([p] : List U32).length => ls[i.val]'(by have := i.isLt; omega)}, ?_⟩
  rw [hv0]
  rfl

/-- **Direct `Unannotate.GadgetsOK` → `InductiveBridge.GadgetsSound` bridge:**
any `Gadgets` structure satisfying `Unannotate.GadgetsOK` inside an agreeing `LogicalWorld`
satisfies `GadgetsSound`, via `RowReadsAsC` δ-unfolding + `unary_gadget_beta` /
`binary_gadget_beta`. -/
theorem gadgetsSound_of_rows {L : LogicalWorld}
    {t : term.Terms} {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hDS : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints → d.unsafe_ = false →
      d.«partial» = false → L.B.resolve n = some occ → RowReadsAsC L (declInfo d) occ)
    (hOK : GadgetsOK t rows gad)
    (hndm : ∀ e nd, termCell t.scope e = some nd → L.nodes e = some nd)
    (hlvm : ∀ (k : U32) u, arenaCell t.u.levels k.val = some u → L.srcLevels k.val = some u) :
    GadgetsSound L gad.unary.val gad.binary.val := by
  refine ⟨?_, ?_⟩
  · -- Unary gadgets (`outParam`, `semiOutParam`)
    intro n hn occ hres
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, hbodyC, -⟩ := hOK.1 n hn
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hDS n d value hints occ hrow hkind huns hpart hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨rc, hco, ?_⟩
    intro ℓ m Γ ls t₀ A uApp hΓ hdt happ
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    have hvEq := unary_gadget_inst hdps (hndm _ _ hvalC) (hndm _ _ hsortC)
      (hlvm l _ hlvlC) (hndm _ _ (hbodyC rfl)) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hvar0 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .var ⟨0, Nat.zero_lt_one⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E) (Γ := (.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega))))
        (v := ⟨0, Nat.zero_lt_one⟩) (by simpa [Metalean.Ctx.get, Expr.wk_sort] using hsort1)
      simpa [Metalean.Ctx.get, Expr.wk_sort] using h
    have hLamTy : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.var ⟨0, Nat.zero_lt_one⟩) :
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) :=
      .lamDF hsort0 hsort1 hsort1 hvar0 hvar0
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hLamTy
    exact unary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ
  · -- Binary gadgets (`optParam`, `autoParam`)
    intro n hn occ hres
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, -, hbodyC⟩ := hOK.2 n hn
    obtain ⟨a, b, hlamC, hbndC⟩ := hbodyC rfl
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hDS n d value hints occ hrow hkind huns hpart hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨rc, hco, ?_⟩
    intro ℓ m Γ ls t₀ A y uApp hΓ hdt happ2
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    obtain ⟨B, hvEq⟩ := binary_gadget_inst hdps (hndm _ _ hvalC) (hndm _ _ hsortC)
      (hlvm l _ hlvlC) (hndm _ _ hlamC) (hndm _ _ hbndC) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort2 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    obtain ⟨_, hInnerTy, _⟩ := Defeq.lam_inv hDelta.right .nil
    obtain ⟨_, _, hPi2⟩ := Defeq.lam_inv hInnerTy (.snoc .nil ⟨_, hsort0⟩)
    obtain ⟨_, hPi2Ty⟩ := hPi2.right
    obtain ⟨⟨uB, hBsort⟩, _⟩ := Defeq.forallE_inv hPi2Ty
    have hPiB : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .forallE B (.sort (ls[0]'(by omega))) : .sort (uB.imax (.succ (ls[0]'(by omega)))) :=
      .forallEDF hBsort hsort2 hsort2
    have hvar0 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .var ⟨0, by decide⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E)
        (Γ := ((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B)
        (v := ⟨0, by decide⟩)
        (by simpa [Metalean.Ctx.get, Expr.wk_sort] using hsort2)
      simpa [Metalean.Ctx.get, Expr.wk_sort] using h
    have hInnerLam : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .lam B (.var ⟨0, by decide⟩) : .forallE B (.sort (ls[0]'(by omega))) :=
      .lamDF hBsort hsort2 hsort2 hvar0 hvar0
    have hOuterLam : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.lam B (.var ⟨0, by decide⟩)) :
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) :=
      .lamDF hsort0 hPiB hPiB hInnerLam hInnerLam
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hOuterLam
    exact binary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ2

theorem gadgetsSound_of_gadgetsOK {W : World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    {t : term.Terms} {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hOK : GadgetsOK t rows gad)
    (hRowW : ∀ n d occ, rows n = some d → L.B.resolve n = some occ → W.decl n = some (declInfo d))
    (hnd : L.nodes = termCell t.scope)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_rows (fun n d _ _ occ hrow _ _ _ hres =>
    hL.declSound n (declInfo d) occ (hRowW n d occ hrow hres) hres)
    hOK (fun e nd h => by rw [hnd]; exact h) (fun k u h => by rw [hlv]; exact h)

/-- Direct `GadgetsInv` → `GadgetsSound` corollary for `generate_inner_ok`'s cached `ck1.gadgets`
(wiring `GadgetsInv ck1.en.t rows ck1.gadgets` directly into `FormerCert`'s pinned `g`). -/
theorem gadgetsSound_of_gadgetsInv {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {t : term.Terms} {rows : U32 → Option env.Decl}
    {gs : Option inductive.Gadgets} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hInv : GadgetsInv t rows gs)
    (hSome : gs = some gad)
    (hRowW : ∀ n d occ, rows n = some d → L.B.resolve n = some occ → W.decl n = some (declInfo d))
    (hnd : L.nodes = termCell t.scope)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_gadgetsOK hL (hInv gad hSome) hRowW hnd hlv

/-! ### 2. Universe and Type-Former Bridges -/

/-- `universe.Terms.level_eq t res 0#u32 = Result.ok true` certifies that the denoted `Metalean.Level`
evaluates to `0` under every valuation (`∀ ν, lv.eval ν = 0`). -/
theorem level_eq_zero_of_terms_level_eq {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hEq : universe.Terms.level_eq t res 0#u32 = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv.eval ν = 0 := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have h0Ev : LvlEval (arenaCell t.u.levels) 0#u32 Lvl.zero := .zero hlw.zeroAt0
  have hu0 : ul = Lvl.zero :=
    verified_universe_equivalent_sound_lvlEval hEv h0Ev hEq
  subst hu0
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  simpa [Lvl.zero] using hev

/-- `term.Terms.positive t res = Result.ok true` certifies that the denoted `Metalean.Level` is strictly
positive (`Level.one ≤ lv`). -/
theorem one_le_of_terms_positive {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hPos : term.Terms.positive t res = Result.ok true) :
    Level.one ≤ lv := by
  unfold term.Terms.positive term.Universes.positive at hPos
  have hgt : ul.Positive := definitely_positive_lvlEval hEv hPos
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  have h1 : 0 < ul φ := hgt φ
  have h2 : 0 < lv.eval ν := by rw [← hev]; exact h1
  simpa [Level.one] using Nat.succ_le_of_lt h2

private theorem former_index_prefix {ζ : Sigs} {E : Env ζ} {ℓ p m k : Nat}
    {Γ Γ' : Metalean.Ctx ζ ℓ 0 p} {Δ : Metalean.Ctx ζ ℓ p m}
    (eq : CtxEquiv E Γ Γ') (wf : TeleWF E (fun _ => True) Γ Δ) (lo : p ≤ k) (hi : k < m) :
    CtxEquiv E (splitTele0 (p := k) (q := m - k) ((Γ ++ Δ).castEnd (by omega))).1
      (splitTele0 (p := k) (q := m - k) ((Γ' ++ Δ).castEnd (by omega))).1 ∧
    Metalean.Ctx.entry (Γ ++ Δ) (Nat.zero_le k) hi = Metalean.Ctx.entry (Γ' ++ Δ) (Nat.zero_le k) hi := by
  induction Δ with
  | nil => omega
  | @snoc n Δ A ih =>
    cases wf with
    | snoc pre _ =>
      by_cases last : k = n
      · subst k
        rw [Tele.append_snoc, Tele.append_snoc, splitTele0_snoc_last, splitTele0_snoc_last]
        exact ⟨ctxEquiv_append_right eq pre, by simp [Metalean.Ctx.entry]⟩
      · have hk : k < n := by omega
        rw [Tele.append_snoc, Tele.append_snoc, splitTele0_snoc_lt hk, splitTele0_snoc_lt hk]
        simpa [Metalean.Ctx.entry, last] using ih pre hk

local macro "former_index_reads% " world:term:max nodes:term:max walk:term:max
    np:term:max size:term:max params:term:max indices:term:max : term => `(
  let xs : List (U32 × U32) := $walk
  let m : Nat := $size
  ∀ k, $np ≤ k → ∀ (hk : k < m) (hx : k < xs.length),
    let pre := (splitTele0 (p := k) (q := m - k) (($params ++ $indices).castEnd (by omega))).1
    let A := Metalean.Ctx.entry ($params ++ $indices) (Nat.zero_le k) hk
    ∃ φ : U32 → Option (Var k),
      (∀ j (hj : j < k) i, $nodes (xs[j]'(by omega)).1.val = some (.Free i) → φ i = some ⟨j, hj⟩) ∧
      (∀ i, (∀ j (_ : j < k), $nodes (xs[j]'(by omega)).1.val ≠ some (.Free i)) → φ i = none) ∧
      ExprDenotes ($world).E .all ($world).B ($world).nodes ($world).srcLevels ($world).ps
        ($world).hnodup (varTele pre) φ (xs[k]'hx).2 A ∧
      ExprProjTeleOK ($world).E ($world).B ($world).nodes (xs[k]'hx).2 A)

private theorem former_index_reads {W : World} {T : LocalTable} {ctx : Ctx} {S : U32 → Bool}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {xs : List (U32 × U32)}
    {p m : Nat} {Γ Γ' : Metalean.Ctx L.ζ L.ps.length 0 p} {Δ : Metalean.Ctx L.ζ L.ps.length p m}
    (size : m = 0 + xs.length)
    (pref : TelePrefixesMatch (W := W) (T := T) (Δ := ctx) S L nodes 0 .nil
      (fun _ => none) xs ((Γ ++ Δ).castEnd size))
    (wf : TeleWF L.E (fun _ => True) .nil Γ)
    (wi : TeleWF L.E (fun _ => True) Γ Δ) (eq : CtxEquiv L.E Γ Γ') :
    former_index_reads% L nodes xs p m Γ' Δ := by
  subst m
  intro _ _ k lo hi hx
  obtain ⟨φ, _, -, -, -, -, hits, misses, atK⟩ := pref k (Nat.zero_le _) hi.le
  obtain ⟨-, den, proj⟩ := atK hi
  simp only [Tele.castEnd, Tele.nil_append, Nat.sub_zero] at den proj
  obtain ⟨preEq, entryEq⟩ := former_index_prefix eq wi lo hi
  obtain ⟨wfPre, u, -, typed⟩ := teleWF_entry_ok (Δ := Γ ++ Δ) (teleWF_append_iff.mpr ⟨wf, by simpa using wi⟩) k hi
  dsimp only
  rw [← entryEq]
  refine ⟨φ, ?_, ?_, ?_, proj⟩
  · simpa only [Nat.sub_zero, Nat.zero_add] using fun j hj i cell => (hits j hj i cell).1
  · simpa only [Nat.sub_zero, Option.map_none] using misses
  · exact exprDenotes_ctxEquiv_toLeft den (by rw [varTele_letSubst, varTele_letSubst])
      (by rw [varTele_toCtx, varTele_toCtx]; exact ctxEquiv_symm preEq)
      (by rw [varTele_toCtx]; exact wfPre)
      ⟨.sort u, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact typed⟩

private theorem former_domain_schema {scope : CheckScope} {gate : LitGate} {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {w ef : U32} {xs : List (U32 × U32)}
    (steps : TeleStepsClean (scopedEngineWorld scope en) T Δ (termCell en.t.scope) w xs ef)
    (start : TermHasLit (scopedEngineWorld scope en).node gate w → (gate.nat = true ∧ ∃ n, (scopedEngineWorld scope en).ReservedSafe (scopedEngineWorld scope en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (scopedEngineWorld scope en).StringTypeSchema i) ∨
      (gate.byteArray = true ∧ (scopedEngineWorld scope en).ByteArrayTypeSchema))
    (cells : ∀ k (hk : k < xs.length), ∃ i, termCell en.t.scope (xs[k]'hk).1.val = some (.Free i)) :
    ∀ k (hk : k < xs.length), TermHasLit (scopedEngineWorld scope en).node gate (xs[k]'hk).2 →
      (gate.nat = true ∧ ∃ n, (scopedEngineWorld scope en).ReservedSafe (scopedEngineWorld scope en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (scopedEngineWorld scope en).StringTypeSchema i) ∨
      (gate.byteArray = true ∧ (scopedEngineWorld scope en).ByteArrayTypeSchema) := by
  induction steps with
  | stop => intro k hk; cases hk
  | @pi e a b x e2 e3 ef xs rb rx cell body arg inst step _ ih =>
    intro k hk lit
    cases k with
    | zero => exact start (.piDom cell lit)
    | succ k =>
      refine ih ?_ (fun j hj => cells (j+1) (Nat.succ_lt_succ hj)) k (Nat.lt_of_succ_lt_succ hk) lit
      intro reached
      rcases step with rfl | ⟨cert, -⟩
      · obtain ⟨i, free⟩ := cells 0 (Nat.zero_lt_succ _)
        have eq : rx = .free i := arg.functional (.free free)
        have raw := Layered.Nbe.RawTermDenotes.hasLit (g := gate) inst reached
        exact start (.piBody cell (Layered.Nbe.RawTermDenotes.termHasLit body (RawHasLit.substBlock
          (fun y hy => by simp only [List.mem_singleton] at hy; subst y; rw [eq]; exact id) raw)))
      · obtain ⟨_, _, _, _, _, _, _, _, inf, -⟩ := cert
        exact Derives.inferFullLit (g := gate) inf.derives_current reached

/-- A literal in a selected former domain has the support required by full inference,
including domains exposed by reduction along the telescope. -/
theorem former_binder_lit {scope : CheckScope} {gate : LitGate} {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32}
    {ty : U32} {np : Nat} {xs : List (U32 × U32)} {ul : Lvl}
    {l : U32} (cert : FormerCertCleanAt (scopedEngineWorld scope en) T Δ en gs params ty np xs ul l) :
    ∀ k (hk : k < xs.length), TermHasLit (scopedEngineWorld scope en).node gate (xs[k]'hk).2 →
      (gate.nat = true ∧ ∃ n, (scopedEngineWorld scope en).ReservedSafe (scopedEngineWorld scope en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (scopedEngineWorld scope en).StringTypeSchema i) ∨
      (gate.byteArray = true ∧ (scopedEngineWorld scope en).ByteArrayTypeSchema) := by
  have cells := cert.binder_cells
  obtain ⟨_, _, _, _, _, inf, _, first, steps, -⟩ := cert
  refine former_domain_schema steps ?_ (fun k hk => by
    obtain ⟨i, cell, -⟩ := cells k hk
    exact ⟨i, cell⟩)
  rcases first with rfl | ⟨changed, -⟩
  · exact Derives.inferFullLit (g := gate) inf.derives_current
  · obtain ⟨_, _, _, _, _, _, _, _, inf', -⟩ := changed
    exact Derives.inferFullLit (g := gate) inf'.derives_current

private theorem former_binder_schema {scope : CheckScope} {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32}
    {ty : U32} {np : Nat} {xs : List (U32 × U32)} {ul : Lvl}
    {l : U32} (cert : FormerCertCleanAt (scopedEngineWorld scope en) T Δ en gs params ty np xs ul l) :
    ∀ k (hk : k < xs.length) (kind : LiteralFamily),
      TermHasLit (scopedEngineWorld scope en).node (literalGate kind) (xs[k]'hk).2 → LiteralSchema (scopedEngineWorld scope en) kind := by
  intro k hk kind lit
  have result := former_binder_lit (gate := literalGate kind) cert k hk lit
  cases kind <;> simpa [literalGate, strGate, LiteralSchema] using result

private theorem former_slot_schema {scope : CheckScope} {kind : LiteralFamily} {en : nbe.Engine} {xa : U32 × U32}
    {idx pt : U32} {o : Option U32}
    (domain : ∀ kind, TermHasLit (scopedEngineWorld scope en).node (literalGate kind) xa.2 → LiteralSchema (scopedEngineWorld scope en) kind)
    (fresh : ∃ q, VarOK en.t.scope en.locals xa.1 q ∧
      ∃ (ra : RawTerm) (g : inductive.Gadgets), RawTermDenotes (termCell en.t.scope) xa.2 ra ∧
        Unannotates g.unary.val g.binary.val ra q.2)
    (cell : termCell en.t.scope xa.1.val = some (.Free idx))
    (slot : en.locals.val[idx.val]? = some (pt, o))
    (lit : CTermHasLiteral (scopedEngineWorld scope en).node pt kind) : LiteralSchema (scopedEngineWorld scope en) kind := by
  obtain ⟨q, ⟨ty, val, hc, hl, hr⟩, ra, g, ha, hu⟩ := fresh
  rw [cell] at hc
  have eq : q.1 = idx := by cases hc; rfl
  rw [eq, slot] at hl
  cases hl
  exact domain kind (Layered.Nbe.RawTermDenotes.termHasLit ha
    (hu.lit.1 (Layered.Nbe.RawTermDenotes.hasLit hr lit.termHasLit)))

private theorem former_fresh_binder {scope : CheckScope} {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx}
    {g₁ : GenContextC} {L₁ : LogicalWorld} {S : U32 → Bool}
    (hinv1 : Inv (scopedEngineWorld scope ck1.en) G1 Δ1 ck1.en)
    (hSubW : WorldSubClosed (maskWorld (scopedEngineWorld scope ck1.en) S) (scopedEngineWorld scope ck1.en) S)
    (hKn : KnownClean (scopedEngineWorld scope ck1.en) S)
    (hStr : ∀ ⦃kind⦄, LiteralSchema (scopedEngineWorld scope ck1.en) kind → LiteralKnownClean (scopedEngineWorld scope ck1.en) S kind)
    (hkm : GenKnownMatch (scopedEngineWorld scope ck1.en) g₁)
    (hL₁ : WorldAgreesC (maskWorld (scopedEngineWorld scope ck1.en) S) g₁ (fun c => S c = false) L₁)
    (hRes : ∀ c occ, L₁.B.resolve c = some occ → S c = false)
    (hLnd : L₁.nodes = termCell ck1.en.t.scope)
    (hGadSound : ∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val) :
    ∀ {xa : U32 × U32} {xi : U32},
      (∀ kind, TermHasLit (scopedEngineWorld scope ck1.en).node (literalGate kind) xa.2 → LiteralSchema (scopedEngineWorld scope ck1.en) kind) →
      termCell ck1.en.t.scope xa.1.val = some (.Free xi) →
      (∃ q, VarOK ck1.en.t.scope ck1.en.locals xa.1 q ∧
        ∃ ra g ty, ck1.gadgets = some g ∧
          RawTermDenotes (termCell ck1.en.t.scope) xa.2 ra ∧
          Unannotates g.unary.val g.binary.val ra q.2 ∧
          ck1.en.locals.val[q.1.val]? = some (ty, none)) →
      (∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) →
      ∀ {m : Nat} (Γk : Metalean.Ctx L₁.ζ L₁.ps.length 0 m) (ρk : VarMap L₁.ζ L₁.ps.length m)
        (φk : U32 → Option (Var m)) (Ak : Expr L₁.ζ L₁.ps.length m) (uk : Level L₁.ps.length),
        L₁.E[Γk] ⊢ ok →
        RigidDomBelow ρk.rigid 0 →
        LocalsPartialOK (scopedEngineWorld scope ck1.en) L₁ Γk ρk (G1.locals Δ1.context) →
        FreeMapAgrees ρk.loc φk Subst.id →
        (∀ lid l, G1.locals Δ1.context lid = some l → (ρk.loc l.index).isSome →
          CleanVal (scopedEngineWorld scope ck1.en) S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal →
            CleanTerm (scopedEngineWorld scope ck1.en) S (fun idx => (ρk.loc idx).isSome) eVal)) →
        (∀ i, Avoids (scopedEngineWorld scope ck1.en) xa.2 i) →
        ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk xa.2 Ak →
        ExprProjTeleOK L₁.E L₁.B L₁.nodes xa.2 Ak →
        (L₁.E[Γk] ⊢ Ak : .sort uk) →
        ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val →
          l.ty.Below 0 ∧ l.value = none ∧
          CleanVal (scopedEngineWorld scope ck1.en) S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC (scopedEngineWorld scope ck1.en) L₁ Γk ρk l.ty T_slot ∧ (L₁.E[Γk] ⊢ Ak ≡ T_slot typ) := by
    intro xa xi domain hci hPol hLocB m Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk
      lid l hgl hidx
    obtain ⟨hb0, hvalNone⟩ := hLocB lid l hgl hidx
    obtain ⟨q, ⟨ty0, val0, hcq, hloc0, hty0Raw⟩, ra, g, ty, hgs, hra, hUn, hlocq⟩ := hPol
    have hq1 : q.1 = xi := by rw [hci] at hcq; cases hcq; rfl
    subst hq1
    have hty0Eq : ty0 = ty ∧ val0 = none := by
      rw [hloc0] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hty0Eq
    obtain ⟨tyExpr, hgetE, hev⟩ := hinv1.extra.openLocals lid l hgl
    rw [hidx, hvalNone, hlocq] at hgetE
    have htyExprEq : tyExpr = ty0 := by simpa using hgetE.symm
    subst htyExprEq
    have hEval : Replays (scopedEngineWorld scope ck1.en) G1.locals Δ1 (.eval CEnv.empty tyExpr l.ty) :=
      Evidence.replays hev rfl
    obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
      unannotates_defeq (hGadSound g hgs) hΓk (sub := Subst.id) hUn
        (by rw [hLnd]; exact hra) (by rw [hLnd]; exact hty0Raw)
        hDenAk hPtAk (by simpa [Expr.subst_id] using hTyAk)
    have hEqSlot' : L₁.E[Γk] ⊢ Ak ≡ A_slot : .sort uk := by simpa [Expr.subst_id] using hEqSlot
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids (fun _ => rfl) hra (fun i _ => havAk i)
    have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havTy : ∀ i, Avoids (scopedEngineWorld scope ck1.en) tyExpr i :=
      fun i => avoids_of_maxBound (fun _ => rfl) hty0Raw hmbQ (Nat.zero_le i)
    obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
      binderLocal_of_open_eval S hSubW hKn (fun {_} lit => hStr (former_slot_schema (en := ck1.en)
        domain ⟨q, ⟨tyExpr, none, hcq, hloc0, hty0Raw⟩, ra, g, hra, hUn⟩ hci hloc0 lit)) hkm L₁ (fun u => by rw [hLnd]; rfl)
        hΓk hβk hPartk hFreek hCleanTk hEval hL₁ hRes
        havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
    exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩

/-- Read the selected former telescopes in the masked world, retaining the local map
and domain denotation for each index over the unified parameter context. -/
theorem formers_of_selected_walks {scope : CheckScope}
    {rows : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl}
    {params : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {i0 : inductive.Ind}
    {g₁ : GenContextC} (L₁ : LogicalWorld)
    (hi0 : inds.val[0]? = some i0)
    (hinv1 : Inv (scopedEngineWorld scope ck1.en) G1 Δ1 ck1.en)
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld (scopedEngineWorld scope ck1.en) S) (scopedEngineWorld scope ck1.en) S)
    (hKn : KnownClean (scopedEngineWorld scope ck1.en) S)
    (hStr : ∀ ⦃kind⦄, LiteralSchema (scopedEngineWorld scope ck1.en) kind → LiteralKnownClean (scopedEngineWorld scope ck1.en) S kind)
    (hkm : GenKnownMatch (scopedEngineWorld scope ck1.en) g₁)
    (huns : Δ1.unsafe_ = false)
    (hL₁ : WorldAgreesC (maskWorld (scopedEngineWorld scope ck1.en) S) g₁ (fun c => S c = false) L₁)
    (hRes : ∀ c occ, L₁.B.resolve c = some occ → S c = false)
    (hLnd : L₁.nodes = termCell ck1.en.t.scope)
    (hLps : L₁.ps = Δ1.params) (hLu : L₁.unsafe_ = false)
    (hLsrc : ∀ u : U32, L₁.srcLevels u.val = arenaCell ck1.en.t.u.levels u.val)
    (hLsrcNat : ∀ k : Nat, L₁.srcLevels k = arenaCell ck1.en.t.u.levels k)
    (hRowW : ∀ n row, rows n = some row → (scopedEngineWorld scope ck1.en).decl n = some (declInfo row))
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (selected : Fin inds.val.length → List (U32 × U32))
    (sortLevel : Fin inds.val.length → U32)
    (hClean : ∀ (s : Fin inds.val.length),
      let xs := selected s
      xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
        FormerCertCleanAt (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
          (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul (sortLevel s) ∧
        (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
          ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
        ∀ k (hk : k < xs.length), BinderPolarity (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
          (decide (s.val = 0)) i0.params.val k (xs[k]'hk))
    (hNoFree : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (scopedEngineWorld scope ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hNames : ∀ (s : Fin inds.val.length) c,
      CTermNames (scopedEngineWorld scope ck1.en).node (inds.val[s.val]'s.isLt).d.ty c → S c = false) :
    (∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val) ∧
    ∃ (Δ_params₀ : Metalean.Ctx L₁.ζ L₁.ps.length 0 i0.params.val) (lv₀ : Level L₁.ps.length),
      TeleWF L₁.E (fun _ => True) .nil Δ_params₀ ∧
      LvlDenotes L₁.ps ul lv₀ ∧
      (∀ h : 0 < inds.val.length, UnivDenotes L₁.srcLevels L₁.ps L₁.hnodup (sortLevel ⟨0, h⟩) lv₀) ∧
      (∀ (k : Nat) (hk : k < i0.params.val) (y idx : U32), params.val[k]? = some y →
        termCell ck1.en.t.scope y.val = some (.Free idx) →
        ∃ (pt : U32) (φ_k₀ : U32 → Option (Var k)) (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
          ck1.en.locals.val[idx.val]? = some (pt, none) ∧
          (∀ j (hj : j < k) y' xj, params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val = some (.Free xj) → φ_k₀ xj = some ⟨j, hj⟩) ∧
          (∀ fv, (∀ j, j < k → ∀ y', params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val ≠ some (.Free fv)) → φ_k₀ fv = none) ∧
          (∀ i, Avoids (scopedEngineWorld scope ck1.en) pt i) ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1) φ_k₀ pt lt₀' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' : .sort lvx₀) ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ)) ∧
      ∀ (s : Fin inds.val.length),
        ∃ (Δ_idx : Metalean.Ctx L₁.ζ L₁.ps.length i0.params.val (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
          (ty' : Expr L₁.ζ L₁.ps.length 0),
          TeleWF L₁.E (fun _ => True) Δ_params₀ Δ_idx ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup .nil (fun _ => none)
            (inds.val[s.val]'s.isLt).d.ty ty' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes (inds.val[s.val]'s.isLt).d.ty ty' ∧
          (L₁.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) ∧
          (former_index_reads% L₁ (termCell ck1.en.t.scope) (selected s) i0.params.val
            (i0.params.val + (inds.val[s.val]'s.isLt).indices.val) Δ_params₀ Δ_idx) := by
  have hGadSound : ∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val :=
    fun g hg => gadgetsSound_of_gadgetsInv hL₁ hgI1 hg (fun n d occ hr hresolve => by
      rw [maskWorld_decl_of_clean (hRes n occ hresolve)]
      exact hRowW n d hr) hLnd hLsrcNat
  have h0lt : 0 < inds.val.length := by
    cases hl : inds.val with
    | nil => rw [hl] at hi0; cases hi0
    | cons _ _ => simp
  -- Process family `s = 0` first to obtain `Δ_params₀`, `lv₀`, and the parameter-local denotation table.
  let xs₀ := selected ⟨0, h0lt⟩
  obtain ⟨hLen₀, hClean₀, hLoc₀, hPol₀⟩ := hClean ⟨0, h0lt⟩
  have room₀ : i0.params.val ≤ xs₀.length := hLen₀.symm ▸ Nat.le_add_right ..
  obtain ⟨Δ_params₀, Δ_idx₀, _, _, lv₀, ty₀', hWFp₀, hWFi₀, _, _, _, _, _, _, _, hBfs₀, hBinders₀, hPref₀, hLvD₀, rawSort, hTyD₀,
    hTyP₀, hTyEq₀⟩ :=
    formerCert_to_teleWF_inv S hSubW hKn hStr hkm huns L₁ hL₁ hRes
      (fun _ => rfl) hLnd hLps hLu hLsrc (fun _ _ => True) trivial hLen₀ hClean₀ 0
      (hNoFree ⟨0, h0lt⟩) (hNames ⟨0, h0lt⟩)
      (fun k hk xi hci _ _ Γk ρk φk Ak uk hΓk _ hβk hPartk hFreek hCleanTk _ _ havAk hDenAk hPtAk hTyAk =>
        ⟨trivial, former_fresh_binder hinv1 hSubW hKn hStr hkm hL₁ hRes hLnd hGadSound (former_binder_schema hClean₀ k hk) hci ((hPol₀ k hk).1 (.inl (by simp))) (hLoc₀ k hk xi hci)
          Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk⟩)
  -- Per-parameter local denotation table in `Δ_params₀`, extracted once from `s = 0`.
  have hParam0 : ∀ (k : Nat) (hk : k < i0.params.val),
      let Δ_pre₀ : Metalean.Ctx L₁.ζ L₁.ps.length 0 k :=
        (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1
      ∃ (φ_k₀ : U32 → Option (Var k)),
        (∀ j (hj : j < k) xj, termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val = some (.Free xj) →
          φ_k₀ xj = some ⟨j, hj⟩) ∧
        (∀ fv, (∀ j (hj : j < k), termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val ≠ some (.Free fv)) →
          φ_k₀ fv = none) ∧
        (∀ (idx pt : U32) (o : Option U32),
          termCell ck1.en.t.scope (xs₀[k]'(by omega)).1.val = some (.Free idx) →
          ck1.en.locals.val[idx.val]? = some (pt, o) →
          ∃ (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
            (∀ i, Avoids (scopedEngineWorld scope ck1.en) pt i) ∧
            ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Δ_pre₀) φ_k₀ pt lt₀' ∧
            ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
            (L₁.E[Δ_pre₀] ⊢ lt₀' : .sort lvx₀) ∧
            (L₁.E[Δ_pre₀] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ)) := by
    intro k hk
    obtain ⟨φ_k₀, _, _, _, _, hMap₀, hOut₀, hAv₀, hDen₀, hPt₀⟩ := hBinders₀ k hk
    refine ⟨φ_k₀, fun j hj xj hcj => (hMap₀ j hj xj hcj).1, hOut₀, fun idx pt o hci hloc => ?_⟩
    obtain ⟨q, ⟨ty0, val0, hcq, hloc0, hty0Raw⟩, ra, g, ty, hgs, hra, hUn, hlocq⟩ :=
      (hPol₀ k (by omega)).1 (.inl (by simp))
    have hq1 : q.1 = idx := by rw [hci] at hcq; cases hcq; rfl
    subst hq1
    have hptEq : pt = ty ∧ o = none := by rw [hloc] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hptEq
    have hty0Eq : ty0 = pt ∧ val0 = none := by rw [hloc0] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hty0Eq
    obtain ⟨hPreOK, u₀, _, hEntryTy₀⟩ := teleWF_entry_typed hWFp₀ k hk
    obtain ⟨lt₀', hDenPt, hPtPt, hEqPt⟩ :=
      unannotates_defeq (hGadSound g hgs) hPreOK (sub := Subst.id) hUn
        (by rw [hLnd]; exact hra) (by rw [hLnd]; exact hty0Raw)
        hDen₀ hPt₀ (by simpa [Expr.subst_id] using hEntryTy₀)
    have hEqPt' : L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢
        Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk ≡ lt₀' : .sort u₀ := by
      simpa [Expr.subst_id] using hEqPt
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids (fun _ => rfl) hra (fun i _ => hAv₀ i)
    have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havPt : ∀ i, Avoids (scopedEngineWorld scope ck1.en) ty0 i :=
      fun i => avoids_of_maxBound (fun _ => rfl) hty0Raw hmbQ (Nat.zero_le i)
    exact ⟨lt₀', u₀, havPt, hDenPt, hPtPt, hEqPt'.right, TypeEq.ofDefEq hEqPt'.symm⟩
  refine ⟨hGadSound, Δ_params₀, lv₀, hWFp₀, hLvD₀, fun _ => rawSort, fun k hk y idx hy hcy => ?_, fun s => ?_⟩
  · have hyk : (xs₀[k]'(by omega)).1 = y := by
      obtain ⟨_, _, h, _⟩ := hBfs₀ k (by omega)
      rw [h hk] at hy
      exact Option.some.inj hy
    obtain ⟨φ_k₀, hMap, hOut, hTab⟩ := hParam0 k hk
    obtain ⟨q, ⟨_, _, hcq, _, _⟩, _, _, ty, _, _, _, hlocq⟩ := (hPol₀ k (by omega)).1 (.inl (by simp))
    have hcq' : termCell ck1.en.t.scope y.val = some (.Free q.1) := by rw [← hyk]; exact hcq
    have hq1 : q.1 = idx := by rw [hcy] at hcq'; cases hcq'; rfl
    subst hq1
    obtain ⟨lt, lvx, hav, hden, hpt, hty, heq⟩ := hTab q.1 ty none (by rw [hyk]; exact hcy) hlocq
    refine ⟨ty, φ_k₀, lt, lvx, hlocq, fun j hj y' xj hy' hc' => hMap j hj xj ?_, fun fv hfv => hOut fv ?_,
      hav, hden, hpt, hty, heq⟩
    · obtain ⟨_, _, h, _⟩ := hBfs₀ j (by omega)
      rw [h (by omega)] at hy'
      cases hy'
      exact hc'
    · intro j hj hc
      obtain ⟨_, _, h, _⟩ := hBfs₀ j (by omega)
      exact hfv j hj _ (h (by omega)) hc
  by_cases hs0 : s.val = 0
  · have hEqS : s = ⟨0, h0lt⟩ := Fin.ext hs0
    subst hEqS
    exact ⟨Δ_idx₀, ty₀', hWFi₀, hTyD₀, hTyP₀, hTyEq₀,
      former_index_reads (by omega) hPref₀ hWFp₀ hWFi₀ (by
        simpa using ctxEquiv_append_right .nil hWFp₀)⟩
  · -- Mutual family `s > 0`: walk its telescope in lockstep `CtxEquiv` with `Δ_params₀`.
    let xs_s := selected s
    obtain ⟨hLen_s, hClean_s, hLoc_s, hPol_s⟩ := hClean s
    have room_s : i0.params.val ≤ xs_s.length := hLen_s.symm ▸ Nat.le_add_right ..
    have hBfs_s : ∀ k (hk : k < xs_s.length),
        BinderFact (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val k (xs_s[k]'hk) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBfs', _, _⟩ := hClean_s
      exact hBfs'
    have hxsParamEq : ∀ j (hj : j < i0.params.val),
        (xs_s[j]'(by omega)).1 = (xs₀[j]'(by omega)).1 := by
      intro j hj
      obtain ⟨_, _, h1, _⟩ := hBfs_s j (by omega)
      obtain ⟨_, _, h2, _⟩ := hBfs₀ j (by omega)
      have h1' := h1 hj
      have h2' := h2 hj
      rw [h1'] at h2'
      exact Option.some.inj h2'
    let P_ctx : ∀ {m : Nat}, Metalean.Ctx L₁.ζ L₁.ps.length 0 m → (U32 → Option (Var m)) → Prop :=
      fun {m} Γm φm =>
        (∀ (p : Nat) (hp : p ≤ i0.params.val) (hpm : p ≤ m),
          CtxEquiv L₁.E
            (splitTele0 (p := p) (q := m - p) (Γm.castEnd (by omega))).1
            (splitTele0 (p := p) (q := i0.params.val - p) (Δ_params₀.castEnd (by omega))).1) ∧
        (∀ (j : Nat) (hj : j < m) (hjx : j < xs_s.length) (xj : U32),
          termCell ck1.en.t.scope (xs_s[j]'hjx).1.val = some (.Free xj) →
          φm xj = some ⟨j, hj⟩) ∧
        (∀ (fv : U32),
          (∀ (j : Nat) (hj : j < m) (hjx : j < xs_s.length),
            termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv)) →
          φm fv = none)
    have hP0 : P_ctx .nil (fun _ => none) := by
      refine ⟨fun p hp hpm => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
      have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpm
      subst hp0
      generalize (splitTele0 (p := 0) (q := 0 - 0) ((.nil : Metalean.Ctx L₁.ζ L₁.ps.length 0 0).castEnd _)).1 = T1
      generalize (splitTele0 (p := 0) (q := i0.params.val - 0) (Δ_params₀.castEnd _)).1 = T2
      cases T1; cases T2; exact .nil
    obtain ⟨Δ_params_s, Δ_idx_s, _, _, lv_s, ty_s', hWFp_s, hWFi_s, ⟨φF', hPF_s⟩,
        _, _, _, _, _, _, _, _, hPref_s, hLvD_s, -, hTyD_s, hTyP_s, hTyEq_s⟩ :=
      formerCert_to_teleWF_inv S hSubW hKn hStr hkm huns L₁ hL₁ hRes
        (fun _ => rfl) hLnd hLps hLu hLsrc P_ctx hP0 hLen_s hClean_s 0
        (hNoFree s) (hNames s)
        (fun k hk xi hci m hm Γk ρk φk Ak uk hΓk hPkCtx hβk hPartk hFreek hCleanTk hPrek hFreshk
            havAk hDenAk hPtAk hTyAk => by
          subst m
          obtain ⟨hPeq, hPmap, hPout⟩ := hPkCtx
          have hPmap1 : ∀ (j : Nat) (hj : j < k + 1) (hjx : j < xs_s.length) (xj : U32),
              termCell ck1.en.t.scope (xs_s[j]'hjx).1.val = some (.Free xj) →
              extendFree φk xi xj = some ⟨j, hj⟩ := by
            intro j hj hjx xj hcj
            by_cases hjk : j = k
            · subst hjk
              rw [hci] at hcj; cases hcj
              simp [extendFree]
            · have hlt : j < k := by omega
              have hne : xj ≠ xi := by
                intro heq; subst heq
                have := hPrek j hlt xj hcj
                rw [hFreshk] at this; simp at this
              simp only [extendFree, hne, ↓reduceIte, liftFree, hPmap j hlt hjx xj hcj]
              rfl
          have hPout1 : ∀ (fv : U32),
              (∀ (j : Nat) (hj : j < k + 1) (hjx : j < xs_s.length),
                termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv)) →
              extendFree φk xi fv = none := by
            intro fv hnot
            have hne : fv ≠ xi := fun heq => hnot k (Nat.lt_succ_self k) hk (heq ▸ hci)
            have hnot' : ∀ j (hj : j < k) (hjx : j < xs_s.length),
                termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv) :=
              fun j hj hjx => hnot j (Nat.lt_succ_of_lt hj) hjx
            simp [extendFree, hne, liftFree, hPout fv hnot']
          by_cases hk_lt : k < i0.params.val
          · -- Reused parameter `k < np`: unify with `Δ_params₀[k]` via `ParamCert`.
            have hEqPre : CtxEquiv L₁.E Γk
                (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1 := by
              have h0 := hPeq k (Nat.le_of_lt hk_lt) (Nat.le_refl k)
              rwa [splitTele0_self Γk] at h0
            obtain ⟨φ_k₀, hMap₀, hOut₀, hPtSpec₀⟩ := hParam0 k hk_lt
            have hφEq : φk = φ_k₀ := by
              funext fv
              by_cases hex : ∃ (j : Nat) (hj : j < k),
                  termCell ck1.en.t.scope (xs_s[j]'(by omega)).1.val = some (.Free fv)
              · obtain ⟨j, hj, hcj⟩ := hex
                have hcj₀ : termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val = some (.Free fv) := by
                  rw [← hxsParamEq j (Nat.lt_trans hj hk_lt)]; exact hcj
                rw [hPmap j hj (by omega) fv hcj, hMap₀ j hj fv hcj₀]
              · have hnotS : ∀ j (hj : j < k) (hjx : j < xs_s.length),
                    termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv) :=
                  fun j hj _ hcj => hex ⟨j, hj, hcj⟩
                have hnot0 : ∀ j (hj : j < k),
                    termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val ≠ some (.Free fv) :=
                  fun j hj hcj => hex ⟨j, hj, by rw [hxsParamEq j (Nat.lt_trans hj hk_lt)]; exact hcj⟩
                rw [hPout fv hnotS, hOut₀ fv hnot0]
            obtain ⟨hPre₀OK, _, _, _⟩ := teleWF_entry_typed hWFp₀ k hk_lt
            have hPtInΓ : ∀ (idx pt : U32) (o : Option U32),
                termCell ck1.en.t.scope (xs_s[k]'hk).1.val = some (.Free idx) →
                ck1.en.locals.val[idx.val]? = some (pt, o) →
                ∃ (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
                  (∀ i, Avoids (scopedEngineWorld scope ck1.en) pt i) ∧
                  ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk pt lt₀' ∧
                  ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
                  (L₁.E[Γk] ⊢ lt₀' : .sort lvx₀) ∧
                  (L₁.E[Γk] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt typ) := by
              intro idx pt o hci' hloc'
              have hci₀ : termCell ck1.en.t.scope (xs₀[k]'(by omega)).1.val = some (.Free idx) := by
                rw [← hxsParamEq k hk_lt]; exact hci'
              obtain ⟨lt₀', lvx₀, havPt, hDenPt₀, hPtPt₀, hTyPt₀, hEqPt₀⟩ := hPtSpec₀ idx pt o hci₀ hloc'
              have hDenPt : ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk pt lt₀' := by
                rw [hφEq]
                exact exprDenotes_ctxEquiv_toLeft hDenPt₀
                  (by rw [varTele_letSubst, varTele_letSubst])
                  (by rw [varTele_toCtx, varTele_toCtx]; exact hEqPre)
                  (by rw [varTele_toCtx]; exact hPre₀OK)
                  ⟨.sort lvx₀, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hTyPt₀⟩
              exact ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt₀, ctxEquiv_toLeft hEqPre hTyPt₀,
                typeEq_ctxEquiv_toLeft hEqPre hEqPt₀⟩
            have hPC : ParamCert (scopedEngineWorld scope ck1.en) G1.locals Δ1 ck1.en (xs_s[k]'hk).2 (xs_s[k]'hk).1 :=
              (hPol_s k hk).2 ⟨by simp [hs0], hk_lt⟩
            have slotClean : ∀ {idx pt o}, termCell ck1.en.t.scope (xs_s[k]'hk).1.val = some (.Free idx) →
                ck1.en.locals.val[idx.val]? = some (pt, o) → ∀ ⦃kind⦄, CTermHasLiteral (scopedEngineWorld scope ck1.en).node pt kind →
                  LiteralKnownClean (scopedEngineWorld scope ck1.en) S kind := by
              intro idx pt o cell slot kind reached
              rw [hxsParamEq k hk_lt] at cell
              obtain ⟨q, hv, ra, g, _, _, ha, hu, -⟩ := (hPol₀ k (by omega)).1 (.inl (by simp))
              exact hStr (former_slot_schema (en := ck1.en) (xa := xs₀[k]'(Nat.lt_of_lt_of_le hk_lt room₀))
                (former_binder_schema hClean₀ k (by omega)) ⟨q, hv, ra, g, ha, hu⟩ cell slot reached)
            have hAkEntry : L₁.E[Γk] ⊢ Ak ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt typ := by
              simpa [Expr.subst_id] using
                paramCert_to_typeEq (en := ck1.en) (a := (xs_s[k]'hk).2) (x := (xs_s[k]'hk).1)
                  S hSubW hKn (by
                    rintro kind (lit | ⟨_, _, _, cell, slot, lit⟩)
                    · exact hStr (former_binder_schema hClean_s k hk kind lit.termHasLit)
                    · exact slotClean cell slot lit) hkm hPC L₁ hL₁ hRes (fun u => by rw [hLnd]; rfl) 0 Γk ρk
                  (varTele Γk) φk Subst.id
                  hΓk (fun v => ⟨Γk.get v, hΓk.var v⟩) hβk hPartk hCleanTk (fun fv v hfv => hFreek.1 fv v hfv)
                  (fun i _ => havAk i) Ak uk hDenAk hPtAk (by simpa [Expr.subst_id] using hTyAk)
                  (Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt)
                  (fun idx pt o hci' hloc' => by
                    obtain ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt, hTyPt, hEqPt⟩ := hPtInΓ idx pt o hci' hloc'
                    exact ⟨lt₀', lvx₀, fun i _ => havPt i, hDenPt, hPtPt,
                      by simpa [Expr.subst_id] using hTyPt,
                      by simpa [Expr.subst_id] using hEqPt⟩)
            refine ⟨⟨fun p hp hpm => ?_, hPmap1, hPout1⟩, fun lid l hgl hidx => ?_⟩
            · by_cases hpk : p ≤ k
              · by_cases hplt : p < k
                · rw [splitTele0_snoc_lt hplt Γk Ak]
                  exact hPeq p hp hpk
                · have hpeq : p = k := by omega
                  subst hpeq
                  rw [splitTele0_snoc_last Γk Ak]
                  exact hEqPre
              · have hpeq : p = k + 1 := by omega
                subst hpeq
                rw [splitTele0_self (Γk.snoc Ak), splitTele0_succ Δ_params₀ k hk_lt]
                exact .snoc hEqPre hAkEntry
            · obtain ⟨hb0, hvalNone⟩ := hLoc_s k hk xi hci lid l hgl hidx
              obtain ⟨tyExpr, hgetE, hev⟩ := hinv1.extra.openLocals lid l hgl
              rw [hidx, hvalNone] at hgetE
              obtain ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt, hTyPt, hEqPt⟩ := hPtInΓ xi tyExpr none hci hgetE
              have hAkLt : L₁.E[Γk] ⊢ Ak ≡ lt₀' typ := hAkEntry.trans hEqPt.symm
              obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
                binderLocal_of_open_eval S hSubW hKn (slotClean hci hgetE) hkm L₁ (fun u => by rw [hLnd]; rfl)
                  hΓk hβk hPartk hFreek hCleanTk (Evidence.replays hev rfl) hL₁ hRes
                  havPt hDenPt hPtPt hTyPt hAkLt
              exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
          · -- Index binder `np ≤ k`: opened fresh, and `p ≤ np ≤ k` preserves `P_ctx`.
            have hge : i0.params.val ≤ k := Nat.le_of_not_lt hk_lt
            refine ⟨⟨fun p hp _ => ?_, hPmap1, hPout1⟩,
              former_fresh_binder hinv1 hSubW hKn hStr hkm hL₁ hRes hLnd hGadSound (former_binder_schema hClean_s k hk) hci ((hPol_s k hk).1 (.inr hge)) (hLoc_s k hk xi hci)
                Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk⟩
            by_cases hplt : p < k
            · rw [splitTele0_snoc_lt hplt Γk Ak]
              exact hPeq p hp (Nat.le_of_lt hplt)
            · have hpeq : p = k := by omega
              subst hpeq
              rw [splitTele0_snoc_last Γk Ak]
              have h0 := hPeq p hp (Nat.le_refl p)
              rwa [splitTele0_self Γk] at h0)
    have hCtxEq : CtxEquiv L₁.E Δ_params_s Δ_params₀ := by
      have h0 := hPF_s.1 i0.params.val (Nat.le_refl _) (by omega)
      rw [splitTele0_append_left Δ_params_s Δ_idx_s, splitTele0_self Δ_params₀] at h0
      exact h0
    have hWFi_on0 : TeleWF L₁.E (fun _ => True) Δ_params₀ Δ_idx_s :=
      teleWF_ctxEquiv_transport hCtxEq hWFi_s
    have hAppEq : CtxEquiv L₁.E (Δ_params_s ++ Δ_idx_s) (Δ_params₀ ++ Δ_idx_s) :=
      ctxEquiv_append_right hCtxEq hWFi_s
    have hAppOK : L₁.E[Δ_params_s ++ Δ_idx_s] ⊢ ok :=
      teleWF_ctxOK (teleWF_ctxOK_nil hWFp_s) hWFi_s
    have hlvEq : lv_s = lv₀ := Level.ext (lvlDenotes_eval_eq L₁.hnodup hLvD_s hLvD₀)
    have hSortEq : L₁.E[Δ_params_s ++ Δ_idx_s] ⊢ .sort lv_s ≡ .sort lv₀ typ := by
      rw [hlvEq]
      exact TypeEq.ofDefEq .sortDF
    have hPiEq : L₁.E[.nil] ⊢ (Δ_params_s ++ Δ_idx_s).pi (.sort lv_s) ≡ (Δ_params₀ ++ Δ_idx_s).pi (.sort lv₀) typ :=
      ctxEquiv_pi_typeEq L₁.hE hAppOK hAppEq hSortEq
    exact ⟨Δ_idx_s, ty_s', hWFi_on0, hTyD_s, hTyP_s, hTyEq_s.trans hPiEq,
      former_index_reads (by omega) hPref_s hWFp_s hWFi_s hCtxEq⟩

end Layered.Check
