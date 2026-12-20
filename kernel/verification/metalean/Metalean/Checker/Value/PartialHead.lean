/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Level
public import Metalean.Checker.Value.Projection
public import Metalean.Frontend.Rename
public import Metalean.Typing.Inductive
public import Metalean.Typing.Quot
public import Metalean.Typing.Telescope
public import Metalean.Typing.Env
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Typing.Map
import Metalean.Typing.Inversion

/-!
# Unified Named Heads at Arbitrary Arity (`KHead`, `HeadSpec`)

Unifies all four non-constant named head families (`ind`, `ctor`, `recr`, `quot`) at arbitrary
application arity (0 arguments, partial, saturated, or oversaturated) and arbitrary constructor
field permutations (`Perm` / `metaOrder`) into ONE construct:

1. `KHead` (pure syntax/value head) and `HeadSpec` (`arity`, closed telescope `tele`,
   saturated `body`, return type `ret`).
2. One typing rule (`HeadSpec.term_hasType`): `E[Γ] ⊢ H.term.wkClosed : H.type.wkClosed`.
3. One saturation rule (`HeadSpec.term_saturate_defeq`):
   `E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs : T`.
4. `Perm` (verified field-order bijection) with total bidirectional `SubstWF` (`toSubst_wf` and
   `invSubst_wf`) requiring no strengthening.
5. `indHeadSpec`, `ctorHeadSpec`, `recrHeadSpec` (arbitrary `nnested` and field orders), and
   `quotHeadSpec` (all four `KQuotKind`s), each with its well-formedness theorem.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Pure Named Head Syntax (`KQuotKind`, `KHead`) -/

/-- The four quotient primitive heads (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
inductive KQuotKind where
  | type
  | mk
  | lift
  | ind
  deriving DecidableEq, Hashable, Inhabited

/-- Unified named head for inductives, constructors, recursors, and quotients at any arity. -/
inductive KHead where
  | ind (pos s : Nat) (ls : Array FLevel)
  | ctor (pos s c : Nat) (ls : Array FLevel)
  | recr (pos : Nat) (s : Sum Nat Nat) (ls : Array FLevel) (l : FLevel)
  | quot (pos : Nat) (kind : KQuotKind) (ls : Array FLevel)
  deriving DecidableEq, Inhabited

instance : Hashable KHead where
  hash
    | .ind pos s ls => mixHash 1 (mixHash (hash pos) (mixHash (hash s) (hash ls)))
    | .ctor pos s c ls => mixHash 2 (mixHash (hash pos) (mixHash (hash s) (mixHash (hash c) (hash ls))))
    | .recr pos (.inl s) ls l => mixHash 3 (mixHash (hash pos) (mixHash (hash s) (mixHash (hash ls) (hash l))))
    | .recr pos (.inr a) ls l => mixHash 4 (mixHash (hash pos) (mixHash (hash a) (mixHash (hash ls) (hash l))))
    | .quot pos kind ls => mixHash 5 (mixHash (hash pos) (mixHash (hash kind) (hash ls)))

/-- Environment position referenced by a `KHead`. -/
def KHead.pos : KHead → Nat
  | .ind pos _ _ => pos
  | .ctor pos _ _ _ => pos
  | .recr pos _ _ _ => pos
  | .quot pos _ _ => pos

/-- Instantiate all `FLevel` arguments in a `KHead` by `fls`. -/
def KHead.instLevels (fls : Array FLevel) : KHead → KHead
  | .ind pos s ls => .ind pos s (ls.map (·.inst fls))
  | .ctor pos s c ls => .ctor pos s c (ls.map (·.inst fls))
  | .recr pos s ls l => .recr pos s (ls.map (·.inst fls)) (l.inst fls)
  | .quot pos kind ls => .quot pos kind (ls.map (·.inst fls))

/-- Check that every level parameter index occurring in a `KHead` is `< ℓ`. -/
def KHead.checkLevelsValid (ℓ : Nat) : KHead → Bool
  | .ind _ _ ls => ls.all fun fl => (fl.toRaw ℓ).isSome
  | .ctor _ _ _ ls => ls.all fun fl => (fl.toRaw ℓ).isSome
  | .recr _ _ ls l => ls.all (fun fl => (fl.toRaw ℓ).isSome) && (l.toRaw ℓ).isSome
  | .quot _ _ ls => ls.all fun fl => (fl.toRaw ℓ).isSome

/-- Check whether two `KHead`s are equal up to universe level equality `lvlEq`. -/
def KHead.levelEq (lvlEq : FLevel → FLevel → Bool) : KHead → KHead → Bool
  | .ind p₁ s₁ ls₁, .ind p₂ s₂ ls₂ =>
    p₁ == p₂ && s₁ == s₂ && ls₁.size == ls₂.size &&
      (List.range ls₁.size).all fun i => lvlEq (ls₁[i]?.getD .zero) (ls₂[i]?.getD .zero)
  | .ctor p₁ s₁ c₁ ls₁, .ctor p₂ s₂ c₂ ls₂ =>
    p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && ls₁.size == ls₂.size &&
      (List.range ls₁.size).all fun i => lvlEq (ls₁[i]?.getD .zero) (ls₂[i]?.getD .zero)
  | .recr p₁ s₁ ls₁ l₁, .recr p₂ s₂ ls₂ l₂ =>
    p₁ == p₂ && s₁ == s₂ && lvlEq l₁ l₂ && ls₁.size == ls₂.size &&
      (List.range ls₁.size).all fun i => lvlEq (ls₁[i]?.getD .zero) (ls₂[i]?.getD .zero)
  | .quot p₁ k₁ ls₁, .quot p₂ k₂ ls₂ =>
    p₁ == p₂ && k₁ == k₂ && ls₁.size == ls₂.size &&
      (List.range ls₁.size).all fun i => lvlEq (ls₁[i]?.getD .zero) (ls₂[i]?.getD .zero)
  | _, _ => false

/-! ### Closed Telescope Substitution & Saturation β-Reduction -/

private theorem lam_wkClosed_apps_beta_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ : Ctx ζ ℓ 0 (0 + k)) (body : Expr ζ ℓ (0 + k))
    (xs : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T) :
    E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs ≡
      body.subst (fun v : Fin (0 + k) => xs ⟨v.val, by omega⟩) : T := by
  have hwk : (Δ.lam body).wkClosed (n := n) =
      (Ctx.substN (Fin.elim0 : Subst ζ ℓ 0 n) k Δ).lam
        (body.subst (Subst.liftN (Fin.elim0 : Subst ζ ℓ 0 n) k)) := by
    rw [← Expr.subst_closed (σ := (Fin.elim0 : Subst ζ ℓ 0 n)), Ctx.lam_subst]
  rw [hwk] at h ⊢
  have hbeta := Ctx.lam_apps_beta (Δ := Ctx.substN (Fin.elim0 : Subst ζ ℓ 0 n) k Δ) hE hΓ h
  have hcomp : (body.subst (Subst.liftN (Fin.elim0 : Subst ζ ℓ 0 n) k)).subst
      (Fin.append Subst.id xs) = body.subst (fun v : Fin (0 + k) => xs ⟨v.val, by omega⟩) := by
    rw [Expr.subst_subst]
    congr 1; funext v
    have hnat : v = Fin.natAdd 0 ⟨v.val, by omega⟩ := Fin.ext (by simp)
    rw [hnat]
    have hv := Subst.liftN_var (Fin.elim0 : Subst ζ ℓ 0 n) (⟨v.val, by omega⟩ : Fin k)
    rw [Subst.comp, hv]; dsimp only [Expr.subst]; rw [Fin.append_right]
    congr 1; apply Fin.ext; simp
  rwa [hcomp] at hbeta

theorem Ctx.lam_wkClosed_apps_beta {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ : Ctx ζ ℓ 0 k) (body : Expr ζ ℓ k)
    (xs : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T) :
    E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs ≡ body.subst xs : T := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Ctx ζ ℓ 0 m) (body : Expr ζ ℓ m)
      (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T),
      E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs ≡
        body.subst (fun v : Fin m => xs ⟨v.val, by omega⟩) : T := by
    rintro _ rfl Δ body h
    exact lam_wkClosed_apps_beta_aux Δ body xs hE hΓ h
  simpa using hgen k (Nat.zero_add k).symm Δ body h

/-! ### Unified Logical Head Specification (`HeadSpec`) -/

/-- A closed logical head specification: telescope `tele`, saturated `body`, return type `ret`. -/
structure HeadSpec (ζ : Sigs) (ℓ : Nat) where
  arity : Nat
  tele : Ctx ζ ℓ 0 arity
  body : Expr ζ ℓ arity
  ret : Expr ζ ℓ arity

/-- Closed η-expanded head term `Δ.lam body : Expr ζ ℓ 0`. -/
def HeadSpec.term {ζ : Sigs} {ℓ : Nat} (H : HeadSpec ζ ℓ) : Expr ζ ℓ 0 :=
  H.tele.lam H.body

/-- Closed head type `Δ.pi ret : Expr ζ ℓ 0`. -/
def HeadSpec.type {ζ : Sigs} {ℓ : Nat} (H : HeadSpec ζ ℓ) : Expr ζ ℓ 0 :=
  H.tele.pi H.ret

/-- Map a `HeadSpec` across a signature inclusion `pre : ζ₁ ⟶ ζ₂`. -/
def HeadSpec.map {ζ₁ ζ₂ : Sigs} {ℓ : Nat} (pre : ζ₁ ⟶ ζ₂) (H : HeadSpec ζ₁ ℓ) : HeadSpec ζ₂ ℓ where
  arity := H.arity
  tele := H.tele.map pre
  body := H.body.map pre
  ret := H.ret.map pre

/-- Instantiate universe levels in a `HeadSpec`. -/
def HeadSpec.instL {ζ : Sigs} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂) (H : HeadSpec ζ ℓ₁) :
    HeadSpec ζ ℓ₂ where
  arity := H.arity
  tele := H.tele{ls}
  body := H.body{ls}
  ret := H.ret{ls}

@[simp] theorem HeadSpec.term_map {ζ₁ ζ₂ : Sigs} {ℓ : Nat} (pre : ζ₁ ⟶ ζ₂) (H : HeadSpec ζ₁ ℓ) :
    (H.map pre).term = H.term.map pre :=
  (Ctx.map_lam pre H.body H.tele).symm

@[simp] theorem HeadSpec.type_map {ζ₁ ζ₂ : Sigs} {ℓ : Nat} (pre : ζ₁ ⟶ ζ₂) (H : HeadSpec ζ₁ ℓ) :
    (H.map pre).type = H.type.map pre :=
  (Ctx.map_pi pre H.ret H.tele).symm

@[simp] theorem HeadSpec.term_instL {ζ : Sigs} {ℓ₁ ℓ₂ : Nat}
    (ls : Param ℓ₁ → Level ℓ₂) (H : HeadSpec ζ ℓ₁) :
    (H.instL ls).term = H.term{ls} :=
  (Ctx.lam_instL ls H.tele H.body).symm

@[simp] theorem HeadSpec.type_instL {ζ : Sigs} {ℓ₁ ℓ₂ : Nat}
    (ls : Param ℓ₁ → Level ℓ₂) (H : HeadSpec ζ ℓ₁) :
    (H.instL ls).type = H.type{ls} :=
  (Ctx.pi_instL ls H.tele H.ret).symm

/-- **One Typing Rule**: every well-formed `HeadSpec` gives a closed head term of its Pi type. -/
theorem HeadSpec.term_hasType {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (H : HeadSpec ζ ℓ) (hTele : E[H.tele] ⊢ ok) (hBody : E[H.tele] ⊢ H.body : H.ret) :
    E[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  have hclosed : E[.nil] ⊢ H.term : H.type :=
    Ctx.lam_congr (Γ := .nil) (Δ := H.tele) (by simpa using hTele) (by simpa using hBody)
  exact hclosed.wkClosed

/-- **One Saturation Rule**: saturating `H.term.wkClosed` with `H.arity` arguments β-reduces
definitionally to `H.body.subst xs` at any inferred type `T`. -/
theorem HeadSpec.term_saturate_defeq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (H : HeadSpec ζ ℓ) {xs : Fin H.arity → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ H.term.wkClosed.apps xs : T) :
    E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs : T :=
  Ctx.lam_wkClosed_apps_beta H.tele H.body xs hE hΓ h

/-! ### Verified Field-Order Permutations (`Perm`) and Bidirectional `SubstWF` -/

/-- A verified bijection between Lean's constructor field order and metalean's canonical
(ordinary-before-recursive) order on `Fin k`.
`toMeta j` is the canonical position of Lean field `j`;
`toLean o` is the Lean position of canonical field `o`. -/
structure Perm (k : Nat) where
  toMeta : Fin k → Fin k
  toLean : Fin k → Fin k
  left_inv : ∀ j : Fin k, toLean (toMeta j) = j
  right_inv : ∀ o : Fin k, toMeta (toLean o) = o

/-- Identity permutation (ordinary fields already precede recursive fields). -/
def Perm.id (k : Nat) : Perm k where
  toMeta := _root_.id
  toLean := _root_.id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decode an `Array Nat` `metaOrder` into a verified `Perm k` (empty array = identity). -/
def Perm.ofArray? (mo : Array Nat) (k : Nat) : Option (Perm k) :=
  if mo.isEmpty then some (Perm.id k)
  else if hsz : mo.size = k then
    let fMeta? : Fin k → Option (Fin k) := fun j =>
      let v := mo[j.val]'(by omega)
      if hv : v < k then some ⟨v, hv⟩ else none
    let fLean? : Fin k → Option (Fin k) := fun o =>
      (mo.toList.idxOf? o.val).bind fun j => if hj : j < k then some ⟨j, hj⟩ else none
    match Fin.mapM fMeta?, Fin.mapM fLean? with
    | some toMeta, some toLean =>
      if h1 : ∀ j : Fin k, toLean (toMeta j) = j then
        if h2 : ∀ o : Fin k, toMeta (toLean o) = o then
          some ⟨toMeta, toLean, h1, h2⟩
        else none
      else none
    | _, _ => none
  else none

/-- Extend a permutation on the first `k` slots by the identity on `r` trailing IH slots. -/
def Perm.extendId {k : Nat} (p : Perm k) (r : Nat) : Perm (k + r) where
  toMeta j := if hj : j.val < k then (p.toMeta ⟨j.val, hj⟩).castAdd r else j
  toLean o := if ho : o.val < k then (p.toLean ⟨o.val, ho⟩).castAdd r else o
  left_inv j := by
    by_cases hj : j.val < k
    · have hlt : (p.toMeta ⟨j.val, hj⟩).val < k := (p.toMeta ⟨j.val, hj⟩).isLt
      simp only [hj, ↓reduceDIte, Fin.val_castAdd, hlt]
      exact Fin.ext (by simpa using congrArg Fin.val (p.left_inv ⟨j.val, hj⟩))
    · simp only [hj, ↓reduceDIte]
  right_inv o := by
    by_cases ho : o.val < k
    · have hlt : (p.toLean ⟨o.val, ho⟩).val < k := (p.toLean ⟨o.val, ho⟩).isLt
      simp only [ho, ↓reduceDIte, Fin.val_castAdd, hlt]
      exact Fin.ext (by simpa using congrArg Fin.val (p.right_inv ⟨o.val, ho⟩))
    · simp only [ho, ↓reduceDIte]

/-- Renaming from canonical context `a + k` to permuted (Lean) context `a + k`. -/
def Perm.toRen {a k : Nat} (p : Perm k) : Ren (a + k) (a + k) := fun v =>
  if h : v.val < a then ⟨v.val, by omega⟩
  else ⟨a + (p.toLean ⟨v.val - a, by omega⟩).val, by omega⟩

/-- Renaming from permuted (Lean) context `a + k` back to canonical context `a + k`. -/
def Perm.invRen {a k : Nat} (p : Perm k) : Ren (a + k) (a + k) := fun v =>
  if h : v.val < a then ⟨v.val, by omega⟩
  else ⟨a + (p.toMeta ⟨v.val - a, by omega⟩).val, by omega⟩

def Perm.toSubst {ζ : Sigs} {ℓ a k : Nat} (p : Perm k) : Subst ζ ℓ (a + k) (a + k) :=
  fun v => .var (p.toRen v)

def Perm.invSubst {ζ : Sigs} {ℓ a k : Nat} (p : Perm k) : Subst ζ ℓ (a + k) (a + k) :=
  fun v => .var (p.invRen v)

theorem Perm.toRen_invRen {a k : Nat} (p : Perm k) (v : Var (a + k)) :
    p.toRen (p.invRen v) = v := by
  unfold Perm.toRen Perm.invRen
  by_cases h : v.val < a
  · simp [h]
  · simp only [h, ↓reduceDIte, show ¬ (a + (p.toMeta ⟨v.val - a, by omega⟩).val < a) by omega]
    apply Fin.ext
    simp only [Nat.add_sub_cancel_left, Fin.eta, p.left_inv]
    omega

theorem Perm.invRen_toRen {a k : Nat} (p : Perm k) (v : Var (a + k)) :
    p.invRen (p.toRen v) = v := by
  unfold Perm.toRen Perm.invRen
  by_cases h : v.val < a
  · simp [h]
  · simp only [h, ↓reduceDIte, show ¬ (a + (p.toLean ⟨v.val - a, by omega⟩).val < a) by omega]
    apply Fin.ext
    simp only [Nat.add_sub_cancel_left, Fin.eta, p.right_inv]
    omega

private theorem finMapM_some {k : Nat} {α : Fin k → Type _}
    {f : (i : Fin k) → Option (α i)} {g : (i : Fin k) → α i}
    (h : Fin.mapM f = some g) (i : Fin k) : f i = some (g i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    simp only [Fin.mapM, Functor.map, Seq.seq, Option.map, Option.bind] at h
    cases h0 : f 0 with
    | none => rw [h0] at h; cases h
    | some a =>
      rw [h0] at h
      cases hr : Fin.mapM (fun j : Fin k => f j.succ) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact ih hr j

private theorem finMapM_eq_some {k : Nat} {α : Fin k → Type _}
    {f : (i : Fin k) → Option (α i)} {g : (i : Fin k) → α i}
    (h : ∀ i : Fin k, f i = some (g i)) : Fin.mapM f = some g := by
  induction k with
  | zero =>
    simp only [Fin.mapM, Pure.pure, Option.some.injEq]
    funext i; exact i.elim0
  | succ k ih =>
    simp only [Fin.mapM, Functor.map, Seq.seq, Option.map, Option.bind, h 0,
      ih (fun j => h j.succ), Option.some.injEq]
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private theorem expr_rename_eq_subst {ζ : Sigs} {ℓ m n : Nat}
    (r : Ren m n) (e : Expr ζ ℓ m) :
    e.rename r = e.subst (fun v => .var (r v)) := by
  have h1 : (e.rename r).subst Subst.id = e.subst (fun v => .var (r v)) := by
    rw [Expr.rename_subst]; rfl
  rwa [Expr.subst_id] at h1

/-- Partial renaming `Expr.rename?` agrees with total `Expr.rename` whenever `ρ` agrees with `r`
on every defined slot. -/
theorem Expr.rename?_eq_rename {ζ : Sigs} {ℓ m n : Nat}
    {ρ : Fin m → Option (Fin n)} {r : Ren m n} {e : Expr ζ ℓ m} {e' : Expr ζ ℓ n}
    (hagree : ∀ v w, ρ v = some w → r v = w)
    (h : e.rename? ρ = some e') :
    e' = e.rename r := by
  induction e generalizing n with
  | var v =>
    dsimp only [Expr.rename?] at h; simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    dsimp only [Expr.rename]; rw [hagree v w hw]
  | sort l => dsimp only [Expr.rename?] at h; simp only [Option.some.injEq] at h; subst h; rfl
  | const η ls => dsimp only [Expr.rename?] at h; simp only [Option.some.injEq] at h; subst h; rfl
  | ind η s ls ps is ihps ihis =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ps', hps, is', his, rfl⟩ := h
    dsimp only [Expr.rename]; congr 1
    · funext p; exact ihps p hagree (finMapM_some hps p)
    · funext i; exact ihis i hagree (finMapM_some his i)
  | ctor η s c ls ps fds recFds ihps ihfds ihrec =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ps', hps, fds', hfds, rec', hrec, rfl⟩ := h
    dsimp only [Expr.rename]; congr 1
    · funext p; exact ihps p hagree (finMapM_some hps p)
    · funext f; exact ihfds f hagree (finMapM_some hfds f)
    · funext f; exact ihrec f hagree (finMapM_some hrec f)
  | recr η s ls l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨msL, hmsL, msR, hmsR, minsL, hminsL, minsR, hminsR, ps', hps, is', his, maj', hmaj, rfl⟩ := h
    dsimp only [Expr.rename]; congr 1
    · funext p; exact ihps p hagree (finMapM_some hps p)
    · funext t; cases t with
      | inl s₀ => exact ihms (.inl s₀) hagree (finMapM_some hmsL s₀)
      | inr a => exact ihms (.inr a) hagree (finMapM_some hmsR a)
    · funext t c; cases t with
      | inl s₀ => exact ihmins (.inl s₀) c hagree (finMapM_some (finMapM_some hminsL s₀) c)
      | inr a => exact ihmins (.inr a) c hagree (finMapM_some (finMapM_some hminsR a) c)
    · funext i; exact ihis i hagree (finMapM_some his i)
    · exact ihmaj hagree hmaj
  | quot η l α r' ihα ihr =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨α', hα, r'', hr, rfl⟩ := h
    dsimp only [Expr.rename]; rw [ihα hagree hα, ihr hagree hr]
  | quotMk η l α r' a ihα ihr iha =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨α', hα, r'', hr, a', ha, rfl⟩ := h
    dsimp only [Expr.rename]; rw [ihα hagree hα, ihr hagree hr, iha hagree ha]
  | quotLift η l₁ l₂ α r' β f hh a ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨α', hα, r'', hr, β', hβ, f', hf, hh', hhh, a', ha, rfl⟩ := h
    dsimp only [Expr.rename]; rw [ihα hagree hα, ihr hagree hr, ihβ hagree hβ, ihf hagree hf, ihh hagree hhh, iha hagree ha]
  | quotInd η l α r' β f a ihα ihr ihβ ihf iha =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨α', hα, r'', hr, β', hβ, f', hf, a', ha, rfl⟩ := h
    dsimp only [Expr.rename]; rw [ihα hagree hα, ihr hagree hr, ihβ hagree hβ, ihf hagree hf, iha hagree ha]
  | app f a ihf iha =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf, a', ha, rfl⟩ := h
    dsimp only [Expr.rename]; rw [ihf hagree hf, iha hagree ha]
  | lam d b ihd ihb =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d', hd, b', hb, rfl⟩ := h
    have hlift : ∀ v w, liftMap? ρ v = some w → r.lift v = w := by
      intro v w hvw
      cases v using Fin.lastCases with
      | last =>
        simp only [liftMap?, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hvw
        rw [Ren.lift_last, hvw]
      | cast u =>
        simp only [liftMap?, Fin.val_castSucc, u.isLt, ↓reduceDIte, Option.map_eq_some_iff] at hvw
        obtain ⟨w', hw', rfl⟩ := hvw
        rw [Ren.lift_castSucc, hagree u w' hw']
    dsimp only [Expr.rename]; rw [ihd hagree hd, ihb hlift hb]
  | forallE d b ihd ihb =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d', hd, b', hb, rfl⟩ := h
    have hlift : ∀ v w, liftMap? ρ v = some w → r.lift v = w := by
      intro v w hvw
      cases v using Fin.lastCases with
      | last =>
        simp only [liftMap?, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hvw
        rw [Ren.lift_last, hvw]
      | cast u =>
        simp only [liftMap?, Fin.val_castSucc, u.isLt, ↓reduceDIte, Option.map_eq_some_iff] at hvw
        obtain ⟨w', hw', rfl⟩ := hvw
        rw [Ren.lift_castSucc, hagree u w' hw']
    dsimp only [Expr.rename]; rw [ihd hagree hd, ihb hlift hb]
  | letE t v b iht ihv ihb =>
    dsimp only [Expr.rename?] at h; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, v', hv, b', hb, rfl⟩ := h
    have hlift : ∀ u w, liftMap? ρ u = some w → r.lift u = w := by
      intro u w huw
      cases u using Fin.lastCases with
      | last =>
        simp only [liftMap?, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at huw
        rw [Ren.lift_last, huw]
      | cast u₀ =>
        simp only [liftMap?, Fin.val_castSucc, u₀.isLt, ↓reduceDIte, Option.map_eq_some_iff] at huw
        obtain ⟨w', hw', rfl⟩ := huw
        rw [Ren.lift_castSucc, hagree u₀ w' hw']
    dsimp only [Expr.rename]; rw [iht hagree ht, ihv hagree hv, ihb hlift hb]

/-- `Δ'` is a permutation of `Δ` along `p : Perm k` (every Lean slot `j` equals the corresponding
canonical slot `p.toMeta j` weakened to `a + k` and renamed along `p.toRen`). -/
def Perm.TeleMatch {ζ : Sigs} {ℓ a k : Nat} (p : Perm k)
    (Δ Δ' : Ctx ζ ℓ a (a + k)) : Prop :=
  ∀ j : Fin k,
    (Δ'.entry (p := a + j.val) (by omega) (by omega)).rename
      (fun v : Fin (a + j.val) => (⟨v.val, by have := v.isLt; omega⟩ : Fin (a + k))) =
    ((Δ.entry (p := a + (p.toMeta j).val) (by omega) (by omega)).rename
      (fun v : Fin (a + (p.toMeta j).val) => (⟨v.val, by have := v.isLt; omega⟩ : Fin (a + k)))).rename
      p.toRen

/-- `Ctx.permute?` implies `Perm.TeleMatch` (pure syntax, no typing needed). -/
theorem Perm.teleMatch_of_permute? {ζ : Sigs} {ℓ a k : Nat} (p : Perm k)
    {Δ Δ' : Ctx ζ ℓ a (a + k)}
    (hperm : Ctx.permute? (k := k) rfl (some ∘ p.toMeta) (some ∘ p.toLean) Δ = some Δ') :
    p.TeleMatch Δ Δ' := by
  have haux : ∀ (m : Nat) (hm : m ≤ k) (Δm : Ctx ζ ℓ a (a + m)),
      Ctx.permuteAux? (k := k) rfl (some ∘ p.toMeta) (some ∘ p.toLean) Δ m hm = some Δm →
      ∀ (j : Nat) (hj : j < m),
        (Δ.entry (p := a + (p.toMeta ⟨j, by omega⟩).val) (by omega) (by omega)).rename?
          (Ctx.permuteMap? a j (some ∘ p.toLean) (p.toMeta ⟨j, by omega⟩)) =
        some (Δm.entry (p := a + j) (by omega) (by omega)) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hj; omega
    | succ m ih =>
      intro hm Δm h j hj
      simp only [Ctx.permuteAux?, Function.comp_apply, Bind.bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨Δprev, hprev, t', ht', rfl⟩ := h
      by_cases hjm : j = m
      · subst hjm
        simpa [Ctx.entry_snoc_self] using ht'
      · have hlt : j < m := by omega
        rw [Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
        exact ih (by omega) Δprev hprev j hlt
  intro j
  have hj := haux k (Nat.le_refl k) Δ' hperm j.val j.isLt
  have hagree : ∀ (v : Fin (a + (p.toMeta j).val)) (w : Fin (a + j.val)),
      Ctx.permuteMap? a j.val (some ∘ p.toLean) (p.toMeta j) v = some w →
      p.toRen (a := a) ⟨v.val, by omega⟩ = ⟨w.val, by omega⟩ := by
    intro v w hvw
    unfold Ctx.permuteMap? at hvw
    by_cases hv : v.val < a
    · simp only [hv, ↓reduceDIte, Option.some.injEq] at hvw
      subst hvw
      simp [Perm.toRen, hv]
    · simp only [hv, ↓reduceDIte, Function.comp_apply, Bind.bind, Option.bind_some] at hvw
      split at hvw
      · simp only [Option.some.injEq] at hvw
        subst hvw
        simp [Perm.toRen, hv]
      · cases hvw
  have hcomp : ∀ {m₁ m₂ m₃ : Nat} {ρ : Fin m₁ → Option (Fin m₂)} {r₂ : Ren m₂ m₃} {r₁ : Ren m₁ m₃}
      {e : Expr ζ ℓ m₁} {e' : Expr ζ ℓ m₂},
      (∀ v w, ρ v = some w → r₂ w = r₁ v) →
      e.rename? ρ = some e' →
      e'.rename r₂ = e.rename r₁ := by
    intro m₁ m₂ m₃ ρ r₂ r₁ e e' hag hre
    have hre' : e.rename? (fun v => (ρ v).map r₂) = some (e'.rename r₂) := by
      clear hag r₁
      induction e generalizing m₂ m₃ with
      | var v =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Option.map_eq_some_iff] at hre ⊢
        obtain ⟨w, hw, rfl⟩ := hre
        exact ⟨r₂ w, ⟨w, hw, rfl⟩, rfl⟩
      | sort _ => dsimp only [Expr.rename?] at hre ⊢; simp only [Option.some.injEq] at hre ⊢; subst hre; rfl
      | const _ _ => dsimp only [Expr.rename?] at hre ⊢; simp only [Option.some.injEq] at hre ⊢; subst hre; rfl
      | ind _ _ _ ps is ihps ihis =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨ps', hps, is', his, rfl⟩ := hre
        refine ⟨fun p => (ps' p).rename r₂, finMapM_eq_some fun p => ihps p (finMapM_some hps p),
          fun i => (is' i).rename r₂, finMapM_eq_some fun i => ihis i (finMapM_some his i), rfl⟩
      | ctor _ _ _ _ ps fds rec ihps ihfds ihrec =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨ps', hps, fds', hfds, rec', hrec, rfl⟩ := hre
        refine ⟨fun p => (ps' p).rename r₂, finMapM_eq_some fun p => ihps p (finMapM_some hps p),
          fun f => (fds' f).rename r₂, finMapM_eq_some fun f => ihfds f (finMapM_some hfds f),
          fun r => (rec' r).rename r₂, finMapM_eq_some fun r => ihrec r (finMapM_some hrec r), rfl⟩
      | recr _ _ _ _ ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨msL, hmsL, msR, hmsR, minsL, hminsL, minsR, hminsR, ps', hps, is', his, maj', hmaj, rfl⟩ := hre
        refine ⟨fun t => (msL t).rename r₂, finMapM_eq_some fun t => ihms (.inl t) (finMapM_some hmsL t),
          fun a => (msR a).rename r₂, finMapM_eq_some fun a => ihms (.inr a) (finMapM_some hmsR a),
          fun t c => (minsL t c).rename r₂,
          finMapM_eq_some fun t => finMapM_eq_some fun c => ihmins (.inl t) c (finMapM_some (finMapM_some hminsL t) c),
          fun a c => (minsR a c).rename r₂,
          finMapM_eq_some fun a => finMapM_eq_some fun c => ihmins (.inr a) c (finMapM_some (finMapM_some hminsR a) c),
          fun p => (ps' p).rename r₂, finMapM_eq_some fun p => ihps p (finMapM_some hps p),
          fun i => (is' i).rename r₂, finMapM_eq_some fun i => ihis i (finMapM_some his i),
          maj'.rename r₂, ihmaj hmaj, ?_⟩
        dsimp only [Expr.rename]
        congr 1
        · funext t; cases t <;> rfl
        · funext t c; cases t <;> rfl
      | quot _ _ α r ihα ihr =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨α', hα, r', hr, rfl⟩ := hre
        exact ⟨α'.rename r₂, ihα hα, r'.rename r₂, ihr hr, rfl⟩
      | quotMk _ _ α r a ihα ihr iha =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨α', hα, r', hr, a', ha, rfl⟩ := hre
        exact ⟨α'.rename r₂, ihα hα, r'.rename r₂, ihr hr, a'.rename r₂, iha ha, rfl⟩
      | quotLift _ _ _ α r β f hh a ihα ihr ihβ ihf ihh iha =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨α', hα, r', hr, β', hβ, f', hf, hh', hhh, a', ha, rfl⟩ := hre
        exact ⟨α'.rename r₂, ihα hα, r'.rename r₂, ihr hr, β'.rename r₂, ihβ hβ,
          f'.rename r₂, ihf hf, hh'.rename r₂, ihh hhh, a'.rename r₂, iha ha, rfl⟩
      | quotInd _ _ α r β f a ihα ihr ihβ ihf iha =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨α', hα, r', hr, β', hβ, f', hf, a', ha, rfl⟩ := hre
        exact ⟨α'.rename r₂, ihα hα, r'.rename r₂, ihr hr, β'.rename r₂, ihβ hβ,
          f'.rename r₂, ihf hf, a'.rename r₂, iha ha, rfl⟩
      | app f a ihf iha =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨f', hf, a', ha, rfl⟩ := hre
        exact ⟨f'.rename r₂, ihf hf, a'.rename r₂, iha ha, rfl⟩
      | lam d b ihd ihb =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨d', hd, b', hb, rfl⟩ := hre
        have hliftEq : liftMap? (fun v => (ρ v).map r₂) = fun v => (liftMap? ρ v).map r₂.lift := by
          funext v; cases v using Fin.lastCases with
          | last => simp [liftMap?, Ren.lift_last]
          | cast u =>
            simp only [liftMap?, Fin.val_castSucc, u.isLt, ↓reduceDIte, Option.map_map]
            congr 1; funext x; exact (Ren.lift_castSucc r₂ x).symm
        exact ⟨d'.rename r₂, ihd hd, b'.rename r₂.lift, hliftEq ▸ ihb hb, rfl⟩
      | forallE d b ihd ihb =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨d', hd, b', hb, rfl⟩ := hre
        have hliftEq : liftMap? (fun v => (ρ v).map r₂) = fun v => (liftMap? ρ v).map r₂.lift := by
          funext v; cases v using Fin.lastCases with
          | last => simp [liftMap?, Ren.lift_last]
          | cast u =>
            simp only [liftMap?, Fin.val_castSucc, u.isLt, ↓reduceDIte, Option.map_map]
            congr 1; funext x; exact (Ren.lift_castSucc r₂ x).symm
        exact ⟨d'.rename r₂, ihd hd, b'.rename r₂.lift, hliftEq ▸ ihb hb, rfl⟩
      | letE t v b iht ihv ihb =>
        dsimp only [Expr.rename?] at hre ⊢; simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hre ⊢
        obtain ⟨t', ht, v', hv, b', hb, rfl⟩ := hre
        have hliftEq : liftMap? (fun v => (ρ v).map r₂) = fun v => (liftMap? ρ v).map r₂.lift := by
          funext v; cases v using Fin.lastCases with
          | last => simp [liftMap?, Ren.lift_last]
          | cast u =>
            simp only [liftMap?, Fin.val_castSucc, u.isLt, ↓reduceDIte, Option.map_map]
            congr 1; funext x; exact (Ren.lift_castSucc r₂ x).symm
        exact ⟨t'.rename r₂, iht ht, v'.rename r₂, ihv hv, b'.rename r₂.lift, hliftEq ▸ ihb hb, rfl⟩
    exact Expr.rename?_eq_rename (fun v w hvw => by
      simp only [Option.map_eq_some_iff] at hvw
      obtain ⟨u, hu, rfl⟩ := hvw
      exact (hag v u hu).symm) hre'
  rw [Expr.rename_rename]
  exact hcomp (fun v w hvw => (hagree v w hvw).symm) hj

/-- Identity permutation satisfies `Perm.TeleMatch` for any telescope `Δ`. -/
theorem Perm.teleMatch_id {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    (Perm.id k).TeleMatch Δ Δ := by
  intro j
  have hren : (Perm.id k).toRen (a := a) = Ren.id := by
    funext v; unfold Perm.toRen Perm.id; split <;> (apply Fin.ext; simp [Ren.id])
    omega
  rw [hren, Expr.rename_id]
  rfl

/-- `Perm.toSubst` is a well-formed substitution from `Γ ++ Δ'` to `Γ ++ Δ` whenever
both contexts are well-formed and `p.TeleMatch Δ Δ'`. -/
theorem Perm.toSubst_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ a k : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ Δ' : Ctx ζ ℓ a (a + k)} (p : Perm k)
    (hΓΔ' : E[Γ ++ Δ'] ⊢[K] ok) (hm : p.TeleMatch Δ Δ') :
    E[Γ ++ Δ'] ⊢[K] p.toSubst ⊣ Γ ++ Δ := by
  intro v
  have hvar := hΓΔ'.var (p.toRen v)
  suffices hty : (Γ ++ Δ').get (p.toRen v) = ((Γ ++ Δ).get v).subst p.toSubst by
    simpa [Perm.toSubst, hty] using hvar
  by_cases hv : v.val < a
  · have hrv : (p.toRen v).val = v.val := by simp [Perm.toRen, hv]
    rw [Ctx.get_eq_entry_rename (Γ ++ Δ') (p.toRen v) v.val (by omega) hrv,
      Ctx.get_subst (Γ ++ Δ) p.toSubst v v.val v.isLt rfl]
    change _ = ((Γ ++ Δ).entry (Nat.zero_le v.val) v.isLt).subst
      (fun w => Expr.var (p.toRen (w.castLE (Nat.le_of_lt v.isLt))))
    rw [← expr_rename_eq_subst,
      Ctx.entry_append_left Γ Δ' (Nat.zero_le v.val) hv (by omega),
      Ctx.entry_append_left Γ Δ (Nat.zero_le v.val) hv v.isLt]
    congr 1; funext w
    apply Fin.ext; simp [Perm.toRen, show w.val < a by omega]
  · let o : Fin k := ⟨v.val - a, by omega⟩
    let j : Fin k := p.toLean o
    have hvo : v.val = a + o.val := by simp [o]; omega
    have hrv : (p.toRen v).val = a + j.val := by simp [Perm.toRen, hv, j, o]
    rw [Ctx.get_eq_entry_rename (Γ ++ Δ') (p.toRen v) (a + j.val) (by omega) hrv,
      Ctx.get_subst (Γ ++ Δ) p.toSubst v (a + o.val) (by omega) hvo]
    change _ = ((Γ ++ Δ).entry (Nat.zero_le (a + o.val)) (by omega)).subst
      (fun w => Expr.var (p.toRen (w.castLE (by omega))))
    rw [← expr_rename_eq_subst,
      Ctx.entry_append_right Γ Δ' (Nat.zero_le _) (by omega) (by omega),
      Ctx.entry_append_right Γ Δ (Nat.zero_le _) (by omega) (by omega)]
    have hmj := hm j
    have hmo : p.toMeta j = o := p.right_inv o
    have hstep : ∀ (o' : Fin k) (ho' : o' = o),
        ((Δ.entry (p := a + o'.val) (by omega) (by omega)).rename
          (fun u : Fin (a + o'.val) => (⟨u.val, by have := u.isLt; omega⟩ : Fin (a + k)))).rename p.toRen =
        (Δ.entry (p := a + o.val) (by omega) (by omega)).rename
          (fun w : Fin (a + o.val) => p.toRen (w.castLE (by omega))) := by
      rintro _ rfl; rw [Expr.rename_rename]; rfl
    exact hmj.trans (hstep (p.toMeta j) hmo)

/-- `Perm.invSubst` is a well-formed substitution from `Γ ++ Δ` to `Γ ++ Δ'` whenever
both contexts are well-formed and `p.TeleMatch Δ Δ'`. -/
theorem Perm.invSubst_wf {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ a k : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ Δ' : Ctx ζ ℓ a (a + k)} (p : Perm k)
    (hΓΔ : E[Γ ++ Δ] ⊢[K] ok) (hm : p.TeleMatch Δ Δ') :
    E[Γ ++ Δ] ⊢[K] p.invSubst ⊣ Γ ++ Δ' := by
  intro v
  have hvar := hΓΔ.var (p.invRen v)
  suffices hty : (Γ ++ Δ).get (p.invRen v) = ((Γ ++ Δ').get v).subst p.invSubst by
    simpa [Perm.invSubst, hty] using hvar
  by_cases hv : v.val < a
  · have hrv : (p.invRen v).val = v.val := by simp [Perm.invRen, hv]
    rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.invRen v) v.val (by omega) hrv,
      Ctx.get_subst (Γ ++ Δ') p.invSubst v v.val v.isLt rfl]
    change _ = ((Γ ++ Δ').entry (Nat.zero_le v.val) v.isLt).subst
      (fun w => Expr.var (p.invRen (w.castLE (Nat.le_of_lt v.isLt))))
    rw [← expr_rename_eq_subst,
      Ctx.entry_append_left Γ Δ (Nat.zero_le v.val) hv (by omega),
      Ctx.entry_append_left Γ Δ' (Nat.zero_le v.val) hv v.isLt]
    congr 1; funext w
    apply Fin.ext; simp [Perm.invRen, show w.val < a by omega]
  · let j : Fin k := ⟨v.val - a, by omega⟩
    let o : Fin k := p.toMeta j
    have hvj : v.val = a + j.val := by simp [j]; omega
    have hrv : (p.invRen v).val = a + o.val := by simp [Perm.invRen, hv, j, o]
    rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.invRen v) (a + o.val) (by omega) hrv,
      Ctx.get_subst (Γ ++ Δ') p.invSubst v (a + j.val) (by omega) hvj]
    change _ = ((Γ ++ Δ').entry (Nat.zero_le (a + j.val)) (by omega)).subst
      (fun w => Expr.var (p.invRen (w.castLE (by omega))))
    rw [← expr_rename_eq_subst,
      Ctx.entry_append_right Γ Δ (Nat.zero_le _) (by omega) (by omega),
      Ctx.entry_append_right Γ Δ' (Nat.zero_le _) (by omega) (by omega)]
    have hmj := hm j
    have hinv : ((Δ'.entry (p := a + j.val) (by omega) (by omega)).rename
        (fun u : Fin (a + j.val) => (⟨u.val, by have := u.isLt; omega⟩ : Fin (a + k)))).rename p.invRen =
        (Δ.entry (p := a + o.val) (by omega) (by omega)).rename
          (fun u : Fin (a + o.val) => (⟨u.val, by have := u.isLt; omega⟩ : Fin (a + k))) := by
      rw [hmj, Expr.rename_rename]
      have hcomp : (p.invRen (a := a)).comp (p.toRen (a := a)) = Ren.id :=
        funext (p.invRen_toRen (a := a))
      rw [hcomp, Expr.rename_id]
    rw [Expr.rename_rename] at hinv
    exact hinv.symm

/-! ### The Four Logical Head Specifications (`ind`, `ctor`, `recr`, `quot`) -/

section Heads

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- Head specification for an inductive type former `I.s.{ls}`. -/
def indHeadSpec {ι : IndSig} (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) : HeadSpec ζ ℓ where
  arity := ι.nparams + ι.nindices s
  tele := ((E.get η).block.argTele s){ls}
  body := .ind η s ls
    (fun p => .var ⟨p.val, by omega⟩)
    (fun i => .var ⟨ι.nparams + i.val, by omega⟩)
  ret := .sort (E.get η).block.level{ls}

private theorem ctx_substN_id {ζ : Sigs} {ℓ m k : Nat} (Δ : Ctx ζ ℓ m (m + k)) :
    Ctx.substN (Subst.id : Subst ζ ℓ m m) k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k₀ Δ₀ t ih =>
    simp only [Ctx.substN, ih, Subst.liftN_id, Expr.subst_id]

private theorem ctx_entry_castEnd {ζ : Sigs} {ℓ a b₁ b₂ p : Nat} (h : b₁ = b₂)
    (Δ : Ctx ζ ℓ a b₁) (ha : a ≤ p) (hp : p < b₂) :
    Ctx.entry (Δ.castEnd h) ha hp = Ctx.entry Δ ha (h ▸ hp) := by
  subst h; rfl

theorem indHeadSpec_wfR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    (hB : InductiveWF E η K) :
    let H := indHeadSpec E η s ls
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.body : H.ret := by
  have hpsTele : TeleWFR E K (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓp : E[(E.get η).block.params{ls}] ⊢[K] ok := by simpa using hpsTele.appendCtxWF .nil
  have hvarp (p : Fin ι.nparams) : E[(E.get η).block.params{ls}] ⊢[K] .var p :
      (E.get η).block.paramType ls .var p := by simpa using hΓp.var p
  have hisTele := hB.indexTele (s := s) hvarp
  have hidxEq : (E.get η).block.indexTele ls s .var = ((E.get η).block.indices s){ls} :=
    ctx_substN_id ((E.get η).block.indices s){ls}
  have hTele : E[((E.get η).block.argTele s){ls}] ⊢[K] ok := by
    have h := hisTele.appendCtxWF hΓp
    simpa [Inductive.argTele, Ctx.instL_append, hidxEq] using h
  refine ⟨hTele, ?_⟩
  have hps : ∀ p : Fin ι.nparams, E[((E.get η).block.argTele s){ls}] ⊢[K]
      .var ⟨p.val, by omega⟩ : (E.get η).block.paramType ls (fun q => .var ⟨q.val, by omega⟩) p := fun p => by
    have hv := (hvarp p).wkN (Δ := (E.get η).block.indexTele ls s .var)
    simpa [Inductive.argTele, Ctx.instL_append, hidxEq, Fin.castAdd, Fin.castLE] using hv
  have his : ∀ i : Fin (ι.nindices s), E[((E.get η).block.argTele s){ls}] ⊢[K]
      .var ⟨ι.nparams + i.val, by omega⟩ :
      (E.get η).block.indexType ls s (fun q => .var ⟨q.val, by omega⟩)
        (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := fun i => by
    have hv := hTele.var (Fin.natAdd ι.nparams i)
    have hget : (((E.get η).block.argTele s){ls}).get (Fin.natAdd ι.nparams i) =
        (E.get η).block.indexType ls s (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := by
      rw [Ctx.get_eq_entry_rename _ _ (ι.nparams + i.val) (by omega) (by simp)]
      simp only [Inductive.argTele, Ctx.instL_append, Inductive.indexType]
      rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
        ← Ctx.entry_instL, expr_rename_eq_subst]
      congr 1
      · funext v
        cases v using Fin.addCases with
        | left q => rw [Fin.append_left]; rfl
        | right j => rw [Fin.append_right]; rfl
      · rw [Ctx.proj_eq_entry]
    rw [hget] at hv
    simpa [Fin.natAdd] using hv
  exact DefeqR.indDF hps his hB.indDF_allow

theorem indHeadSpec_wf {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    (hE : EnvWF E) :
    let H := indHeadSpec E η s ls
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  indHeadSpec_wfR (hE.inductiveWF η)

/-- Head specification for an inductive constructor `I.c.{ls}` with field permutation `p`. -/
def ctorHeadSpec {ι : IndSig} (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) :
    HeadSpec ζ ℓ :=
  let fieldVar (o : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :
      Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
    .var ⟨ι.nparams + (p.toLean o).val, by have := (p.toLean o).isLt; omega⟩
  let ps : Fin ι.nparams → Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
    fun q => .var ⟨q.val, by omega⟩
  let fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
    fun f => fieldVar (f.castAdd (ι.ctors s c).nrecFields)
  let recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
    fun r => fieldVar (Fin.natAdd (ι.ctors s c).nfields r)
  { arity := ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
    tele := (E.get η).block.params{ls} ++ fields'
    body := .ctor η s c ls ps fds recFds
    ret := .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i }

/-- The canonical field telescope of a constructor is well formed after the parameters, and its
variables are typed at their entries. -/
theorem ctorCanonVarsR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    (hB : InductiveWF E η K) :
    let canonFields : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
      (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)
    E[(E.get η).block.params{ls} ++ canonFields] ⊢[K] ok ∧ (∀ q : Fin ι.nparams, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
        .var ⟨q.val, by omega⟩ :
        (E.get η).block.paramType ls (fun q' => .var ⟨q'.val, by omega⟩) q) ∧
      (∀ f : Fin (ι.ctors s c).nfields, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
        .var ⟨ι.nparams + f.val, by omega⟩ :
        (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun g : Fin f.val =>
            .var ⟨ι.nparams + g.val, by omega⟩)) ∧
      (∀ r : Fin (ι.ctors s c).nrecFields, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
        .var ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩ :
        (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun q => .var ⟨q.val, by omega⟩)
          (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun f => .var ⟨ι.nparams + f.val, by omega⟩)) := by
  intro canonFields
  have hpsTele : TeleWFR E K (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓp : E[(E.get η).block.params{ls}] ⊢[K] ok := by simpa using hpsTele.appendCtxWF .nil
  have hvarp (q : Fin ι.nparams) : E[(E.get η).block.params{ls}] ⊢[K] .var q :
      (E.get η).block.paramType ls .var q := by simpa using hΓp.var q
  have hcanonWF : E[(E.get η).block.params{ls} ++ canonFields] ⊢[K] ok :=
    ((hB.fieldTele s c hΓp hvarp).castEnd (Nat.add_assoc ..)).appendCtxWF hΓp
  have hpsC : ∀ q : Fin ι.nparams, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
      .var ⟨q.val, by omega⟩ :
      (E.get η).block.paramType ls (fun q' => .var ⟨q'.val, by omega⟩) q := fun q => by
    have hv := (hvarp q).wkN (Δ := canonFields)
    simpa [Fin.castAdd, Fin.castLE] using hv
  have hfdsC : ∀ f : Fin (ι.ctors s c).nfields, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
      .var ⟨ι.nparams + f.val, by omega⟩ :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun g : Fin f.val =>
          .var ⟨ι.nparams + g.val, by omega⟩) := fun f => by
    have hv := hcanonWF.var ⟨ι.nparams + f.val, by omega⟩
    have hget : ((E.get η).block.params{ls} ++ canonFields).get ⟨ι.nparams + f.val, by omega⟩ =
        (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun g : Fin f.val =>
            .var ⟨ι.nparams + g.val, by omega⟩) := by
      rw [Ctx.get_eq_entry_rename _ _ (ι.nparams + f.val) (by omega) rfl]
      rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega)]
      simp only [canonFields]
      rw [ctx_entry_castEnd, Ctor.fieldTele]
      rw [Ctx.entry_append_left _ _ (by omega) (by omega) (by omega)]
      simp only [expr_rename_eq_subst]
      have hent : ((((E.get η).block.ctors s c).ordinaryFieldTele η ls .var).entry
          (p := ι.nparams + f.val) (by omega) (by omega)) =
          (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
            (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun g : Fin f.val =>
              .var ⟨ι.nparams + g.val, by omega⟩) := by
        simp [Ctor.ordinaryFieldTele]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q => rw [Fin.append_left]; simp; rfl
        | right g => rw [Fin.append_right]; simp; rfl
      rw [hent, Expr.subst_subst]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Subst.comp, Fin.append_left, Fin.castLE]
      | right g => simp [Subst.comp, Fin.append_right, Fin.castLE]
    rwa [hget] at hv
  have hrecC : ∀ r : Fin (ι.ctors s c).nrecFields, E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
      .var ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩ :
      (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
        (fun q => .var ⟨q.val, by omega⟩)
        (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun f => .var ⟨ι.nparams + f.val, by omega⟩) := fun r => by
    have hv := hcanonWF.var ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩
    have hget : ((E.get η).block.params{ls} ++ canonFields).get
        ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩ =
        (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun q => .var ⟨q.val, by omega⟩)
          (Fin.append (fun q => .var ⟨q.val, by omega⟩) fun f => .var ⟨ι.nparams + f.val, by omega⟩) := by
      rw [Ctx.get_eq_entry_rename _ _ (ι.nparams + (ι.ctors s c).nfields + r.val) (by omega) rfl]
      rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega)]
      simp only [canonFields]
      rw [ctx_entry_castEnd, Ctor.fieldTele]
      rw [Ctx.entry_append_right _ _ (by omega) (by omega) (by omega)]
      rw [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes]
      simp only [expr_rename_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, RecField.instantiatedType_subst]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => rw [Subst.comp, Subst.comp, Fin.append_left, Fin.append_left]; dsimp only [Expr.subst, Ren.wkN]; rfl
      | right f => rw [Subst.comp, Subst.comp, Fin.append_right, Fin.append_right]; dsimp only [Expr.subst, Expr.boundVars, Ren.wkN]; rfl
    rwa [hget] at hv
  exact ⟨hcanonWF, hpsC, hfdsC, hrecC⟩

/-- The return type of a constructor head over fields `fields'` is a type at the block's level when
the permutation's renaming is a well-typed substitution from the canonical field telescope into `fields'`. -/
theorem ctorHeadSpec_ret_of_substR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    {fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hB : InductiveWF E η K) (hσ : E[(E.get η).block.params{ls} ++ fields'] ⊢[K] p.toSubst ⊣
      (E.get η).block.params{ls} ++
        ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))) :
    let H := ctorHeadSpec E η s c ls p fields'
    E[H.tele] ⊢[K] H.ret : .sort (E.get η).block.level{ls} := by
  obtain ⟨-, hpsC, hfdsC, -⟩ := ctorCanonVarsR (s := s) (c := c) (ls := ls) hB
  have hcanonRet : E[(E.get η).block.params{ls} ++ (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)] ⊢[K]
      .ind η s ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var ⟨q.val, by omega⟩) (fun f => .var ⟨ι.nparams + f.val, by omega⟩) i) : .sort (E.get η).block.level{ls} :=
    DefeqR.indDF (hK := hB.indDF_allow) hpsC fun i => hB.targetIndex_congr s c i hpsC hfdsC
  have hsub := hcanonRet.substitution hσ
  have hpermRet : (Expr.ind η s ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var ⟨q.val, by omega⟩) (fun f => .var ⟨ι.nparams + f.val, by omega⟩) i)).subst p.toSubst =
      (ctorHeadSpec E η s c ls p fields').ret := by
    dsimp only [ctorHeadSpec, Expr.subst]; simp only [Ctor.targetIndex_subst, Perm.toSubst, Perm.toRen]
    congr 1
    · funext q; simp [q.isLt]
    · funext i; congr 1
      · funext q; dsimp only [Expr.subst, Perm.toSubst, Perm.toRen]; simp [q.isLt]
      · funext f; dsimp only [Expr.subst, Perm.toSubst, Perm.toRen]; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega, Nat.add_sub_cancel_left]; rfl
  rw [hpermRet] at hsub
  exact hsub

/-- A constructor head over fields `fields'` is well-typed when the permutation's renaming is a
well-typed substitution from the canonical field telescope into `fields'`. -/
theorem ctorHeadSpec_wf_of_substR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    {fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF)
    (hfields' : E[(E.get η).block.params{ls} ++ fields'] ⊢[K] ok)
    (hσ : E[(E.get η).block.params{ls} ++ fields'] ⊢[K] p.toSubst ⊣
      (E.get η).block.params{ls} ++
        ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))) :
    let H := ctorHeadSpec E η s c ls p fields'
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.body : H.ret := by
  refine ⟨hfields', ?_⟩
  obtain ⟨-, hpsC, hfdsC, hrecC⟩ := ctorCanonVarsR (s := s) (c := c) (ls := ls) hB
  let canonFields : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :=
    (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)
  have hcanonBody : E[(E.get η).block.params{ls} ++ canonFields] ⊢[K]
      .ctor η s c ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun f => .var ⟨ι.nparams + f.val, by omega⟩)
        (fun r => .var ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩) :
      .ind η s ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var ⟨q.val, by omega⟩) (fun f => .var ⟨ι.nparams + f.val, by omega⟩) i) :=
    DefeqR.ctorDF (hK := hcK) hpsC hfdsC hrecC
      (fun f => hB.ordinaryFieldExpr_congr s c f hpsC (fun g _ => hfdsC g))
      (fun r => (hB.recursiveFieldExpr_congr s c r hpsC hfdsC).choose_spec)
      (DefeqR.indDF (hK := hB.indDF_allow) hpsC fun i => hB.targetIndex_congr s c i hpsC hfdsC)
  have hsub := hcanonBody.substitution hσ
  have hpermCtor : (Expr.ctor η s c ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun f => .var ⟨ι.nparams + f.val, by omega⟩)
        (fun r => .var ⟨ι.nparams + (ι.ctors s c).nfields + r.val, by omega⟩)).subst p.toSubst =
      (ctorHeadSpec E η s c ls p fields').body := by
    dsimp only [ctorHeadSpec, Expr.subst]; simp only [Perm.toSubst, Perm.toRen]
    congr 1
    · funext q; simp [q.isLt]
    · funext f; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega, Nat.add_sub_cancel_left]; rfl
    · funext r
      have hsub' : ι.nparams + (ι.ctors s c).nfields + r.val - ι.nparams = (ι.ctors s c).nfields + r.val := by omega
      simp [show ¬ (ι.nparams + (ι.ctors s c).nfields + r.val < ι.nparams) by omega, hsub']
      rfl
  have hpermRet : (Expr.ind η s ls
        (fun q => .var ⟨q.val, by omega⟩)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var ⟨q.val, by omega⟩) (fun f => .var ⟨ι.nparams + f.val, by omega⟩) i)).subst p.toSubst =
      (ctorHeadSpec E η s c ls p fields').ret := by
    dsimp only [ctorHeadSpec, Expr.subst]; simp only [Ctor.targetIndex_subst, Perm.toSubst, Perm.toRen]
    congr 1
    · funext q; simp [q.isLt]
    · funext i; congr 1
      · funext q; dsimp only [Expr.subst, Perm.toSubst, Perm.toRen]; simp [q.isLt]
      · funext f; dsimp only [Expr.subst, Perm.toSubst, Perm.toRen]; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega, Nat.add_sub_cancel_left]; rfl
  rwa [hpermCtor, hpermRet] at hsub

theorem ctorHeadSpec_wf_of_subst {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    {fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hE : EnvWF E)
    (hfields' : E[(E.get η).block.params{ls} ++ fields'] ⊢ ok)
    (hσ : E[(E.get η).block.params{ls} ++ fields'] ⊢ p.toSubst ⊣
      (E.get η).block.params{ls} ++
        ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))) :
    let H := ctorHeadSpec E η s c ls p fields'
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  ctorHeadSpec_wf_of_substR (hE.inductiveWF η) trivial hfields' hσ

theorem ctorHeadSpec_wfR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    {fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF)
    (hfields' : E[(E.get η).block.params{ls} ++ fields'] ⊢[K] ok)
    (hmatch : p.TeleMatch
      ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      fields') :
    let H := ctorHeadSpec E η s c ls p fields'
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.body : H.ret :=
  ctorHeadSpec_wf_of_substR hB hcK hfields' (p.toSubst_wf hfields' hmatch)

theorem ctorHeadSpec_wf {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    {fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hE : EnvWF E)
    (hfields' : E[(E.get η).block.params{ls} ++ fields'] ⊢ ok)
    (hmatch : p.TeleMatch
      ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      fields') :
    let H := ctorHeadSpec E η s c ls p fields'
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  ctorHeadSpec_wfR (hE.inductiveWF η) trivial hfields' hmatch

/-- Head specification for a canonical-order recursor `I.rec.{l, ls}` (primary OR aux sort `s`,
arbitrary `nnested`). Supports non-identity constructor field orders via `wrapCase` when
`Perm`s are non-identity, and reduces cleanly to `E.allRecrTele` when identity! -/
def recrHeadSpec {ι : IndSig} (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) : HeadSpec ζ ℓ where
  arity := ι.recrEnd s
  tele := E.allRecrTele η s ls l
  body := .recr η s ls l
    (fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve)
    (fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve)
    (fun t c => .var (IndSig.RecrBinder.case (s := s) t c).resolve)
    (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve)
    (.var (IndSig.RecrBinder.major (s := s)).resolve)
  ret := ι.recrBody s

/-- The recursor telescope is well formed and its binders are typed at their entries. -/
theorem recrHeadVarsR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF) :
    E[E.allRecrTele η s ls l] ⊢[K] ok ∧ (∀ b : IndSig.RecrBinder ι s,
      E[E.allRecrTele η s ls l] ⊢[K] .var b.resolve :
        E.recrBinderType η ls l
          (fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve)
          (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve) b) := by
  have hTele : E[E.allRecrTele η s ls l] ⊢[K] ok := by
    simpa using (hB.allRecrTele s hcK (ls := ls) (l := l)).appendCtxWF .nil
  have hget : ∀ b : IndSig.RecrBinder ι s,
      E[E.allRecrTele η s ls l] ⊢[K] .var b.resolve :
        E.recrBinderType η ls l
          (fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve)
          (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve) b := fun b => by
    have hv := hTele.var b.resolve
    have hsubst := E.allRecrTele_get_subst η ls l
      (fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve)
      (fun t c => .var (IndSig.RecrBinder.case (s := s) t c).resolve)
      (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve)
      (.var (IndSig.RecrBinder.major (s := s)).resolve) b
    rw [Inductive.recrSubst_vars, Expr.subst_id] at hsubst
    rwa [hsubst] at hv
  exact ⟨hTele, hget⟩

/-- The recursor head's telescope is well formed and its return type is a type at the motive level. -/
theorem recrHeadSpec_ret_wfR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF) :
    let H := recrHeadSpec E η s ls l
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.ret : .sort l := by
  obtain ⟨hTele, hget⟩ := recrHeadVarsR (s := s) (ls := ls) (l := l) hB hcK
  exact ⟨hTele, hB.motiveResult_congr s hTele (fun p => hget (.param p)) (hget (.motive s))
    (fun i => hget (.index i)) (hget .major)⟩

theorem recrHeadSpec_wfR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF) (hrK : K.allow η .recrDF)
    (hallow : (E.get η).block.RecAllowed ls l) :
    let H := recrHeadSpec E η s ls l
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.body : H.ret := by
  obtain ⟨hTele, hget⟩ := recrHeadVarsR (s := s) (ls := ls) (l := l) hB hcK
  refine ⟨hTele, ?_⟩
  have hps := fun p => hget (.param p)
  have hms := fun t => hget (.motive t)
  have hmins := fun t c => hget (.case t c)
  have his := fun i => hget (.index i)
  have hmaj := hget .major
  have hres := hB.motiveResult_congr s hTele hps (hms s) his hmaj
  exact DefeqR.recrDF (hK := hrK) hallow hps hms hmins his hmaj hres

theorem recrHeadSpec_wf {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    (hE : EnvWF E)
    (hallow : (E.get η).block.RecAllowed ls l) :
    let H := recrHeadSpec E η s ls l
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  recrHeadSpec_wfR (hE.inductiveWF η) trivial trivial hallow

/-- Head specification for any of the four quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
def quotHeadSpec (E : Env ζ) {qr : QuotRule} (η : Head ζ (.quot qr)) :
    (kind : KQuotKind) → (ls : List (Level ℓ)) → Option (HeadSpec ζ ℓ)
  | .type, [u] =>
    some {
      arity := 2
      tele := #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
      body := .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
      ret := .sort (qr.level u)
    }
  | .mk, [u] =>
    some {
      arity := 3
      tele := #t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩]
      body := .quotMk η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
      ret := .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
    }
  | .lift, [u, v] =>
    some {
      arity := 6
      tele := #t[
        .sort u,
        Quot.relType (.var ⟨0, by omega⟩),
        .sort v,
        .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩),
        Quot.compatType (E.get η).eqHead v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
      ]
      body := .quotLift η u v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩) (.var ⟨5, by omega⟩)
      ret := .var ⟨2, by omega⟩
    }
  | .ind, [u] =>
    some {
      arity := 5
      tele := #t[
        .sort u,
        Quot.relType (.var ⟨0, by omega⟩),
        Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
        Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
      ]
      body := .quotInd η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)
      ret := .app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩)
    }
  | _, _ => none

private theorem quotHeadSpec_wf_ind {qr : QuotRule} {η : Head ζ (.quot qr)} (u : Level ℓ)
    (hT1 : E[(#t[.sort u, Quot.relType (.var ⟨0, by omega⟩)] : Ctx ζ ℓ 0 2)] ⊢ ok) :
    let Γ₁ : Ctx ζ ℓ 0 2 := #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
    let Γ₂ : Ctx ζ ℓ 0 3 := Γ₁.snoc (Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
    let Γ₃ : Ctx ζ ℓ 0 4 := Γ₂.snoc (Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))
    let Γ₄ : Ctx ζ ℓ 0 5 := Γ₃.snoc (.quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
    E[Γ₄] ⊢ ok ∧
    E[Γ₄] ⊢ .quotInd η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
      (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩) : .app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩) := by
  let Γ₁ : Ctx ζ ℓ 0 2 := #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
  let Γ₂ : Ctx ζ ℓ 0 3 := Γ₁.snoc (Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
  let Γ₃ : Ctx ζ ℓ 0 4 := Γ₂.snoc (Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))
  let Γ₄ : Ctx ζ ℓ 0 5 := Γ₃.snoc (.quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
  have hα1 : E[Γ₁] ⊢ .var ⟨0, by omega⟩ : .sort u := by exact hT1.var ⟨0, by omega⟩
  have hr1 : E[Γ₁] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by exact hT1.var ⟨1, by omega⟩
  have hT2 : E[Γ₂] ⊢ ok := hT1.snoc (Quot.motiveType_isType (η := η) hα1 hr1)
  have hα2 : E[Γ₂] ⊢ .var ⟨0, by omega⟩ : .sort u := by exact hT2.var ⟨0, by omega⟩
  have hr2 : E[Γ₂] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by exact hT2.var ⟨1, by omega⟩
  have hβ2 : E[Γ₂] ⊢ .var ⟨2, by omega⟩ : Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) := by
    exact hT2.var ⟨2, by omega⟩
  have hT3 : E[Γ₃] ⊢ ok := hT2.snoc (Quot.minorType_isType hα2 hr2 hβ2)
  have hα3 : E[Γ₃] ⊢ .var ⟨0, by omega⟩ : .sort u := by exact hT3.var ⟨0, by omega⟩
  have hr3 : E[Γ₃] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by exact hT3.var ⟨1, by omega⟩
  have hT4 : E[Γ₄] ⊢ ok := hT3.snoc ⟨qr.level u, Defeq.quotDF hα3 hr3⟩
  have hα4 : E[Γ₄] ⊢ .var ⟨0, by omega⟩ : .sort u := by exact hT4.var ⟨0, by omega⟩
  have hr4 : E[Γ₄] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by exact hT4.var ⟨1, by omega⟩
  have hβ4 : E[Γ₄] ⊢ .var ⟨2, by omega⟩ : Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) := by
    exact hT4.var ⟨2, by omega⟩
  have hf4 : E[Γ₄] ⊢ .var ⟨3, by omega⟩ : Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) := by
    exact hT4.var ⟨3, by omega⟩
  have ha4 : E[Γ₄] ⊢ .var ⟨4, by omega⟩ : .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) := by
    exact hT4.var ⟨4, by omega⟩
  have hres4 : E[Γ₄] ⊢ .app (.var ⟨2, by omega⟩) (.var ⟨4, by omega⟩) : .prop :=
    Defeq.appDF (t' := .prop) (Defeq.quotDF hα4 hr4) .sortDF hβ4 ha4 .sortDF
  exact ⟨hT4, Defeq.quotIndDF hα4 hr4 hβ4 hf4 ha4 hres4⟩

theorem quotHeadSpec_wf {qr : QuotRule} {η : Head ζ (.quot qr)} {kind : KQuotKind} {ls : List (Level ℓ)}
    {H : HeadSpec ζ ℓ} (hE : EnvWF E) (hH : quotHeadSpec E η kind ls = some H) :
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret := by
  have h0 (u : Level ℓ) : E[(#t[.sort u] : Ctx ζ ℓ 0 1)] ⊢ ok :=
    (Tele.Forall.nil : E[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
  have hvar0 (u : Level ℓ) : E[(#t[.sort u] : Ctx ζ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort u := by
    exact (h0 u).var ⟨0, by omega⟩
  have h1 (u : Level ℓ) : E[(#t[.sort u, Quot.relType (.var ⟨0, by omega⟩)] : Ctx ζ ℓ 0 2)] ⊢ ok :=
    (h0 u).snoc ⟨_, Quot.relType_congr (hvar0 u)⟩
  cases kind with
  | type =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
        have hT := h1 u
        refine ⟨hT, Defeq.quotDF
          (by exact hT.var ⟨0, by omega⟩)
          (by exact hT.var ⟨1, by omega⟩)⟩
  | mk =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
        have hT1 := h1 u
        have hT2 : E[(#t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩] : Ctx ζ ℓ 0 3)] ⊢ ok :=
          hT1.snoc ⟨u, by exact hT1.var ⟨0, by omega⟩⟩
        refine ⟨hT2, Defeq.quotMkDF
          (by exact hT2.var ⟨0, by omega⟩)
          (by exact hT2.var ⟨1, by omega⟩)
          (by exact hT2.var ⟨2, by omega⟩)⟩
  | lift =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
          let Γ₁ : Ctx ζ ℓ 0 2 := #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
          let Γ₂ : Ctx ζ ℓ 0 3 := Γ₁.snoc (.sort v)
          let Γ₃ : Ctx ζ ℓ 0 4 := Γ₂.snoc (.forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
          let Γ₄ : Ctx ζ ℓ 0 5 := Γ₃.snoc (Quot.compatType (E.get η).eqHead v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
            (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩))
          let Γ₅ : Ctx ζ ℓ 0 6 := Γ₄.snoc (.quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
          have hT1 : E[Γ₁] ⊢ ok := h1 u
          have hT2 : E[Γ₂] ⊢ ok := hT1.snoc ⟨_, .sortDF⟩
          have hα2 : E[Γ₂] ⊢ .var ⟨0, by omega⟩ : .sort u := by
            exact hT2.var ⟨0, by omega⟩
          have hβ2 : E[Γ₂] ⊢ .var ⟨2, by omega⟩ : .sort v := by
            exact hT2.var ⟨2, by omega⟩
          have hT3 : E[Γ₃] ⊢ ok := hT2.snoc
            ⟨_, .forallEDF hα2 (by exact hβ2.wk _)
              (by exact hβ2.wk _)⟩
          have hα3 : E[Γ₃] ⊢ .var ⟨0, by omega⟩ : .sort u := by
            exact hT3.var ⟨0, by omega⟩
          have hr3 : E[Γ₃] ⊢ .var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
            exact hT3.var ⟨1, by omega⟩
          have hβ3 : E[Γ₃] ⊢ .var ⟨2, by omega⟩ : .sort v := by
            exact hT3.var ⟨2, by omega⟩
          have hf3 : E[Γ₃] ⊢ Expr.var ⟨3, by omega⟩ : .forallE (.var ⟨0, by omega⟩) (Expr.var ⟨2, by omega⟩).wk := by
            exact hT3.var ⟨3, by omega⟩
          have hT4 : E[Γ₄] ⊢ ok := hT3.snoc (Quot.compatType_isType (hE.eqBlock η) hα3 hr3 hβ3 hf3)
          have hα4 : E[Γ₄] ⊢ Expr.var ⟨0, by omega⟩ : .sort u := by
            exact hT4.var ⟨0, by omega⟩
          have hr4 : E[Γ₄] ⊢ Expr.var ⟨1, by omega⟩ : Quot.relType (.var ⟨0, by omega⟩) := by
            exact hT4.var ⟨1, by omega⟩
          have hT5 : E[Γ₅] ⊢ ok := hT4.snoc ⟨qr.level u, Defeq.quotDF hα4 hr4⟩
          have hvecEq : (fun a : Fin 2 => Expr.rename ((Ren.wkFrom 5).comp (Ren.wkFrom 4))
              (![(Expr.var 2 : Expr ζ ℓ 7), (Expr.var 3).app (.var 4)] a)) =
              ![(Expr.var 2 : Expr ζ ℓ 9), (Expr.var 3).app (.var 6)] := by
            funext a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          refine ⟨hT5, Defeq.quotLiftDF
            (by exact hT5.var ⟨0, by omega⟩)
            (by exact hT5.var ⟨1, by omega⟩)
            (by exact hT5.var ⟨2, by omega⟩)
            (by exact hT5.var ⟨3, by omega⟩)
            (by have hv := hT5.var ⟨4, by omega⟩; dsimp only [Γ₅, Γ₄, Γ₃, Γ₂, Γ₁, Ctx.get, Quot.compatType, Quot.eqApp, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] at hv ⊢; simpa [Fin.fun_vecEmpty, Fin.const_fin_one, hvecEq] using hv)
            (by exact hT5.var ⟨5, by omega⟩)⟩
  | ind =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH; subst hH
        exact quotHeadSpec_wf_ind u (h1 u)

/-- Canonical-order constructor head specification (`Perm.id`). -/
def canonCtorHeadSpec {ι : IndSig} (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) : HeadSpec ζ ℓ :=
  ctorHeadSpec E η s c ls (Perm.id _)
    ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))

theorem canonCtorHeadSpec_wfR {K : HeadRuleSet ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    (hB : InductiveWF E η K) (hcK : K.allow η .ctorDF) :
    let H := canonCtorHeadSpec E η s c ls
    E[H.tele] ⊢[K] ok ∧ E[H.tele] ⊢[K] H.body : H.ret := by
  have hpsTele : TeleWFR E K (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓp : E[(E.get η).block.params{ls}] ⊢[K] ok := by simpa using hpsTele.appendCtxWF .nil
  have hvarp (q : Fin ι.nparams) : E[(E.get η).block.params{ls}] ⊢[K] .var q :
      (E.get η).block.paramType ls .var q := by simpa using hΓp.var q
  have hfields' : E[(E.get η).block.params{ls} ++
      ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))] ⊢[K] ok :=
    ((hB.fieldTele s c hΓp hvarp).castEnd (Nat.add_assoc ..)).appendCtxWF hΓp
  exact ctorHeadSpec_wfR hB hcK hfields' (Perm.teleMatch_id _)

theorem canonCtorHeadSpec_wf {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    (hE : EnvWF E) :
    let H := canonCtorHeadSpec E η s c ls
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  canonCtorHeadSpec_wfR (hE.inductiveWF η) trivial

end Heads

/-! ### Telescope-lambda inversion and `KHead.Denotes` -/

theorem Ctx.lam_inv {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ : Ctx ζ ℓ n (n + k)) (body : Expr ζ ℓ (n + k)) {T : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ Δ.lam body : T) :
    ∃ (B : Expr ζ ℓ (n + k)), E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ body : B := by
  induction Δ using Tele.addInduction with
  | nil => exact ⟨T, hΓ, h⟩
  | snoc k₀ Δ₀ t ih =>
    obtain ⟨B₀, hΓ₀, hlam⟩ := ih (.lam t body) h
    obtain ⟨B, hbody, hchain⟩ := hlam.lam_inv hΓ₀
    obtain ⟨_, hpi⟩ := hchain.right
    obtain ⟨ht, _⟩ := hpi.forallE_inv
    exact ⟨B, hΓ₀.snoc ht, hbody⟩

private theorem lam_wkClosed_inv_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ : Ctx ζ ℓ 0 (0 + k)) (body : Expr ζ ℓ (0 + k)) {T : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ (Δ.lam body).wkClosed : T) :
    ∃ (B : Expr ζ ℓ (n + k)),
      E[Γ ++ Ctx.substN (Fin.elim0 : Subst ζ ℓ 0 n) k Δ] ⊢
        body.subst (Subst.liftN (Fin.elim0 : Subst ζ ℓ 0 n) k) : B := by
  have hwk : (Δ.lam body).wkClosed (n := n) =
      (Ctx.substN (Fin.elim0 : Subst ζ ℓ 0 n) k Δ).lam
        (body.subst (Subst.liftN (Fin.elim0 : Subst ζ ℓ 0 n) k)) := by
    rw [← Expr.subst_closed (σ := (Fin.elim0 : Subst ζ ℓ 0 n)), Ctx.lam_subst]
  rw [hwk] at h
  obtain ⟨B, _, hbody⟩ := Ctx.lam_inv _ _ hΓ h
  exact ⟨B, hbody⟩

theorem Ctx.lam_wkClosed_inv {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ : Ctx ζ ℓ 0 k) (body : Expr ζ ℓ k) {T : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ (Δ.lam body).wkClosed : T) :
    ∃ (Δ' : Ctx ζ ℓ n (n + k)) (σ : Subst ζ ℓ k (n + k)) (B : Expr ζ ℓ (n + k)),
      E[Γ ++ Δ'] ⊢ body.subst σ : B := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Ctx ζ ℓ 0 m) (body : Expr ζ ℓ m)
      (h : E[Γ] ⊢ (Δ.lam body).wkClosed : T),
      ∃ (Δ' : Ctx ζ ℓ n (n + k)) (σ : Subst ζ ℓ m (n + k)) (B : Expr ζ ℓ (n + k)),
        E[Γ ++ Δ'] ⊢ body.subst σ : B := by
    rintro _ rfl Δ body h
    obtain ⟨B, hbody⟩ := lam_wkClosed_inv_aux Δ body hΓ h
    exact ⟨Ctx.substN Fin.elim0 k Δ, Subst.liftN Fin.elim0 k, B, hbody⟩
  exact hgen k (Nat.zero_add k).symm Δ body h

private theorem sum_finVal_inj {a b : Nat} {s₁ s₂ : Fin a ⊕ Fin b}
    (h : Sum.map Fin.val Fin.val s₁ = Sum.map Fin.val Fin.val s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [Fin.ext_iff] at h ⊢ <;> exact h

/-- Denotation of a pure `KHead` into its canonical `HeadSpec ζ ℓ`.
Intentionally omits `RecAllowed` on `.recr` so `eval` can produce `VHead.head` without a typing
premise; `KHead.Denotes.wf_of_typed` extracts `RecAllowed` from any typing of `H.term.wkClosed`. -/
inductive KHead.Denotes {ζ : Sigs} (E : Env ζ) (ℓ : Nat) : KHead → HeadSpec ζ ℓ → Prop where
  | ind {pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} (hs : s < ι.nsorts) :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      KHead.Denotes E ℓ (.ind pos s fls) (indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls j⟧)
  | ctor {pos s c : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
      (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩) :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      KHead.Denotes E ℓ (.ctor pos s c fls) (canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧)
  | recr {pos : Nat} {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : ι.SortIdx} {fls : Array FLevel} {fl : FLevel}
      {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      sNat = Sum.map Fin.val Fin.val s →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      FLevel.Denotes fl rl →
      KHead.Denotes E ℓ (.recr pos sNat fls fl) (recrHeadSpec E η s (fun j => ⟦rls j⟧) ⟦rl⟧)
  | quot {pos : Nat} {qr : QuotRule} {η : Head ζ (.quot qr)} {kind : KQuotKind}
      {fls : Array FLevel} {rls : List (RawLevel ℓ)} {H : HeadSpec ζ ℓ} :
      ζ.lookup pos = some ⟨.quot qr, η⟩ →
      (hls : fls.size = rls.length) →
      (∀ (j : Nat) (hj : j < rls.length), FLevel.Denotes (fls[j]'(hls.symm ▸ hj)) (rls[j]'hj)) →
      quotHeadSpec E η kind (rls.map Quotient.mk') = some H →
      KHead.Denotes E ℓ (.quot pos kind fls) H

theorem KHead.Denotes.unique {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {h : KHead}
    {H₁ H₂ : HeadSpec ζ ℓ} (h₁ : KHead.Denotes E ℓ h H₁) (h₂ : KHead.Denotes E ℓ h H₂) :
    H₁ = H₂ := by
  cases h₁ with
  | @ind _ _ ι _ _ rls₁ hs₁ hlu₁ hls₁ hdls₁ =>
    cases h₂ with | @ind _ _ _ _ _ rls₂ hs₂ hlu₂ hls₂ hdls₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq : rls₁ = rls₂ := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst hleq; rfl
  | @ctor _ _ _ ι _ _ rls₁ hs₁ hc₁ hlu₁ hls₁ hdls₁ =>
    cases h₂ with | @ctor _ _ _ _ _ _ rls₂ hs₂ hc₂ hlu₂ hls₂ hdls₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq : rls₁ = rls₂ := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst hleq; rfl
  | @recr _ _ ι _ _ _ _ rls₁ rl₁ hlu₁ hs₁ hls₁ hdls₁ hdl₁ =>
    cases h₂ with | @recr _ _ _ _ _ _ _ rls₂ rl₂ hlu₂ hs₂ hls₂ hdls₂ hdl₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    obtain rfl := sum_finVal_inj (hs₁.symm.trans hs₂)
    have hleq : rls₁ = rls₂ := funext fun j => (hdls₁ j).unique (hdls₂ j)
    have hle : rl₁ = rl₂ := hdl₁.unique hdl₂
    subst hleq hle; rfl
  | @quot _ _ η₁ _ _ rls₁ _ hlu₁ hls₁ hdls₁ hH₁ =>
    cases h₂ with | @quot _ _ η₂ _ _ rls₂ _ hlu₂ hls₂ hdls₂ hH₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hrls : rls₁ = rls₂ := List.ext_get (hls₁.symm.trans hls₂) fun j h₁' h₂' =>
      (hdls₁ j h₁').unique (hdls₂ j h₂')
    subst hrls
    exact Option.some.inj (hH₁.symm.trans hH₂)

/-- Every well-typed head term `H.term.wkClosed` comes from a well-formed `HeadSpec`
(for `.recr`, extracts `RecAllowed` via `Ctx.lam_wkClosed_inv` + `Defeq.recr_inv`). -/
theorem KHead.Denotes.wf_of_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {h : KHead} {H : HeadSpec ζ ℓ} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hd : KHead.Denotes E ℓ h H) (ht : E[Γ] ⊢ H.term.wkClosed : T) :
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret := by
  cases hd with
  | ind => exact indHeadSpec_wf hE
  | ctor => exact canonCtorHeadSpec_wf hE
  | quot _ _ _ hH => exact quotHeadSpec_wf hE hH
  | @recr _ _ ι η s _ _ rls rl _ _ _ _ _ =>
    obtain ⟨Δ', σ, B, hbody⟩ := Ctx.lam_wkClosed_inv _ _ hΓ ht
    dsimp only [recrHeadSpec, Expr.subst] at hbody
    have ⟨_, _, _, _, _, hallow, _, _, _, _, _, _, _⟩ := Defeq.recr_inv hbody
    exact recrHeadSpec_wf hE hallow

theorem KHead.Denotes.term_hasType_of_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {h : KHead} {H : HeadSpec ζ ℓ} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hd : KHead.Denotes E ℓ h H) (ht : E[Γ] ⊢ H.term.wkClosed : T) :
    E[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  obtain ⟨hTele, hBody⟩ := hd.wf_of_typed hE hΓ ht
  exact H.term_hasType hTele hBody

theorem KHead.levelEq_sound {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {lvlEq : FLevel → FLevel → Bool}
    (hlvl : ∀ {l₁ l₂ : FLevel} {r₁ r₂ : RawLevel ℓ},
      lvlEq l₁ l₂ = true → FLevel.Denotes l₁ r₁ → FLevel.Denotes l₂ r₂ →
      (⟦r₁⟧ : Level ℓ) = ⟦r₂⟧)
    {h₁ h₂ : KHead} {H₁ H₂ : HeadSpec ζ ℓ}
    (heq : h₁.levelEq lvlEq h₂ = true)
    (hd₁ : KHead.Denotes E ℓ h₁ H₁) (hd₂ : KHead.Denotes E ℓ h₂ H₂) :
    H₁ = H₂ := by
  cases hd₁ with
  | @ind _ _ ι _ fls₁ rls₁ hs₁ hlu₁ hls₁ hdls₁ =>
    cases hd₂ with
    | @ind _ _ _ _ fls₂ rls₂ hs₂ hlu₂ hls₂ hdls₂ =>
      simp only [KHead.levelEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at heq
      obtain ⟨⟨⟨rfl, rfl⟩, _⟩, hall⟩ := heq
      cases Option.some.inj (hlu₁.symm.trans hlu₂)
      have hleq : (fun j : Fin ι.nlevels => (⟦rls₁ j⟧ : Level ℓ)) = fun j => ⟦rls₂ j⟧ := funext fun j => by
        have hj := hall j.val (by omega)
        simp only [Array.getElem?_eq_getElem (show j.val < fls₁.size by omega),
          Array.getElem?_eq_getElem (show j.val < fls₂.size by omega), Option.getD_some] at hj
        exact hlvl hj (hdls₁ j) (hdls₂ j)
      rw [hleq]
    | ctor | recr | quot => simp [KHead.levelEq] at heq
  | @ctor _ _ _ ι _ fls₁ rls₁ hs₁ hc₁ hlu₁ hls₁ hdls₁ =>
    cases hd₂ with
    | @ctor _ _ _ _ _ fls₂ rls₂ hs₂ hc₂ hlu₂ hls₂ hdls₂ =>
      simp only [KHead.levelEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at heq
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hall⟩ := heq
      cases Option.some.inj (hlu₁.symm.trans hlu₂)
      have hleq : (fun j : Fin ι.nlevels => (⟦rls₁ j⟧ : Level ℓ)) = fun j => ⟦rls₂ j⟧ := funext fun j => by
        have hj := hall j.val (by omega)
        simp only [Array.getElem?_eq_getElem (show j.val < fls₁.size by omega),
          Array.getElem?_eq_getElem (show j.val < fls₂.size by omega), Option.getD_some] at hj
        exact hlvl hj (hdls₁ j) (hdls₂ j)
      rw [hleq]
    | ind | recr | quot => simp [KHead.levelEq] at heq
  | @recr _ _ ι _ _ fls₁ _ rls₁ rl₁ hlu₁ hs₁ hls₁ hdls₁ hdl₁ =>
    cases hd₂ with
    | @recr _ _ _ _ _ fls₂ _ rls₂ rl₂ hlu₂ hs₂ hls₂ hdls₂ hdl₂ =>
      simp only [KHead.levelEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at heq
      obtain ⟨⟨⟨⟨rfl, hsEq⟩, hlEq⟩, _⟩, hall⟩ := heq
      cases Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain rfl := sum_finVal_inj (hs₁.symm.trans (hsEq.trans hs₂))
      have hleq : (fun j : Fin ι.nlevels => (⟦rls₁ j⟧ : Level ℓ)) = fun j => ⟦rls₂ j⟧ := funext fun j => by
        have hj := hall j.val (by omega)
        simp only [Array.getElem?_eq_getElem (show j.val < fls₁.size by omega),
          Array.getElem?_eq_getElem (show j.val < fls₂.size by omega), Option.getD_some] at hj
        exact hlvl hj (hdls₁ j) (hdls₂ j)
      have hle : (⟦rl₁⟧ : Level ℓ) = ⟦rl₂⟧ := hlvl hlEq hdl₁ hdl₂
      rw [hleq, hle]
    | ind | ctor | quot => simp [KHead.levelEq] at heq
  | @quot _ _ η₁ kind₁ fls₁ rls₁ _ hlu₁ hls₁ hdls₁ hH₁ =>
    cases hd₂ with
    | @quot _ _ η₂ kind₂ fls₂ rls₂ _ hlu₂ hls₂ hdls₂ hH₂ =>
      simp only [KHead.levelEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at heq
      obtain ⟨⟨⟨rfl, rfl⟩, hsz⟩, hall⟩ := heq
      cases Option.some.inj (hlu₁.symm.trans hlu₂)
      have hmapEq : rls₁.map Quotient.mk' = rls₂.map Quotient.mk' :=
        List.ext_get (by simp; omega) fun j h₁' h₂' => by
          have hj1 : j < rls₁.length := by simpa using h₁'
          have hj2 : j < rls₂.length := by simpa using h₂'
          have hj := hall j (by omega)
          simp only [Array.getElem?_eq_getElem (show j < fls₁.size by omega),
            Array.getElem?_eq_getElem (show j < fls₂.size by omega), Option.getD_some] at hj
          simp only [List.get_eq_getElem, List.getElem_map]
          exact hlvl hj (hdls₁ j hj1) (hdls₂ j hj2)
      rw [hmapEq] at hH₁
      exact Option.some.inj (hH₁.symm.trans hH₂)
    | ind | ctor | recr => simp [KHead.levelEq] at heq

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

private theorem allRecrTele_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.allRecrTele η s ls l).map pre.sigs = E₂.allRecrTele (η.map pre.sigs) s ls l := by
  unfold Env.allRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    Env.primaryCaseBinders Env.auxCaseBinders
  change Tele.snoc (Ctx.map pre.sigs _) _ = Tele.snoc _ _
  dsimp only [Expr.map]; simp only [Ctx.map_append, Ctx.map_instL, Ctx.ofTypes_map,
    Env.allMotiveType_map, Env.allCaseFnType_map, Env.allIndexTele_map,
    Inductive.sortType_map, Expr.map_wkN, Env.get_map pre, Entry.block_map,
    Inductive.map]; dsimp only [Expr.map]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

theorem KHead.Denotes.instL {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    {h : KHead} {H : HeadSpec ζ ℓ₁}
    (hd : KHead.Denotes E ℓ₁ h H) :
    KHead.Denotes E ℓ₂ (h.instLevels fls) (H.instL fun j => ⟦rls j⟧) := by
  have hmk : ∀ rl : RawLevel ℓ₁,
      Level.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (Quotient.mk' rl) = Quotient.mk' (RawLevel.inst rls rl) :=
    fun rl => (Level.mk_inst rls rl).symm
  have hzero : Level.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) Level.zero = Level.zero := rfl
  cases hd with
  | @ind pos s ι η fls₀ rls₀ hs hlu hls₀ hdls₀ =>
    have hfn : (fun p : Fin ι.nlevels =>
        InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (⟦rls₀ p⟧ : Level ℓ₁)) =
        fun j => ⟦(rls₀ j){rls}⟧ := funext fun j => hmk (rls₀ j)
    have hspec : (indHeadSpec E η ⟨s, hs⟩ fun j => ⟦rls₀ j⟧).instL (fun j => ⟦rls j⟧) =
        indHeadSpec E η ⟨s, hs⟩ (fun j => ⟦(rls₀ j){rls}⟧) := by
      unfold HeadSpec.instL indHeadSpec
      simp only [Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Expr.inst_var,
        Level.inst_inst, InstLevel.inst_tuple, hfn]
    rw [hspec]
    exact .ind hs hlu (by simpa using hls₀) fun j => by
      simp only [Array.getElem_map]; exact (hdls₀ j).inst hfls hdfls
  | @ctor pos s c ι η fls₀ rls₀ hs hc hlu hls₀ hdls₀ =>
    have hfn : (fun p : Fin ι.nlevels =>
        InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (⟦rls₀ p⟧ : Level ℓ₁)) =
        fun j => ⟦(rls₀ j){rls}⟧ := funext fun j => hmk (rls₀ j)
    have hspec : (canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls₀ j⟧).instL (fun j => ⟦rls j⟧) =
        canonCtorHeadSpec E η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦(rls₀ j){rls}⟧) := by
      unfold HeadSpec.instL canonCtorHeadSpec ctorHeadSpec
      simp only [Ctx.instL_append, Ctx.instL_instL, Expr.inst_ctor, Expr.inst_ind, Expr.inst_var,
        Ctor.targetIndex_instL, InstLevel.inst_tuple, hfn]
      congr 1
      congr 1
      change Tele.map _ (Tele.castEnd _ _) = Tele.castEnd _ _
      rw [Tele.map_castEnd]
      congr 1
      change InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂))
        (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E.get η).block η
          (fun j => ⟦rls₀ j⟧) .var) = _
      rw [Ctor.fieldTele_instL]
      simp only [InstLevel.inst_tuple, Expr.inst_var, hfn]
    rw [hspec]
    exact .ctor hs hc hlu (by simpa using hls₀) fun j => by
      simp only [Array.getElem_map]; exact (hdls₀ j).inst hfls hdfls
  | @recr pos sNat ι η s fls₀ fl₀ rls₀ rl₀ hlu hs hls₀ hdls₀ hdl₀ =>
    have hfn : (fun p : Fin ι.nlevels =>
        InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (⟦rls₀ p⟧ : Level ℓ₁)) =
        fun j => ⟦(rls₀ j){rls}⟧ := funext fun j => hmk (rls₀ j)
    have hrl : InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (⟦rl₀⟧ : Level ℓ₁) = ⟦rl₀{rls}⟧ :=
      hmk rl₀
    have hmot : InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ₂))
        (fun t : ι.SortIdx => (Expr.var (IndSig.RecrBinder.motive t).resolve : Expr ζ ℓ₁ (ι.recrEnd s))) =
        fun t => Expr.var (IndSig.RecrBinder.motive t).resolve := rfl
    have hspec : (recrHeadSpec E η s (fun j => ⟦rls₀ j⟧) ⟦rl₀⟧).instL (fun j => ⟦rls j⟧) =
        recrHeadSpec E η s (fun j => ⟦(rls₀ j){rls}⟧) ⟦rl₀{rls}⟧ := by
      unfold HeadSpec.instL recrHeadSpec
      rw [allRecrTele_instL]
      simp only [IndSig.recrBody, Inductive.motiveResult_instL, Expr.inst_recr, Expr.inst_var,
        InstLevel.inst_tuple, hfn, hrl, hmot]
    rw [hspec]
    exact .recr hlu hs (by simpa using hls₀)
      (fun j => by simp only [Array.getElem_map]; exact (hdls₀ j).inst hfls hdfls)
      (hdl₀.inst hfls hdfls)
  | @quot pos qr η kind fls₀ rls₀ H hlu hls₀ hdls₀ hH =>
    refine .quot (rls := rls₀.map (·{rls})) hlu (by simp [hls₀]) (fun j hj => by
      simp only [Array.getElem_map, List.getElem_map]
      exact (hdls₀ j (by simpa using hj)).inst hfls hdfls) ?_
    cases kind with
    | type =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.instL, InstLevel.inst, Ctx.instL, Tele.map, Quot.relType, Expr.instL, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop]
          have hq : Level.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (qr.level (Quotient.mk' u)) =
              qr.level (Quotient.mk' (RawLevel.inst rls u)) :=
            (qr.inst_level _ _).trans (congrArg qr.level (hmk u))
          simp only [hzero, hmk, hq]
    | mk =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.instL, InstLevel.inst, Ctx.instL, Tele.map, Quot.relType, Expr.instL, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop]; simp only [hzero, hmk]
    | lift =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | nil => cases hH
        | cons v rest2 =>
          cases rest2 with
          | cons _ _ => cases hH
          | nil =>
            simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
            subst hH
            have hv : (fun i : Fin 1 => Level.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) (![Quotient.mk' v] i)) =
                ![Quotient.mk' (RawLevel.inst rls v)] := by
              funext i; match i with | ⟨0, _⟩ => exact hmk v
            dsimp only [HeadSpec.instL, InstLevel.inst, Ctx.instL, Tele.map, Quot.relType, Quot.compatType, Quot.eqApp, Expr.appList, List.foldl, Expr.instL, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop]; simp only [hzero, hmk, hv, Fin.fun_vecCons, Fin.fun_vecEmpty]; dsimp only [Expr.instL]
    | ind =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.instL, InstLevel.inst, Ctx.instL, Tele.map, Quot.relType, Quot.motiveType, Quot.minorType, Quot.minorQuotMk, Expr.instL, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop]; simp only [hzero, hmk]

theorem KHead.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ : Nat} {h : KHead} {H : HeadSpec ζ₁ ℓ}
    (hd : KHead.Denotes E₁ ℓ h H) :
    KHead.Denotes E₂ ℓ h (H.map pre.sigs) := by
  cases hd with
  | @ind pos s ι η fls₀ rls₀ hs hlu hls₀ hdls₀ =>
    have hspec : (indHeadSpec E₁ η ⟨s, hs⟩ fun j => ⟦rls₀ j⟧).map pre.sigs =
        indHeadSpec E₂ (η.map pre.sigs) ⟨s, hs⟩ (fun j => ⟦rls₀ j⟧) := by
      unfold HeadSpec.map indHeadSpec Inductive.argTele
      dsimp only [Expr.map]; simp only [Ctx.map_instL, Ctx.map_append, Env.get_map pre, Entry.block_map, Inductive.map]
    rw [hspec]
    exact .ind hs (Env.lookup_map pre hlu) hls₀ hdls₀
  | @ctor pos s c ι η fls₀ rls₀ hs hc hlu hls₀ hdls₀ =>
    have hspec : (canonCtorHeadSpec E₁ η ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls₀ j⟧).map pre.sigs =
        canonCtorHeadSpec E₂ (η.map pre.sigs) ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls₀ j⟧) := by
      unfold HeadSpec.map canonCtorHeadSpec ctorHeadSpec
      dsimp only [Expr.map]; simp only [Ctx.map_append, Ctx.map_instL, Ctor.targetIndex_map, Env.get_map pre, Entry.block_map, Inductive.map]
      congr 1
      congr 1
      change Tele.map _ (Tele.castEnd _ _) = Tele.castEnd _ _
      rw [Tele.map_castEnd]
      congr 1
      change (((E₁.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).fieldTele (E₁.get η).block η
        (fun j => ⟦rls₀ j⟧) .var).map pre.sigs = _
      rw [Ctor.fieldTele_map]
      simp only [Inductive.map, Ctor.map]
      rfl
    rw [hspec]
    exact .ctor hs hc (Env.lookup_map pre hlu) hls₀ hdls₀
  | @recr pos sNat ι η s fls₀ fl₀ rls₀ rl₀ hlu hs hls₀ hdls₀ hdl₀ =>
    have hspec : (recrHeadSpec E₁ η s (fun j => ⟦rls₀ j⟧) ⟦rl₀⟧).map pre.sigs =
        recrHeadSpec E₂ (η.map pre.sigs) s (fun j => ⟦rls₀ j⟧) ⟦rl₀⟧ := by
      unfold HeadSpec.map recrHeadSpec
      rw [allRecrTele_map pre]
      dsimp only [IndSig.recrBody, Expr.map]; simp only [Inductive.motiveResult_map]; dsimp only [Expr.map]
    rw [hspec]
    exact .recr (Env.lookup_map pre hlu) hs hls₀ hdls₀ hdl₀
  | @quot pos _ η kind fls₀ rls₀ H hlu hls₀ hdls₀ hH =>
    refine .quot (Env.lookup_map pre hlu) hls₀ hdls₀ ?_
    cases kind with
    | type =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]
    | mk =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]
    | lift =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | nil => cases hH
        | cons v rest2 =>
          cases rest2 with
          | cons _ _ => cases hH
          | nil =>
            simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
            subst hH
            have heqHead : (E₂.get (η.map pre.sigs)).eqHead = (E₁.get η).eqHead.map pre.sigs := by
              rw [Env.get_map pre]; cases E₁.get η; rfl
            have hempty : (fun i : Fin 0 => Expr.map pre.sigs (![] i : Expr ζ₁ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))) =
                (![] : Fin 0 → Expr ζ₂ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) :=
              funext fun i => i.elim0
            dsimp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Quot.compatType, Quot.eqApp, Expr.appList, List.foldl, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop]; simp only [heqHead, Fin.fun_vecCons, hempty]; dsimp only [Expr.map]
    | ind =>
      cases rls₀ with
      | nil => cases hH
      | cons u rest =>
        cases rest with
        | cons _ _ => cases hH
        | nil =>
          simp only [List.map, quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          dsimp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Quot.motiveType, Quot.minorType, Quot.minorQuotMk, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]

end Metalean.Checker.Value

namespace Metalean

theorem Expr.wkClosed_eq_rename {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ 0) :
    e.wkClosed (n := n) = e.rename Fin.elim0 := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
    rw [Expr.wkClosed, h, Expr.rename_id]
  | succ n ih =>
    simp only [Expr.wkClosed, Expr.wk, Expr.wkFrom, ih, Expr.rename_rename]
    congr 1; funext v; exact v.elim0

theorem Expr.wkClosed_rename {ζ : Sigs} {ℓ n m : Nat} (ρ : Ren n m) (e : Expr ζ ℓ 0) :
    (e.wkClosed (n := n)).rename ρ = e.wkClosed (n := m) := by
  simp only [Expr.wkClosed_eq_rename, Expr.rename_rename]
  congr 1; funext v; exact v.elim0

theorem Expr.wkClosed_instL {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat} (ls : Param ℓ₁ → Level ℓ₂) (e : Expr ζ ℓ₁ 0) :
    (e.wkClosed (n := n)){ls} = (e{ls}).wkClosed (n := n) := by
  simp only [Expr.wkClosed_eq_rename, Expr.instL_rename]

theorem Expr.wkClosed_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ 0) :
    (e.wkClosed (n := n)).map pre = (e.map pre).wkClosed (n := n) := by
  simp only [Expr.wkClosed_eq_rename, Expr.map_rename]

end Metalean
