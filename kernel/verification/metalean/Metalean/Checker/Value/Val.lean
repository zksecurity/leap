/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Syntax
public import Metalean.Checker.Value.SubstCongr
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Metatheory.Unique
import Metalean.Metatheory.Injectivity

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Pure value domain (`VEnv`, `VHead`, `Val`) -/

mutual

/-- Pure evaluation environment: universe instantiation + cons-list of bound values (`head` = `bvar 0`),
with O(1) incremental `cachedHash` and O(1) `push`. -/
inductive VEnv where
  | empty (levels : Array FLevel)
  | cons (levels : Array FLevel) (v : Val) (rest : VEnv)
with
  @[computed_field] cachedHash : VEnv → UInt64
    | .empty ls => mixHash 21 (Hashable.hash ls)
    | .cons ls v rest => mixHash 22 (mixHash (Hashable.hash ls) (mixHash v.cachedHash rest.cachedHash))

/-- Pure neutral head in the value domain.
Named heads (`ind`, `ctor`, `recr`, `quot`/`quotMk`/`quotLift`/`quotInd`) at any arity
are unified under `.head (h : KHead)`, with arguments carried in the enclosing `Val.neutral` spine. -/
inductive VHead where
  /-- Rigid local variable at de Bruijn level `lvl` (its type lives in `VCtx`). -/
  | var (lvl : Nat)
  /-- Constant (axiom, opaque, or definition). -/
  | const (pos : Nat) (ls : Array FLevel)
  /-- Unified named head (inductive, constructor, recursor, quotient) at arbitrary arity. -/
  | head (h : KHead)
  /-- Structure projection (`IsStructure.projTerm`). -/
  | structProj (pos s f : Nat) (ls : Array FLevel) (ps : Array Val) (maj : Val)
  /-- Natural number literal. -/
  | natLit (natPos num : Nat)
  /-- String literal. -/
  | strLit (pos : KStrPos) (str : String)
  /-- Generalized derived projection (`canonicalProjTerm`). -/
  | proj (punitPos pos s : Nat) (fieldIdx : Sum Nat Nat) (maj : Val)
with
  @[computed_field] cachedHash : VHead → UInt64
    | .var l => mixHash 31 (Hashable.hash l)
    | .const p ls => mixHash 32 (mixHash (Hashable.hash p) (Hashable.hash ls))
    | .head h => mixHash 33 (Hashable.hash h)
    | .structProj p s f ls ps maj =>
      let h := mixHash 36 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s)
        (mixHash (Hashable.hash f) (Hashable.hash ls))))
      let h := ps.foldl (fun acc x => mixHash acc x.cachedHash) h
      mixHash h maj.cachedHash
    | .natLit np n => mixHash 46 (mixHash (Hashable.hash np) (Hashable.hash n))
    | .strLit sp s => mixHash 47 (mixHash (Hashable.hash sp) (Hashable.hash s))
    | .proj pu p s fi m =>
      mixHash 48 (mixHash (Hashable.hash pu) (mixHash (Hashable.hash p)
        (mixHash (Hashable.hash s) (mixHash (hashSumNat fi) m.cachedHash))))

/-- Pure runtime value of the value-based Lean kernel (zero `Prop` fields). -/
inductive Val where
  | sort (l : FLevel)
  | lam (dom : KExpr) (ρ : VEnv) (body : KExpr)
  | pi (dom : KExpr) (ρ : VEnv) (body : KExpr)
  | lamType (dom : Val) (ρ : VEnv) (body : KExpr)
  | neutral (head : VHead) (spine : List Val)
with
  @[computed_field] cachedHash : Val → UInt64
    | .sort l => mixHash 41 (Hashable.hash l)
    | .lam d ρ b => mixHash 42 (mixHash d.cachedHash (mixHash ρ.cachedHash b.cachedHash))
    | .pi d ρ b => mixHash 43 (mixHash d.cachedHash (mixHash ρ.cachedHash b.cachedHash))
    | .lamType d ρ b => mixHash 44 (mixHash d.cachedHash (mixHash ρ.cachedHash b.cachedHash))
    | .neutral h sp =>
      sp.foldl (fun acc x => mixHash acc x.cachedHash) (mixHash 45 h.cachedHash)

end

instance : Inhabited Val := ⟨.sort .zero⟩
instance : Inhabited VEnv := ⟨.empty #[]⟩

def VEnv.levels : VEnv → Array FLevel
  | .empty ls => ls
  | .cons ls _ _ => ls

def VEnv.values : VEnv → List Val
  | .empty _ => []
  | .cons _ v rest => v :: rest.values

def VEnv.push (ρ : VEnv) (v : Val) : VEnv := .cons ρ.levels v ρ

def VEnv.mk (ls : Array FLevel) : List Val → VEnv
  | [] => .empty ls
  | v :: vs => .cons ls v (VEnv.mk ls vs)

def VEnv.get? : VEnv → Nat → Option Val
  | .empty _, _ => none
  | .cons _ v _, 0 => some v
  | .cons _ _ rest, i + 1 => rest.get? i

@[simp] theorem VEnv.levels_empty (ls : Array FLevel) : (VEnv.empty ls).levels = ls := rfl
@[simp] theorem VEnv.levels_push (ρ : VEnv) (v : Val) : (ρ.push v).levels = ρ.levels := rfl
@[simp] theorem VEnv.values_empty (ls : Array FLevel) : (VEnv.empty ls).values = [] := rfl
@[simp] theorem VEnv.values_push (ρ : VEnv) (v : Val) : (ρ.push v).values = v :: ρ.values := rfl

@[simp] theorem VEnv.levels_mk (ls : Array FLevel) (vs : List Val) : (VEnv.mk ls vs).levels = ls := by
  cases vs <;> rfl

@[simp] theorem VEnv.values_mk (ls : Array FLevel) (vs : List Val) : (VEnv.mk ls vs).values = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [VEnv.mk, VEnv.values, ih]

theorem VEnv.get?_eq : ∀ (ρ : VEnv) (i : Nat), ρ.get? i = ρ.values[i]?
  | .empty _, _ => by simp [VEnv.get?, VEnv.values]
  | .cons _ _ _, 0 => by simp [VEnv.get?, VEnv.values]
  | .cons _ _ rest, i + 1 => by simp [VEnv.get?, VEnv.values, VEnv.get?_eq rest i]

theorem VEnv.sizeOf_mem_values : ∀ {ρ : VEnv} {v : Val}, v ∈ ρ.values → sizeOf v < sizeOf ρ
  | .empty _, _, h => nomatch h
  | .cons _ w rest, v, h => by
    simp only [VEnv.values, List.mem_cons] at h
    rcases h with rfl | hmem
    · simp_wf; omega
    · have := VEnv.sizeOf_mem_values hmem
      simp_wf; omega

-- Structural boolean equality on `Val`, `VHead`, `VEnv` with `cachedHash` fast-reject,
-- split from its reflexivity and soundness proofs.
mutual

def VEnv.beq (e₁ e₂ : VEnv) : Bool :=
  e₁.cachedHash == e₂.cachedHash &&
  match e₁ with
  | .empty ls₁ =>
    if h : e₂.ctorIdx = 0 then match e₂, h with | .empty ls₂, _ => ls₁ == ls₂ else false
  | .cons ls₁ v₁ r₁ =>
    if h : e₂.ctorIdx = 1 then
      match e₂, h with
      | .cons ls₂ v₂ r₂, _ => ls₁ == ls₂ && Val.beq v₁ v₂ && VEnv.beq r₁ r₂
    else false
termination_by sizeOf e₁
decreasing_by
  all_goals simp only [VEnv.cons.sizeOf_spec]; omega

def VHead.beq (h₁ h₂ : VHead) : Bool :=
  h₁.cachedHash == h₂.cachedHash &&
  match h₁ with
  | .var l₁ =>
    if h : h₂.ctorIdx = 0 then match h₂, h with | .var l₂, _ => l₁ == l₂ else false
  | .const p₁ ls₁ =>
    if h : h₂.ctorIdx = 1 then match h₂, h with | .const p₂ ls₂, _ => p₁ == p₂ && ls₁ == ls₂ else false
  | .head kh₁ =>
    if h : h₂.ctorIdx = 2 then match h₂, h with | .head kh₂, _ => kh₁ == kh₂ else false
  | .structProj p₁ s₁ f₁ ls₁ ps₁ maj₁ =>
    if h : h₂.ctorIdx = 3 then
      match h₂, h with
      | .structProj p₂ s₂ f₂ ls₂ ps₂ maj₂, _ =>
        p₁ == p₂ && s₁ == s₂ && f₁ == f₂ && ls₁ == ls₂ &&
          Val.beqArr ps₁ ps₂ && Val.beq maj₁ maj₂
    else false
  | .natLit np₁ n₁ =>
    if h : h₂.ctorIdx = 4 then match h₂, h with | .natLit np₂ n₂, _ => np₁ == np₂ && n₁ == n₂ else false
  | .strLit sp₁ s₁ =>
    if h : h₂.ctorIdx = 5 then match h₂, h with | .strLit sp₂ s₂, _ => sp₁ == sp₂ && s₁ == s₂ else false
  | .proj pu₁ p₁ s₁ fi₁ m₁ =>
    if h : h₂.ctorIdx = 6 then
      match h₂, h with
      | .proj pu₂ p₂ s₂ fi₂ m₂, _ =>
        pu₁ == pu₂ && p₁ == p₂ && s₁ == s₂ && fi₁ == fi₂ && Val.beq m₁ m₂
    else false
termination_by sizeOf h₁
decreasing_by
  all_goals simp only [VHead.structProj.sizeOf_spec, VHead.proj.sizeOf_spec]; omega

def Val.beq (v₁ v₂ : Val) : Bool :=
  v₁.cachedHash == v₂.cachedHash &&
  match v₁ with
  | .sort l₁ =>
    if h : v₂.ctorIdx = 0 then match v₂, h with | .sort l₂, _ => l₁ == l₂ else false
  | .lam d₁ ρ₁ b₁ =>
    if h : v₂.ctorIdx = 1 then
      match v₂, h with
      | .lam d₂ ρ₂ b₂, _ => KExpr.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .pi d₁ ρ₁ b₁ =>
    if h : v₂.ctorIdx = 2 then
      match v₂, h with
      | .pi d₂ ρ₂ b₂, _ => KExpr.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .lamType d₁ ρ₁ b₁ =>
    if h : v₂.ctorIdx = 3 then
      match v₂, h with
      | .lamType d₂ ρ₂ b₂, _ => Val.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .neutral h₁ sp₁ =>
    if h : v₂.ctorIdx = 4 then
      match v₂, h with
      | .neutral h₂ sp₂, _ => VHead.beq h₁ h₂ && Val.beqList sp₁ sp₂
    else false
termination_by sizeOf v₁
decreasing_by
  all_goals simp only [Val.lam.sizeOf_spec, Val.pi.sizeOf_spec, Val.lamType.sizeOf_spec,
    Val.neutral.sizeOf_spec]; omega

def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.beq x y && Val.beqList xs ys
  | _, _ => false
termination_by xs _ => sizeOf xs
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]; omega

def Val.beqArr : Array Val → Array Val → Bool
  | ⟨xs⟩, ⟨ys⟩ => Val.beqList xs ys
termination_by xs _ => sizeOf xs
decreasing_by
  simp only [Array.mk.sizeOf_spec]; omega

end

private def VEnv.beqRaw : VEnv → VEnv → Bool
  | .empty ls₁, e₂ =>
    if h : e₂.ctorIdx = 0 then match e₂, h with | .empty ls₂, _ => ls₁ == ls₂ else false
  | .cons ls₁ v₁ r₁, e₂ =>
    if h : e₂.ctorIdx = 1 then
      match e₂, h with
      | .cons ls₂ v₂ r₂, _ => ls₁ == ls₂ && Val.beq v₁ v₂ && VEnv.beq r₁ r₂
    else false

private def VHead.beqRaw : VHead → VHead → Bool
  | .var l₁, h₂ =>
    if h : h₂.ctorIdx = 0 then match h₂, h with | .var l₂, _ => l₁ == l₂ else false
  | .const p₁ ls₁, h₂ =>
    if h : h₂.ctorIdx = 1 then match h₂, h with | .const p₂ ls₂, _ => p₁ == p₂ && ls₁ == ls₂ else false
  | .head kh₁, h₂ =>
    if h : h₂.ctorIdx = 2 then match h₂, h with | .head kh₂, _ => kh₁ == kh₂ else false
  | .structProj p₁ s₁ f₁ ls₁ ps₁ maj₁, h₂ =>
    if h : h₂.ctorIdx = 3 then
      match h₂, h with
      | .structProj p₂ s₂ f₂ ls₂ ps₂ maj₂, _ =>
        p₁ == p₂ && s₁ == s₂ && f₁ == f₂ && ls₁ == ls₂ &&
          Val.beqArr ps₁ ps₂ && Val.beq maj₁ maj₂
    else false
  | .natLit np₁ n₁, h₂ =>
    if h : h₂.ctorIdx = 4 then match h₂, h with | .natLit np₂ n₂, _ => np₁ == np₂ && n₁ == n₂ else false
  | .strLit sp₁ s₁, h₂ =>
    if h : h₂.ctorIdx = 5 then match h₂, h with | .strLit sp₂ s₂, _ => sp₁ == sp₂ && s₁ == s₂ else false
  | .proj pu₁ p₁ s₁ fi₁ m₁, h₂ =>
    if h : h₂.ctorIdx = 6 then
      match h₂, h with
      | .proj pu₂ p₂ s₂ fi₂ m₂, _ =>
        pu₁ == pu₂ && p₁ == p₂ && s₁ == s₂ && fi₁ == fi₂ && Val.beq m₁ m₂
    else false

private def Val.beqRaw : Val → Val → Bool
  | .sort l₁, v₂ =>
    if h : v₂.ctorIdx = 0 then match v₂, h with | .sort l₂, _ => l₁ == l₂ else false
  | .lam d₁ ρ₁ b₁, v₂ =>
    if h : v₂.ctorIdx = 1 then
      match v₂, h with
      | .lam d₂ ρ₂ b₂, _ => KExpr.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .pi d₁ ρ₁ b₁, v₂ =>
    if h : v₂.ctorIdx = 2 then
      match v₂, h with
      | .pi d₂ ρ₂ b₂, _ => KExpr.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .lamType d₁ ρ₁ b₁, v₂ =>
    if h : v₂.ctorIdx = 3 then
      match v₂, h with
      | .lamType d₂ ρ₂ b₂, _ => Val.beq d₁ d₂ && VEnv.beq ρ₁ ρ₂ && KExpr.beq b₁ b₂
    else false
  | .neutral h₁ sp₁, v₂ =>
    if h : v₂.ctorIdx = 4 then
      match v₂, h with
      | .neutral h₂ sp₂, _ => VHead.beq h₁ h₂ && Val.beqList sp₁ sp₂
    else false

instance : BEq Val := ⟨Val.beq⟩
instance : BEq VHead := ⟨VHead.beq⟩
instance : BEq VEnv := ⟨VEnv.beq⟩

private theorem val_and_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem val_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem val_beq_eq {α : Type*} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem val_of_dite_false {p : Prop} [Decidable p] {f : p → Bool}
    (h : (if hp : p then f hp else false) = true) : ∃ hp : p, f hp = true := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

private theorem VEnv.beq_eq_raw (e₁ e₂ : VEnv) :
    VEnv.beq e₁ e₂ = (e₁.cachedHash == e₂.cachedHash && VEnv.beqRaw e₁ e₂) := by
  unfold VEnv.beq; cases e₁ <;> rfl

private theorem VHead.beq_eq_raw (h₁ h₂ : VHead) :
    VHead.beq h₁ h₂ = (h₁.cachedHash == h₂.cachedHash && VHead.beqRaw h₁ h₂) := by
  unfold VHead.beq; cases h₁ <;> rfl

private theorem Val.beq_eq_raw (v₁ v₂ : Val) :
    Val.beq v₁ v₂ = (v₁.cachedHash == v₂.cachedHash && Val.beqRaw v₁ v₂) := by
  unfold Val.beq; cases v₁ <;> rfl

mutual
theorem VEnv.beq_refl : ∀ (e : VEnv), VEnv.beq e e = true
  | .empty _ => by
    rw [VEnv.beq_eq_raw]; exact val_and_true (beq_self_eq_true _) (beq_self_eq_true _)
  | .cons _ v r => by
    rw [VEnv.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (beq_self_eq_true _) (Val.beq_refl v)) (VEnv.beq_refl r))
termination_by e => sizeOf e
decreasing_by
  all_goals simp only [VEnv.cons.sizeOf_spec]; omega

theorem VHead.beq_refl : ∀ (vh : VHead), VHead.beq vh vh = true
  | .var _ => by
    rw [VHead.beq_eq_raw]; exact val_and_true (beq_self_eq_true _) (beq_self_eq_true _)
  | .const _ _ => by
    rw [VHead.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _) (val_and_true (beq_self_eq_true _) (beq_self_eq_true _))
  | .head _ => by
    rw [VHead.beq_eq_raw]; exact val_and_true (beq_self_eq_true _) (beq_self_eq_true _)
  | .structProj _ _ _ _ ps maj => by
    rw [VHead.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (val_and_true (val_and_true (val_and_true
        (beq_self_eq_true _) (beq_self_eq_true _)) (beq_self_eq_true _)) (beq_self_eq_true _))
        (Val.beqArr_refl ps)) (Val.beq_refl maj))
  | .natLit _ _ => by
    rw [VHead.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _) (val_and_true (beq_self_eq_true _) (beq_self_eq_true _))
  | .strLit _ _ => by
    rw [VHead.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _) (val_and_true (beq_self_eq_true _) (beq_self_eq_true _))
  | .proj _ _ _ _ m => by
    rw [VHead.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (val_and_true (val_and_true
        (beq_self_eq_true _) (beq_self_eq_true _)) (beq_self_eq_true _)) (beq_self_eq_true _))
        (Val.beq_refl m))
termination_by vh => sizeOf vh
decreasing_by
  all_goals simp only [VHead.structProj.sizeOf_spec, VHead.proj.sizeOf_spec]; omega

theorem Val.beq_refl : ∀ (v : Val), Val.beq v v = true
  | .sort _ => by
    rw [Val.beq_eq_raw]; exact val_and_true (beq_self_eq_true _) (beq_self_eq_true _)
  | .lam d ρ b => by
    rw [Val.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (KExpr.beq_refl d) (VEnv.beq_refl ρ)) (KExpr.beq_refl b))
  | .pi d ρ b => by
    rw [Val.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (KExpr.beq_refl d) (VEnv.beq_refl ρ)) (KExpr.beq_refl b))
  | .lamType d ρ b => by
    rw [Val.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _)
      (val_and_true (val_and_true (Val.beq_refl d) (VEnv.beq_refl ρ)) (KExpr.beq_refl b))
  | .neutral h sp => by
    rw [Val.beq_eq_raw]
    exact val_and_true (beq_self_eq_true _) (val_and_true (VHead.beq_refl h) (Val.beqList_refl sp))
termination_by v => sizeOf v
decreasing_by
  all_goals simp only [Val.lam.sizeOf_spec, Val.pi.sizeOf_spec, Val.lamType.sizeOf_spec,
    Val.neutral.sizeOf_spec]; omega

theorem Val.beqList_refl : ∀ (xs : List Val), Val.beqList xs xs = true
  | [] => by unfold Val.beqList; rfl
  | x :: xs => by unfold Val.beqList; exact val_and_true (Val.beq_refl x) (Val.beqList_refl xs)
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]; omega

theorem Val.beqArr_refl : ∀ (xs : Array Val), Val.beqArr xs xs = true
  | ⟨xs⟩ => by unfold Val.beqArr; exact Val.beqList_refl xs
termination_by xs => sizeOf xs
decreasing_by
  simp only [Array.mk.sizeOf_spec]; omega
end

private theorem eq_of_vEnv_empty {ls₁ e₂} (h : VEnv.beqRaw (.empty ls₁) e₂ = true) :
    .empty ls₁ = e₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match e₂, hc, h with | .empty _, _, h => congrArg VEnv.empty (val_beq_eq h)

private theorem eq_of_vEnv_cons {ls₁ v₁ r₁ e₂} (h : VEnv.beqRaw (.cons ls₁ v₁ r₁) e₂ = true)
    (ihv : ∀ v₂, Val.beq v₁ v₂ = true → v₁ = v₂)
    (ihr : ∀ r₂, VEnv.beq r₁ r₂ = true → r₁ = r₂) : .cons ls₁ v₁ r₁ = e₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match e₂, hc, h with
  | .cons _ _ _, _, h => by
    obtain ⟨h1, hr⟩ := val_and_split h; obtain ⟨hls, hv⟩ := val_and_split h1
    rw [val_beq_eq hls, ihv _ hv, ihr _ hr]

private theorem eq_of_vHead_var {l₁ h₂} (h : VHead.beqRaw (.var l₁) h₂ = true) : .var l₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with | .var _, _, h => congrArg VHead.var (val_beq_eq h)

private theorem eq_of_vHead_const {p₁ ls₁ h₂} (h : VHead.beqRaw (.const p₁ ls₁) h₂ = true) :
    .const p₁ ls₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with
  | .const _ _, _, h =>
    let ⟨h1, h2⟩ := val_and_split h; congrArg₂ VHead.const (val_beq_eq h1) (val_beq_eq h2)

private theorem eq_of_vHead_head {kh₁ h₂} (h : VHead.beqRaw (.head kh₁) h₂ = true) : .head kh₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with | .head _, _, h => congrArg VHead.head (val_beq_eq h)

private theorem eq_of_vHead_structProj {p₁ s₁ f₁ ls₁ ps₁ maj₁ h₂}
    (h : VHead.beqRaw (.structProj p₁ s₁ f₁ ls₁ ps₁ maj₁) h₂ = true)
    (ihPs : ∀ ps₂, Val.beqArr ps₁ ps₂ = true → ps₁ = ps₂)
    (ihMaj : ∀ maj₂, Val.beq maj₁ maj₂ = true → maj₁ = maj₂) :
    .structProj p₁ s₁ f₁ ls₁ ps₁ maj₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with
  | .structProj _ _ _ _ _ _, _, h => by
    obtain ⟨h1, hmaj⟩ := val_and_split h; obtain ⟨h2, hps⟩ := val_and_split h1
    obtain ⟨h3, hls⟩ := val_and_split h2; obtain ⟨h4, hf⟩ := val_and_split h3
    obtain ⟨hp, hs⟩ := val_and_split h4
    rw [val_beq_eq hp, val_beq_eq hs, val_beq_eq hf, val_beq_eq hls, ihPs _ hps, ihMaj _ hmaj]

private theorem eq_of_vHead_natLit {np₁ n₁ h₂} (h : VHead.beqRaw (.natLit np₁ n₁) h₂ = true) :
    .natLit np₁ n₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with
  | .natLit _ _, _, h =>
    let ⟨h1, h2⟩ := val_and_split h; congrArg₂ VHead.natLit (val_beq_eq h1) (val_beq_eq h2)

private theorem eq_of_vHead_strLit {sp₁ s₁ h₂} (h : VHead.beqRaw (.strLit sp₁ s₁) h₂ = true) :
    .strLit sp₁ s₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with
  | .strLit _ _, _, h =>
    let ⟨h1, h2⟩ := val_and_split h; congrArg₂ VHead.strLit (val_beq_eq h1) (val_beq_eq h2)

private theorem eq_of_vHead_proj {pu₁ p₁ s₁ fi₁ m₁ h₂}
    (h : VHead.beqRaw (.proj pu₁ p₁ s₁ fi₁ m₁) h₂ = true)
    (ihm : ∀ m₂, Val.beq m₁ m₂ = true → m₁ = m₂) : .proj pu₁ p₁ s₁ fi₁ m₁ = h₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match h₂, hc, h with
  | .proj _ _ _ _ _, _, h => by
    obtain ⟨h1, hm⟩ := val_and_split h; obtain ⟨h2, hfi⟩ := val_and_split h1
    obtain ⟨h3, hs⟩ := val_and_split h2; obtain ⟨hpu, hp⟩ := val_and_split h3
    rw [val_beq_eq hpu, val_beq_eq hp, val_beq_eq hs, val_beq_eq hfi, ihm _ hm]

private theorem eq_of_val_sort {l₁ v₂} (h : Val.beqRaw (.sort l₁) v₂ = true) : .sort l₁ = v₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match v₂, hc, h with | .sort _, _, h => congrArg Val.sort (val_beq_eq h)

private theorem eq_of_val_lam {d₁ ρ₁ b₁ v₂} (h : Val.beqRaw (.lam d₁ ρ₁ b₁) v₂ = true)
    (ihρ : ∀ ρ₂, VEnv.beq ρ₁ ρ₂ = true → ρ₁ = ρ₂) : .lam d₁ ρ₁ b₁ = v₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match v₂, hc, h with
  | .lam _ _ _, _, h => by
    obtain ⟨h1, hb⟩ := val_and_split h; obtain ⟨hd, hρ⟩ := val_and_split h1
    rw [KExpr.eq_of_beq hd, ihρ _ hρ, KExpr.eq_of_beq hb]

private theorem eq_of_val_pi {d₁ ρ₁ b₁ v₂} (h : Val.beqRaw (.pi d₁ ρ₁ b₁) v₂ = true)
    (ihρ : ∀ ρ₂, VEnv.beq ρ₁ ρ₂ = true → ρ₁ = ρ₂) : .pi d₁ ρ₁ b₁ = v₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match v₂, hc, h with
  | .pi _ _ _, _, h => by
    obtain ⟨h1, hb⟩ := val_and_split h; obtain ⟨hd, hρ⟩ := val_and_split h1
    rw [KExpr.eq_of_beq hd, ihρ _ hρ, KExpr.eq_of_beq hb]

private theorem eq_of_val_lamType {d₁ ρ₁ b₁ v₂} (h : Val.beqRaw (.lamType d₁ ρ₁ b₁) v₂ = true)
    (ihd : ∀ d₂, Val.beq d₁ d₂ = true → d₁ = d₂)
    (ihρ : ∀ ρ₂, VEnv.beq ρ₁ ρ₂ = true → ρ₁ = ρ₂) : .lamType d₁ ρ₁ b₁ = v₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match v₂, hc, h with
  | .lamType _ _ _, _, h => by
    obtain ⟨h1, hb⟩ := val_and_split h; obtain ⟨hd, hρ⟩ := val_and_split h1
    rw [ihd _ hd, ihρ _ hρ, KExpr.eq_of_beq hb]

private theorem eq_of_val_neutral {h₁ sp₁ v₂} (h : Val.beqRaw (.neutral h₁ sp₁) v₂ = true)
    (ihh : ∀ h₂, VHead.beq h₁ h₂ = true → h₁ = h₂)
    (ihsp : ∀ sp₂, Val.beqList sp₁ sp₂ = true → sp₁ = sp₂) : .neutral h₁ sp₁ = v₂ :=
  let ⟨hc, h⟩ := val_of_dite_false h
  match v₂, hc, h with
  | .neutral _ _, _, h =>
    let ⟨hh, hsp⟩ := val_and_split h; congrArg₂ Val.neutral (ihh _ hh) (ihsp _ hsp)

mutual
theorem Val.eq_of_beq : ∀ {v₁ v₂ : Val}, Val.beq v₁ v₂ = true → v₁ = v₂
  | .sort _, _, h => eq_of_val_sort (val_and_split (Val.beq_eq_raw _ _ ▸ h)).2
  | .lam _ _ _, _, h =>
    eq_of_val_lam (val_and_split (Val.beq_eq_raw _ _ ▸ h)).2 (fun _ h => VEnv.eq_of_beq h)
  | .pi _ _ _, _, h =>
    eq_of_val_pi (val_and_split (Val.beq_eq_raw _ _ ▸ h)).2 (fun _ h => VEnv.eq_of_beq h)
  | .lamType _ _ _, _, h =>
    eq_of_val_lamType (val_and_split (Val.beq_eq_raw _ _ ▸ h)).2
      (fun _ h => Val.eq_of_beq h) (fun _ h => VEnv.eq_of_beq h)
  | .neutral _ _, _, h =>
    eq_of_val_neutral (val_and_split (Val.beq_eq_raw _ _ ▸ h)).2
      (fun _ h => VHead.eq_of_beq h) (fun _ h => Val.eq_of_beqList h)
termination_by v₁ _ _ => sizeOf v₁
decreasing_by
  all_goals simp only [Val.lam.sizeOf_spec, Val.pi.sizeOf_spec, Val.lamType.sizeOf_spec,
    Val.neutral.sizeOf_spec]; omega

theorem VEnv.eq_of_beq : ∀ {ρ₁ ρ₂ : VEnv}, VEnv.beq ρ₁ ρ₂ = true → ρ₁ = ρ₂
  | .empty _, _, h => eq_of_vEnv_empty (val_and_split (VEnv.beq_eq_raw _ _ ▸ h)).2
  | .cons _ _ _, _, h =>
    eq_of_vEnv_cons (val_and_split (VEnv.beq_eq_raw _ _ ▸ h)).2
      (fun _ h => Val.eq_of_beq h) (fun _ h => VEnv.eq_of_beq h)
termination_by ρ₁ _ _ => sizeOf ρ₁
decreasing_by
  all_goals simp only [VEnv.cons.sizeOf_spec]; omega

theorem VHead.eq_of_beq : ∀ {h₁ h₂ : VHead}, VHead.beq h₁ h₂ = true → h₁ = h₂
  | .var _, _, h => eq_of_vHead_var (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
  | .const _ _, _, h => eq_of_vHead_const (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
  | .head _, _, h => eq_of_vHead_head (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
  | .structProj _ _ _ _ _ _, _, h =>
    eq_of_vHead_structProj (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
      (fun _ h => Val.eq_of_beqArr h) (fun _ h => Val.eq_of_beq h)
  | .natLit _ _, _, h => eq_of_vHead_natLit (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
  | .strLit _ _, _, h => eq_of_vHead_strLit (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2
  | .proj _ _ _ _ _, _, h =>
    eq_of_vHead_proj (val_and_split (VHead.beq_eq_raw _ _ ▸ h)).2 (fun _ h => Val.eq_of_beq h)
termination_by h₁ _ _ => sizeOf h₁
decreasing_by
  all_goals simp only [VHead.structProj.sizeOf_spec, VHead.proj.sizeOf_spec]; omega

theorem Val.eq_of_beqList : ∀ {xs ys : List Val}, Val.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold Val.beqList at h
    obtain ⟨hx, hxs⟩ := val_and_split h
    exact congrArg₂ List.cons (Val.eq_of_beq hx) (Val.eq_of_beqList hxs)
  | [], _ :: _, h | _ :: _, [], h => by unfold Val.beqList at h; cases h
termination_by xs _ _ => sizeOf xs
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]; omega

theorem Val.eq_of_beqArr : ∀ {xs ys : Array Val}, Val.beqArr xs ys = true → xs = ys
  | ⟨_⟩, ⟨_⟩, h => by unfold Val.beqArr at h; exact congrArg Array.mk (Val.eq_of_beqList h)
termination_by xs _ _ => sizeOf xs
decreasing_by
  simp only [Array.mk.sizeOf_spec]; omega
end

/-! ### Representation judgment (`Val.Rep`, `VHead.Rep`, `EnvRep`, `EnvTyped`) -/

mutual

/-- Representation of an evaluation environment `ρ` by `(ls, σ)` in `E[Γ]`. -/
inductive EnvRep {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    VEnv → {ℓ₀ k : Nat} → (Fin ℓ₀ → RawLevel ℓ) → Subst ζ ℓ k n → Prop where
  | mk {ρ : VEnv} {ℓ₀ k : Nat}
      {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} :
      (hls : ρ.levels.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (ρ.levels[j.val]'(hls.symm ▸ j.isLt)) (ls j)) →
      (hvs : ρ.values.length = k) →
      (∀ (idx : Nat) (h : idx < k),
        Val.Rep E Γ (ρ.values[idx]'(hvs.symm ▸ h)) (σ ⟨k - 1 - idx, by omega⟩)) →
      EnvRep E Γ ρ ls σ

/-- Representation of a neutral head `vh` by a core expression `h'` in `E[Γ]`. -/
inductive VHead.Rep {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    VHead → Expr ζ ℓ n → Prop where
  | var {lvl : Nat} (hlt : lvl < n) :
      VHead.Rep E Γ (.var lvl) (.var ⟨lvl, hlt⟩)
  | const {pos nlevels : Nat} {kind : ConstKind} {η : Head ζ (.const kind nlevels)}
      {fls : Array FLevel} {rls : Fin nlevels → RawLevel ℓ} :
      ζ.lookup pos = some ⟨.const kind nlevels, η⟩ →
      (hls : fls.size = nlevels) →
      (∀ j : Fin nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      VHead.Rep E Γ (.const pos fls) (.const η fun j => ⟦rls j⟧)
  | head {h : KHead} {H : HeadSpec ζ ℓ} :
      KHead.Denotes E ℓ h H →
      VHead.Rep E Γ (.head h) H.term.wkClosed
  | structProj {pos s f : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      (hs : s < ι.nsorts) (hns1 : ι.nsorts = 1) {c : Fin (ι.nctors ⟨s, hs⟩)}
      (hst : (E.get η).block.IsStructure ⟨s, hs⟩ c)
      (hf : f < (ι.ctors ⟨s, hs⟩ c).nfields)
      {fls : Array FLevel} {vps : Array Val} {vmaj : Val}
      {rls : Fin ι.nlevels → RawLevel ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ n} {maj' : Expr ζ ℓ n} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hps : vps.size = ι.nparams) →
      (∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) →
      Val.Rep E Γ vmaj maj' →
      VHead.Rep E Γ (.structProj pos s f fls vps vmaj)
        (hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj')
  | natLit {natPos num : Nat} {ηNat : Head ζ (.inductive Nat.sig)} :
      ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩ →
      VHead.Rep E Γ (.natLit natPos num) (Expr.natLit ηNat num)
  | strLit {sp : KStrPos} {str : String}
      {ηNat : Head ζ (.inductive Nat.sig)}
      {ηList : Head ζ (.inductive List.sig)}
      {ηChar : Head ζ (.inductive Char.sig)}
      {ηOfNat ηOfList : Head ζ (.const .def 0)} :
      ζ.lookup sp.natPos = some ⟨.inductive Nat.sig, ηNat⟩ →
      ζ.lookup sp.listPos = some ⟨.inductive List.sig, ηList⟩ →
      ζ.lookup sp.charPos = some ⟨.inductive Char.sig, ηChar⟩ →
      ζ.lookup sp.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩ →
      ζ.lookup sp.stringOfListPos = some ⟨.const .def 0, ηOfList⟩ →
      VHead.Rep E Γ (.strLit sp str) (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str)
  | proj {punitPos pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {ηU : Head ζ (.inductive PUnit.sig)}
      (hs : s < ι.nsorts) {c : Fin (ι.nctors ⟨s, hs⟩)}
      (hi : IsEmpty (Fin (ι.nindices ⟨s, hs⟩)))
      {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ n}
      {fieldIdxNat : Sum Nat Nat}
      {fieldIdx : Fin (ι.ctors ⟨s, hs⟩ c).nfields ⊕ Fin (ι.ctors ⟨s, hs⟩ c).nrecFields}
      {vmaj : Val} {maj' : Expr ζ ℓ n} :
      ζ.lookup punitPos = some ⟨.inductive PUnit.sig, ηU⟩ →
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      fieldIdxNat = Sum.map Fin.val Fin.val fieldIdx →
      GenericProjOK E η ηU ⟨s, hs⟩ c hi ls v fieldIdx →
      Val.Rep E Γ vmaj maj' →
      VHead.Rep E Γ (.proj punitPos pos s fieldIdxNat vmaj)
        (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls v ps' fieldIdx maj')

/-- Representation of a runtime value `v` by a core expression `r` in `E[Γ]`. -/
inductive Val.Rep {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Val → Expr ζ ℓ n → Prop where
  | sort {fl : FLevel} {rl : RawLevel ℓ} :
      FLevel.Denotes fl rl →
      Val.Rep E Γ (.sort fl) (.sort ⟦rl⟧)
  | lam {dom body : KExpr} {ρ : VEnv} {ℓ₀ k : Nat}
      {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
      {dom' : Expr ζ ℓ₀ k} {body' : Expr ζ ℓ₀ (k + 1)} :
      EnvRep E Γ ρ ls σ →
      KExpr.Denotes E ℓ₀ k dom dom' →
      KExpr.Denotes E ℓ₀ (k + 1) body body' →
      Val.Rep E Γ (.lam dom ρ body)
        (.lam (Expr.subst σ (dom'.instL fun j => ⟦ls j⟧))
              (Expr.subst σ.lift (body'.instL fun j => ⟦ls j⟧)))
  | pi {dom body : KExpr} {ρ : VEnv} {ℓ₀ k : Nat}
      {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
      {dom' : Expr ζ ℓ₀ k} {body' : Expr ζ ℓ₀ (k + 1)} :
      EnvRep E Γ ρ ls σ →
      KExpr.Denotes E ℓ₀ k dom dom' →
      KExpr.Denotes E ℓ₀ (k + 1) body body' →
      Val.Rep E Γ (.pi dom ρ body)
        (.forallE (Expr.subst σ (dom'.instL fun j => ⟦ls j⟧))
                  (Expr.subst σ.lift (body'.instL fun j => ⟦ls j⟧)))
  | lamType {dom : Val} {ρ : VEnv} {body : KExpr} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
      {ℓ₀ k : Nat} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
      {body' : Expr ζ ℓ₀ (k + 1)} :
      Val.Rep E Γ dom D →
      EnvRep E Γ ρ ls σ →
      KExpr.Denotes E ℓ₀ (k + 1) body body' →
      E[Γ.snoc D] ⊢ Expr.subst σ.lift (body'.instL fun j => ⟦ls j⟧) : B →
      Val.Rep E Γ (.lamType dom ρ body) (.forallE D B)
  | neutral {vh : VHead} {vsp : List Val} {h' : Expr ζ ℓ n} {sp' : List (Expr ζ ℓ n)} :
      VHead.Rep E Γ vh h' →
      (hlen : vsp.length = sp'.length) →
      (∀ (i : Nat) (h : i < vsp.length),
        Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h))) →
      Val.Rep E Γ (.neutral vh vsp) (applySpine h' sp')

end

/-- Discipline 1 (`EnvTyped`): every entry in a value environment has a well-typed representative. -/
def EnvTyped {ζ : Sigs} (E : Env ζ) {ℓ n k : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ v : T

theorem EnvTyped.wkLE {ζ : Sigs} {E : Env ζ} {ℓ n p k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) (h : EnvTyped E Γ σ) :
    EnvTyped E (Γ ++ Δ) (fun v => Expr.wkLE hnp (σ v)) := fun v =>
  let ⟨T, ht⟩ := h v
  ⟨Expr.wkLE hnp T, Defeq.wkLE hnp Δ ht⟩

theorem EnvTyped.extend {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} {a T : Expr ζ ℓ n}
    (hσ : EnvTyped E Γ σ) (ha : E[Γ] ⊢ a : T) :
    EnvTyped E Γ (σ.extend a) := fun w => by
  cases w using Fin.lastCases with
  | last => exact ⟨T, by simpa using ha⟩
  | cast v => simpa using hσ v

theorem EnvRep.push {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val} {a : Expr ζ ℓ n}
    (hρ : EnvRep E Γ ρ ls σ) (hv : Val.Rep E Γ v a) :
    EnvRep E Γ (ρ.push v) ls (σ.extend a) := by
  cases hρ with | mk hls hdls hvs hdvs =>
    refine .mk hls hdls (by simp [hvs]) fun idx hidx => ?_
    cases idx with
    | zero =>
      have hlast : (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp)
      rw [hlast, Subst.extend_last]
      exact hv
    | succ j =>
      have hcast : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Var (k + 1)) =
          (⟨k - 1 - j, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
      rw [hcast, Subst.extend_castSucc]
      exact hdvs j (by omega)

/-! ### Weakening of `Val.Rep`, `VHead.Rep`, and `EnvRep` along `Γ ++ Δ` -/

private theorem defeq_wkLE_snoc {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) {D : Expr ζ ℓ n} {e B : Expr ζ ℓ (n + 1)}
    (hty : E[Γ.snoc D] ⊢ e : B) :
    E[(Γ ++ Δ).snoc (Expr.wkLE hnp D)] ⊢
      e.rename (Ren.lift fun v => v.castLE hnp) :
      B.rename (Ren.lift fun v => v.castLE hnp) := by
  induction Δ with
  | nil =>
    have hren : (Ren.lift fun v : Var n => v.castLE (Nat.le_refl n)) = Ren.id := by
      funext v; cases v using Fin.lastCases <;> simp [Ren.lift, Ren.id]
    rw [hren, Expr.rename_id, Expr.rename_id]
    simpa [Expr.wkLE_refl] using hty
  | @snoc m Δ t ih =>
    have hle : n ≤ m := Δ.le
    have h1 := Defeq.wkFrom (Γ ++ Δ) (.snoc .nil (Expr.wkLE hle D)) t (ih hle)
    have hren_eq : ∀ (x : Expr ζ ℓ (n + 1)),
        (x.rename (Ren.lift fun v => v.castLE hle)).wkFrom m =
          x.rename (Ren.lift fun v => v.castLE (Nat.le_succ_of_le hle)) := by
      intro x
      rw [Expr.wkFrom, Expr.rename_rename]
      congr 1
      funext v
      cases v using Fin.lastCases with
      | last => simp [Ren.comp, Ren.lift, Ren.wkFrom]
      | cast v =>
        have hlt : v.val < m := Nat.lt_of_lt_of_le v.isLt hle
        simp [Ren.comp, Ren.lift, Ren.wkFrom, hlt]
    rw [hren_eq, hren_eq] at h1
    have hins : (Γ ++ Δ).insert t (.snoc .nil (Expr.wkLE hle D)) =
        (Γ ++ Δ.snoc t).snoc (Expr.wkLE (Nat.le_succ_of_le hle) D) := by
      change ((Γ ++ Δ).snoc t).snoc (Expr.wkLE hle D).wk = _
      rw [Tele.append_snoc, Expr.wk_wkLE]
    rwa [hins] at h1

mutual

theorem EnvRep.wkLE {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) {ρ : VEnv} {ℓ₀ k : Nat}
    {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} :
    EnvRep E Γ ρ ls σ → EnvRep E (Γ ++ Δ) ρ ls (fun v => Expr.wkLE hnp (σ v))
  | .mk hls hdls hvs hdvs => .mk hls hdls hvs fun idx hi => Val.Rep.wkLE hnp Δ (hdvs idx hi)

theorem VHead.Rep.wkLE {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) {vh : VHead} {h' : Expr ζ ℓ n} :
    VHead.Rep E Γ vh h' → VHead.Rep E (Γ ++ Δ) vh (Expr.wkLE hnp h')
  | .var hlt => .var (Nat.lt_of_lt_of_le hlt hnp)
  | .const hlu hls hdls => .const hlu hls hdls
  | .head hd => by
    rw [Expr.wkClosed_wkLE]
    exact .head hd
  | .structProj hs hns1 hst hf hlu hls hdls hps hdps hdmaj => by
    rw [Expr.wkLE_projTerm]
    exact .structProj hs hns1 hst hf hlu hls hdls hps
      (fun i => Val.Rep.wkLE hnp Δ (hdps i)) (Val.Rep.wkLE hnp Δ hdmaj)
  | .natLit hlu => by
    simpa only [Expr.wkLE, Expr.natLit_rename] using VHead.Rep.natLit hlu
  | .strLit hN hL hC hON hOL => by
    dsimp only [Expr.wkLE, Expr.strLit, Expr.stringOfList, Expr.rename]
    rw [Expr.charList_rename]
    exact VHead.Rep.strLit hN hL hC hON hOL
  | .proj hs hi hluU hlu hfi hOK hdmaj => by
    rw [Expr.wkLE, canonicalProjTerm_rename]
    exact .proj hs hi hluU hlu hfi hOK (Val.Rep.wkLE hnp Δ hdmaj)

theorem Val.Rep.wkLE {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) {v : Val} {r : Expr ζ ℓ n} :
    Val.Rep E Γ v r → Val.Rep E (Γ ++ Δ) v (Expr.wkLE hnp r)
  | .sort hl => .sort hl
  | .lam hρ hdom hbody => by
    simp only [Expr.wkLE_lam, Expr.wkLE_subst, Expr.wkLE_lift_subst]
    exact .lam (EnvRep.wkLE hnp Δ hρ) hdom hbody
  | .pi hρ hdom hbody => by
    simp only [Expr.wkLE_forallE, Expr.wkLE_subst, Expr.wkLE_lift_subst]
    exact .pi (EnvRep.wkLE hnp Δ hρ) hdom hbody
  | .lamType hdom hρ hbody hty => by
    simp only [Expr.wkLE_forallE]
    have hty' := defeq_wkLE_snoc hnp Δ hty
    rw [Expr.wkLE_lift_subst] at hty'
    exact .lamType (Val.Rep.wkLE hnp Δ hdom) (EnvRep.wkLE hnp Δ hρ) hbody hty'
  | .neutral hh hlen hsp => by
    rw [applySpine_wkLE]
    exact .neutral (VHead.Rep.wkLE hnp Δ hh) (by simp [hlen]) (fun i hi => by
      simpa [List.getElem_map] using Val.Rep.wkLE hnp Δ (hsp i hi))

end

private theorem Expr.wkLE_succ {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    Expr.wkLE (Nat.le_succ n) e = e.wk := by
  have := Expr.wk_wkLE (Nat.le_refl n) e
  simpa using this.symm

theorem Val.Rep.wk {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {v : Val} {r : Expr ζ ℓ n}
    (h : Val.Rep E Γ v r) : Val.Rep E (Γ.snoc D) v r.wk := by
  have h1 := Val.Rep.wkLE (Nat.le_succ n) (.snoc .nil D) h
  simpa [Expr.wkLE_succ] using h1

theorem EnvRep.wk {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    (h : EnvRep E Γ ρ ls σ) : EnvRep E (Γ.snoc D) ρ ls (fun v => (σ v).wk) := by
  have h1 := EnvRep.wkLE (Nat.le_succ n) (.snoc .nil D) h
  simpa [Expr.wkLE_succ] using h1

/-! ### Coherence of `KExpr.Denotes` and `Val.Rep` -/

theorem canonicalProjTerm_coherent {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {v₁ v₂ : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj₁ maj₂ T₁ T₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hOK₁ : GenericProjOK E η ηU s c hi ls₁ v₁ fieldIdx)
    (hOK₂ : GenericProjOK E η ηU s c hi ls₂ v₂ fieldIdx)
    (ht₁ : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls₁ v₁ ps₁ fieldIdx maj₁ : T₁)
    (ht₂ : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls₂ v₂ ps₂ fieldIdx maj₂ : T₂)
    (hmajCoh : ∀ {U₁ U₂ : Expr ζ ℓ n},
      E[Γ] ⊢ maj₁ : U₁ → E[Γ] ⊢ maj₂ : U₂ → E[Γ] ⊢ maj₁ ≡ maj₂ : U₁) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls₁ v₁ ps₁ fieldIdx maj₁ ≡
      canonicalProjTerm E η ηU s c hi ls₂ v₂ ps₂ fieldIdx maj₂ : T₁ := by
  have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv ht₁
  have ⟨ps₂', _, _, is₂', maj₂', _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv ht₂
  have his₁ : is₁' = hi.elim := funext hi.elim
  have his₂ : is₂' = hi.elim := funext hi.elim
  rw [Inductive.sortType_inl, his₁] at hmaj₁'
  rw [Inductive.sortType_inl, his₂] at hmaj₂'
  have hmajEq : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls₁ ps₁' hi.elim :=
    hmajCoh hmaj₁'.right hmaj₂'.right
  have hindTeq : E[Γ] ⊢ .ind η s ls₁ ps₁' hi.elim ≡ .ind η s ls₂ ps₂' hi.elim typ :=
    Defeq.uniqTy hE hΓ hmajEq.right hmaj₂'.right
  obtain ⟨u, hindDef⟩ := hindTeq.sort_uniq hE hΓ
  have hps₁'_ty : ∀ p, E[Γ] ⊢ ps₁' p : (E.get η).block.paramType ls₁ ps₁' p := fun p => (hps₁' p).left
  have hindSelf : E[Γ] ⊢ .ind η s ls₁ ps₁' hi.elim : .sort (E.get η).block.level{ls₁} :=
    .indDF hps₁'_ty hi.elim
  obtain ⟨hlsEq, hpsEx, _⟩ := (Defeq.retype hE hΓ hindDef hindSelf).ind_inj hE hΓ
  subst hlsEq
  have hvEq : v₁ = v₂ := hOK₁.level_unique hE hOK₂
  subst hvEq
  have hpsEq' : ∀ p, E[Γ] ⊢ ps₁' p ≡ ps₂' p : (E.get η).block.paramType ls₁ ps₁' p := fun p =>
    let ⟨_, hp⟩ := hpsEx p
    Defeq.retype hE hΓ hp (hps₁'_ty p)
  have hmajEq' : E[Γ] ⊢ maj₁' ≡ maj₂' : .ind η s ls₁ ps₁' hi.elim :=
    hmaj₁'.trans (hmajEq.trans (Defeq.retype hE hΓ hmaj₂'.symm hmajEq.right))
  have h1 := hOK₁.congr hE hps₁' hmaj₁'
  have h2 := hOK₁.congr hE hpsEq' hmajEq'
  have h3 := hOK₁.congr hE hps₂' hmaj₂'
  exact Defeq.retype hE hΓ (h1.symm.trans (h2.trans (Defeq.retype hE hΓ h3 h2.right))) ht₁

/-- Coherence of two well-typed substitutions of possibly different denotations of the same `KExpr`
(handles `.proj` where `ls, v, ps` are determined uniquely up to defeq by the typed receiver). -/
theorem KExpr.Denotes.subst_coherent {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ k : Nat}
    {e : KExpr} {e₁ e₂ : Expr ζ ℓ₀ k}
    (hE : EnvWF E)
    (h₁ : KExpr.Denotes E ℓ₀ k e e₁) (h₂ : KExpr.Denotes E ℓ₀ k e e₂) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ℓ₀ → Level ℓ} {σ₁ σ₂ : Subst ζ ℓ k n}
      {T₁ T₂ : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var k) (U₁ U₂ : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) : U₁ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ v) : U₂ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) ≡ Expr.wkLE hnp (σ₂ v) : U₁) →
      E[Γ] ⊢ (e₁{ls}).subst σ₁ : T₁ →
      E[Γ] ⊢ (e₂{ls}).subst σ₂ : T₂ →
      E[Γ] ⊢ (e₁{ls}).subst σ₁ ≡ (e₂{ls}).subst σ₂ : T₁ := by
  induction h₁ with
  | @bvar k idx hlt =>
    cases h₂ with | bvar _ =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    have h := hσ n (Nat.le_refl n) .nil (by simpa using hΓ) ⟨k - 1 - idx, by omega⟩ T₁ T₂
      (by simpa [Expr.wkLE_refl] using ht₁) (by simpa [Expr.wkLE_refl] using ht₂)
    simpa [Expr.wkLE_refl] using h
  | sort hl₁ =>
    cases h₂ with | sort hl₂ =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ _ _ ht₁ _
    rw [hl₁.unique hl₂] at ht₁ ⊢; exact ht₁
  | @const _ _ _ _ _ _ rls₁ hlu₁ hsz₁ hls₁ =>
    cases h₂ with | @const _ _ _ _ _ _ rls₂ hlu₂ hsz₂ hls₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq : rls₁ = rls₂ := funext fun j => (hls₁ j).unique (hls₂ j)
    subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ _ _ ht₁ _
    exact ht₁
  | head hd₁ =>
    cases h₂ with | head hd₂ =>
    rw [hd₁.unique hd₂]
    intro n Γ ls σ₁ σ₂ T₁ T₂ _ _ ht₁ _
    simp only [Expr.wkClosed_instL, Expr.wkClosed_subst] at ht₁ ⊢
    exact ht₁
  | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ ihps ihis =>
    cases h₂ with | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ his₂ hdis₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨ps₁', is₁', hps₁', his₁', hT₁⟩ := Defeq.ind_inv ht₁
    have ⟨_, _, hps₂', his₂', _⟩ := Defeq.ind_inv ht₂
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p =>
      (hps₁' p).trans (ihps p (hdps₂ p) hΓ hσ (hps₁' p).right (hps₂' p).right)
    have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i =>
      (his₁' i).trans (ihis i (hdis₂ i) hΓ hσ (his₁' i).right (his₂' i).right)
    exact hT₁.symm.conv ((Defeq.indDF hps₁' his₁').symm.trans (Defeq.indDF hps' his'))
  | @ctor _ _ _ _ _ η _ _ _ _ _ _ _ _ hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ ihps ihfds ihrec =>
    cases h₂ with | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have hB := hE.inductiveWF η
    have ⟨ps₁', fds₁', recFds₁', hps₁', hfds₁', hrec₁', _, hT₁⟩ := Defeq.ctor_inv ht₁
    have ⟨_, _, _, hps₂', hfds₂', hrec₂', _, _⟩ := Defeq.ctor_inv ht₂
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p =>
      (hps₁' p).trans (ihps p (hdps₂ p) hΓ hσ (hps₁' p).right (hps₂' p).right)
    have hfds' : ∀ f, E[Γ] ⊢ fds₁' f ≡ _ : _ := fun f =>
      (hfds₁' f).trans (ihfds f (hdfds₂ f) hΓ hσ (hfds₁' f).right (hfds₂' f).right)
    have hrec' : ∀ f, E[Γ] ⊢ recFds₁' f ≡ _ : _ := fun f =>
      (hrec₁' f).trans (ihrec f (hdrec₂ f) hΓ hσ (hrec₁' f).right (hrec₂' f).right)
    have hleft := Defeq.ctorDF hps₁' hfds₁' hrec₁'
      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁' (fun g _ => hfds₁' g))
      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁' hfds₁').choose_spec)
      (Defeq.indDF hps₁' fun i => hB.targetIndex_congr _ _ i hps₁' hfds₁')
    have hright := Defeq.ctorDF hps' hfds' hrec'
      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps' (fun g _ => hfds' g))
      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps' hfds').choose_spec)
      (Defeq.indDF hps' fun i => hB.targetIndex_congr _ _ i hps' hfds')
    exact hT₁.symm.conv (hleft.symm.trans hright)
  | @recr _ _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hs₁ hls₁ hdls₁ hdl₁ hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁
      ihps ihms ihmins ihis ihmaj =>
    cases h₂ with
    | recr hlu₂ hs₂ hls₂ hdls₂ hdl₂ hps₂ hdps₂ hms₂ hdms₂ hmins₂ hdmins₂ his₂ hdis₂ hdmaj₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hseq := IndSig.sortIdxToSum_inj (hs₁.symm.trans hs₂)
    subst hseq
    have hleq := funext fun j => (hdls₁ j).unique (hdls₂ j)
    have hlu_eq := hdl₁.unique hdl₂
    subst hleq hlu_eq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have hB := hE.inductiveWF η
    have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁', hms₁', hmins₁', his₁', hmaj₁', hres₁', hT₁⟩ :=
      Defeq.recr_inv ht₁
    have ⟨_, _, _, _, _, _, hps₂', hms₂', hmins₂', his₂', hmaj₂', _, _⟩ :=
      Defeq.recr_inv ht₂
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p =>
      (hps₁' p).trans (ihps p (hdps₂ p) hΓ hσ (hps₁' p).right (hps₂' p).right)
    have hms' : ∀ t, E[Γ] ⊢ ms₁' t ≡ _ : _ := fun t =>
      (hms₁' t).trans (ihms t (hdms₂ t) hΓ hσ (hms₁' t).right (hms₂' t).right)
    have hmins' : ∀ t c, E[Γ] ⊢ mins₁' t c ≡ _ : _ := fun t c =>
      (hmins₁' t c).trans (ihmins t c (hdmins₂ t c) hΓ hσ (hmins₁' t c).right (hmins₂' t c).right)
    have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i =>
      (his₁' i).trans (ihis i (hdis₂ i) hΓ hσ (his₁' i).right (his₂' i).right)
    have hmaj' := hmaj₁'.trans (ihmaj hdmaj₂ hΓ hσ hmaj₁'.right hmaj₂'.right)
    have hres' := hB.motiveResult_congr _ hΓ hps' (hms' _) his' hmaj'
    exact hT₁.symm.conv
      ((Defeq.recrDF hallowed hps₁' hms₁' hmins₁' his₁' hmaj₁' hres₁').symm.trans
        (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))
  | quot hlu₁ hl₁ _ _ ihα ihr =>
    cases h₂ with | quot hlu₂ hl₂ hα₂ hr₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq := hl₁.unique hl₂; subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨hαt₁, hrt₁⟩ := Defeq.quot_formation_inv ht₁
    have ⟨hαt₂, hrt₂⟩ := Defeq.quot_formation_inv ht₂
    exact ht₁.quot_inv.symm.conv (.quotDF (ihα hα₂ hΓ hσ hαt₁ hαt₂) (ihr hr₂ hΓ hσ hrt₁ hrt₂))
  | quotMk hlu₁ hl₁ _ _ _ ihα ihr iha =>
    cases h₂ with | quotMk hlu₂ hl₂ hα₂ hr₂ ha₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq := hl₁.unique hl₂; subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨α₁', r₁', a₁', hα₁', hr₁'', ha₁', hT₁⟩ := Defeq.quotMk_prem ht₁
    have ⟨_, _, _, hα₂', hr₂'', ha₂', _⟩ := Defeq.quotMk_prem ht₂
    have hα' := hα₁'.trans (ihα hα₂ hΓ hσ hα₁'.right hα₂'.right)
    have hr' := hr₁''.trans (ihr hr₂ hΓ hσ hr₁''.right hr₂''.right)
    have ha' := ha₁'.trans (iha ha₂ hΓ hσ ha₁'.right ha₂'.right)
    exact hT₁.symm.conv ((Defeq.quotMkDF hα₁' hr₁'' ha₁').symm.trans (Defeq.quotMkDF hα' hr' ha'))
  | quotLift hlu₁ hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    cases h₂ with | quotLift hlu₂ hl₁' hl₂' hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq₁ := hl₁.unique hl₁'; have hleq₂ := hl₂.unique hl₂'; subst hleq₁ hleq₂
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁', hr₁'', hβ₁', hf₁', hh₁', ha₁', hT₁⟩ :=
      Defeq.quotLift_prem ht₁
    have ⟨_, _, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', hh₂', ha₂', _⟩ :=
      Defeq.quotLift_prem ht₂
    have hα' := hα₁'.trans (ihα hα₂ hΓ hσ hα₁'.right hα₂'.right)
    have hr' := hr₁''.trans (ihr hr₂ hΓ hσ hr₁''.right hr₂''.right)
    have hβ' := hβ₁'.trans (ihβ hβ₂ hΓ hσ hβ₁'.right hβ₂'.right)
    have hf' := hf₁'.trans (ihf hf₂ hΓ hσ hf₁'.right hf₂'.right)
    have hh' := hh₁'.trans (ihh hh₂ hΓ hσ hh₁'.right hh₂'.right)
    have ha' := ha₁'.trans (iha ha₂ hΓ hσ ha₁'.right ha₂'.right)
    exact hT₁.symm.conv
      ((Defeq.quotLiftDF hα₁' hr₁'' hβ₁' hf₁' hh₁' ha₁').symm.trans
        (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))
  | quotInd hlu₁ hl₁ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    cases h₂ with | quotInd hlu₂ hl₂ hα₂ hr₂ hβ₂ hf₂ ha₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    have hleq := hl₁.unique hl₂; subst hleq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨α₁', r₁', β₁', f₁', a₁', hα₁', hr₁'', hβ₁', hf₁', ha₁', hres₁', hT₁⟩ :=
      Defeq.quotInd_prem ht₁
    have ⟨_, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', ha₂', _, _⟩ :=
      Defeq.quotInd_prem ht₂
    have hα' := hα₁'.trans (ihα hα₂ hΓ hσ hα₁'.right hα₂'.right)
    have hr' := hr₁''.trans (ihr hr₂ hΓ hσ hr₁''.right hr₂''.right)
    have hβ' := hβ₁'.trans (ihβ hβ₂ hΓ hσ hβ₁'.right hβ₂'.right)
    have hf' := hf₁'.trans (ihf hf₂ hΓ hσ hf₁'.right hf₂'.right)
    have ha' := ha₁'.trans (iha ha₂ hΓ hσ ha₁'.right ha₂'.right)
    have ⟨_, hm⟩ := hβ₁'.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app _ _ : .prop :=
      .appDF hq hp hβ' ha' (hp.inst_congr ha')
    exact hT₁.symm.conv
      ((Defeq.quotIndDF hα₁' hr₁'' hβ₁' hf₁' ha₁' hres₁').symm.trans
        (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))
  | natLit hlu₁ =>
    cases h₂ with | natLit hlu₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    intro _ _ _ _ _ _ _ _ _ ht₁ _
    simpa only [Expr.natLit_instL, Expr.natLit_subst] using ht₁
  | @strLit k' _ str ηNat ηList ηChar ηOfNat ηOfList hN₁ hL₁ hC₁ hON₁ hOL₁ =>
    cases h₂ with | strLit hN₂ hL₂ hC₂ hON₂ hOL₂ =>
    cases Option.some.inj (hN₁.symm.trans hN₂)
    cases Option.some.inj (hL₁.symm.trans hL₂)
    cases Option.some.inj (hC₁.symm.trans hC₂)
    cases Option.some.inj (hON₁.symm.trans hON₂)
    cases Option.some.inj (hOL₁.symm.trans hOL₂)
    intro n Γ ls σ₁ σ₂ T₁ T₂ _ _ ht₁ _
    have hcl : ∀ (σ : Subst ζ ℓ k' n),
        Expr.subst σ (InstLevel.inst ls (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₀ k')) =
          Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := fun σ => by
      dsimp only [Expr.strLit, Expr.stringOfList]
      rw [Expr.instL_app, Expr.charList_instL]
      dsimp only [InstLevel.inst, Expr.instL, Expr.subst]
      rw [Expr.charList_subst, Fin.fun_vecEmpty]
    rw [hcl σ₁] at ht₁ ⊢
    rw [hcl σ₂]
    exact ht₁
  | proj hs₁ hi₁ hluU₁ hlu₁ hfi₁ hOK₁ _ ihe =>
    cases h₂ with | proj hs₂ hi₂ hluU₂ hlu₂ hfi₂ hOK₂ he₂ =>
    cases Option.some.inj (hluU₁.symm.trans hluU₂)
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    obtain rfl := hOK₁.ctorUnique ‹Fin _›
    have hfiEq : _ = _ := hfi₁.symm.trans hfi₂
    have hfieldEq : ∀ {a b : Nat} {x y : Fin a ⊕ Fin b},
        Sum.map Fin.val Fin.val x = Sum.map Fin.val Fin.val y → x = y := by
      intro a b x y hxy
      cases x <;> cases y <;> simp [Fin.ext_iff] at hxy ⊢ <;> exact hxy
    obtain rfl := hfieldEq hfiEq
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    rw [canonicalProjTerm_instL, canonicalProjTerm_subst] at ht₁ ht₂
    rw [canonicalProjTerm_instL, canonicalProjTerm_subst, canonicalProjTerm_instL, canonicalProjTerm_subst]
    exact canonicalProjTerm_coherent hE hΓ (hOK₁.instL ls) (hOK₂.instL ls) ht₁ ht₂
      fun h₁ h₂ => ihe he₂ hΓ hσ h₁ h₂
  | app _ _ ihf iha =>
    cases h₂ with | app hf₂ ha₂ =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨_, _, hf₁', ha₁', hT₁⟩ := ht₁.app_inv
    have ⟨_, _, hf₂', ha₂', _⟩ := ht₂.app_inv
    have hfg := ihf hf₂ hΓ hσ hf₁' hf₂'
    have hteq := Defeq.uniqTy hE hΓ hfg.right hf₂'
    have ⟨hdom, _⟩ := TypeEq.forallE_inj hE hΓ hteq
    have hab := iha ha₂ hΓ hσ ha₁' (hdom.symm.conv ha₂')
    have ⟨_, hpi⟩ := hf₁'.regular
    have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hpi.forallE_inv
    exact hT₁.symm.conv (Defeq.appDF ht ht' hfg hab (ht'.inst_congr hab))
  | lam _ _ iht ihb =>
    cases h₂ with | lam ht₂d hb₂d =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨_, hb₁', hchain₁⟩ := ht₁.lam_inv hΓ
    have ⟨_, hb₂', hchain₂⟩ := ht₂.lam_inv hΓ
    have ⟨_, hpi₁⟩ := hchain₁.right
    have ⟨_, hpi₂⟩ := hchain₂.right
    have ⟨ht₁'@⟨_, ht₁''⟩, _⟩ := hpi₁.forallE_inv
    have ⟨ht₂'@⟨_, ht₂''⟩, _⟩ := hpi₂.forallE_inv
    have hd : E[Γ] ⊢ _ ≡ _ typ := .ofDefEq (iht ht₂d hΓ hσ ht₁'' ht₂'')
    have hb₂'' := Defeq.snocConvTy hd.symm hb₂'
    have hb := ihb hb₂d (hΓ.snoc ht₁') (lift_both_typed_hyp hσ) hb₁' hb₂''
    have ⟨_, hdl⟩ := hd.sort_uniq hE hΓ
    have ⟨_, htb⟩ := hb₁'.regular
    have htb₂ := Defeq.snocConvTy hd htb
    have hb₂ := Defeq.snocConvTy hd hb
    exact hchain₁.symm.conv (Defeq.lamDF hdl htb htb₂ hb hb₂)
  | forallE _ _ iht ihb =>
    cases h₂ with | forallE ht₂d hb₂d =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨l₁, u₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
    have ⟨_, _, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂
    have hD := iht ht₂d hΓ hσ hD₁ hD₂
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨_, hD₁⟩
    have hB₂' := Defeq.snocConv hD.symm hB₂
    have hB := ihb hb₂d hΓ' (lift_both_typed_hyp hσ) hB₁ hB₂'
    exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConv hD hB))
  | @letE _ _ _ _ _ v₁ b₁ _ _ _ iht ihv ihb =>
    cases h₂ with | @letE _ _ _ _ _ v₂ b₂ ht₂d hv₂d hb₂d =>
    intro n Γ ls σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    dsimp only [InstLevel.inst, Expr.instL, Expr.subst] at ht₁ ht₂ ⊢
    have ⟨B₁, ⟨_, hty₁⟩, hval₁, hinst₁, hA₁⟩ := Defeq.letE_inv ht₁ hΓ
    have ⟨B₂, ⟨_, hty₂⟩, hval₂, hinst₂, _⟩ := Defeq.letE_inv ht₂ hΓ
    have hty := iht ht₂d hΓ hσ hty₁ hty₂
    have hval := ihv hv₂d hΓ hσ hval₁ hval₂
    have hval' := Defeq.retype hE hΓ hval hval₁
    set ev₁ := (v₁.instL ls).subst σ₁
    set ev₂ := (v₂.instL ls).subst σ₂
    have hσ' : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var (_ + 1)) (U₁ U₂ : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend σ₁ ev₁) v) : U₁ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend σ₂ ev₂) v) : U₂ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend σ₁ ev₁) v) ≡ Expr.wkLE hnp ((Subst.extend σ₂ ev₂) v) : U₁ := by
      intro p hnp Δ hΓΔ v U₁ U₂ hu₁ hu₂
      cases v using Fin.lastCases with
      | last =>
        simp only [Subst.extend_last] at hu₁ hu₂ ⊢
        exact Defeq.retype hE hΓΔ (Defeq.wkLE hnp Δ hval') hu₁
      | cast u =>
        simp only [Subst.extend_castSucc] at hu₁ hu₂ ⊢
        exact hσ p hnp Δ hΓΔ u U₁ U₂ hu₁ hu₂
    have hinst₁' : E[Γ] ⊢ (b₁.instL ls).subst (Subst.extend σ₁ ev₁) : B₁ := by
      simpa [Expr.inst_subst_lift] using hinst₁
    have hinst₂' : E[Γ] ⊢ (b₂.instL ls).subst (Subst.extend σ₂ ev₂) : B₂ := by
      simpa [Expr.inst_subst_lift] using hinst₂
    have hbody := ihb hb₂d hΓ hσ' hinst₁' hinst₂'
    have hzeta₁ := WHRed.zeta_defeq hE hΓ ht₁
    have hzeta₂ := WHRed.zeta_defeq hE hΓ ht₂
    have hbody' : E[Γ] ⊢ ((b₁.instL ls).subst σ₁.lift).inst ev₁ ≡ ((b₂.instL ls).subst σ₂.lift).inst ev₂ : T₁ := by
      rw [Expr.inst_subst_lift, Expr.inst_subst_lift]
      exact hA₁.symm.conv hbody
    exact hzeta₁.trans (hbody'.trans (Defeq.retype hE hΓ hzeta₂.symm hbody'.right))

private abbrev ValCoherentStmt {ζ : Sigs} (E : Env ζ) (v : Val) : Prop :=
  ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {r₁ r₂ T₁ T₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → Val.Rep E Γ v r₁ → Val.Rep E Γ v r₂ →
    E[Γ] ⊢ r₁ : T₁ → E[Γ] ⊢ r₂ : T₂ → E[Γ] ⊢ r₁ ≡ r₂ : T₁

private abbrev EnvCoherentStmt {ζ : Sigs} (E : Env ζ) (ρ : VEnv) : Prop :=
  ∀ {ℓ n ℓ₁ ℓ₂ k₁ k₂ : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ls₁ : Fin ℓ₁ → RawLevel ℓ} {ls₂ : Fin ℓ₂ → RawLevel ℓ}
    {σ₁ : Subst ζ ℓ k₁ n} {σ₂ : Subst ζ ℓ k₂ n},
    EnvRep E Γ ρ ls₁ σ₁ → EnvRep E Γ ρ ls₂ σ₂ →
    ∃ (hℓ : ℓ₁ = ℓ₂) (hk : k₁ = k₂),
      (∀ j : Fin ℓ₁, ls₁ j = ls₂ (j.cast hℓ)) ∧
      (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var k₁) (U₁ U₂ : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) : U₁ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ (v.cast hk)) : U₂ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) ≡ Expr.wkLE hnp (σ₂ (v.cast hk)) : U₁)

private abbrev VHeadCoherentStmt {ζ : Sigs} (E : Env ζ) (vh : VHead) : Prop :=
  ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {h₁ h₂ T₁ T₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → VHead.Rep E Γ vh h₁ → VHead.Rep E Γ vh h₂ →
    E[Γ] ⊢ h₁ : T₁ → E[Γ] ⊢ h₂ : T₂ → E[Γ] ⊢ h₁ ≡ h₂ : T₁

private theorem val_coherent_step {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (v : Val)
    (ihVal : ∀ w : Val, sizeOf w < sizeOf v → ValCoherentStmt E w)
    (ihEnv : ∀ ρ : VEnv, sizeOf ρ < sizeOf v → EnvCoherentStmt E ρ)
    (ihHead : ∀ vh : VHead, sizeOf vh < sizeOf v → VHeadCoherentStmt E vh) :
    ValCoherentStmt E v := by
  intro ℓ n Γ r₁ r₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
  cases v with
  | sort fl =>
    cases hr₁ with | sort hl₁ =>
    cases hr₂ with | sort hl₂ =>
    have hrl := hl₁.unique hl₂
    subst hrl
    exact ht₁
  | lam dom ρ body =>
    cases hr₁ with | @lam _ _ _ _ _ ls₁ _ _ _ hρ₁ hdom₁ hbody₁ =>
    cases hr₂ with | @lam _ _ _ _ _ ls₂ _ _ _ hρ₂ hdom₂ hbody₂ =>
    have ⟨hℓ, hk, hls, hσ⟩ := ihEnv ρ (by rw [Val.lam.sizeOf_spec]; omega) hρ₁ hρ₂
    subst hℓ hk
    simp only [Fin.cast_refl, id_eq] at hls hσ
    have hls' := funext hls
    subst hls'
    exact KExpr.Denotes.subst_coherent hE (.lam hdom₁ hbody₁) (.lam hdom₂ hbody₂) hΓ hσ
      (ls := fun j => ⟦ls₁ j⟧) ht₁ ht₂
  | pi dom ρ body =>
    cases hr₁ with | @pi _ _ _ _ _ ls₁ _ _ _ hρ₁ hdom₁ hbody₁ =>
    cases hr₂ with | @pi _ _ _ _ _ ls₂ _ _ _ hρ₂ hdom₂ hbody₂ =>
    have ⟨hℓ, hk, hls, hσ⟩ := ihEnv ρ (by rw [Val.pi.sizeOf_spec]; omega) hρ₁ hρ₂
    subst hℓ hk
    simp only [Fin.cast_refl, id_eq] at hls hσ
    have hls' := funext hls
    subst hls'
    exact KExpr.Denotes.subst_coherent hE (.forallE hdom₁ hbody₁) (.forallE hdom₂ hbody₂) hΓ hσ
      (ls := fun j => ⟦ls₁ j⟧) ht₁ ht₂
  | lamType dom ρ body =>
    cases hr₁ with | lamType hdom₁ hρ₁ hbody₁ hty₁ =>
    cases hr₂ with | lamType hdom₂ hρ₂ hbody₂ hty₂ =>
    have ⟨hℓ, hk, hls, hσ⟩ := ihEnv ρ (by rw [Val.lamType.sizeOf_spec]; omega) hρ₁ hρ₂
    subst hℓ hk
    simp only [Fin.cast_refl, id_eq] at hls hσ
    have hls' := funext hls
    subst hls'
    have ⟨l₁, u₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
    have ⟨_, _, hD₂, _, _⟩ := Defeq.forallE_ty_inv ht₂
    have hD := ihVal dom (by rw [Val.lamType.sizeOf_spec]; omega) hΓ hdom₁ hdom₂ hD₁ hD₂
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨_, hD₁⟩
    have hty₂' := Defeq.snocConv hD.symm hty₂
    have hbodyEq' := KExpr.Denotes.subst_coherent hE hbody₁ hbody₂ hΓ' (lift_both_typed_hyp hσ) hty₁ hty₂'
    have hBtyEq := Defeq.uniqTy hE hΓ' hbodyEq'.right hty₂'
    have ⟨u, hB⟩ := hBtyEq.sort_uniq hE hΓ'
    have hu := TypeEq.sort_inj hE hΓ' (Defeq.uniqTy hE hΓ' hB.left hB₁)
    subst hu
    exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConv hD hB))
  | neutral vh vsp =>
    cases hr₁ with | neutral hh₁ hlen₁ hsp₁ =>
    cases hr₂ with | neutral hh₂ hlen₂ hsp₂ =>
    exact applySpine_congr hE hΓ (hlen₁.symm.trans hlen₂)
      (fun h₁ h₂ => ihHead vh (by rw [Val.neutral.sizeOf_spec]; omega) hΓ hh₁ hh₂ h₁ h₂)
      (fun i hi₁ hi₂ {_ _} h₁ h₂ =>
        have hlt : sizeOf (vsp[i]'(hlen₁ ▸ hi₁)) < sizeOf vsp :=
          List.sizeOf_lt_of_mem (List.getElem_mem (hlen₁ ▸ hi₁))
        ihVal _ (by rw [Val.neutral.sizeOf_spec]; omega) hΓ
          (hsp₁ i (hlen₁ ▸ hi₁)) (hsp₂ i (hlen₁ ▸ hi₁)) h₁ h₂)
      ht₁ ht₂

private theorem env_coherent_step {ζ : Sigs} {E : Env ζ} (ρ : VEnv)
    (ihVal : ∀ w : Val, sizeOf w < sizeOf ρ → ValCoherentStmt E w) :
    EnvCoherentStmt E ρ := by
  intro ℓ n ℓ₁ ℓ₂ k₁ k₂ Γ ls₁ ls₂ σ₁ σ₂ h₁ h₂
  cases h₁ with | mk hls₁ hdls₁ hvs₁ hdvs₁ =>
  cases h₂ with | mk hls₂ hdls₂ hvs₂ hdvs₂ =>
  have hℓ : ℓ₁ = ℓ₂ := hls₁.symm.trans hls₂
  have hk : k₁ = k₂ := hvs₁.symm.trans hvs₂
  refine ⟨hℓ, hk, fun j => (hdls₁ j).unique (hdls₂ (j.cast hℓ)), fun p hnp Δ hΓΔ v U₁ U₂ hu₁ hu₂ => ?_⟩
  subst hℓ hk
  have hidx : k₁ - 1 - v.val < k₁ := by omega
  have hfin : (⟨k₁ - 1 - (k₁ - 1 - v.val), by omega⟩ : Var k₁) = v := Fin.ext (by dsimp; omega)
  have hr₁ := Val.Rep.wkLE hnp Δ (hfin ▸ hdvs₁ (k₁ - 1 - v.val) hidx)
  have hr₂ := Val.Rep.wkLE hnp Δ (hfin ▸ hdvs₂ (k₁ - 1 - v.val) hidx)
  have hlt := VEnv.sizeOf_mem_values (List.getElem_mem (show k₁ - 1 - v.val < ρ.values.length by omega))
  exact ihVal _ hlt hΓΔ hr₁ hr₂ hu₁ hu₂

private theorem vhead_coherent_step {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (vh : VHead)
    (ihVal : ∀ w : Val, sizeOf w < sizeOf vh → ValCoherentStmt E w) :
    VHeadCoherentStmt E vh := by
  intro ℓ n Γ h₁ h₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
  cases vh with
  | var lvl =>
    cases hr₁; cases hr₂; exact ht₁
  | const pos fls =>
    cases hr₁ with | const hlu₁ hls₁ hdls₁ =>
    cases hr₂ with | const hlu₂ hls₂ hdls₂ =>
    have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
    cases hpair
    have heq := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst heq; exact ht₁
  | head h =>
    cases hr₁ with | head hd₁ =>
    cases hr₂ with | head hd₂ =>
    rw [hd₁.unique hd₂] at ht₁ ⊢
    exact ht₁
  | structProj pos s f fls vps vmaj =>
    cases hr₁ with | structProj hs₁ _ hst₁ hf₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hdmaj₁ =>
    cases hr₂ with | structProj hs₂ _ hst₂ hf₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hdmaj₂ =>
    have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
    cases hpair
    obtain rfl := hst₁.ctor_unique ‹Fin _›
    have hleq := funext fun j => (hdls₁ j).unique (hdls₂ j)
    subst hleq
    rw [hst₁.projTerm_eq_recr] at ht₁
    rw [hst₂.projTerm_eq_recr] at ht₂
    have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv ht₁
    have ⟨_, _, _, _, _, _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv ht₂
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p =>
      have hlt : sizeOf (vps[p.val]'(hps₁.symm ▸ p.isLt)) < sizeOf vps :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      (hps₁' p).trans (ihVal _ (by rw [VHead.structProj.sizeOf_spec]; omega) hΓ
        (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right)
    have hind : is₁' = hst₁.indices := funext hst₁.no_indices.elim
    rw [Inductive.sortType_inl, hind] at hmaj₁'
    have hmaj' := hmaj₁'.trans (ihVal vmaj (by rw [VHead.structProj.sizeOf_spec]; omega) hΓ
      hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right)
    have hleft := hst₁.projTerm_congr (hE.inductiveWF _) ⟨f, hf₁⟩ hps₁' hmaj₁'
    have hright := hst₁.projTerm_congr (hE.inductiveWF _) ⟨f, hf₁⟩ hps' hmaj'
    rw [← hst₁.projTerm_eq_recr] at ht₁
    exact Defeq.retype hE hΓ (hleft.symm.trans hright) ht₁
  | natLit natPos num =>
    cases hr₁ with | natLit hlu₁ =>
    cases hr₂ with | natLit hlu₂ =>
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    exact ht₁
  | strLit sp str =>
    cases hr₁ with | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
    cases hr₂ with | strLit hN₂ hL₂ hC₂ hON₂ hOL₂ =>
    cases Option.some.inj (hN₁.symm.trans hN₂)
    cases Option.some.inj (hL₁.symm.trans hL₂)
    cases Option.some.inj (hC₁.symm.trans hC₂)
    cases Option.some.inj (hON₁.symm.trans hON₂)
    cases Option.some.inj (hOL₁.symm.trans hOL₂)
    exact ht₁
  | proj punitPos pos s fieldIdxNat vmaj =>
    cases hr₁ with | proj hs₁ hi₁ hluU₁ hlu₁ hfi₁ hOK₁ hdmaj₁ =>
    cases hr₂ with | proj hs₂ hi₂ hluU₂ hlu₂ hfi₂ hOK₂ hdmaj₂ =>
    cases Option.some.inj (hluU₁.symm.trans hluU₂)
    cases Option.some.inj (hlu₁.symm.trans hlu₂)
    obtain rfl := hOK₁.ctorUnique ‹Fin _›
    have hfieldEq : ∀ {a b : Nat} {x y : Fin a ⊕ Fin b},
        Sum.map Fin.val Fin.val x = Sum.map Fin.val Fin.val y → x = y := by
      intro a b x y hxy
      cases x <;> cases y <;> simp [Fin.ext_iff] at hxy ⊢ <;> exact hxy
    obtain rfl := hfieldEq (hfi₁.symm.trans hfi₂)
    exact canonicalProjTerm_coherent hE hΓ hOK₁ hOK₂ ht₁ ht₂
      fun h₁' h₂' => ihVal vmaj (by rw [VHead.proj.sizeOf_spec]; omega) hΓ hdmaj₁ hdmaj₂ h₁' h₂'

private theorem coherent_by_size {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) :
    ∀ k : Nat,
      (∀ v : Val, sizeOf v = k → ValCoherentStmt E v) ∧
      (∀ ρ : VEnv, sizeOf ρ = k → EnvCoherentStmt E ρ) ∧
      (∀ vh : VHead, sizeOf vh = k → VHeadCoherentStmt E vh) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      exact val_coherent_step hE v
        (fun w hw => (ih (sizeOf w) (hv ▸ hw)).1 w rfl)
        (fun ρ hρ => (ih (sizeOf ρ) (hv ▸ hρ)).2.1 ρ rfl)
        (fun vh hvh => (ih (sizeOf vh) (hv ▸ hvh)).2.2 vh rfl)
    · intro ρ hρ
      exact env_coherent_step ρ (fun w hw => (ih (sizeOf w) (hρ ▸ hw)).1 w rfl)
    · intro vh hvh
      exact vhead_coherent_step hE vh (fun w hw => (ih (sizeOf w) (hvh ▸ hw)).1 w rfl)

/-- Coherence of two well-typed representatives of the same runtime value `v : Val` in one `E` and `Γ`.
This justifies syntactic identity shortcuts (`v₁ == v₂`) on pure values; caching positive equalities
between distinct values separately requires a certified producer invariant (Stage 3). -/
theorem Val.Rep.coherent {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (hE : EnvWF E)
    {v : Val} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {r₁ r₂ T₁ T₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hr₁ : Val.Rep E Γ v r₁) (hr₂ : Val.Rep E Γ v r₂)
    (ht₁ : E[Γ] ⊢ r₁ : T₁) (ht₂ : E[Γ] ⊢ r₂ : T₂) : E[Γ] ⊢ r₁ ≡ r₂ : T₁ :=
  (coherent_by_size hE (sizeOf v)).1 v rfl hΓ hr₁ hr₂ ht₁ ht₂

theorem EnvRep.coherent {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (hE : EnvWF E)
    {ρ : VEnv} {n ℓ₁ ℓ₂ k₁ k₂ : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ls₁ : Fin ℓ₁ → RawLevel ℓ} {ls₂ : Fin ℓ₂ → RawLevel ℓ}
    {σ₁ : Subst ζ ℓ k₁ n} {σ₂ : Subst ζ ℓ k₂ n}
    (h₁ : EnvRep E Γ ρ ls₁ σ₁) (h₂ : EnvRep E Γ ρ ls₂ σ₂) :
    ∃ (hℓ : ℓ₁ = ℓ₂) (hk : k₁ = k₂),
      (∀ j : Fin ℓ₁, ls₁ j = ls₂ (j.cast hℓ)) ∧
      (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var k₁) (U₁ U₂ : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) : U₁ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ (v.cast hk)) : U₂ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) ≡ Expr.wkLE hnp (σ₂ (v.cast hk)) : U₁) :=
  (coherent_by_size hE (sizeOf ρ)).2.1 ρ rfl h₁ h₂

theorem VHead.Rep.coherent {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (hE : EnvWF E)
    {vh : VHead} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {h₁ h₂ T₁ T₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hr₁ : VHead.Rep E Γ vh h₁) (hr₂ : VHead.Rep E Γ vh h₂)
    (ht₁ : E[Γ] ⊢ h₁ : T₁) (ht₂ : E[Γ] ⊢ h₂ : T₂) : E[Γ] ⊢ h₁ ≡ h₂ : T₁ :=
  (coherent_by_size hE (sizeOf vh)).2.2 vh rfl hΓ hr₁ hr₂ ht₁ ht₂

end Metalean.Checker.Value
