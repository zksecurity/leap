/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.SetSemantics.Soundness
public import Metalean.SetSemantics.Consistency.NestedInductive
import Metalean.Syntax.Inductive.LargeElimination
import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Typing.Map
import Metalean.Typing.InstLevel

/-!
# Standalone `Prop`-level Induction Principle from `Inductive.PublicSound`

Proves `Inductive.PublicSound.propInd` as a standalone lemma on top of `SemRules.recr` at
`l = .zero`, with zero edits to `Inductive.PublicSound`. Any modeled inductive block
(ordinary or nested, at any ground level instantiation `ls`) supports induction for an
arbitrary semantic predicate family `R : (t : ι.SortIdx) → Slots (ι.allNindices t) → ZFSet → Prop`.
-/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

private theorem ctx_map_comp {ζ₁ ζ₂ ζ₃ : Sigs} {ℓ a b : Nat}
    (f : ζ₁ ⟶ ζ₂) (g : ζ₂ ⟶ ζ₃) (Δ : Ctx ζ₁ ℓ a b) :
    (Δ.map f).map g = Δ.map (f ≫ g) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact congrArg₂ Tele.snoc ih (((Expr.functor ℓ _).map_comp_apply f g t).symm)

private theorem denote_wkN_append {ζ : Sigs} {ℓ a k : Nat}
    {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
    (γ : Slots.{u} a) (vs : Slots.{u} k) (e : Expr ζ ℓ a) :
    ε[ν; Fin.append γ vs]⟦e.wkN k⟧ = ε[ν; γ]⟦e⟧ := by
  rw [Expr.denote_wkN]
  congr 1; funext x; exact Fin.append_left γ vs x

private theorem SemTele.lam_const_empty {a b : Nat} (Δ : SemTele.{u} a b) (γ : Slots.{u} a) :
    SemTele.lam (fun _ => ∅) Δ γ = ∅ := by
  induction Δ with
  | nil => rfl
  | snoc Δ domain ih =>
    change SemTele.lam (fun curr => Aczel.lam (domain curr) (fun _ => ∅)) Δ γ = ∅
    have hfun : (fun curr => Aczel.lam (domain curr) (fun _ => ∅)) = fun _ => ∅ :=
      funext fun curr => Aczel.lam_eq_empty fun _ _ => rfl
    rw [hfun]
    exact ih

private theorem subst_liftN_var {ζ : Sigs} {ℓ a : Nat} :
    ∀ (k : Nat), Subst.liftN (Expr.var : Subst ζ ℓ a a) k = Subst.id
  | 0 => rfl
  | k + 1 => by
    change (Subst.liftN (Expr.var : Subst ζ ℓ a a) k).lift = Subst.id
    rw [subst_liftN_var k]
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift, Subst.id, Expr.wk]

private theorem ctx_substN_id {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN Expr.var k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.substN Expr.var k Δ) (t.subst (Subst.liftN Expr.var k)) = Tele.snoc Δ t
    rw [ih, subst_liftN_var, Expr.subst_id]

private theorem ctx_proj_substN {ζ : Sigs} {ℓ a b k : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + k)) (f : Fin k) :
    (Ctx.substN σ k Δ).proj f = (Δ.proj f).subst (Subst.liftN σ f.val) := by
  induction Δ using Tele.addInduction with
  | nil => exact f.elim0
  | snoc k Δ t ih =>
    cases f using Fin.lastCases with
    | last => simp [Ctx.substN]
    | cast f => simpa [Ctx.substN] using ih f

private theorem ctx_denote_append {ζ : Sigs} {ℓ a b c : Nat}
    (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    (Δ : Ctx ζ ℓ a b) (Θ : Ctx ζ ℓ b c) :
    Ctx.denote ε ν (Δ ++ Θ) = Ctx.denote ε ν Δ ++ Ctx.denote ε ν Θ := by
  induction Θ with
  | nil => rfl
  | snoc Θ t ih => exact congrArg (Tele.snoc · _) ih

private theorem ctx_ofTypes_proj {ζ : Sigs} {ℓ a : Nat} :
    ∀ {k : Nat} (types : Fin k → Expr ζ ℓ a) (f : Fin k),
      (Ctx.ofTypes types).proj f = (types f).wkN f.val
  | 0, _, f => f.elim0
  | k + 1, types, f => by
    cases f using Fin.lastCases with
    | last => simp [Ctx.ofTypes]
    | cast f => simpa [Ctx.ofTypes] using ctx_ofTypes_proj (fun g => types g.castSucc) f

private theorem expr_instSelf_liftSelf_map {ζ₁ ζ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (pre₁ : ζ₁.snoc sig₀ ⟶ ζ) (η : Head ζ sig₀) (hη : η = Head.here.map pre₁)
    (e : Expr (ζ₁.snoc sig₀) ℓ n) :
    (e.mapHead (((Sigs.Prefix.step (sig := sig₀) .refl) ≫ pre₁).toHeadRen.liftSelf sig₀)).instSelf η =
      e.map pre₁ := by
  rw [hη]
  exact Expr.instSelf_prefix_liftSelf (pre₀ := pre₁) e

private theorem ctx_instSelf_liftSelf_map {ζ₁ ζ : Sigs} {sig₀ : Sig} {ℓ a b : Nat}
    (pre₁ : ζ₁.snoc sig₀ ⟶ ζ) (η : Head ζ sig₀) (hη : η = Head.here.map pre₁)
    (Δ : Ctx (ζ₁.snoc sig₀) ℓ a b) :
    (Δ.mapHead (((Sigs.Prefix.step (sig := sig₀) .refl) ≫ pre₁).toHeadRen.liftSelf sig₀)).instSelf η =
      Δ.map pre₁ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact congrArg₂ Tele.snoc ih (expr_instSelf_liftSelf_map pre₁ η hη t)

private theorem reachable_append_iff {a b c : Nat} {reach : Slots.{u} a → Prop}
    {Δ : SemTele.{u} a b} {Θ : SemTele.{u} b c} {γ : Slots.{u} c} :
    Reachable reach (Δ ++ Θ) γ ↔
      Reachable reach Δ (fun v => γ (v.castLE Θ.le)) ∧
      Reachable (· = fun v => γ (v.castLE Θ.le)) Θ γ := by
  constructor
  · intro h
    refine ⟨Reachable.base (Reachable.of_append h), ?_⟩
    induction Θ with
    | nil => exact .nil (by funext v; rfl)
    | snoc Θ dom ih =>
      have .snoc hprev hlast := h
      exact .snoc (ih hprev) hlast
  · rintro ⟨hΔ, hΘ⟩
    induction Θ with
    | nil =>
      have .nil hbase := hΘ
      exact hΔ
    | snoc Θ dom ih =>
      have .snoc hprev hlast := hΘ
      exact .snoc (ih hΔ hprev) hlast

private theorem reachable_ofTypes_iff {ζ : Sigs} {ℓ a k : Nat}
    {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
    {types : Fin k → Expr ζ ℓ a} {γ : Slots.{u} a} {vs : Slots.{u} k} :
    Reachable (· = γ) (Ctx.denote ε ν (Ctx.ofTypes types)) (Fin.append γ vs) ↔
      ∀ f : Fin k, vs f ∈ ε[ν; γ]⟦types f⟧ := by
  rw [Realizes.denote.reachable_iff]
  constructor
  · rintro ⟨_, hmem⟩ f
    have hf := hmem (Fin.natAdd a f) (Nat.le_add_right a f.val)
    rw [Fin.append_right] at hf
    have hent : (Ctx.ofTypes types).entry (Nat.le_add_right a f.val) (Fin.natAdd a f).isLt =
        (types f).wkN f.val := by
      have hproj := Ctx.proj_eq_entry (Γ := Ctx.ofTypes types) f
      rw [ctx_ofTypes_proj] at hproj
      exact hproj.symm
    rw [hent, Expr.denote_wkN] at hf
    have hbase : (fun x : Fin a => Fin.append γ vs ((x.castAdd f.val).castLE (Fin.natAdd a f).isLt.le)) = γ := by
      funext x; simp
    simpa [hbase] using hf
  · intro h
    refine ⟨by funext x; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left x => exact (Nat.not_le_of_gt x.isLt hv).elim
    | right f =>
      have hent : (Ctx.ofTypes types).entry hv (Fin.natAdd a f).isLt = (types f).wkN f.val := by
        have hproj := Ctx.proj_eq_entry (Γ := Ctx.ofTypes types) f
        rw [ctx_ofTypes_proj] at hproj
        exact hproj.symm
      rw [Fin.append_right, hent, Expr.denote_wkN]
      have hbase : (fun x : Fin a => Fin.append γ vs ((x.castAdd f.val).castLE (Fin.natAdd a f).isLt.le)) = γ := by
        funext x; simp
      simpa [hbase] using h f

theorem reachable_substN_iff {ζ : Sigs} {ℓ a n k : Nat}
    {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
    {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a n}
    {γ : Slots.{u} n} {δ : Slots.{u} a} {vs : Slots.{u} k}
    (hσ : ∀ v, ε[ν; γ]⟦σ v⟧ = δ v) :
    Reachable (· = γ) (Ctx.denote ε ν (Ctx.substN σ k Δ)) (Fin.append γ vs) ↔
      Reachable (· = δ) (Ctx.denote ε ν Δ) (Fin.append δ vs) := by
  have hreal : Realizes ε ν (· = γ) (Ctx.substN σ k Δ) ((Ctx.denote ε ν Δ).pull (fun _ => δ) k) :=
    Realizes.denote.pull σ (fun _ => δ) (fun _ _ => rfl) fun cur hcur v => hcur ▸ hσ v
  constructor
  · intro h
    have hpull := Reachable.of_denote hreal rfl h
    simpa [Slots.pull] using Reachable.pull hpull (reach := (· = δ)) (fun _ _ => rfl)
  · intro h
    have h1 := (Realizes.denote.reachable_iff (Fin.append δ vs)).mp h
    refine (Realizes.denote.reachable_iff (Fin.append γ vs)).mpr ⟨by funext x; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left x => exact (Nat.not_le_of_gt x.isLt hv).elim
    | right f =>
      have hf := h1.2 (Fin.natAdd a f) (Nat.le_add_right a f.val)
      rw [← Ctx.proj_eq_entry] at hf ⊢
      rw [ctx_proj_substN, Expr.denote_subst, Expr.denote_substLiftN]
      have hsub : (Fin.append (fun p => ε[ν; fun y => Fin.append γ vs ((y.castAdd f.val).castLE (Fin.natAdd n f).isLt.le)]⟦σ p⟧)
            (fun g : Fin f.val => Fin.append γ vs ((Fin.natAdd n g).castLE (Fin.natAdd n f).isLt.le))) =
          (fun x : Fin (a + f.val) => Fin.append δ vs (x.castLE (Fin.natAdd a f).isLt.le)) := by
        funext x
        cases x using Fin.addCases with
        | left p =>
          have hγp : (fun y : Fin n => Fin.append γ vs ((y.castAdd f.val).castLE (Fin.natAdd n f).isLt.le)) = γ := by
            funext y; simp
          simp only [Fin.append_left, hγp, hσ p]
          symm
          exact Fin.append_left δ vs p
        | right g => simp
      rw [Fin.append_right] at hf ⊢
      rwa [hsub]

private theorem semCtx_append_iff_reachable {ζ : Sigs} {a b : Nat}
    {ε : Atom ζ 0 → ZFSet.{u}}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + b)}
    {γ : Slots.{u} a} {vs : Slots.{u} b} :
    ε[![]] ⊨ Fin.append γ vs : (Γ ++ Δ) ↔
      ε[![]] ⊨ γ : Γ ∧ Reachable (· = γ) (Ctx.denote ε ![] Δ) (Fin.append γ vs) := by
  rw [SemCtx.append_iff, Realizes.denote.reachable_iff]
  constructor
  · rintro ⟨hΓ, hΔ⟩
    refine ⟨hΓ, by funext x; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left x => exact (Nat.not_le_of_gt x.isLt hv).elim
    | right f =>
      have hf := hΔ f
      rw [Fin.append_right, ← Ctx.proj_eq_entry]
      have hsub : (fun x : Fin (a + f.val) => Fin.append γ vs (x.castLE (Fin.natAdd a f).isLt.le)) =
          Fin.append γ (fun g : Fin f.val => vs (g.castLE f.isLt.le)) := by
        funext x; cases x using Fin.addCases <;> simp
      simpa [hsub] using hf
  · rintro ⟨hΓ, _, hΔ⟩
    refine ⟨hΓ, fun f => ?_⟩
    have hf := hΔ (Fin.natAdd a f) (Nat.le_add_right a f.val)
    rw [Fin.append_right, ← Ctx.proj_eq_entry] at hf
    have hsub : (fun x : Fin (a + f.val) => Fin.append γ vs (x.castLE (Fin.natAdd a f).isLt.le)) =
        Fin.append γ (fun g : Fin f.val => vs (g.castLE f.isLt.le)) := by
      funext x; cases x using Fin.addCases <;> simp
    simpa [hsub] using hf

theorem reachable_fieldTele_iff {ζ : Sigs} {E : Env ζ}
    {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {s₀ : Fin ι.nsorts} {c : Fin (ι.nctors s₀)}
    {n : Nat} {γ : Slots.{u} n} {ps : Fin ι.nparams → Expr ζ 0 n}
    {vps : Slots.{u} ι.nparams} (hvps : ε[![]] ⊨ vps : (E.get η).block.params{ls})
    (hps : ∀ p, ε[γ]⟦ps p⟧ = vps p)
    {vfds : Slots.{u} (ι.ctors s₀ c).nfields}
    {vrecFds : Slots.{u} (ι.ctors s₀ c).nrecFields} :
    Reachable (· = γ)
      (Ctx.denote ε ![] (((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls ps))
      (Fin.append (Fin.append γ vfds) vrecFds) ↔
      ε[![]] ⊨ Fin.append vps vfds : ((E.get η).block.params ++ ((E.get η).block.ctors s₀ c).ordinaryTele){ls} ∧
      (∀ r, vrecFds r ∈ ε[Fin.append vps vfds]⟦
        (((E.get η).block.ctors s₀ c).recursive r).instantiatedType (E.get η).block η ls
          (fun p => .var (p.castAdd _)) Subst.id⟧) := by
  let I := (E.get η).block
  rw [Ctor.fieldTele, ctx_denote_append, reachable_append_iff]
  have hpref : (fun v : Fin (n + (ι.ctors s₀ c).nfields) =>
      Fin.append (Fin.append γ vfds) vrecFds (v.castLE (Nat.le_add_right _ _))) = Fin.append γ vfds := by
    funext v; exact Fin.append_left (Fin.append γ vfds) vrecFds v
  rw [hpref]
  unfold Ctor.ordinaryFieldTele Ctor.ordinaryFieldTeleAux Ctor.recursiveFieldTeleAux
  rw [reachable_substN_iff (δ := vps) hps, reachable_ofTypes_iff,
    Ctx.instL_append, semCtx_append_iff_reachable]
  have hrec_eq : ∀ r,
      ε[Fin.append γ vfds]⟦((I.ctors s₀ c).recursive (r.castLE le_rfl)).instantiatedType I η ls
        (fun i => (ps i).wkN (ι.ctors s₀ c).nfields)
        (Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0))⟧ =
      ε[Fin.append vps vfds]⟦((I.ctors s₀ c).recursive r).instantiatedType I η ls
        (fun p => .var (p.castAdd _)) Subst.id⟧ := fun r => by
    have hsub : (((I.ctors s₀ c).recursive r).instantiatedType I η ls
        (fun p => .var (p.castAdd _)) Subst.id).subst
        (Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0)) =
        ((I.ctors s₀ c).recursive r).instantiatedType I η ls
          (fun i => (ps i).wkN (ι.ctors s₀ c).nfields)
          (Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0)) := by
      rw [RecField.instantiatedType_subst]
      congr 1; funext p; simp
    have hden := Expr.denote_subst (ε := ε) (ν := ![]) (Fin.append γ vfds)
      (Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0))
      (((I.ctors s₀ c).recursive r).instantiatedType I η ls (fun p => .var (p.castAdd _)) Subst.id)
    rw [hsub] at hden
    have harg : (fun v => ε[Fin.append γ vfds]⟦
        Fin.append (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0) v⟧) =
        Fin.append vps vfds := by
      funext v; cases v using Fin.addCases with
      | left p => simp [Expr.denote_wkN, hps p]
      | right f => simp [Expr.boundVars, Expr.denote]
    rw [harg] at hden
    simpa [Fin.castLE_refl] using hden
  constructor
  · rintro ⟨hord, hrec⟩
    exact ⟨⟨hvps, hord⟩, fun r => (hrec_eq r) ▸ hrec r⟩
  · rintro ⟨⟨_, hord⟩, hrec⟩
    exact ⟨hord, fun r => (hrec_eq r).symm ▸ hrec r⟩

private theorem reachable_allIndexTele_inl_iff {ζ : Sigs} {E : Env ζ}
    {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {s₀ : Fin ι.nsorts}
    {vps : Slots.{u} ι.nparams} {vis : Slots.{u} (ι.nindices s₀)} :
    Reachable (· = vps) (Ctx.denote ε ![] (E.allIndexTele η ls (.inl s₀) .var)) (Fin.append vps vis) ↔
      ∀ i : Fin (ι.nindices s₀),
        vis i ∈ ε[Fin.append vps vis]⟦(E.get η).block.indexType ls s₀
          (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i⟧ := by
  rw [Env.allIndexTele_inl, Inductive.indexTele, ctx_substN_id, Realizes.denote.reachable_iff]
  constructor
  · rintro ⟨_, hmem⟩ i
    have hi := hmem (Fin.natAdd ι.nparams i) (Nat.le_add_right _ _)
    rw [Fin.append_right, ← Ctx.proj_eq_entry, ← Ctx.proj_instL] at hi
    rw [Inductive.indexType, Expr.denote_subst]
    have hsub : (fun v : Fin (ι.nparams + i.val) =>
        ε[Fin.append vps vis]⟦Fin.append (fun p => .var (p.castAdd _))
          (fun prev : Fin i.val => .var (Fin.natAdd _ (prev.castLE i.isLt.le))) v⟧) =
        (fun x : Fin (ι.nparams + i.val) => Fin.append vps vis (x.castLE (Fin.natAdd ι.nparams i).isLt.le)) := by
      funext v; cases v using Fin.addCases <;> simp [Expr.denote]
    rwa [hsub]
  · intro h
    refine ⟨by funext x; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left x => exact (Nat.not_le_of_gt x.isLt hv).elim
    | right i =>
      have hi := h i
      rw [Inductive.indexType, Expr.denote_subst] at hi
      rw [Fin.append_right, ← Ctx.proj_eq_entry, ← Ctx.proj_instL]
      have hsub : (fun v : Fin (ι.nparams + i.val) =>
          ε[Fin.append vps vis]⟦Fin.append (fun p => .var (p.castAdd _))
            (fun prev : Fin i.val => .var (Fin.natAdd _ (prev.castLE i.isLt.le))) v⟧) =
          (fun x : Fin (ι.nparams + i.val) => Fin.append vps vis (x.castLE (Fin.natAdd ι.nparams i).isLt.le)) := by
        funext v; cases v using Fin.addCases <;> simp [Expr.denote]
      rwa [hsub] at hi

theorem reachable_allIndexTele_iff {ζ : Sigs} {E : Env ζ}
    {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {t : ι.SortIdx}
    {vps : Slots.{u} ι.nparams} {vis : Slots.{u} (ι.allNindices t)} :
    Reachable (· = vps) (Ctx.denote ε ![] (E.allIndexTele η ls t .var)) (Fin.append vps vis) ↔
      ∀ i : Fin (ι.allNindices t),
        vis i ∈ ε[Fin.append vps vis]⟦E.allIndexType η ls t
          (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i⟧ := by
  cases t with
  | inl s₀ => exact reachable_allIndexTele_inl_iff
  | inr a =>
    let I := (E.get η).block
    let aux := I.auxSorts a
    let I_a := (E.get aux.head).block
    let ls_a := I.auxLevels a ls
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ε[vps]⟦I.auxParams η a ls .var q⟧
    have hgen : ∀ (k : Nat) (hk : aux.containerSig.nindices aux.sort = k) (vis' : Slots.{u} k),
        Reachable (· = vps)
          (Ctx.denote ε ![] (Tele.castEnd (b' := ι.nparams + k) (by rw [hk])
            (I_a.indexTele ls_a aux.sort (I.auxParams η a ls .var))))
          (Fin.append vps vis') ↔
        ∀ i : Fin k,
          vis' i ∈ ε[Fin.append vps vis']⟦I_a.indexType ls_a aux.sort
            (I.auxParams η a ls (fun p => .var (p.castAdd k)))
            (fun j => .var (Fin.natAdd ι.nparams (j.cast hk)))
            (i.cast hk.symm)⟧ := by
      rintro _ rfl vis'
      rw [Tele.castEnd_rfl, Inductive.indexTele]
      rw [reachable_substN_iff (δ := vps_a) (hσ := fun q => rfl)]
      rw [show Ctx.denote ε ![] ((I_a.indices aux.sort){ls_a}) =
          Ctx.denote ε ![] (E.allIndexTele aux.head ls_a (.inl aux.sort) .var) from by
        rw [Env.allIndexTele_inl, Inductive.indexTele, ctx_substN_id]]
      rw [reachable_allIndexTele_inl_iff]
      have hsub_eq : ∀ (i : Fin (aux.containerSig.nindices aux.sort)),
          ε[Fin.append vps_a vis']⟦I_a.indexType ls_a aux.sort
            (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i⟧ =
          ε[Fin.append vps vis']⟦I_a.indexType ls_a aux.sort
            (I.auxParams η a ls (fun p => .var (p.castAdd _)))
            (fun j => .var (Fin.natAdd ι.nparams j)) i⟧ := fun i => by
        rw [Inductive.indexType, Inductive.indexType, Expr.denote_subst, Expr.denote_subst]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q =>
          simp only [Fin.append_left, Expr.denote, vps_a, Inductive.auxParams, Expr.denote_subst]
        | right g => simp [Expr.denote]
      exact ⟨fun h i => (hsub_eq i) ▸ h i, fun h i => (hsub_eq i).symm ▸ h i⟩
    simpa [Env.allIndexTele, Env.allIndexType, I, aux, I_a, ls_a] using hgen (ι.auxNindices a) aux.nindices_eq vis

open Classical in
private theorem propInd_case_inl {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ι : IndSig}
    {I₁ : Inductive ζ₁ ι} (pre₁ : (E₁.snoc (.inductive I₁)).as ⟶ E.as)
    (m : Env.Model.{u} E) (hE : EnvWF E) (hI₁ : InductiveBlockWF E₁ I₁)
    (η : Head ζ (.inductive ι)) (hη_eq : η = Head.map pre₁.sigs .here)
    (hI_eq : (E.get η).block = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (hvps : m.atoms[![]] ⊨ vps : (E.get η).block.params{ls})
    (R : (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} → Prop)
    (vms : ι.SortIdx → ZFSet.{u})
    (hvms_app : ∀ (t : ι.SortIdx) (vis' : Slots.{u} (ι.allNindices t)) (v' : ZFSet.{u}),
      Reachable (· = vps) (Ctx.denote m.atoms ![] (E.allIndexTele η ls t .var)) (Fin.append vps vis') →
      v' ∈ m.atoms[Fin.append vps vis']⟦(E.get η).block.sortType η t ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ →
      Aczel.app (Aczel.apps (vms t) vis') v' = (if R t vis' v' then verum else falsum))
    {n : Nat} (γ : Slots.{u} n)
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : ι.SortIdx → Expr ζ 0 n)
    (hps_val : ∀ p, m.atoms[γ]⟦ps p⟧ = vps p)
    (hms_val : ∀ t, m.atoms[γ]⟦ms t⟧ = vms t)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (hPrim : ∀ (vfds : Slots.{u} (ι.ctors s₀ c).nfields)
      (vrecFds : Slots.{u} (ι.ctors s₀ c).nrecFields),
      let I := (E.get η).block
      m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s₀ c).ordinaryTele){ls} →
      (∀ r, vrecFds r ∈ m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).recursive r).instantiatedType I η ls
          (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (r : Fin (ι.ctors s₀ c).nrecFields)
         (vd : Slots.{u} ((ι.ctors s₀ c).recursiveArity r)),
        m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
          (I.params ++ (I.ctors s₀ c).ordinaryTele ++ ((I.ctors s₀ c).recursive r).tele){ls} →
        R ((ι.ctors s₀ c).recursiveTarget r)
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦((((I.ctors s₀ c).recursive r).indices i).instSelf η){ls}⟧)
          (Aczel.apps (vrecFds r) vd)) →
      R (.inl s₀)
        (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).targetIndices i){ls}⟧)
        (m.atoms (.ctor η s₀ c ls vps vfds vrecFds)))
    (δ : Slots.{u} (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields))
    (hδ : Reachable (· = γ) (Ctx.denote m.atoms ![] (E.allCaseTele η ls ps ms (.inl s₀) c)) δ) :
    ∅ ∈ m.atoms[δ]⟦E.allCaseType η ls ps ms (.inl s₀) c⟧ := by
  classical
  let ε := m.atoms
  let I := (E.get η).block
  have hI_eq : I = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs) := hI_eq
  have hps_val : ∀ p, ε[γ]⟦ps p⟧ = vps p := hps_val
  have hms_val : ∀ t, ε[γ]⟦ms t⟧ = vms t := hms_val
  have hsoundE {k : Nat} {Γ : Ctx ζ 0 0 k} {e₁ e₂ t : Expr ζ 0 k}
      (hd : Defeq E Γ e₁ e₂ t) : ∀ δ' : Slots.{u} k, ε[![]] ⊨ δ' : Γ → ε[δ'] ⊨ e₁ ≡ e₂ : t :=
    soundness m.semDecls m.semDeclRules hE hd
  let vfds : Slots.{u} (ι.ctors s₀ c).nfields :=
    fun f => δ (((Fin.natAdd n f).castAdd (ι.ctors s₀ c).nrecFields).castAdd (ι.ctors s₀ c).nrecFields)
  let vrecFds : Slots.{u} (ι.ctors s₀ c).nrecFields :=
    fun r => δ ((Fin.natAdd (n + (ι.ctors s₀ c).nfields) r).castAdd (ι.ctors s₀ c).nrecFields)
  let vihs : Slots.{u} (ι.ctors s₀ c).nrecFields :=
    fun f => δ (Fin.natAdd (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) f)
  have hδ_eq : δ = Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs := by
    have hbase : (fun x : Fin n => δ (x.castLE (Ctx.denote ε ![] (E.allCaseTele η ls ps ms (.inl s₀) c)).le)) = γ :=
      Reachable.base (reach := (· = γ)) hδ
    funext x
    cases x using Fin.addCases with
    | right f => rw [Fin.append_right]
    | left x =>
      rw [Fin.append_left]
      cases x using Fin.addCases with
      | right r => rw [Fin.append_right]
      | left x =>
        rw [Fin.append_left]
        cases x using Fin.addCases with
        | right f => rw [Fin.append_right]
        | left x =>
          rw [Fin.append_left]
          exact congrFun hbase x
  rw [hδ_eq] at hδ ⊢
  have hsplit : Reachable (· = γ) (Ctx.denote ε ![] (E.allFieldTele η ls ps (.inl s₀) c))
        (Fin.append (Fin.append γ vfds) vrecFds) ∧
      Reachable (· = Fin.append (Fin.append γ vfds) vrecFds)
        (Ctx.denote ε ![] (E.allIhTele η ls ps ms (.inl s₀) c))
        (Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs) := by
    rw [Env.allCaseTele, ctx_denote_append, reachable_append_iff] at hδ
    have hpref : (fun v : Fin (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) =>
        Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs
          (v.castLE (Ctx.denote ε ![] (E.allIhTele η ls ps ms (.inl s₀) c)).le)) =
        Fin.append (Fin.append γ vfds) vrecFds := by
      funext v; exact Fin.append_left (Fin.append (Fin.append γ vfds) vrecFds) vihs v
    rwa [hpref] at hδ
  obtain ⟨hFieldReach, hIhReach⟩ := hsplit
  rw [Env.allFieldTele_inl] at hFieldReach
  obtain ⟨hctx, hrec⟩ := (reachable_fieldTele_iff hvps hps_val).mp hFieldReach
  rw [Env.allIhTele, Ctor.ihTele, reachable_ofTypes_iff] at hIhReach
  have hih_R : ∀ (r : Fin (ι.ctors s₀ c).nrecFields)
      (vd : Slots.{u} ((ι.ctors s₀ c).recursiveArity r)),
      ε[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
        (I.params ++ (I.ctors s₀ c).ordinaryTele ++ ((I.ctors s₀ c).recursive r).tele){ls} →
      R ((ι.ctors s₀ c).recursiveTarget r)
        (fun i => ε[Fin.append (Fin.append vps vfds) vd]⟦
          ((((I.ctors s₀ c).recursive r).indices i).instSelf η){ls}⟧)
        (Aczel.apps (vrecFds r) vd) := by
    intro r vd hvd_ctx
    rw [Ctx.instL_append, semCtx_append_iff_reachable] at hvd_ctx
    obtain ⟨_, hvd_reach⟩ := hvd_ctx
    have hihr := hIhReach r
    simp only [Ctor.ihType, Ctor.ihTypeWith, RecField.ihType] at hihr
    have hσ_val : ∀ v, ε[Fin.append (Fin.append γ vfds) vrecFds]⟦
        Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary v⟧ = Fin.append vps vfds v := by
      intro v; cases v using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, CtorSig.fieldParams]
        rw [denote_wkN_append, denote_wkN_append, hps_val p]
      | right f =>
        simp only [Fin.append_right, CtorSig.fieldOrdinary]
        rw [denote_wkN_append]; simp [Expr.denote]
    have hvd_reach' : Reachable (· = Fin.append (Fin.append γ vfds) vrecFds)
        (Ctx.denote ε ![] (((I.ctors s₀ c).recursive r).instantiatedTelescope ls
          (Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary)))
        (Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd) := by
      rw [RecField.instantiatedTelescope, reachable_substN_iff (δ := Fin.append vps vfds) hσ_val]
      exact hvd_reach
    rw [Realizes.denote.denotes_pi (reach := (· = Fin.append (Fin.append γ vfds) vrecFds)) rfl
      (fun _ _ => rfl)] at hihr
    have hmem_ih := Reachable.app_mem hvd_reach' hihr
    let vis_r : Slots.{u} (ι.allNindices ((ι.ctors s₀ c).recursiveTarget r)) :=
      fun i => ε[Fin.append (Fin.append vps vfds) vd]⟦((((I.ctors s₀ c).recursive r).indices i).instSelf η){ls}⟧
    have hidx_r_eq : (fun i => ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
        ((I.ctors s₀ c).recursive r).instantiatedIndices η ls
          (Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary) i⟧) = vis_r := by
      funext i
      rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append]
      congr 1; funext v; cases v using Fin.addCases with
      | left x => simp [hσ_val x]
      | right d => simp
    have hmaj_r_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
        ((ι.ctors s₀ c).fieldRecursive r).applyBound _⟧ =
        Aczel.apps (vrecFds r) vd := by
      rw [Expr.denote_applyBound]
      simp [CtorSig.fieldRecursive, Expr.denote]
    have hmotive_r_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
        Inductive.motiveResult (((((ms ((ι.ctors s₀ c).recursiveTarget r)).wkN _).wkN _).wkN _))
          (((I.ctors s₀ c).recursive r).instantiatedIndices η ls
            (Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary))
          (((ι.ctors s₀ c).fieldRecursive r).applyBound _)⟧ =
        Aczel.app (Aczel.apps (vms ((ι.ctors s₀ c).recursiveTarget r)) vis_r)
          (Aczel.apps (vrecFds r) vd) := by
      simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps,
        denote_wkN_append, hms_val, hidx_r_eq, hmaj_r_eq]
    have hrIdx_map : ∀ j, ((((I₁.ctors s₀ c).recursive r).indices j).map pre₁.sigs){ls} =
        ((((I.ctors s₀ c).recursive r).indices j).instSelf η){ls} := fun j => by
      rw [hI_eq]; simp only [Inductive.map, Ctor.map, RecField.map]
      rw [expr_instSelf_liftSelf_map pre₁.sigs η hη_eq]
    have hvis_r : Reachable (· = vps)
        (Ctx.denote ε ![] (E.allIndexTele η ls ((ι.ctors s₀ c).recursiveTarget r) .var))
        (Fin.append vps vis_r) := by
      rw [reachable_allIndexTele_iff]
      intro i
      have hidx_df := (((hI₁.ctors s₀ c).recursive r).indices i).toDefeq
      have hidx_map := Defeq.instLevel ls (Defeq.map pre₁ hidx_df)
      have hE_sem := hsoundE hidx_map (Fin.append (Fin.append vps vfds) vd) (by
        have hctx_eq : (((I₁.params ++ (I₁.ctors s₀ c).ordinaryTele ++
            ((I₁.ctors s₀ c).recursive r).tele).map (.step .refl)).map pre₁.sigs){ls} =
            (I.params ++ (I.ctors s₀ c).ordinaryTele ++ ((I.ctors s₀ c).recursive r).tele){ls} := by
          rw [hI_eq, ctx_map_comp, Ctx.map_append, Ctx.map_append]
          simp [Inductive.map, Ctor.map, RecField.map]
        rw [hctx_eq, Ctx.instL_append]
        exact semCtx_append_iff_reachable.mpr ⟨hctx, hvd_reach⟩)
      have hmem_i := hE_sem.mem
      have hty_eq : (((E₁.snoc (.inductive I₁)).allIndexType .here Level.param
          ((ι.ctors s₀ c).recursiveTarget r) (fun p => .var ⟨p.val, by omega⟩)
          ((I₁.ctors s₀ c).recursive r).indices i).map pre₁.sigs){ls} =
          E.allIndexType η ls ((ι.ctors s₀ c).recursiveTarget r)
            (fun p => .var ⟨p.val, by omega⟩)
            (fun j => ((((I.ctors s₀ c).recursive r).indices j).instSelf η){ls}) i := by
        rw [Env.allIndexType_map pre₁, Env.allIndexType_instL, ← hη_eq]
        congr 1
        funext j; exact hrIdx_map j
      rw [hrIdx_map i, hty_eq] at hmem_i
      have hsub_i : E.allIndexType η ls ((ι.ctors s₀ c).recursiveTarget r)
          (fun p => .var ⟨p.val, by omega⟩)
          (fun j => ((((I.ctors s₀ c).recursive r).indices j).instSelf η){ls}) i =
          (E.allIndexType η ls ((ι.ctors s₀ c).recursiveTarget r)
            (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
            (Fin.append (fun p => .var ⟨p.val, by omega⟩)
              (fun j => ((((I.ctors s₀ c).recursive r).indices j).instSelf η){ls})) := by
        rw [Env.allIndexType_subst]; congr 1 <;> (funext x; simp)
      rw [hsub_i, Expr.denote_subst] at hmem_i
      have hval_i : (fun v => ε[Fin.append (Fin.append vps vfds) vd]⟦
          Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun j => ((((I.ctors s₀ c).recursive r).indices j).instSelf η){ls}) v⟧) =
          Fin.append vps vis_r := by
        funext v; cases v using Fin.addCases with
        | left p =>
          simp only [Fin.append_left, Expr.denote]
          have hp : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).recursiveArity r)) =
              (p.castAdd _).castAdd _ := by ext; rfl
          rw [hp, Fin.append_left, Fin.append_left]
        | right j => simp [vis_r]
      simpa [hval_i, vis_r] using hmem_i
    have happs_mem : Aczel.apps (vrecFds r) vd ∈
        ε[Fin.append vps vis_r]⟦I.sortType η ((ι.ctors s₀ c).recursiveTarget r) ls
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
      have hr := hrec r
      rw [RecField.instantiatedType, RecField.instantiatedTelescope_id,
        Realizes.denote.denotes_pi (reach := (· = Fin.append vps vfds)) rfl
          (fun _ _ => rfl)] at hr
      have happ := Reachable.app_mem hvd_reach hr
      rw [SemTele.app_eq_apps] at happ
      have hvd_eq : (fun d : Fin ((ι.ctors s₀ c).recursiveArity r) =>
          Fin.append (Fin.append vps vfds) vd (Fin.natAdd (ι.nparams + (ι.ctors s₀ c).nfields) d)) = vd := by
        funext d; exact Fin.append_right (Fin.append vps vfds) vd d
      rw [hvd_eq] at happ
      have hsort_eq : ε[Fin.append (Fin.append vps vfds) vd]⟦
          I.sortType η ((ι.ctors s₀ c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd (ι.ctors s₀ c).nfields)).wkN _)
            (((I.ctors s₀ c).recursive r).instantiatedIndices η ls Subst.id)⟧ =
          ε[Fin.append vps vis_r]⟦I.sortType η ((ι.ctors s₀ c).recursiveTarget r) ls
            (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
        have hsub : I.sortType η ((ι.ctors s₀ c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd (ι.ctors s₀ c).nfields)).wkN _)
            (((I.ctors s₀ c).recursive r).instantiatedIndices η ls Subst.id) =
            (I.sortType η ((ι.ctors s₀ c).recursiveTarget r) ls
              (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
              (Fin.append (fun p => (Expr.var (p.castAdd (ι.ctors s₀ c).nfields)).wkN _)
                (((I.ctors s₀ c).recursive r).instantiatedIndices η ls Subst.id)) := by
          rw [Inductive.sortType_subst]; congr 1 <;> (funext x; simp)
        rw [hsub, Expr.denote_subst]
        congr 1; funext x; cases x using Fin.addCases with
        | left p =>
          simp only [Fin.append_left]
          rw [denote_wkN_append]; simp [Expr.denote]
        | right i => simp [RecField.instantiatedIndices_id, vis_r]
      rwa [hsort_eq] at happ
    rw [hmotive_r_eq, hvms_app _ vis_r _ hvis_r happs_mem] at hmem_ih
    by_contra hnot
    rw [ite_eq_right hnot] at hmem_ih
    exact ZFSet.notMem_empty _ hmem_ih
  have hR_ctor := hPrim vfds vrecFds hctx hrec hih_R
  let vis_t : Slots.{u} (ι.nindices s₀) :=
    fun i => ε[Fin.append vps vfds]⟦((I.ctors s₀ c).targetIndices i){ls}⟧
  have hvis_t : Reachable (· = vps)
      (Ctx.denote ε ![] (E.allIndexTele η ls (.inl s₀) .var))
      (Fin.append vps vis_t) := by
    rw [reachable_allIndexTele_inl_iff]
    intro i
    let pre_all : E₁.as ⟶ E.as := Env.Prefix.step .refl ≫ pre₁
    have hpre_sigs : pre_all.sigs = Sigs.Prefix.step .refl ≫ pre₁.sigs :=
      Env.forget.map_comp _ _
    have hti := Defeq.instLevel ls (Defeq.map pre_all ((hI₁.ctors s₀ c).targetIndices i))
    have hE_sem := hsoundE hti (Fin.append vps vfds) (by
      have hctx_eq : ((I₁.params ++ (I₁.ctors s₀ c).ordinaryTele).map pre_all.sigs){ls} =
          (I.params ++ (I.ctors s₀ c).ordinaryTele){ls} := by
        rw [hpre_sigs, hI_eq, Ctx.map_append]
        simp [Inductive.map, Ctor.map]
      rw [hctx_eq]; exact hctx)
    have hmem_i := hE_sem.mem
    have hterm_eq : (((I₁.ctors s₀ c).targetIndices i).map pre_all.sigs){ls} =
        ((I.ctors s₀ c).targetIndices i){ls} := by rw [hpre_sigs, hI_eq]; rfl
    have hty_eq : ((I₁.indexType Level.param s₀ (fun p => .var ⟨p.val, by omega⟩)
        (I₁.ctors s₀ c).targetIndices i).map pre_all.sigs){ls} =
        I.indexType ls s₀ (fun p => .var ⟨p.val, by omega⟩)
          (fun j => ((I.ctors s₀ c).targetIndices j){ls}) i := by
      rw [Inductive.indexType_map, Inductive.indexType_instL, hpre_sigs, hI_eq]; rfl
    rw [hterm_eq, hty_eq] at hmem_i
    have hsub_i : I.indexType ls s₀ (fun p => .var ⟨p.val, by omega⟩)
        (fun j => ((I.ctors s₀ c).targetIndices j){ls}) i =
        (I.indexType ls s₀ (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun j => ((I.ctors s₀ c).targetIndices j){ls})) := by
      rw [Inductive.indexType_subst]; congr 1 <;> (funext x; simp)
    rw [hsub_i, Expr.denote_subst] at hmem_i
    have hval_i : (fun v => ε[Fin.append vps vfds]⟦
        Fin.append (fun p => .var ⟨p.val, by omega⟩)
          (fun j => ((I.ctors s₀ c).targetIndices j){ls}) v⟧) = Fin.append vps vis_t := by
      funext v; cases v using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, Expr.denote]
        have hp : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s₀ c).nfields)) = p.castAdd _ := by ext; rfl
        rw [hp, Fin.append_left]
      | right j => simp [vis_t]
    simpa [hval_i, vis_t] using hmem_i
  have hctor_mem : ε (.ctor η s₀ c ls vps vfds vrecFds) ∈
      ε[Fin.append vps vis_t]⟦I.sortType η (.inl s₀) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    have hc := (m.sound.inductivePublic η ls).ctor_mem s₀ c vps vfds vrecFds hctx hrec
    simpa [Inductive.sortType, Expr.denote, vis_t] using hc
  have hcase_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
      E.allCaseType η ls ps ms (.inl s₀) c⟧ =
      Aczel.app (Aczel.apps (vms (.inl s₀)) vis_t) (ε (.ctor η s₀ c ls vps vfds vrecFds)) := by
    have hcp : ∀ p, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.ctors s₀ c).caseParams ps p⟧ = vps p := fun p => by
      simp only [CtorSig.caseParams, CtorSig.fieldParams, denote_wkN_append, hps_val p]
    have hco : ∀ f, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.ctors s₀ c).caseOrdinary f⟧ = vfds f := fun f => by
      simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, denote_wkN_append]
      simp [Expr.denote]
    have hcr : ∀ r, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.ctors s₀ c).caseRecursive r⟧ = vrecFds r := fun r => by
      simp only [CtorSig.caseRecursive, CtorSig.fieldRecursive, denote_wkN_append]
      simp [Expr.denote]
    simp only [Env.allCaseType_inl, Inductive.caseType, Inductive.motiveResult, Expr.denote,
      Expr.denote_apps, denote_wkN_append, hms_val]
    congr 1
    · congr 1; funext i
      rw [Ctor.targetIndex, Expr.denote_subst]
      congr 1; funext x; cases x using Fin.addCases with
      | left p => simp [hcp p]
      | right f => simp [hco f]
    · congr 2
      · funext p; exact hcp p
      · funext f; exact hco f
      · funext r; exact hcr r
  rw [hcase_eq, hvms_app (.inl s₀) vis_t _ hvis_t hctor_mem, ite_eq_left hR_ctor]
  exact proof_mem_verum

private theorem propInd_case_inr_ih_apps {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ι : IndSig}
    {I₁ : Inductive ζ₁ ι} (pre₁ : (E₁.snoc (.inductive I₁)).as ⟶ E.as)
    (m : Env.Model.{u} E) (hE : EnvWF E) (hI₁ : InductiveBlockWF E₁ I₁)
    (η : Head ζ (.inductive ι)) (hη_eq : η = Head.map pre₁.sigs .here)
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hΓF_sem : m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      ((E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c))
    (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f))
    (hvd_reach : Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote m.atoms ![] (((((E.get η).block.auxSorts a).ctors c).ihTele f).instSelf η){ls})
      (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd))
    (hΓF_map : (Ctx.map pre₁.sigs (I₁.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      (E₁.snoc (.inductive I₁)).allFieldTele .here Level.param .var (.inr a) c)){ls} =
      (E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c)
    (hihTele_map : ((((I₁.auxSorts a).ctors c).ihTele f).map pre₁.sigs){ls} =
      (((((E.get η).block.auxSorts a).ctors c).ihTele f).instSelf η){ls})
    (hihIdx_map : ∀ j, ((((I₁.auxSorts a).ctors c).ihIndices f j).map pre₁.sigs){ls} =
      (((((E.get η).block.auxSorts a).ctors c).ihIndices f j).instSelf η){ls}) :
    Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd ∈
      m.atoms[Fin.append vps (fun i =>
        m.atoms[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
          (((((E.get η).block.auxSorts a).ctors c).ihIndices f i).instSelf η){ls}⟧)]⟦
        (E.get η).block.sortType η ((ι.auxCtors a c).ihTarget f) ls
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
  let ε := m.atoms
  let I := (E.get η).block
  let aux := I.auxSorts a
  let vis_f : Slots.{u} (ι.allNindices ((ι.auxCtors a c).ihTarget f)) :=
    fun i => ε[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦(((aux.ctors c).ihIndices f i).instSelf η){ls}⟧
  have hsoundE {k : Nat} {Γ : Ctx ζ 0 0 k} {e₁ e₂ t : Expr ζ 0 k}
      (hd : Defeq E Γ e₁ e₂ t) : ∀ δ' : Slots.{u} k, ε[![]] ⊨ δ' : Γ → ε[δ'] ⊨ e₁ ≡ e₂ : t :=
    soundness m.semDecls m.semDeclRules hE hd
  have hconv_teq := (((hI₁.auxSorts a).ctors c).ihConv f).toTypeEq
  have hconv_map := TypeEqR.instLevel ls (TypeEqR.map (K₂ := .all) pre₁ (fun _ _ _ => trivial) hconv_teq)
  have hsemΓ : ε[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (Ctx.map pre₁.sigs (I₁.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₁.snoc (.inductive I₁)).allFieldTele .here Level.param .var (.inr a) c)){ls} := by
    rw [hΓF_map]; exact hΓF_sem
  have htypeEq_denote : ∀ {t₁ t₂}, TypeEqR E HeadRuleSet.all
      (Ctx.map pre₁.sigs (I₁.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₁.snoc (.inductive I₁)).allFieldTele .here Level.param .var (.inr a) c)){ls} t₁ t₂ →
      ε[Fin.append (Fin.append vps vfds) vrecFds]⟦t₁⟧ =
        ε[Fin.append (Fin.append vps vfds) vrecFds]⟦t₂⟧ := by
    intro t₁ t₂ h
    induction h with
    | single h => obtain ⟨_, h⟩ := h; exact (hsoundE h _ hsemΓ).eq
    | tail _ h ih => obtain ⟨_, h⟩ := h; exact ih.trans (hsoundE h _ hsemΓ).eq
  have hteq := htypeEq_denote hconv_map
  let jpos : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
    ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by
      have := ((ι.auxCtors a c).ihFieldPos f).isLt; omega⟩
  have hj_mem : Fin.append (Fin.append vps vfds) vrecFds jpos ∈
      ε[Fin.append (Fin.append vps vfds) vrecFds]⟦
        (I.params{ls} ++ E.allFieldTele η ls .var (.inr a) c).get jpos⟧ :=
    hΓF_sem jpos
  have hj_val : Fin.append (Fin.append vps vfds) vrecFds jpos =
      Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) := by
    cases hpos : (ι.auxCtors a c).ihFieldPos f using Fin.addCases with
    | left fd =>
      have : jpos = (Fin.natAdd ι.nparams fd).castAdd _ := by ext; simp [jpos, hpos]
      rw [this]; simp
    | right r =>
      have : jpos = Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields) r := by
        ext; simp [jpos, hpos]; omega
      rw [this]; simp
  rw [hj_val] at hj_mem
  rw [← hΓF_map, ← Ctx.get_instL, Ctx.get_map, hteq] at hj_mem
  rw [Ctx.map_pi, Ctx.pi_instL, hihTele_map,
    Realizes.denote.denotes_pi (reach := (· = Fin.append (Fin.append vps vfds) vrecFds)) rfl
      (fun _ _ => rfl)] at hj_mem
  have happ := Reachable.app_mem hvd_reach hj_mem
  rw [SemTele.app_eq_apps] at happ
  have hvd_eq : (fun d : Fin ((ι.auxCtors a c).ihArity f) =>
      Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd
        (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) d)) = vd := by
    funext d; simp
  rw [hvd_eq] at happ
  have hsort_eq : ε[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
      ((((E₁.snoc (.inductive I₁)).get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
        Level.param (fun p => .var ⟨p.val, by omega⟩)
        (((I₁.auxSorts a).ctors c).ihIndices f)).map pre₁.sigs){ls}⟧ =
      ε[Fin.append vps vis_f]⟦I.sortType η ((ι.auxCtors a c).ihTarget f) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    rw [Inductive.sortType_map, Inductive.sortType_instL, ← hη_eq]
    have hblk_eq : (((E₁.snoc (.inductive I₁)).get .here).block.map pre₁.sigs) = I := by
      have h1 := Env.get_map pre₁ (Head.here (sig := .inductive ι))
      rw [← hη_eq] at h1
      exact (Entry.block_map _ _).symm.trans (congrArg Entry.block h1.symm)
    rw [hblk_eq]
    have hsub : I.sortType η ((ι.auxCtors a c).ihTarget f) (InstLevel.inst ls (Level.param : Param ι.nlevels → Level ι.nlevels))
        (InstLevel.inst ls fun p : Fin ι.nparams =>
          Expr.map pre₁.sigs (Expr.var (⟨p.val, by have := p.isLt; omega⟩ :
            Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f))))
        (InstLevel.inst ls fun i => Expr.map pre₁.sigs (((I₁.auxSorts a).ctors c).ihIndices f i)) =
        (I.sortType η ((ι.auxCtors a c).ihTarget f) ls
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
          (Fin.append (fun p => .var (((p.castAdd _).castAdd _).castAdd _))
            (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls})) := by
      rw [Inductive.sortType_subst]
      have hl : InstLevel.inst ls (Level.param : Param ι.nlevels → Level ι.nlevels) = ls :=
        funext fun _ => rfl
      have hp : (InstLevel.inst ls fun p : Fin ι.nparams =>
          Expr.map pre₁.sigs (Expr.var (⟨p.val, by have := p.isLt; omega⟩ :
            Var (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)))) =
          fun p => (Expr.var (p.castAdd _)).subst
            (Fin.append (fun p => .var (((p.castAdd _).castAdd _).castAdd _))
              (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls})) := by
        funext p
        simp only [InstLevel.inst_apply, Expr.map.var, Expr.inst_var, Expr.subst_var, Fin.append_left]
        rfl
      have hi : (InstLevel.inst ls fun i => Expr.map pre₁.sigs (((I₁.auxSorts a).ctors c).ihIndices f i)) =
          fun i => (Expr.var (Fin.natAdd _ i)).subst
            (Fin.append (fun p => .var (((p.castAdd _).castAdd _).castAdd _))
              (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls})) := by
        funext j
        simp only [InstLevel.inst_apply, Expr.subst_var, Fin.append_right]
        exact hihIdx_map j
      rw [hl, hp, hi]
    rw [hsub, Expr.denote_subst]
    congr 1; funext x; cases x using Fin.addCases with
    | left p => simp [Expr.denote]
    | right j => simp [vis_f]
  rwa [hsort_eq] at happ

open Classical in
private theorem propInd_case_inr_ih {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ι : IndSig}
    {I₁ : Inductive ζ₁ ι} (pre₁ : (E₁.snoc (.inductive I₁)).as ⟶ E.as)
    (m : Env.Model.{u} E) (hE : EnvWF E) (hI₁ : InductiveBlockWF E₁ I₁)
    (η : Head ζ (.inductive ι)) (hη_eq : η = Head.map pre₁.sigs .here)
    (hI_eq : (E.get η).block = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (R : (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} → Prop)
    (vms : ι.SortIdx → ZFSet.{u})
    (hvms_app : ∀ (t : ι.SortIdx) (vis' : Slots.{u} (ι.allNindices t)) (v' : ZFSet.{u}),
      Reachable (· = vps) (Ctx.denote m.atoms ![] (E.allIndexTele η ls t .var)) (Fin.append vps vis') →
      v' ∈ m.atoms[Fin.append vps vis']⟦(E.get η).block.sortType η t ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ →
      Aczel.app (Aczel.apps (vms t) vis') v' = (if R t vis' v' then verum else falsum))
    {n : Nat} (γ : Slots.{u} n)
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : ι.SortIdx → Expr ζ 0 n)
    (hps_val : ∀ p, m.atoms[γ]⟦ps p⟧ = vps p)
    (hms_val : ∀ t, m.atoms[γ]⟦ms t⟧ = vms t)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (vihs : Slots.{u} (ι.auxCtors a c).nIhs)
    (hΓF_sem : m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      ((E.get η).block.params{ls} ++ E.allFieldTele η ls .var (.inr a) c))
    (hIhReach : ∀ f : Fin (ι.auxCtors a c).nIhs,
      vihs f ∈ m.atoms[Fin.append (Fin.append γ vfds) vrecFds]⟦
        ((E.get η).block.auxSorts a |>.ctors c).ihType η ls ps ms f⟧)
    (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f))
    (hvd_reach : Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote m.atoms ![] (((((E.get η).block.auxSorts a).ctors c).ihTele f).instSelf η){ls})
      (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd)) :
    R ((ι.auxCtors a c).ihTarget f)
      (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
        (((((E.get η).block.auxSorts a).ctors c).ihIndices f i).instSelf η){ls}⟧)
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
  classical
  let ε := m.atoms
  let I := (E.get η).block
  have hI_eq : I = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs) := hI_eq
  have hps_val : ∀ p, ε[γ]⟦ps p⟧ = vps p := hps_val
  have hms_val : ∀ t, ε[γ]⟦ms t⟧ = vms t := hms_val
  let aux := I.auxSorts a
  have hsoundE {k : Nat} {Γ : Ctx ζ 0 0 k} {e₁ e₂ t : Expr ζ 0 k}
      (hd : Defeq E Γ e₁ e₂ t) : ∀ δ' : Slots.{u} k, ε[![]] ⊨ δ' : Γ → ε[δ'] ⊨ e₁ ≡ e₂ : t :=
    soundness m.semDecls m.semDeclRules hE hd
  have hihf := hIhReach f
  simp only [AuxCtor.ihType, AuxCtor.ihTypeWith] at hihf
  let σF : Subst ζ 0 (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
      (n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
    Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) (ι.auxCtors a c).fieldOrdinary)
      (ι.auxCtors a c).fieldRecursive
  have hσF_val : ∀ v, ε[Fin.append (Fin.append γ vfds) vrecFds]⟦σF v⟧ =
      Fin.append (Fin.append vps vfds) vrecFds v := by
    intro v; cases v using Fin.addCases with
    | right r =>
      simp only [σF, Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote]
    | left v => cases v using Fin.addCases with
      | left p =>
        simp only [σF, Fin.append_left, AuxCtorSig.fieldParams]
        rw [denote_wkN_append, denote_wkN_append, hps_val p]
      | right fd =>
        simp only [σF, Fin.append_left, Fin.append_right, AuxCtorSig.fieldOrdinary]
        rw [denote_wkN_append]; simp [Expr.denote]
  have hvd_reach' : Reachable (· = Fin.append (Fin.append γ vfds) vrecFds)
      (Ctx.denote ε ![] ((aux.ctors c).instantiatedIhTele η ls σF f))
      (Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd) := by
    rw [AuxCtor.instantiatedIhTele, reachable_substN_iff (δ := Fin.append (Fin.append vps vfds) vrecFds) hσF_val]
    exact hvd_reach
  rw [Realizes.denote.denotes_pi (reach := (· = Fin.append (Fin.append γ vfds) vrecFds)) rfl
    (fun _ _ => rfl)] at hihf
  have hmem_ih := Reachable.app_mem hvd_reach' hihf
  let vis_f : Slots.{u} (ι.allNindices ((ι.auxCtors a c).ihTarget f)) :=
    fun i => ε[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦(((aux.ctors c).ihIndices f i).instSelf η){ls}⟧
  have hidx_f_eq : (fun i => ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
      (aux.ctors c).instantiatedIhIndices η ls σF f i⟧) = vis_f := by
    funext i
    rw [AuxCtor.instantiatedIhIndices, Expr.denote_substLiftN_append]
    congr 1; funext v; cases v using Fin.addCases with
    | left x => simp [hσF_val x]
    | right d => simp
  have hmaj_f_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
      (Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
        ((ι.auxCtors a c).ihFieldPos f)).applyBound _⟧ =
      Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd := by
    rw [Expr.denote_applyBound]
    have hbase : (fun v => Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd
        (v.castAdd ((ι.auxCtors a c).ihArity f))) = Fin.append (Fin.append γ vfds) vrecFds := by
      funext v; exact Fin.append_left _ _ v
    rw [hbase]
    congr 1
    · cases hpos : (ι.auxCtors a c).ihFieldPos f using Fin.addCases with
      | left fd =>
        simp only [Fin.append_left, AuxCtorSig.fieldOrdinary]
        rw [denote_wkN_append]; simp [Expr.denote]
      | right r =>
        simp only [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote]
    · funext d; exact Fin.append_right _ _ d
  have hmotive_f_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vd]⟦
      Inductive.motiveResult (((((ms ((ι.auxCtors a c).ihTarget f)).wkN _).wkN _).wkN _))
        ((aux.ctors c).instantiatedIhIndices η ls σF f)
        ((Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
          ((ι.auxCtors a c).ihFieldPos f)).applyBound _)⟧ =
      Aczel.app (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f)) vis_f)
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
    simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps,
      denote_wkN_append, hms_val, hidx_f_eq, hmaj_f_eq]
  have hΓF_map : (Ctx.map pre₁.sigs (I₁.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      (E₁.snoc (.inductive I₁)).allFieldTele .here Level.param .var (.inr a) c)){ls} =
      I.params{ls} ++ E.allFieldTele η ls .var (.inr a) c := by
    rw [Ctx.map_append, Ctx.instL_append, Env.allFieldTele_map pre₁, Env.allFieldTele_instL, ← hη_eq]
    congr 1
    rw [hI_eq, ctx_map_comp]; rfl
  have hihTele_map : ((((I₁.auxSorts a).ctors c).ihTele f).map pre₁.sigs){ls} =
      (((aux.ctors c).ihTele f).instSelf η){ls} := by
    dsimp only [aux]; rw [hI_eq]; simp only [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [ctx_instSelf_liftSelf_map pre₁.sigs η hη_eq]
  have hihIdx_map : ∀ j, ((((I₁.auxSorts a).ctors c).ihIndices f j).map pre₁.sigs){ls} =
      (((aux.ctors c).ihIndices f j).instSelf η){ls} := fun j => by
    dsimp only [aux]; rw [hI_eq]; simp only [Inductive.map, AuxSort.map, AuxCtor.map]
    rw [expr_instSelf_liftSelf_map pre₁.sigs η hη_eq]
  have hvis_f : Reachable (· = vps)
      (Ctx.denote ε ![] (E.allIndexTele η ls ((ι.auxCtors a c).ihTarget f) .var))
      (Fin.append vps vis_f) := by
    rw [reachable_allIndexTele_iff]
    intro i
    have hidx_df := (((hI₁.auxSorts a).ctors c).ihIndices f i).toDefeq
    have hidx_map := Defeq.instLevel ls (Defeq.map pre₁ hidx_df)
    have hE_sem := hsoundE hidx_map (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd) (by
      rw [Ctx.map_append, Ctx.instL_append, hΓF_map, hihTele_map]
      exact semCtx_append_iff_reachable.mpr ⟨hΓF_sem, hvd_reach⟩)
    have hmem_i := hE_sem.mem
    have hty_i : (((E₁.snoc (.inductive I₁)).allIndexType .here Level.param
        ((ι.auxCtors a c).ihTarget f) (fun p => .var ⟨p.val, by omega⟩)
        (((I₁.auxSorts a).ctors c).ihIndices f) i).map pre₁.sigs){ls} =
        E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
          (fun p => .var ⟨p.val, by omega⟩)
          (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls}) i := by
      rw [Env.allIndexType_map pre₁, Env.allIndexType_instL, ← hη_eq]
      congr 1
      funext j; exact hihIdx_map j
    rw [hihIdx_map i, hty_i] at hmem_i
    have hsub_i : E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩)
        (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls}) i =
        (E.allIndexType η ls ((ι.auxCtors a c).ihTarget f)
          (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls})) := by
      rw [Env.allIndexType_subst]; congr 1 <;> (funext x; simp)
    rw [hsub_i, Expr.denote_subst] at hmem_i
    have hval_i : (fun v => ε[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
        Fin.append (fun p => .var ⟨p.val, by omega⟩)
          (fun j => (((aux.ctors c).ihIndices f j).instSelf η){ls}) v⟧) =
        Fin.append vps vis_f := by
      funext v; cases v using Fin.addCases with
      | left p =>
        have hp : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.auxCtors a c).ctorNfields +
            (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity f)) =
            ((p.castAdd _).castAdd _).castAdd _ := by ext; rfl
        simp [Expr.denote, hp]
      | right j => simp [vis_f]
    simpa [hval_i, vis_f] using hmem_i
  have happs_mem := propInd_case_inr_ih_apps pre₁ m hE hI₁ η hη_eq ls vps a c vfds vrecFds
    hΓF_sem f vd hvd_reach hΓF_map hihTele_map hihIdx_map
  rw [hmotive_f_eq, hvms_app _ vis_f _ hvis_f happs_mem] at hmem_ih
  by_contra hnot
  rw [ite_eq_right hnot] at hmem_ih
  exact ZFSet.notMem_empty _ hmem_ih

open Classical in
private theorem propInd_case_inr {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ι : IndSig}
    {I₁ : Inductive ζ₁ ι} (pre₁ : (E₁.snoc (.inductive I₁)).as ⟶ E.as)
    (m : Env.Model.{u} E) (hE : EnvWF E) (hI₁ : InductiveBlockWF E₁ I₁)
    (η : Head ζ (.inductive ι)) (hη_eq : η = Head.map pre₁.sigs .here)
    (hI_eq : (E.get η).block = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (hvps : m.atoms[![]] ⊨ vps : (E.get η).block.params{ls})
    (R : (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} → Prop)
    (vms : ι.SortIdx → ZFSet.{u})
    (hvms_app : ∀ (t : ι.SortIdx) (vis' : Slots.{u} (ι.allNindices t)) (v' : ZFSet.{u}),
      Reachable (· = vps) (Ctx.denote m.atoms ![] (E.allIndexTele η ls t .var)) (Fin.append vps vis') →
      v' ∈ m.atoms[Fin.append vps vis']⟦(E.get η).block.sortType η t ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ →
      Aczel.app (Aczel.apps (vms t) vis') v' = (if R t vis' v' then verum else falsum))
    {n : Nat} (γ : Slots.{u} n)
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : ι.SortIdx → Expr ζ 0 n)
    (hps_val : ∀ p, m.atoms[γ]⟦ps p⟧ = vps p)
    (hms_val : ∀ t, m.atoms[γ]⟦ms t⟧ = vms t)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (hAux : ∀ (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
      (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields),
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let ls_a := I.auxLevels a ls
      let vps_a : Slots.{u} aux.containerSig.nparams :=
        fun q => m.atoms[vps]⟦((aux.params q).instSelf η){ls}⟧
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} →
      (∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f)),
        Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
          (Ctx.denote m.atoms ![] ((((aux.ctors c).ihTele f).instSelf η){ls}))
          (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd) →
        R ((ι.auxCtors a c).ihTarget f)
          (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
            (((aux.ctors c).ihIndices f i).instSelf η){ls}⟧)
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) →
      R (.inr a)
        (fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧)
        (m.atoms (.ctor aux.head aux.sort c' ls_a vps_a
          (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
          (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)))))
    (δ : Slots.{u} (n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).nIhs))
    (hδ : Reachable (· = γ) (Ctx.denote m.atoms ![] (E.allCaseTele η ls ps ms (.inr a) c)) δ) :
    ∅ ∈ m.atoms[δ]⟦E.allCaseType η ls ps ms (.inr a) c⟧ := by
  classical
  let ε := m.atoms
  let I := (E.get η).block
  have hI_eq : I = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs) := hI_eq
  have hps_val : ∀ p, ε[γ]⟦ps p⟧ = vps p := hps_val
  have hms_val : ∀ t, ε[γ]⟦ms t⟧ = vms t := hms_val
  have hsoundE {k : Nat} {Γ : Ctx ζ 0 0 k} {e₁ e₂ t : Expr ζ 0 k}
      (hd : Defeq E Γ e₁ e₂ t) : ∀ δ' : Slots.{u} k, ε[![]] ⊨ δ' : Γ → ε[δ'] ⊨ e₁ ≡ e₂ : t :=
    soundness m.semDecls m.semDeclRules hE hd
  let vfds : Slots.{u} (ι.auxCtors a c).ctorNfields :=
    fun f => δ (((Fin.natAdd n f).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd (ι.auxCtors a c).nIhs)
  let vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields :=
    fun r => δ ((Fin.natAdd (n + (ι.auxCtors a c).ctorNfields) r).castAdd (ι.auxCtors a c).nIhs)
  let vihs : Slots.{u} (ι.auxCtors a c).nIhs :=
    fun f => δ (Fin.natAdd (n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) f)
  have hδ_eq : δ = Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs := by
    have hbase : (fun x : Fin n => δ (x.castLE (Ctx.denote ε ![] (E.allCaseTele η ls ps ms (.inr a) c)).le)) = γ :=
      Reachable.base (reach := (· = γ)) hδ
    funext x
    cases x using Fin.addCases with
    | right f => rw [Fin.append_right]
    | left x =>
      rw [Fin.append_left]
      cases x using Fin.addCases with
      | right r => rw [Fin.append_right]
      | left x =>
        rw [Fin.append_left]
        cases x using Fin.addCases with
        | right f => rw [Fin.append_right]
        | left x =>
          rw [Fin.append_left]
          exact congrFun hbase x
  rw [hδ_eq] at hδ ⊢
  have hsplit : Reachable (· = γ) (Ctx.denote ε ![] (E.allFieldTele η ls ps (.inr a) c))
        (Fin.append (Fin.append γ vfds) vrecFds) ∧
      Reachable (· = Fin.append (Fin.append γ vfds) vrecFds)
        (Ctx.denote ε ![] (E.allIhTele η ls ps ms (.inr a) c))
        (Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs) := by
    rw [Env.allCaseTele, ctx_denote_append, reachable_append_iff] at hδ
    have hpref : (fun v : Fin (n + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) =>
        Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs
          (v.castLE (Ctx.denote ε ![] (E.allIhTele η ls ps ms (.inr a) c)).le)) =
        Fin.append (Fin.append γ vfds) vrecFds := by
      funext v; exact Fin.append_left (Fin.append (Fin.append γ vfds) vrecFds) vihs v
    rwa [hpref] at hδ
  obtain ⟨hFieldReach, hIhReach⟩ := hsplit
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let ls_a := I.auxLevels a ls
  let vps_a : Slots.{u} aux.containerSig.nparams :=
    fun q => ε[vps]⟦((aux.params q).instSelf η){ls}⟧
  have hvps_a : ε[![]] ⊨ vps_a : I_a.params{ls_a} := by
    suffices ∀ (I' : Inductive ζ ι) (_ : I' = I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)),
        ε[![]] ⊨ (fun q => ε[vps]⟦(((I'.auxSorts a).params q).instSelf η){ls}⟧) :
          (E.get (I'.auxSorts a).head).block.params{I'.auxLevels a ls} from
      this I hI_eq
    rintro _ rfl (q : Fin (I₁.auxSorts a).containerSig.nparams)
    have hq_df := ((hI₁.auxSorts a).params q).toDefeq
    have hq_map := Defeq.instLevel ls (Defeq.map pre₁ hq_df)
    have hE_sem := hsoundE hq_map vps (by
      have hpeq : ((I₁.params.map (.step .refl)).map pre₁.sigs){ls} = I.params{ls} := by
        rw [hI_eq, ctx_map_comp]; rfl
      rwa [hpeq])
    have hmem_q := hE_sem.mem
    have hterm_q : (((I₁.auxSorts a).params q).map pre₁.sigs){ls} =
        ((((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxSorts a).params q).instSelf η){ls} := by
      simp only [Inductive.map, AuxSort.map]
      rw [expr_instSelf_liftSelf_map pre₁.sigs η hη_eq]
    have hhead_eq : Head.map pre₁.sigs
        (Head.there (I₁.auxSorts a).head : Head (ζ₁.snoc (.inductive ι)) _) =
        ((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxSorts a).head := by
      change Head.map pre₁.sigs (Head.map (Sigs.Prefix.step .refl) (I₁.auxSorts a).head) =
        Head.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs) (I₁.auxSorts a).head
      exact ((Head.functor _).map_comp_apply (Sigs.Prefix.step .refl) pre₁.sigs _).symm
    have hty_q : ((((E₁.snoc (.inductive I₁)).get (.there (I₁.auxSorts a).head)).block.paramType
        (I₁.auxSorts a).levels (I₁.auxSorts a).params q).map pre₁.sigs){ls} =
        (E.get ((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxSorts a).head).block.paramType
          ((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxLevels a ls)
          (fun r => ((((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxSorts a).params r).instSelf η){ls}) q := by
      simp only [Inductive.paramType_map, Inductive.paramType_instL]
      have hblk_a : (((E₁.snoc (.inductive I₁)).get (.there (I₁.auxSorts a).head)).block.map pre₁.sigs) =
          (E.get ((I₁.map ((Sigs.Prefix.step .refl) ≫ pre₁.sigs)).auxSorts a).head).block := by
        have h1 := congrArg Entry.block (Env.get_map pre₁
          (Head.there (I₁.auxSorts a).head : Head (ζ₁.snoc (.inductive ι)) _))
        rw [Entry.block_map, hhead_eq] at h1
        exact h1.symm
      rw [hblk_a]
      congr 1; funext r
      simp only [Inductive.map, AuxSort.map, InstLevel.inst_apply]
      rw [expr_instSelf_liftSelf_map pre₁.sigs η hη_eq]
    rw [hterm_q, hty_q] at hmem_q
    dsimp only [Inductive.map, AuxSort.map] at hmem_q ⊢
    rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst] at hmem_q
    exact hmem_q
  have hallField_iff : ∀ {n' : Nat} (γ' : Slots.{u} n') (ps' : Fin ι.nparams → Expr ζ 0 n'),
      (∀ p, ε[γ']⟦ps' p⟧ = vps p) →
      (Reachable (· = γ') (Ctx.denote ε ![] (E.allFieldTele η ls ps' (.inr a) c))
        (Fin.append (Fin.append γ' vfds) vrecFds) ↔
      ε[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} ∧
      (∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        ε[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧)) := by
    intro n' γ' ps' hps'
    have hpsa' : ∀ q, ε[γ']⟦I.auxParams η a ls ps' q⟧ = vps_a q := fun q => by
      rw [Inductive.auxParams, Expr.denote_subst, show (fun p => ε[γ']⟦ps' p⟧) = vps from funext hps']
    have hgen : ∀ (k₁ k₂ : Nat) (hk₁ : (aux.containerSig.ctors aux.sort c').nfields = k₁)
        (hk₂ : (aux.containerSig.ctors aux.sort c').nrecFields = k₂)
        (vf : Slots.{u} k₁) (vr : Slots.{u} k₂),
        Reachable (· = γ')
          (Ctx.denote ε ![] (Tele.castEnd (b' := n' + k₁ + k₂) (by rw [hk₁, hk₂])
            ((I_a.ctors aux.sort c').fieldTele I_a aux.head ls_a (I.auxParams η a ls ps'))))
          (Fin.append (Fin.append γ' vf) vr) ↔
        ε[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hk₁)) :
          (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} ∧
        (∀ r, vr (r.cast hk₂) ∈
          ε[Fin.append vps_a (fun f => vf (f.cast hk₁))]⟦
            ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
              (fun p => .var (p.castAdd _)) Subst.id⟧) := by
      rintro _ _ rfl rfl vf vr
      rw [Tele.castEnd_rfl]
      exact reachable_fieldTele_iff (η := aux.head) (ls := ls_a) hvps_a hpsa'
    exact hgen _ _ (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 vfds vrecFds
  obtain ⟨hctx_a, hrec_a⟩ := (hallField_iff γ ps hps_val).mp hFieldReach
  have hFieldVps : Reachable (· = vps) (Ctx.denote ε ![] (E.allFieldTele η ls .var (.inr a) c))
      (Fin.append (Fin.append vps vfds) vrecFds) :=
    (hallField_iff vps .var (fun _ => rfl)).mpr ⟨hctx_a, hrec_a⟩
  have hΓF_sem : ε[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (I.params{ls} ++ E.allFieldTele η ls .var (.inr a) c) := by
    refine Realizes.semCtx (reach := ⊤) Realizes.denote _ ?_
    rw [ctx_denote_append, reachable_append_iff]
    have hbase : (fun x : Fin ι.nparams =>
        Fin.append (Fin.append vps vfds) vrecFds
          (x.castLE (Ctx.denote ε ![] (E.allFieldTele η ls .var (.inr a) c)).le)) = vps := by
      funext x
      have hx : x.castLE (Ctx.denote ε ![] (E.allFieldTele η ls .var (.inr a) c)).le =
          (x.castAdd _).castAdd _ := by ext; rfl
      rw [hx, Fin.append_left, Fin.append_left]
    rw [hbase]
    exact ⟨Realizes.reachable_of_semCtx (Γ := #t[]) Realizes.denote vps (by simpa [Tele.nil_append] using hvps) trivial, hFieldVps⟩
  rw [Env.allIhTele, AuxCtor.ihTypesTele, reachable_ofTypes_iff] at hIhReach
  have hih_R := propInd_case_inr_ih pre₁ m hE hI₁ η hη_eq hI_eq ls vps R vms hvms_app
    γ ps ms hps_val hms_val a c vfds vrecFds vihs hΓF_sem hIhReach
  have hR_aux := hAux vfds vrecFds hctx_a hrec_a hih_R
  let vfds_a : Slots.{u} (aux.containerSig.ctors aux.sort c').nfields :=
    fun f => vfds (f.cast (aux.ctorArity_eq c).1)
  let vrec_a : Slots.{u} (aux.containerSig.ctors aux.sort c').nrecFields :=
    fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)
  let vis_t : Slots.{u} (ι.auxNindices a) :=
    fun i => ε[Fin.append vps_a vfds_a]⟦((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧
  have hvis_t : Reachable (· = vps)
      (Ctx.denote ε ![] (E.allIndexTele η ls (.inr a) .var))
      (Fin.append vps vis_t) := by
    rw [reachable_allIndexTele_iff]
    obtain ⟨ζ₂, E₂, I₂, pre₂, hauxH_eq, _, hI₂, -, -⟩ := hE.inductiveWF aux.head
    have hI_a_eq : I_a = I₂.map ((Sigs.Prefix.step (sig := .inductive aux.containerSig) .refl) ≫ pre₂.sigs) := by
      have h1 := Env.get_map pre₂ (Head.here (sig := .inductive aux.containerSig))
      rw [← hauxH_eq] at h1
      have h2 : I_a = ((E₂.snoc (.inductive I₂)).get .here).block.map pre₂.sigs := by
        dsimp only [I_a]; rw [h1, Entry.block_map]
      rw [show ((E₂.snoc (.inductive I₂)).get .here).block = I₂.map (.step .refl) from rfl] at h2
      simpa [Inductive.map_comp] using h2
    intro i
    let i' : Fin (aux.containerSig.nindices aux.sort) := i.cast aux.nindices_eq.symm
    let pre_a : E₂.as ⟶ E.as := Env.Prefix.step .refl ≫ pre₂
    have hpre_a_sigs : pre_a.sigs = Sigs.Prefix.step .refl ≫ pre₂.sigs :=
      Env.forget.map_comp _ _
    have hti := Defeq.instLevel ls_a (Defeq.map pre_a ((hI₂.ctors aux.sort c').targetIndices i'))
    have hE_sem := hsoundE hti (Fin.append vps_a vfds_a) (by
      have hctx_eq : ((I₂.params ++ (I₂.ctors aux.sort c').ordinaryTele).map pre_a.sigs){ls_a} =
          (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} := by
        rw [hpre_a_sigs, hI_a_eq, Ctx.map_append]
        simp [Inductive.map, Ctor.map]
      rw [hctx_eq]; exact hctx_a)
    have hmem_i := hE_sem.mem
    have hterm_eq : (((I₂.ctors aux.sort c').targetIndices i').map pre_a.sigs){ls_a} =
        ((I_a.ctors aux.sort c').targetIndices i'){ls_a} := by rw [hpre_a_sigs, hI_a_eq]; rfl
    have hty_eq : ((I₂.indexType Level.param aux.sort (fun p => .var ⟨p.val, by omega⟩)
        (I₂.ctors aux.sort c').targetIndices i').map pre_a.sigs){ls_a} =
        I_a.indexType ls_a aux.sort (fun p => .var ⟨p.val, by omega⟩)
          (fun j => ((I_a.ctors aux.sort c').targetIndices j){ls_a}) i' := by
      rw [Inductive.indexType_map, Inductive.indexType_instL, hpre_a_sigs, hI_a_eq]; rfl
    rw [hterm_eq, hty_eq] at hmem_i
    change vis_t i ∈ ε[Fin.append vps vis_t]⟦
      I_a.indexType ls_a aux.sort
        (I.auxParams η a ls (fun p => .var (p.castAdd _)))
        (fun j => .var (Fin.natAdd ι.nparams (j.cast aux.nindices_eq))) i'⟧
    rw [Inductive.indexType, Expr.denote_subst] at hmem_i ⊢
    have hval_eq :
        (fun v : Fin (aux.containerSig.nparams + i'.val) =>
          ε[Fin.append vps_a vfds_a]⟦Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun prev : Fin i'.val => ((I_a.ctors aux.sort c').targetIndices (prev.castLE i'.isLt.le)){ls_a}) v⟧) =
        (fun v : Fin (aux.containerSig.nparams + i'.val) =>
          ε[Fin.append vps vis_t]⟦Fin.append (I.auxParams η a ls (fun p => .var (p.castAdd _)))
            (fun prev : Fin i'.val => .var (Fin.natAdd ι.nparams ((prev.castLE i'.isLt.le).cast aux.nindices_eq))) v⟧) := by
      funext v; cases v using Fin.addCases with
      | left q =>
        simp only [Fin.append_left, Expr.denote, Inductive.auxParams, Expr.denote_subst]
        have hq : (⟨q.val, by omega⟩ : Fin (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c').nfields)) =
            q.castAdd _ := by ext; rfl
        rw [hq, Fin.append_left]
      | right g =>
        rw [Fin.append_right, Fin.append_right]
        simp only [Expr.denote, Fin.append_right, vis_t]
        exact congrArg (fun x => ε[Fin.append vps_a vfds_a]⟦((I_a.ctors aux.sort c').targetIndices x){ls_a}⟧) (by ext; rfl)
    rw [hval_eq] at hmem_i
    exact hmem_i
  have hctor_mem : ε (.ctor aux.head aux.sort c' ls_a vps_a vfds_a vrec_a) ∈
      ε[Fin.append vps vis_t]⟦I.sortType η (.inr a) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    have hc := (m.sound.inductivePublic aux.head ls_a).ctor_mem aux.sort c' vps_a vfds_a vrec_a hctx_a hrec_a
    simp only [Inductive.sortType, Expr.denote]
    have hpa : (fun q => ε[Fin.append vps vis_t]⟦I.auxParams η a ls (fun p => .var (p.castAdd _)) q⟧) = vps_a := by
      funext q
      simp only [Inductive.auxParams, Expr.denote_subst, vps_a]
      congr 1; funext p; exact Fin.append_left vps vis_t p
    have hia : (fun j : Fin (aux.containerSig.nindices aux.sort) =>
        Fin.append vps vis_t (Fin.natAdd ι.nparams (j.cast aux.nindices_eq))) =
        (fun j => ε[Fin.append vps_a vfds_a]⟦((I_a.ctors aux.sort c').targetIndices j){ls_a}⟧) := by
      funext j; simp [vis_t]
    rw [hpa, hia]
    exact hc
  have hcase_eq : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
      E.allCaseType η ls ps ms (.inr a) c⟧ =
      Aczel.app (Aczel.apps (vms (.inr a)) vis_t) (ε (.ctor aux.head aux.sort c' ls_a vps_a vfds_a vrec_a)) := by
    have hcp : ∀ p, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.auxCtors a c).caseParams ps p⟧ = vps p := fun p => by
      simp only [AuxCtorSig.caseParams, AuxCtorSig.fieldParams]
      rw [denote_wkN_append, denote_wkN_append, denote_wkN_append, hps_val p]
    have hco : ∀ f, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.auxCtors a c).caseOrdinary f⟧ = vfds f := fun f => by
      simp only [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]
      rw [denote_wkN_append, denote_wkN_append]; simp [Expr.denote]
    have hcr : ∀ r, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (ι.auxCtors a c).caseRecursive r⟧ = vrecFds r := fun r => by
      simp only [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive]
      rw [denote_wkN_append]; simp [Expr.denote]
    have hpa_case : ∀ q, ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (E.get η).block.auxParams η a ls ((ι.auxCtors a c).caseParams ps) q⟧ = vps_a q := fun q => by
      rw [Inductive.auxParams, Expr.denote_subst, show (fun p => _) = vps from funext hcp]
    have hms_case : ε[Fin.append (Fin.append (Fin.append γ vfds) vrecFds) vihs]⟦
        (((ms (.inr a)).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields).wkN
          (ι.auxCtors a c).nIhs⟧ = vms (.inr a) := by
      rw [denote_wkN_append, denote_wkN_append, denote_wkN_append, hms_val (.inr a)]
    simp only [Env.allCaseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps, hms_case]
    congr 1
    · congr 1; funext i
      simp only [Env.allTargetIndex, Ctor.targetIndex, Expr.denote_subst]
      congr 1; funext x; cases x using Fin.addCases with
      | left q =>
        rw [Fin.append_left, Fin.append_left]
        exact hpa_case q
      | right f =>
        rw [Fin.append_right, Fin.append_right]
        exact hco (f.cast (aux.ctorArity_eq c).1)
    · simp only [Inductive.auxCtorTerm, Expr.denote]
      congr 2
      · funext q; exact hpa_case q
      · funext f; exact hco (f.cast (aux.ctorArity_eq c).1)
      · funext r; exact hcr (r.cast (aux.ctorArity_eq c).2)
  rw [hcase_eq, hvms_app (.inr a) vis_t _ hvis_t hctor_mem, ite_eq_left hR_aux]
  exact proof_mem_verum

/-- Standalone `Prop`-level induction principle for any modeled inductive block `η` in `E`,
derived directly from `SemRules.recr` at `l = .zero` without modifying `Inductive.PublicSound`.

For any semantic predicate family `R : (t : ι.SortIdx) → Slots (ι.allNindices t) → ZFSet → Prop`
closed under every primary constructor (given `R` on its recursive fields) and every advertised
auxiliary constructor (given `R` on its `(M8)` IH slots), `R s vis v` holds for every reachable
index tuple `vis` and every element `v` of `sortType η s ls vps vis`. -/
theorem Inductive.PublicSound.propInd {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (m : Env.Model.{u} E) (hE : EnvWF E)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (hvps : m.atoms[![]] ⊨ vps : (E.get η).block.params{ls})
    (R : (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} → Prop)
    (hPrim : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
      (vfds : Slots.{u} (ι.ctors s₀ c).nfields)
      (vrecFds : Slots.{u} (ι.ctors s₀ c).nrecFields),
      let I := (E.get η).block
      m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s₀ c).ordinaryTele){ls} →
      (∀ r, vrecFds r ∈ m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).recursive r).instantiatedType I η ls
          (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (r : Fin (ι.ctors s₀ c).nrecFields)
         (vd : Slots.{u} ((ι.ctors s₀ c).recursiveArity r)),
        m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
          (I.params ++ (I.ctors s₀ c).ordinaryTele ++ ((I.ctors s₀ c).recursive r).tele){ls} →
        R ((ι.ctors s₀ c).recursiveTarget r)
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦((((I.ctors s₀ c).recursive r).indices i).instSelf η){ls}⟧)
          (Aczel.apps (vrecFds r) vd)) →
      R (.inl s₀)
        (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).targetIndices i){ls}⟧)
        (m.atoms (.ctor η s₀ c ls vps vfds vrecFds)))
    (hAux : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
      (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
      (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields),
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let ls_a := I.auxLevels a ls
      let vps_a : Slots.{u} aux.containerSig.nparams :=
        fun q => m.atoms[vps]⟦((aux.params q).instSelf η){ls}⟧
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} →
      (∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f)),
        Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
          (Ctx.denote m.atoms ![] ((((aux.ctors c).ihTele f).instSelf η){ls}))
          (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd) →
        R ((ι.auxCtors a c).ihTarget f)
          (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
            (((aux.ctors c).ihIndices f i).instSelf η){ls}⟧)
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) →
      R (.inr a)
        (fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧)
        (m.atoms (.ctor aux.head aux.sort c' ls_a vps_a
          (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
          (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))))) :
    ∀ (s : ι.SortIdx) (vis : Slots.{u} (ι.allNindices s)) (v : ZFSet.{u}),
      Reachable (· = vps) (Ctx.denote m.atoms ![] (E.allIndexTele η ls s .var)) (Fin.append vps vis) →
      v ∈ m.atoms[Fin.append vps vis]⟦(E.get η).block.sortType η s ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ →
      R s vis v := by
  classical
  intro s vis v hvis hv
  let ε := m.atoms
  let I := (E.get η).block
  obtain ⟨ζ₁, E₁, I₁, pre₁, hη_eq, hE₁, hI₁, -, -⟩ := hE.inductiveWF η
  have hI_eq : I = I₁.map ((Sigs.Prefix.step (sig := .inductive ι) .refl) ≫ pre₁.sigs) := by
    have h1 := Env.get_map pre₁ (Head.here (sig := .inductive ι))
    rw [← hη_eq] at h1
    have h2 : (E.get η).block = ((E₁.snoc (.inductive I₁)).get .here).block.map pre₁.sigs := by
      rw [h1, Entry.block_map]
    rw [show ((E₁.snoc (.inductive I₁)).get .here).block = I₁.map (.step .refl) from rfl] at h2
    simpa [Inductive.map_comp] using h2
  -- Semantic Prop-motives `vms t`
  let vms : ι.SortIdx → ZFSet.{u} := fun t =>
    SemTele.lam
      (fun δ =>
        if R t (fun i => δ (Fin.natAdd ι.nparams i).castSucc) (δ (Fin.last _))
        then verum else falsum)
      (Ctx.denote ε ![] (E.allMotiveTele η ls .var t))
      vps
  have hvms_mem : ∀ t : ι.SortIdx,
      vms t ∈ ε[vps]⟦E.allMotiveType η ls .var .zero t⟧ := by
    intro t
    rw [Env.allMotiveType, Realizes.denote.denotes_pi (reach := (· = vps)) rfl
      (cod := fun _ => S_ 0) (fun _ _ => by simp [Expr.denote, Level.eval_zero])]
    refine Reachable.lam_mem_pi (reach := (· = vps)) (fun δ _ => ?_) vps rfl
    change (if R t _ _ then verum else falsum) ∈ truth
    split <;> simp
  have hvms_app : ∀ (t : ι.SortIdx) (vis' : Slots.{u} (ι.allNindices t)) (v' : ZFSet.{u}),
      Reachable (· = vps) (Ctx.denote ε ![] (E.allIndexTele η ls t .var)) (Fin.append vps vis') →
      v' ∈ ε[Fin.append vps vis']⟦I.sortType η t ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ →
      Aczel.app (Aczel.apps (vms t) vis') v' =
        (if R t vis' v' then verum else falsum) := by
    intro t vis' v' hvis' hv'
    have hinit : Fin.init (Slots.snoc (Fin.append vps vis') v') = Fin.append vps vis' :=
      Fin.init_snoc (α := fun _ => ZFSet.{u}) v' (Fin.append vps vis')
    have hlast : Slots.snoc (Fin.append vps vis') v' (Fin.last _) = v' :=
      Fin.snoc_last (α := fun _ => ZFSet.{u}) v' (Fin.append vps vis')
    have hreach : Reachable (· = vps) (Ctx.denote ε ![] (E.allMotiveTele η ls .var t))
        (Slots.snoc (Fin.append vps vis') v') := by
      unfold Env.allMotiveTele
      change Reachable (· = vps)
        ((Ctx.denote ε ![] (E.allIndexTele η ls t .var)).snoc _)
        (Slots.snoc (Fin.append vps vis') v')
      refine .snoc (by rw [hinit]; exact hvis') ?_
      change Slots.snoc (Fin.append vps vis') v' (Fin.last _) ∈
        ε[Fin.init (Slots.snoc (Fin.append vps vis') v')]⟦
          I.sortType η t ls (fun p => (Expr.var p).wkN _) (fun i => .var (Fin.natAdd _ i))⟧
      rw [hlast, hinit]
      simpa [Expr.var_wkN] using hv'
    have happ := Reachable.app_lam (leaf := fun δ =>
      if R t (fun i => δ (Fin.natAdd ι.nparams i).castSucc) (δ (Fin.last _))
      then verum else falsum) hreach
    change Aczel.app (SemTele.app (Ctx.denote ε ![] (E.allIndexTele η ls t .var))
        (Fin.init (Slots.snoc (Fin.append vps vis') v')) (vms t))
        ((Slots.snoc (Fin.append vps vis') v') (Fin.last _)) = _ at happ
    rw [SemTele.app_eq_apps, hinit, hlast] at happ
    have hvis_eq : (fun i : Fin (ι.allNindices t) =>
        Slots.snoc (Fin.append vps vis') v' (Fin.natAdd ι.nparams i).castSucc) = vis' := by
      funext i
      rw [Slots.snoc, Fin.snoc_castSucc, Fin.append_right]
    have hidx_eq : (fun i : Fin (ι.allNindices t) =>
        Fin.append vps vis' (Fin.natAdd ι.nparams i)) = vis' := by
      funext i; exact Fin.append_right vps vis' i
    rw [hvis_eq, hidx_eq] at happ
    exact happ
  -- Compact context `γ` holding `vps`, `vms`, a single `∅` slot for all minors, `vis`, `v`
  let nBase := ι.nparams + ι.nsorts + ι.nnested + 1
  let n := nBase + ι.allNindices s + 1
  let γ_prefix : Slots.{u} nBase :=
    Slots.snoc (Fin.append (Fin.append vps (fun s₀ => vms (.inl s₀))) (fun a => vms (.inr a))) ∅
  let γ : Slots.{u} n := Slots.snoc (Fin.append γ_prefix vis) v
  let ps : Fin ι.nparams → Expr ζ 0 n := fun p =>
    .var (((((p.castAdd ι.nsorts).castAdd ι.nnested).castSucc).castAdd (ι.allNindices s)).castSucc)
  let ms : ι.SortIdx → Expr ζ 0 n := fun t =>
    match t with
    | .inl s₀ => .var ((((Fin.natAdd ι.nparams s₀).castAdd ι.nnested).castSucc).castAdd (ι.allNindices s) |>.castSucc)
    | .inr a => .var (((Fin.natAdd (ι.nparams + ι.nsorts) a).castSucc).castAdd (ι.allNindices s) |>.castSucc)
  let mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ 0 n := fun _ _ =>
    .var (((Fin.last (ι.nparams + ι.nsorts + ι.nnested)).castAdd (ι.allNindices s)).castSucc)
  let is : Fin (ι.allNindices s) → Expr ζ 0 n := fun i =>
    .var ((Fin.natAdd nBase i).castSucc)
  let maj : Expr ζ 0 n := .var (Fin.last (nBase + ι.allNindices s))
  have hps_val : ∀ p, ε[γ]⟦ps p⟧ = vps p := fun p => by
    simp [Expr.denote, ps, γ, γ_prefix, Slots.snoc, Fin.snoc_castSucc]
  have hms_val : ∀ t, ε[γ]⟦ms t⟧ = vms t := fun t => by
    cases t with
    | inl s₀ =>
      simp only [Expr.denote, ms, γ, γ_prefix, Slots.snoc]
      rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
    | inr a =>
      simp only [Expr.denote, ms, γ, γ_prefix, Slots.snoc]
      rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.append_right]
  have hmins_val : ∀ t c, ε[γ]⟦mins t c⟧ = ∅ := fun _ _ => by
    simp only [Expr.denote, mins, γ, γ_prefix, Slots.snoc]
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.snoc_last]
  have his_val : ∀ i, ε[γ]⟦is i⟧ = vis i := fun i => by
    simp only [Expr.denote, is, γ, Slots.snoc]
    rw [Fin.snoc_castSucc, Fin.append_right]
  have hmaj_val : ε[γ]⟦maj⟧ = v := by
    simp [Expr.denote, maj, γ, Slots.snoc, Fin.snoc_last]
  have hatoms_id : AtomsMap (𝟙 ζ) ε ε :=
    funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)
  have hrules := (m.sound.inductivePublic η ls).rules .refl hatoms_id
  have hη_id : η.map (Env.Prefix.refl (E := E)).sigs = η := (Head.functor _).map_id_apply _ η
  rw [hη_id] at hrules
  have hrecr := hrules.recr (n := n) (γ := γ) (s := s) (l := .zero)
    (ps₁ := ps) (ps₂ := ps) (ms₁ := ms) (ms₂ := ms)
    (mins₁ := mins) (mins₂ := mins) (is₁ := is) (is₂ := is) (maj₁ := maj) (maj₂ := maj)
    (Inductive.RecAllowed.zero ls)
    (fun p => ⟨rfl, by
      rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst,
        show (fun q => ε[γ]⟦ps q⟧) = vps from funext hps_val, hps_val p]
      exact hvps p⟩)
    (fun t => ⟨rfl, by
      have hsub : E.allMotiveType η ls ps .zero t =
          (E.allMotiveType η ls .var .zero t).subst ps := by
        rw [Env.allMotiveType_subst]; rfl
      rw [hsub, Expr.denote_subst, show (fun q => ε[γ]⟦ps q⟧) = vps from funext hps_val, hms_val t]
      exact hvms_mem t⟩)
    (fun t c => ⟨rfl, by
      rw [hmins_val t c, Env.allCaseFnType,
        Realizes.denote.denotes_pi (reach := (· = γ)) rfl
          (cod := fun δ => ε[δ]⟦E.allCaseType η ls ps ms t c⟧) (fun _ _ => rfl)]
      rw [← SemTele.lam_const_empty (Ctx.denote ε ![] (E.allCaseTele η ls ps ms t c)) γ]
      refine Reachable.lam_mem_pi (reach := (· = γ)) (fun δ hδ => ?_) γ rfl
      cases t with
      | inl s₀ =>
        exact propInd_case_inl pre₁ m hE hI₁ η hη_eq hI_eq ls vps hvps R vms hvms_app
          γ ps ms hps_val hms_val s₀ c (hPrim s₀ c) δ hδ
      | inr a =>
        exact propInd_case_inr pre₁ m hE hI₁ η hη_eq hI_eq ls vps hvps R vms hvms_app
          γ ps ms hps_val hms_val a c (hAux a c) δ hδ
    ⟩)
    (fun i => ⟨rfl, by
      have hi := reachable_allIndexTele_iff.mp hvis i
      have hsub : E.allIndexType η ls s ps is i =
          (E.allIndexType η ls s (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
            (Fin.append ps is) := by
        rw [Env.allIndexType_subst]; congr 1 <;> (funext x; simp)
      rw [hsub, Expr.denote_subst, his_val i]
      have hval : (fun v => ε[γ]⟦Fin.append ps is v⟧) = Fin.append vps vis := by
        funext v; cases v using Fin.addCases with
        | left p => simp [hps_val p]
        | right j => simp [his_val j]
      rwa [hval]⟩)
    ⟨rfl, by
      have hsub : I.sortType η s ls ps is =
          (I.sortType η s ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
            (Fin.append ps is) := by
        rw [Inductive.sortType_subst]; congr 1 <;> (funext x; simp)
      rw [hsub, Expr.denote_subst, hmaj_val]
      have hval : (fun v => ε[γ]⟦Fin.append ps is v⟧) = Fin.append vps vis := by
        funext v; cases v using Fin.addCases with
        | left p => simp [hps_val p]
        | right j => simp [his_val j]
      rwa [hval]⟩
  have hmem := hrecr.mem
  simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, hms_val, hmaj_val,
    show (fun i => ε[γ]⟦is i⟧) = vis from funext his_val] at hmem
  rw [hvms_app s vis v hvis hv] at hmem
  by_contra hnot
  rw [ite_eq_right hnot] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- Primary-sort specialization of `Inductive.PublicSound.propInd`. -/
theorem Inductive.PublicSound.propInd_primary {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (m : Env.Model.{u} E) (hE : EnvWF E)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams)
    (hvps : m.atoms[![]] ⊨ vps : (E.get η).block.params{ls})
    (R : (t : ι.SortIdx) → Slots.{u} (ι.allNindices t) → ZFSet.{u} → Prop)
    (hPrim : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
      (vfds : Slots.{u} (ι.ctors s₀ c).nfields)
      (vrecFds : Slots.{u} (ι.ctors s₀ c).nrecFields),
      let I := (E.get η).block
      m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s₀ c).ordinaryTele){ls} →
      (∀ r, vrecFds r ∈ m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).recursive r).instantiatedType I η ls
          (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (r : Fin (ι.ctors s₀ c).nrecFields)
         (vd : Slots.{u} ((ι.ctors s₀ c).recursiveArity r)),
        m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
          (I.params ++ (I.ctors s₀ c).ordinaryTele ++ ((I.ctors s₀ c).recursive r).tele){ls} →
        R ((ι.ctors s₀ c).recursiveTarget r)
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦((((I.ctors s₀ c).recursive r).indices i).instSelf η){ls}⟧)
          (Aczel.apps (vrecFds r) vd)) →
      R (.inl s₀)
        (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s₀ c).targetIndices i){ls}⟧)
        (m.atoms (.ctor η s₀ c ls vps vfds vrecFds)))
    (hAux : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
      (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
      (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields),
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let ls_a := I.auxLevels a ls
      let vps_a : Slots.{u} aux.containerSig.nparams :=
        fun q => m.atoms[vps]⟦((aux.params q).instSelf η){ls}⟧
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} →
      (∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
      (∀ (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f)),
        Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
          (Ctx.denote m.atoms ![] ((((aux.ctors c).ihTele f).instSelf η){ls}))
          (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd) →
        R ((ι.auxCtors a c).ihTarget f)
          (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦
            (((aux.ctors c).ihIndices f i).instSelf η){ls}⟧)
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) →
      R (.inr a)
        (fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧)
        (m.atoms (.ctor aux.head aux.sort c' ls_a vps_a
          (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
          (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)))))
    (s₀ : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s₀)) (v : ZFSet.{u})
    (hvis : m.atoms[![]] ⊨ Fin.append vps vis : ((E.get η).block.params ++ (E.get η).block.indices s₀){ls})
    (hv : v ∈ m.atoms (.ind η s₀ ls vps vis)) :
    R (.inl s₀) vis v := by
  apply Inductive.PublicSound.propInd m hE η ls vps hvps R hPrim hAux (.inl s₀) vis v
  · rw [Ctx.instL_append, semCtx_append_iff_reachable] at hvis
    simpa [Env.allIndexTele_inl, Inductive.indexTele, ctx_substN_id] using hvis.2
  · simpa [Inductive.sortType, Expr.denote] using hv

end Metalean
