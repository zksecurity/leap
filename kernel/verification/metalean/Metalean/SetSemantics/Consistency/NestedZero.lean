/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.PropInd
public import Metalean.SetSemantics.Consistency.NestedInductive
public import Metalean.SetSemantics.Soundness.NoRec
public import Metalean.Typing.NestedSupported
public import Metalean.SetTheory.ZFC.FixedPoint
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

/-!
# Zero-level set-theoretic model for nested inductive blocks (`NestedZero`)

Constructs the set-theoretic semantics at a ground level valuation `ls` where
`I.level{ls}.eval ![] = 0` for a genuinely nested inductive block `I` certified by
`I.NestedSupported₀ E₀` (Part B, Steps 2.1–2.5):

- Step 2.1: `PrimaryKeys`, level-sorted assignments `LevelSortedAt`, `InstGraph_ρ`, and `B_ρ`.
- Step 2.2: `ρ`-free operator `AuxStepPred` / `AuxOp`, closure under `B_ρ`, and `ρ`-independence
  of `Y_X`.
- Step 2.3: Strong induction on `rank` via `Inductive.PublicSound.propInd` identifying
  `Y_X = B_ρ` for every level-sorted `ρ` at `(ls, vps, X)`.
- Step 2.4: Monotonicity of `Y_X`, `PrimStepPred`, joint fixed point `(X*, Y*)` on `B_joint`,
  and `Y* = Y_{X*} = B_ρ`.
- Step 2.5: Global zero-level fibre `zeroSort` and `zero_publicSound : Inductive.PublicSound`
  at zero valuation `ls` for any global atom assignment extending `m.atoms` that is level-sorted
  at all valuations and agrees with `zeroSort` (and `∅` for `.ctor`/`.recr`) at `ls`.
-/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance] Classical.allZFSetDefinable

namespace NestedZero

/-! ## Section 1: Coding and semantic helpers -/

theorem empty_mem_S : ∀ n : Nat, (∅ : ZFSet.{u}) ∈ S_ n
  | 0 => falsum_mem_truth
  | _ + 1 => empty_mem_type

theorem append_snoc_init {a d : Nat} (γ : Slots.{u} a) (δ : Slots.{u} (d + 1)) :
    Fin.append γ δ = Slots.snoc (Fin.append γ (Fin.init δ)) (δ (Fin.last d)) := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    change Fin.append γ δ (Fin.last (a + d)) =
      Slots.snoc (Fin.append γ (Fin.init δ)) (δ (Fin.last d)) (Fin.last (a + d))
    have h : Fin.last (a + d) = Fin.natAdd a (Fin.last d) := by ext; simp
    rw [Slots.snoc, Fin.snoc_last, h, Fin.append_right]
  | cast u =>
    rw [Slots.snoc, Fin.snoc_castSucc]
    cases u using Fin.addCases with
    | left p =>
      have h : (p.castAdd d).castSucc = p.castAdd (d + 1) := by ext; rfl
      rw [h, Fin.append_left, Fin.append_left]
    | right x =>
      have h : (Fin.natAdd a x).castSucc = Fin.natAdd a x.castSucc := by ext; rfl
      rw [h, Fin.append_right, Fin.append_right]
      rfl

theorem reachable_snoc_iff {a b : Nat} {reach : Slots.{u} a → Prop}
    {Δ : SemTele.{u} a b} {dom : Dom.{u} b} {γ : Slots.{u} b} {x : ZFSet.{u}} :
    Reachable reach (Δ.snoc dom) (Slots.snoc γ x) ↔
      Reachable reach Δ γ ∧ x ∈ dom γ := by
  constructor
  · intro h
    cases h with
    | snoc hprev hx =>
      simpa [Slots.snoc] using And.intro hprev hx
  · rintro ⟨hprev, hx⟩
    exact Reachable.snoc (by simpa [Slots.snoc] using hprev) (by simpa [Slots.snoc] using hx)

/-- Encoded primary key `(s, vis)` as a `ZFSet`. -/
noncomputable def primKey {ι : IndSig} (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) :
    ZFSet.{u} :=
  pair (numeral s.val) (encode vis)

theorem primKey_inj {ι : IndSig} {s₁ s₂ : Fin ι.nsorts}
    {vis₁ : Slots.{u} (ι.nindices s₁)} {vis₂ : Slots.{u} (ι.nindices s₂)}
    (h : primKey s₁ vis₁ = primKey s₂ vis₂) :
    ∃ hs : s₁ = s₂, (hs ▸ vis₁) = vis₂ := by
  have ⟨h1, h2⟩ := pair_inj.mp h
  have hs : s₁ = s₂ := Fin.ext (numeral_injective h1)
  subst hs
  exact ⟨rfl, Encode.injective h2⟩

/-- Primary-sort truth value in `S_ 0 = truth` induced by a candidate subset `X ⊆ PrimaryKeys`. -/
noncomputable def sortOf {ι : IndSig} (X : ZFSet.{u}) (s : Fin ι.nsorts)
    (vis : Slots.{u} (ι.nindices s)) : ZFSet.{u} :=
  open Classical in
  if primKey s vis ∈ X then verum else falsum

theorem sortOf_mem_S0 {ι : IndSig} (X : ZFSet.{u}) (s : Fin ι.nsorts)
    (vis : Slots.{u} (ι.nindices s)) : sortOf X s vis ∈ S_ 0 := by
  unfold sortOf
  split
  · exact mem_truth.mpr (.inr rfl)
  · exact falsum_mem_truth

theorem sortOf_mono {ι : IndSig} {X X' : ZFSet.{u}} (h : X ⊆ X')
    (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) :
    sortOf X s vis ⊆ sortOf X' s vis := by
  unfold sortOf
  split
  · rename_i hmem
    rw [ite_eq_left (h hmem)]
  · exact empty_subset _

theorem mem_sortOf_iff {ι : IndSig} {X : ZFSet.{u}} {s : Fin ι.nsorts}
    {vis : Slots.{u} (ι.nindices s)} {v : ZFSet.{u}} :
    v ∈ sortOf X s vis ↔ primKey s vis ∈ X ∧ v = ∅ := by
  unfold sortOf
  split
  · rename_i hmem
    simp [hmem, proof]
  · rename_i hnot
    simp [hnot, falsum]

/-- Encoded auxiliary-graph entry `(k, (vis, v))` as a `ZFSet`. -/
noncomputable def auxTag {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) (v : ZFSet.{u}) :
    ZFSet.{u} :=
  pair (numeral k.val) (pair (encode vis) v)

theorem auxTag_inj {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {k₁ k₂ : Fin nStates}
    {vis₁ : Slots.{u} ((S k₁).sig.nindices (S k₁).sort)}
    {vis₂ : Slots.{u} ((S k₂).sig.nindices (S k₂).sort)}
    {v₁ v₂ : ZFSet.{u}}
    (h : auxTag S k₁ vis₁ v₁ = auxTag S k₂ vis₂ v₂) :
    ∃ hk : k₁ = k₂, (hk ▸ vis₁) = vis₂ ∧ v₁ = v₂ := by
  have ⟨h1, h2⟩ := pair_inj.mp h
  have hk : k₁ = k₂ := Fin.ext (numeral_injective h1)
  subst hk
  have ⟨hvis, hv⟩ := pair_inj.mp h2
  exact ⟨rfl, Encode.injective hvis, hv⟩

/-- Fibre of a tagged auxiliary graph `U : ZFSet` at state `k` and index tuple `vis`. -/
noncomputable def auxFiber {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (U : ZFSet.{u}) (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) :
    ZFSet.{u} :=
  (image snd (image snd U)).sep (fun w => auxTag S k vis w ∈ U)

theorem mem_auxFiber {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {U : ZFSet.{u}} {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)}
    {w : ZFSet.{u}} :
    w ∈ auxFiber S U k vis ↔ auxTag S k vis w ∈ U := by
  unfold auxFiber
  rw [mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨pair (encode vis) w, ?_, snd_pair _ _⟩
  exact mem_image.mpr ⟨auxTag S k vis w, h, snd_pair _ _⟩

theorem auxFiber_mono {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {U U' : ZFSet.{u}} (h : U ⊆ U')
    (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) :
    auxFiber S U k vis ⊆ auxFiber S U' k vis := fun _ hw =>
  mem_auxFiber.mpr (h (mem_auxFiber.mp hw))

/-! ### Renaming, `Ctx.renameN`, `TeleEqNoRec`, and `TeleIdxEqNoRec` semantics -/

theorem ren_liftN_castLE_apply {base nF d : Nat} (h : base ≤ nF) (v : Var (base + d)) :
    (Ren.liftN (Fin.castLE h) d v).val =
      if v.val < base then v.val else nF + (v.val - base) := by
  induction d with
  | zero =>
    have hv : v.val < base := v.isLt
    simp [Ren.liftN, hv]
  | succ d ih =>
    cases v using Fin.lastCases with
    | last =>
      change (Ren.lift (Ren.liftN (Fin.castLE h) d) (Fin.last (base + d))).val = _
      rw [Ren.lift_last]
      simp [show ¬ (base + d < base) by omega]
    | cast v =>
      change (Ren.lift (Ren.liftN (Fin.castLE h) d) v.castSucc).val = _
      rw [Ren.lift_castSucc]
      simpa using ih v

theorem append_comp_wkInsertCastRen {base nF d₁ d₂ : Nat} (h : base ≤ nF) (hd : d₁ = d₂)
    (γ : Slots.{u} nF) (δ : Slots.{u} d₂) :
    Fin.append γ δ ∘ wkInsertCastRen h hd =
      Fin.append (fun v : Var base => γ (Fin.castLE h v)) (fun x : Fin d₁ => δ (x.cast hd)) := by
  funext v
  simp only [Function.comp_apply]
  cases v using Fin.addCases with
  | left u =>
    rw [Fin.append_left]
    have hv : (wkInsertCastRen h hd (u.castAdd d₁)).val = u.val := by
      simp only [wkInsertCastRen, Fin.val_cast, ren_liftN_castLE_apply, Fin.val_castAdd, u.isLt, ↓reduceIte]
    have hidx : wkInsertCastRen h hd (u.castAdd d₁) = (Fin.castLE h u).castAdd d₂ := by
      ext; simpa using hv
    rw [hidx, Fin.append_left]
  | right x =>
    rw [Fin.append_right]
    have hv : (wkInsertCastRen h hd (Fin.natAdd base x)).val = nF + x.val := by
      simp only [wkInsertCastRen, Fin.val_cast, ren_liftN_castLE_apply, Fin.val_natAdd,
        show ¬ (base + x.val < base) by omega, ↓reduceIte]
      omega
    have hidx : wkInsertCastRen h hd (Fin.natAdd base x) = Fin.natAdd nF (x.cast hd) := by
      ext; simpa using hv
    rw [hidx, Fin.append_right]

theorem denote_wkInsertCastRen {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {base nF d₁ d₂ : Nat} (h : base ≤ nF) (hd : d₁ = d₂)
    (e : Expr ζ 0 (base + d₁)) (γ : Slots.{u} nF) (δ : Slots.{u} d₂) :
    ε[Fin.append γ δ]⟦e.rename (wkInsertCastRen h hd)⟧ =
      ε[Fin.append (fun v : Var base => γ (Fin.castLE h v)) (fun x : Fin d₁ => δ (x.cast hd))]⟦e⟧ := by
  rw [Expr.denote_rename, append_comp_wkInsertCastRen h hd γ δ]

theorem ctx_renameN_instL {ζ : Sigs} {ℓ ℓ' m n : Nat} (ls : Param ℓ → Level ℓ')
    (ρ : Ren m n) {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) :
    (Ctx.renameN ρ Δ){ls} = Ctx.renameN ρ (Δ{ls}) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc ((Ctx.renameN ρ Δ){ls}) ((t.rename (ρ.liftN k)){ls}) =
      Tele.snoc (Ctx.renameN ρ (Δ{ls})) ((t{ls}).rename (ρ.liftN k))
    rw [ih, Expr.instL_rename]

theorem reachable_renameN_castLE_iff {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {base nF : Nat} (h : base ≤ nF) {d : Nat} (Δ : Ctx ζ 0 base (base + d))
    (γ : Slots.{u} nF) (δ : Slots.{u} d) :
    Reachable (· = γ) (Ctx.denote ε ![] (Ctx.renameN (Fin.castLE h) Δ)) (Fin.append γ δ) ↔
    Reachable (· = fun v => γ (Fin.castLE h v)) (Ctx.denote ε ![] Δ)
      (Fin.append (fun v => γ (Fin.castLE h v)) δ) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hδ : δ = ![] := Subsingleton.elim _ _
    subst hδ
    constructor <;> intro _ <;> exact .nil (by funext v; simp)
  | snoc d Δ t ih =>
    rw [append_snoc_init, append_snoc_init]
    change Reachable (· = γ) ((Ctx.denote ε ![] (Ctx.renameN (Fin.castLE h) Δ)).snoc _) _ ↔
      Reachable (· = _) ((Ctx.denote ε ![] Δ).snoc _) _
    rw [reachable_snoc_iff, reachable_snoc_iff]
    have hren : ε[Fin.append γ (Fin.init δ)]⟦t.rename (Ren.liftN (Fin.castLE h) d)⟧ =
        ε[Fin.append (fun v => γ (Fin.castLE h v)) (Fin.init δ)]⟦t⟧ := by
      have h1 := denote_wkInsertCastRen (ε := ε) h rfl t γ (Fin.init δ)
      have hwk : wkInsertCastRen h rfl = Ren.liftN (Fin.castLE h) d := by
        funext v; simp [wkInsertCastRen]
      simpa only [hwk, Fin.cast_refl, id_eq] using h1
    dsimp only
    rw [hren, ih (Fin.init δ)]

theorem reachable_castEnd_iff {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {a d₁ d₂ : Nat} (hd : d₁ = d₂) (Δ : Ctx ζ 0 a (a + d₁))
    (γ : Slots.{u} a) (δ : Slots.{u} d₂) :
    Reachable (· = γ) (Ctx.denote ε ![] (Δ.castEnd (by omega : a + d₁ = a + d₂))) (Fin.append γ δ) ↔
    Reachable (· = γ) (Ctx.denote ε ![] Δ) (Fin.append γ (fun x => δ (x.cast hd))) := by
  subst hd
  rfl

/-- `TeleEqNoRec` preserves `Reachable` under any model extension satisfying `soundness_noRec`. -/
theorem teleEqNoRec_reachable_iff {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls vps vis, ρ (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {ℓ n : Nat} (ls : Fin ℓ → Level 0)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {γ : Slots.{u} n} (hγ : ρ[![]] ⊨ γ : Γ{ls})
    {b : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n b}
    (heq : TeleEqNoRec E₀ I Γ Δ₁ Δ₂) :
    ∀ δ : Slots.{u} b,
      Reachable (· = γ) (Ctx.denote ρ ![] Δ₁{ls}) δ ↔
      Reachable (· = γ) (Ctx.denote ρ ![] Δ₂{ls}) δ := by
  induction heq with
  | nil =>
    intro δ
    constructor <;> intro h <;> exact h
  | @snoc b' Δ₁' Δ₂' A B hΔ hAB ih =>
    intro δ
    rw [← Fin.snoc_init_self δ]
    change Reachable (· = γ) ((Ctx.denote ρ ![] Δ₁'{ls}).snoc _) (Slots.snoc _ _) ↔
      Reachable (· = γ) ((Ctx.denote ρ ![] Δ₂'{ls}).snoc _) (Slots.snoc _ _)
    rw [reachable_snoc_iff, reachable_snoc_iff]
    constructor
    · rintro ⟨hr, hmem⟩
      refine ⟨(ih _).mp hr, ?_⟩
      have hsem : ρ[![]] ⊨ Fin.init δ : (Γ ++ Δ₁'){ls} := by
        rw [Ctx.instL_append]
        exact SemCtx.of_reachable_denote hγ hr
      have hty := typeEq_noRec_denote m hatoms hself (TypeEqR.instLevel ls hAB) (Fin.init δ) hsem
      dsimp only at hmem ⊢
      rwa [← hty]
    · rintro ⟨hr, hmem⟩
      have hr₁ := (ih _).mpr hr
      refine ⟨hr₁, ?_⟩
      have hsem : ρ[![]] ⊨ Fin.init δ : (Γ ++ Δ₁'){ls} := by
        rw [Ctx.instL_append]
        exact SemCtx.of_reachable_denote hγ hr₁
      have hty := typeEq_noRec_denote m hatoms hself (TypeEqR.instLevel ls hAB) (Fin.init δ) hsem
      dsimp only at hmem ⊢
      rwa [hty]

/-- `TeleIdxEqNoRec` gives equal denotations for every index under any level-sorted `ρ`. -/
theorem teleIdxEqNoRec_denote_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls vps vis, ρ (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {ℓ n ℓ₀ a k : Nat} (ls : Fin ℓ → Level 0)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ_idx : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + k)}
    {ls_t : Fin ℓ₀ → Level ℓ}
    {ps_t : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is₁ is₂ : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : TeleIdxEqNoRec E₀ I Γ Δ_idx ls_t ps_t is₁ is₂)
    {γ : Slots.{u} n} (hγ : ρ[![]] ⊨ γ : Γ{ls}) :
    ∀ i : Fin k, ρ[γ]⟦(is₁ i){ls}⟧ = ρ[γ]⟦(is₂ i){ls}⟧ := fun i =>
  (soundness_noRec m hatoms hself (DefeqR.instLevel ls (h i)) γ hγ).eq

/-- `TeleIdxEqNoRec` gives reachability of `is₁` in `Δ_idx` under any level-sorted `ρ`. -/
theorem teleIdxEqNoRec_reachable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls vps vis, ρ (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    {ℓ n ℓ₀ a k : Nat} (ls : Fin ℓ → Level 0)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ_idx : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + k)}
    {ls_t : Fin ℓ₀ → Level ℓ}
    {ps_t : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is₁ is₂ : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : TeleIdxEqNoRec E₀ I Γ Δ_idx ls_t ps_t is₁ is₂)
    {γ : Slots.{u} n} (hγ : ρ[![]] ⊨ γ : Γ{ls}) :
    Reachable (· = fun q => ρ[γ]⟦(ps_t q){ls}⟧)
      (Ctx.denote ρ ![] Δ_idx{ls_t{ls}})
      (Fin.append (fun q => ρ[γ]⟦(ps_t q){ls}⟧) (fun i => ρ[γ]⟦(is₁ i){ls}⟧)) := by
  let vps' := fun q => ρ[γ]⟦(ps_t q){ls}⟧
  let vis' := fun i => ρ[γ]⟦(is₁ i){ls}⟧
  have hmem : ∀ i : Fin k,
      vis' i ∈ ρ[Fin.append vps' (fun prev : Fin i.val => vis' (prev.castLE i.isLt.le))]⟦
        (Δ_idx.proj i){ls_t{ls}}⟧ := by
    intro i
    have hm := (soundness_noRec m hatoms hself (DefeqR.instLevel ls (h i)) γ hγ).mem
    rw [Expr.instL_subst, Expr.denote_subst] at hm
    have hinst : ((Δ_idx.proj i){ls_t}){ls} = (Δ_idx.proj i){ls_t{ls}} :=
      Expr.instL_instL ls_t ls (Δ_idx.proj i)
    rw [hinst] at hm
    have hsub : (fun x => ρ[γ]⟦(InstLevel.inst ls (Fin.append ps_t fun prev : Fin i.val =>
        is₁ (prev.castLE i.isLt.le))) x⟧) =
        Fin.append vps' (fun prev : Fin i.val => vis' (prev.castLE i.isLt.le)) := by
      funext x; cases x using Fin.addCases with
      | left q => simp [vps', InstLevel.inst]
      | right prev => simp [vis', InstLevel.inst]
    rw [hsub] at hm
    exact hm
  clear h hγ
  have hgen : ∀ {mIdx : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) 0 a (a + mIdx))
      (ws : Slots.{u} mIdx),
      (∀ i : Fin mIdx, ws i ∈ ρ[Fin.append vps' (fun prev : Fin i.val => ws (prev.castLE i.isLt.le))]⟦Δ.proj i⟧) →
      Reachable (· = vps') (Ctx.denote ρ ![] Δ) (Fin.append vps' ws) := by
    intro mIdx Δ
    induction Δ using Tele.addInduction with
    | nil =>
      intro ws _
      have : ws = ![] := Subsingleton.elim _ _
      rw [this]; exact .nil (by funext q; simp)
    | snoc j Δ ty ih =>
      intro ws hm
      rw [append_snoc_init]
      change Reachable (· = vps') ((Ctx.denote ρ ![] Δ).snoc _) _
      rw [reachable_snoc_iff]
      refine ⟨ih (Fin.init ws) (fun i => by
        have hi := hm i.castSucc
        simpa [Ctx.proj_castSucc, Fin.init] using hi), ?_⟩
      have hlast := hm (Fin.last j)
      rw [Ctx.proj_last] at hlast
      exact hlast
  exact hgen Δ_idx{ls_t{ls}} vis' (fun i => by rw [← Ctx.proj_instL]; exact hmem i)

/-! ## Section 2: Step 2.1 — Level-sorted assignments, `PrimaryKeys`, `InstGraph_ρ`, and `B_ρ` -/

section ZeroConstruction

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
variable (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
variable {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
variable (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))

/-- A global atom assignment `ρ` is *level-sorted at `(ls, vps, X)`* if it extends `m.atoms`,
maps every primary sort atom of `.here` into its universe `S_ (I.level{ls'}.eval ![])`, and
agrees with `sortOf X` at `(ls, vps)`. -/
structure LevelSortedAt (I : Inductive ζ₀ ι) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (X : ZFSet.{u})
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) : Prop where
  atomsMap : AtomsMap (.step .refl) m.atoms ρ
  selfMem : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![])
  atTuple : ∀ s vis, ρ (.ind .here s ls vps vis) = sortOf X s vis

/-- Canonical frozen level-sorted assignment at `(ls, vps, X)`: `sortOf X` at `(ls, vps)` and
`∅` on every other `.here` atom. -/
noncomputable def frozenAtoms (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (X : ZFSet.{u}) : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u} :=
  open Classical in
  atomBelow m.atoms fun
    | .ind .here s ls' vps' vis' =>
      if ls' = ls ∧ vps' = vps then sortOf X s vis' else ∅
    | _ => ∅

theorem frozenAtoms_levelSortedAt (ls : Fin ι.nlevels → Level 0)
    (hzero : I.level{ls}.eval ![] = 0) (vps : Slots.{u} ι.nparams)
    (X : ZFSet.{u}) : LevelSortedAt m I ls vps X (frozenAtoms m ls vps X) where
  atomsMap := atomBelow.map m.atoms _
  selfMem s ls' vps' vis' := by
    classical
    change (if ls' = ls ∧ vps' = vps then sortOf X s vis' else ∅) ∈ S_ (I.level{ls'}.eval ![])
    split
    · rename_i h
      obtain ⟨rfl, _⟩ := h
      rw [hzero]
      exact sortOf_mem_S0 X s vis'
    · exact empty_mem_S _
  atTuple s vis := by
    classical
    change (if ls = ls ∧ vps = vps then sortOf X s vis else ∅) = sortOf X s vis
    simp

/-- `ZFSet` of encoded primary keys `primKey s vis` for all reachable index tuples `vis` at `(ls, vps)`. -/
noncomputable def PrimaryKeys (I : Inductive ζ₀ ι) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  sUnion (range fun s : Fin ι.nsorts =>
    let Δ := Ctx.denote m.atoms ![] (I.indices s){ls}
    image (fun vargs => primKey s (fun i => Δ.values vps vargs (Fin.natAdd ι.nparams i)))
      (Δ.sigma (fun _ => {∅}) vps))

theorem mem_PrimaryKeys {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {z : ZFSet.{u}} :
    z ∈ PrimaryKeys m I ls vps ↔
      ∃ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
        Reachable (· = vps) (Ctx.denote m.atoms ![] (I.indices s){ls}) (Fin.append vps vis) ∧
        z = primKey s vis := by
  unfold PrimaryKeys
  rw [mem_sUnion]
  constructor
  · rintro ⟨A, hA, hz⟩
    obtain ⟨s, rfl⟩ := mem_range.mp hA
    obtain ⟨vargs, hvargs, rfl⟩ := mem_image.mp hz
    let Δ := Ctx.denote m.atoms ![] (I.indices s){ls}
    obtain ⟨hreach, _, _⟩ := SemTele.mem_sigma.mp hvargs
    refine ⟨s, fun i => Δ.values vps vargs (Fin.natAdd ι.nparams i), ?_, rfl⟩
    rwa [← Δ.values_eq_append vps vargs]
  · rintro ⟨s, vis, hreach, rfl⟩
    let Δ := Ctx.denote m.atoms ![] (I.indices s){ls}
    refine ⟨image (fun vargs => primKey s (fun i => Δ.values vps vargs (Fin.natAdd ι.nparams i)))
      (Δ.sigma (fun _ => {∅}) vps), mem_range.mpr ⟨s, rfl⟩, ?_⟩
    refine mem_image.mpr ⟨Δ.pack (Fin.append vps vis) ∅, ?_, ?_⟩
    · have hbase : (fun p : Fin ι.nparams => Fin.append vps vis (p.castLE Δ.le)) = vps := by
        funext p; exact Fin.append_left vps vis p
      have hm := SemTele.pack_mem (leaf := fun _ => {∅}) hreach (mem_singleton.mpr rfl)
      rwa [hbase] at hm
    · congr 1; funext i
      have hbase : (fun p : Fin ι.nparams => Fin.append vps vis (p.castLE Δ.le)) = vps := by
        funext p; exact Fin.append_left vps vis p
      have hv := Δ.values_pack (Fin.append vps vis) ∅
      rw [hbase] at hv
      rw [hv, Fin.append_right]

/-- Semantic parameter tuple of any `NestedState st` under `ρ`. -/
noncomputable def stateParamsOf (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) (st : NestedState E₀ I) :
    Slots.{u} st.sig.nparams :=
  fun q => ρ[vps]⟦(st.params q){ls}⟧

/-- Semantic parameter tuple of state `k` under a level-sorted assignment `ρ` at `(ls, vps, X)`. -/
noncomputable abbrev stateParams (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) (k : Fin nStates) :
    Slots.{u} (S k).sig.nparams :=
  stateParamsOf ρ ls vps (S k)

theorem ctx_proj_map {ζ₁ ζ₂ : Sigs} {ℓ a k : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Δ : Ctx ζ₁ ℓ a (a + k)) (f : Fin k) :
    (Δ.map pre).proj f = (Δ.proj f).map pre := by
  induction f using Fin.lastInduction with
  | last =>
    cases Δ with
    | snoc _ _ => simp [Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc Δ _ =>
      simp only [Ctx.map, Tele.map_snoc, Ctx.proj_castSucc]
      exact ih Δ

include hvalid in
theorem stateParamsOf_semCtx {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) :
    m.atoms[![]] ⊨ stateParams S ρ ls vps k :
      ((E₀.get (S k).head).block.params){(S k).levels{ls}} := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
    exact hvps p
  intro q
  have hdef := (hvalid k).paramsTyping q
  have hm := (soundness_noRec m hρ.atomsMap hρ.selfMem (DefeqR.instLevel ls hdef) vps hvps_ρ).mem
  have hty : ((((E₀.snoc (.inductive I)).get (.there (S k).head)).block.paramType
      (S k).levels (S k).params q){ls}) =
      ((((E₀.get (S k).head).block.params.get q).map (.step (sig := .inductive ι) .refl)){(S k).levels{ls}}).subst
        (fun p => ((S k).params p){ls}) := by
    rw [← Inductive.paramType_eq_get_subst, Expr.instL_subst]
    have hblk : ((E₀.snoc (.inductive I)).get (.there (S k).head)).block =
        (E₀.get (S k).head).block.map (.step .refl) := by
      have h1 := Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I))
        (Env.Prefix.step .refl) (S k).head
      have hsigs : (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs =
          Sigs.Prefix.step .refl := rfl
      have hhead : Head.map (Sigs.Prefix.step (sig := .inductive ι) .refl) (S k).head =
          (S k).head.there := rfl
      rw [hsigs, hhead] at h1
      exact (congrArg Entry.block h1).trans (Entry.block_map _ _)
    rw [hblk]
    simp only [Inductive.map, Ctx.get_map, ← Expr.map_instL]
    congr 1
    exact congrArg (Expr.map _) (Expr.instL_instL (S k).levels ls _)
  rw [hty, Expr.denote_subst, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap] at hm
  rw [← Ctx.get_instL]
  exact hm

theorem denote_wkN_append {ζ : Sigs} {a b : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    (e : Expr ζ 0 a) (γ : Slots.{u} a) (δ : Slots.{u} b) :
    ε[Fin.append γ δ]⟦e.wkN b⟧ = ε[γ]⟦e⟧ := by
  rw [Expr.wkN_eq_rename, Expr.denote_rename]
  congr 1; funext v; exact Fin.append_left γ δ v

theorem denote_wkN_instL_append {ζ : Sigs} {ℓ a b : Nat} {ε : Atom ζ 0 → ZFSet.{u}}
    (ls : Param ℓ → Level 0) (e : Expr ζ ℓ a) (γ : Slots.{u} a) (δ : Slots.{u} b) :
    ε[Fin.append γ δ]⟦(e.wkN b){ls}⟧ = ε[γ]⟦e{ls}⟧ := by
  rw [Expr.wkN_eq_rename, Expr.instL_rename, ← Expr.wkN_eq_rename, denote_wkN_append]

theorem subst_liftN_castAdd {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (p : Fin m), Subst.liftN σ k (p.castAdd k) = (σ p).wkN k
  | 0, _ => rfl
  | k + 1, p => by
    change (Subst.lift (Subst.liftN σ k)) (p.castAdd k).castSucc = ((σ p).wkN k).wk
    rw [Subst.lift_castSucc, subst_liftN_castAdd σ k p]

theorem subst_liftN_natAdd {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (q : Fin k), Subst.liftN σ k (Fin.natAdd m q) = .var (Fin.natAdd n q)
  | 0, q => q.elim0
  | k + 1, q => by
    cases q using Fin.lastCases with
    | last =>
      change (Subst.lift (Subst.liftN σ k)) (Fin.last (m + k)) = .var (Fin.last (n + k))
      rw [Subst.lift_last]
    | cast q =>
      change (Subst.lift (Subst.liftN σ k)) (Fin.natAdd m q).castSucc =
        .var (Fin.natAdd n q).castSucc
      rw [Subst.lift_castSucc, subst_liftN_natAdd σ k q]
      simp [Expr.wk, Expr.wkFrom]

theorem denote_substParams_of {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I) {k : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k)) (vfds : Slots.{u} k) :
    ρ[Fin.append vps vfds]⟦(st.substParams e){ls}⟧ =
      m.atoms[Fin.append (stateParamsOf ρ ls vps st) vfds]⟦e{st.levels{ls}}⟧ := by
  unfold NestedState.substParams
  rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) hρ.atomsMap]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left q =>
    simp only [InstLevel.inst_apply, subst_liftN_castAdd, Fin.append_left]
    exact denote_wkN_instL_append ls (st.params q) vps vfds
  | right f =>
    simp only [InstLevel.inst_apply, subst_liftN_natAdd, Expr.inst_var, Expr.denote, Fin.append_right]

theorem denote_substParams₂_of {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂))
    (vfds : Slots.{u} k₁) (vd : Slots.{u} k₂) :
    ρ[Fin.append (Fin.append vps vfds) vd]⟦(st.substParams₂ e){ls}⟧ =
      m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vd]⟦e{st.levels{ls}}⟧ := by
  unfold NestedState.substParams₂
  rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) hρ.atomsMap]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left u =>
    rw [Fin.append_left]
    cases u using Fin.addCases with
    | left q =>
      simp only [InstLevel.inst_apply, subst_liftN_castAdd, Fin.append_left]
      rw [denote_wkN_instL_append, denote_wkN_instL_append]
      rfl
    | right f =>
      simp only [InstLevel.inst_apply, subst_liftN_castAdd, subst_liftN_natAdd, Fin.append_right]
      rw [denote_wkN_instL_append]
      simp [Expr.denote]
  | right d =>
    simp only [InstLevel.inst_apply, subst_liftN_natAdd, Expr.inst_var, Expr.denote, Fin.append_right]

theorem denote_substParams₃_of {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I) {k₁ k₂ k₃ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂ + k₃))
    (vfds : Slots.{u} k₁) (vrecFds : Slots.{u} k₂) (vd : Slots.{u} k₃) :
    ρ[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦(st.substParams₃ e){ls}⟧ =
      m.atoms[Fin.append (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds) vd]⟦e{st.levels{ls}}⟧ := by
  unfold NestedState.substParams₃
  rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) hρ.atomsMap]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left u =>
    rw [Fin.append_left]
    cases u using Fin.addCases with
    | left w =>
      rw [Fin.append_left]
      cases w using Fin.addCases with
      | left q =>
        simp only [InstLevel.inst_apply, subst_liftN_castAdd, Fin.append_left]
        rw [denote_wkN_instL_append, denote_wkN_instL_append, denote_wkN_instL_append]
        rfl
      | right f =>
        simp only [InstLevel.inst_apply, subst_liftN_castAdd, subst_liftN_natAdd, Fin.append_right]
        rw [denote_wkN_instL_append, denote_wkN_instL_append]
        simp [Expr.denote]
    | right r =>
      simp only [InstLevel.inst_apply, subst_liftN_castAdd, subst_liftN_natAdd, Fin.append_right]
      rw [denote_wkN_instL_append]
      simp [Expr.denote]
  | right d =>
    simp only [InstLevel.inst_apply, subst_liftN_natAdd, Expr.inst_var, Expr.denote, Fin.append_right]

include hvalid in
theorem ctorOrdCtx_sem_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (j : Nat) (hj : j ≤ ((S k).sig.ctors (S k).sort c).nfields) (vfds : Slots.{u} j) :
    ρ[![]] ⊨ Fin.append vps vfds : ((S k).ctorOrdCtx c j hj){ls} ↔
      m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
        ((E₀.get (S k).head).block.params ++
          (((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux j hj)){(S k).levels{ls}} := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
    exact hvps p
  have hsp : m.atoms[![]] ⊨ stateParams S ρ ls vps k :
      ((E₀.get (S k).head).block.params){(S k).levels{ls}} :=
    stateParamsOf_semCtx m S hvalid hρ hvps k
  unfold NestedState.ctorOrdCtx
  rw [Ctx.instL_append, Ctx.instL_append, SemCtx.append_iff, SemCtx.append_iff]
  constructor
  · rintro ⟨_, hord⟩
    refine ⟨hsp, fun f => ?_⟩
    have hf := hord f
    rw [← Ctx.proj_instL, Ctx.proj_substN, ← Ctx.proj_instL, ctx_proj_map] at hf
    have hden := denote_substParams_of m hρ (S k)
      ((((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux j hj).proj f)
      (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le))
    unfold NestedState.substParams at hden
    rw [← Ctx.proj_instL, ← hden]
    exact hf
  · rintro ⟨_, hord⟩
    refine ⟨hvps_ρ, fun f => ?_⟩
    have hf := hord f
    rw [← Ctx.proj_instL] at hf
    rw [← Ctx.proj_instL, Ctx.proj_substN, ← Ctx.proj_instL, ctx_proj_map]
    have hden := denote_substParams_of m hρ (S k)
      ((((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux j hj).proj f)
      (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le))
    unfold NestedState.substParams at hden
    rw [hden]
    exact hf

/-- Installed container fibre `Inst_ρ(k, vis)` in `m.atoms`. -/
noncomputable def InstOf (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) : ZFSet.{u} :=
  m.atoms (.ind (S k).head (S k).sort ((S k).levels{ls}) (stateParams S ρ ls vps k) vis)

private theorem Ctx.take_take'' {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    {k j : Nat} (hk : k ≤ d) (hj : j ≤ k) :
    (Δ.take k hk).take j hj = Δ.take j (Nat.le_trans hj hk) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((Δ.take k hk).take j _).snoc ((Δ.take k hk).proj ⟨j, hj⟩) =
      (Δ.take j _).snoc (Δ.proj ⟨j, Nat.le_trans hj hk⟩)
    rw [ih (by omega), Ctx.take_proj]
    rfl

theorem InstOf_eq_of_stateEqNoRec {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {k : Fin nStates} {st' : NestedState E₀ I} (h : StateEqNoRec E₀ I (S k) st')
    (vis : Slots.{u} ((S k).sig.nindices (S k).sort))
    (vis' : Slots.{u} (st'.sig.nindices st'.sort))
    (hvis : ∀ i : Fin ((S k).sig.nindices (S k).sort),
      vis i = vis' (i.cast h.nindices_eq)) :
    InstOf m S ρ ls vps k vis =
      m.atoms (.ind st'.head st'.sort (st'.levels{ls}) (stateParamsOf ρ ls vps st') vis') := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
    exact hvps p
  have hgen : ∀ (st₁ st₂ : NestedState E₀ I) (heq : StateEqNoRec E₀ I st₁ st₂)
      (v₁ : Slots.{u} (st₁.sig.nindices st₁.sort))
      (v₂ : Slots.{u} (st₂.sig.nindices st₂.sort)),
      (∀ i, v₁ i = v₂ (i.cast heq.nindices_eq)) →
      m.atoms (.ind st₁.head st₁.sort (st₁.levels{ls}) (stateParamsOf ρ ls vps st₁) v₁) =
        m.atoms (.ind st₂.head st₂.sort (st₂.levels{ls}) (stateParamsOf ρ ls vps st₂) v₂) := by
    intro st₁ st₂ heq
    obtain ⟨ps₁, rfl, hps⟩ := heq
    intro v₁ v₂ hv
    have hps_eq : stateParamsOf ρ ls vps (⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps₁⟩ : NestedState E₀ I) =
        stateParamsOf ρ ls vps st₂ := by
      funext q
      exact (soundness_noRec m hρ.atomsMap hρ.selfMem ((hps q).instLevel ls) vps hvps_ρ).eq
    have hv_eq : v₁ = v₂ := funext fun i => hv i
    rw [hps_eq, hv_eq]
  exact hgen (S k) st' h vis vis' hvis

theorem reachable_indices_of_stateEqNoRec {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    (vis₁ : Slots.{u} (st₁.sig.nindices st₁.sort))
    (vis₂ : Slots.{u} (st₂.sig.nindices st₂.sort))
    (hvis : ∀ i : Fin (st₁.sig.nindices st₁.sort), vis₁ i = vis₂ (i.cast h.nindices_eq)) :
    Reachable (· = stateParamsOf ρ ls vps st₁)
      (Ctx.denote m.atoms ![] ((E₀.get st₁.head).block.indices st₁.sort){st₁.levels{ls}})
      (Fin.append (stateParamsOf ρ ls vps st₁) vis₁) ↔
    Reachable (· = stateParamsOf ρ ls vps st₂)
      (Ctx.denote m.atoms ![] ((E₀.get st₂.head).block.indices st₂.sort){st₂.levels{ls}})
      (Fin.append (stateParamsOf ρ ls vps st₂) vis₂) := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hvps p
  obtain ⟨ps₁, rfl, hps⟩ := h
  have hps_eq : stateParamsOf ρ ls vps (⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps₁⟩ : NestedState E₀ I) =
      stateParamsOf ρ ls vps st₂ := by
    funext q
    exact (soundness_noRec m hatoms hself ((hps q).instLevel ls) vps hvps_ρ).eq
  have hv_eq : vis₁ = vis₂ := funext fun i => hvis i
  rw [hps_eq, hv_eq]

private theorem stateEqNoRec_nfields_symm {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (c₂ : Fin (st₂.sig.nctors st₂.sort)) :
    (st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).nfields = (st₂.sig.ctors st₂.sort c₂).nfields := by
  obtain ⟨_, rfl, _⟩ := h; rfl

private theorem stateEqNoRec_nrecFields_symm {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (c₂ : Fin (st₂.sig.nctors st₂.sort)) :
    (st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).nrecFields = (st₂.sig.ctors st₂.sort c₂).nrecFields := by
  obtain ⟨_, rfl, _⟩ := h; rfl

private theorem stateEqNoRec_recArity_symm {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (c₂ : Fin (st₂.sig.nctors st₂.sort))
    (r₁ : Fin (st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).nrecFields) :
    (st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).recursiveArity r₁ =
      (st₂.sig.ctors st₂.sort c₂).recursiveArity (r₁.cast (stateEqNoRec_nrecFields_symm h c₂)) := by
  obtain ⟨_, rfl, _⟩ := h; rfl

private theorem nestedRecTargetMatches_of_stateEqNoRec (hE₀ : EnvWF E₀)
    {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    {c₁ : Fin (st₁.sig.nctors st₁.sort)} {r₁ : Fin (st₁.sig.ctors st₁.sort c₁).nrecFields}
    {k' : Fin nStates}
    (hm : NestedRecTargetMatches S st₁ c₁ r₁ k') :
    NestedRecTargetMatches S st₂ (c₁.cast h.nctors_eq) (r₁.cast (h.nrecFields_eq c₁)) k' := by
  obtain ⟨ps₁, rfl, hps⟩ := h
  exact StateEqNoRec.trans hE₀ hm (StateEqNoRec.fam hE₀ ⟨ps₁, rfl, hps⟩ _)

include hvalid in
theorem ctorOrdCtx_recTake_sem_of {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    {len : Nat} (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r)
    (δ : Slots.{u} len)
    (hreach : Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds)
      (Ctx.denote m.atoms ![] (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take len hlen){(S k).levels{ls}}))
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ)) :
    ρ[![]] ⊨ Fin.append (Fin.append vps vfds) δ :
      ((S k).ctorOrdCtx c ((S k).sig.ctors (S k).sort c).nfields le_rfl ++
        (S k).substTele₂ ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take len hlen)){ls} := by
  have hord' : ρ[![]] ⊨ Fin.append vps vfds :
      ((S k).ctorOrdCtx c ((S k).sig.ctors (S k).sort c).nfields le_rfl){ls} :=
    (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c ((S k).sig.ctors (S k).sort c).nfields le_rfl vfds).mpr hctx_st
  rw [Ctx.instL_append, SemCtx.append_iff]
  refine ⟨hord', fun j => ?_⟩
  have hsem := SemCtx.of_reachable_denote hctx_st hreach
  rw [Ctx.instL_append, SemCtx.append_iff] at hsem
  have hj := hsem.2 j
  rw [← Ctx.proj_instL] at hj
  rw [← Ctx.proj_instL, NestedState.substTele₂, Ctx.proj_substN, ← Ctx.proj_instL, ctx_proj_map]
  have hden := denote_substParams₂_of m hρ (S k)
    (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take len hlen).proj j)
    vfds (fun prev : Fin j.val => δ (prev.castLE j.isLt.le))
  unfold NestedState.substParams₂ at hden
  rw [hden]
  exact hj

/-- Tagged installed graph `B_ρ` over all states `k : Fin nStates` as a `ZFSet`. -/
noncomputable def BOf (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  sUnion (range fun k : Fin nStates =>
    let st := S k
    let I_st := (E₀.get st.head).block
    let ls_st := st.levels{ls}
    let vps_st := stateParams S ρ ls vps k
    let Δ := Ctx.denote m.atoms ![] (I_st.indices st.sort){ls_st}
    image (fun vargs =>
      auxTag S k (fun i => Δ.values vps_st vargs (Fin.natAdd st.sig.nparams i)) (Δ.tail vargs))
      (Δ.sigma (fun δ => InstOf m S ρ ls vps k (fun i => δ (Fin.natAdd st.sig.nparams i))) vps_st))

theorem mem_BOf {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} {z : ZFSet.{u}} :
    z ∈ BOf m S ρ ls vps ↔
      ∃ (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k)
          (Ctx.denote m.atoms ![] (((E₀.get (S k).head).block.indices (S k).sort){(S k).levels{ls}}))
          (Fin.append (stateParams S ρ ls vps k) vis) ∧
        v ∈ InstOf m S ρ ls vps k vis ∧
        z = auxTag S k vis v := by
  unfold BOf
  rw [mem_sUnion]
  constructor
  · rintro ⟨A, hA, hz⟩
    obtain ⟨k, rfl⟩ := mem_range.mp hA
    obtain ⟨vargs, hvargs, rfl⟩ := mem_image.mp hz
    let st := S k
    let Δ := Ctx.denote m.atoms ![] (((E₀.get st.head).block.indices st.sort){st.levels{ls}})
    let vps_st := stateParams S ρ ls vps k
    obtain ⟨hreach, htail, _⟩ := SemTele.mem_sigma.mp hvargs
    refine ⟨k, fun i => Δ.values vps_st vargs (Fin.natAdd st.sig.nparams i), Δ.tail vargs, ?_, htail, rfl⟩
    rwa [← Δ.values_eq_append vps_st vargs]
  · rintro ⟨k, vis, v, hreach, hv, rfl⟩
    let st := S k
    let Δ := Ctx.denote m.atoms ![] (((E₀.get st.head).block.indices st.sort){st.levels{ls}})
    let vps_st := stateParams S ρ ls vps k
    refine ⟨_, mem_range.mpr ⟨k, rfl⟩, ?_⟩
    refine mem_image.mpr ⟨Δ.pack (Fin.append vps_st vis) v, ?_, ?_⟩
    · have hbase : (fun q : Fin st.sig.nparams => Fin.append vps_st vis (q.castLE Δ.le)) = vps_st := by
        funext q; exact Fin.append_left vps_st vis q
      have hv' : v ∈ InstOf m S ρ ls vps k (fun i => Fin.append vps_st vis (Fin.natAdd st.sig.nparams i)) := by
        have hfun : (fun i => Fin.append vps_st vis (Fin.natAdd st.sig.nparams i)) = vis := by
          funext i; exact Fin.append_right vps_st vis i
        rwa [hfun]
      have hm := SemTele.pack_mem (leaf := fun δ => InstOf m S ρ ls vps k (fun i => δ (Fin.natAdd st.sig.nparams i)))
        hreach hv'
      rwa [hbase] at hm
    · have hbase : (fun q : Fin st.sig.nparams => Fin.append vps_st vis (q.castLE Δ.le)) = vps_st := by
        funext q; exact Fin.append_left vps_st vis q
      have hvals := Δ.values_pack (Fin.append vps_st vis) v
      rw [hbase] at hvals
      rw [Δ.tail_pack]
      congr 1
      funext i
      rw [hvals, Fin.append_right]

theorem auxTag_mem_BOf {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}} :
    auxTag S k vis v ∈ BOf m S ρ ls vps ↔
      Reachable (· = stateParams S ρ ls vps k)
        (Ctx.denote m.atoms ![] (((E₀.get (S k).head).block.indices (S k).sort){(S k).levels{ls}}))
        (Fin.append (stateParams S ρ ls vps k) vis) ∧
      v ∈ InstOf m S ρ ls vps k vis := by
  rw [mem_BOf]
  constructor
  · rintro ⟨k', vis', v', hreach, hv, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ := auxTag_inj heq
    exact ⟨hreach, hv⟩
  · rintro ⟨hreach, hv⟩
    exact ⟨k, vis, v, hreach, hv, rfl⟩

/-! ## Section 3: Step 2.2 — `ρ`-free operator `AuxStepPred` / `AuxOp`, closure, and `Y_X` -/

/-- Build a `ζ₀`-telescope of length `d` from its binder projections `proj : Fin d → Expr`. -/
def ctxOfProjs {ζ : Sigs} {ℓ a : Nat} :
    {d : Nat} → ((j : Fin d) → Expr ζ ℓ (a + j.val)) → Ctx ζ ℓ a (a + d)
  | 0, _ => .nil
  | d + 1, f => .snoc (ctxOfProjs (fun j : Fin d => f j.castSucc)) (f (Fin.last d))

theorem ctxOfProjs_proj {ζ : Sigs} {ℓ a : Nat} :
    ∀ {d : Nat} (f : (j : Fin d) → Expr ζ ℓ (a + j.val)) (j : Fin d),
      (ctxOfProjs f).proj j = f j
  | 0, _, j => j.elim0
  | d + 1, f, j => by
    cases j using Fin.lastCases with
    | last => exact Ctx.proj_last _ _
    | cast j => exact (Ctx.proj_castSucc _ _ j).trans (ctxOfProjs_proj (fun i => f i.castSucc) j)

/-- Predecessor-scoped recursive binder telescope for native recursive field `r` of `(S k, c)`,
extracted from `NestedCtorValid.recTeleNoHere` (completely independent of `ρ`). -/
noncomputable def recTele₀ (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) :
    Ctx ζ₀ ι.nlevels
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields)
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields +
        ((S k).sig.ctors (S k).sort c).recursiveArity r) :=
  ctxOfProjs (fun j => Classical.choose (((hvalid k).ctors c).recTeleNoHere r j))

include hvalid in
private theorem recTele₀_proj_eq_of_real {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (j : Fin (((S k).sig.ctors (S k).sort c).recursiveArity r)) (δ : Slots.{u} j.val)
    (hreach : Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds)
      (Ctx.denote m.atoms ![] (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}).take j.val j.isLt.le))
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ)) :
    m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ]⟦
      ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}).proj j⟧ =
    m.atoms[Fin.append (Fin.append vps vfds) δ]⟦((recTele₀ S hvalid k c r){ls}).proj j⟧ := by
  rw [← Ctx.take_instL] at hreach
  have hctx_rec := ctorOrdCtx_recTake_sem_of m S hvalid hρ hvps k c r vfds hctx_st j.isLt.le δ hreach
  have hspec := (Classical.choose_spec (((hvalid k).ctors c).recTeleNoHere r j)).1
  have heq := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem (hspec.instLevel ls) _ hctx_rec
  rw [denote_substParams₂_of m hρ (S k), ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap] at heq
  rw [← Ctx.proj_instL, ← Ctx.proj_instL, recTele₀, ctxOfProjs_proj]
  exact heq

include hvalid in
private theorem recTele₀_proj_eq_of_zero {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (j : Fin (((S k).sig.ctors (S k).sort c).recursiveArity r)) (δ : Slots.{u} j.val)
    (hreach : Reachable (· = Fin.append vps vfds)
      (Ctx.denote m.atoms ![] (((recTele₀ S hvalid k c r){ls}).take j.val j.isLt.le))
      (Fin.append (Fin.append vps vfds) δ)) :
    m.atoms[Fin.append (Fin.append vps vfds) δ]⟦((recTele₀ S hvalid k c r){ls}).proj j⟧ =
    m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ]⟦
      ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}).proj j⟧ := by
  revert δ hreach
  suffices ∀ (n : Nat) (hn : n < ((S k).sig.ctors (S k).sort c).recursiveArity r) (δ : Slots.{u} n),
      Reachable (· = Fin.append vps vfds)
        (Ctx.denote m.atoms ![] (((recTele₀ S hvalid k c r){ls}).take n hn.le))
        (Fin.append (Fin.append vps vfds) δ) →
      m.atoms[Fin.append (Fin.append vps vfds) δ]⟦((recTele₀ S hvalid k c r){ls}).proj ⟨n, hn⟩⟧ =
      m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ]⟦
        ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}).proj ⟨n, hn⟩⟧ from
    this j.val j.isLt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihN =>
    intro hn δ hreach
    have hdomPrev : ∀ (i : Fin n) (δ' : Slots.{u} i.val),
        Reachable (· = Fin.append vps vfds)
          (Ctx.denote m.atoms ![] ((((recTele₀ S hvalid k c r){ls}).take n hn.le).take i.val i.isLt.le))
          (Fin.append (Fin.append vps vfds) δ') →
        m.atoms[Fin.append (Fin.append vps vfds) δ']⟦Ctx.proj i (((recTele₀ S hvalid k c r){ls}).take n hn.le)⟧ =
        m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ']⟦
          Ctx.proj i (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}).take n hn.le)⟧ := by
      intro i δ' hri
      rw [Ctx.take_take''] at hri
      rw [Ctx.take_proj, Ctx.take_proj]
      exact ihN i.val i.isLt (Nat.lt_trans i.isLt hn) δ' hri
    have hreach_real := (SemTele.reachable_iff_of_proj_eq_reachable hdomPrev δ).mp hreach
    exact (recTele₀_proj_eq_of_real m S hvalid hρ hvps k c r vfds hctx_st ⟨n, hn⟩ δ hreach_real).symm

include hvalid in
private theorem recTele₀_reachable_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (δ : Slots.{u} (((S k).sig.ctors (S k).sort c).recursiveArity r)) :
    Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds)
      (Ctx.denote m.atoms ![] ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}))
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ) ↔
    Reachable (· = Fin.append vps vfds)
      (Ctx.denote m.atoms ![] ((recTele₀ S hvalid k c r){ls}))
      (Fin.append (Fin.append vps vfds) δ) :=
  SemTele.reachable_iff_of_proj_eq_reachable
    (recTele₀_proj_eq_of_real m S hvalid hρ hvps k c r vfds hctx_st) δ

include hvalid in
private theorem recIdxNoHere_denote_eq {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (δ : Slots.{u} (((S k).sig.ctors (S k).sort c).recursiveArity r))
    (hreach : Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds)
      (Ctx.denote m.atoms ![] ((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele{(S k).levels{ls}}))
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ))
    (i : Fin ((S k).sig.allNindices (((S k).sig.ctors (S k).sort c).recursiveTarget r))) :
    m.atoms[Fin.append (Fin.append vps vfds) δ]⟦
      (Classical.choose (((hvalid k).ctors c).recIdxNoHere r i)){ls}⟧ =
    m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ]⟦
      (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).indices i).instSelf (S k).head){(S k).levels{ls}}⟧ := by
  have hreach' : Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds)
      (Ctx.denote m.atoms ![] (((((E₀.get (S k).head).block.ctors (S k).sort c).recursive r).tele.take _ le_rfl){(S k).levels{ls}}))
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds) δ) := by
    rwa [Ctx.take_full]
  have hctx_rec := ctorOrdCtx_recTake_sem_of m S hvalid hρ hvps k c r vfds hctx_st le_rfl δ hreach'
  rw [Ctx.take_full] at hctx_rec
  obtain ⟨T, hdef⟩ := Classical.choose_spec (((hvalid k).ctors c).recIdxNoHere r i)
  have heq := (soundness_noRec m hρ.atomsMap hρ.selfMem (hdef.instLevel ls) _ hctx_rec).eq
  rw [denote_substParams₂_of m hρ (S k), ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap] at heq
  exact heq.symm

include hvalid in
private theorem targetNoHere_denote_eq {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++
        ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (i : Fin ((S k).sig.nindices (S k).sort)) :
    m.atoms[Fin.append vps vfds]⟦(Classical.choose (((hvalid k).ctors c).targetNoHere i)){ls}⟧ =
    m.atoms[Fin.append (stateParams S ρ ls vps k) vfds]⟦
      (((E₀.get (S k).head).block.ctors (S k).sort c).targetIndices i){(S k).levels{ls}}⟧ := by
  have hctx_ord : ρ[![]] ⊨ Fin.append vps vfds :
      ((S k).ctorOrdCtx c ((S k).sig.ctors (S k).sort c).nfields le_rfl){ls} :=
    (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c ((S k).sig.ctors (S k).sort c).nfields le_rfl vfds).mpr hctx_st
  obtain ⟨T, hdef⟩ := Classical.choose_spec (((hvalid k).ctors c).targetNoHere i)
  have heq := (soundness_noRec m hρ.atomsMap hρ.selfMem (hdef.instLevel ls) _ hctx_ord).eq
  rw [denote_substParams_of m hρ (S k), ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap] at heq
  exact heq.symm

/-- Public constructor value for constructor `c` of state `S k` at valuation `ls`:
`∅` when `L_st{ls} = 0` and `entryValue (tagOf sort c) (packFin vfds (tuple vrecFds))` when `≥ 1`. -/
noncomputable def auxCtorVal (ls : Fin ι.nlevels → Level 0) (k : Fin nStates)
    (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (vrecFds : Slots.{u} ((S k).sig.ctors (S k).sort c).nrecFields) : ZFSet.{u} :=
  if ((E₀.get (S k).head).block.level{(S k).levels}){ls}.eval ![] = 0 then ∅
  else entryValue (tagOf (S k).sort c) (packFin vfds (tuple vrecFds))

/-- `ρ`-free auxiliary constructor closure predicate `AuxStepPred X U k vis v`. -/
def AuxStepPred (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (X U : ZFSet.{u}) (k : Fin nStates)
    (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) (v : ZFSet.{u}) : Prop :=
  ∃ (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (vrecFds : Slots.{u} ((S k).sig.ctors (S k).sort c).nrecFields),
    let hc := (hvalid k).ctors c
    -- (1) Ordinary fields (non-child and positive-child)
    (∀ (fd : Fin ((S k).sig.ctors (S k).sort c).nfields),
      let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
        Fin.append vps (fun prev : Fin fd.val => vfds (prev.castLE fd.isLt.le))
      (∀ (hf : hc.isChild fd = false),
        vfds fd ∈ m.atoms[γ_fd]⟦(Classical.choose (hc.ordNonChild fd hf)){ls}⟧) ∧
      (∀ (ht : hc.isChild fd = true),
        let pf := hc.ordChild fd ht
        vfds fd ∈ (Ctx.denote m.atoms ![] pf.tele{ls}).pi
          (fun δ =>
            match htgt : pf.target with
            | .inl s' => sortOf X s' (fun i =>
                m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
            | .inr k' => auxFiber S U k' (fun i =>
                m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
          γ_fd)) ∧
    -- (2) Native recursive fields
    (∀ (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields),
      let k' : Fin nStates := hc.recTargetIdx r
      let hidxEq : (S k').sig.nindices (S k').sort =
          (S k).sig.allNindices (((S k).sig.ctors (S k).sort c).recursiveTarget r) :=
        (hc.recTargetMatch r).nindices_eq.trans ((S k).fam_nindices _)
      vrecFds r ∈ (Ctx.denote m.atoms ![] (recTele₀ S hvalid k c r){ls}).pi
        (fun δ =>
          auxFiber S U k' (fun i =>
            m.atoms[δ]⟦(Classical.choose (hc.recIdxNoHere r (i.cast hidxEq))){ls}⟧))
        (Fin.append vps vfds)) ∧
    -- (3) Target indices
    (∀ (i : Fin ((S k).sig.nindices (S k).sort)),
      vis i = m.atoms[Fin.append vps vfds]⟦(Classical.choose (hc.targetNoHere i)){ls}⟧) ∧
    -- (4) Public constructor value
    v = auxCtorVal S ls k c vfds vrecFds

theorem AuxStepPred.mono {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X X' U U' : ZFSet.{u}} (hX : X ⊆ X') (hU : U ⊆ U')
    {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}}
    (h : AuxStepPred m S hvalid ls vps X U k vis v) :
    AuxStepPred m S hvalid ls vps X' U' k vis v := by
  obtain ⟨c, vfds, vrecFds, hord, hrec, hvis, hv⟩ := h
  refine ⟨c, vfds, vrecFds, ?_, ?_, hvis, hv⟩
  · intro fd
    refine ⟨(hord fd).1, fun ht => ?_⟩
    have hch := (hord fd).2 ht
    refine SemTele.pi_mono_cod _ (fun δ => ?_) _ hch
    split
    · exact sortOf_mono hX _ _
    · exact auxFiber_mono hU _ _
  · intro r
    exact SemTele.pi_mono_cod _ (fun δ => auxFiber_mono hU _ _) _ (hrec r)

/-- Bounded `ZFSet` operator `AuxOp B X U` restricting `AuxStepPred X U` to a bounding set `B`. -/
noncomputable def AuxOp (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (B X U : ZFSet.{u}) : ZFSet.{u} :=
  B.sep fun e =>
    ∃ (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) (v : ZFSet.{u}),
      e = auxTag S k vis v ∧ AuxStepPred m S hvalid ls vps X U k vis v

theorem AuxOp_subset {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    (B X U : ZFSet.{u}) : AuxOp m S hvalid ls vps B X U ⊆ B :=
  sep_subset

theorem AuxOp_mono {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    (B : ZFSet.{u}) {X X' U U' : ZFSet.{u}} (hX : X ⊆ X') (hU : U ⊆ U') :
    AuxOp m S hvalid ls vps B X U ⊆ AuxOp m S hvalid ls vps B X' U' := by
  intro e he
  obtain ⟨heB, k, vis, v, rfl, hpred⟩ := mem_sep.mp he
  exact mem_sep.mpr ⟨heB, k, vis, v, rfl, hpred.mono m S hvalid hX hU⟩

theorem sortExpr_eq_inl {k arity : Nat} {tgt : Sum (Fin ι.nsorts) (Fin nStates)}
    {is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k + arity)}
    {s' : Fin ι.nsorts} (htgt : tgt = .inl s') :
    NestedTarget.sortExpr S k arity tgt is₀ =
      .ind .here s' Level.param (fun p => .var ⟨p.val, by omega⟩)
        (fun i => (is₀ (i.cast (by rw [htgt]; rfl))).map (.step .refl)) := by
  subst htgt; rfl

theorem sortExpr_eq_inr {k arity : Nat} {tgt : Sum (Fin ι.nsorts) (Fin nStates)}
    {is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k + arity)}
    {k' : Fin nStates} (htgt : tgt = .inr k') :
    NestedTarget.sortExpr S k arity tgt is₀ =
      .ind (.there (S k').head) (S k').sort (S k').levels
        (fun q => ((S k').params q).wkN k |>.wkN arity)
        (fun i => (is₀ (i.cast (by rw [htgt]; rfl))).map (.step .refl)) := by
  subst htgt; rfl

include hE₀ in
/-- Key closure lemma (Step 2.2): for any level-sorted `ρ` at `(ls, vps, X)`, if `U ⊆ B_ρ`
and `AuxStepPred X U k vis v`, then `(vfds, vrecFds)` are well-typed in `m` at `stateParams_ρ k`
and `auxTag S k vis v ∈ B_ρ`. -/
theorem auxStepPred_mem_BOf {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X U : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (hU : U ⊆ BOf m S ρ ls vps)
    {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}}
    (hpred : AuxStepPred m S hvalid ls vps X U k vis v) :
    auxTag S k vis v ∈ BOf m S ρ ls vps := by
  obtain ⟨c, vfds, vrecFds, hord, hrec, hvis, rfl⟩ := hpred
  let st := S k
  let I_st := (E₀.get st.head).block
  let ls_st := st.levels{ls}
  let vps_st := stateParams S ρ ls vps k
  have hsp : m.atoms[![]] ⊨ vps_st : I_st.params{ls_st} :=
    stateParamsOf_semCtx m S hvalid hρ hvps k
  -- Step A: Ordinary fields are typed in `m` at `(I_st.params ++ ordinaryTele){ls_st}`
  have hord_aux : ∀ (j : Nat) (hj : j ≤ (st.sig.ctors st.sort c).nfields),
      m.atoms[![]] ⊨ Fin.append vps_st (fun f : Fin j => vfds (f.castLE hj)) :
        (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux j hj){ls_st} := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Ctx.instL_append, SemCtx.append_iff]
      exact ⟨hsp, fun f => f.elim0⟩
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hprev_ρ := (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c j (Nat.le_of_succ_le hj)
        (fun f : Fin j => vfds (f.castLE (Nat.le_of_succ_le hj)))).mpr hprev
      let fd : Fin (st.sig.ctors st.sort c).nfields := ⟨j, hj⟩
      let γ_fd : Slots.{u} (ι.nparams + j) :=
        Fin.append vps (fun prev : Fin j => vfds (prev.castLE (Nat.le_of_succ_le hj)))
      let γ_st : Slots.{u} (st.sig.nparams + j) :=
        Fin.append vps_st (fun prev : Fin j => vfds (prev.castLE (Nat.le_of_succ_le hj)))
      have hfd_mem : vfds fd ∈ m.atoms[γ_st]⟦(((I_st.ctors st.sort c).ordinary fd).type){ls_st}⟧ := by
        rw [← denote_substParams_of m hρ st (((I_st.ctors st.sort c).ordinary fd).type) _]
        cases his : ((hvalid k).ctors c).isChild fd with
        | false =>
          have hmem := (hord fd).1 his
          have hspec := Classical.choose_spec (((hvalid k).ctors c).ordNonChild fd his)
          have hteq := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem
            (TypeEqR.instLevel ls hspec.1) γ_fd hprev_ρ
          rw [hteq, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
          exact hmem
        | true =>
          have hmem := (hord fd).2 his
          let pf := ((hvalid k).ctors c).ordChild fd his
          have hteq := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem
            (TypeEqR.instLevel ls pf.conv) γ_fd hprev_ρ
          rw [hteq, Ctx.pi_instL,
            Realizes.denote.denotes_pi (reach := (· = γ_fd)) rfl (fun _ _ => rfl)]
          refine SemTele.mem_pi_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
            (Δ₁ := pf.tele{ls}) (Δ₂ := (pf.tele.map (.step .refl)){ls})
            (γ₁ := γ_fd) (γ₂ := γ_fd) (fun q δ => ?_) (fun δ _ happ => ?_) hmem
          · rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
              Expr.denote_map (.step .refl) hρ.atomsMap]
          · split at happ
            · rename_i s' htgt
              rw [sortExpr_eq_inl S htgt]
              simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
              have hps_eq : (fun p : Fin ι.nparams =>
                  ρ[Fin.append γ_fd δ]⟦(Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
                    (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity))){ls}⟧) = vps := by
                funext p
                have hp : (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity)) =
                    (p.castAdd fd.val).castAdd pf.arity := by ext; rfl
                simp [hp, Expr.denote, γ_fd]
                exact Fin.append_left _ _ p
              have his_eq : (fun i : Fin (ι.nindices s') =>
                  ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
                  (fun i : Fin (ι.nindices s') =>
                    m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
                funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
              have hls_eq : InstLevel.inst ls (Level.param : Param ι.nlevels → Level ι.nlevels) = ls := by
                funext p; rfl
              rw [hps_eq, his_eq, hls_eq, hρ.atTuple]
              exact happ
            · rename_i k' htgt
              rw [sortExpr_eq_inr S htgt]
              have hmemB := hU (mem_auxFiber.mp happ)
              have hv_inst := (auxTag_mem_BOf m S).mp hmemB |>.2
              simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
              have hps_eq : (fun q => ρ[Fin.append γ_fd δ]⟦(((S k').params q).wkN fd.val |>.wkN pf.arity){ls}⟧) =
                  stateParams S ρ ls vps k' := by
                funext q
                rw [denote_wkN_instL_append, denote_wkN_instL_append]
                rfl
              have his_eq : (fun i : Fin ((S k').sig.nindices (S k').sort) =>
                  ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
                  (fun i : Fin ((S k').sig.nindices (S k').sort) =>
                    m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
                funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
              have hat : ρ (.ind (.there (S k').head) (S k').sort ((S k').levels{ls})
                  (stateParams S ρ ls vps k')
                  (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)) =
                  InstOf m S ρ ls vps k'
                    (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
                exact congrFun hρ.atomsMap (.ind (S k').head (S k').sort ((S k').levels{ls})
                  (stateParams S ρ ls vps k')
                  (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
              rw [hps_eq, his_eq, hat]
              exact hv_inst
      rw [Ctx.instL_append, SemCtx.append_iff] at hprev ⊢
      refine ⟨hsp, fun f => ?_⟩
      cases f using Fin.lastCases with
      | last =>
        rw [← Ctx.proj_instL]
        have hinit : (fun g : Fin j => (fun x : Fin (j + 1) => vfds (x.castLE hj)) (g.castLE (Nat.le_succ j))) =
            fun prev : Fin j => vfds (prev.castLE (Nat.le_of_succ_le hj)) := rfl
        have hlast_eq : (fun x : Fin (j + 1) => vfds (x.castLE hj)) (Fin.last j) = vfds fd := rfl
        simpa [Ctor.ordinaryTeleAux, Ctx.proj_last, hinit, hlast_eq, γ_st] using hfd_mem
      | cast f =>
        have hf := hprev.2 f
        rw [← Ctx.proj_instL] at hf ⊢
        simpa [Ctor.ordinaryTeleAux, Ctx.proj_castSucc] using hf
  have hctx_st : m.atoms[![]] ⊨ Fin.append vps_st vfds :
      (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){ls_st} := by
    have h := hord_aux (st.sig.ctors st.sort c).nfields le_rfl
    simpa [Ctor.ordinaryTele] using h
  -- Step B: Native recursive fields are typed in `m`
  have hrec_st : ∀ r : Fin (st.sig.ctors st.sort c).nrecFields,
      vrecFds r ∈ m.atoms[Fin.append vps_st vfds]⟦
        ((I_st.ctors st.sort c).recursive r).instantiatedType I_st st.head ls_st
          (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    have hrm := hrec r
    let k' := ((hvalid k).ctors c).recTargetIdx r
    have hmatch : NestedRecTargetMatches S st c r k' :=
      ((hvalid k).ctors c).recTargetMatch r
    have hidxEq : (S k').sig.nindices (S k').sort =
        st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r) :=
      hmatch.nindices_eq.trans (st.fam_nindices _)
    rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
      Realizes.denote.denotes_pi (reach := (· = Fin.append vps_st vfds)) rfl (fun _ _ => rfl)]
    refine SemTele.mem_pi_of_proj_eq_reachable (ε₁ := m.atoms) (ε₂ := m.atoms)
      (Δ₁ := (recTele₀ S hvalid k c r){ls})
      (Δ₂ := (((I_st.ctors st.sort c).recursive r).tele){ls_st})
      (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps_st vfds)
      (recTele₀_proj_eq_of_zero m S hvalid hρ hvps k c r vfds hctx_st)
      (fun δ hreach_zero happ => ?_) hrm
    · have hreach_real := (recTele₀_reachable_iff m S hvalid hρ hvps k c r vfds hctx_st δ).mpr hreach_zero
      have hmemB := hU (mem_auxFiber.mp happ)
      have hv_inst := (auxTag_mem_BOf m S).mp hmemB |>.2
      have hidx_den_all : ∀ i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r)),
          m.atoms[Fin.append (Fin.append vps vfds) δ]⟦
            (Classical.choose (((hvalid k).ctors c).recIdxNoHere r i)){ls}⟧ =
          m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            (((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st})⟧ := fun i =>
        recIdxNoHere_denote_eq m S hvalid hρ hvps k c r vfds hctx_st δ hreach_real i
      have hrec_target_mem : ∀ (t : st.sig.SortIdx)
          (hrt : (st.sig.ctors st.sort c).recursiveTarget r = t),
          Aczel.apps (vrecFds r) δ ∈ m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            I_st.sortType st.head t ls_st
              (fun p => ((Expr.var (p.castAdd _)).wkN _))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ := by
        intro t hrt
        cases t with
        | inl s₁ =>
          have hmatch' : StateEqNoRec E₀ I (S k') ⟨st.sig, st.head, s₁, st.levels, st.params⟩ := by
            simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch
          have hinst_eq := InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦
              (Classical.choose (((hvalid k).ctors c).recIdxNoHere r (i.cast hidxEq))){ls}⟧)
            (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
              (((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)
            (fun i => hidx_den_all (i.cast hidxEq))
          rw [hinst_eq] at hv_inst
          have hsort_val : m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
              I_st.sortType st.head (.inl s₁) ls_st
                (fun p => ((Expr.var (p.castAdd _)).wkN _))
                (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ =
              m.atoms (.ind st.head s₁ ls_st vps_st
                (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
                  (((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)) := by
            simp only [Inductive.sortType, Expr.denote]
            congr 2; funext p; rw [denote_wkN_append]; simp [Expr.denote]
          rw [hsort_val]
          exact hv_inst
        | inr a₁ =>
          let aux₁ := I_st.auxSorts a₁
          have hmatch' : StateEqNoRec E₀ I (S k') ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
              fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩ := by
            simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch
          have hinst_eq := InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦
              (Classical.choose (((hvalid k).ctors c).recIdxNoHere r (i.cast hidxEq))){ls}⟧)
            (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
              (((((I_st.ctors st.sort c).recursive r).indices ((i.cast aux₁.nindices_eq).cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)
            (fun i => hidx_den_all (i.cast hidxEq))
          rw [hinst_eq] at hv_inst
          have hps_a : stateParamsOf ρ ls vps
              (⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
                fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩ :
                NestedState E₀ I) =
              fun q => m.atoms[vps_st]⟦((aux₁.params q).instSelf st.head){ls_st}⟧ := by
            funext q
            dsimp only [stateParamsOf]
            rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
              Expr.denote_map (.step .refl) hρ.atomsMap]
            rfl
          have hls_a : (I_st.auxLevels a₁ st.levels){ls} = I_st.auxLevels a₁ ls_st := by
            funext j; exact Level.inst_inst st.levels ls (aux₁.levels j)
          have hsort_val : m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
              I_st.sortType st.head (.inr a₁) ls_st
                (fun p => ((Expr.var (p.castAdd _)).wkN _))
                (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ =
              m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ ls_st)
                (fun q => m.atoms[vps_st]⟦((aux₁.params q).instSelf st.head){ls_st}⟧)
                (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
                  (((((I_st.ctors st.sort c).recursive r).indices ((i.cast aux₁.nindices_eq).cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)) := by
            simp only [Inductive.sortType, Inductive.auxParams, Expr.denote]
            congr 2
            · funext q
              rw [Expr.denote_subst]
              congr 1; funext p; rw [denote_wkN_append]; simp [Expr.denote]
          rw [hps_a, hls_a] at hv_inst
          rw [hsort_val]
          exact hv_inst
      exact hrec_target_mem ((st.sig.ctors st.sort c).recursiveTarget r) rfl
  -- Step C: Target indices agree with `I_st`'s `targetIndices`
  have hvis_st : ∀ i : Fin (st.sig.nindices st.sort),
      vis i = m.atoms[Fin.append vps_st vfds]⟦((I_st.ctors st.sort c).targetIndices i){ls_st}⟧ := by
    intro i
    rw [hvis i]
    exact targetNoHere_denote_eq m S hvalid hρ hvps k c vfds hctx_st i
  -- Step D: Reachability of `vis` in `I_st.indices st.sort` via `CtorWF.targetIndices` + `soundness`
  have hreach_vis : Reachable (· = vps_st)
      (Ctx.denote m.atoms ![] (I_st.indices st.sort){ls_st}) (Fin.append vps_st vis) := by
    obtain ⟨ζ₁, E₁, I₁, pre₁, hhead_eq, _, hI₁, -, -⟩ := hE₀.inductiveWF st.head
    let pre_step : E₁.as ⟶ (E₁.snoc (.inductive I₁)).as := Env.Prefix.step .refl
    let pre_all : E₁.as ⟶ E₀.as := pre_step ≫ pre₁
    have hpre_sigs : pre_all.sigs = Sigs.Prefix.step (sig := .inductive st.sig) .refl ≫ pre₁.sigs :=
      Env.forget.map_comp pre_step pre₁
    have hI_eq : I_st = I₁.map pre_all.sigs := by
      have h1 := Env.get_map pre₁ (Head.here (sig := .inductive st.sig))
      rw [← hhead_eq] at h1
      have h2 : I_st = ((E₁.snoc (.inductive I₁)).get .here).block.map pre₁.sigs := by
        dsimp only [I_st]; rw [h1, Entry.block_map]
      rw [show ((E₁.snoc (.inductive I₁)).get .here).block = I₁.map (.step .refl) from rfl] at h2
      rw [hpre_sigs]
      simpa [Inductive.map_comp] using h2
    have hmem_idx : ∀ i : Fin (st.sig.nindices st.sort),
        vis i ∈ m.atoms[Fin.append vps_st (fun prev : Fin i.val => vis (prev.castLE i.isLt.le))]⟦
          ((I_st.indices st.sort).proj i){ls_st}⟧ := by
      intro i
      have hti := ((hI₁.ctors st.sort c).targetIndices i)
      have hmap := Defeq.instLevel ls_st (Defeq.map pre_all hti)
      have hsem := soundness m.semDecls m.semDeclRules hE₀ hmap (Fin.append vps_st vfds) (by
        have hctx_eq : (Ctx.map pre_all.sigs
            (I₁.params ++ (I₁.ctors st.sort c).ordinaryTele)){ls_st} =
            (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){ls_st} := by
          rw [Ctx.map_append, hI_eq]
          congr 1; congr 1
          exact (Ctor.ordinaryTele_map pre_all.sigs (I₁.ctors st.sort c)).symm
        rwa [hctx_eq])
      have hm := hsem.mem
      rw [Inductive.indexType_map, Inductive.indexType_instL] at hm
      have hti_eq : (Expr.map pre_all.sigs
          ((I₁.ctors st.sort c).targetIndices i)){ls_st} =
          ((I_st.ctors st.sort c).targetIndices i){ls_st} := by
        rw [hI_eq]; simp [Inductive.map, Ctor.map]
      rw [hti_eq, ← hvis_st i] at hm
      simp only [Inductive.indexType] at hm
      rw [Expr.denote_subst] at hm
      have hblk_idx : (I₁.map pre_all.sigs).indices st.sort =
          I_st.indices st.sort := by rw [hI_eq]
      have hsub : (fun x => m.atoms[Fin.append vps_st vfds]⟦
          Fin.append
            (InstLevel.inst ls_st fun p : Fin st.sig.nparams =>
              Expr.map pre_all.sigs (Expr.var (ζ := ζ₁) (ℓ := st.sig.nlevels) (n := st.sig.nparams + (st.sig.ctors st.sort c).nfields) ⟨p.val, by omega⟩))
            (fun prev : Fin i.val =>
              InstLevel.inst ls_st (fun j => Expr.map pre_all.sigs ((I₁.ctors st.sort c).targetIndices j))
                (prev.castLE i.isLt.le)) x⟧) =
          Fin.append vps_st (fun prev : Fin i.val => vis (prev.castLE i.isLt.le)) := by
        funext x; cases x using Fin.addCases with
        | left p =>
          rw [Fin.append_left, Fin.append_left]
          change Fin.append vps_st vfds (p.castAdd _) = vps_st p
          exact Fin.append_left vps_st vfds p
        | right prev =>
          rw [Fin.append_right, Fin.append_right]
          have hp_eq : (Expr.map pre_all.sigs
              ((I₁.ctors st.sort c).targetIndices (prev.castLE i.isLt.le))){ls_st} =
              ((I_st.ctors st.sort c).targetIndices (prev.castLE i.isLt.le)){ls_st} := by
            rw [hI_eq]; simp [Inductive.map, Ctor.map]
          change m.atoms[Fin.append vps_st vfds]⟦
            (Expr.map pre_all.sigs ((I₁.ctors st.sort c).targetIndices (prev.castLE i.isLt.le))){ls_st}⟧ = _
          rw [hp_eq, ← hvis_st]
      rw [hblk_idx, hsub] at hm
      simpa [Level.inst_param] using hm
    -- Assemble `Reachable` from per-index membership
    clear hord_aux hctx_st hrec_st hvis_st
    have hgen : ∀ {mIdx : Nat} (Δ : Ctx ζ₀ 0 st.sig.nparams (st.sig.nparams + mIdx))
        (ws : Slots.{u} mIdx),
        (∀ i : Fin mIdx, ws i ∈ m.atoms[Fin.append vps_st (fun prev : Fin i.val => ws (prev.castLE i.isLt.le))]⟦Δ.proj i⟧) →
        Reachable (· = vps_st) (Ctx.denote m.atoms ![] Δ) (Fin.append vps_st ws) := by
      intro mIdx Δ
      induction Δ using Tele.addInduction with
      | nil =>
        intro ws _
        have : ws = ![] := Subsingleton.elim _ _
        rw [this]; exact .nil (by funext q; simp)
      | snoc j Δ ty ih =>
        intro ws hm
        rw [append_snoc_init]
        change Reachable (· = vps_st) ((Ctx.denote m.atoms ![] Δ).snoc _) _
        rw [reachable_snoc_iff]
        refine ⟨ih (Fin.init ws) (fun i => by simpa [Ctx.proj_castSucc, Fin.init] using hm i.castSucc), ?_⟩
        have hlast := hm (Fin.last j)
        rw [Ctx.proj_last] at hlast
        exact hlast
    exact hgen (I_st.indices st.sort){ls_st} vis (fun i => by rw [← Ctx.proj_instL]; exact hmem_idx i)
  -- Step E: Constructor membership and public value equality
  have hpub := m.sound.inductivePublic st.head ls_st
  have hctor_mem := hpub.ctor_mem st.sort c vps_st vfds vrecFds hctx_st hrec_st
  have hctor_mem' : m.atoms (.ctor st.head st.sort c ls_st vps_st vfds vrecFds) ∈
      InstOf m S ρ ls vps k vis := by
    have hfun : (fun i => m.atoms[Fin.append vps_st vfds]⟦((I_st.ctors st.sort c).targetIndices i){ls_st}⟧) = vis :=
      funext fun i => (hvis_st i).symm
    rw [hfun] at hctor_mem
    exact hctor_mem
  have hv_mem : auxCtorVal S ls k c vfds vrecFds ∈ InstOf m S ρ ls vps k vis := by
    unfold auxCtorVal
    split
    · rename_i hzero_st
      -- Container level is 0: `InstOf ∈ S_ 0 = truth`, so any inhabited fibre contains `∅`.
      have hhat : AtomsMap (𝟙 ζ₀) m.atoms m.atoms :=
        funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
      have hrules := hpub.rules .refl hhat
      have hη_id : st.head.map (Env.Prefix.refl (E := E₀)).sigs = st.head :=
        (Head.functor _).map_id_apply _ st.head
      rw [hη_id] at hrules
      let nI := st.sig.nparams + st.sig.nindices st.sort
      let γ : Slots.{u} nI := Fin.append vps_st vis
      have hind := hrules.ind (n := nI) (γ := γ) (s := st.sort)
        (ps₁ := fun q => .var (q.castAdd _)) (ps₂ := fun q => .var (q.castAdd _))
        (is₁ := fun i => .var (Fin.natAdd _ i)) (is₂ := fun i => .var (Fin.natAdd _ i))
        (fun q => ⟨rfl, by
          rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst]
          have hq : (fun p => m.atoms[γ]⟦Expr.var (p.castAdd (st.sig.nindices st.sort))⟧) = vps_st := by
            funext p; simp [Expr.denote, γ]
          simpa [hq, Expr.denote, γ] using hsp q⟩)
        (fun i => ⟨rfl, by
          have hsemIdx : m.atoms[![]] ⊨ γ : (I_st.params ++ I_st.indices st.sort){ls_st} := by
            rw [Ctx.instL_append]
            exact SemCtx.of_reachable_denote hsp hreach_vis
          rw [Ctx.instL_append, SemCtx.append_iff] at hsemIdx
          have hi := hsemIdx.2 i
          rw [← Ctx.proj_instL] at hi
          simp only [Inductive.indexType, Expr.denote_subst]
          have hsub : (fun x => m.atoms[γ]⟦Fin.append (fun p => Expr.var (p.castAdd _))
              (fun prev : Fin i.val => Expr.var (Fin.natAdd _ (prev.castLE i.isLt.le))) x⟧) =
              Fin.append vps_st (fun prev : Fin i.val => vis (prev.castLE i.isLt.le)) := by
            funext x; cases x using Fin.addCases with
            | left p => simp [Expr.denote, γ]
            | right prev => rw [Fin.append_right, Fin.append_right]; simp [Expr.denote, γ]
          rw [hsub]
          simpa [Expr.denote, γ] using hi⟩)
      have hmem_tr : InstOf m S ρ ls vps k vis ∈ truth := by
        have hm := hind.mem
        simp only [Expr.denote, γ] at hm
        have hlv : I_st.level{ls_st}.eval ![] = 0 := by
          have : I_st.level{ls_st} = (I_st.level{st.levels}){ls} :=
            (Level.inst_inst st.levels ls I_st.level).symm
          rw [this]; exact hzero_st
        rw [hlv] at hm
        have hps_id : (fun q => Fin.append vps_st vis (q.castAdd (st.sig.nindices st.sort))) = vps_st := by
          funext q; exact Fin.append_left vps_st vis q
        have his_id : (fun i => Fin.append vps_st vis (Fin.natAdd st.sig.nparams i)) = vis := by
          funext i; exact Fin.append_right vps_st vis i
        rw [hps_id, his_id] at hm
        exact hm
      have heq_empty : m.atoms (.ctor st.head st.sort c ls_st vps_st vfds vrecFds) = ∅ := by
        rcases mem_truth.mp hmem_tr with h0 | h1
        · rw [h0] at hctor_mem'; exact absurd hctor_mem' (notMem_empty _)
        · rw [h1] at hctor_mem'; exact mem_verum.mp hctor_mem'
      rwa [← heq_empty]
    · rename_i hne_st
      have hlv : I_st.level{ls_st}.eval ![] ≠ 0 := by
        have : I_st.level{ls_st} = (I_st.level{st.levels}){ls} :=
          (Level.inst_inst st.levels ls I_st.level).symm
        rw [this]; exact hne_st
      have hpack := hpub.ctorPack st.sort c vps_st vfds vrecFds hlv hctx_st hrec_st
      rwa [← hpack]
  exact (auxTag_mem_BOf m S).mpr ⟨hreach_vis, hv_mem⟩

/-- Least fixed point `Y_{X, ρ}` of `AuxOp B_ρ X` on `Set.Iic B_ρ`. -/
noncomputable def YOf (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (X : ZFSet.{u}) (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.lfp (BOf m S ρ ls vps) (AuxOp m S hvalid ls vps (BOf m S ρ ls vps) X)

theorem YOf_subset_BOf {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}} :
    YOf m S hvalid ls vps X ρ ⊆ BOf m S ρ ls vps :=
  lfp_subset

theorem YOf_fixed {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}} :
    AuxOp m S hvalid ls vps (BOf m S ρ ls vps) X (YOf m S hvalid ls vps X ρ) =
      YOf m S hvalid ls vps X ρ :=
  lfp_fixed (fun _ _ => AuxOp_subset m S hvalid _ _ _)
    (fun _ _ _ _ h => AuxOp_mono m S hvalid _ subset_rfl h)

include hE₀ in
theorem mem_YOf_of_auxStepPred {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}}
    (hpred : AuxStepPred m S hvalid ls vps X (YOf m S hvalid ls vps X ρ) k vis v) :
    auxTag S k vis v ∈ YOf m S hvalid ls vps X ρ := by
  rw [← YOf_fixed m S hvalid]
  exact mem_sep.mpr ⟨auxStepPred_mem_BOf m hE₀ S hvalid hρ hvps (YOf_subset_BOf m S hvalid) hpred,
    k, vis, v, rfl, hpred⟩

include hE₀ in
/-- Step 2.2: `ρ`-independence of `Y_{X, ρ}` via intersection closure. -/
theorem YOf_eq {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ₁ ρ₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ₁ : LevelSortedAt m I ls vps X ρ₁) (hρ₂ : LevelSortedAt m I ls vps X ρ₂)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YOf m S hvalid ls vps X ρ₁ = YOf m S hvalid ls vps X ρ₂ := by
  have hle : ∀ {ρ₁ ρ₂}, LevelSortedAt m I ls vps X ρ₁ → LevelSortedAt m I ls vps X ρ₂ →
      YOf m S hvalid ls vps X ρ₁ ⊆ YOf m S hvalid ls vps X ρ₂ := by
    intro ρ₁ ρ₂ h₁ h₂
    have hsub : YOf m S hvalid ls vps X ρ₂ ∩ BOf m S ρ₁ ls vps ⊆ BOf m S ρ₁ ls vps :=
      fun _ hz => (mem_inter.mp hz).2
    have hcl : AuxOp m S hvalid ls vps (BOf m S ρ₁ ls vps) X
        (YOf m S hvalid ls vps X ρ₂ ∩ BOf m S ρ₁ ls vps) ⊆
        YOf m S hvalid ls vps X ρ₂ ∩ BOf m S ρ₁ ls vps := by
      intro e he
      obtain ⟨heB₁, k, vis, v, rfl, hpred⟩ := mem_sep.mp he
      have hpred₂ : AuxStepPred m S hvalid ls vps X (YOf m S hvalid ls vps X ρ₂) k vis v :=
        hpred.mono m S hvalid subset_rfl (fun _ hz => (mem_inter.mp hz).1)
      exact mem_inter.mpr ⟨mem_YOf_of_auxStepPred m hE₀ S hvalid h₂ hvps hpred₂, heB₁⟩
    exact subset_trans (lfp_least hsub hcl) (fun _ hz => (mem_inter.mp hz).1)
  exact subset_antisymm (hle hρ₁ hρ₂) (hle hρ₂ hρ₁)

/-- Canonical `ρ`-independent auxiliary fixed point `Y_X`, defined using `frozenAtoms`. -/
noncomputable def YCand (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (X : ZFSet.{u}) : ZFSet.{u} :=
  YOf m S hvalid ls vps X (frozenAtoms m ls vps X)

include hE₀ in
theorem YCand_eq_YOf {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YCand m S hvalid ls vps X = YOf m S hvalid ls vps X ρ :=
  YOf_eq m hE₀ S hvalid (frozenAtoms_levelSortedAt m ls hzero vps X) hρ hvps

include hE₀ in
theorem YCand_subset_BOf {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YCand m S hvalid ls vps X ⊆ BOf m S ρ ls vps := by
  rw [YCand_eq_YOf m hE₀ S hvalid hzero hρ hvps]
  exact YOf_subset_BOf m S hvalid

include hE₀ in
theorem mem_YCand_of_auxStepPred {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {k : Fin nStates} {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}}
    (hpred : AuxStepPred m S hvalid ls vps X (YCand m S hvalid ls vps X) k vis v) :
    auxTag S k vis v ∈ YCand m S hvalid ls vps X :=
  mem_YOf_of_auxStepPred m hE₀ S hvalid (frozenAtoms_levelSortedAt m ls hzero vps X) hvps hpred

include hE₀ in
/-- Step 2.4(a): monotonicity of `Y_X` in `X`. -/
theorem YCand_mono {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X X' : ZFSet.{u}} (hX : X ⊆ X') :
    YCand m S hvalid ls vps X ⊆ YCand m S hvalid ls vps X' := by
  let ρX := frozenAtoms m ls vps X
  have hsub : YCand m S hvalid ls vps X' ∩ BOf m S ρX ls vps ⊆ BOf m S ρX ls vps :=
    fun _ hz => (mem_inter.mp hz).2
  have hcl : AuxOp m S hvalid ls vps (BOf m S ρX ls vps) X
      (YCand m S hvalid ls vps X' ∩ BOf m S ρX ls vps) ⊆
      YCand m S hvalid ls vps X' ∩ BOf m S ρX ls vps := by
    intro e he
    obtain ⟨heB, k, vis, v, rfl, hpred⟩ := mem_sep.mp he
    have hpred' : AuxStepPred m S hvalid ls vps X' (YCand m S hvalid ls vps X') k vis v :=
      hpred.mono m S hvalid hX (fun _ hz => (mem_inter.mp hz).1)
    exact mem_inter.mpr ⟨mem_YCand_of_auxStepPred m hE₀ S hvalid hzero hvps hpred', heB⟩
  exact subset_trans (lfp_least hsub hcl) (fun _ hz => (mem_inter.mp hz).1)

/-! ### Section 4: Step 2.3 — Strong induction (`BOf ⊆ YCand` and `YCand = BOf`) -/

theorem apps_cast {n k : Nat} (h : n = k) (f : ZFSet.{u}) (xs : Slots.{u} n) :
    Aczel.apps f (fun i : Fin k => xs (i.cast h.symm)) = Aczel.apps f xs := by
  subst h; rfl

theorem reachable_of_proj_mem {ζ : Sigs} {a mIdx : Nat}
    (ε : Atom ζ 0 → ZFSet.{u}) (Δ : Ctx ζ 0 a (a + mIdx))
    (base : Slots.{u} a) (ws : Slots.{u} mIdx)
    (hm : ∀ i : Fin mIdx,
      ws i ∈ ε[Fin.append base (fun prev : Fin i.val => ws (prev.castLE i.isLt.le))]⟦Δ.proj i⟧) :
    Reachable (· = base) (Ctx.denote ε ![] Δ) (Fin.append base ws) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have : ws = ![] := Subsingleton.elim _ _
    rw [this]; exact .nil (by funext q; simp)
  | snoc j Δ ty ih =>
    rw [append_snoc_init]
    change Reachable (· = base) ((Ctx.denote ε ![] Δ).snoc _) _
    rw [reachable_snoc_iff]
    refine ⟨ih (Fin.init ws) (fun i => by simpa [Ctx.proj_castSucc, Fin.init] using hm i.castSucc), ?_⟩
    have hlast := hm (Fin.last j)
    rw [Ctx.proj_last] at hlast
    exact hlast

theorem ctx_denote_append {ζ : Sigs} {ℓ a b c : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
    (Γ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b c) :
    Ctx.denote ε ν (Γ ++ Δ) = Ctx.denote ε ν Γ ++ Ctx.denote ε ν Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact congrArg (fun x => Tele.snoc x _) ih

theorem ordinaryTeleAux_proj {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ ι s csig)
    (m' : Nat) (hm' : m' ≤ csig.nfields) (j : Fin m') :
    (ctor.ordinaryTeleAux m' hm').proj j = (ctor.ordinary (j.castLE hm')).type := by
  induction m' with
  | zero => exact Fin.elim0 j
  | succ m' ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Ctor.ordinaryTeleAux, Ctx.proj_last]
      congr 1
    · simp only [Ctor.ordinaryTeleAux, Ctx.proj_castSucc]
      exact ih (Nat.le_of_succ_le hm') j'

theorem substN₁_reachable_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I)
    {k : Nat} (Δ : Ctx ζ₀ st.sig.nlevels st.sig.nparams (st.sig.nparams + k))
    (vfds : Slots.{u} k) :
    Reachable (· = vps)
      (Ctx.denote ρ ![] (Ctx.substN st.params k ((Δ.map (.step .refl)){st.levels})){ls})
      (Fin.append vps vfds) ↔
    Reachable (· = stateParamsOf ρ ls vps st)
      (Ctx.denote m.atoms ![] Δ{st.levels{ls}})
      (Fin.append (stateParamsOf ρ ls vps st) vfds) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hvf : vfds = ![] := Subsingleton.elim _ _
    subst hvf
    constructor <;> intro _ <;> exact .nil (by funext q; simp)
  | snoc j Δ ty ih =>
    rw [append_snoc_init, append_snoc_init]
    have hden := denote_substParams_of m hρ st ty (Fin.init vfds)
    change Reachable (· = vps)
      ((Ctx.denote ρ ![] (Ctx.substN st.params j ((Ctx.map (.step .refl) Δ){st.levels})){ls}).snoc
        (fun γ => ρ[γ]⟦(st.substParams ty){ls}⟧)) _ ↔
      Reachable (· = stateParamsOf ρ ls vps st)
      ((Ctx.denote m.atoms ![] Δ{st.levels{ls}}).snoc
        (fun γ => m.atoms[γ]⟦ty{st.levels{ls}}⟧)) _
    rw [reachable_snoc_iff, reachable_snoc_iff, ih (Fin.init vfds), hden]

theorem substTele₂_reachable_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I)
    {k₁ k₂ : Nat} (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁) (st.sig.nparams + k₁ + k₂))
    (vfds : Slots.{u} k₁) (vd : Slots.{u} k₂) :
    Reachable (· = Fin.append vps vfds)
      (Ctx.denote ρ ![] (st.substTele₂ Δ){ls})
      (Fin.append (Fin.append vps vfds) vd) ↔
    Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vfds)
      (Ctx.denote m.atoms ![] Δ{st.levels{ls}})
      (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vd) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hvd : vd = ![] := Subsingleton.elim _ _
    subst hvd
    constructor <;> intro _ <;> exact .nil (by funext q; simp)
  | snoc j Δ ty ih =>
    rw [append_snoc_init, append_snoc_init]
    have hden := denote_substParams₂_of m hρ st ty vfds (Fin.init vd)
    change Reachable (· = Fin.append vps vfds)
      ((Ctx.denote ρ ![] (st.substTele₂ Δ){ls}).snoc
        (fun γ => ρ[γ]⟦(st.substParams₂ ty){ls}⟧)) _ ↔
      Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vfds)
      ((Ctx.denote m.atoms ![] Δ{st.levels{ls}}).snoc
        (fun γ => m.atoms[γ]⟦ty{st.levels{ls}}⟧)) _
    rw [reachable_snoc_iff, reachable_snoc_iff, ih (Fin.init vd), hden]

theorem substTele₃_reachable_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I)
    {k₁ k₂ k₃ : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂) (st.sig.nparams + k₁ + k₂ + k₃))
    (vfds : Slots.{u} k₁) (vrecFds : Slots.{u} k₂) (vd : Slots.{u} k₃) :
    Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote ρ ![] (st.substTele₃ Δ){ls})
      (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd) ↔
    Reachable (· = Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds)
      (Ctx.denote m.atoms ![] Δ{st.levels{ls}})
      (Fin.append (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds) vd) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hvd : vd = ![] := Subsingleton.elim _ _
    subst hvd
    constructor <;> intro _ <;> exact .nil (by funext q; simp)
  | snoc j Δ ty ih =>
    rw [append_snoc_init, append_snoc_init]
    have hden := denote_substParams₃_of m hρ st ty vfds vrecFds (Fin.init vd)
    change Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      ((Ctx.denote ρ ![] (st.substTele₃ Δ){ls}).snoc
        (fun γ => ρ[γ]⟦(st.substParams₃ ty){ls}⟧)) _ ↔
      Reachable (· = Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds)
      ((Ctx.denote m.atoms ![] Δ{st.levels{ls}}).snoc
        (fun γ => m.atoms[γ]⟦ty{st.levels{ls}}⟧)) _
    rw [reachable_snoc_iff, reachable_snoc_iff, ih (Fin.init vd), hden]

theorem ctx_castEnd_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b b' : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    (h : b = b') (Δ : Ctx ζ ℓ₁ a b) :
    (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by
  subst h; rfl

theorem reachable_append_iff {a b c : Nat} {P : Slots.{u} a → Prop}
    {T₁ : SemTele.{u} a b} {T₂ : SemTele.{u} b c} {γ : Slots.{u} c} :
    Reachable P (T₁ ++ T₂) γ ↔
      Reachable P T₁ (fun i : Fin b => γ (i.castLE T₂.le)) ∧
      Reachable (· = fun i : Fin b => γ (i.castLE T₂.le)) T₂ γ := by
  induction T₂ with
  | nil =>
    constructor
    · intro h; exact ⟨h, .nil rfl⟩
    · rintro ⟨h, _⟩; exact h
  | snoc T₂ F ih =>
    rw [← Fin.snoc_init_self γ]
    change Reachable P ((T₁ ++ T₂).snoc F) (Slots.snoc _ _) ↔
      Reachable P T₁ _ ∧ Reachable _ (T₂.snoc F) (Slots.snoc _ _)
    rw [reachable_snoc_iff, reachable_snoc_iff, ih]
    have hpre : (fun i : Fin b => Slots.snoc (Fin.init γ) (γ (Fin.last _)) (i.castLE (Nat.le_succ_of_le T₂.le))) =
        (fun i : Fin b => Fin.init γ (i.castLE T₂.le)) := by
      funext i
      have hi : i.castLE (Nat.le_succ_of_le T₂.le) = (i.castLE T₂.le).castSucc := by ext; rfl
      rw [hi]; exact Fin.snoc_castSucc _ _ _
    rw [hpre]
    tauto

theorem substN₂_reachable_iff {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (st : NestedState E₀ I)
    {k₁ k₂ : Nat} (Δ : Ctx ζ₀ st.sig.nlevels st.sig.nparams (st.sig.nparams + k₁ + k₂))
    (vfds : Slots.{u} k₁) (vrecFds : Slots.{u} k₂) :
    Reachable (· = vps)
      (Ctx.denote ρ ![] (Ctx.substN₂ st.params k₁ k₂ ((Δ.map (.step .refl)){st.levels})){ls})
      (Fin.append (Fin.append vps vfds) vrecFds) ↔
    Reachable (· = stateParamsOf ρ ls vps st)
      (Ctx.denote m.atoms ![] Δ{st.levels{ls}})
      (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds) := by
  let p := Tele.split (Nat.le_add_right st.sig.nparams k₁) k₂ Δ
  have hsp : p.1 ++ p.2 = Δ := Tele.append_split (Nat.le_add_right st.sig.nparams k₁) Δ
  rw [← hsp, Ctx.map_append, Ctx.instL_append, Ctx.substN₂_append, Ctx.instL_append,
    Ctx.instL_append, ctx_denote_append, ctx_denote_append,
    reachable_append_iff, reachable_append_iff]
  have hleft1 : (fun i : Fin (ι.nparams + k₁) =>
      Fin.append (Fin.append vps vfds) vrecFds (i.castLE (Nat.le_add_right _ _))) =
      Fin.append vps vfds := by
    funext i; exact Fin.append_left (Fin.append vps vfds) vrecFds i
  have hleft2 : (fun i : Fin (st.sig.nparams + k₁) =>
      Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds (i.castLE (Nat.le_add_right _ _))) =
      Fin.append (stateParamsOf ρ ls vps st) vfds := by
    funext i; exact Fin.append_left (Fin.append (stateParamsOf ρ ls vps st) vfds) vrecFds i
  rw [hleft1, hleft2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(substN₁_reachable_iff m hρ st p.1 vfds).mp h1, ?_⟩
    exact (substTele₂_reachable_iff m hρ st p.2 vfds vrecFds).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨(substN₁_reachable_iff m hρ st p.1 vfds).mpr h1, ?_⟩
    exact (substTele₂_reachable_iff m hρ st p.2 vfds vrecFds).mpr h2

theorem auxFieldCtx_sem_of {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (vfds : Slots.{u} (st₀.sig.auxCtors a₁ c₁).ctorNfields)
    (vrecFds : Slots.{u} (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
    (hreach : Reachable (· = stateParamsOf ρ ls vps st₀)
      (Ctx.denote m.atoms ![] (E₀.allFieldTele st₀.head (st₀.levels{ls}) .var (.inr a₁) c₁))
      (Fin.append (Fin.append (stateParamsOf ρ ls vps st₀) vfds) vrecFds)) :
    ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds : (st₀.auxFieldCtx a₁ c₁){ls} := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := fun p => by
    have hp := hvps p
    rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
    simpa [Ctx.get_instL] using hp
  unfold NestedState.auxFieldCtx
  rw [Ctx.instL_append]
  refine SemCtx.of_reachable_denote hvps_ρ ?_
  apply (substN₂_reachable_iff m hρ st₀ _ vfds vrecFds).mpr
  rw [Env.allFieldTele_instL]
  have hlp : (Level.param : Fin st₀.sig.nlevels → Level st₀.sig.nlevels){st₀.levels{ls}} = st₀.levels{ls} :=
    funext fun _ => rfl
  have hvar : ((Expr.var : Fin st₀.sig.nparams → Expr ζ₀ st₀.sig.nlevels st₀.sig.nparams)){st₀.levels{ls}} = .var :=
    funext fun _ => rfl
  rw [hlp, hvar]
  exact hreach

include hE₀ in
/-- Constructor value in `m` agrees with `auxCtorVal` (using `ctorPack` at positive container
level and proof irrelevance at level 0). -/
theorem ctor_eq_auxCtorVal {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (st : NestedState E₀ I)
    (hsp : m.atoms[![]] ⊨ stateParamsOf ρ ls vps st : (E₀.get st.head).block.params{st.levels{ls}})
    (c : Fin (st.sig.nctors st.sort))
    (vfds : Slots.{u} (st.sig.ctors st.sort c).nfields)
    (vrecFds : Slots.{u} (st.sig.ctors st.sort c).nrecFields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps st) vfds :
      ((E₀.get st.head).block.params ++ ((E₀.get st.head).block.ctors st.sort c).ordinaryTele){st.levels{ls}})
    (hrec_st : ∀ r, vrecFds r ∈ m.atoms[Fin.append (stateParamsOf ρ ls vps st) vfds]⟦(((E₀.get st.head).block.ctors st.sort c).recursive r).instantiatedType
        (E₀.get st.head).block st.head (st.levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧) :
    m.atoms (.ctor st.head st.sort c (st.levels{ls}) (stateParamsOf ρ ls vps st) vfds vrecFds) =
      (if ((E₀.get st.head).block.level{st.levels}){ls}.eval ![] = 0 then ∅
       else entryValue (tagOf st.sort c) (packFin vfds (tuple vrecFds))) := by
  let I_st := (E₀.get st.head).block
  let ls_st := st.levels{ls}
  let vps_st := stateParamsOf ρ ls vps st
  have hpub := m.sound.inductivePublic st.head ls_st
  split
  · rename_i hzero_st
    have hctor_mem := hpub.ctor_mem st.sort c vps_st vfds vrecFds hctx_st hrec_st
    let vis_st : Slots.{u} (st.sig.nindices st.sort) :=
      fun i => m.atoms[Fin.append vps_st vfds]⟦((I_st.ctors st.sort c).targetIndices i){ls_st}⟧
    -- Reachability of `vis_st` via `CtorWF.targetIndices`
    have hreach_vis : Reachable (· = vps_st)
        (Ctx.denote m.atoms ![] (I_st.indices st.sort){ls_st}) (Fin.append vps_st vis_st) := by
      obtain ⟨ζ₁, E₁, I₁, pre₁, hhead_eq, _, hI₁, -, -⟩ := hE₀.inductiveWF st.head
      let pre_all : E₁.as ⟶ E₀.as := Env.Prefix.step .refl ≫ pre₁
      have hI_eq : I_st = I₁.map pre_all.sigs := by
        have h1 := Env.get_map pre₁ (Head.here (sig := .inductive st.sig))
        rw [← hhead_eq] at h1
        have h2 : I_st = ((E₁.snoc (.inductive I₁)).get .here).block.map pre₁.sigs := by
          dsimp only [I_st]; rw [h1, Entry.block_map]
        rw [show ((E₁.snoc (.inductive I₁)).get .here).block = I₁.map (.step .refl) from rfl] at h2
        rw [show pre_all.sigs = Sigs.Prefix.step (sig := .inductive st.sig) .refl ≫ pre₁.sigs from
          Env.forget.map_comp _ _]
        simpa [Inductive.map_comp] using h2
      refine reachable_of_proj_mem m.atoms (I_st.indices st.sort){ls_st} vps_st vis_st (fun i => ?_)
      rw [← Ctx.proj_instL]
      have hti := (hI₁.ctors st.sort c).targetIndices i
      have hmap := Defeq.instLevel ls_st (Defeq.map pre_all hti)
      have hsem := soundness m.semDecls m.semDeclRules hE₀ hmap (Fin.append vps_st vfds) (by
        have hctx_eq : (Ctx.map pre_all.sigs
            (I₁.params ++ (I₁.ctors st.sort c).ordinaryTele)){ls_st} =
            (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){ls_st} := by
          rw [Ctx.map_append, hI_eq]; congr 1; congr 1
          exact (Ctor.ordinaryTele_map pre_all.sigs (I₁.ctors st.sort c)).symm
        rwa [hctx_eq])
      have hm := hsem.mem
      rw [Inductive.indexType_map, Inductive.indexType_instL] at hm
      have hti_eq : (Expr.map pre_all.sigs ((I₁.ctors st.sort c).targetIndices i)){ls_st} =
          ((I_st.ctors st.sort c).targetIndices i){ls_st} := by
        rw [hI_eq]; simp [Inductive.map, Ctor.map]
      rw [hti_eq] at hm
      simp only [Inductive.indexType] at hm
      rw [Expr.denote_subst] at hm
      have hblk_idx : (I₁.map pre_all.sigs).indices st.sort = I_st.indices st.sort := by rw [hI_eq]
      have hsub : (fun x => m.atoms[Fin.append vps_st vfds]⟦
          Fin.append
            (InstLevel.inst ls_st fun p : Fin st.sig.nparams =>
              Expr.map pre_all.sigs (Expr.var (ζ := ζ₁) (ℓ := st.sig.nlevels)
                (n := st.sig.nparams + (st.sig.ctors st.sort c).nfields) ⟨p.val, by omega⟩))
            (fun prev : Fin i.val =>
              InstLevel.inst ls_st (fun j => Expr.map pre_all.sigs ((I₁.ctors st.sort c).targetIndices j))
                (prev.castLE i.isLt.le)) x⟧) =
          Fin.append vps_st (fun prev : Fin i.val => vis_st (prev.castLE i.isLt.le)) := by
        funext x; cases x using Fin.addCases with
        | left p =>
          rw [Fin.append_left, Fin.append_left]
          change Fin.append vps_st vfds (p.castAdd _) = vps_st p
          exact Fin.append_left vps_st vfds p
        | right prev =>
          rw [Fin.append_right, Fin.append_right]
          have hp_eq : (Expr.map pre_all.sigs
              ((I₁.ctors st.sort c).targetIndices (prev.castLE i.isLt.le))){ls_st} =
              ((I_st.ctors st.sort c).targetIndices (prev.castLE i.isLt.le)){ls_st} := by
            rw [hI_eq]; simp [Inductive.map, Ctor.map]
          change m.atoms[Fin.append vps_st vfds]⟦
            (Expr.map pre_all.sigs ((I₁.ctors st.sort c).targetIndices (prev.castLE i.isLt.le))){ls_st}⟧ = _
          rw [hp_eq]
      rw [hblk_idx, hsub] at hm
      simpa [Level.inst_param, vis_st] using hm
    have hhat : AtomsMap (𝟙 ζ₀) m.atoms m.atoms :=
      funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
    have hrules := hpub.rules .refl hhat
    have hη_id : st.head.map (Env.Prefix.refl (E := E₀)).sigs = st.head :=
      (Head.functor _).map_id_apply _ st.head
    rw [hη_id] at hrules
    let nI := st.sig.nparams + st.sig.nindices st.sort
    let γ : Slots.{u} nI := Fin.append vps_st vis_st
    have hind := hrules.ind (n := nI) (γ := γ) (s := st.sort)
      (ps₁ := fun q => .var (q.castAdd _)) (ps₂ := fun q => .var (q.castAdd _))
      (is₁ := fun i => .var (Fin.natAdd _ i)) (is₂ := fun i => .var (Fin.natAdd _ i))
      (fun q => ⟨rfl, by
        rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst]
        have hq : (fun p => m.atoms[γ]⟦Expr.var (p.castAdd (st.sig.nindices st.sort))⟧) = vps_st := by
          funext p; simp [Expr.denote, γ]
        simpa [hq, Expr.denote, γ] using hsp q⟩)
      (fun i => ⟨rfl, by
        have hsemIdx : m.atoms[![]] ⊨ γ : (I_st.params ++ I_st.indices st.sort){ls_st} := by
          rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hsp hreach_vis
        rw [Ctx.instL_append, SemCtx.append_iff] at hsemIdx
        have hi := hsemIdx.2 i
        rw [← Ctx.proj_instL] at hi
        simp only [Inductive.indexType, Expr.denote_subst]
        have hsub : (fun x => m.atoms[γ]⟦Fin.append (fun p => Expr.var (p.castAdd _))
            (fun prev : Fin i.val => Expr.var (Fin.natAdd _ (prev.castLE i.isLt.le))) x⟧) =
            Fin.append vps_st (fun prev : Fin i.val => vis_st (prev.castLE i.isLt.le)) := by
          funext x; cases x using Fin.addCases with
          | left p => simp [Expr.denote, γ]
          | right prev => rw [Fin.append_right, Fin.append_right]; simp [Expr.denote, γ]
        rw [hsub]; simpa [Expr.denote, γ] using hi⟩)
    have hmem_tr : m.atoms (.ind st.head st.sort ls_st vps_st vis_st) ∈ truth := by
      have hm := hind.mem
      simp only [Expr.denote, γ] at hm
      have hlv : I_st.level{ls_st}.eval ![] = 0 := by
        rw [show I_st.level{ls_st} = (I_st.level{st.levels}){ls} from
          (Level.inst_inst st.levels ls I_st.level).symm]
        exact hzero_st
      rw [hlv] at hm
      have hps_id : (fun q => Fin.append vps_st vis_st (q.castAdd (st.sig.nindices st.sort))) = vps_st := by
        funext q; exact Fin.append_left vps_st vis_st q
      have his_id : (fun i => Fin.append vps_st vis_st (Fin.natAdd st.sig.nparams i)) = vis_st := by
        funext i; exact Fin.append_right vps_st vis_st i
      rw [hps_id, his_id] at hm
      exact hm
    rcases mem_truth.mp hmem_tr with h0 | h1
    · rw [h0] at hctor_mem; exact absurd hctor_mem (notMem_empty _)
    · rw [h1] at hctor_mem; exact mem_verum.mp hctor_mem
  · rename_i hne_st
    have hlv : I_st.level{ls_st}.eval ![] ≠ 0 := by
      rw [show I_st.level{ls_st} = (I_st.level{st.levels}){ls} from
        (Level.inst_inst st.levels ls I_st.level).symm]
      exact hne_st
    exact hpub.ctorPack st.sort c vps_st vfds vrecFds hlv hctx_st hrec_st

include hE₀ in
/-- Indices of a native recursive field of `st` are reachable in the target state `S k'`. -/
theorem recField_indices_reachable {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (st : NestedState E₀ I)
    (c : Fin (st.sig.nctors st.sort))
    (vfds : Slots.{u} (st.sig.ctors st.sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps st) vfds :
      ((E₀.get st.head).block.params ++ ((E₀.get st.head).block.ctors st.sort c).ordinaryTele){st.levels{ls}})
    (r : Fin (st.sig.ctors st.sort c).nrecFields)
    (vd : Slots.{u} ((st.sig.ctors st.sort c).recursiveArity r))
    (hreach_vd : Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vfds)
      (Ctx.denote m.atoms ![] ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele){st.levels{ls}})
      (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vd))
    (k' : Fin nStates) (hmatch : NestedRecTargetMatches S st c r k')
    (hidxEq : (S k').sig.nindices (S k').sort = st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r)) :
    Reachable (· = stateParams S ρ ls vps k')
      (Ctx.denote m.atoms ![] ((E₀.get (S k').head).block.indices (S k').sort){(S k').levels{ls}})
      (Fin.append (stateParams S ρ ls vps k')
        (fun i => m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) vd]⟦
          (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices (i.cast hidxEq)).instSelf st.head){st.levels{ls}}⟧)) := by
  let I_st := (E₀.get st.head).block
  let ls_st := st.levels{ls}
  let vps_st := stateParamsOf ρ ls vps st
  let vis_all : Slots.{u} (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r)) :=
    fun i => m.atoms[Fin.append (Fin.append vps_st vfds) vd]⟦
      ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st}⟧
  obtain ⟨ζ₁, E₁, I₁, pre₁, hhead_eq, _, hI₁, -, -⟩ := hE₀.inductiveWF st.head
  have hI_eq : I_st = I₁.map ((Sigs.Prefix.step (sig := .inductive st.sig) .refl) ≫ pre₁.sigs) := by
    have h1 := Env.get_map pre₁ (Head.here (sig := .inductive st.sig))
    rw [← hhead_eq] at h1
    have h2 : I_st = ((E₁.snoc (.inductive I₁)).get .here).block.map pre₁.sigs := by
      dsimp only [I_st]; rw [h1, Entry.block_map]
    rw [show ((E₁.snoc (.inductive I₁)).get .here).block = I₁.map (.step .refl) from rfl] at h2
    simpa [Inductive.map_comp] using h2
  have hctx_map : (((I₁.params ++ (I₁.ctors st.sort c).ordinaryTele ++
      ((I₁.ctors st.sort c).recursive r).tele).map (.step .refl)).map pre₁.sigs){ls_st} =
      (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele ++ ((I_st.ctors st.sort c).recursive r).tele){ls_st} := by
    have hcc : ∀ {ℓ a b} (Δ : Ctx ζ₁ ℓ a b),
        (Δ.map (.step (sig := .inductive st.sig) .refl)).map pre₁.sigs =
          Δ.map ((Sigs.Prefix.step (sig := .inductive st.sig) .refl) ≫ pre₁.sigs) := by
      intro ℓ a b Δ; induction Δ with
      | nil => rfl
      | snoc Δ t ih => exact congrArg₂ Tele.snoc ih (((Expr.functor ℓ _).map_comp_apply _ _ t).symm)
    rw [hI_eq, hcc, Ctx.map_append, Ctx.map_append]
    simp [Inductive.map, Ctor.map, RecField.map]
  have hrIdx_map : ∀ j, ((((I₁.ctors st.sort c).recursive r).indices j).map pre₁.sigs){ls_st} =
      ((((I_st.ctors st.sort c).recursive r).indices j).instSelf st.head){ls_st} := fun j => by
    rw [hI_eq]; simp only [Inductive.map, Ctor.map, RecField.map]
    rw [hhead_eq]; exact congrArg (InstLevel.inst ls_st) (Expr.instSelf_prefix_liftSelf (pre₀ := pre₁.sigs) _).symm
  -- Per-index membership in `E₀.allIndexType`
  have hall_mem : ∀ j : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r)),
      vis_all j ∈ m.atoms[Fin.append vps_st vis_all]⟦
        E₀.allIndexType st.head ls_st ((st.sig.ctors st.sort c).recursiveTarget r)
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i)) j⟧ := by
    intro j
    have hidx_df := (((hI₁.ctors st.sort c).recursive r).indices j).toDefeq
    have hidx_map := Defeq.instLevel ls_st (Defeq.map pre₁ hidx_df)
    have hsem := soundness m.semDecls m.semDeclRules hE₀ hidx_map (Fin.append (Fin.append vps_st vfds) vd) (by
      rw [hctx_map, Ctx.instL_append]
      exact SemCtx.of_reachable_denote hctx_st hreach_vd)
    have hm := hsem.mem
    have hty_eq : (((E₁.snoc (.inductive I₁)).allIndexType .here Level.param
        ((st.sig.ctors st.sort c).recursiveTarget r) (fun p => .var ⟨p.val, by omega⟩)
        ((I₁.ctors st.sort c).recursive r).indices j).map pre₁.sigs){ls_st} =
        E₀.allIndexType st.head ls_st ((st.sig.ctors st.sort c).recursiveTarget r)
          (fun p => .var ⟨p.val, by omega⟩)
          (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st}) j := by
      rw [Env.allIndexType_map pre₁, Env.allIndexType_instL, ← hhead_eq]
      congr 1; funext i; exact hrIdx_map i
    rw [hrIdx_map j, hty_eq] at hm
    have hsub : E₀.allIndexType st.head ls_st ((st.sig.ctors st.sort c).recursiveTarget r)
        (fun p => .var ⟨p.val, by omega⟩)
        (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st}) j =
        (E₀.allIndexType st.head ls_st ((st.sig.ctors st.sort c).recursiveTarget r)
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i)) j).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st})) := by
      rw [Env.allIndexType_subst]; congr 1 <;> (funext x; simp)
    rw [hsub, Expr.denote_subst] at hm
    have hval : (fun v => m.atoms[Fin.append (Fin.append vps_st vfds) vd]⟦
        Fin.append (fun p => .var ⟨p.val, by omega⟩)
          (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st}) v⟧) =
        Fin.append vps_st vis_all := by
      funext v; cases v using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, Expr.denote]
        have hp : (⟨p.val, by omega⟩ : Fin (st.sig.nparams + (st.sig.ctors st.sort c).nfields +
            (st.sig.ctors st.sort c).recursiveArity r)) = (p.castAdd _).castAdd _ := by ext; rfl
        rw [hp, Fin.append_left, Fin.append_left]
      | right i => simp [vis_all]
    simpa [hval, vis_all] using hm
  -- Now transport `StateEqNoRec E₀ I (S k') (st.fam target)` to get `Reachable` in `(E₀.get (S k').head).block.indices (S k').sort`
  have hfam : StateEqNoRec E₀ I (S k') (st.fam ((st.sig.ctors st.sort c).recursiveTarget r)) := hmatch
  have hsplit : ∀ (t : st.sig.SortIdx) (vis_t : Slots.{u} (st.sig.allNindices t))
      (hvis_t : ∀ j, vis_t j ∈ m.atoms[Fin.append vps_st vis_t]⟦
        E₀.allIndexType st.head ls_st t (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i)) j⟧)
      (st' : NestedState E₀ I) (hmt : StateEqNoRec E₀ I st' (st.fam t))
      (hidx_t : st'.sig.nindices st'.sort = st.sig.allNindices t),
      Reachable (· = stateParamsOf ρ ls vps st')
        (Ctx.denote m.atoms ![] ((E₀.get st'.head).block.indices st'.sort){st'.levels{ls}})
        (Fin.append (stateParamsOf ρ ls vps st') (fun i => vis_t (i.cast hidx_t))) := by
    intro t vis_t hvis_t st' hmt hidx_t
    refine (reachable_indices_of_stateEqNoRec m hρ.atomsMap hρ.selfMem hvps hmt
      (fun i => vis_t (i.cast hidx_t)) (fun i => vis_t (i.cast (st.fam_nindices t)))
      (fun _ => rfl)).mpr ?_
    cases t with
    | inl s₁ =>
      refine reachable_of_proj_mem m.atoms (I_st.indices s₁){ls_st} vps_st vis_t (fun i => ?_)
      rw [← Ctx.proj_instL]
      have hi := hvis_t i
      simp only [Env.allIndexType_inl, Inductive.indexType, Expr.denote_subst] at hi
      have hsub : (fun x => m.atoms[Fin.append vps_st vis_t]⟦
          Fin.append (fun p => Expr.var (p.castAdd _))
            (fun prev : Fin i.val => Expr.var (Fin.natAdd _ (prev.castLE i.isLt.le))) x⟧) =
          Fin.append vps_st (fun prev : Fin i.val => vis_t (prev.castLE i.isLt.le)) := by
        funext x; cases x using Fin.addCases with
        | left p => simp [Expr.denote]
        | right prev => rw [Fin.append_right, Fin.append_right]; simp [Expr.denote]
      rwa [hsub] at hi
    | inr a₁ =>
      let aux₁ := I_st.auxSorts a₁
      let I_a := (E₀.get aux₁.head).block
      let ls_a := I_st.auxLevels a₁ ls_st
      let vps_a : Slots.{u} aux₁.containerSig.nparams :=
        fun q => m.atoms[vps_st]⟦((aux₁.params q).instSelf st.head){ls_st}⟧
      have hls_a : (st.fam (.inr a₁)).levels{ls} = ls_a := by
        funext j; exact Level.inst_inst st.levels ls (aux₁.levels j)
      have hps_a : stateParamsOf ρ ls vps (st.fam (.inr a₁)) = vps_a := by
        funext q; dsimp only [stateParamsOf, NestedState.fam, vps_a]
        rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
          Expr.denote_map (.step .refl) hρ.atomsMap]
        rfl
      rw [hls_a, hps_a]
      refine reachable_of_proj_mem m.atoms (I_a.indices aux₁.sort){ls_a} vps_a
        (fun i => vis_t (i.cast (st.fam_nindices (.inr a₁)))) (fun i => ?_)
      rw [← Ctx.proj_instL]
      have hi := hvis_t (i.cast aux₁.nindices_eq)
      dsimp only [Env.allIndexType] at hi
      simp only [Inductive.indexType, Expr.denote_subst] at hi
      have hsub : (fun x => m.atoms[Fin.append vps_st vis_t]⟦
          Fin.append (I_st.auxParams st.head a₁ ls_st fun p => Expr.var (p.castAdd _))
            (fun prev : Fin i.val => Expr.var (Fin.natAdd _ ((prev.castLE i.isLt.le).cast aux₁.nindices_eq))) x⟧) =
          Fin.append vps_a (fun prev : Fin i.val => vis_t ((prev.castLE i.isLt.le).cast (st.fam_nindices (.inr a₁)))) := by
        funext x; cases x using Fin.addCases with
        | left q =>
          rw [Fin.append_left, Fin.append_left]
          simp only [Inductive.auxParams, Expr.denote_subst, vps_a]
          congr 1; funext p; simp [Expr.denote]
        | right prev =>
          rw [Fin.append_right, Fin.append_right]
          simp only [Expr.denote, Fin.append_right]
          congr 1
      rw [show ((i.cast aux₁.nindices_eq).cast aux₁.nindices_eq.symm) = i from by ext; rfl] at hi
      rwa [hsub] at hi
  exact hsplit ((st.sig.ctors st.sort c).recursiveTarget r) vis_all hall_mem (S k') hfam hidxEq

private theorem stateEqNoRec_ctor_transfer
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    (c₂ : Fin (st₂.sig.nctors st₂.sort))
    (vfds₂ : Slots.{u} (st₂.sig.ctors st₂.sort c₂).nfields)
    (vrecFds₂ : Slots.{u} (st₂.sig.ctors st₂.sort c₂).nrecFields)
    (hctx₂ : m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps st₂) vfds₂ :
      ((E₀.get st₂.head).block.params ++ ((E₀.get st₂.head).block.ctors st₂.sort c₂).ordinaryTele){st₂.levels{ls}})
    (hrec₂ : ∀ r, vrecFds₂ r ∈ m.atoms[Fin.append (stateParamsOf ρ ls vps st₂) vfds₂]⟦(((E₀.get st₂.head).block.ctors st₂.sort c₂).recursive r).instantiatedType
        (E₀.get st₂.head).block st₂.head (st₂.levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧) :
    let c₁ : Fin (st₁.sig.nctors st₁.sort) := c₂.cast h.nctors_eq.symm
    have hnf : (st₁.sig.ctors st₁.sort c₁).nfields = (st₂.sig.ctors st₂.sort c₂).nfields :=
      stateEqNoRec_nfields_symm h c₂
    have hnrf : (st₁.sig.ctors st₁.sort c₁).nrecFields = (st₂.sig.ctors st₂.sort c₂).nrecFields :=
      stateEqNoRec_nrecFields_symm h c₂
    let vfds₁ : Slots.{u} (st₁.sig.ctors st₁.sort c₁).nfields := fun f => vfds₂ (f.cast hnf)
    let vrecFds₁ : Slots.{u} (st₁.sig.ctors st₁.sort c₁).nrecFields := fun r => vrecFds₂ (r.cast hnrf)
    (m.atoms[![]] ⊨ stateParamsOf ρ ls vps st₁ : (E₀.get st₁.head).block.params{st₁.levels{ls}}) ∧
    (m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps st₁) vfds₁ :
      ((E₀.get st₁.head).block.params ++ ((E₀.get st₁.head).block.ctors st₁.sort c₁).ordinaryTele){st₁.levels{ls}}) ∧
    (∀ r₁, vrecFds₁ r₁ ∈ m.atoms[Fin.append (stateParamsOf ρ ls vps st₁) vfds₁]⟦
      (((E₀.get st₁.head).block.ctors st₁.sort c₁).recursive r₁).instantiatedType
        (E₀.get st₁.head).block st₁.head (st₁.levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
    (∀ i₁ : Fin (st₁.sig.nindices st₁.sort),
      m.atoms[Fin.append (stateParamsOf ρ ls vps st₁) vfds₁]⟦
        (((E₀.get st₁.head).block.ctors st₁.sort c₁).targetIndices i₁){st₁.levels{ls}}⟧ =
      m.atoms[Fin.append (stateParamsOf ρ ls vps st₂) vfds₂]⟦(((E₀.get st₂.head).block.ctors st₂.sort c₂).targetIndices (i₁.cast h.nindices_eq)){st₂.levels{ls}}⟧) ∧
    m.atoms (.ctor st₁.head st₁.sort c₁ (st₁.levels{ls}) (stateParamsOf ρ ls vps st₁) vfds₁ vrecFds₁) =
      m.atoms (.ctor st₂.head st₂.sort c₂ (st₂.levels{ls}) (stateParamsOf ρ ls vps st₂) vfds₂ vrecFds₂) := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
    exact hvps p
  obtain ⟨ps₁, rfl, hps⟩ := h
  have hps_eq : stateParamsOf ρ ls vps (⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps₁⟩ : NestedState E₀ I) =
      stateParamsOf ρ ls vps st₂ := by
    funext q
    exact (soundness_noRec m hρ.atomsMap hρ.selfMem ((hps q).instLevel ls) vps hvps_ρ).eq
  dsimp only
  rw [hps_eq]
  have hsp₂ : m.atoms[![]] ⊨ stateParamsOf ρ ls vps st₂ : (E₀.get st₂.head).block.params{st₂.levels{ls}} := by
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx₂; exact hctx₂.1
  exact ⟨hsp₂, hctx₂, hrec₂, fun _ => rfl, rfl⟩

private theorem stateEqNoRec_recField_transfer
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {st₁ st₂ : NestedState E₀ I} (h : StateEqNoRec E₀ I st₁ st₂)
    (c₂ : Fin (st₂.sig.nctors st₂.sort))
    (vfds₂ : Slots.{u} (st₂.sig.ctors st₂.sort c₂).nfields)
    (r₁ : Fin (st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).nrecFields)
    (δ₁ : Slots.{u} ((st₁.sig.ctors st₁.sort (c₂.cast h.nctors_eq.symm)).recursiveArity r₁)) :
    let c₁ : Fin (st₁.sig.nctors st₁.sort) := c₂.cast h.nctors_eq.symm
    have hnf : (st₁.sig.ctors st₁.sort c₁).nfields = (st₂.sig.ctors st₂.sort c₂).nfields :=
      stateEqNoRec_nfields_symm h c₂
    have hnrf : (st₁.sig.ctors st₁.sort c₁).nrecFields = (st₂.sig.ctors st₂.sort c₂).nrecFields :=
      stateEqNoRec_nrecFields_symm h c₂
    let vfds₁ : Slots.{u} (st₁.sig.ctors st₁.sort c₁).nfields := fun f => vfds₂ (f.cast hnf)
    let r₂ : Fin (st₂.sig.ctors st₂.sort c₂).nrecFields := r₁.cast hnrf
    have har : (st₁.sig.ctors st₁.sort c₁).recursiveArity r₁ = (st₂.sig.ctors st₂.sort c₂).recursiveArity r₂ := by
      obtain ⟨_, rfl, _⟩ := h; rfl
    have hni : st₁.sig.allNindices ((st₁.sig.ctors st₁.sort c₁).recursiveTarget r₁) =
        st₂.sig.allNindices ((st₂.sig.ctors st₂.sort c₂).recursiveTarget r₂) := by
      obtain ⟨_, rfl, _⟩ := h; rfl
    let δ₂ : Slots.{u} ((st₂.sig.ctors st₂.sort c₂).recursiveArity r₂) := fun j => δ₁ (j.cast har.symm)
    (Reachable (· = Fin.append (stateParamsOf ρ ls vps st₁) vfds₁)
        (Ctx.denote m.atoms ![] ((((E₀.get st₁.head).block.ctors st₁.sort c₁).recursive r₁).tele){st₁.levels{ls}})
        (Fin.append (Fin.append (stateParamsOf ρ ls vps st₁) vfds₁) δ₁) ↔
      Reachable (· = Fin.append (stateParamsOf ρ ls vps st₂) vfds₂)
        (Ctx.denote m.atoms ![] ((((E₀.get st₂.head).block.ctors st₂.sort c₂).recursive r₂).tele){st₂.levels{ls}})
        (Fin.append (Fin.append (stateParamsOf ρ ls vps st₂) vfds₂) δ₂)) ∧
    (∀ i₁ : Fin (st₁.sig.allNindices ((st₁.sig.ctors st₁.sort c₁).recursiveTarget r₁)),
      m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st₁) vfds₁) δ₁]⟦
        (((((E₀.get st₁.head).block.ctors st₁.sort c₁).recursive r₁).indices i₁).instSelf st₁.head){st₁.levels{ls}}⟧ =
      m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st₂) vfds₂) δ₂]⟦
        (((((E₀.get st₂.head).block.ctors st₂.sort c₂).recursive r₂).indices (i₁.cast hni)).instSelf st₂.head){st₂.levels{ls}}⟧) := by
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step (sig := .inductive ι) .refl)){ls} := by
    intro p
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
    exact hvps p
  obtain ⟨ps₁, rfl, hps⟩ := h
  have hps_eq : stateParamsOf ρ ls vps (⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps₁⟩ : NestedState E₀ I) =
      stateParamsOf ρ ls vps st₂ := by
    funext q
    exact (soundness_noRec m hρ.atomsMap hρ.selfMem ((hps q).instLevel ls) vps hvps_ρ).eq
  dsimp only
  rw [hps_eq]
  exact ⟨Iff.rfl, fun _ => rfl⟩

/-- Ordinary-field step helper for `BOf_subset_YCand`. -/
private theorem BOf_ord_step
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates)
    (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hsp_st : m.atoms[![]] ⊨ stateParams S ρ ls vps k : (E₀.get (S k).head).block.params{(S k).levels{ls}})
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++ ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (hchild_aux : ∀ (fd : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (ht : ((hvalid k).ctors c).isChild fd = true)
      (k' : Fin nStates)
      (htgt : (((hvalid k).ctors c).ordChild fd ht).target = .inr k')
      (vd : Slots.{u} (((hvalid k).ctors c).ordChild fd ht).arity),
      Reachable (· = Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt))))
        (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild fd ht).tele){ls})
        (Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd) →
      Aczel.apps (vfds fd) vd ∈ InstOf m S ρ ls vps k'
        (fun i => m.atoms[Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd]⟦((((hvalid k).ctors c).ordChild fd ht).indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧) →
      auxTag S k'
        (fun i => m.atoms[Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd]⟦((((hvalid k).ctors c).ordChild fd ht).indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧)
        (Aczel.apps (vfds fd) vd) ∈ YCand m S hvalid ls vps X) :
    ∀ (fd : Fin ((S k).sig.ctors (S k).sort c).nfields),
      let hv := hvalid k
      let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
        Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))
      (∀ (hf : (hv.ctors c).isChild fd = false),
        vfds fd ∈ m.atoms[γ_fd]⟦(Classical.choose ((hv.ctors c).ordNonChild fd hf)){ls}⟧) ∧
      (∀ (ht : (hv.ctors c).isChild fd = true),
        let pf := (hv.ctors c).ordChild fd ht
        vfds fd ∈ SemTele.pi
          (fun δ =>
            match htgt : pf.target with
            | .inl s' => sortOf X s' (fun i => m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
            | .inr k' => auxFiber S (YCand m S hvalid ls vps X) k'
                (fun i => m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
          (Ctx.denote m.atoms ![] pf.tele{ls}) γ_fd) := by
  intro fd
  let st := S k
  let I_st := (E₀.get st.head).block
  let ls_st := st.levels{ls}
  let vps_st := stateParamsOf ρ ls vps st
  let hv := hvalid k
  let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
    Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))
  let γ_st_fd : Slots.{u} (st.sig.nparams + fd.val) :=
    Fin.append vps_st (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))
  have hctx_fd : m.atoms[![]] ⊨ γ_st_fd :
      (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux fd.val (Nat.le_of_lt fd.isLt)){ls_st} := by
    rw [Ctx.instL_append, SemCtx.append_iff]
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx_st
    refine ⟨hsp_st, fun prev => ?_⟩
    have hprev := hctx_st.2 (prev.castLE (Nat.le_of_lt fd.isLt))
    rw [← Ctx.proj_instL] at hprev ⊢
    rw [ordinaryTeleAux_proj, ← show ((I_st.ctors st.sort c).ordinaryTele).proj (prev.castLE (Nat.le_of_lt fd.isLt)) =
        ((I_st.ctors st.sort c).ordinary (prev.castLE (Nat.le_of_lt fd.isLt))).type from
      ordinaryTeleAux_proj _ _ le_rfl (prev.castLE (Nat.le_of_lt fd.isLt))]
    simpa [γ_st_fd] using hprev
  have hγ_fd : ρ[![]] ⊨ γ_fd : (st.ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt)){ls} :=
    (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c fd.val (Nat.le_of_lt fd.isLt) _).mpr hctx_fd
  have hfd_mem : vfds fd ∈ ρ[γ_fd]⟦(st.substParams ((I_st.ctors st.sort c).ordinary fd).type){ls}⟧ := by
    rw [denote_substParams_of m hρ st ((I_st.ctors st.sort c).ordinary fd).type
      (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))]
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx_st
    have hmem := hctx_st.2 fd
    rw [← Ctx.proj_instL] at hmem
    have hproj : ((I_st.ctors st.sort c).ordinaryTele).proj fd =
        ((I_st.ctors st.sort c).ordinary fd).type :=
      ordinaryTeleAux_proj _ _ le_rfl fd
    rw [hproj] at hmem
    simpa using hmem
  constructor
  · intro hf
    have hconv := (Classical.choose_spec ((hv.ctors c).ordNonChild fd hf)).1
    have heq := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem
      (TypeEqR.instLevel ls hconv) γ_fd hγ_fd
    rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap] at heq
    exact heq ▸ hfd_mem
  · intro ht
    let pf := (hv.ctors c).ordChild fd ht
    have heq := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem
      (TypeEqR.instLevel ls pf.conv) γ_fd hγ_fd
    rw [heq, Ctx.pi_instL, Realizes.denote.denotes_pi (reach := (· = γ_fd)) rfl (fun _ _ => rfl)] at hfd_mem
    refine SemTele.mem_pi_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
      (Δ₁ := (pf.tele.map (.step .refl)){ls}) (Δ₂ := pf.tele{ls})
      (γ₁ := γ_fd) (γ₂ := γ_fd) (fun j δ => ?_) (fun δ hreach happ => ?_) hfd_mem
    · rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
        Expr.denote_map (.step .refl) hρ.atomsMap]
    · split
      · rename_i s' htgt
        rw [sortExpr_eq_inl S htgt] at happ
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply] at happ
        have hps_eq : (fun p : Fin ι.nparams =>
            ρ[Fin.append γ_fd δ]⟦(Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
              (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity))){ls}⟧) = vps := by
          funext p
          have hp : (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity)) =
              (p.castAdd fd.val).castAdd pf.arity := by ext; rfl
          simp [hp, Expr.denote, γ_fd]
        have his_eq : (fun i : Fin (ι.nindices s') =>
            ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
            (fun i : Fin (ι.nindices s') =>
              m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
          funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
        have hls_eq : InstLevel.inst ls (Level.param : Param ι.nlevels → Level ι.nlevels) = ls := funext fun _ => rfl
        rw [hps_eq, his_eq, hls_eq, hρ.atTuple] at happ
        exact happ
      · rename_i k' htgt
        rw [sortExpr_eq_inr S htgt] at happ
        simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply] at happ
        have hps_eq : (fun q => ρ[Fin.append γ_fd δ]⟦(((S k').params q).wkN fd.val |>.wkN pf.arity){ls}⟧) =
            stateParams S ρ ls vps k' := by
          funext q; rw [denote_wkN_instL_append, denote_wkN_instL_append]; rfl
        have his_eq : (fun i : Fin ((S k').sig.nindices (S k').sort) =>
            ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
            (fun i : Fin ((S k').sig.nindices (S k').sort) =>
              m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
          funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
        have hat : ρ (.ind (.there (S k').head) (S k').sort ((S k').levels{ls})
            (stateParams S ρ ls vps k')
            (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)) =
            InstOf m S ρ ls vps k'
              (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) :=
          congrFun hρ.atomsMap (.ind (S k').head (S k').sort ((S k').levels{ls})
            (stateParams S ρ ls vps k') _)
        rw [hps_eq, his_eq, hat] at happ
        have hreach_m : Reachable (· = γ_fd) (Ctx.denote m.atoms ![] pf.tele{ls}) (Fin.append γ_fd δ) := by
          refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
            (Δ₁ := (pf.tele.map (.step .refl)){ls}) (Δ₂ := pf.tele{ls}) (γ₁ := γ_fd) (γ₂ := γ_fd)
            (fun j δ' => ?_) δ).mp hreach
          rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
            Expr.denote_map (.step .refl) hρ.atomsMap]
        exact mem_auxFiber.mpr (hchild_aux fd ht k' htgt δ hreach_m happ)

/-- Ordinary-child rank-decrease step helper for `BOf_subset_YCand`. -/
private theorem BOf_child_rank
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (rank : Fin nStates → Nat) (n : Nat)
    (ih : ∀ m' < n, ∀ (k₀ : Fin nStates), rank k₀ = m' →
      ∀ (vis : Slots.{u} ((S k₀).sig.nindices (S k₀).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k₀)
          (Ctx.denote m.atoms ![] ((E₀.get (S k₀).head).block.indices (S k₀).sort){(S k₀).levels{ls}})
          (Fin.append (stateParams S ρ ls vps k₀) vis) →
        v ∈ InstOf m S ρ ls vps k₀ vis →
        auxTag S k₀ vis v ∈ YCand m S hvalid ls vps X)
    (k : Fin nStates)
    (c : Fin ((S k).sig.nctors (S k).sort))
    (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (hctx_st : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds :
      ((E₀.get (S k).head).block.params ++ ((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele){(S k).levels{ls}})
    (fd : Fin ((S k).sig.ctors (S k).sort c).nfields)
    (ht : ((hvalid k).ctors c).isChild fd = true)
    (k' : Fin nStates)
    (htgt : (((hvalid k).ctors c).ordChild fd ht).target = .inr k')
    (hlt : rank k' < n)
    (vd : Slots.{u} (((hvalid k).ctors c).ordChild fd ht).arity)
    (hreach : Reachable (· = Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt))))
      (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild fd ht).tele){ls})
      (Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd))
    (happ : Aczel.apps (vfds fd) vd ∈ InstOf m S ρ ls vps k'
      (fun i => m.atoms[Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd]⟦((((hvalid k).ctors c).ordChild fd ht).indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧)) :
    auxTag S k'
      (fun i => m.atoms[Fin.append (Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))) vd]⟦((((hvalid k).ctors c).ordChild fd ht).indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧)
      (Aczel.apps (vfds fd) vd) ∈ YCand m S hvalid ls vps X := by
  let pf := ((hvalid k).ctors c).ordChild fd ht
  let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
    Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))
  have hctx_fd : m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps (S k))
      (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt))) :
      ((E₀.get (S k).head).block.params ++
        (((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux fd.val (Nat.le_of_lt fd.isLt))){(S k).levels{ls}} := by
    rw [Ctx.instL_append, SemCtx.append_iff]
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx_st
    refine ⟨hctx_st.1, fun prev => ?_⟩
    have hprev := hctx_st.2 (prev.castLE (Nat.le_of_lt fd.isLt))
    rw [← Ctx.proj_instL] at hprev ⊢
    rw [ordinaryTeleAux_proj, ← show (((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTele).proj
        (prev.castLE (Nat.le_of_lt fd.isLt)) =
        (((E₀.get (S k).head).block.ctors (S k).sort c).ordinary (prev.castLE (Nat.le_of_lt fd.isLt))).type from
      ordinaryTeleAux_proj _ _ le_rfl (prev.castLE (Nat.le_of_lt fd.isLt))]
    simpa using hprev
  have hγ_fd : ρ[![]] ⊨ γ_fd : ((S k).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt)){ls} :=
    (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c fd.val (Nat.le_of_lt fd.isLt) _).mpr hctx_fd
  have hreach_ρ : Reachable (· = γ_fd) (Ctx.denote ρ ![] (pf.tele.map (.step .refl)){ls})
      (Fin.append γ_fd vd) := by
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
      (Δ₁ := (pf.tele.map (.step .refl)){ls}) (Δ₂ := pf.tele{ls}) (γ₁ := γ_fd) (γ₂ := γ_fd)
      (fun j δ => ?_) vd).mpr hreach
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hρ.atomsMap]
  have hγ_full : ρ[![]] ⊨ Fin.append γ_fd vd :
      ((S k).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt) ++
        pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){ls} := by
    rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hγ_fd hreach_ρ
  have hidxT := hzeroG.idxTyping k c fd ht k' htgt
  have hreach' := teleIdxEqNoRec_reachable m hρ.atomsMap hρ.selfMem ls hidxT hγ_full
  have hps_k' : (fun q => ρ[Fin.append γ_fd vd]⟦(((S k').params q).rename (Fin.castLE (by omega))){ls}⟧) =
      stateParams S ρ ls vps k' := by
    funext q
    rw [Expr.instL_rename, Expr.denote_rename]
    congr 1; funext p
    have hp : Fin.castLE (by omega : ι.nparams ≤ ι.nparams + fd.val + pf.arity) p =
        (p.castAdd fd.val).castAdd pf.arity := by ext; rfl
    dsimp only [Function.comp_apply]
    rw [hp, Fin.append_left]
    exact Fin.append_left _ _ p
  have his_k' : (fun i : Fin ((S k').sig.nindices (S k').sort) => ρ[Fin.append γ_fd vd]⟦
      ((pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)){ls}⟧) =
      (fun i : Fin ((S k').sig.nindices (S k').sort) => m.atoms[Fin.append γ_fd vd]⟦
        (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧) := by
    funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
  rw [hps_k', his_k', ← Ctx.map_instL] at hreach'
  have hreach_m : Reachable (· = stateParams S ρ ls vps k')
      (Ctx.denote m.atoms ![] ((E₀.get (S k').head).block.indices (S k').sort){(S k').levels{ls}})
      (Fin.append (stateParams S ρ ls vps k')
        (fun i => m.atoms[Fin.append γ_fd vd]⟦(pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧)) := by
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
      (Δ₁ := (((E₀.get (S k').head).block.indices (S k').sort){(S k').levels{ls}}).map (.step .refl))
      (Δ₂ := ((E₀.get (S k').head).block.indices (S k').sort){(S k').levels{ls}})
      (γ₁ := stateParams S ρ ls vps k') (γ₂ := stateParams S ρ ls vps k')
      (fun j δ => ?_) _).mp hreach'
    rw [ctx_proj_map, Expr.denote_map (.step .refl) hρ.atomsMap]
  exact ih (rank k') hlt k' rfl _ _ hreach_m happ

private theorem auxTag_eq_of_state_eq {k₁ k₂ : Fin nStates} (hk : k₁ = k₂)
    {vis₁ : Slots.{u} ((S k₁).sig.nindices (S k₁).sort)}
    {vis₂ : Slots.{u} ((S k₂).sig.nindices (S k₂).sort)}
    (hvis : ∀ i : Fin ((S k₁).sig.nindices (S k₁).sort), vis₁ i = vis₂ (i.cast (by rw [hk])))
    (v : ZFSet.{u}) :
    auxTag S k₁ vis₁ v = auxTag S k₂ vis₂ v := by
  subst hk
  exact congrArg (fun x => auxTag S k₁ x v) (funext fun i => hvis i)

include hE₀ in
/-- Primary-sort case of `propInd_primary` in `BOf_subset_YCand`. -/
private theorem BOf_prim_case
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates)
    (rank : Fin nStates → Nat)
    (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t))
    (n : Nat) (k₀ : Fin nStates) (hrank_eq : rank k₀ = n)
    (hrank_prim : ∀ (s₁ : Fin (S k₀).sig.nsorts) (c : Fin ((S k₀).sig.nctors s₁)),
      let k := famIdx k₀ (.inl s₁)
      let hSk := hstate k₀ (.inl s₁)
      let c_k : Fin ((S k).sig.nctors (S k).sort) := c.cast hSk.nctors_eq.symm
      let hc := (hvalid k).ctors c_k
      (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
        hc.recTargetIdx r_k =
          famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget (r_k.cast (hSk.nrecFields_eq c_k)))) ∧
      (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates),
        (hc.ordChild fd his).target = .inr k' → rank k' < rank k₀))
    (ih : ∀ m' < n, ∀ (k₁ : Fin nStates), rank k₁ = m' →
      ∀ (vis : Slots.{u} ((S k₁).sig.nindices (S k₁).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k₁)
          (Ctx.denote m.atoms ![] ((E₀.get (S k₁).head).block.indices (S k₁).sort){(S k₁).levels{ls}})
          (Fin.append (stateParams S ρ ls vps k₁) vis) →
        v ∈ InstOf m S ρ ls vps k₁ vis →
        auxTag S k₁ vis v ∈ YCand m S hvalid ls vps X)
    (s₁ : Fin (S k₀).sig.nsorts) (c : Fin ((S k₀).sig.nctors s₁))
    (vfds : Slots.{u} ((S k₀).sig.ctors s₁ c).nfields)
    (vrecFds : Slots.{u} ((S k₀).sig.ctors s₁ c).nrecFields)
    (hctx_s : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k₀) vfds :
      ((E₀.get (S k₀).head).block.params ++ ((E₀.get (S k₀).head).block.ctors s₁ c).ordinaryTele){(S k₀).levels{ls}})
    (hrec_s : ∀ r, vrecFds r ∈ m.atoms[Fin.append (stateParams S ρ ls vps k₀) vfds]⟦(((E₀.get (S k₀).head).block.ctors s₁ c).recursive r).instantiatedType
        (E₀.get (S k₀).head).block (S k₀).head ((S k₀).levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧)
    (hih_s : ∀ (r : Fin ((S k₀).sig.ctors s₁ c).nrecFields)
      (vd : Slots.{u} (((S k₀).sig.ctors s₁ c).recursiveArity r)),
      m.atoms[![]] ⊨ Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds) vd :
        ((E₀.get (S k₀).head).block.params ++ ((E₀.get (S k₀).head).block.ctors s₁ c).ordinaryTele ++
          (((E₀.get (S k₀).head).block.ctors s₁ c).recursive r).tele){(S k₀).levels{ls}} →
      auxTag S (famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget r))
        (fun i => m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds) vd]⟦(((((E₀.get (S k₀).head).block.ctors s₁ c).recursive r).indices
            (i.cast ((hstate k₀ _).nindices_eq.trans ((S k₀).fam_nindices _)))).instSelf (S k₀).head){(S k₀).levels{ls}}⟧)
        (Aczel.apps (vrecFds r) vd) ∈ YCand m S hvalid ls vps X) :
    auxTag S (famIdx k₀ (.inl s₁))
      (fun i => m.atoms[Fin.append (stateParams S ρ ls vps k₀) vfds]⟦
        (((E₀.get (S k₀).head).block.ctors s₁ c).targetIndices
          (i.cast ((hstate k₀ (.inl s₁)).nindices_eq.trans ((S k₀).fam_nindices (.inl s₁))))){(S k₀).levels{ls}}⟧)
      (m.atoms (.ctor (S k₀).head s₁ c ((S k₀).levels{ls}) (stateParams S ρ ls vps k₀) vfds vrecFds)) ∈
      YCand m S hvalid ls vps X := by
  let k := famIdx k₀ (.inl s₁)
  let hSk := hstate k₀ (.inl s₁)
  let st₀ := S k₀
  let I₀ := (E₀.get st₀.head).block
  let ls₀ := st₀.levels{ls}
  let vps₀ := stateParams S ρ ls vps k₀
  let st := st₀.fam (.inl s₁)
  let c_k : Fin ((S k).sig.nctors (S k).sort) := c.cast hSk.nctors_eq.symm
  have hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c).nfields :=
    stateEqNoRec_nfields_symm hSk c
  have hnrf : ((S k).sig.ctors (S k).sort c_k).nrecFields = (st.sig.ctors st.sort c).nrecFields :=
    stateEqNoRec_nrecFields_symm hSk c
  let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields := fun f => vfds (f.cast hnf)
  let vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields := fun r => vrecFds (r.cast hnrf)
  obtain ⟨hsp_k, hctx_k, hrec_k, hti_k, hctor_k⟩ :=
    stateEqNoRec_ctor_transfer m hρ hvps hSk c vfds vrecFds hctx_s hrec_s
  have hvis : ∀ i : Fin ((S k).sig.nindices (S k).sort),
      m.atoms[Fin.append vps₀ vfds]⟦((I₀.ctors s₁ c).targetIndices
          (i.cast (hSk.nindices_eq.trans (st₀.fam_nindices (.inl s₁))))){ls₀}⟧ =
        m.atoms[Fin.append vps vfds_k]⟦(Classical.choose (((hvalid k).ctors c_k).targetNoHere i)){ls}⟧ := fun i =>
    (hti_k i).symm.trans (targetNoHere_denote_eq m S hvalid hρ hvps k c_k vfds_k hctx_k i).symm
  have hval : m.atoms (.ctor st₀.head s₁ c ls₀ vps₀ vfds vrecFds) =
      auxCtorVal S ls k c_k vfds_k vrecFds_k := by
    change m.atoms (.ctor st.head st.sort c (st.levels{ls}) (stateParamsOf ρ ls vps st) vfds vrecFds) = _
    rw [← hctor_k]
    exact ctor_eq_auxCtorVal m hE₀ (S k) hsp_k c_k vfds_k vrecFds_k hctx_k hrec_k
  refine mem_YCand_of_auxStepPred m hE₀ S hvalid hzero hvps ⟨c_k, vfds_k, vrecFds_k, ?_, ?_, hvis, hval⟩
  · refine BOf_ord_step m S hvalid hρ hvps k c_k vfds_k hsp_k hctx_k (fun fd ht k' htgt vd hreach happ => ?_)
    have hlt : rank k' < n := hrank_eq ▸ (hrank_prim s₁ c).2 fd ht k' htgt
    exact BOf_child_rank m S hvalid hzeroG hρ hvps rank n ih k c_k vfds_k hctx_k fd ht k' htgt hlt vd hreach happ
  · intro r_k
    let k' := ((hvalid k).ctors c_k).recTargetIdx r_k
    have hmatch_k : NestedRecTargetMatches S (S k) c_k r_k k' :=
      ((hvalid k).ctors c_k).recTargetMatch r_k
    have hidxEq : (S k').sig.nindices (S k').sort =
        (S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) :=
      hmatch_k.nindices_eq.trans ((S k).fam_nindices _)
    have hrm : vrecFds_k r_k ∈ m.atoms[Fin.append (stateParams S ρ ls vps k) vfds_k]⟦
        (((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).instantiatedType
          (E₀.get (S k).head).block (S k).head ((S k).levels{ls})
          (fun p => .var (p.castAdd _)) Subst.id⟧ := hrec_k r_k
    rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
      Realizes.denote.denotes_pi (reach := (· = Fin.append (stateParams S ρ ls vps k) vfds_k)) rfl (fun _ _ => rfl)] at hrm
    refine SemTele.mem_pi_of_proj_eq_reachable (ε₁ := m.atoms) (ε₂ := m.atoms)
      (Δ₁ := ((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).tele){(S k).levels{ls}})
      (Δ₂ := (recTele₀ S hvalid k c_k r_k){ls})
      (γ₁ := Fin.append (stateParams S ρ ls vps k) vfds_k) (γ₂ := Fin.append vps vfds_k)
      (recTele₀_proj_eq_of_real m S hvalid hρ hvps k c_k r_k vfds_k hctx_k)
      (fun δ hreach_k _ => ?_) hrm
    let r : Fin (st.sig.ctors st.sort c).nrecFields := r_k.cast hnrf
    have har : ((S k).sig.ctors (S k).sort c_k).recursiveArity r_k = (st.sig.ctors st.sort c).recursiveArity r :=
      stateEqNoRec_recArity_symm hSk c r_k
    let δ_st : Slots.{u} ((st.sig.ctors st.sort c).recursiveArity r) := fun j => δ (j.cast har.symm)
    obtain ⟨hreach_iff, hidx_tr⟩ := stateEqNoRec_recField_transfer m hρ hvps hSk c vfds r_k δ
    have hreach_st : Reachable (· = Fin.append vps₀ vfds)
        (Ctx.denote m.atoms ![] (((I₀.ctors s₁ c).recursive r).tele){ls₀})
        (Fin.append (Fin.append vps₀ vfds) δ_st) := hreach_iff.mp hreach_k
    have hsem_d : m.atoms[![]] ⊨ Fin.append (Fin.append vps₀ vfds) δ_st :
        (I₀.params ++ (I₀.ctors s₁ c).ordinaryTele ++ ((I₀.ctors s₁ c).recursive r).tele){ls₀} := by
      rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hctx_s hreach_st
    have hk'_eq : k' = famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget r) :=
      (hrank_prim s₁ c).1 r_k
    have hR_r := hih_s r δ_st hsem_d
    have happs_eq : Aczel.apps (vrecFds r) δ_st = Aczel.apps (vrecFds_k r_k) δ := by
      dsimp only [vrecFds_k, δ_st, r]
      exact apps_cast har (vrecFds (r_k.cast hnrf)) δ
    have htag_eq : auxTag S k'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧)
        (Aczel.apps (vrecFds_k r_k) δ) =
        auxTag S (famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget r))
          (fun i => m.atoms[Fin.append (Fin.append vps₀ vfds) δ_st]⟦
            ((((I₀.ctors s₁ c).recursive r).indices
              (i.cast ((hstate k₀ _).nindices_eq.trans ((S k₀).fam_nindices _)))).instSelf st₀.head){ls₀}⟧)
          (Aczel.apps (vrecFds r) δ_st) := by
      rw [happs_eq]
      refine auxTag_eq_of_state_eq S hk'_eq (fun i => ?_) _
      have h1 := (hidx_tr (i.cast hidxEq)).symm
      have h2 := (recIdxNoHere_denote_eq m S hvalid hρ hvps k c_k r_k vfds_k hctx_k δ hreach_k (i.cast hidxEq)).symm
      exact (h2.symm.trans h1.symm).trans
        (congrArg (fun j => m.atoms[Fin.append (Fin.append vps₀ vfds) δ_st]⟦
          ((((I₀.ctors s₁ c).recursive r).indices j).instSelf st₀.head){ls₀}⟧) (Fin.ext rfl))
    exact mem_auxFiber.mpr (htag_eq ▸ hR_r)

include hE₀ in
private theorem BOf_aux_case_rec_hlt
    {ls : Fin ι.nlevels → Level 0}
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates)
    (c_k : Fin ((S k).sig.nctors (S k).sort))
    (vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields)
    (vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields)
    (hctx_k : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds_k :
      ((E₀.get (S k).head).block.params ++ ((E₀.get (S k).head).block.ctors (S k).sort c_k).ordinaryTele){(S k).levels{ls}})
    (r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields)
    (δ : Slots.{u} (((S k).sig.ctors (S k).sort c_k).recursiveArity r_k))
    (hreach_k : Reachable (· = Fin.append (stateParams S ρ ls vps k) vfds_k)
      (Ctx.denote m.atoms ![] ((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).tele){(S k).levels{ls}})
      (Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ))
    (happ : Aczel.apps (vrecFds_k r_k) δ ∈
      m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦(E₀.get (S k).head).block.sortType (S k).head (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k)
          ((S k).levels{ls})
          (fun p => ((Expr.var (p.castAdd _)).wkN _))
          (fun i => (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices i).instSelf (S k).head){(S k).levels{ls}})⟧)
    (hidx_den_all : ∀ i : Fin ((S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k)),
      m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
        (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k i)){ls}⟧ =
      m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
        (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices i).instSelf (S k).head){(S k).levels{ls}}⟧) :
    let k' := ((hvalid k).ctors c_k).recTargetIdx r_k
    let hidxEq : (S k').sig.nindices (S k').sort =
        (S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) :=
      (((hvalid k).ctors c_k).recTargetMatch r_k).nindices_eq.trans ((S k).fam_nindices _)
    Reachable (· = stateParams S ρ ls vps k')
      (Ctx.denote m.atoms ![] ((E₀.get (S k').head).block.indices (S k').sort){(S k').levels{ls}})
      (Fin.append (stateParams S ρ ls vps k')
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧)) ∧
    Aczel.apps (vrecFds_k r_k) δ ∈ InstOf m S ρ ls vps k'
      (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
        (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧) := by
  let k' := ((hvalid k).ctors c_k).recTargetIdx r_k
  have hmatch_k : NestedRecTargetMatches S (S k) c_k r_k k' :=
    ((hvalid k).ctors c_k).recTargetMatch r_k
  have hidxEq : (S k').sig.nindices (S k').sort =
      (S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) :=
    hmatch_k.nindices_eq.trans ((S k).fam_nindices _)
  have hreach' := recField_indices_reachable m hE₀ S hρ hvps (S k) c_k vfds_k hctx_k r_k δ hreach_k k' hmatch_k hidxEq
  have hvis_eq : (fun i : Fin ((S k').sig.nindices (S k').sort) =>
      m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
        (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices (i.cast hidxEq)).instSelf (S k).head){(S k).levels{ls}}⟧) =
      (fun i : Fin ((S k').sig.nindices (S k').sort) =>
        m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧) :=
    funext fun i => (hidx_den_all (i.cast hidxEq)).symm
  rw [hvis_eq] at hreach'
  refine ⟨hreach', ?_⟩
  have hrec_mem : ∀ (t : (S k).sig.SortIdx) (hrt : ((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k = t),
      Aczel.apps (vrecFds_k r_k) δ ∈ m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
        (E₀.get (S k).head).block.sortType (S k).head t ((S k).levels{ls})
          (fun p => ((Expr.var (p.castAdd _)).wkN _))
          (fun i => (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
            (i.cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}})⟧ →
      Aczel.apps (vrecFds_k r_k) δ ∈ InstOf m S ρ ls vps k'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧) := by
    intro t hrt hm_t
    cases t with
    | inl s₂ =>
      have hmatch' : StateEqNoRec E₀ I (S k') ⟨(S k).sig, (S k).head, s₂, (S k).levels, (S k).params⟩ := by
        simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch_k
      rw [InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧)
        (fun i => m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
          (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
            (i.cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}}⟧)
        (fun i => hidx_den_all (i.cast hidxEq))]
      have hsort_val : m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
          (E₀.get (S k).head).block.sortType (S k).head (.inl s₂) ((S k).levels{ls})
            (fun p => ((Expr.var (p.castAdd _)).wkN _))
            (fun i => (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
              (i.cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}})⟧ =
          m.atoms (.ind (S k).head s₂ ((S k).levels{ls}) (stateParams S ρ ls vps k)
            (fun i => m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
              (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
                (i.cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}}⟧)) := by
        simp only [Inductive.sortType, Expr.denote]
        congr 2; funext p; rw [denote_wkN_append]; simp [Expr.denote]
      rw [hsort_val] at hm_t
      exact hm_t
    | inr a₂ =>
      let aux₂ := (E₀.get (S k).head).block.auxSorts a₂
      have hmatch' : StateEqNoRec E₀ I (S k') ⟨aux₂.containerSig, aux₂.head, aux₂.sort,
          (E₀.get (S k).head).block.auxLevels a₂ (S k).levels,
          fun q => (((aux₂.params q).instSelf (S k).head).map (.step .refl)){(S k).levels}.subst (S k).params⟩ := by
        simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch_k
      rw [InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧)
        (fun i => m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
          (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
            ((i.cast aux₂.nindices_eq).cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}}⟧)
        (fun i => hidx_den_all (i.cast hidxEq))]
      have hps_a₂ : stateParamsOf ρ ls vps
          (⟨aux₂.containerSig, aux₂.head, aux₂.sort,
            (E₀.get (S k).head).block.auxLevels a₂ (S k).levels,
            fun q => (((aux₂.params q).instSelf (S k).head).map (.step .refl)){(S k).levels}.subst (S k).params⟩ :
            NestedState E₀ I) =
          fun q => m.atoms[stateParams S ρ ls vps k]⟦((aux₂.params q).instSelf (S k).head){(S k).levels{ls}}⟧ := by
        funext q; dsimp only [stateParamsOf]
        rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
          Expr.denote_map (.step .refl) hρ.atomsMap]
        rfl
      have hls_a₂ : ((E₀.get (S k).head).block.auxLevels a₂ (S k).levels){ls} =
          (E₀.get (S k).head).block.auxLevels a₂ ((S k).levels{ls}) := by
        funext j; exact Level.inst_inst (S k).levels ls (aux₂.levels j)
      have hsort_val : m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
          (E₀.get (S k).head).block.sortType (S k).head (.inr a₂) ((S k).levels{ls})
            (fun p => ((Expr.var (p.castAdd _)).wkN _))
            (fun i => (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
              (i.cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}})⟧ =
          m.atoms (.ind aux₂.head aux₂.sort ((E₀.get (S k).head).block.auxLevels a₂ ((S k).levels{ls}))
            (fun q => m.atoms[stateParams S ρ ls vps k]⟦((aux₂.params q).instSelf (S k).head){(S k).levels{ls}}⟧)
            (fun i => m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
              (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices
                ((i.cast aux₂.nindices_eq).cast (congrArg (S k).sig.allNindices hrt.symm))).instSelf (S k).head){(S k).levels{ls}}⟧)) := by
        simp only [Inductive.sortType, Inductive.auxParams, Expr.denote]
        congr 2
        · funext q; rw [Expr.denote_subst]
          congr 1; funext p; rw [denote_wkN_append]; simp [Expr.denote]
      rw [hps_a₂, hls_a₂]; rw [hsort_val] at hm_t; exact hm_t
  exact hrec_mem (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) rfl happ

include hE₀ in
private theorem BOf_aux_case_rec
    {ls : Fin ι.nlevels → Level 0}
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates)
    (rank : Fin nStates → Nat)
    (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t))
    (n : Nat) (k₀ : Fin nStates) (hrank_eq : rank k₀ = n)
    (hrank_aux : ∀ (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁)),
      let k := famIdx k₀ (.inr a₁)
      let hSk := hstate k₀ (.inr a₁)
      let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
      let c' := c₁.cast aux₁.nctors_eq.symm
      let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
      let hc := (hvalid k).ctors c_k
      (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates)
         (htgt : (hc.ordChild fd his).target = .inr k'),
         NestedOrdEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ hSk (hc.ordChild fd his) k' htgt ∨
         rank k' < rank k₀) ∧
      (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
         NestedRecEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ (r_k.cast (hSk.nrecFields_eq c_k))
             (hc.recTargetIdx r_k) ∨
         rank (hc.recTargetIdx r_k) < rank k₀))
    (ih : ∀ m' < n, ∀ (k₁ : Fin nStates), rank k₁ = m' →
      ∀ (vis : Slots.{u} ((S k₁).sig.nindices (S k₁).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k₁)
          (Ctx.denote m.atoms ![] ((E₀.get (S k₁).head).block.indices (S k₁).sort){(S k₁).levels{ls}})
          (Fin.append (stateParams S ρ ls vps k₁) vis) →
        v ∈ InstOf m S ρ ls vps k₁ vis →
        auxTag S k₁ vis v ∈ YCand m S hvalid ls vps X)
    (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁))
    (vfds₀ : Slots.{u} ((S k₀).sig.auxCtors a₁ c₁).ctorNfields)
    (vrecFds₀ : Slots.{u} ((S k₀).sig.auxCtors a₁ c₁).ctorNrecFields)
    (hih_a : ∀ (f : Fin ((S k₀).sig.auxCtors a₁ c₁).nIhs)
      (vd : Slots.{u} (((S k₀).sig.auxCtors a₁ c₁).ihArity f)),
      Reachable (· = Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀)
        (Ctx.denote m.atoms ![] (((((E₀.get (S k₀).head).block.auxSorts a₁).ctors c₁).ihTele f).instSelf (S k₀).head){(S k₀).levels{ls}})
        (Fin.append (Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀) vd) →
      auxTag S (famIdx k₀ (((S k₀).sig.auxCtors a₁ c₁).ihTarget f))
        (fun i => m.atoms[Fin.append (Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀) vd]⟦
          (((((E₀.get (S k₀).head).block.auxSorts a₁).ctors c₁).ihIndices f
            (i.cast ((hstate k₀ _).nindices_eq.trans ((S k₀).fam_nindices _)))).instSelf (S k₀).head){(S k₀).levels{ls}}⟧)
        (Aczel.apps (Fin.append vfds₀ vrecFds₀ (((S k₀).sig.auxCtors a₁ c₁).ihFieldPos f)) vd) ∈
        YCand m S hvalid ls vps X)
    (hctx_k :
      let k := famIdx k₀ (.inr a₁)
      let hSk := hstate k₀ (.inr a₁)
      let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
      let c' := c₁.cast aux₁.nctors_eq.symm
      let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
      let st := (S k₀).fam (.inr a₁)
      let hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c').nfields :=
        stateEqNoRec_nfields_symm hSk c'
      let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields :=
        fun f => vfds₀ ((f.cast hnf).cast (aux₁.ctorArity_eq c₁).1)
      m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps k) vfds_k :
        ((E₀.get (S k).head).block.params ++
          ((E₀.get (S k).head).block.ctors (S k).sort c_k).ordinaryTele){(S k).levels{ls}})
    (hrec_k :
      let k := famIdx k₀ (.inr a₁)
      let hSk := hstate k₀ (.inr a₁)
      let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
      let c' := c₁.cast aux₁.nctors_eq.symm
      let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
      let st := (S k₀).fam (.inr a₁)
      let hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c').nfields :=
        stateEqNoRec_nfields_symm hSk c'
      let hnrf : ((S k).sig.ctors (S k).sort c_k).nrecFields = (st.sig.ctors st.sort c').nrecFields :=
        stateEqNoRec_nrecFields_symm hSk c'
      let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields :=
        fun f => vfds₀ ((f.cast hnf).cast (aux₁.ctorArity_eq c₁).1)
      let vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields :=
        fun r => vrecFds₀ ((r.cast hnrf).cast (aux₁.ctorArity_eq c₁).2)
      ∀ r, vrecFds_k r ∈ m.atoms[Fin.append (stateParams S ρ ls vps k) vfds_k]⟦
        (((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r).instantiatedType
          (E₀.get (S k).head).block (S k).head ((S k).levels{ls})
          (fun p => .var (p.castAdd _)) Subst.id⟧)
    (hγ_F : ρ[![]] ⊨ Fin.append (Fin.append vps vfds₀) vrecFds₀ : ((S k₀).auxFieldCtx a₁ c₁){ls}) :
    let k := famIdx k₀ (.inr a₁)
    let hSk := hstate k₀ (.inr a₁)
    let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
    let c' := c₁.cast aux₁.nctors_eq.symm
    let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
    let st := (S k₀).fam (.inr a₁)
    let hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c').nfields :=
      stateEqNoRec_nfields_symm hSk c'
    let hnrf : ((S k).sig.ctors (S k).sort c_k).nrecFields = (st.sig.ctors st.sort c').nrecFields :=
      stateEqNoRec_nrecFields_symm hSk c'
    let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields :=
      fun f => vfds₀ ((f.cast hnf).cast (aux₁.ctorArity_eq c₁).1)
    let vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields :=
      fun r => vrecFds₀ ((r.cast hnrf).cast (aux₁.ctorArity_eq c₁).2)
    ∀ (r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields),
      let k' := ((hvalid k).ctors c_k).recTargetIdx r_k
      have hidxEq : (S k').sig.nindices (S k').sort =
          (S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) :=
        (((hvalid k).ctors c_k).recTargetMatch r_k).nindices_eq.trans ((S k).fam_nindices _)
      vrecFds_k r_k ∈ SemTele.pi
        (fun δ => auxFiber S (YCand m S hvalid ls vps X) k'
          (fun i => m.atoms[δ]⟦(Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧))
        (Ctx.denote m.atoms ![] (recTele₀ S hvalid k c_k r_k){ls})
        (Fin.append vps vfds_k) := by
  let k := famIdx k₀ (.inr a₁)
  let hSk := hstate k₀ (.inr a₁)
  let st₀ := S k₀
  let I₀ := (E₀.get st₀.head).block
  let ls₀ := st₀.levels{ls}
  let vps₀ := stateParams S ρ ls vps k₀
  let aux₁ := I₀.auxSorts a₁
  let c' := c₁.cast aux₁.nctors_eq.symm
  let st := st₀.fam (.inr a₁)
  let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
  have hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c').nfields :=
    stateEqNoRec_nfields_symm hSk c'
  have hnrf : ((S k).sig.ctors (S k).sort c_k).nrecFields = (st.sig.ctors st.sort c').nrecFields :=
    stateEqNoRec_nrecFields_symm hSk c'
  let vfds : Slots.{u} (st.sig.ctors st.sort c').nfields :=
    fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1)
  let vrecFds : Slots.{u} (st.sig.ctors st.sort c').nrecFields :=
    fun r => vrecFds₀ (r.cast (aux₁.ctorArity_eq c₁).2)
  let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields := fun f => vfds (f.cast hnf)
  let vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields := fun r => vrecFds (r.cast hnrf)
  let γ_F : Slots.{u} (ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
    Fin.append (Fin.append vps vfds₀) vrecFds₀
  dsimp only
  intro r_k
  let k' := ((hvalid k).ctors c_k).recTargetIdx r_k
  have hmatch_k : NestedRecTargetMatches S (S k) c_k r_k k' :=
    ((hvalid k).ctors c_k).recTargetMatch r_k
  have hidxEq : (S k').sig.nindices (S k').sort =
      (S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k) :=
    hmatch_k.nindices_eq.trans ((S k).fam_nindices _)
  have hrm : vrecFds_k r_k ∈ m.atoms[Fin.append (stateParams S ρ ls vps k) vfds_k]⟦
      (((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).instantiatedType
        (E₀.get (S k).head).block (S k).head ((S k).levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧ := hrec_k r_k
  rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
    Realizes.denote.denotes_pi (reach := (· = Fin.append (stateParams S ρ ls vps k) vfds_k)) rfl (fun _ _ => rfl)] at hrm
  refine SemTele.mem_pi_of_proj_eq_reachable (ε₁ := m.atoms) (ε₂ := m.atoms)
    (Δ₁ := ((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).tele){(S k).levels{ls}})
    (Δ₂ := (recTele₀ S hvalid k c_k r_k){ls})
    (γ₁ := Fin.append (stateParams S ρ ls vps k) vfds_k) (γ₂ := Fin.append vps vfds_k)
    (recTele₀_proj_eq_of_real m S hvalid hρ hvps k c_k r_k vfds_k hctx_k)
    (fun δ hreach_k happ => ?_) hrm
  have hidx_den_all : ∀ i : Fin ((S k).sig.allNindices (((S k).sig.ctors (S k).sort c_k).recursiveTarget r_k)),
      m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
        (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k i)){ls}⟧ =
      m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps k) vfds_k) δ]⟦
        (((((E₀.get (S k).head).block.ctors (S k).sort c_k).recursive r_k).indices i).instSelf (S k).head){(S k).levels{ls}}⟧ :=
    fun i => recIdxNoHere_denote_eq m S hvalid hρ hvps k c_k r_k vfds_k hctx_k δ hreach_k i
  let r : Fin (st.sig.ctors st.sort c').nrecFields := r_k.cast hnrf
  rcases (hrank_aux a₁ c₁).2 r_k with hbacked | hlt
  · -- Backed by `(M8)` slot `f` of `st₀` at `(a₁, c₁)`
    obtain ⟨f, hpos_eq, hk'_eq, harity₀, htele_eq, hidxEqR, hidxEqI, hidx_eq⟩ := hbacked
    have harity : (st.sig.ctors st.sort c').recursiveArity r = (st₀.sig.auxCtors a₁ c₁).ihArity f := harity₀
    have har : ((S k).sig.ctors (S k).sort c_k).recursiveArity r_k = (st.sig.ctors st.sort c').recursiveArity r :=
      stateEqNoRec_recArity_symm hSk c' r_k
    let δ_st : Slots.{u} ((st.sig.ctors st.sort c').recursiveArity r) := fun j => δ (j.cast har.symm)
    obtain ⟨hreach_iff, hidx_tr⟩ := stateEqNoRec_recField_transfer m hρ hvps hSk c' vfds r_k δ
    have hreach_st : Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vfds)
        (Ctx.denote m.atoms ![] ((((E₀.get st.head).block.ctors st.sort c').recursive r).tele){st.levels{ls}})
        (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) δ_st) := hreach_iff.mp hreach_k
    have hbase : ι.nparams + (st.sig.ctors st.sort c').nfields ≤
        ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields :=
      Nat.le_trans (Nat.add_le_add_left (aux₁.ctorArity_eq c₁).1.le ι.nparams) (Nat.le_add_right _ _)
    have hagree : ∀ x : Fin (ι.nparams + (st.sig.ctors st.sort c').nfields),
        γ_F (Fin.castLE hbase x) = Fin.append vps vfds x := by
      intro x; cases x using Fin.addCases with
      | left p =>
        have hx : Fin.castLE hbase (p.castAdd _) = (p.castAdd _).castAdd _ := by ext; rfl
        rw [hx]; simp [γ_F]
      | right f' =>
        have hx : Fin.castLE hbase (Fin.natAdd ι.nparams f') =
            (Fin.natAdd ι.nparams (f'.cast (aux₁.ctorArity_eq c₁).1)).castAdd _ := by ext; rfl
        dsimp only [γ_F]
        rw [hx, Fin.append_left, Fin.append_right, Fin.append_right]
    have hreach_r_ρ : Reachable (· = Fin.append vps vfds)
        (Ctx.denote ρ ![] (st.substTele₂ (((E₀.get st.head).block.ctors st.sort c').recursive r).tele){ls})
        (Fin.append (Fin.append vps vfds) δ_st) :=
      (substTele₂_reachable_iff m hρ st _ vfds δ_st).mpr hreach_st
    have hlen_r : ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields +
          (st.sig.ctors st.sort c').recursiveArity r =
        ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields +
          ((st₀.sig.auxCtors a₁ c₁).ihArity f) := congrArg (_ + ·) harity
    have hreach_r : Reachable (· = γ_F)
        (Ctx.denote ρ ![] ((Ctx.renameN (Fin.castLE hbase)
          (st.substTele₂ (((E₀.get st.head).block.ctors st.sort c').recursive r).tele)).castEnd hlen_r){ls})
        (Fin.append γ_F (fun j => δ_st (j.cast harity.symm))) := by
      rw [ctx_castEnd_instL, reachable_castEnd_iff harity]
      have hren := (reachable_renameN_castLE_iff (ε := ρ) hbase
        ((st.substTele₂ (((E₀.get st.head).block.ctors st.sort c').recursive r).tele){ls}) γ_F δ_st).mpr
        (by rwa [show (fun v => γ_F (Fin.castLE hbase v)) = Fin.append vps vfds from funext hagree])
      rw [ctx_renameN_instL]
      simpa using hren
    have hreach_ih_ρ : Reachable (· = γ_F)
        (Ctx.denote ρ ![] (st₀.substTele₃ (((aux₁.ctors c₁).ihTele f).instSelf st₀.head)){ls})
        (Fin.append γ_F (fun j => δ_st (j.cast harity.symm))) :=
      (teleEqNoRec_reachable_iff m hρ.atomsMap hρ.selfMem ls hγ_F htele_eq _).mp hreach_r
    have hreach_ih : Reachable (· = Fin.append (Fin.append vps₀ vfds₀) vrecFds₀)
        (Ctx.denote m.atoms ![] ((((aux₁.ctors c₁).ihTele f).instSelf st₀.head){ls₀}))
        (Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => δ_st (j.cast harity.symm))) :=
      (substTele₃_reachable_iff m hρ st₀ (((aux₁.ctors c₁).ihTele f).instSelf st₀.head)
        vfds₀ vrecFds₀ (fun j => δ_st (j.cast harity.symm))).mp hreach_ih_ρ
    have hR_ih := hih_a f (fun j => δ_st (j.cast harity.symm)) hreach_ih
    have hfield_eq : Fin.append vfds₀ vrecFds₀ ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f) = vrecFds r := by
      have hpos' : (st₀.sig.auxCtors a₁ c₁).ihFieldPos f =
          Fin.natAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields (r.cast (aux₁.ctorArity_eq c₁).2) := by
        ext; exact hpos_eq
      rw [hpos', Fin.append_right]
    have happs_eq : Aczel.apps (vrecFds r) δ_st = Aczel.apps (vrecFds_k r_k) δ := by
      dsimp only [vrecFds_k, δ_st, r]
      exact apps_cast har (vrecFds (r_k.cast hnrf)) δ
    rw [hfield_eq, apps_cast harity, happs_eq] at hR_ih
    have hγ_r : ρ[![]] ⊨ Fin.append γ_F (fun j => δ_st (j.cast harity.symm)) :
        (st₀.auxFieldCtx a₁ c₁ ++
          (Ctx.renameN (Fin.castLE hbase)
            (st.substTele₂ (((E₀.get st.head).block.ctors st.sort c').recursive r).tele)).castEnd hlen_r){ls} := by
      rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hγ_F hreach_r
    have htag_eq : auxTag S k'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
          (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧)
        (Aczel.apps (vrecFds_k r_k) δ) =
        auxTag S (famIdx k₀ ((st₀.sig.auxCtors a₁ c₁).ihTarget f))
          (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => δ_st (j.cast harity.symm))]⟦
            (((aux₁.ctors c₁).ihIndices f
              (i.cast ((hstate k₀ _).nindices_eq.trans (st₀.fam_nindices _)))).instSelf st₀.head){ls₀}⟧)
          (Aczel.apps (vrecFds_k r_k) δ) := by
      refine auxTag_eq_of_state_eq S hk'_eq (fun i => ?_) _
      have heq_i := teleIdxEqNoRec_denote_eq m hρ.atomsMap hρ.selfMem ls hidx_eq hγ_r i
      have hlhs : ρ[Fin.append γ_F (fun j => δ_st (j.cast harity.symm))]⟦
          ((st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c').recursive r).indices
            (i.cast hidxEqR)).instSelf st.head)).rename (wkInsertCastRen hbase harity)){ls}⟧ =
          m.atoms[Fin.append (Fin.append vps vfds_k) δ]⟦
            (Classical.choose (((hvalid k).ctors c_k).recIdxNoHere r_k (i.cast hidxEq))){ls}⟧ := by
        rw [Expr.instL_rename, denote_wkInsertCastRen hbase harity]
        have hsub : Fin.append (fun v : Var (ι.nparams + (st.sig.ctors st.sort c').nfields) => γ_F (Fin.castLE hbase v))
            (fun x : Fin ((st.sig.ctors st.sort c').recursiveArity r) => δ_st ((x.cast harity).cast harity.symm)) =
            Fin.append (Fin.append vps vfds) δ_st := by
          congr 1; funext v; exact hagree v
        rw [hsub, denote_substParams₂_of m hρ st _ vfds δ_st]
        have h1 := (hidx_tr (i.cast hidxEq)).symm
        exact (congrArg (fun j => m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vfds) δ_st]⟦
          (((((E₀.get st.head).block.ctors st.sort c').recursive r).indices j).instSelf st.head){st.levels{ls}}⟧)
          (Fin.ext rfl)).trans (h1.trans (hidx_den_all (i.cast hidxEq)).symm)
      have hrhs : ρ[Fin.append γ_F (fun j => δ_st (j.cast harity.symm))]⟦
          (st₀.substParams₃ (((aux₁.ctors c₁).ihIndices f (i.cast hidxEqI)).instSelf st₀.head)){ls}⟧ =
          m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => δ_st (j.cast harity.symm))]⟦
            (((aux₁.ctors c₁).ihIndices f (i.cast hidxEqI)).instSelf st₀.head){ls₀}⟧ :=
        denote_substParams₃_of m hρ st₀ (((aux₁.ctors c₁).ihIndices f (i.cast hidxEqI)).instSelf st₀.head)
          vfds₀ vrecFds₀ (fun j => δ_st (j.cast harity.symm))
      exact (hlhs.symm.trans (heq_i.trans hrhs)).trans
        (congrArg (fun j => m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => δ_st (j.cast harity.symm))]⟦
          (((aux₁.ctors c₁).ihIndices f j).instSelf st₀.head){ls₀}⟧) (Fin.ext rfl))
    exact mem_auxFiber.mpr (htag_eq.symm ▸ hR_ih)
  · -- Rank strictly decreases
    obtain ⟨hreach', happ_inst⟩ := BOf_aux_case_rec_hlt m hE₀ S hvalid hρ hvps k c_k vfds_k vrecFds_k
      hctx_k r_k δ hreach_k happ hidx_den_all
    exact mem_auxFiber.mpr (ih (rank k') (hrank_eq ▸ hlt) k' rfl _ _ hreach' happ_inst)

include hE₀ in
/-- Auxiliary-sort case of `propInd_primary` in `BOf_subset_YCand`. -/
private theorem BOf_aux_case
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates)
    (rank : Fin nStates → Nat)
    (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t))
    (n : Nat) (k₀ : Fin nStates) (hrank_eq : rank k₀ = n)
    (hrank_aux : ∀ (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁)),
      let k := famIdx k₀ (.inr a₁)
      let hSk := hstate k₀ (.inr a₁)
      let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
      let c' := c₁.cast aux₁.nctors_eq.symm
      let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
      let hc := (hvalid k).ctors c_k
      (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates)
         (htgt : (hc.ordChild fd his).target = .inr k'),
         NestedOrdEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ hSk (hc.ordChild fd his) k' htgt ∨
         rank k' < rank k₀) ∧
      (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
         NestedRecEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ (r_k.cast (hSk.nrecFields_eq c_k))
             (hc.recTargetIdx r_k) ∨
         rank (hc.recTargetIdx r_k) < rank k₀))
    (ih : ∀ m' < n, ∀ (k₁ : Fin nStates), rank k₁ = m' →
      ∀ (vis : Slots.{u} ((S k₁).sig.nindices (S k₁).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k₁)
          (Ctx.denote m.atoms ![] ((E₀.get (S k₁).head).block.indices (S k₁).sort){(S k₁).levels{ls}})
          (Fin.append (stateParams S ρ ls vps k₁) vis) →
        v ∈ InstOf m S ρ ls vps k₁ vis →
        auxTag S k₁ vis v ∈ YCand m S hvalid ls vps X)
    (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁))
    (vfds₀ : Slots.{u} ((S k₀).sig.auxCtors a₁ c₁).ctorNfields)
    (vrecFds₀ : Slots.{u} ((S k₀).sig.auxCtors a₁ c₁).ctorNrecFields)
    (hctx_a :
      let I₀ := (E₀.get (S k₀).head).block
      let aux₁ := I₀.auxSorts a₁
      let I_a := (E₀.get aux₁.head).block
      let c' := c₁.cast aux₁.nctors_eq.symm
      let ls_a := I₀.auxLevels a₁ ((S k₀).levels{ls})
      let vps_a : Slots.{u} aux₁.containerSig.nparams :=
        fun q => m.atoms[stateParams S ρ ls vps k₀]⟦((aux₁.params q).instSelf (S k₀).head){(S k₀).levels{ls}}⟧
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1)) :
        (I_a.params ++ (I_a.ctors aux₁.sort c').ordinaryTele){ls_a})
    (hrec_a :
      let I₀ := (E₀.get (S k₀).head).block
      let aux₁ := I₀.auxSorts a₁
      let I_a := (E₀.get aux₁.head).block
      let c' := c₁.cast aux₁.nctors_eq.symm
      let ls_a := I₀.auxLevels a₁ ((S k₀).levels{ls})
      let vps_a : Slots.{u} aux₁.containerSig.nparams :=
        fun q => m.atoms[stateParams S ρ ls vps k₀]⟦((aux₁.params q).instSelf (S k₀).head){(S k₀).levels{ls}}⟧
      ∀ r, vrecFds₀ (r.cast (aux₁.ctorArity_eq c₁).2) ∈
        m.atoms[Fin.append vps_a (fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1))]⟦
          ((I_a.ctors aux₁.sort c').recursive r).instantiatedType I_a aux₁.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧)
    (hih_a : ∀ (f : Fin ((S k₀).sig.auxCtors a₁ c₁).nIhs)
      (vd : Slots.{u} (((S k₀).sig.auxCtors a₁ c₁).ihArity f)),
      Reachable (· = Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀)
        (Ctx.denote m.atoms ![] (((((E₀.get (S k₀).head).block.auxSorts a₁).ctors c₁).ihTele f).instSelf (S k₀).head){(S k₀).levels{ls}})
        (Fin.append (Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀) vd) →
      auxTag S (famIdx k₀ (((S k₀).sig.auxCtors a₁ c₁).ihTarget f))
        (fun i => m.atoms[Fin.append (Fin.append (Fin.append (stateParams S ρ ls vps k₀) vfds₀) vrecFds₀) vd]⟦
          (((((E₀.get (S k₀).head).block.auxSorts a₁).ctors c₁).ihIndices f
            (i.cast ((hstate k₀ _).nindices_eq.trans ((S k₀).fam_nindices _)))).instSelf (S k₀).head){(S k₀).levels{ls}}⟧)
        (Aczel.apps (Fin.append vfds₀ vrecFds₀ (((S k₀).sig.auxCtors a₁ c₁).ihFieldPos f)) vd) ∈
        YCand m S hvalid ls vps X) :
    let I₀ := (E₀.get (S k₀).head).block
    let aux₁ := I₀.auxSorts a₁
    let I_a := (E₀.get aux₁.head).block
    let c' := c₁.cast aux₁.nctors_eq.symm
    let ls_a := I₀.auxLevels a₁ ((S k₀).levels{ls})
    let vps_a : Slots.{u} aux₁.containerSig.nparams :=
      fun q => m.atoms[stateParams S ρ ls vps k₀]⟦((aux₁.params q).instSelf (S k₀).head){(S k₀).levels{ls}}⟧
    auxTag S (famIdx k₀ (.inr a₁))
      (fun i => m.atoms[Fin.append vps_a (fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1))]⟦
        ((I_a.ctors aux₁.sort c').targetIndices
          ((i.cast ((hstate k₀ (.inr a₁)).nindices_eq.trans ((S k₀).fam_nindices (.inr a₁)))).cast aux₁.nindices_eq.symm)){ls_a}⟧)
      (m.atoms (.ctor aux₁.head aux₁.sort c' ls_a vps_a
        (fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1))
        (fun r => vrecFds₀ (r.cast (aux₁.ctorArity_eq c₁).2)))) ∈
      YCand m S hvalid ls vps X := by
  let k := famIdx k₀ (.inr a₁)
  let hSk := hstate k₀ (.inr a₁)
  let st₀ := S k₀
  let I₀ := (E₀.get st₀.head).block
  let ls₀ := st₀.levels{ls}
  let vps₀ := stateParams S ρ ls vps k₀
  let aux₁ := I₀.auxSorts a₁
  let I_a := (E₀.get aux₁.head).block
  let c' := c₁.cast aux₁.nctors_eq.symm
  let ls_a := I₀.auxLevels a₁ ls₀
  let vps_a : Slots.{u} aux₁.containerSig.nparams :=
    fun q => m.atoms[vps₀]⟦((aux₁.params q).instSelf st₀.head){ls₀}⟧
  let st := st₀.fam (.inr a₁)
  let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
  have hnf : ((S k).sig.ctors (S k).sort c_k).nfields = (st.sig.ctors st.sort c').nfields :=
    stateEqNoRec_nfields_symm hSk c'
  have hnrf : ((S k).sig.ctors (S k).sort c_k).nrecFields = (st.sig.ctors st.sort c').nrecFields :=
    stateEqNoRec_nrecFields_symm hSk c'
  let vfds : Slots.{u} (st.sig.ctors st.sort c').nfields :=
    fun f => vfds₀ (f.cast (aux₁.ctorArity_eq c₁).1)
  let vrecFds : Slots.{u} (st.sig.ctors st.sort c').nrecFields :=
    fun r => vrecFds₀ (r.cast (aux₁.ctorArity_eq c₁).2)
  let vfds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nfields := fun f => vfds (f.cast hnf)
  let vrecFds_k : Slots.{u} ((S k).sig.ctors (S k).sort c_k).nrecFields := fun r => vrecFds (r.cast hnrf)
  have hls_a : st.levels{ls} = ls_a := by
    funext j; exact Level.inst_inst st₀.levels ls (aux₁.levels j)
  have hps_a : stateParamsOf ρ ls vps st = vps_a := by
    funext q; dsimp only [stateParamsOf, st, NestedState.fam, vps_a]
    rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hρ.atomsMap]
    rfl
  have hsp_st : m.atoms[![]] ⊨ stateParamsOf ρ ls vps st : (E₀.get st.head).block.params{st.levels{ls}} := by
    dsimp only at hctx_a
    rw [hps_a, hls_a]
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx_a
    exact hctx_a.1
  have hctx_st : m.atoms[![]] ⊨ Fin.append (stateParamsOf ρ ls vps st) vfds :
      ((E₀.get st.head).block.params ++ ((E₀.get st.head).block.ctors st.sort c').ordinaryTele){st.levels{ls}} := by
    dsimp only at hctx_a
    rw [hps_a, hls_a]; exact hctx_a
  have hrec_st : ∀ r, vrecFds r ∈ m.atoms[Fin.append (stateParamsOf ρ ls vps st) vfds]⟦(((E₀.get st.head).block.ctors st.sort c').recursive r).instantiatedType
        (E₀.get st.head).block st.head (st.levels{ls})
        (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r; dsimp only at hrec_a; rw [hps_a, hls_a]; exact hrec_a r
  obtain ⟨hsp_k, hctx_k, hrec_k, hti_k, hctor_k⟩ :=
    stateEqNoRec_ctor_transfer m hρ hvps hSk c' vfds vrecFds hctx_st hrec_st
  let γ_F : Slots.{u} (ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
    Fin.append (Fin.append vps vfds₀) vrecFds₀
  have hγ_F : ρ[![]] ⊨ γ_F : (st₀.auxFieldCtx a₁ c₁){ls} := by
    refine auxFieldCtx_sem_of m hρ hvps st₀ a₁ c₁ vfds₀ vrecFds₀ ?_
    have hgen_ft : ∀ (k₁ k₂ : Nat) (hk₁ : (aux₁.containerSig.ctors aux₁.sort c').nfields = k₁)
        (hk₂ : (aux₁.containerSig.ctors aux₁.sort c').nrecFields = k₂)
        (vf : Slots.{u} k₁) (vr : Slots.{u} k₂),
        m.atoms[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hk₁)) :
          (I_a.params ++ (I_a.ctors aux₁.sort c').ordinaryTele){ls_a} →
        (∀ r, vr (r.cast hk₂) ∈ m.atoms[Fin.append vps_a (fun f => vf (f.cast hk₁))]⟦
          ((I_a.ctors aux₁.sort c').recursive r).instantiatedType I_a aux₁.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
        Reachable (· = vps₀)
          (Ctx.denote m.atoms ![] (Tele.castEnd (b' := st₀.sig.nparams + k₁ + k₂) (by rw [hk₁, hk₂])
            ((I_a.ctors aux₁.sort c').fieldTele I_a aux₁.head ls_a (I₀.auxParams st₀.head a₁ ls₀ .var))))
          (Fin.append (Fin.append vps₀ vf) vr) := by
      rintro _ _ rfl rfl vf vr h1 h2
      rw [Tele.castEnd_rfl]
      have hvps_a : m.atoms[![]] ⊨ vps_a : I_a.params{ls_a} := by
        rw [← hps_a, ← hls_a]; exact hsp_st
      have hpsa : ∀ q, m.atoms[vps₀]⟦I₀.auxParams st₀.head a₁ ls₀ .var q⟧ = vps_a q := fun q => by
        rw [Inductive.auxParams, Expr.denote_subst]
        rfl
      exact (reachable_fieldTele_iff (η := aux₁.head) (ls := ls_a) hvps_a hpsa).mpr ⟨h1, h2⟩
    exact hgen_ft _ _ (aux₁.ctorArity_eq c₁).1 (aux₁.ctorArity_eq c₁).2 vfds₀ vrecFds₀ hctx_a hrec_a
  have hvis : ∀ i : Fin ((S k).sig.nindices (S k).sort),
      m.atoms[Fin.append vps_a vfds]⟦((I_a.ctors aux₁.sort c').targetIndices
          ((i.cast (hSk.nindices_eq.trans (st₀.fam_nindices (.inr a₁)))).cast aux₁.nindices_eq.symm)){ls_a}⟧ =
        m.atoms[Fin.append vps vfds_k]⟦(Classical.choose (((hvalid k).ctors c_k).targetNoHere i)){ls}⟧ := fun i => by
    have h1 := hti_k i
    have h2 : stateParamsOf ρ ls vps st = vps_a := hps_a
    have h3 : st.levels{ls} = ls_a := hls_a
    rw [h2, h3] at h1
    have hcast : ((i.cast (hSk.nindices_eq.trans (st₀.fam_nindices (.inr a₁)))).cast aux₁.nindices_eq.symm) =
        i.cast hSk.nindices_eq := by ext; rfl
    rw [hcast]
    exact h1.symm.trans (targetNoHere_denote_eq m S hvalid hρ hvps k c_k vfds_k hctx_k i).symm
  have hval : m.atoms (.ctor aux₁.head aux₁.sort c' ls_a vps_a vfds vrecFds) =
      auxCtorVal S ls k c_k vfds_k vrecFds_k := by
    rw [← hps_a, ← hls_a]
    change m.atoms (.ctor st.head st.sort c' (st.levels{ls}) (stateParamsOf ρ ls vps st) vfds vrecFds) = _
    rw [← hctor_k]
    exact ctor_eq_auxCtorVal m hE₀ (S k) hsp_k c_k vfds_k vrecFds_k hctx_k hrec_k
  refine mem_YCand_of_auxStepPred m hE₀ S hvalid hzero hvps ⟨c_k, vfds_k, vrecFds_k, ?_, ?_, hvis, hval⟩
  · -- Ordinary fields of `S k` (`StateEqNoRec` to `st₀.fam (.inr a₁)`)
    refine BOf_ord_step m S hvalid hρ hvps k c_k vfds_k hsp_k hctx_k (fun fd ht k' htgt vd hreach happ => ?_)
    rcases (hrank_aux a₁ c₁).1 fd ht k' htgt with hbacked | hlt
    · -- Backed by `(M8)` slot `f` of `st₀` at `(a₁, c₁)`
      obtain ⟨f, hpos_eq, hk'_eq, harity, htele_eq, hidxEq, hidx_eq⟩ := hbacked
      let pf := ((hvalid k).ctors c_k).ordChild fd ht
      let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
        Fin.append vps (fun prev => vfds_k (prev.castLE (Nat.le_of_lt fd.isLt)))
      have hbase : ι.nparams + fd.val ≤
          ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields :=
        Nat.le_trans
          (Nat.add_le_add_left (Nat.le_of_lt ((Nat.lt_of_lt_of_eq fd.isLt hnf).trans_eq (aux₁.ctorArity_eq c₁).1)) ι.nparams)
          (Nat.le_add_right _ _)
      have hagree : ∀ x : Fin (ι.nparams + fd.val), γ_F (Fin.castLE hbase x) = γ_fd x := by
        intro x; cases x using Fin.addCases with
        | left p =>
          have hx : Fin.castLE hbase (p.castAdd fd.val) = (p.castAdd _).castAdd _ := by ext; rfl
          rw [hx]; simp [γ_F, γ_fd]
        | right prev =>
          have hlt_f : prev.val < (st₀.sig.auxCtors a₁ c₁).ctorNfields := by
            have hlt := fd.isLt; have heq := (aux₁.ctorArity_eq c₁).1
            dsimp only [st, c', NestedState.fam, aux₁, I₀, st₀] at hnf hlt heq ⊢; omega
          have hx : Fin.castLE hbase (Fin.natAdd ι.nparams prev) =
              (Fin.natAdd ι.nparams ⟨prev.val, hlt_f⟩).castAdd _ := by ext; rfl
          dsimp only [γ_F, γ_fd]
          rw [hx, Fin.append_left, Fin.append_right, Fin.append_right]
          rfl
      have hreach_ρ : Reachable (· = γ_fd) (Ctx.denote ρ ![] (pf.tele.map (.step .refl)){ls})
          (Fin.append γ_fd vd) := by
        refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
          (Δ₁ := (pf.tele.map (.step .refl)){ls}) (Δ₂ := pf.tele{ls}) (γ₁ := γ_fd) (γ₂ := γ_fd)
          (fun j δ => ?_) vd).mpr hreach
        rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
          Expr.denote_map (.step .refl) hρ.atomsMap]
      have hlen_pf : ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + pf.arity =
          ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields +
            ((st₀.sig.auxCtors a₁ c₁).ihArity f) := by
        have ha' : pf.arity = (st₀.sig.auxCtors a₁ c₁).ihArity f := harity
        omega
      have hreach_pf : Reachable (· = γ_F)
          (Ctx.denote ρ ![] ((Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd hlen_pf){ls})
          (Fin.append γ_F (fun j => vd (j.cast harity.symm))) := by
        rw [ctx_castEnd_instL, reachable_castEnd_iff harity]
        have hren := (reachable_renameN_castLE_iff (ε := ρ) hbase ((pf.tele.map (.step .refl)){ls}) γ_F vd).mpr
          (by rwa [show (fun v => γ_F (Fin.castLE hbase v)) = γ_fd from funext hagree])
        rw [ctx_renameN_instL]
        simpa using hren
      have hreach_ih_ρ : Reachable (· = γ_F)
          (Ctx.denote ρ ![] (st₀.substTele₃ (((aux₁.ctors c₁).ihTele f).instSelf st₀.head)){ls})
          (Fin.append γ_F (fun j => vd (j.cast harity.symm))) :=
        (teleEqNoRec_reachable_iff m hρ.atomsMap hρ.selfMem ls hγ_F htele_eq _).mp hreach_pf
      have hreach_ih : Reachable (· = Fin.append (Fin.append vps₀ vfds₀) vrecFds₀)
          (Ctx.denote m.atoms ![] ((((aux₁.ctors c₁).ihTele f).instSelf st₀.head){ls₀}))
          (Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => vd (j.cast harity.symm))) :=
        (substTele₃_reachable_iff m hρ st₀ (((aux₁.ctors c₁).ihTele f).instSelf st₀.head)
          vfds₀ vrecFds₀ (fun j => vd (j.cast harity.symm))).mp hreach_ih_ρ
      have hR_ih := hih_a f (fun j => vd (j.cast harity.symm)) hreach_ih
      have hfield_eq : Fin.append vfds₀ vrecFds₀ ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f) = vfds_k fd := by
        have hpos' : (st₀.sig.auxCtors a₁ c₁).ihFieldPos f =
            Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields ((fd.cast hnf).cast (aux₁.ctorArity_eq c₁).1) := by
          ext; exact hpos_eq
        rw [hpos', Fin.append_left]
      rw [hfield_eq, apps_cast harity] at hR_ih
      have hγ_pf : ρ[![]] ⊨ Fin.append γ_F (fun j => vd (j.cast harity.symm)) :
          (st₀.auxFieldCtx a₁ c₁ ++
            (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))).castEnd hlen_pf){ls} := by
        rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hγ_F hreach_pf
      have htag_eq : auxTag S k'
          (fun i => m.atoms[Fin.append γ_fd vd]⟦
            (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧)
          (Aczel.apps (vfds_k fd) vd) =
          auxTag S (famIdx k₀ ((st₀.sig.auxCtors a₁ c₁).ihTarget f))
            (fun i => m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => vd (j.cast harity.symm))]⟦
              (((aux₁.ctors c₁).ihIndices f
                (i.cast ((hstate k₀ _).nindices_eq.trans (st₀.fam_nindices _)))).instSelf st₀.head){ls₀}⟧)
            (Aczel.apps (vfds_k fd) vd) := by
        refine auxTag_eq_of_state_eq S hk'_eq (fun i => ?_) _
        have heq_i := teleIdxEqNoRec_denote_eq m hρ.atomsMap hρ.selfMem ls hidx_eq hγ_pf i
        have hlhs : ρ[Fin.append γ_F (fun j => vd (j.cast harity.symm))]⟦
            (((pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)).rename
              (wkInsertCastRen hbase harity)){ls}⟧ =
            m.atoms[Fin.append γ_fd vd]⟦
              (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))){ls}⟧ := by
          rw [Expr.instL_rename, denote_wkInsertCastRen hbase harity]
          have hsub : Fin.append (fun v : Var (ι.nparams + fd.val) => γ_F (Fin.castLE hbase v))
              (fun x : Fin pf.arity => vd ((x.cast harity).cast harity.symm)) = Fin.append γ_fd vd := by
            congr 1; funext v; exact hagree v
          rw [hsub, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
        have hrhs : ρ[Fin.append γ_F (fun j => vd (j.cast harity.symm))]⟦
            (st₀.substParams₃ (((aux₁.ctors c₁).ihIndices f (i.cast hidxEq)).instSelf st₀.head)){ls}⟧ =
            m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => vd (j.cast harity.symm))]⟦
              (((aux₁.ctors c₁).ihIndices f (i.cast hidxEq)).instSelf st₀.head){ls₀}⟧ :=
          denote_substParams₃_of m hρ st₀ (((aux₁.ctors c₁).ihIndices f (i.cast hidxEq)).instSelf st₀.head)
            vfds₀ vrecFds₀ (fun j => vd (j.cast harity.symm))
        rw [hlhs, hrhs] at heq_i
        exact heq_i.trans (congrArg (fun j => m.atoms[Fin.append (Fin.append (Fin.append vps₀ vfds₀) vrecFds₀) (fun j => vd (j.cast harity.symm))]⟦
          (((aux₁.ctors c₁).ihIndices f j).instSelf st₀.head){ls₀}⟧) (Fin.ext rfl))
      exact htag_eq.symm ▸ hR_ih
    · exact BOf_child_rank m S hvalid hzeroG hρ hvps rank n ih k c_k vfds_k hctx_k fd ht k' htgt
        (hrank_eq ▸ hlt) vd hreach happ
  · -- Native recursive fields of `S k` (`StateEqNoRec` to `st₀.fam (.inr a₁)`)
    exact BOf_aux_case_rec m hE₀ S hvalid hρ hvps famIdx rank hstate n k₀ hrank_eq hrank_aux ih
      a₁ c₁ vfds₀ vrecFds₀ hih_a hctx_k hrec_k hγ_F

include hE₀ in
/-- Step 2.3: Every element of `BOf m S ρ ls vps` belongs to `YCand m S hvalid ls vps X`,
proved by strong induction on `rank k₀` using `Inductive.PublicSound.propInd_primary`. -/
theorem BOf_subset_YCand
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    BOf m S ρ ls vps ⊆ YCand m S hvalid ls vps X := by
  obtain ⟨famIdx, rank, hstate, hself, hrank⟩ := hzeroG.rank
  have hmain : ∀ (n : Nat) (k₀ : Fin nStates), rank k₀ = n →
      ∀ (vis : Slots.{u} ((S k₀).sig.nindices (S k₀).sort)) (v : ZFSet.{u}),
        Reachable (· = stateParams S ρ ls vps k₀)
          (Ctx.denote m.atoms ![] ((E₀.get (S k₀).head).block.indices (S k₀).sort){(S k₀).levels{ls}})
          (Fin.append (stateParams S ρ ls vps k₀) vis) →
        v ∈ InstOf m S ρ ls vps k₀ vis →
        auxTag S k₀ vis v ∈ YCand m S hvalid ls vps X := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k₀ hrank_eq vis₀ v₀ hreach₀ hv₀
      have hsp₀ : m.atoms[![]] ⊨ stateParams S ρ ls vps k₀ :
          (E₀.get (S k₀).head).block.params{(S k₀).levels{ls}} :=
        stateParamsOf_semCtx m S hvalid hρ hvps k₀
      let R : (t : (S k₀).sig.SortIdx) → Slots.{u} ((S k₀).sig.allNindices t) → ZFSet.{u} → Prop :=
        fun t vis v =>
          auxTag S (famIdx k₀ t)
            (fun i => vis (i.cast ((hstate k₀ t).nindices_eq.trans ((S k₀).fam_nindices t))))
            v ∈ YCand m S hvalid ls vps X
      have hR_main := Inductive.PublicSound.propInd_primary m hE₀ (S k₀).head ((S k₀).levels{ls})
        (stateParams S ρ ls vps k₀) hsp₀ R
        (BOf_prim_case m hE₀ S hvalid hzeroG hzero hρ hvps famIdx rank hstate n k₀ hrank_eq (hrank k₀).1 ih)
        (BOf_aux_case m hE₀ S hvalid hzeroG hzero hρ hvps famIdx rank hstate n k₀ hrank_eq (hrank k₀).2 ih)
        (S k₀).sort vis₀ v₀
        (by rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hsp₀ hreach₀)
        hv₀
      have htag_eq : auxTag S (famIdx k₀ (.inl (S k₀).sort))
          (fun i => vis₀ (i.cast ((hstate k₀ (.inl (S k₀).sort)).nindices_eq.trans ((S k₀).fam_nindices (.inl (S k₀).sort)))))
          v₀ = auxTag S k₀ vis₀ v₀ :=
        auxTag_eq_of_state_eq S (hself k₀) (fun i => congrArg vis₀ (Fin.ext rfl)) v₀
      exact htag_eq ▸ hR_main
  intro e he
  obtain ⟨k₀, vis, v, hreach, hv, rfl⟩ := (mem_BOf m S).mp he
  exact hmain (rank k₀) k₀ rfl vis v hreach hv

include hE₀ in
/-- Step 2.3 conclusion: `YCand m S hvalid ls vps X = BOf m S ρ ls vps` for every
`LevelSortedAt m I ls vps X ρ`. -/
theorem YCand_eq_BOf
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {X : ZFSet.{u}}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X ρ) (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YCand m S hvalid ls vps X = BOf m S ρ ls vps :=
  subset_antisymm (YCand_subset_BOf m hE₀ S hvalid hzero hρ hvps)
    (BOf_subset_YCand m hE₀ S hvalid hzeroG hzero hρ hvps)

/-! ### Section 5: Step 2.4 — Joint least fixed point `(X*, Y*)` and agreement `Y* = B_ρ` -/

/-- One-step constructor predicate for primary inhabitants `(s, vis)` of `I` at level 0. -/
def PrimStepPred
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (X U : ZFSet.{u}) (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) : Prop :=
  ∃ (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields)
    (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
    m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls} ∧
    (∀ r : Fin (ι.ctors s c).nrecFields,
      vrecFds r ∈ SemTele.pi
        (fun δ =>
          match hrt : (ι.ctors s c).recursiveTarget r with
          | .inl s' =>
              sortOf X s' (fun i => m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧)
          | .inr a' =>
              have hidxEq : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort =
                  ι.allNindices ((ι.ctors s c).recursiveTarget r) := by
                rw [hrt]; exact (haux a').nindices_eq.trans (I.auxSorts a').nindices_eq
              auxFiber S U (auxIdx a') (fun i => m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧))
        (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls})
        (Fin.append vps vfds)) ∧
    (∀ i : Fin (ι.nindices s),
      vis i = m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧)

theorem PrimStepPred.mono
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X X' U U' : ZFSet.{u}} (hX : X ⊆ X') (hU : U ⊆ U')
    {s : Fin ι.nsorts} {vis : Slots.{u} (ι.nindices s)}
    (h : PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps X U s vis) :
    PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps X' U' s vis := by
  obtain ⟨c, vfds, vrecFds, hctx, hrec, hvis⟩ := h
  refine ⟨c, vfds, vrecFds, hctx, fun r => ?_, hvis⟩
  refine SemTele.pi_mono_cod _ (fun δ => ?_) _ (hrec r)
  split
  · exact sortOf_mono hX _ _
  · exact auxFiber_mono hU _ _

/-- Top auxiliary carrier `Y_top := YCand (PrimaryKeys)` bounding the joint fixed point. -/
noncomputable def YTop (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  YCand m S hvalid ls vps (PrimaryKeys m I ls vps)

/-- Joint tagged carrier `BJoint := {0} × PrimaryKeys ∪ {1} × YTop`. -/
noncomputable def BJoint (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  (image (pair (numeral 0)) (PrimaryKeys m I ls vps)) ∪
    (image (pair (numeral 1)) (YTop m S hvalid ls vps))

/-- Projection of tag-0 elements from a joint set `W`. -/
noncomputable def projX (W : ZFSet.{u}) : ZFSet.{u} :=
  (image snd W).sep fun e => pair (numeral 0) e ∈ W

/-- Projection of tag-1 elements from a joint set `W`. -/
noncomputable def projY (W : ZFSet.{u}) : ZFSet.{u} :=
  (image snd W).sep fun e => pair (numeral 1) e ∈ W

theorem mem_projX {W e : ZFSet.{u}} : e ∈ projX W ↔ pair (numeral 0) e ∈ W := by
  unfold projX
  rw [mem_sep]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_image.mpr ⟨pair (numeral 0) e, h, snd_pair _ _⟩, h⟩

theorem mem_projY {W e : ZFSet.{u}} : e ∈ projY W ↔ pair (numeral 1) e ∈ W := by
  unfold projY
  rw [mem_sep]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_image.mpr ⟨pair (numeral 1) e, h, snd_pair _ _⟩, h⟩

theorem projX_mono {W₁ W₂ : ZFSet.{u}} (h : W₁ ⊆ W₂) : projX W₁ ⊆ projX W₂ :=
  fun _ he => mem_projX.mpr (h (mem_projX.mp he))

theorem projY_mono {W₁ W₂ : ZFSet.{u}} (h : W₁ ⊆ W₂) : projY W₁ ⊆ projY W₂ :=
  fun _ he => mem_projY.mpr (h (mem_projY.mp he))

theorem projX_union_pair (X U : ZFSet.{u}) :
    projX (image (pair (numeral 0)) X ∪ image (pair (numeral 1)) U) = X := by
  ext e
  rw [mem_projX, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e', he', heq⟩ | ⟨e', _, heq⟩)
    · have := (pair_inj.mp heq).2; rwa [← this]
    · exact absurd (numeral_injective (pair_inj.mp heq).1) (by decide)
  · intro he; exact Or.inl ⟨e, he, rfl⟩

theorem projY_union_pair (X U : ZFSet.{u}) :
    projY (image (pair (numeral 0)) X ∪ image (pair (numeral 1)) U) = U := by
  ext e
  rw [mem_projY, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e', _, heq⟩ | ⟨e', he', heq⟩)
    · exact absurd (numeral_injective (pair_inj.mp heq).1) (by decide)
    · have := (pair_inj.mp heq).2; rwa [← this]
  · intro he; exact Or.inr ⟨e, he, rfl⟩

/-- Joint monotone step operator on `Set.Iic (BJoint ls vps)`. -/
noncomputable def JointOp
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    (W : ZFSet.{u}) : ZFSet.{u} :=
  ((image (pair (numeral 0)) (PrimaryKeys m I ls vps)).sep fun z =>
    ∃ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      z = pair (numeral 0) (primKey s vis) ∧
      PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps (projX W) (projY W) s vis) ∪
  ((image (pair (numeral 1)) (YTop m S hvalid ls vps)).sep fun z =>
    ∃ (k : Fin nStates) (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) (v : ZFSet.{u}),
      z = pair (numeral 1) (auxTag S k vis v) ∧
      AuxStepPred m S hvalid ls vps (projX W) (projY W) k vis v)

theorem JointOp_subset
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) (W : ZFSet.{u}) :
    JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps W ⊆ BJoint m S hvalid ls vps := by
  intro z hz
  rcases mem_union.mp hz with h0 | h1
  · exact mem_union.mpr (Or.inl (mem_sep.mp h0).1)
  · exact mem_union.mpr (Or.inr (mem_sep.mp h1).1)

theorem JointOp_mono
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
    {W₁ W₂ : ZFSet.{u}} (hW : W₁ ⊆ W₂) :
    JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps W₁ ⊆
      JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps W₂ := by
  intro z hz
  rcases mem_union.mp hz with h0 | h1
  · obtain ⟨hmem, s, vis, rfl, hpred⟩ := mem_sep.mp h0
    exact mem_union.mpr (Or.inl (mem_sep.mpr ⟨hmem, s, vis, rfl,
      hpred.mono m S (projX_mono hW) (projY_mono hW)⟩))
  · obtain ⟨hmem, k, vis, v, rfl, hpred⟩ := mem_sep.mp h1
    exact mem_union.mpr (Or.inr (mem_sep.mpr ⟨hmem, k, vis, v, rfl,
      hpred.mono m S hvalid (projX_mono hW) (projY_mono hW)⟩))

/-- Joint least fixed point `W* = (X*, Y*)` at `(ls, vps)`. -/
noncomputable def WStar
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  ZFSet.lfp (BJoint m S hvalid ls vps) (JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps)

/-- Primary inhabitant-key fixed point `X* = projX W*`. -/
noncomputable def XStar
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  projX (WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)

/-- Auxiliary inhabitant fixed point `Y* = projY W*`. -/
noncomputable def YStar
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams) : ZFSet.{u} :=
  projY (WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)

theorem WStar_subset
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} :
    WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps ⊆ BJoint m S hvalid ls vps :=
  lfp_subset

theorem WStar_fixed
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} :
    JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps
        (WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) =
      WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps :=
  lfp_fixed (fun _ _ => JointOp_subset m S hvalid hrecIdxNoHere auxIdx haux ls vps _)
    (fun _ _ _ _ h => JointOp_mono m S hvalid hrecIdxNoHere auxIdx haux ls vps h)

theorem XStar_subset
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} :
    XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps ⊆ PrimaryKeys m I ls vps := by
  intro e he
  have hmem := WStar_subset m S hvalid (mem_projX.mp he)
  rcases mem_union.mp hmem with h0 | h1
  · obtain ⟨e', he', heq⟩ := mem_image.mp h0
    have := (pair_inj.mp heq).2; rwa [← this]
  · obtain ⟨_, _, heq⟩ := mem_image.mp h1
    exact absurd (numeral_injective (pair_inj.mp heq).1) (by decide)

theorem YStar_subset
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams} :
    YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps ⊆ YTop m S hvalid ls vps := by
  intro e he
  have hmem := WStar_subset m S hvalid (mem_projY.mp he)
  rcases mem_union.mp hmem with h0 | h1
  · obtain ⟨_, _, heq⟩ := mem_image.mp h0
    exact absurd (numeral_injective (pair_inj.mp heq).1) (by decide)
  · obtain ⟨e', he', heq⟩ := mem_image.mp h1
    have := (pair_inj.mp heq).2; rwa [← this]

theorem mem_XStar_of_primStepPred
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {s : Fin ι.nsorts} {vis : Slots.{u} (ι.nindices s)}
    (hpk : primKey s vis ∈ PrimaryKeys m I ls vps)
    (hpred : PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps
      (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)
      (YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s vis) :
    primKey s vis ∈ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps := by
  rw [XStar, mem_projX, ← WStar_fixed m S hvalid]
  exact mem_union.mpr (Or.inl (mem_sep.mpr ⟨mem_image.mpr ⟨_, hpk, rfl⟩, s, vis, rfl, hpred⟩))

theorem XStar_elim
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {s : Fin ι.nsorts} {vis : Slots.{u} (ι.nindices s)}
    (h : primKey s vis ∈ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) :
    PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps
      (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)
      (YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s vis := by
  have hmem := mem_projX.mp h
  rw [← WStar_fixed m S hvalid] at hmem
  rcases mem_union.mp hmem with h0 | h1
  · obtain ⟨_, s', vis', heq, hpred⟩ := mem_sep.mp h0
    obtain ⟨rfl, hvis⟩ := primKey_inj (pair_inj.mp heq).2
    subst hvis; exact hpred
  · obtain ⟨_, _, _, _, heq, _⟩ := mem_sep.mp h1
    exact absurd (numeral_injective (pair_inj.mp heq).1) (by decide)

include hE₀ in
/-- Step 2.4(b): `Y* = YCand X*`. -/
theorem YStar_eq_YCand
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps =
      YCand m S hvalid ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) := by
  let X' := XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps
  let Y' := YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps
  let YX := YCand m S hvalid ls vps X'
  have hYX_sub_top : YX ⊆ YTop m S hvalid ls vps :=
    YCand_mono m hE₀ S hvalid hzero hvps (XStar_subset m S hvalid)
  -- Direction 1: `YX ⊆ Y'`
  have hle₁ : YX ⊆ Y' := by
    let ρX := frozenAtoms m ls vps X'
    have hsub : Y' ∩ BOf m S ρX ls vps ⊆ BOf m S ρX ls vps := fun _ hz => (mem_inter.mp hz).2
    have hcl : AuxOp m S hvalid ls vps (BOf m S ρX ls vps) X' (Y' ∩ BOf m S ρX ls vps) ⊆
        Y' ∩ BOf m S ρX ls vps := by
      intro e he
      obtain ⟨heB, k, vis, v, rfl, hpred⟩ := mem_sep.mp he
      have hpredY' : AuxStepPred m S hvalid ls vps X' Y' k vis v :=
        hpred.mono m S hvalid subset_rfl (fun _ hz => (mem_inter.mp hz).1)
      have hpredTop : AuxStepPred m S hvalid ls vps (PrimaryKeys m I ls vps) (YTop m S hvalid ls vps) k vis v :=
        hpredY'.mono m S hvalid (XStar_subset m S hvalid) (YStar_subset m S hvalid)
      have heTop : auxTag S k vis v ∈ YTop m S hvalid ls vps :=
        mem_YCand_of_auxStepPred m hE₀ S hvalid hzero hvps hpredTop
      have heY' : auxTag S k vis v ∈ Y' := by
        rw [show Y' = projY (WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) from rfl,
          mem_projY, ← WStar_fixed m S hvalid]
        exact mem_union.mpr (Or.inr (mem_sep.mpr ⟨mem_image.mpr ⟨_, heTop, rfl⟩, k, vis, v, rfl, hpredY'⟩))
      exact mem_inter.mpr ⟨heY', heB⟩
    exact subset_trans (lfp_least hsub hcl) (fun _ hz => (mem_inter.mp hz).1)
  -- Direction 2: `Y' ⊆ YX`
  have hle₂ : Y' ⊆ YX := by
    let W' := image (pair (numeral 0)) X' ∪ image (pair (numeral 1)) YX
    have hW'_sub : W' ⊆ BJoint m S hvalid ls vps := by
      intro z hz
      rcases mem_union.mp hz with h0 | h1
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h0
        exact mem_union.mpr (Or.inl (mem_image.mpr ⟨e, XStar_subset m S hvalid he, rfl⟩))
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h1
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨e, hYX_sub_top he, rfl⟩))
    have hW'_cl : JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps W' ⊆ W' := by
      intro z hz
      rcases mem_union.mp hz with h0 | h1
      · obtain ⟨hpk_im, s, vis, rfl, hpred⟩ := mem_sep.mp h0
        obtain ⟨e', he', heq⟩ := mem_image.mp hpk_im
        have hpk : primKey s vis ∈ PrimaryKeys m I ls vps := by
          have := (pair_inj.mp heq).2; rwa [← this]
        rw [projX_union_pair, projY_union_pair] at hpred
        have hpred' : PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps X' Y' s vis :=
          hpred.mono m S subset_rfl hle₁
        exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_, mem_XStar_of_primStepPred m S hvalid hpk hpred', rfl⟩))
      · obtain ⟨_, k, vis, v, rfl, hpred⟩ := mem_sep.mp h1
        rw [projX_union_pair, projY_union_pair] at hpred
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_, mem_YCand_of_auxStepPred m hE₀ S hvalid hzero hvps hpred, rfl⟩))
    have hleW : WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps ⊆ W' := lfp_least hW'_sub hW'_cl
    have hproj := projY_mono hleW
    rwa [projY_union_pair] at hproj
  exact subset_antisymm hle₂ hle₁

include hE₀ in
/-- Step 2.4 conclusion: `Y* = BOf m S ρ ls vps` for every `ρ` agreeing with `X*` at `(ls, vps)`. -/
theorem YStar_eq_BOf
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps = BOf m S ρ ls vps :=
  (YStar_eq_YCand m hE₀ S hvalid hzero hvps).trans
    (YCand_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps)

/-! ### Section 6: Step 2.5 — `zeroSort` and `Inductive.PublicSound` at level 0 -/

theorem semTele_lam_const_empty {a b : Nat} (Δ : SemTele.{u} a b) (γ : Slots.{u} a) :
    SemTele.lam (fun _ => ∅) Δ γ = ∅ := by
  induction Δ with
  | nil => rfl
  | snoc Δ domain ih =>
    change SemTele.lam (fun curr => Aczel.lam (domain curr) (fun _ => ∅)) Δ γ = ∅
    have hfun : (fun curr => Aczel.lam (domain curr) (fun _ => ∅)) = fun _ => ∅ :=
      funext fun _ => Aczel.lam_eq_empty fun _ _ => rfl
    rw [hfun]
    exact ih

theorem empty_mem_pi_of {a b : Nat} {Δ : SemTele.{u} a b} {F : Slots.{u} b → ZFSet.{u}}
    {γ : Slots.{u} a} (h : ∀ δ, Reachable (· = γ) Δ δ → ∅ ∈ F δ) :
    ∅ ∈ SemTele.pi F Δ γ := by
  rw [← semTele_lam_const_empty Δ γ]
  exact Reachable.lam_mem_pi (reach := (· = γ)) h γ rfl

theorem mem_truth_eq_empty {T x : ZFSet.{u}} (hT : T ∈ truth) (hx : x ∈ T) : x = ∅ := by
  rcases mem_truth.mp hT with rfl | rfl
  · exact absurd hx (notMem_empty _)
  · exact mem_verum.mp hx

theorem empty_mem_of_mem_truth {T x : ZFSet.{u}} (hT : T ∈ truth) (hx : x ∈ T) : ∅ ∈ T :=
  mem_truth_eq_empty hT hx ▸ hx

theorem recAllowed_level_zero {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    (hne : ι.nnested ≠ 0) (hzero : I.level{ls}.eval ![] = 0)
    (hallowed : (I.map (.step (sig := .inductive ι) .refl)).RecAllowed ls l) :
    l.eval ![] = 0 := by
  rcases hallowed with hsub | hle
  · exact (hne hsub.no_nested).elim
  · have h := hle ![]
    rw [Level.eval_imax] at h
    have hI : (I.map (.step (sig := .inductive ι) .refl)).level{ls}.eval ![] = 0 := hzero
    rw [hI] at h
    simp only [Nat.imax, ↓reduceIte] at h
    omega

/-- Zero-level carrier for primary sort `s` of `I` at `(ls, vps, vis)`.
Always lies in `S_ 0 = truth`. -/
noncomputable def zeroSort
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) : ZFSet.{u} :=
  open Classical in
  if m.atoms[![]] ⊨ vps : I.params{ls} then
    sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s vis
  else ∅

theorem zeroSort_mem_S0
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis ∈ S_ 0 := by
  classical
  unfold zeroSort
  split
  · exact sortOf_mem_S0 _ _ _
  · exact empty_mem_S 0

theorem zeroSort_eq_of_mem
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)) :
    zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis =
      sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s vis := by
  classical
  exact ite_eq_left hvps

theorem zeroSort_eq_empty_of_empty
    (hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (auxIdx : Fin ι.nnested → Fin nStates) (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    (s : Fin ι.nsorts) (h0 : ι.nctors s = 0) (ls : Fin ι.nlevels → Level 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis = ∅ := by
  classical
  unfold zeroSort
  split
  · unfold sortOf
    rw [ite_eq_right]
    intro hmem
    obtain ⟨c, _, _, _, _, _⟩ := XStar_elim m S hvalid hmem
    exact Fin.elim0 (c.cast h0)
  · rfl

include hE₀ in
/-- Target indices of a primary constructor of `I` land in `PrimaryKeys`. -/
private theorem prim_targetIndices_mem_PrimaryKeys
    (hB : InductiveBlockWF E₀ I) {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {vfds : Slots.{u} (ι.ctors s c).nfields}
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) :
    primKey s (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) ∈
      PrimaryKeys m I ls vps := by
  let vis : Slots.{u} (ι.nindices s) :=
    fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧
  refine (mem_PrimaryKeys m).mpr ⟨s, vis, ?_, rfl⟩
  refine reachable_of_proj_mem m.atoms (I.indices s){ls} vps vis (fun i => ?_)
  rw [← Ctx.proj_instL]
  have hti := (hB.ctors s c).targetIndices i
  have hsem := soundness m.semDecls m.semDeclRules hE₀ (Defeq.instLevel ls hti) (Fin.append vps vfds) hctx
  have hm := hsem.mem
  rw [Inductive.indexType_instL] at hm
  simp only [Inductive.indexType, Expr.denote_subst] at hm
  have hsub : (fun x => m.atoms[Fin.append vps vfds]⟦
      Fin.append (InstLevel.inst ls fun p : Fin ι.nparams =>
        Expr.var (ζ := ζ₀) (ℓ := ι.nlevels) (n := ι.nparams + (ι.ctors s c).nfields) ⟨p.val, by omega⟩)
        (fun prev : Fin i.val => InstLevel.inst ls (I.ctors s c).targetIndices (prev.castLE i.isLt.le)) x⟧) =
      Fin.append vps (fun prev : Fin i.val => vis (prev.castLE i.isLt.le)) := by
    funext x; cases x using Fin.addCases with
    | left p =>
      rw [Fin.append_left, Fin.append_left]
      change Fin.append vps vfds (p.castAdd _) = vps p
      exact Fin.append_left vps vfds p
    | right prev =>
      rw [Fin.append_right, Fin.append_right]
      rfl
  rw [hsub] at hm
  simpa [Level.inst_param, vis] using hm

/-- Indices of a primary recursive field targeting `.inr a'` are reachable in `S (auxIdx a')`. -/
private theorem prim_recField_indices_reachable_aux
    (hB : InductiveBlockWF E₀ I)
    {auxIdx : Fin ι.nnested → Fin nStates} (haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a))
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {vfds : Slots.{u} (ι.ctors s c).nfields}
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    {r : Fin (ι.ctors s c).nrecFields} {a' : Fin ι.nnested}
    (hrt : (ι.ctors s c).recursiveTarget r = .inr a')
    (vd : Slots.{u} ((ι.ctors s c).recursiveArity r))
    (hreach_vd : Reachable (· = Fin.append vps vfds)
      (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls})
      (Fin.append (Fin.append vps vfds) vd))
    (hidxEq : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort = ι.allNindices ((ι.ctors s c).recursiveTarget r)) :
    Reachable (· = stateParams S ρ ls vps (auxIdx a'))
      (Ctx.denote m.atoms ![] ((E₀.get (S (auxIdx a')).head).block.indices (S (auxIdx a')).sort){(S (auxIdx a')).levels{ls}})
      (Fin.append (stateParams S ρ ls vps (auxIdx a'))
        (fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices (i.cast hidxEq)){ls}⟧)) := by
  have hctx_ρ : ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
      (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive r).tele).map (.step .refl)){ls} := by
    have hm_full : m.atoms[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
        ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive r).tele){ls} := by
      rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hctx hreach_vd
    intro x
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hm_full x
  have hvps : m.atoms[![]] ⊨ vps : I.params{ls} := by
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx; exact hctx.1
  let aux := I.auxSorts a'
  let I_a := (E₀.get aux.head).block
  let ls_a := aux.levels{ls}
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  have hgen : ∀ (st' : NestedState E₀ I) (hSk' : S (auxIdx a') = st')
      (hmt : StateEqNoRec E₀ I st' (NestedState.ofAux I a'))
      (hidx' : st'.sig.nindices st'.sort = ι.allNindices ((ι.ctors s c).recursiveTarget r)),
      Reachable (· = stateParamsOf ρ ls vps st')
        (Ctx.denote m.atoms ![] ((E₀.get st'.head).block.indices st'.sort){st'.levels{ls}})
        (Fin.append (stateParamsOf ρ ls vps st')
          (fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices (i.cast hidx')){ls}⟧)) := by
    intro st' _ hmt hidx'
    have hidx_aux : aux.containerSig.nindices aux.sort = ι.allNindices ((ι.ctors s c).recursiveTarget r) := by
      rw [hrt]; exact aux.nindices_eq
    refine (reachable_indices_of_stateEqNoRec m hatoms hself hvps hmt
      (fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices (i.cast hidx')){ls}⟧)
      (fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices (i.cast hidx_aux)){ls}⟧)
      (fun _ => rfl)).mpr ?_
    let vis_a : Slots.{u} (aux.containerSig.nindices aux.sort) :=
      fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices (i.cast hidx_aux)){ls}⟧
    refine reachable_of_proj_mem m.atoms (I_a.indices aux.sort){ls_a} vps_a vis_a (fun i => ?_)
    rw [← Ctx.proj_instL]
    have hidx_df := ((hB.ctors s c).recursive r).indices (i.cast hidx_aux)
    have hm := (soundness_noRec m hatoms hself (DefeqR.instLevel ls hidx_df)
      (Fin.append (Fin.append vps vfds) vd) hctx_ρ).mem
    rw [Env.allIndexType_instL] at hm
    have hall : (E₀.snoc (.inductive I)).allIndexType .here
        ((Level.param : Param ι.nlevels → Level ι.nlevels){ls}) ((ι.ctors s c).recursiveTarget r)
        (InstLevel.inst ls fun p : Fin ι.nparams =>
          Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
            (n := ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) ⟨p.val, by omega⟩)
        (InstLevel.inst ls ((I.ctors s c).recursive r).indices) (i.cast hidx_aux) =
        (((I_a.indices aux.sort).proj i){ls_a}.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
          (Fin.append (fun q => ((aux.params q){ls}).subst (fun p => Expr.var ⟨p.val, by omega⟩))
            (fun prev : Fin i.val => (((I.ctors s c).recursive r).indices ((prev.castLE i.isLt.le).cast hidx_aux)){ls})) := by
      have hsplit_idx : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t)
          (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r))
          (j : Fin (ι.allNindices t)) (hj : j.val = i.val) (ht' : t = .inr a'),
          (E₀.snoc (.inductive I)).allIndexType .here
            ((Level.param : Param ι.nlevels → Level ι.nlevels){ls}) t
            (InstLevel.inst ls fun p : Fin ι.nparams =>
              Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
                (n := ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) ⟨p.val, by omega⟩) is_t j =
            (((I_a.indices aux.sort).proj i){ls_a}.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
              (Fin.append (fun q => ((aux.params q){ls}).subst (fun p => Expr.var ⟨p.val, by omega⟩))
                (fun prev : Fin i.val => is_t ⟨prev.val, by rw [ht']; dsimp only [IndSig.allNindices]; rw [← aux.nindices_eq]; exact prev.isLt.trans i.isLt⟩)) := by
        intro t _ is_t j hj ht'
        subst ht'
        dsimp only [Env.allIndexType, Inductive.indexType, Inductive.auxLevels, Inductive.auxParams]
        have hblk_a : ((E₀.snoc (.inductive I)).get (.there aux.head)).block = I_a.map (.step .refl) := by
          have h1 := Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (Env.Prefix.step .refl) aux.head
          exact (congrArg Entry.block h1).trans (Entry.block_map _ _)
        let ls_a' : Fin aux.containerSig.nlevels → Level 0 :=
          fun k => Level.inst ((Level.param : Param ι.nlevels → Level ι.nlevels){ls}) (aux.levels k)
        change Expr.subst _ (((((E₀.snoc (.inductive I)).get (.there aux.head)).block.indices aux.sort).proj (j.cast aux.nindices_eq.symm)){ls_a'}) = _
        rw [hblk_a]
        dsimp only [Inductive.map]
        rw [ctx_proj_map, ← Expr.map_instL]
        have hji : i = j.cast aux.nindices_eq.symm := by ext; exact hj.symm
        subst hji
        have hls_eq : ls_a' = ls_a := funext fun _ => rfl
        rw [hls_eq]
        congr 1
        funext x; cases x using Fin.addCases with
        | left q =>
          simp only [Fin.append_left]
          dsimp only [Fin.append, Fin.addCases]
          split_ifs with hi
          · dsimp only [Inductive.auxParams, Inductive.map, AuxSort.map]
            refine congrArg₂ Expr.subst (funext fun _ => rfl) ?_
            exact (congrArg (InstLevel.inst ls) (Expr.instSelf_liftSelf_step (aux.params q))).trans
              (congrArg (fun idx => (aux.params idx){ls}) (Fin.ext rfl))
          · exact absurd q.isLt hi
        | right prev =>
          rw [Fin.append_right]
          change _ = Fin.append _ _ (Fin.natAdd aux.containerSig.nparams prev)
          rw [Fin.append_right]
          refine congrArg is_t ?_
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_castLE]
      exact hsplit_idx ((ι.ctors s c).recursiveTarget r) rfl
        (InstLevel.inst ls ((I.ctors s c).recursive r).indices) (i.cast hidx_aux) rfl hrt
    rw [hall, Expr.denote_subst, Expr.denote_map (.step .refl) hatoms] at hm
    have hsub : (fun x => ρ[Fin.append (Fin.append vps vfds) vd]⟦
        Fin.append (fun q => ((aux.params q){ls}).subst (fun p => Expr.var ⟨p.val, by omega⟩))
          (fun prev : Fin i.val => (((I.ctors s c).recursive r).indices ((prev.castLE i.isLt.le).cast hidx_aux)){ls}) x⟧) =
        Fin.append vps_a (fun prev : Fin i.val => vis_a (prev.castLE i.isLt.le)) := by
      funext x; cases x using Fin.addCases with
      | left q =>
        rw [Fin.append_left, Fin.append_left, Expr.denote_subst]
        dsimp only [vps_a]
        congr 1; funext p
        have hp : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)) =
            (p.castAdd _).castAdd _ := by ext; rfl
        rw [hp]; simp [Expr.denote]
      | right prev =>
        rw [Fin.append_right, Fin.append_right]
    rw [hsub] at hm
    exact hm
  exact hgen (S (auxIdx a')) rfl (haux a') hidxEq

include hE₀ in
/-- Constructor inhabitants land in `XStar` (and thus `∅ ∈ zeroSort`). -/
private theorem zero_ctor_mem_XStar
    (hB : InductiveBlockWF E₀ I)
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {vfds : Slots.{u} (ι.ctors s c).nfields} {vrecFds : Slots.{u} (ι.ctors s c).nrecFields}
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    (hrecs : ∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦(((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
        (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    primKey s (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) ∈
      XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps := by
  have hY_eq := YStar_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps
  refine mem_XStar_of_primStepPred m S hvalid (prim_targetIndices_mem_PrimaryKeys m hE₀ hB hctx) ?_
  refine ⟨c, vfds, vrecFds, hctx, fun r => ?_, fun _ => rfl⟩
  have hrm := hrecs r
  rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
    Realizes.denote.denotes_pi (reach := (· = Fin.append vps vfds)) rfl (fun _ _ => rfl)] at hrm
  refine SemTele.mem_pi_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
    (Δ₁ := ((((I.map (.step .refl)).ctors s c).recursive r).tele){ls})
    (Δ₂ := (((I.ctors s c).recursive r).tele){ls})
    (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps vfds)
    (fun j δ => ?_) (fun δ hreach_ρ happ => ?_) hrm
  · change ρ[Fin.append (Fin.append vps vfds) δ]⟦(((((I.ctors s c).recursive r).tele).map (.step .refl)){ls}).proj j⟧ = _
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hρ.atomsMap]
  · have hreach_m : Reachable (· = Fin.append vps vfds)
        (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls})
        (Fin.append (Fin.append vps vfds) δ) := by
      refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
        (Δ₁ := ((((I.map (.step .refl)).ctors s c).recursive r).tele){ls})
        (Δ₂ := (((I.ctors s c).recursive r).tele){ls})
        (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps vfds) (fun j δ' => ?_) δ).mp hreach_ρ
      change ρ[Fin.append (Fin.append vps vfds) δ']⟦(((((I.ctors s c).recursive r).tele).map (.step .refl)){ls}).proj j⟧ = _
      rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
        Expr.denote_map (.step .refl) hρ.atomsMap]
    have hidx_eq : ∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
        ρ[Fin.append (Fin.append vps vfds) δ]⟦
          (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧ =
        m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r i)){ls}⟧ := by
      intro i
      have hspec := Classical.choose_spec (hrecIdxNoHere s c r i)
      simp only [Inductive.map, Ctor.map, RecField.map]
      rw [Expr.instSelf_liftSelf_step]
      conv_lhs => rw [hspec]
      rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
    split
    · rename_i s' hrt
      have hsort : ρ[Fin.append (Fin.append vps vfds) δ]⟦
          (I.map (.step .refl)).sortType .here ((ι.ctors s c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd _)).wkN _)
            (fun i => (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls})⟧ =
          sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s'
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧) := by
        have hgen : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t) (ht' : t = .inl s')
            (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
            (∀ i, ρ[Fin.append (Fin.append vps vfds) δ]⟦is_t i⟧ =
              m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (congrArg ι.allNindices ht.symm)))){ls}⟧) →
            ρ[Fin.append (Fin.append vps vfds) δ]⟦(I.map (.step .refl)).sortType .here t ls (fun p => (Expr.var (p.castAdd _)).wkN _) is_t⟧ =
              sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s'
                (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧) := by
          intro t ht ht' is_t his_t; subst ht'
          simp only [Inductive.sortType, Expr.denote]
          have hps : (fun p : Fin ι.nparams => ρ[Fin.append (Fin.append vps vfds) δ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
            funext p; rw [denote_wkN_append]; simp [Expr.denote]
          have his : (fun i => ρ[Fin.append (Fin.append vps vfds) δ]⟦is_t i⟧) =
              (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧) :=
            funext fun i => his_t i
          rw [hps, his, hρ.atTuple]
        exact hgen _ rfl hrt _ hidx_eq
      rwa [hsort] at happ
    · rename_i a' hrt
      have hidxEq : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort =
          ι.allNindices ((ι.ctors s c).recursiveTarget r) := by
        rw [hrt]; exact (haux a').nindices_eq.trans (I.auxSorts a').nindices_eq
      have hinst : Aczel.apps (vrecFds r) δ ∈ InstOf m S ρ ls vps (auxIdx a')
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧) := by
        have hgen : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t) (ht' : t = .inr a')
            (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
            (∀ i, ρ[Fin.append (Fin.append vps vfds) δ]⟦is_t i⟧ =
              m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (congrArg ι.allNindices ht.symm)))){ls}⟧) →
            ρ[Fin.append (Fin.append vps vfds) δ]⟦(I.map (.step .refl)).sortType .here t ls (fun p => (Expr.var (p.castAdd _)).wkN _) is_t⟧ =
              InstOf m S ρ ls vps (auxIdx a')
                (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧) := by
          intro t ht ht' is_t his_t; subst ht'
          rw [InstOf_eq_of_stateEqNoRec m S hρ hvps (haux a') _
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt]; exact (I.auxSorts a').nindices_eq)))){ls}⟧)
            (fun _ => rfl)]
          simp only [Inductive.sortType, Inductive.auxParams, Inductive.map, AuxSort.map, Expr.denote]
          have hls_aux : ((I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).auxLevels a' ls) =
              (I.auxSorts a').levels{ls} := rfl
          change (ρ ∘ Atom.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
              (.ind (I.auxSorts a').head (I.auxSorts a').sort ((I.auxSorts a').levels{ls}) _ _) = _
          rw [congrFun hρ.atomsMap (.ind (I.auxSorts a').head (I.auxSorts a').sort ((I.auxSorts a').levels{ls}) _ _)]
          congr 2
          · funext q
            rw [Expr.instSelf_liftSelf_step, Expr.denote_subst]
            dsimp only [stateParamsOf, NestedState.ofAux]
            congr 1; funext p; rw [denote_wkN_append]; simp [Expr.denote]
          · funext i; exact his_t _
        rw [hgen _ rfl hrt _ hidx_eq] at happ
        exact happ
      have hreach_a' := prim_recField_indices_reachable_aux m S hB haux hρ.atomsMap hρ.selfMem hctx hrt δ hreach_m hidxEq
      have hvis_eq : (fun i : Fin ((S (auxIdx a')).sig.nindices (S (auxIdx a')).sort) =>
          ρ[Fin.append (Fin.append vps vfds) δ]⟦(((I.ctors s c).recursive r).indices (i.cast hidxEq)){ls}⟧) =
          (fun i : Fin ((S (auxIdx a')).sig.nindices (S (auxIdx a')).sort) =>
            m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧) := by
        funext i
        have hspec := Classical.choose_spec (hrecIdxNoHere s c r (i.cast hidxEq))
        conv_lhs => rw [hspec]
        rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
      rw [hvis_eq] at hreach_a'
      refine mem_auxFiber.mpr ?_
      rw [hY_eq]
      exact (auxTag_mem_BOf m S).mpr ⟨hreach_a', hinst⟩

/-- Parameter + motive slot vector matching `ι.motivesEnd`. -/
private def pmSlots₀ (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u}) :
    Slots.{u} ι.motivesEnd :=
  Fin.append (Fin.append vps (fun s => vms (.inl s))) (fun a => vms (.inr a))

private def psVar₀ : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 ι.motivesEnd :=
  fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested)

private def msVar₀ : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) 0 ι.motivesEnd
  | .inl s => .var ((Fin.natAdd ι.nparams s).castAdd ι.nnested)
  | .inr a => .var (Fin.natAdd (ι.nparams + ι.nsorts) a)

private theorem pmSlots₀_ps (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) (p : Fin ι.nparams) :
    ε[pmSlots₀ vps vms]⟦psVar₀ p⟧ = vps p := by
  simp [pmSlots₀, psVar₀, Expr.denote, Fin.append_left]

private theorem pmSlots₀_ms (vps : Slots.{u} ι.nparams) (vms : ι.SortIdx → ZFSet.{u})
    (ε : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}) (t : ι.SortIdx) :
    ε[pmSlots₀ vps vms]⟦msVar₀ t⟧ = vms t := by
  cases t <;> simp [pmSlots₀, msVar₀, Expr.denote, Fin.append_left, Fin.append_right]

private theorem reachable_ofTypes_of {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {n k : Nat} {γ : Slots.{u} n} {tys : Fin k → Expr ζ 0 n} {vs : Slots.{u} k}
    (h : ∀ f : Fin k, vs f ∈ ε[γ]⟦tys f⟧) :
    Reachable (· = γ) (Ctx.denote ε ![] (Ctx.ofTypes tys)) (Fin.append γ vs) := by
  refine reachable_of_proj_mem ε (Ctx.ofTypes tys) γ vs (fun i => ?_)
  have hproj : ∀ {m' : Nat} (ts : Fin m' → Expr ζ 0 n) (j : Fin m'),
      (Ctx.ofTypes ts).proj j = (ts j).wkN j.val := by
    intro m' ts j
    induction m' with
    | zero => exact Fin.elim0 j
    | succ m' ih =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [Ctx.ofTypes, Ctx.proj_last]
      · simp only [Ctx.ofTypes, Ctx.proj_castSucc]
        exact ih (fun x => ts x.castSucc) j'
  rw [hproj, denote_wkN_append]
  exact h i

private theorem apps_append {a b : Nat} (f : ZFSet.{u}) (xs : Slots.{u} a) (ys : Slots.{u} b) :
    Aczel.apps f (Fin.append xs ys) = Aczel.apps (Aczel.apps f xs) ys := by
  induction b with
  | zero =>
    have hys : ys = ![] := Subsingleton.elim _ _
    subst hys
    have h1 : Fin.append xs ![] = xs := by funext i; exact Fin.append_left xs ![] i
    rw [h1]; rfl
  | succ b ih =>
    rw [append_snoc_init, Aczel.apps_snoc, ih (Fin.init ys)]
    conv_rhs => rw [← Fin.snoc_init_self ys]
    exact (Aczel.apps_snoc _ _ _).symm

private theorem semTele_pi_append {a b c : Nat} {F : Dom.{u} c}
    {Δ₁ : SemTele.{u} a b} {Δ₂ : SemTele.{u} b c} {γ : Slots.{u} a} :
    SemTele.pi F (Δ₁ ++ Δ₂) γ = SemTele.pi (fun δ => SemTele.pi F Δ₂ δ) Δ₁ γ := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂ _ ih => exact ih

private theorem semTele_app_append {a b c : Nat}
    (Δ₁ : SemTele.{u} a b) (Δ₂ : SemTele.{u} b c) (final : Slots.{u} c) (fn : ZFSet.{u}) :
    SemTele.app (Tele.append Δ₁ Δ₂) final fn =
      SemTele.app Δ₂ final (SemTele.app Δ₁ (fun i => final (i.castLE Δ₂.le)) fn) := by
  induction Δ₂ with
  | nil => rfl
  | snoc Δ₂ _ ih =>
    exact congrArg (fun x => Aczel.app x (final (Fin.last _))) (ih (fun i => final i.castSucc))

private theorem reachable_apps2_mem_of_base {a k₁ k₂ : Nat}
    {reach : Slots.{u} a → Prop}
    {Δ : SemTele.{u} a (a + k₁ + k₂)} {γ : Slots.{u} a}
    {xs : Slots.{u} k₁} {ys : Slots.{u} k₂} {F : Dom.{u} (a + k₁ + k₂)} {fn : ZFSet.{u}}
    (h : Reachable reach Δ (Fin.append (Fin.append γ xs) ys))
    (hf : fn ∈ Δ.pi F γ) :
    Aczel.apps (Aczel.apps fn xs) ys ∈ F (Fin.append (Fin.append γ xs) ys) := by
  have hbase : ∀ v : Fin a, Fin.append (Fin.append γ xs) ys (v.castLE Δ.le) = γ v := fun v => by
    have h1 : v.castLE Δ.le = (v.castAdd k₁).castAdd k₂ := by ext; rfl
    rw [h1, Fin.append_left, Fin.append_left]
  have hmem := Reachable.app_mem_of_base h hbase hf
  have happ : SemTele.app Δ (Fin.append (Fin.append γ xs) ys) fn =
      Aczel.apps (Aczel.apps fn xs) ys := by
    rw [← Tele.append_split (Nat.le_add_right a k₁) Δ]
    dsimp only [Function.uncurry]
    rw [semTele_app_append, SemTele.app_eq_apps, SemTele.app_eq_apps]
    have h1 : (fun f : Fin k₁ => Fin.append (Fin.append γ xs) ys
        ((Fin.natAdd a f).castLE (Δ.split (Nat.le_add_right a k₁) k₂).2.le)) = xs := by
      funext f
      have hc : (Fin.natAdd a f).castLE (Δ.split (Nat.le_add_right a k₁) k₂).2.le =
          (Fin.natAdd a f).castAdd k₂ := by ext; rfl
      rw [hc, Fin.append_left, Fin.append_right]
    have h2 : (fun f : Fin k₂ => Fin.append (Fin.append γ xs) ys (Fin.natAdd (a + k₁) f)) = ys :=
      funext fun f => Fin.append_right _ _ f
    rw [h1, h2]
  rwa [happ] at hmem

/-- Apply a typed primary case function `vmins (.inl s) c` to fields and IHs in `ρ`. -/
private theorem zero_caseFn_prim_apply
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}} {vmin : ZFSet.{u}}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hmin : vmin ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ (.inl s) c⟧)
    {vfds : Slots.{u} (ι.ctors s c).nfields} {vrecFds : Slots.{u} (ι.ctors s c).nrecFields}
    {vihs : Slots.{u} (ι.ctors s c).nrecFields}
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    (hrecs : ∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦(((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
        (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧)
    (hihs : ∀ r, vihs r ∈ SemTele.pi
      (fun δ => Aczel.app
        (Aczel.apps (vms ((ι.ctors s c).recursiveTarget r))
          (fun i => ρ[δ]⟦(((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
        (Aczel.apps (vrecFds r) (fun j => δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))))
      (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls}) (Fin.append vps vfds)) :
    Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrecFds) vihs ∈
      Aczel.app (Aczel.apps (vms (.inl s))
        (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧))
        (ρ (.ctor .here s c ls vps vfds vrecFds)) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let γ₀ := pmSlots₀ vps vms
  rw [Env.allCaseFnType, Realizes.denote.denotes_pi (reach := (· = γ₀)) rfl (fun _ _ => rfl)] at hmin
  have hvps_ρ : ρ[![]] ⊨ vps : I₁.params{ls} := fun p => by
    have hp := hvps p
    change vps p ∈ ρ[vps]⟦((I.params.map (.step .refl)){ls}).get p⟧
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hp
  have hctx_ρ : ρ[![]] ⊨ Fin.append vps vfds : (I₁.params ++ (I₁.ctors s c).ordinaryTele){ls} := fun x => by
    have hx := hctx x
    have hmap : (I₁.params ++ (I₁.ctors s c).ordinaryTele){ls} =
        ((I.params ++ (I.ctors s c).ordinaryTele){ls}).map (.step .refl) := by
      rw [show I₁.params = I.params.map (.step .refl) from rfl,
        show (I₁.ctors s c).ordinaryTele = ((I.ctors s c).ordinaryTele).map (.step .refl) from
          Ctor.ordinaryTele_map (.step .refl) _, ← Ctx.map_append, ← Ctx.map_instL]
    rw [hmap, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hx
  have hFieldReach : Reachable (· = γ₀)
      (Ctx.denote ρ ![] (E₁.allFieldTele .here ls psVar₀ (.inl s) c))
      (Fin.append (Fin.append γ₀ vfds) vrecFds) := by
    rw [Env.allFieldTele_inl]
    exact (reachable_fieldTele_iff (E := E₁) (η := .here) (ls := ls) hvps_ρ
      (pmSlots₀_ps vps vms ρ)).mpr ⟨hctx_ρ, hrecs⟩
  have hIhReach : Reachable (· = Fin.append (Fin.append γ₀ vfds) vrecFds)
      (Ctx.denote ρ ![] (E₁.allIhTele .here ls psVar₀ msVar₀ (.inl s) c))
      (Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs) := by
    rw [Env.allIhTele, Ctor.ihTele]
    refine reachable_ofTypes_of fun r => ?_
    let γ_f := Fin.append (Fin.append γ₀ vfds) vrecFds
    change vihs r ∈ ρ[γ_f]⟦((I₁.ctors s c).recursive r).ihType .here ls
      (fun t => ((msVar₀ t).wkN _).wkN _)
      (Fin.append (CtorSig.fieldParams (ι.ctors s c) psVar₀) (CtorSig.fieldOrdinary (ι.ctors s c)))
      (CtorSig.fieldRecursive (ι.ctors s c) r)⟧
    unfold RecField.ihType
    have hσ_eq : (fun x => ρ[γ_f]⟦Fin.append (CtorSig.fieldParams (ι.ctors s c) psVar₀)
        (CtorSig.fieldOrdinary (ι.ctors s c)) x⟧) = Fin.append vps vfds := by
      funext x; cases x using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, CtorSig.fieldParams, Expr.denote_wkN]
        have h1 : (fun i : Fin ι.motivesEnd => γ_f ((i.castAdd _).castAdd _)) = γ₀ :=
          funext fun i => by simp [γ_f, Fin.append_left]
        simpa [h1] using pmSlots₀_ps vps vms ρ p
      | right f =>
        simp only [Fin.append_right, CtorSig.fieldOrdinary, Expr.denote_wkN, Expr.denote]
        simp [γ_f, Fin.append_left, Fin.append_right]
    unfold Ctx.pi RecField.instantiatedTelescope
    rw [Realizes.denotes_fold_subst (Δsem := Ctx.denote ρ ![] ((((I₁.ctors s c).recursive r).tele){ls}))
      Realizes.denote Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
      _ γ_f (Fin.append vps vfds) rfl hσ_eq
      (leaf := fun d => Aczel.app
        (Aczel.apps (vms ((ι.ctors s c).recursiveTarget r))
          (fun i => ρ[d]⟦((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
        (Aczel.apps (vrecFds r) (fun j => d (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))))
      (fun vals _ => by
        simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, Expr.denote_wkN,
          Expr.denote_applyBound, RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ_eq]
        have hms : ρ[fun v => Fin.append γ_f vals (((v.castAdd _).castAdd _).castAdd _)]⟦msVar₀ ((ι.ctors s c).recursiveTarget r)⟧ =
            vms ((ι.ctors s c).recursiveTarget r) := by
          have h1 : (fun i : Fin ι.motivesEnd => Fin.append γ_f vals (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_f, Fin.append_left]
          rw [h1]; exact pmSlots₀_ms vps vms ρ ((ι.ctors s c).recursiveTarget r)
        have hrec : ρ[fun x => Fin.append γ_f vals (x.castAdd _)]⟦CtorSig.fieldRecursive (ι.ctors s c) r⟧ =
            vrecFds r := by
          simp [CtorSig.fieldRecursive, Expr.denote, γ_f, Fin.append_left, Fin.append_right]
        have hvals_eq : (fun j => Fin.append γ_f vals (Fin.natAdd _ j)) =
            (fun j => Fin.append (Fin.append vps vfds) vals (Fin.natAdd _ j)) :=
          funext fun j => by simp [Fin.append_right]
        rw [hms, hrec, hvals_eq])]
    refine SemTele.mem_pi_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
      (Δ₁ := (((I.ctors s c).recursive r).tele){ls})
      (Δ₂ := ((((I₁.ctors s c).recursive r).tele){ls}))
      (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps vfds)
      (fun j δ => ?_) (fun _ _ happ => happ) (hihs r)
    change _ = ρ[Fin.append (Fin.append vps vfds) δ]⟦(((((I.ctors s c).recursive r).tele).map (.step .refl)){ls}).proj j⟧
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hatoms]
  have hmem' : Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrecFds) vihs ∈
      ρ[Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs]⟦
        E₁.allCaseType .here ls psVar₀ msVar₀ (.inl s) c⟧ := by
    rw [Env.allCaseTele, ctx_denote_append, semTele_pi_append] at hmin
    have h1 := reachable_apps2_mem_of_base (reach := (· = γ₀)) hFieldReach hmin
    have h2 := Reachable.apps_mem_of_base (reach := (· = Fin.append (Fin.append γ₀ vfds) vrecFds))
      hIhReach (fun i => Fin.append_left _ _ i) h1
    simpa [Fin.append_right] using h2
  -- Evaluate `E₁.allCaseType .here ls psVar₀ msVar₀ (.inl s) c`
  let γ_full := Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs
  change _ ∈ ρ[γ_full]⟦E₁.allCaseType .here ls psVar₀ msVar₀ (.inl s) c⟧ at hmem'
  have hms_eval : ρ[γ_full]⟦(((msVar₀ (.inl s)).wkN _).wkN _).wkN _⟧ = vms (.inl s) := by
    rw [denote_wkN_append, denote_wkN_append, denote_wkN_append]; exact pmSlots₀_ms vps vms ρ (.inl s)
  have hps_eval : (fun p => ρ[γ_full]⟦(ι.ctors s c).caseParams psVar₀ p⟧) = vps := by
    funext p; dsimp only [CtorSig.caseParams, CtorSig.fieldParams]
    rw [denote_wkN_append, denote_wkN_append, denote_wkN_append]; exact pmSlots₀_ps vps vms ρ p
  have hfds_eval : (fun f => ρ[γ_full]⟦(ι.ctors s c).caseOrdinary f⟧) = vfds := by
    funext f; dsimp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
    simp [Expr.denote, γ_full, Fin.append_left, Fin.append_right]
  have hrecs_eval : (fun r => ρ[γ_full]⟦(ι.ctors s c).caseRecursive r⟧) = vrecFds := by
    funext r; dsimp only [CtorSig.caseRecursive, CtorSig.fieldRecursive]
    simp [Expr.denote, γ_full, Fin.append_left, Fin.append_right]
  have hti_eval : (fun i => ρ[γ_full]⟦
      ((E₁.get .here).block.ctors s c).targetIndex ls ((ι.ctors s c).caseParams psVar₀)
        ((ι.ctors s c).caseOrdinary) i⟧) =
      (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) := by
    funext i
    change ρ[γ_full]⟦(I₁.ctors s c).targetIndex ls ((ι.ctors s c).caseParams psVar₀) ((ι.ctors s c).caseOrdinary) i⟧ = _
    simp only [Ctor.targetIndex, I₁, Inductive.map, Ctor.map, ← Expr.map_instL,
      Expr.denote_subst, Expr.denote_map (.step .refl) hatoms]
    congr 1; funext x; cases x using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]; exact congrFun hps_eval p
    | right f => rw [Fin.append_right, Fin.append_right]; exact congrFun hfds_eval f
  dsimp only [Env.allCaseType, Inductive.caseType, Inductive.motiveResult] at hmem'
  simp only [Expr.denote, Expr.denote_apps, hms_eval, hps_eval, hfds_eval, hrecs_eval, hti_eval] at hmem'
  exact hmem'

/-- Apply a typed auxiliary case function `vmins (.inr a) c` to fields and IHs in `ρ`. -/
private theorem zero_caseFn_aux_apply
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    {vms : ι.SortIdx → ZFSet.{u}} {vmin : ZFSet.{u}}
    {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    (hmin : vmin ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ (.inr a) c⟧)
    {vfds : Slots.{u} (ι.auxCtors a c).ctorNfields}
    {vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields}
    {vihs : Slots.{u} (ι.auxCtors a c).nIhs}
    (hctx_a :
      let aux := I.auxSorts a
      let I_a := (E₀.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let ls_a := aux.levels{ls}
      let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a})
    (hrec_a :
      let aux := I.auxSorts a
      let I_a := (E₀.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      let ls_a := aux.levels{ls}
      let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
      ∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧)
    (hihs : ∀ f, vihs f ∈ SemTele.pi
      (fun δ => Aczel.app
        (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
          (fun i => ρ[δ]⟦(((I.auxSorts a).ctors c).ihIndices f i){ls}⟧))
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
          (fun j => δ (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))))
      (Ctx.denote ρ ![] (((I.auxSorts a).ctors c).ihTele f){ls})
      (Fin.append (Fin.append vps vfds) vrecFds)) :
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let ls_a := aux.levels{ls}
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
    Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrecFds) vihs ∈
      Aczel.app (Aczel.apps (vms (.inr a))
        (fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧))
        (m.atoms (.ctor aux.head aux.sort c' ls_a vps_a
          (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
          (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)))) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let ls_a := aux.levels{ls}
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  let γ₀ := pmSlots₀ vps vms
  rw [Env.allCaseFnType, Realizes.denote.denotes_pi (reach := (· = γ₀)) rfl (fun _ _ => rfl)] at hmin
  have hblk_a : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) := by
    have h1 := Env.get_map (E₁ := E₀) (E₂ := E₁) (Env.Prefix.step .refl) aux.head
    exact (congrArg Entry.block h1).trans (Entry.block_map _ _)
  have hvps_a : ρ[![]] ⊨ vps_a : (E₁.get (.there aux.head)).block.params{ls_a} := by
    rw [hblk_a]
    dsimp only at hctx_a
    rw [Ctx.instL_append, SemCtx.append_iff] at hctx_a
    intro q
    change vps_a q ∈ ρ[vps_a]⟦((I_a.params.map (.step .refl)){ls_a}).get q⟧
    rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hctx_a.1 q
  have hctx_a_ρ : ρ[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
      ((E₁.get (.there aux.head)).block.params ++ ((E₁.get (.there aux.head)).block.ctors aux.sort c').ordinaryTele){ls_a} := by
    rw [hblk_a]
    intro x
    have hx := hctx_a x
    have hmap : ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).params ++
        ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele){ls_a} =
        ((I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a}).map (.step .refl) := by
      rw [show (I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).params = I_a.params.map (.step .refl) from rfl,
        show ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele =
          ((I_a.ctors aux.sort c').ordinaryTele).map (.step .refl) from Ctor.ordinaryTele_map (.step .refl) _,
        ← Ctx.map_append, ← Ctx.map_instL]
    rw [hmap, Ctx.get_map, Expr.denote_map (.step .refl) hatoms]
    exact hx
  have hrec_a_ρ : ∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
      ρ[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
        (((E₁.get (.there aux.head)).block.ctors aux.sort c').recursive r).instantiatedType
          (E₁.get (.there aux.head)).block (.there aux.head) ls_a
          (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    rw [hblk_a]
    have hr := hrec_a r
    have hmap : (((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort c').recursive r).instantiatedType
        (I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) (.there aux.head) ls_a (fun p => .var (p.castAdd _)) Subst.id =
        (((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id).map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
      rw [RecField.instantiatedType_map]; rfl
    rw [hmap, Expr.denote_map (.step .refl) hatoms]
    exact hr
  have hFieldReach : Reachable (· = γ₀)
      (Ctx.denote ρ ![] (E₁.allFieldTele .here ls psVar₀ (.inr a) c))
      (Fin.append (Fin.append γ₀ vfds) vrecFds) := by
    have hgen_ft : ∀ (k₁ k₂ : Nat) (hk₁ : (aux.containerSig.ctors aux.sort c').nfields = k₁)
        (hk₂ : (aux.containerSig.ctors aux.sort c').nrecFields = k₂)
        (vf : Slots.{u} k₁) (vr : Slots.{u} k₂),
        ρ[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hk₁)) :
          ((E₁.get (.there aux.head)).block.params ++ ((E₁.get (.there aux.head)).block.ctors aux.sort c').ordinaryTele){ls_a} →
        (∀ r, vr (r.cast hk₂) ∈ ρ[Fin.append vps_a (fun f => vf (f.cast hk₁))]⟦
          (((E₁.get (.there aux.head)).block.ctors aux.sort c').recursive r).instantiatedType
            (E₁.get (.there aux.head)).block (.there aux.head) ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
        Reachable (· = γ₀)
          (Ctx.denote ρ ![] (Tele.castEnd (b' := ι.motivesEnd + k₁ + k₂) (by rw [hk₁, hk₂])
            (((E₁.get (.there aux.head)).block.ctors aux.sort c').fieldTele
              (E₁.get (.there aux.head)).block (.there aux.head) (I₁.auxLevels a ls) (I₁.auxParams .here a ls psVar₀))))
          (Fin.append (Fin.append γ₀ vf) vr) := by
      rintro _ _ rfl rfl vf vr h1 h2
      rw [Tele.castEnd_rfl]
      have hpsa : ∀ q, ρ[γ₀]⟦I₁.auxParams .here a ls psVar₀ q⟧ = vps_a q := fun q => by
        simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step,
          Expr.denote_subst, vps_a]
        congr 1; funext p; exact pmSlots₀_ps vps vms ρ p
      have hlsa : I₁.auxLevels a ls = ls_a := rfl
      rw [hlsa]
      exact (reachable_fieldTele_iff (E := E₁) (η := .there aux.head) (ls := ls_a) hvps_a hpsa).mpr ⟨h1, h2⟩
    exact hgen_ft _ _ (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 vfds vrecFds hctx_a_ρ hrec_a_ρ
  have hIhReach : Reachable (· = Fin.append (Fin.append γ₀ vfds) vrecFds)
      (Ctx.denote ρ ![] (E₁.allIhTele .here ls psVar₀ msVar₀ (.inr a) c))
      (Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs) := by
    unfold Env.allIhTele
    refine reachable_ofTypes_of fun f => ?_
    let γ_f := Fin.append (Fin.append γ₀ vfds) vrecFds
    let σF : Subst (ζ₀.snoc (.inductive ι)) 0
        (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
        (ι.motivesEnd + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :=
      Fin.append (Fin.append (AuxCtorSig.fieldParams (ι.auxCtors a c) psVar₀)
        (AuxCtorSig.fieldOrdinary (ι.auxCtors a c))) (AuxCtorSig.fieldRecursive (ι.auxCtors a c))
    change vihs f ∈ ρ[γ_f]⟦((I₁.auxSorts a).ctors c).ihType .here ls psVar₀ msVar₀ f⟧
    unfold AuxCtor.ihType AuxCtor.ihTypeWith
    have hσF_eq : (fun x => ρ[γ_f]⟦σF x⟧) = Fin.append (Fin.append vps vfds) vrecFds := by
      funext x; cases x using Fin.addCases with
      | right r =>
        simp only [σF, Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote]
        simp [γ_f, Fin.append_right]
      | left x0 =>
        cases x0 using Fin.addCases with
        | left p =>
          simp only [σF, Fin.append_left, AuxCtorSig.fieldParams, Expr.denote_wkN]
          have h1 : (fun i : Fin ι.motivesEnd => γ_f ((i.castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_f, Fin.append_left]
          simpa [h1] using pmSlots₀_ps vps vms ρ p
        | right fd =>
          simp only [σF, Fin.append_left, Fin.append_right, AuxCtorSig.fieldOrdinary, Expr.denote_wkN, Expr.denote]
          simp [γ_f, Fin.append_left, Fin.append_right]
    have htele_eq : ((((I₁.auxSorts a).ctors c).ihTele f).instSelf .here){ls} =
        ((aux.ctors c).ihTele f){ls} := by
      have hcc : ∀ {k₁ k₂} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels k₁ k₂),
          (Δ.mapHead ((Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here = Δ := by
        intro k₁ k₂ Δ; induction Δ with
        | nil => rfl
        | snoc Δ t ih => exact congrArg₂ Tele.snoc ih (Expr.instSelf_liftSelf_step t)
      simpa [I₁, Inductive.map, AuxSort.map, AuxCtor.map] using congrArg (InstLevel.inst ls) (hcc ((aux.ctors c).ihTele f))
    unfold Ctx.pi AuxCtor.instantiatedIhTele
    rw [htele_eq, Realizes.denotes_fold_subst (Δsem := Ctx.denote ρ ![] (((aux.ctors c).ihTele f){ls}))
      Realizes.denote Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
      _ γ_f (Fin.append (Fin.append vps vfds) vrecFds) rfl hσF_eq
      (leaf := fun d => Aczel.app
        (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
          (fun i => ρ[d]⟦((aux.ctors c).ihIndices f i){ls}⟧))
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
          (fun j => d (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))))
      (fun vals _ => by
        simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, Expr.denote_wkN,
          Expr.denote_applyBound, AuxCtor.instantiatedIhIndices, Expr.denote_substLiftN_append]
        have hms : ρ[fun v => Fin.append γ_f vals (((v.castAdd _).castAdd _).castAdd _)]⟦msVar₀ ((ι.auxCtors a c).ihTarget f)⟧ =
            vms ((ι.auxCtors a c).ihTarget f) := by
          have h1 : (fun i : Fin ι.motivesEnd => Fin.append γ_f vals (((i.castAdd _).castAdd _).castAdd _)) = γ₀ :=
            funext fun i => by simp [γ_f, Fin.append_left]
          rw [h1]; exact pmSlots₀_ms vps vms ρ ((ι.auxCtors a c).ihTarget f)
        have hfld : ρ[fun x => Fin.append γ_f vals (x.castAdd _)]⟦
            Fin.append (AuxCtorSig.fieldOrdinary (ι.auxCtors a c)) (AuxCtorSig.fieldRecursive (ι.auxCtors a c))
              ((ι.auxCtors a c).ihFieldPos f)⟧ =
            Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) := by
          have hbase : (fun x => Fin.append γ_f vals (x.castAdd ((ι.auxCtors a c).ihArity f))) = γ_f :=
            funext fun x => Fin.append_left γ_f vals x
          rw [hbase]
          cases (ι.auxCtors a c).ihFieldPos f using Fin.addCases with
          | left fd =>
            simp only [Fin.append_left, AuxCtorSig.fieldOrdinary, Expr.denote_wkN, Expr.denote]
            simp [γ_f, Fin.append_left, Fin.append_right]
          | right r =>
            simp only [Fin.append_right, AuxCtorSig.fieldRecursive, Expr.denote]
            simp [γ_f, Fin.append_right]
        have hvals_eq : (fun j => Fin.append γ_f vals (Fin.natAdd _ j)) =
            (fun j => Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vals (Fin.natAdd _ j)) :=
          funext fun j => by simp [Fin.append_right]
        have hidx_self : (fun i => ρ[Fin.append (fun x => ρ[γ_f]⟦σF x⟧) vals]⟦
            ((((I₁.auxSorts a).ctors c).ihIndices f i).instSelf .here){ls}⟧) =
            (fun i => ρ[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vals]⟦
              ((aux.ctors c).ihIndices f i){ls}⟧) := by
          rw [hσF_eq]
          funext i
          simp only [I₁, aux, Inductive.map, AuxSort.map, AuxCtor.map, Expr.instSelf_liftSelf_step]
        rw [hms, hfld, hvals_eq]
        exact congrArg (fun idx => Aczel.app (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f)) idx) _) hidx_self)]
    exact hihs f
  have hmem' : Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrecFds) vihs ∈
      ρ[Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs]⟦
        E₁.allCaseType .here ls psVar₀ msVar₀ (.inr a) c⟧ := by
    rw [Env.allCaseTele, ctx_denote_append, semTele_pi_append] at hmin
    have h1 := reachable_apps2_mem_of_base (reach := (· = γ₀)) hFieldReach hmin
    have h2 := Reachable.apps_mem_of_base (reach := (· = Fin.append (Fin.append γ₀ vfds) vrecFds))
      hIhReach (fun i => Fin.append_left _ _ i) h1
    simpa [Fin.append_right] using h2
  -- Evaluate `E₁.allCaseType .here ls psVar₀ msVar₀ (.inr a) c`
  let γ_full := Fin.append (Fin.append (Fin.append γ₀ vfds) vrecFds) vihs
  change _ ∈ ρ[γ_full]⟦E₁.allCaseType .here ls psVar₀ msVar₀ (.inr a) c⟧ at hmem'
  have hps_eval : (fun p => ρ[γ_full]⟦(ι.auxCtors a c).caseParams psVar₀ p⟧) = vps := by
    funext p; dsimp only [AuxCtorSig.caseParams, AuxCtorSig.fieldParams]
    rw [denote_wkN_append, denote_wkN_append, denote_wkN_append]; exact pmSlots₀_ps vps vms ρ p
  have hpsa_eval : (fun q => ρ[γ_full]⟦(E₁.get .here).block.auxParams .here a ls ((ι.auxCtors a c).caseParams psVar₀) q⟧) = vps_a := by
    funext q; change ρ[γ_full]⟦I₁.auxParams .here a ls ((ι.auxCtors a c).caseParams psVar₀) q⟧ = vps_a q
    simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step,
      Expr.denote_subst, hps_eval, vps_a, aux]
  have hfds_eval : (fun f : Fin (aux.containerSig.ctors aux.sort c').nfields =>
      ρ[γ_full]⟦(ι.auxCtors a c).caseOrdinary (f.cast (aux.ctorArity_eq c).1)⟧) =
      (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) := by
    funext f; dsimp only [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]
    simp [Expr.denote, γ_full, Fin.append_left, Fin.append_right]
  have hrecs_eval : (fun r : Fin (aux.containerSig.ctors aux.sort c').nrecFields =>
      ρ[γ_full]⟦(ι.auxCtors a c).caseRecursive (r.cast (aux.ctorArity_eq c).2)⟧) =
      (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2)) := by
    funext r; dsimp only [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive]
    simp [Expr.denote, γ_full, Fin.append_left, Fin.append_right]
  have hms_eval : ρ[γ_full]⟦(((msVar₀ (.inr a)).wkN _).wkN _).wkN _⟧ = vms (.inr a) := by
    rw [denote_wkN_append, denote_wkN_append, denote_wkN_append]; exact pmSlots₀_ms vps vms ρ (.inr a)
  dsimp only [Env.allCaseType, Inductive.motiveResult, Inductive.auxCtorTerm] at hmem'
  simp only [Expr.denote, Expr.denote_apps, hms_eval, hpsa_eval] at hmem'
  change Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrecFds) vihs ∈
    Aczel.app (Aczel.apps (vms (.inr a)) fun i =>
      ρ[γ_full]⟦E₁.allTargetIndex .here ls ((ι.auxCtors a c).caseParams psVar₀) (.inr a) c (ι.auxCtors a c).caseOrdinary i⟧)
      (ρ (.ctor (.there aux.head) aux.sort c' ls_a vps_a
        (fun f => ρ[γ_full]⟦(ι.auxCtors a c).caseOrdinary (f.cast (aux.ctorArity_eq c).1)⟧)
        (fun r => ρ[γ_full]⟦(ι.auxCtors a c).caseRecursive (r.cast (aux.ctorArity_eq c).2)⟧))) at hmem'
  rw [hfds_eval, hrecs_eval] at hmem'
  have hctor_at : ρ (.ctor (.there aux.head) aux.sort c' ls_a vps_a
      (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
      (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))) =
      m.atoms (.ctor aux.head aux.sort c' ls_a vps_a
        (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
        (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))) :=
    congrFun hatoms (.ctor aux.head aux.sort c' ls_a vps_a _ _)
  have hti_eval : (fun i : Fin (ι.auxNindices a) =>
      ρ[γ_full]⟦E₁.allTargetIndex .here ls ((ι.auxCtors a c).caseParams psVar₀) (.inr a) c (ι.auxCtors a c).caseOrdinary i⟧) =
      (fun i : Fin (ι.auxNindices a) =>
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧) := by
    funext i
    dsimp only [Env.allTargetIndex]
    change ρ[γ_full]⟦((E₁.get (.there aux.head)).block.ctors aux.sort c').targetIndex
      ls_a (fun q => I₁.auxParams .here a ls ((ι.auxCtors a c).caseParams psVar₀) q)
      (fun f => (ι.auxCtors a c).caseOrdinary (f.cast (aux.ctorArity_eq c).1))
      (i.cast aux.nindices_eq.symm)⟧ = _
    rw [hblk_a]
    dsimp only [Ctor.targetIndex, Inductive.map, Ctor.map]
    rw [Expr.denote_subst, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms]
    congr 1; funext x; cases x using Fin.addCases with
    | left q => rw [Fin.append_left, Fin.append_left]; exact congrFun hpsa_eval q
    | right f => rw [Fin.append_right, Fin.append_right]; exact congrFun hfds_eval f
  rw [hctor_at, hti_eval] at hmem'
  exact hmem'

/-- Applying a typed motive `vms t` at `l.eval ![] = 0` yields a set in `truth`. -/
private theorem zero_motive_mem_truth
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} (hl0 : l.eval ![] = 0)
    {vps : Slots.{u} ι.nparams}
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    {t : ι.SortIdx} {vm : ZFSet.{u}}
    (hm : vm ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vis : Slots.{u} (ι.allNindices t)} {v : ZFSet.{u}}
    (hvis : Reachable (· = vps) (Ctx.denote ρ ![] ((E₀.snoc (.inductive I)).allIndexTele .here ls t .var))
      (Fin.append vps vis))
    (hv : v ∈ ρ[Fin.append vps vis]⟦(I.map (.step .refl)).sortType .here t ls
      (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧) :
    Aczel.app (Aczel.apps vm vis) v ∈ truth := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  dsimp only [Env.allMotiveType, Env.allMotiveTele, Ctx.pi] at hm
  rw [Realizes.denote.denotes_pi (reach := (· = vps)) rfl (fun _ _ => rfl)] at hm
  have hmem := Reachable.apps_mem_of_base (reach := (· = vps)) hvis (fun p => Fin.append_left _ _ p) hm
  simp only [Fin.append_right, Expr.denote] at hmem
  have hv' : v ∈ ρ[Fin.append vps vis]⟦I₁.sortType .here t ls
      (fun p => (Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := 0) p).wkN (ι.allNindices t))
      (fun i => Expr.var ⟨ι.nparams + i.val, by omega⟩)⟧ := by
    have hps_eq : (fun p : Fin ι.nparams => (Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := 0) p).wkN (ι.allNindices t)) =
        (fun p : Fin ι.nparams => Expr.var (p.castAdd (ι.allNindices t))) := funext fun p => by simp
    have his_eq : (fun i : Fin (ι.allNindices t) =>
        (Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := 0) ⟨ι.nparams + i.val, by omega⟩ : Expr _ 0 (ι.nparams + ι.allNindices t))) =
        (fun i : Fin (ι.allNindices t) => Expr.var (Fin.natAdd ι.nparams i)) := funext fun i => rfl
    rw [hps_eq, his_eq]; exact hv
  change v ∈ ρ[Fin.append vps vis]⟦((E₀.snoc (.inductive I)).get .here).block.sortType .here t ls
      (fun p => (Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := 0) p).wkN (ι.allNindices t))
      (fun i => Expr.var ⟨ι.nparams + i.val, by omega⟩)⟧ at hv'
  have happ := Aczel.app_mem hmem hv'
  rw [app_map hv', hl0] at happ
  exact happ

private theorem ctx_substN_id {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN Expr.var k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change Tele.snoc (Ctx.substN Expr.var k Δ) (t.subst (Subst.liftN Subst.id k)) = Tele.snoc Δ t
    rw [ih, Subst.liftN_id, Expr.subst_id]

include hE₀ in
/-- Extract container-level field typing, target indices, and constructor equality from
an `AuxStepPred` witness at state `S k`. -/
private theorem auxStepPred_to_ctor_raw
    {ls : Fin ι.nlevels → Level 0} {vps : Slots.{u} ι.nparams}
    {X X_top U : ZFSet.{u}} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps X_top ρ)
    (hX : X ⊆ X_top) (hU : U ⊆ BOf m S ρ ls vps)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {k : Fin nStates}
    {vis : Slots.{u} ((S k).sig.nindices (S k).sort)} {v : ZFSet.{u}}
    {c : Fin ((S k).sig.nctors (S k).sort)}
    {vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields}
    {vrecFds : Slots.{u} ((S k).sig.ctors (S k).sort c).nrecFields}
    (hord :
      let hv := hvalid k
      ∀ (fd : Fin ((S k).sig.ctors (S k).sort c).nfields),
        let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
          Fin.append vps (fun prev => vfds (prev.castLE (Nat.le_of_lt fd.isLt)))
        (∀ (hf : (hv.ctors c).isChild fd = false),
          vfds fd ∈ m.atoms[γ_fd]⟦(Classical.choose ((hv.ctors c).ordNonChild fd hf)){ls}⟧) ∧
        (∀ (ht : (hv.ctors c).isChild fd = true),
          let pf := (hv.ctors c).ordChild fd ht
          vfds fd ∈ SemTele.pi
            (fun δ =>
              match htgt : pf.target with
              | .inl s' => sortOf X s' (fun i => m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
              | .inr k' => auxFiber S U k' (fun i => m.atoms[δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
            (Ctx.denote m.atoms ![] pf.tele{ls}) γ_fd))
    (hrec :
      let hv := hvalid k
      ∀ (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields),
        let k' := (hv.ctors c).recTargetIdx r
        have hidxEq : (S k').sig.nindices (S k').sort =
            (S k).sig.allNindices (((S k).sig.ctors (S k).sort c).recursiveTarget r) :=
          ((hv.ctors c).recTargetMatch r).nindices_eq.trans ((S k).fam_nindices _)
        vrecFds r ∈ SemTele.pi
          (fun δ => auxFiber S U k'
            (fun i => m.atoms[δ]⟦(Classical.choose ((hv.ctors c).recIdxNoHere r (i.cast hidxEq))){ls}⟧))
          (Ctx.denote m.atoms ![]
            (ctxOfProjs (fun j => Classical.choose ((hv.ctors c).recTeleNoHere r j))){ls})
          (Fin.append vps vfds))
    (hvis :
      let hv := hvalid k
      ∀ i : Fin ((S k).sig.nindices (S k).sort),
        vis i = m.atoms[Fin.append vps vfds]⟦(Classical.choose ((hv.ctors c).targetNoHere i)){ls}⟧)
    (hv_eq : v = (if ((E₀.get (S k).head).block.level{(S k).levels}){ls}.eval ![] = 0 then ∅
                  else entryValue (tagOf (S k).sort c) (packFin vfds (tuple vrecFds)))) :
    let st := S k
    let I_st := (E₀.get st.head).block
    let ls_st := st.levels{ls}
    let vps_st := stateParamsOf ρ ls vps st
    (m.atoms[![]] ⊨ Fin.append vps_st vfds : (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){ls_st}) ∧
    (∀ r, vrecFds r ∈ m.atoms[Fin.append vps_st vfds]⟦
      ((I_st.ctors st.sort c).recursive r).instantiatedType I_st st.head ls_st
        (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
    (∀ i : Fin (st.sig.nindices st.sort),
      vis i = m.atoms[Fin.append vps_st vfds]⟦((I_st.ctors st.sort c).targetIndices i){ls_st}⟧) ∧
    v = m.atoms (.ctor st.head st.sort c ls_st vps_st vfds vrecFds) := by
  let st := S k
  let hv := hvalid k
  let hc := hv.ctors c
  let I_st := (E₀.get st.head).block
  let ls_st := st.levels{ls}
  let vps_st := stateParamsOf ρ ls vps st
  have hsp : m.atoms[![]] ⊨ vps_st : I_st.params{ls_st} :=
    stateParamsOf_semCtx m S hvalid hρ hvps k
  -- Step A: Container ordinary-field typing by induction on field prefix
  have hord_aux : ∀ (j : Nat) (hj : j ≤ (st.sig.ctors st.sort c).nfields),
      m.atoms[![]] ⊨ Fin.append vps_st (fun prev : Fin j => vfds (prev.castLE hj)) :
        (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux j hj){ls_st} := by
    intro j hj
    induction j with
    | zero =>
      rw [Ctx.instL_append, SemCtx.append_iff]
      refine ⟨fun q => by simpa [Fin.append_left] using hsp q, fun f => f.elim0⟩
    | succ j ih =>
      have hj_le : j ≤ (st.sig.ctors st.sort c).nfields := Nat.le_of_succ_le hj
      have hprev := ih hj_le
      have hfd_lt : j < (st.sig.ctors st.sort c).nfields := hj
      let fd : Fin (st.sig.ctors st.sort c).nfields := ⟨j, hfd_lt⟩
      let γ_fd : Slots.{u} (ι.nparams + j) := Fin.append vps (fun prev => vfds (prev.castLE hj_le))
      have hctx_fd : ρ[![]] ⊨ γ_fd : (st.ctorOrdCtx c j hj_le){ls} :=
        (ctorOrdCtx_sem_iff m S hvalid hρ hvps k c j hj_le (fun prev => vfds (prev.castLE hj_le))).mpr hprev
      have hmem_fd : vfds fd ∈ m.atoms[Fin.append vps_st (fun prev : Fin j => vfds (prev.castLE hj_le))]⟦
          ((I_st.ctors st.sort c).ordinary fd).type{ls_st}⟧ := by
        rw [← denote_substParams_of m hρ st (((I_st.ctors st.sort c).ordinary fd).type)
          (fun prev => vfds (prev.castLE hj_le))]
        cases hch : hc.isChild fd with
        | false =>
          obtain ⟨hEq, _⟩ := Classical.choose_spec (hc.ordNonChild fd hch)
          have hty := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem (hEq.instLevel ls) γ_fd hctx_fd
          rw [hty, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
          exact (hord fd).1 hch
        | true =>
          let pf := hc.ordChild fd hch
          have hty := typeEq_noRec_denote m hρ.atomsMap hρ.selfMem (TypeEqR.instLevel ls pf.conv) γ_fd hctx_fd
          rw [hty, Ctx.pi_instL, Realizes.denote.denotes_pi (reach := (· = γ_fd)) rfl (fun _ _ => rfl)]
          have hpf_mem := (hord fd).2 hch
          refine SemTele.mem_pi_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
            (Δ₁ := pf.tele{ls}) (Δ₂ := (pf.tele.map (.step .refl)){ls})
            (γ₁ := γ_fd) (γ₂ := γ_fd)
            (fun i δ => by
              rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
                Expr.denote_map (.step .refl) hρ.atomsMap])
            (fun δ _ happ => ?_) hpf_mem
          split at happ
          · rename_i s' htgt
            rw [sortExpr_eq_inl S htgt]
            simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
            have hps_eq : (fun p : Fin ι.nparams =>
                ρ[Fin.append γ_fd δ]⟦(Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
                  (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity))){ls}⟧) = vps := by
              funext p
              have hp : (⟨p.val, by omega⟩ : Var (ι.nparams + fd.val + pf.arity)) =
                  (p.castAdd fd.val).castAdd pf.arity := by ext; rfl
              simp [hp, Expr.denote, γ_fd]
              exact Fin.append_left _ _ p
            have his_eq : (fun i : Fin (ι.nindices s') =>
                ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
                (fun i : Fin (ι.nindices s') =>
                  m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
              funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
            have hls_eq : InstLevel.inst ls (Level.param : Param ι.nlevels → Level ι.nlevels) = ls := by
              funext p; rfl
            rw [hps_eq, his_eq, hls_eq, hρ.atTuple]
            exact sortOf_mono hX s' _ happ
          · rename_i k' htgt
            rw [sortExpr_eq_inr S htgt]
            have hmemB := hU (mem_auxFiber.mp happ)
            have hv_inst := ((auxTag_mem_BOf m S).mp hmemB).2
            simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
            have hps_eq : (fun q => ρ[Fin.append γ_fd δ]⟦(((S k').params q).wkN fd.val |>.wkN pf.arity){ls}⟧) =
                stateParams S ρ ls vps k' := by
              funext q
              rw [denote_wkN_instL_append, denote_wkN_instL_append]
              rfl
            have his_eq : (fun i : Fin ((S k').sig.nindices (S k').sort) =>
                ρ[Fin.append γ_fd δ]⟦((pf.indices (i.cast (by rw [htgt]; rfl))).map (.step .refl)){ls}⟧) =
                (fun i : Fin ((S k').sig.nindices (S k').sort) =>
                  m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) := by
              funext i; rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
            have hat : ρ (.ind (.there (S k').head) (S k').sort ((S k').levels{ls})
                (stateParams S ρ ls vps k')
                (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)) =
                InstOf m S ρ ls vps k'
                  (fun i => m.atoms[Fin.append γ_fd δ]⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧) :=
              congrFun hρ.atomsMap (.ind (S k').head (S k').sort ((S k').levels{ls}) _ _)
            rw [hps_eq, his_eq, hat]
            exact hv_inst
      rw [Ctx.instL_append, SemCtx.append_iff] at hprev ⊢
      refine ⟨hsp, fun f => ?_⟩
      cases f using Fin.lastCases with
      | last =>
        rw [← Ctx.proj_instL]
        have hinit : (fun g : Fin j => (fun x : Fin (j + 1) => vfds (x.castLE hj)) (g.castLE (Nat.le_succ j))) =
            fun prev : Fin j => vfds (prev.castLE hj_le) := rfl
        have hlast_eq : (fun x : Fin (j + 1) => vfds (x.castLE hj)) (Fin.last j) = vfds fd := rfl
        simpa [Ctor.ordinaryTeleAux, Ctx.proj_last, hinit, hlast_eq] using hmem_fd
      | cast f =>
        have hf := hprev.2 f
        rw [← Ctx.proj_instL] at hf ⊢
        simpa [Ctor.ordinaryTeleAux, Ctx.proj_castSucc] using hf
  have hctx_st : m.atoms[![]] ⊨ Fin.append vps_st vfds :
      (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){ls_st} := by
    have h0 := hord_aux (st.sig.ctors st.sort c).nfields le_rfl
    have hvf : (fun prev : Fin (st.sig.ctors st.sort c).nfields => vfds (prev.castLE le_rfl)) = vfds := by
      funext prev; rfl
    rwa [hvf] at h0
  -- Step B: Container recursive-field typing
  have hrec_st : ∀ r : Fin (st.sig.ctors st.sort c).nrecFields,
      vrecFds r ∈ m.atoms[Fin.append vps_st vfds]⟦
        ((I_st.ctors st.sort c).recursive r).instantiatedType I_st st.head ls_st
          (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    let k' := hc.recTargetIdx r
    have hmatch : NestedRecTargetMatches S st c r k' := hc.recTargetMatch r
    have hidxEq : (S k').sig.nindices (S k').sort =
        st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r) :=
      hmatch.nindices_eq.trans (st.fam_nindices _)
    rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
      Realizes.denote.denotes_pi (reach := (· = Fin.append vps_st vfds)) rfl (fun _ _ => rfl)]
    refine SemTele.mem_pi_of_proj_eq_reachable (ε₁ := m.atoms) (ε₂ := m.atoms)
      (Δ₁ := (recTele₀ S hvalid k c r){ls})
      (Δ₂ := (((I_st.ctors st.sort c).recursive r).tele){ls_st})
      (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps_st vfds)
      (recTele₀_proj_eq_of_zero m S hvalid hρ hvps k c r vfds hctx_st)
      (fun δ hreach_zero happ => ?_) (hrec r)
    have hreach_real := (recTele₀_reachable_iff m S hvalid hρ hvps k c r vfds hctx_st δ).mpr hreach_zero
    have hmemB : auxTag S k'
        (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hc.recIdxNoHere r (i.cast hidxEq))){ls}⟧)
        (Aczel.apps (vrecFds r) δ) ∈ BOf m S ρ ls vps :=
      hU (mem_auxFiber.mp happ)
    have hv_inst := ((auxTag_mem_BOf m S).mp hmemB).2
    have hidx_den_all : ∀ i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r)),
        m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hc.recIdxNoHere r i)){ls}⟧ =
        m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
          ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){ls_st}⟧ :=
      fun i => recIdxNoHere_denote_eq m S hvalid hρ hvps k c r vfds hctx_st δ hreach_real i
    have hgen_t : ∀ (t : st.sig.SortIdx) (hrt : (st.sig.ctors st.sort c).recursiveTarget r = t),
        Aczel.apps (vrecFds r) δ ∈ m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
          I_st.sortType st.head t ls_st
            (fun p => ((Expr.var (p.castAdd _)).wkN _))
            (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ := by
      intro t hrt
      cases t with
      | inl s₁ =>
        have hmatch' : StateEqNoRec E₀ I (S k') ⟨st.sig, st.head, s₁, st.levels, st.params⟩ := by
          simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch
        have hinst_eq := InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hc.recIdxNoHere r (i.cast hidxEq))){ls}⟧)
          (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            (((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)
          (fun i => hidx_den_all (i.cast hidxEq))
        rw [hinst_eq] at hv_inst
        have hsort_val : m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            I_st.sortType st.head (.inl s₁) ls_st
              (fun p => ((Expr.var (p.castAdd _)).wkN _))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ =
            m.atoms (.ind st.head s₁ ls_st vps_st
              (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
                (((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)) := by
          simp only [Inductive.sortType, Expr.denote]
          congr 2; funext p; rw [denote_wkN_append]; simp [Expr.denote]
        rw [hsort_val]; exact hv_inst
      | inr a₁ =>
        let aux₁ := I_st.auxSorts a₁
        have hmatch' : StateEqNoRec E₀ I (S k') ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
            fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩ := by
          simpa [NestedRecTargetMatches, NestedState.fam, hrt] using hmatch
        have hinst_eq := InstOf_eq_of_stateEqNoRec m S hρ hvps hmatch'
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hc.recIdxNoHere r (i.cast hidxEq))){ls}⟧)
          (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            (((((I_st.ctors st.sort c).recursive r).indices ((i.cast aux₁.nindices_eq).cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)
          (fun i => hidx_den_all (i.cast hidxEq))
        rw [hinst_eq] at hv_inst
        have hps_a : stateParamsOf ρ ls vps
            (⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
              fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩ :
              NestedState E₀ I) =
            fun q => m.atoms[vps_st]⟦((aux₁.params q).instSelf st.head){ls_st}⟧ := by
          funext q
          dsimp only [stateParamsOf]
          rw [Expr.instL_subst, Expr.denote_subst, Expr.instL_instL, ← Expr.map_instL,
            Expr.denote_map (.step .refl) hρ.atomsMap]
          rfl
        have hls_a : (I_st.auxLevels a₁ st.levels){ls} = I_st.auxLevels a₁ ls_st := by
          funext j; exact Level.inst_inst st.levels ls (aux₁.levels j)
        have hsort_val : m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
            I_st.sortType st.head (.inr a₁) ls_st
              (fun p => ((Expr.var (p.castAdd _)).wkN _))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices (i.cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧ =
            m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ ls_st)
              (fun q => m.atoms[vps_st]⟦((aux₁.params q).instSelf st.head){ls_st}⟧)
              (fun i => m.atoms[Fin.append (Fin.append vps_st vfds) δ]⟦
                (((((I_st.ctors st.sort c).recursive r).indices ((i.cast aux₁.nindices_eq).cast (congrArg st.sig.allNindices hrt.symm))).instSelf st.head){ls_st})⟧)) := by
          simp only [Inductive.sortType, Inductive.auxParams, Expr.denote]
          congr 2
          · funext q
            rw [Expr.denote_subst]
            congr 1; funext p; rw [denote_wkN_append]; simp [Expr.denote]
        rw [hsort_val, ← hps_a, ← hls_a]
        exact hv_inst
    exact hgen_t _ rfl
  -- Step C: Target index agreement
  have hvis_st : ∀ i : Fin (st.sig.nindices st.sort),
      vis i = m.atoms[Fin.append vps_st vfds]⟦((I_st.ctors st.sort c).targetIndices i){ls_st}⟧ := by
    intro i
    rw [hvis i]
    exact targetNoHere_denote_eq m S hvalid hρ hvps k c vfds hctx_st i
  -- Step D: Constructor value equality
  have hctor_val := ctor_eq_auxCtorVal m hE₀ st hsp c vfds vrecFds hctx_st hrec_st
  refine ⟨hctx_st, hrec_st, hvis_st, ?_⟩
  rw [hctor_val]; exact hv_eq

include hE₀ in
/-- Tag-0 closure step of `zero_recr_core`: given a subset `W_P ⊆ WStar` satisfying the motive
predicates on its primary and auxiliary members, every tag-0 entry produced by `JointOp`
satisfies the primary motive predicate `∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅`. -/
private theorem zero_recr_tag0_step
    (hB : InductiveBlockWF E₀ I)
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hctor : ∀ s c vps' vfds' vrecFds', ρ (.ctor .here s c ls vps' vfds' vrecFds') = ∅)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧)
    {W_P : ZFSet.{u}}
    (hW_sub : W_P ⊆ WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)
    (hW_prim : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      pair (numeral 0) (primKey s vis) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅)
    (hW_aux : ∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      pair (numeral 1) (auxTag S (auxIdx a) vis v) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v)
    {s : Fin ι.nsorts} {vis : Slots.{u} (ι.nindices s)}
    (hstep : PrimStepPred m S hrecIdxNoHere auxIdx haux ls vps (projX W_P) (projY W_P) s vis) :
    ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅ := by
  obtain ⟨c, vfds, vrecFds, hctx, hrecs, hvis_eq⟩ := hstep
  have hX_sub : projX W_P ⊆ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps :=
    projX_mono hW_sub
  have hY_sub : projY W_P ⊆ BOf m S ρ ls vps := by
    rw [← YStar_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps]
    exact projY_mono hW_sub
  -- Upgrade `hrecs` from `(projX W_P, projY W_P)` to `(XStar, ρ)` so `zero_caseFn_prim_apply` applies
  have hrecs_ρ : ∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦
      (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
        (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
      Realizes.denote.denotes_pi (reach := (· = Fin.append vps vfds)) rfl (fun _ _ => rfl)]
    refine SemTele.mem_pi_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
      (Δ₁ := (((I.ctors s c).recursive r).tele){ls})
      (Δ₂ := ((((I.map (.step .refl)).ctors s c).recursive r).tele){ls})
      (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps vfds)
      (fun j δ => by
        change _ = ρ[Fin.append (Fin.append vps vfds) δ]⟦(((((I.ctors s c).recursive r).tele).map (.step .refl)){ls}).proj j⟧
        rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
          Expr.denote_map (.step .refl) hρ.atomsMap])
      (fun δ _ happ => ?_) (hrecs r)
    have hidx_eq : ∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
        ρ[Fin.append (Fin.append vps vfds) δ]⟦
          (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧ =
        m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r i)){ls}⟧ := by
      intro i
      have hspec := Classical.choose_spec (hrecIdxNoHere s c r i)
      simp only [Inductive.map, Ctor.map, RecField.map]
      rw [Expr.instSelf_liftSelf_step]
      conv_lhs => rw [hspec]
      rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
    split at happ
    · rename_i s' hrt
      have happ' := sortOf_mono hX_sub s' _ happ
      have hsort : ρ[Fin.append (Fin.append vps vfds) δ]⟦
          (I.map (.step .refl)).sortType .here ((ι.ctors s c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd _)).wkN _)
            (fun i => (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls})⟧ =
          sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s'
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧) := by
        have hgen : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t) (ht' : t = .inl s')
            (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
            (∀ i, ρ[Fin.append (Fin.append vps vfds) δ]⟦is_t i⟧ =
              m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (congrArg ι.allNindices ht.symm)))){ls}⟧) →
            ρ[Fin.append (Fin.append vps vfds) δ]⟦(I.map (.step .refl)).sortType .here t ls (fun p => (Expr.var (p.castAdd _)).wkN _) is_t⟧ =
              sortOf (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) s'
                (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧) := by
          intro t _ ht' is_t his_t; subst ht'
          simp only [Inductive.sortType, Expr.denote]
          have hps : (fun p : Fin ι.nparams => ρ[Fin.append (Fin.append vps vfds) δ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
            funext p; rw [denote_wkN_append]; simp [Expr.denote]
          rw [hps, funext fun i => his_t i, hρ.atTuple]
        exact hgen _ rfl hrt _ hidx_eq
      rw [hsort]; exact happ'
    · rename_i a' hrt
      have hidxEq : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort =
          ι.allNindices ((ι.ctors s c).recursiveTarget r) := by
        rw [hrt]; exact (haux a').nindices_eq.trans (I.auxSorts a').nindices_eq
      have hmemB := hY_sub (mem_auxFiber.mp happ)
      have hinst := ((auxTag_mem_BOf m S).mp hmemB).2
      have hsort : ρ[Fin.append (Fin.append vps vfds) δ]⟦
          (I.map (.step .refl)).sortType .here ((ι.ctors s c).recursiveTarget r) ls
            (fun p => (Expr.var (p.castAdd _)).wkN _)
            (fun i => (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls})⟧ =
          InstOf m S ρ ls vps (auxIdx a')
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧) := by
        have hgen : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t) (ht' : t = .inr a')
            (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0 (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
            (∀ i, ρ[Fin.append (Fin.append vps vfds) δ]⟦is_t i⟧ =
              m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (congrArg ι.allNindices ht.symm)))){ls}⟧) →
            ρ[Fin.append (Fin.append vps vfds) δ]⟦(I.map (.step .refl)).sortType .here t ls (fun p => (Expr.var (p.castAdd _)).wkN _) is_t⟧ =
              InstOf m S ρ ls vps (auxIdx a')
                (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧) := by
          intro t _ ht' is_t his_t; subst ht'
          rw [InstOf_eq_of_stateEqNoRec m S hρ hvps (haux a') _
            (fun i => m.atoms[Fin.append (Fin.append vps vfds) δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt]; exact (I.auxSorts a').nindices_eq)))){ls}⟧)
            (fun _ => rfl)]
          simp only [Inductive.sortType, Inductive.auxParams, Inductive.map, AuxSort.map, Expr.denote]
          change (ρ ∘ Atom.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
              (.ind (I.auxSorts a').head (I.auxSorts a').sort ((I.auxSorts a').levels{ls}) _ _) = _
          rw [congrFun hρ.atomsMap (.ind (I.auxSorts a').head (I.auxSorts a').sort ((I.auxSorts a').levels{ls}) _ _)]
          congr 2
          · funext q
            rw [Expr.instSelf_liftSelf_step, Expr.denote_subst]
            dsimp only [stateParamsOf, NestedState.ofAux]
            congr 1; funext p; rw [denote_wkN_append]; simp [Expr.denote]
          · funext i; exact his_t _
        exact hgen _ rfl hrt _ hidx_eq
      rw [hsort]; exact hinst
  -- Build constant-`∅` IHs using `hW_prim` / `hW_aux`
  have hihs : ∀ r : Fin (ι.ctors s c).nrecFields,
      (∅ : ZFSet.{u}) ∈ SemTele.pi
        (fun δ => Aczel.app
          (Aczel.apps (vms ((ι.ctors s c).recursiveTarget r))
            (fun i => ρ[δ]⟦(((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧))
          (Aczel.apps (vrecFds r) (fun j => δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))))
        (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls})
        (Fin.append vps vfds) := by
    intro r
    refine empty_mem_pi_of fun δ hreach => ?_
    have happ := Reachable.apps_mem_of_base (reach := (· = Fin.append vps vfds)) hreach
      (fun i => congrFun (Reachable.base (reach := (· = Fin.append vps vfds)) hreach) i) (hrecs r)
    have hidx_eq : ∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)),
        ρ[δ]⟦(((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here){ls}⟧ =
        m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r i)){ls}⟧ := by
      intro i
      have hspec := Classical.choose_spec (hrecIdxNoHere s c r i)
      simp only [Inductive.map, Ctor.map, RecField.map]
      rw [Expr.instSelf_liftSelf_step]
      conv_lhs => rw [hspec]
      rw [← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
    have hgen_ih : ∀ (t : ι.SortIdx) (ht : (ι.ctors s c).recursiveTarget r = t)
        (is_t : Fin (ι.allNindices t) → ZFSet.{u}),
        (∀ i, is_t i = m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (congrArg ι.allNindices ht.symm)))){ls}⟧) →
        ∅ ∈ Aczel.app (Aczel.apps (vms t) is_t)
          (Aczel.apps (vrecFds r) (fun j => δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))) := by
      intro t ht is_t his_t
      cases t with
      | inl s' =>
        split at happ
        · rename_i s'' hrt
          have hs'' : s'' = s' := Sum.inl.inj (hrt.symm.trans ht)
          subst s''
          obtain ⟨hkey, hv0⟩ := mem_sortOf_iff.mp happ
          have hkey' : pair (numeral 0) (primKey s' is_t) ∈ W_P := by
            have hfeq : is_t = fun i => m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast (by rw [hrt])))){ls}⟧ :=
              funext fun i => his_t i
            rw [hfeq]
            exact mem_projX.mp hkey
          rw [hv0]
          exact hW_prim s' is_t hkey'
        · rename_i a'' hrt
          exact absurd (hrt.symm.trans ht) (by simp)
      | inr a' =>
        split at happ
        · rename_i s'' hrt
          exact absurd (hrt.symm.trans ht) (by simp)
        · rename_i a'' hrt
          have ha'' : a'' = a' := Sum.inr.inj (hrt.symm.trans ht)
          subst a''
          have hidxEq : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort =
              ι.allNindices ((ι.ctors s c).recursiveTarget r) := by
            rw [hrt]; exact (haux a').nindices_eq.trans (I.auxSorts a').nindices_eq
          have htag : pair (numeral 1) (auxTag S (auxIdx a')
              (fun i => m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r (i.cast hidxEq))){ls}⟧)
              (Aczel.apps (vrecFds r) (fun j => δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)))) ∈ W_P :=
            mem_projY.mp (mem_auxFiber.mp happ)
          have haux_ih := hW_aux a' _ _ htag
          have his_eq' : (fun i : Fin (ι.auxNindices a') =>
              m.atoms[δ]⟦(Classical.choose (hrecIdxNoHere s c r ((i.cast ((I.auxSorts a').nindices_eq.symm.trans (haux a').nindices_eq.symm)).cast hidxEq))){ls}⟧) = is_t := by
            funext i; exact (his_t i).symm
          rwa [his_eq'] at haux_ih
    exact hgen_ih _ rfl _ hidx_eq
  -- Apply the primary case function and collapse the truth fibre via `empty_mem_of_mem_truth`
  have hcase := zero_caseFn_prim_apply m hρ.atomsMap hvps (hmins (.inl s) c) hctx hrecs_ρ hihs
  have hvis_fun : (fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧) = vis :=
    funext fun i => (hvis_eq i).symm
  rw [hvis_fun, hctor] at hcase
  -- Show the motive fibre lies in `truth`
  have hvis_reach : Reachable (· = vps)
      (Ctx.denote ρ ![] ((E₀.snoc (.inductive I)).allIndexTele .here ls (.inl s) .var))
      (Fin.append vps vis) := by
    have hpk := prim_targetIndices_mem_PrimaryKeys m hE₀ hB hctx
    rw [hvis_fun] at hpk
    obtain ⟨s', vis', hrm, hkey⟩ := (mem_PrimaryKeys m).mp hpk
    obtain ⟨rfl, rfl⟩ := primKey_inj hkey
    rw [Env.allIndexTele_inl, Inductive.indexTele, ctx_substN_id]
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
      (Δ₁ := (I.indices s){ls}) (Δ₂ := ((I.map (.step .refl)).indices s){ls})
      (γ₁ := vps) (γ₂ := vps) (fun j δ => ?_) vis).mp hrm
    change _ = ρ[Fin.append vps δ]⟦(((I.indices s).map (.step .refl)){ls}).proj j⟧
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hρ.atomsMap]
  have hmem_sort : (∅ : ZFSet.{u}) ∈ ρ[Fin.append vps vis]⟦(I.map (.step .refl)).sortType .here (.inl s) ls
      (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    simp only [Inductive.sortType, Expr.denote]
    have hps_id : (fun p : Fin ι.nparams => Fin.append vps vis (p.castAdd (ι.nindices s))) = vps :=
      funext fun p => Fin.append_left vps vis p
    have his_id : (fun i : Fin (ι.nindices s) => Fin.append vps vis (Fin.natAdd ι.nparams i)) = vis :=
      funext fun i => Fin.append_right vps vis i
    rw [hps_id, his_id, hρ.atTuple]
    have hmemX := zero_ctor_mem_XStar m hE₀ S hvalid hB hzeroG hzero hρ hvps hctx hrecs_ρ
    rw [hvis_fun] at hmemX
    exact mem_sortOf_iff.mpr ⟨hmemX, rfl⟩
  have htr := zero_motive_mem_truth hl0 (hms (.inl s)) hvis_reach hmem_sort
  exact empty_mem_of_mem_truth htr hcase

private theorem nestedRecTargetMatches_stateEq_fam
    {st : NestedState E₀ I} {c : Fin (st.sig.nctors st.sort)}
    {r : Fin (st.sig.ctors st.sort c).nrecFields} {k' : Fin nStates}
    (h : NestedRecTargetMatches S st c r k') :
    StateEqNoRec E₀ I (S k') (st.fam ((st.sig.ctors st.sort c).recursiveTarget r)) := h

private theorem idxEqNoRec_denote_eq
    {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hatoms : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls vps vis, ρ (.ind .here s ls vps vis) ∈ S_ (I.level{ls}.eval ![]))
    (ls : Fin ι.nlevels → Level 0)
    {n : Nat} {hn : ι.nparams ≤ n}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    {tgt : Sum (Fin ι.nsorts) (Fin nStates)}
    {is₁ is₂ : Fin (NestedTarget.nindices S tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (h : NestedTarget.IdxEqNoRec S hn Γ tgt is₁ is₂)
    {γ : Slots.{u} n} (hγ : ρ[![]] ⊨ γ : Γ{ls})
    (i : Fin (NestedTarget.nindices S tgt)) :
    ρ[γ]⟦(is₁ i){ls}⟧ = ρ[γ]⟦(is₂ i){ls}⟧ := by
  cases tgt with
  | inl s' => exact teleIdxEqNoRec_denote_eq m hatoms hself ls h hγ i
  | inr k' => exact teleIdxEqNoRec_denote_eq m hatoms hself ls h hγ i

private theorem zero_recr_tag1_step_ord
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0}
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    {vms : ι.SortIdx → ZFSet.{u}}
    {W_P : ZFSet.{u}}
    (hW_prim : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      pair (numeral 0) (primKey s vis) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅)
    (hW_aux : ∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      pair (numeral 1) (auxTag S (auxIdx a) vis v) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hctx_F : ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls})
    (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f))
    (hreach_ih : Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote ρ ![] (((I.auxSorts a).ctors c).ihTele f){ls})
      (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd))
    (hpos : ((ι.auxCtors a c).ihFieldPos f).val < (ι.auxCtors a c).ctorNfields)
    (hih :
      let aux := I.auxSorts a
      let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
        (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm
      let hv := hvalid (auxIdx a)
      let fd : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nfields :=
        ⟨((ι.auxCtors a c).ihFieldPos f).val, by
          have hnf := (haux a).nfields_eq c_k_tgt
          have hcast : c_k_tgt.cast (haux a).nctors_eq = c.cast aux.nctors_eq.symm := by ext; rfl
          rw [hcast] at hnf
          have heq := (aux.ctorArity_eq c).1
          rw [hnf]
          change ((ι.auxCtors a c).ihFieldPos f).val < (aux.containerSig.ctors aux.sort (c.cast aux.nctors_eq.symm)).nfields
          omega⟩
      let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
      let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
        I.params.map (.step (sig := .inductive ι) .refl) ++
          (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
      ∃ (his : (hv.ctors c_k_tgt).isChild fd = true),
        let pf := (hv.ctors c_k_tgt).ordChild fd his
        let hbase : ι.nparams + fd.val ≤ nF := by dsimp only [fd, nF]; omega
        let tgt' : Sum (Fin ι.nsorts) (Fin nStates) :=
          match (ι.auxCtors a c).ihTarget f with
          | .inl s' => .inl s'
          | .inr a' => .inr (auxIdx a')
        pf.target = tgt' ∧
        ∃ (harity : pf.arity = (ι.auxCtors a c).ihArity f),
          TeleEqNoRec E₀ I Γ_F
            ((Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (congrArg (nF + ·) harity))
            ((aux.ctors c).ihTele f) ∧
          ∃ (hidxPf : NestedTarget.nindices S tgt' = NestedTarget.nindices S pf.target)
            (hidxIh : NestedTarget.nindices S tgt' = ι.allNindices ((ι.auxCtors a c).ihTarget f)),
            NestedTarget.IdxEqNoRec S (by dsimp only [nF]; omega : ι.nparams ≤ nF + (ι.auxCtors a c).ihArity f)
              (Γ_F ++ (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))).castEnd (congrArg (nF + ·) harity))
              tgt'
              (fun i => ((pf.indices (i.cast hidxPf)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).rename (wkInsertCastRen hbase harity))
              (fun i => (aux.ctors c).ihIndices f (i.cast hidxIh)))
    (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort
      ((c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm)).nfields)
    (hvf₁_eq : vf₁ = fun j => vfds ((j.cast (stateEqNoRec_nfields_symm (haux a) (c.cast (I.auxSorts a).nctors_eq.symm))).cast ((I.auxSorts a).ctorArity_eq c).1))
    (hord₁ :
      let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
        (c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm
      let hv := hvalid (auxIdx a)
      ∀ (fd : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nfields),
        let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
          Fin.append vps (fun prev => vf₁ (prev.castLE (Nat.le_of_lt fd.isLt)))
        ∀ (ht : (hv.ctors c_k_tgt).isChild fd = true),
          let pf := (hv.ctors c_k_tgt).ordChild fd ht
          vf₁ fd ∈ SemTele.pi
            (fun δ' =>
              match htgt : pf.target with
              | .inl s' => sortOf (projX W_P) s' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
              | .inr k' => auxFiber S (projY W_P) k' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
            (Ctx.denote m.atoms ![] pf.tele{ls}) γ_fd) :
    ∅ ∈ Aczel.app (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
      (fun i => ρ[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦(((I.auxSorts a).ctors c).ihIndices f i){ls}⟧))
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
  let aux := I.auxSorts a
  let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
    (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
  let γ_F : Slots.{u} nF := Fin.append (Fin.append vps vfds) vrecFds
  let fd : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nfields :=
    ⟨((ι.auxCtors a c).ihFieldPos f).val, by
      have hnf := (haux a).nfields_eq c_k_tgt
      have hcast : c_k_tgt.cast (haux a).nctors_eq = c.cast aux.nctors_eq.symm := by ext; rfl
      rw [hcast] at hnf
      have heq := (aux.ctorArity_eq c).1
      rw [hnf]
      change ((ι.auxCtors a c).ihFieldPos f).val < (aux.containerSig.ctors aux.sort (c.cast aux.nctors_eq.symm)).nfields
      omega⟩
  obtain ⟨his, htgt, harity, htele, hidxPf, hidxIh, hidx⟩ := hih
  let hv := hvalid (auxIdx a)
  let pf := (hv.ctors c_k_tgt).ordChild fd his
  have hbase : ι.nparams + fd.val ≤ nF := by dsimp only [fd, nF]; omega
  let Δ_pf : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
    (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (congrArg (nF + ·) harity)
  have hreach_Δpf : Reachable (· = γ_F) (Ctx.denote ρ ![] Δ_pf{ls}) (Fin.append γ_F vd) :=
    (teleEqNoRec_reachable_iff m hρ.atomsMap hρ.selfMem ls hctx_F htele (Fin.append γ_F vd)).mpr hreach_ih
  let vd_pf : Slots.{u} pf.arity := fun j => vd (j.cast harity)
  let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
    Fin.append vps (fun prev => vf₁ (prev.castLE (Nat.le_of_lt fd.isLt)))
  have hbase_fd : (fun x : Fin (ι.nparams + fd.val) => γ_F (x.castLE hbase)) = γ_fd := by
    funext x; cases x using Fin.addCases with
    | left p =>
      have hp : (p.castAdd fd.val).castLE hbase = (p.castAdd _).castAdd _ := by ext; rfl
      rw [hp]; simp [γ_F, γ_fd, Fin.append_left]
    | right prev =>
      have hp : (Fin.natAdd ι.nparams prev).castLE hbase =
          (Fin.natAdd ι.nparams ⟨prev.val, by dsimp only [fd] at *; omega⟩).castAdd _ := by ext; rfl
      rw [hp]; simp only [γ_F, γ_fd, Fin.append_left, Fin.append_right]
      rw [hvf₁_eq]
      congr 1
  have hreach_pf_ρ : Reachable (· = γ_fd) (Ctx.denote ρ ![] (pf.tele.map (.step .refl)){ls})
      (Fin.append γ_fd vd_pf) := by
    have h1 : Reachable (· = γ_F)
        (Ctx.denote ρ ![] (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))){ls})
        (Fin.append γ_F vd_pf) :=
      (reachable_castEnd_iff harity
        ((Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))){ls}) γ_F vd).mp (by
        have hce := ctx_castEnd_instL (ζ := ζ₀.snoc (.inductive ι)) ls (congrArg (nF + ·) harity)
          (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl)))
        exact hce ▸ hreach_Δpf)
    rw [ctx_renameN_instL] at h1
    have h2 := (reachable_renameN_castLE_iff hbase ((pf.tele.map (.step .refl)){ls}) γ_F vd_pf).mp h1
    rwa [hbase_fd] at h2
  have hreach_pf_m : Reachable (· = γ_fd) (Ctx.denote m.atoms ![] pf.tele{ls})
      (Fin.append γ_fd vd_pf) := by
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
      (Δ₁ := (pf.tele.map (.step .refl)){ls}) (Δ₂ := pf.tele{ls})
      (γ₁ := γ_fd) (γ₂ := γ_fd) (fun j δ' => ?_) vd_pf).mp hreach_pf_ρ
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hρ.atomsMap]
  have happ := Reachable.apps_mem_of_base (reach := (· = γ_fd)) hreach_pf_m
    (fun i => Fin.append_left γ_fd vd_pf i) (hord₁ fd his)
  simp only [Fin.append_right] at happ
  have hfld_eq : Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) = vf₁ fd := by
    have hp : (ι.auxCtors a c).ihFieldPos f = Fin.castAdd _ ⟨((ι.auxCtors a c).ihFieldPos f).val, hpos⟩ := by
      ext; rfl
    rw [hp, Fin.append_left, hvf₁_eq]
    congr 1
  have happs_eq : Aczel.apps (vf₁ fd) vd_pf = Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd := by
    rw [hfld_eq]
    exact apps_cast harity.symm (vf₁ fd) vd
  rw [happs_eq] at happ
  have hctx_Fpf : ρ[![]] ⊨ Fin.append γ_F vd : (Γ_F ++ Δ_pf){ls} := by
    rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hctx_F hreach_Δpf
  have hidx_eq : ∀ i : Fin (NestedTarget.nindices S (match (ι.auxCtors a c).ihTarget f with | .inl s' => .inl s' | .inr a' => .inr (auxIdx a'))),
      m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices (i.cast hidxPf)){ls}⟧ =
        ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidxIh)){ls}⟧ := by
    intro i
    have hdeq := idxEqNoRec_denote_eq m S hρ.atomsMap hρ.selfMem ls hidx hctx_Fpf i
    rw [← hdeq, Expr.instL_rename, denote_wkInsertCastRen hbase harity _ γ_F vd, hbase_fd,
      ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap]
  have hgen_ord_end : ∀ (t : ι.SortIdx)
      (tgt' : Sum (Fin ι.nsorts) (Fin nStates))
      (htgt'_eq : tgt' = match t with | .inl s' => .inl s' | .inr a' => .inr (auxIdx a'))
      (hPf' : NestedTarget.nindices S tgt' = NestedTarget.nindices S pf.target)
      (hIh' : NestedTarget.nindices S tgt' = ι.allNindices t)
      (is' : Fin (ι.allNindices t) → ZFSet.{u}),
      pf.target = tgt' →
      (∀ i : Fin (NestedTarget.nindices S tgt'),
        m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices (i.cast hPf')){ls}⟧ = is' (i.cast hIh')) →
      ∅ ∈ Aczel.app (Aczel.apps (vms t) is')
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
    intro t tgt' htgt'_eq hPf' hIh' is' hpf_tgt his'
    cases t with
    | inl s' =>
      subst htgt'_eq
      split at happ
      · rename_i s'' htgt''
        have hs'' : s'' = s' := Sum.inl.inj (htgt''.symm.trans hpf_tgt)
        subst s''
        obtain ⟨hkey, hv0⟩ := mem_sortOf_iff.mp happ
        rw [hv0]
        have hfeq : is' = fun i : Fin (ι.nindices s') =>
            m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices (i.cast (by rw [hpf_tgt]; rfl))){ls}⟧ := by
          funext i
          exact (his' i).symm.trans (congrArg (fun j => m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices j){ls}⟧) (Fin.ext rfl))
        rw [hfeq]
        exact hW_prim s' _ (mem_projX.mp hkey)
      · rename_i k'' htgt''
        exact absurd (htgt''.symm.trans hpf_tgt) (by simp)
    | inr a' =>
      subst htgt'_eq
      split at happ
      · rename_i s'' htgt''
        exact absurd (htgt''.symm.trans hpf_tgt) (by simp)
      · rename_i k'' htgt''
        have hk'' : k'' = auxIdx a' := Sum.inr.inj (htgt''.symm.trans hpf_tgt)
        subst k''
        have htag := mem_projY.mp (mem_auxFiber.mp happ)
        have haux_ih := hW_aux a' _ _ htag
        have hni : ι.auxNindices a' = (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort :=
          (I.auxSorts a').nindices_eq.symm.trans (haux a').nindices_eq.symm
        have hfeq : is' = (fun i : Fin (ι.auxNindices a') =>
            m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices ((i.cast hni).cast (by rw [hpf_tgt]; rfl))){ls}⟧) := by
          funext i
          have hi := his' (i.cast hni)
          exact (congrArg is' (Fin.ext rfl)).trans (hi.symm.trans
            (congrArg (fun j => m.atoms[Fin.append γ_fd vd_pf]⟦(pf.indices j){ls}⟧) (Fin.ext rfl)))
        rw [hfeq]; exact haux_ih
  exact hgen_ord_end _ _ rfl hidxPf hidxIh _ htgt hidx_eq

private theorem zero_recr_tag1_step_rec
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    {ls : Fin ι.nlevels → Level 0}
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}}
    {W_P : ZFSet.{u}}
    (hW_aux : ∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      pair (numeral 1) (auxTag S (auxIdx a) vis v) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hctx_F : ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls})
    (f : Fin (ι.auxCtors a c).nIhs) (vd : Slots.{u} ((ι.auxCtors a c).ihArity f))
    (hreach_ih : Reachable (· = Fin.append (Fin.append vps vfds) vrecFds)
      (Ctx.denote ρ ![] (((I.auxSorts a).ctors c).ihTele f){ls})
      (Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd))
    (hpos : ¬ ((ι.auxCtors a c).ihFieldPos f).val < (ι.auxCtors a c).ctorNfields)
    (hih :
      let aux := I.auxSorts a
      let st := NestedState.ofAux (E₀ := E₀) I a
      let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
        (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm
      let hv := hvalid (auxIdx a)
      let r : Fin (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nrecFields :=
        ⟨((ι.auxCtors a c).ihFieldPos f).val - (ι.auxCtors a c).ctorNfields, by
          have := ((ι.auxCtors a c).ihFieldPos f).isLt
          have heq := (aux.ctorArity_eq c).2
          dsimp only [st, aux, NestedState.ofAux] at heq ⊢; omega⟩
      let r_k : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nrecFields :=
        r.cast (stateEqNoRec_nrecFields_symm (haux a) (c.cast aux.nctors_eq.symm)).symm
      let rfd := ((E₀.get st.head).block.ctors st.sort (c.cast aux.nctors_eq.symm)).recursive r
      let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
      let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
        I.params.map (.step (sig := .inductive ι) .refl) ++
          (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
      let hbase : ι.nparams + (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nfields ≤ nF :=
        Nat.le_trans (Nat.add_le_add_left (aux.ctorArity_eq c).1.le ι.nparams) (Nat.le_add_right _ _)
      (∃ a' : Fin ι.nnested, (ι.auxCtors a c).ihTarget f = .inr a' ∧
          (hv.ctors c_k_tgt).recTargetIdx r_k = auxIdx a') ∧
      ∃ (harity : (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveArity r = (ι.auxCtors a c).ihArity f),
        TeleEqNoRec E₀ I Γ_F
          ((Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity))
          ((aux.ctors c).ihTele f) ∧
        ∃ (hidxR : NestedTarget.nindices S (match (ι.auxCtors a c).ihTarget f with | .inl s' => .inl s' | .inr a' => .inr (auxIdx a')) =
            st.sig.allNindices ((st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveTarget r))
          (hidxIh : NestedTarget.nindices S (match (ι.auxCtors a c).ihTarget f with | .inl s' => .inl s' | .inr a' => .inr (auxIdx a')) =
            ι.allNindices ((ι.auxCtors a c).ihTarget f)),
          NestedTarget.IdxEqNoRec S (by dsimp only [nF]; omega : ι.nparams ≤ nF + (ι.auxCtors a c).ihArity f)
            (Γ_F ++ (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity))
            (match (ι.auxCtors a c).ihTarget f with | .inl s' => .inl s' | .inr a' => .inr (auxIdx a'))
            (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxR)).instSelf st.head)).rename (wkInsertCastRen hbase harity))
            (fun i => (aux.ctors c).ihIndices f (i.cast hidxIh)))
    (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort
      ((c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm)).nfields)
    (vr₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort
      ((c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm)).nrecFields)
    (hvf₁_eq : vf₁ = fun j => vfds ((j.cast (stateEqNoRec_nfields_symm (haux a) (c.cast (I.auxSorts a).nctors_eq.symm))).cast ((I.auxSorts a).ctorArity_eq c).1))
    (hvr₁_eq : ∀ r : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort
      ((c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm)).nrecFields,
      vr₁ r = vrecFds ((r.cast (stateEqNoRec_nrecFields_symm (haux a) (c.cast (I.auxSorts a).nctors_eq.symm))).cast ((I.auxSorts a).ctorArity_eq c).2))
    (hrec₁ :
      let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
        (c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm
      let hv := hvalid (auxIdx a)
      ∀ (r : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nrecFields),
        let k' := (hv.ctors c_k_tgt).recTargetIdx r
        have hidxEq : (S k').sig.nindices (S k').sort =
            (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveTarget r) :=
          ((hv.ctors c_k_tgt).recTargetMatch r).nindices_eq.trans ((S (auxIdx a)).fam_nindices _)
        vr₁ r ∈ SemTele.pi
          (fun δ' => auxFiber S (projY W_P) k'
            (fun i => m.atoms[δ']⟦(Classical.choose ((hv.ctors c_k_tgt).recIdxNoHere r (i.cast hidxEq))){ls}⟧))
          (Ctx.denote m.atoms ![]
            (ctxOfProjs (fun j => Classical.choose ((hv.ctors c_k_tgt).recTeleNoHere r j))){ls})
          (Fin.append vps vf₁))
    (hctx₁ : m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁ :
      ((E₀.get (S (auxIdx a)).head).block.params ++
        ((E₀.get (S (auxIdx a)).head).block.ctors (S (auxIdx a)).sort
          ((c.cast (I.auxSorts a).nctors_eq.symm).cast (haux a).nctors_eq.symm)).ordinaryTele){(S (auxIdx a)).levels{ls}}) :
    ∅ ∈ Aczel.app (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
      (fun i => ρ[Fin.append (Fin.append (Fin.append vps vfds) vrecFds) vd]⟦(((I.auxSorts a).ctors c).ihIndices f i){ls}⟧))
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
  let aux := I.auxSorts a
  let st := NestedState.ofAux (E₀ := E₀) I a
  let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
    (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
  let γ_F : Slots.{u} nF := Fin.append (Fin.append vps vfds) vrecFds
  let r : Fin (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nrecFields :=
    ⟨((ι.auxCtors a c).ihFieldPos f).val - (ι.auxCtors a c).ctorNfields, by
      have hlt := ((ι.auxCtors a c).ihFieldPos f).isLt
      have heq := (aux.ctorArity_eq c).2
      dsimp only [st, aux, NestedState.ofAux] at heq ⊢; omega⟩
  obtain ⟨⟨a', htarget, hk'_a'⟩, harity, htele, hidxR, hidxIh, hidx⟩ := hih
  have hnrf_tgt : ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nrecFields =
      (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nrecFields :=
    stateEqNoRec_nrecFields_symm (haux a) (c.cast aux.nctors_eq.symm)
  have hnf_tgt : ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nfields =
      (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nfields :=
    stateEqNoRec_nfields_symm (haux a) (c.cast aux.nctors_eq.symm)
  let r_k : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).nrecFields :=
    r.cast hnrf_tgt.symm
  let hv := hvalid (auxIdx a)
  let hc := hv.ctors c_k_tgt
  let rfd := ((E₀.get st.head).block.ctors st.sort (c.cast aux.nctors_eq.symm)).recursive r
  have hbase : ι.nparams + (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nfields ≤ nF :=
    Nat.le_trans (Nat.add_le_add_left (aux.ctorArity_eq c).1.le ι.nparams) (Nat.le_add_right _ _)
  let Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
    (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity)
  let k' := hc.recTargetIdx r_k
  have hmatch_k' : NestedRecTargetMatches S (S (auxIdx a)) c_k_tgt r_k k' :=
    hc.recTargetMatch r_k
  have hk'_eq : k' = auxIdx a' := hk'_a'
  have hreach_Δr : Reachable (· = γ_F) (Ctx.denote ρ ![] Δ_r{ls}) (Fin.append γ_F vd) :=
    (teleEqNoRec_reachable_iff m hρ.atomsMap hρ.selfMem ls hctx_F htele (Fin.append γ_F vd)).mpr hreach_ih
  let vd_r : Slots.{u} ((st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveArity r) :=
    fun j => vd (j.cast harity)
  let vf_st : Slots.{u} (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nfields :=
    fun j => vfds (j.cast (aux.ctorArity_eq c).1)
  have hbase_r : (fun x : Fin (ι.nparams + (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nfields) =>
      γ_F (x.castLE hbase)) = Fin.append vps vf_st := by
    funext x; cases x using Fin.addCases with
    | left p =>
      have hp : (p.castAdd _).castLE hbase = (p.castAdd _).castAdd _ := by ext; rfl
      rw [hp]
      dsimp only [γ_F]
      rw [Fin.append_left, Fin.append_left]
      exact (Fin.append_left vps vf_st p).symm
    | right fd =>
      have hp : (Fin.natAdd ι.nparams fd).castLE hbase =
          (Fin.natAdd ι.nparams (fd.cast (aux.ctorArity_eq c).1)).castAdd _ := by ext; rfl
      rw [hp]
      dsimp only [γ_F, vf_st]
      rw [Fin.append_left, Fin.append_right]
      exact (Fin.append_right vps vf_st fd).symm
  have hreach_r_ρ : Reachable (· = Fin.append vps vf_st)
      (Ctx.denote ρ ![] (st.substTele₂ rfd.tele){ls}) (Fin.append (Fin.append vps vf_st) vd_r) := by
    have h1 : Reachable (· = γ_F)
        (Ctx.denote ρ ![] (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)){ls})
        (Fin.append γ_F vd_r) :=
      (reachable_castEnd_iff harity
        ((Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)){ls}) γ_F vd).mp (by
        have hce := ctx_castEnd_instL (ζ := ζ₀.snoc (.inductive ι)) ls (congrArg (nF + ·) harity)
          (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele))
        exact hce ▸ hreach_Δr)
    rw [ctx_renameN_instL] at h1
    have h2 := (reachable_renameN_castLE_iff hbase ((st.substTele₂ rfd.tele){ls}) γ_F vd_r).mp h1
    rwa [hbase_r] at h2
  have hreach_r_st : Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vf_st)
      (Ctx.denote m.atoms ![] rfd.tele{st.levels{ls}})
      (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vf_st) vd_r) :=
    (substTele₂_reachable_iff m hρ st rfd.tele vf_st vd_r).mp hreach_r_ρ
  have har_k : ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveArity r_k =
      (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveArity r := by
    have h1 := stateEqNoRec_recArity_symm (haux a) (c.cast aux.nctors_eq.symm) r_k
    have hr_back : r_k.cast (stateEqNoRec_nrecFields_symm (haux a) (c.cast aux.nctors_eq.symm)) = r := by ext; rfl
    rwa [hr_back] at h1
  let vd_rk : Slots.{u} (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveArity r_k) :=
    fun j => vd_r (j.cast har_k)
  obtain ⟨hreach_tr, hidx_tr⟩ :=
    stateEqNoRec_recField_transfer m hρ hvps (haux a) (c.cast aux.nctors_eq.symm) vf_st r_k vd_rk
  have hreach_r_k : Reachable (· = Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁)
      (Ctx.denote m.atoms ![] ((((E₀.get (S (auxIdx a)).head).block.ctors (S (auxIdx a)).sort c_k_tgt).recursive r_k).tele){(S (auxIdx a)).levels{ls}})
      (Fin.append (Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁) vd_rk) := by
    rw [hvf₁_eq]
    refine hreach_tr.mpr ?_
    have hr_back : r_k.cast (stateEqNoRec_nrecFields_symm (haux a) (c.cast aux.nctors_eq.symm)) = r := by ext; rfl
    have hgen_r : ∀ (r' : Fin (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nrecFields) (hr' : r = r')
        (vd' : Slots.{u} ((st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveArity r')),
        (∀ j, vd' j = vd_r (j.cast (by rw [hr']))) →
        Reachable (· = Fin.append (stateParamsOf ρ ls vps st) vf_st)
          (Ctx.denote m.atoms ![] ((((E₀.get st.head).block.ctors st.sort (c.cast aux.nctors_eq.symm)).recursive r').tele){st.levels{ls}})
          (Fin.append (Fin.append (stateParamsOf ρ ls vps st) vf_st) vd') := by
      rintro _ rfl vd' hvd'
      have : vd' = vd_r := funext hvd'
      rwa [this]
    exact hgen_r _ hr_back.symm _ (fun _ => rfl)
  have hreach_r_m : Reachable (· = Fin.append vps vf₁)
      (Ctx.denote m.atoms ![] (ctxOfProjs (fun j => Classical.choose (hc.recTeleNoHere r_k j))){ls})
      (Fin.append (Fin.append vps vf₁) vd_rk) :=
    (recTele₀_reachable_iff m S hvalid hρ hvps (auxIdx a) c_k_tgt r_k vf₁ hctx₁ vd_rk).mp hreach_r_k
  have happ := Reachable.apps_mem_of_base (reach := (· = Fin.append vps vf₁)) hreach_r_m
    (fun i => Fin.append_left (Fin.append vps vf₁) vd_rk i) (hrec₁ r_k)
  have hfld_eq : Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) = vr₁ r_k := by
    have hp : (ι.auxCtors a c).ihFieldPos f =
        Fin.natAdd (ι.auxCtors a c).ctorNfields ⟨((ι.auxCtors a c).ihFieldPos f).val - (ι.auxCtors a c).ctorNfields, by
          have hlt := ((ι.auxCtors a c).ihFieldPos f).isLt; omega⟩ := by
      ext; dsimp [Fin.natAdd]; omega
    rw [hp, Fin.append_right, hvr₁_eq r_k]
    exact congrArg vrecFds (Fin.ext rfl)
  have happs_eq : Aczel.apps (vr₁ r_k) (fun j => Fin.append (Fin.append vps vf₁) vd_rk (Fin.natAdd _ j)) =
      Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd := by
    have h1 : (fun j => Fin.append (Fin.append vps vf₁) vd_rk (Fin.natAdd _ j)) = vd_rk :=
      funext fun j => Fin.append_right _ _ j
    rw [h1, hfld_eq]
    have h2 : Aczel.apps (vr₁ r_k) vd_rk = Aczel.apps (vr₁ r_k) vd_r :=
      apps_cast har_k.symm (vr₁ r_k) vd_r
    rw [h2]
    exact apps_cast harity.symm (vr₁ r_k) vd
  have hidx_k' : (S k').sig.nindices (S k').sort =
      (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveTarget r_k) :=
    hmatch_k'.nindices_eq.trans ((S (auxIdx a)).fam_nindices _)
  have happ' : Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd ∈
      auxFiber S (projY W_P) k'
        (fun i => m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦
          (Classical.choose (hc.recIdxNoHere r_k (i.cast hidx_k'))){ls}⟧) :=
    happs_eq ▸ happ
  have htag_k' := mem_projY.mp (mem_auxFiber.mp happ')
  have hctx_Fr : ρ[![]] ⊨ Fin.append γ_F vd : (Γ_F ++ Δ_r){ls} := by
    rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hctx_F hreach_Δr
  have hidx_a'_k : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort =
      (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveTarget r_k) := by
    rw [← hk'_eq]; exact hidx_k'
  have hidx_a'_ih : (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort = ι.allNindices ((ι.auxCtors a c).ihTarget f) := by
    rw [htarget]; exact (haux a').nindices_eq.trans (I.auxSorts a').nindices_eq
  have hidx_eq : ∀ i : Fin ((S (auxIdx a')).sig.nindices (S (auxIdx a')).sort),
      m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦
        (Classical.choose (hc.recIdxNoHere r_k (i.cast hidx_a'_k))){ls}⟧ =
        ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)){ls}⟧ := by
    intro i
    have hdeq := idxEqNoRec_denote_eq m S hρ.atomsMap hρ.selfMem ls hidx hctx_Fr
      (i.cast (by rw [htarget]; rfl))
    have hcast_ih : ((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)) =
        ((I.auxSorts a).ctors c).ihIndices f ((i.cast (by rw [htarget]; rfl)).cast hidxIh) := by
      dsimp only [aux]; congr 1
    have hrw := denote_wkInsertCastRen (ε := ρ) hbase harity
      ((st.substParams₂ (Expr.instSelf st.head (rfd.indices ((i.cast (by rw [htarget]; rfl)).cast hidxR)))){ls})
      γ_F vd
    rw [hbase_r] at hrw
    have hrec_den := recIdxNoHere_denote_eq m S hvalid hρ hvps (auxIdx a) c_k_tgt r_k vf₁ hctx₁ vd_rk hreach_r_k (i.cast hidx_a'_k)
    have htr_i := hidx_tr (i.cast hidx_a'_k)
    calc m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦(Classical.choose (hc.recIdxNoHere r_k (i.cast hidx_a'_k))){ls}⟧
        = m.atoms[Fin.append (Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁) vd_rk]⟦
            (((((E₀.get (S (auxIdx a)).head).block.ctors (S (auxIdx a)).sort c_k_tgt).recursive r_k).indices (i.cast hidx_a'_k)).instSelf (S (auxIdx a)).head){(S (auxIdx a)).levels{ls}}⟧ := hrec_den
      _ = m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vf_st) vd_r]⟦
            ((rfd.indices ((i.cast (by rw [htarget]; rfl)).cast hidxR)).instSelf st.head){st.levels{ls}}⟧ := by
          rw [hvf₁_eq]
          refine htr_i.trans ?_
          have hr_back : r_k.cast (stateEqNoRec_nrecFields_symm (haux a) (c.cast aux.nctors_eq.symm)) = r := by ext; rfl
          have hgen_idx : ∀ (r' : Fin (st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).nrecFields) (hr' : r = r')
              (vd' : Slots.{u} ((st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveArity r'))
              (j' : Fin (st.sig.allNindices ((st.sig.ctors st.sort (c.cast aux.nctors_eq.symm)).recursiveTarget r'))),
              (∀ k, vd' k = vd_r (k.cast (by rw [hr']))) →
              j'.val = ((i.cast (by rw [htarget]; rfl)).cast hidxR).val →
              m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vf_st) vd']⟦
                (((((E₀.get st.head).block.ctors st.sort (c.cast aux.nctors_eq.symm)).recursive r').indices j').instSelf st.head){st.levels{ls}}⟧ =
              m.atoms[Fin.append (Fin.append (stateParamsOf ρ ls vps st) vf_st) vd_r]⟦
                ((rfd.indices ((i.cast (by rw [htarget]; rfl)).cast hidxR)).instSelf st.head){st.levels{ls}}⟧ := by
            rintro _ rfl vd' j' hvd' hj'
            have h1 : vd' = vd_r := funext hvd'
            have h2 : j' = (i.cast (by rw [htarget]; rfl)).cast hidxR := Fin.ext hj'
            rw [h1, h2]
          exact hgen_idx _ hr_back.symm _ _ (fun _ => rfl) rfl
      _ = ρ[Fin.append (Fin.append vps vf_st) vd_r]⟦(st.substParams₂ (Expr.instSelf st.head
            (rfd.indices ((i.cast (by rw [htarget]; rfl)).cast hidxR)))){ls}⟧ :=
          (denote_substParams₂_of m hρ st _ vf_st vd_r).symm
      _ = ρ[Fin.append γ_F vd]⟦Expr.rename (wkInsertCastRen hbase harity)
            ((st.substParams₂ (Expr.instSelf st.head
              (rfd.indices ((i.cast (by rw [htarget]; rfl)).cast hidxR)))){ls})⟧ := hrw.symm
      _ = ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)){ls}⟧ := by
          rw [hcast_ih, ← hdeq, Expr.instL_rename]
  have htag_a' : pair (numeral 1) (auxTag S (auxIdx a')
      (fun i => ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)){ls}⟧)
      (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) ∈ W_P := by
    have hgen_tag : ∀ (k₁ : Fin nStates) (hk₁ : k₁ = auxIdx a')
        (hidx₁ : (S k₁).sig.nindices (S k₁).sort =
          (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k_tgt).recursiveTarget r_k)),
        pair (numeral 1) (auxTag S k₁
          (fun i => m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦
            (Classical.choose (hc.recIdxNoHere r_k (i.cast hidx₁))){ls}⟧)
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) ∈ W_P →
        pair (numeral 1) (auxTag S (auxIdx a')
          (fun i => ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)){ls}⟧)
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)) ∈ W_P := by
      rintro _ rfl hidx₁ h1
      have hfeq : (fun i : Fin ((S (auxIdx a')).sig.nindices (S (auxIdx a')).sort) =>
          m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦
            (Classical.choose (hc.recIdxNoHere r_k (i.cast hidx₁))){ls}⟧) =
          (fun i : Fin ((S (auxIdx a')).sig.nindices (S (auxIdx a')).sort) =>
            ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f (i.cast hidx_a'_ih)){ls}⟧) :=
        funext fun i => (congrArg (fun j => m.atoms[Fin.append (Fin.append vps vf₁) vd_rk]⟦
          (Classical.choose (hc.recIdxNoHere r_k j)){ls}⟧) (Fin.ext rfl)).trans (hidx_eq i)
      rwa [hfeq] at h1
    exact hgen_tag k' hk'_eq _ htag_k'
  have haux_ih := hW_aux a' _ _ htag_a'
  have hni_a' : ι.auxNindices a' = (S (auxIdx a')).sig.nindices (S (auxIdx a')).sort :=
    (I.auxSorts a').nindices_eq.symm.trans (haux a').nindices_eq.symm
  have hgen_res : ∀ (t' : ι.SortIdx) (ht' : t' = .inr a')
      (is' : Fin (ι.allNindices t') → ZFSet.{u}),
      (∀ i : Fin (ι.auxNindices a'), is' (i.cast (by rw [ht']) : Fin (ι.allNindices t')) =
        ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f ((i.cast hni_a').cast hidx_a'_ih)){ls}⟧) →
      ∅ ∈ Aczel.app (Aczel.apps (vms t') is')
        (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
    intro t' ht' is' his'; subst ht'
    have hfeq : is' = (fun i : Fin (ι.auxNindices a') =>
        ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f ((i.cast hni_a').cast hidx_a'_ih)){ls}⟧) :=
      funext fun i => his' i
    rw [hfeq]; exact haux_ih
  exact hgen_res _ htarget _ (fun i => by congr 1)

include hE₀ in
/-- Tag-1 closure step of `zero_recr_core`: given `W_P ⊆ WStar` satisfying the motive predicates
on its primary and auxiliary members, every tag-1 entry at an advertised auxiliary state `auxIdx a`
produced by `JointOp` satisfies the auxiliary motive predicate `∅ ∈ Aczel.app (Aczel.apps (vms (.inr a)) ...) v`. -/
private theorem zero_recr_tag1_step
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧)
    {W_P : ZFSet.{u}}
    (hW_sub : W_P ⊆ WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps)
    (hW_prim : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      pair (numeral 0) (primKey s vis) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅)
    (hW_aux : ∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      pair (numeral 1) (auxTag S (auxIdx a) vis v) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v)
    {a : Fin ι.nnested}
    {vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort)} {v : ZFSet.{u}}
    (hmemB : auxTag S (auxIdx a) vis v ∈ BOf m S ρ ls vps)
    (hstep : AuxStepPred m S hvalid ls vps (projX W_P) (projY W_P) (auxIdx a) vis v) :
    ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
      (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let aux := I.auxSorts a
  let st := NestedState.ofAux (E₀ := E₀) I a
  let I_a := (E₀.get aux.head).block
  let ls_a := aux.levels{ls}
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  have hX_sub : projX W_P ⊆ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps :=
    projX_mono hW_sub
  have hY_sub : projY W_P ⊆ BOf m S ρ ls vps := by
    rw [← YStar_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps]
    exact projY_mono hW_sub
  -- Eliminate `AuxStepPred` at `S (auxIdx a)` and transfer constructor data to `st = NestedState.ofAux I a`
  obtain ⟨c_k, vfds_k, vrecFds_k, hord_k, hrec_k, hvis_k, hv_eq_k⟩ := hstep
  obtain ⟨hctx_k, hrec_st_k, hvis_st_k, hv_ctor_k⟩ :=
    auxStepPred_to_ctor_raw m hE₀ S hvalid hρ hX_sub hY_sub hvps hord_k hrec_k hvis_k hv_eq_k
  have haux_sym : StateEqNoRec E₀ I st (S (auxIdx a)) := StateEqNoRec.symm hE₀ (haux a)
  let c' : Fin (st.sig.nctors st.sort) := c_k.cast haux_sym.nctors_eq.symm
  have hnf_sym : (st.sig.ctors st.sort c').nfields =
      ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k).nfields := by
    have h1 := haux_sym.nfields_eq c'; simpa [c'] using h1
  have hnrf_sym : (st.sig.ctors st.sort c').nrecFields =
      ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c_k).nrecFields := by
    have h1 := haux_sym.nrecFields_eq c'; simpa [c'] using h1
  let vfds' : Slots.{u} (st.sig.ctors st.sort c').nfields := fun f => vfds_k (f.cast hnf_sym)
  let vrecFds' : Slots.{u} (st.sig.ctors st.sort c').nrecFields := fun r => vrecFds_k (r.cast hnrf_sym)
  obtain ⟨_, hctx_a', hrec_a', hti_sym, hctor_sym⟩ :=
    stateEqNoRec_ctor_transfer m hρ hvps haux_sym c_k vfds_k vrecFds_k hctx_k hrec_st_k
  have hvis_a' : ∀ i : Fin (st.sig.nindices st.sort),
      vis (i.cast (haux a).nindices_eq.symm) =
        m.atoms[Fin.append vps_a vfds']⟦((I_a.ctors aux.sort c').targetIndices i){ls_a}⟧ := fun i => by
    have h1 := hvis_st_k (i.cast haux_sym.nindices_eq)
    have h2 := (hti_sym i).symm
    exact (congrArg vis (Fin.ext rfl)).trans (h1.trans h2)
  have hv_ctor' : v = m.atoms (.ctor aux.head aux.sort c' ls_a vps_a vfds' vrecFds') :=
    hv_ctor_k.trans hctor_sym.symm
  let c : Fin (ι.auxNctors a) := c'.cast aux.nctors_eq
  have hc'_eq : c.cast aux.nctors_eq.symm = c' := by ext; rfl
  let c_k_tgt : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort) :=
    (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm
  have hck_eq : c_k = c_k_tgt := by ext; rfl
  let vfds : Slots.{u} (ι.auxCtors a c).ctorNfields :=
    fun f => vfds' (f.cast (by rw [← hc'_eq]; exact (aux.ctorArity_eq c).1.symm))
  let vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields :=
    fun r => vrecFds' (r.cast (by rw [← hc'_eq]; exact (aux.ctorArity_eq c).2.symm))
  -- Transfer `hctx_a'`, `hrec_a'`, `hvis_a'`, `hv_ctor'` to `c.cast aux.nctors_eq.symm`
  have hctx_a : m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
      (I_a.params ++ (I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele){ls_a} := by
    have hgen : ∀ (c₁ : Fin (aux.containerSig.nctors aux.sort)) (hc₁ : c' = c₁)
        (vf₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nfields),
        (∀ f, vf₁ f = vfds' (f.cast (by rw [hc₁]; rfl))) →
        m.atoms[![]] ⊨ Fin.append vps_a vf₁ : (I_a.params ++ (I_a.ctors aux.sort c₁).ordinaryTele){ls_a} := by
      rintro _ rfl vf₁ hvf₁
      have : vf₁ = vfds' := funext hvf₁
      rw [this]; exact hctx_a'
    exact hgen (c.cast aux.nctors_eq.symm) hc'_eq.symm _ (fun f => by dsimp only [vfds]; congr 1)
  have hrec_a : ∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
      m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
        ((I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    have hgen : ∀ (c₁ : Fin (aux.containerSig.nctors aux.sort)) (hc₁ : c' = c₁)
        (vf₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nfields)
        (vr₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nrecFields),
        (∀ f, vf₁ f = vfds' (f.cast (by rw [hc₁]; rfl))) →
        (∀ r, vr₁ r = vrecFds' (r.cast (by rw [hc₁]; rfl))) →
        ∀ r, vr₁ r ∈ m.atoms[Fin.append vps_a vf₁]⟦
          ((I_a.ctors aux.sort c₁).recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧ := by
      rintro _ rfl vf₁ vr₁ hvf₁ hvr₁ r
      have h1 : vf₁ = vfds' := funext hvf₁
      have h2 : vr₁ = vrecFds' := funext hvr₁
      rw [h1, h2]; exact hrec_a' r
    exact hgen (c.cast aux.nctors_eq.symm) hc'_eq.symm _ _
      (fun f => by dsimp only [vfds]; congr 1) (fun r => by dsimp only [vrecFds]; congr 1)
  -- Build `ρ[![]] ⊨ γ_F : Γ_F{ls}` for `NestedIhChild`'s `TeleEqNoRec` / `IdxEqNoRec`
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      E₁.allFieldTele .here Level.param .var (.inr a) c
  let γ_F : Slots.{u} nF := Fin.append (Fin.append vps vfds) vrecFds
  have hctx_F : ρ[![]] ⊨ γ_F : Γ_F{ls} := by
    rw [Ctx.instL_append]
    have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := fun p => by
      rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hρ.atomsMap, Ctx.get_instL]
      exact hvps p
    refine SemCtx.of_reachable_denote hvps_ρ ?_
    have hft_instL : (E₁.allFieldTele .here Level.param .var (.inr a) c){ls} =
        E₁.allFieldTele .here ls .var (.inr a) c := by
      rw [Env.allFieldTele_instL]; rfl
    rw [hft_instL]
    have hblk_a : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) := by
      have h1 := Env.get_map (E₁ := E₀) (E₂ := E₁) (Env.Prefix.step .refl) aux.head
      exact (congrArg Entry.block h1).trans (Entry.block_map _ _)
    have hvps_a_ρ : ρ[![]] ⊨ vps_a : (E₁.get (.there aux.head)).block.params{ls_a} := by
      rw [hblk_a]
      have hctx_a_split := hctx_a
      rw [Ctx.instL_append, SemCtx.append_iff] at hctx_a_split
      intro q
      change vps_a q ∈ ρ[vps_a]⟦((I_a.params.map (.step .refl)){ls_a}).get q⟧
      rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
      exact hctx_a_split.1 q
    have hctx_a_ρ : ρ[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1)) :
        ((E₁.get (.there aux.head)).block.params ++
          ((E₁.get (.there aux.head)).block.ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele){ls_a} := by
      rw [hblk_a]
      intro x
      have hx := hctx_a x
      have hmap : ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).params ++
          ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele){ls_a} =
          ((I_a.params ++ (I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele){ls_a}).map (.step .refl) := by
        rw [show (I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).params = I_a.params.map (.step .refl) from rfl,
          show ((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele =
            ((I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele).map (.step .refl) from Ctor.ordinaryTele_map (.step .refl) _,
          ← Ctx.map_append, ← Ctx.map_instL]
      rw [hmap, Ctx.get_map, Expr.denote_map (.step .refl) hρ.atomsMap]
      exact hx
    have hrec_a_ρ : ∀ r, vrecFds (r.cast (aux.ctorArity_eq c).2) ∈
        ρ[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
          (((E₁.get (.there aux.head)).block.ctors aux.sort (c.cast aux.nctors_eq.symm)).recursive r).instantiatedType
            (E₁.get (.there aux.head)).block (.there aux.head) ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧ := by
      intro r; rw [hblk_a]
      have hmap : (((I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors aux.sort (c.cast aux.nctors_eq.symm)).recursive r).instantiatedType
          (I_a.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) (.there aux.head) ls_a (fun p => .var (p.castAdd _)) Subst.id =
          (((I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id).map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
        rw [RecField.instantiatedType_map]; rfl
      rw [hmap, Expr.denote_map (.step .refl) hρ.atomsMap]
      exact hrec_a r
    have hgen_ft : ∀ (k₁ k₂ : Nat) (hk₁ : (aux.containerSig.ctors aux.sort (c.cast aux.nctors_eq.symm)).nfields = k₁)
        (hk₂ : (aux.containerSig.ctors aux.sort (c.cast aux.nctors_eq.symm)).nrecFields = k₂)
        (vf : Slots.{u} k₁) (vr : Slots.{u} k₂),
        ρ[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hk₁)) :
          ((E₁.get (.there aux.head)).block.params ++ ((E₁.get (.there aux.head)).block.ctors aux.sort (c.cast aux.nctors_eq.symm)).ordinaryTele){ls_a} →
        (∀ r, vr (r.cast hk₂) ∈ ρ[Fin.append vps_a (fun f => vf (f.cast hk₁))]⟦
          (((E₁.get (.there aux.head)).block.ctors aux.sort (c.cast aux.nctors_eq.symm)).recursive r).instantiatedType
            (E₁.get (.there aux.head)).block (.there aux.head) ls_a
            (fun p => .var (p.castAdd _)) Subst.id⟧) →
        Reachable (· = vps)
          (Ctx.denote ρ ![] (Tele.castEnd (b' := ι.nparams + k₁ + k₂) (by rw [hk₁, hk₂])
            (((E₁.get (.there aux.head)).block.ctors aux.sort (c.cast aux.nctors_eq.symm)).fieldTele
              (E₁.get (.there aux.head)).block (.there aux.head) (I₁.auxLevels a ls) (I₁.auxParams .here a ls .var))))
          (Fin.append (Fin.append vps vf) vr) := by
      rintro _ _ rfl rfl vf vr h1 h2
      rw [Tele.castEnd_rfl]
      have hpsa : ∀ q, ρ[vps]⟦I₁.auxParams .here a ls .var q⟧ = vps_a q := fun q => by
        simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step,
          Expr.denote_subst, vps_a]
        congr 1
      have hlsa : I₁.auxLevels a ls = ls_a := rfl
      rw [hlsa]
      exact (reachable_fieldTele_iff (E := E₁) (η := .there aux.head) (ls := ls_a) hvps_a_ρ hpsa).mpr ⟨h1, h2⟩
    exact hgen_ft _ _ (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 vfds vrecFds hctx_a_ρ hrec_a_ρ
  -- Build constant-`∅` IHs for every `(M8)` slot `f` using `hzeroG.ihChild a c f`
  have hihs : ∀ f : Fin (ι.auxCtors a c).nIhs,
      (∅ : ZFSet.{u}) ∈ SemTele.pi
        (fun δ => Aczel.app
          (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
            (fun i => ρ[δ]⟦((aux.ctors c).ihIndices f i){ls}⟧))
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
            (fun j => δ (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))))
        (Ctx.denote ρ ![] ((aux.ctors c).ihTele f){ls}) γ_F := by
    intro f
    refine empty_mem_pi_of fun δ hreach_ih => ?_
    let vd : Slots.{u} ((ι.auxCtors a c).ihArity f) := fun j => δ (Fin.natAdd nF j)
    have hδ_eq : δ = Fin.append γ_F vd := by
      funext x; cases x using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact congrFun (Reachable.base (reach := (· = γ_F)) hreach_ih) i
      | right j => rw [Fin.append_right]
    rw [hδ_eq] at hreach_ih ⊢
    have hvd_eq : (fun j => Fin.append γ_F vd (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j)) = vd :=
      funext fun j => Fin.append_right γ_F vd j
    rw [hvd_eq]
    -- Align `c_k` with `c_k_tgt = (c.cast aux.nctors_eq.symm).cast (haux a).nctors_eq.symm` via a helper
    have hih_body :
        ∀ (c₁ : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort)) (hc₁ : c_k = c₁)
          (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields)
          (vr₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nrecFields),
          (∀ j : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields, vf₁ j = vfds_k (j.cast (by rw [hc₁]))) →
          (∀ r : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nrecFields, vr₁ r = vrecFds_k (r.cast (by rw [hc₁]))) →
          (let hv := hvalid (auxIdx a)
           ∀ (fd : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields),
             let γ_fd : Slots.{u} (ι.nparams + fd.val) :=
               Fin.append vps (fun prev => vf₁ (prev.castLE (Nat.le_of_lt fd.isLt)))
             (∀ (ht : (hv.ctors c₁).isChild fd = true),
               let pf := (hv.ctors c₁).ordChild fd ht
               vf₁ fd ∈ SemTele.pi
                 (fun δ' =>
                   match htgt : pf.target with
                   | .inl s' => sortOf (projX W_P) s' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
                   | .inr k' => auxFiber S (projY W_P) k' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
                 (Ctx.denote m.atoms ![] pf.tele{ls}) γ_fd)) →
          (let hv := hvalid (auxIdx a)
           ∀ (r : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nrecFields),
             let k' := (hv.ctors c₁).recTargetIdx r
             have hidxEq : (S k').sig.nindices (S k').sort =
                 (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).recursiveTarget r) :=
               ((hv.ctors c₁).recTargetMatch r).nindices_eq.trans ((S (auxIdx a)).fam_nindices _)
             vr₁ r ∈ SemTele.pi
               (fun δ' => auxFiber S (projY W_P) k'
                 (fun i => m.atoms[δ']⟦(Classical.choose ((hv.ctors c₁).recIdxNoHere r (i.cast hidxEq))){ls}⟧))
               (Ctx.denote m.atoms ![]
                 (ctxOfProjs (fun j => Classical.choose ((hv.ctors c₁).recTeleNoHere r j))){ls})
               (Fin.append vps vf₁)) →
          (m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁ :
            ((E₀.get (S (auxIdx a)).head).block.params ++
              ((E₀.get (S (auxIdx a)).head).block.ctors (S (auxIdx a)).sort c₁).ordinaryTele){(S (auxIdx a)).levels{ls}}) →
          c₁ = c_k_tgt →
          ∅ ∈ Aczel.app (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
            (fun i => ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f i){ls}⟧))
            (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd) := by
      intro c₁ _ vf₁ vr₁ hvf₁ hvr₁ hord₁ hrec₁ hctx₁ hc₁_eq
      subst hc₁_eq
      have hih := hzeroG.ihChild a c f
      dsimp only [NestedIhChild] at hih
      split_ifs at hih with hpos
      · -- Branch 1: Ordinary child field
        exact zero_recr_tag1_step_ord m S hvalid hρ hW_prim hW_aux a c vfds vrecFds hctx_F f vd
          hreach_ih hpos hih vf₁
          (funext fun j => (hvf₁ j).trans (congrArg vfds_k (Fin.ext rfl)))
          hord₁
      · -- Branch 2: Native recursive field
        exact zero_recr_tag1_step_rec m S hvalid hρ hvps hW_aux a c vfds vrecFds hctx_F f vd
          hreach_ih hpos hih vf₁ vr₁
          (funext fun j => (hvf₁ j).trans (congrArg vfds_k (Fin.ext rfl)))
          (fun r => (hvr₁ r).trans (congrArg vrecFds_k (Fin.ext rfl)))
          hrec₁ hctx₁
    exact hih_body c_k_tgt hck_eq
      (fun f => vfds_k (f.cast (by rw [hck_eq])))
      (fun r => vrecFds_k (r.cast (by rw [hck_eq])))
      (fun _ => rfl)
      (fun _ => rfl)
      (fun fd ht => by
        have hgen_ord : ∀ (c₁ : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort)) (hc₁ : c_k = c₁)
            (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields),
            (∀ f, vf₁ f = vfds_k (f.cast (by rw [hc₁]))) →
            ∀ (fd : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields)
              (ht : ((hvalid (auxIdx a)).ctors c₁).isChild fd = true),
              let pf := ((hvalid (auxIdx a)).ctors c₁).ordChild fd ht
              vf₁ fd ∈ SemTele.pi
                (fun δ' =>
                  match htgt : pf.target with
                  | .inl s' => sortOf (projX W_P) s' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧)
                  | .inr k' => auxFiber S (projY W_P) k' (fun i => m.atoms[δ']⟦(pf.indices (i.cast (by rw [htgt]; rfl))){ls}⟧))
                (Ctx.denote m.atoms ![] pf.tele{ls})
                (Fin.append vps (fun prev => vf₁ (prev.castLE (Nat.le_of_lt fd.isLt)))) := by
          rintro _ rfl vf₁ hvf₁ fd' ht'
          have h1 : vf₁ = vfds_k := funext hvf₁
          rw [h1]; exact (hord_k fd').2 ht'
        exact hgen_ord c_k_tgt hck_eq _ (fun _ => rfl) fd ht)
      (fun r => by
        have hgen_rec : ∀ (c₁ : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort)) (hc₁ : c_k = c₁)
            (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields)
            (vr₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nrecFields),
            (∀ f, vf₁ f = vfds_k (f.cast (by rw [hc₁]))) →
            (∀ r, vr₁ r = vrecFds_k (r.cast (by rw [hc₁]))) →
            ∀ (r : Fin ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nrecFields),
              let hv := hvalid (auxIdx a)
              let k' := (hv.ctors c₁).recTargetIdx r
              have hidxEq : (S k').sig.nindices (S k').sort =
                  (S (auxIdx a)).sig.allNindices (((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).recursiveTarget r) :=
                ((hv.ctors c₁).recTargetMatch r).nindices_eq.trans ((S (auxIdx a)).fam_nindices _)
              vr₁ r ∈ SemTele.pi
                (fun δ' => auxFiber S (projY W_P) k'
                  (fun i => m.atoms[δ']⟦(Classical.choose ((hv.ctors c₁).recIdxNoHere r (i.cast hidxEq))){ls}⟧))
                (Ctx.denote m.atoms ![]
                  (ctxOfProjs (fun j => Classical.choose ((hv.ctors c₁).recTeleNoHere r j))){ls})
                (Fin.append vps vf₁) := by
          rintro _ rfl vf₁ vr₁ hvf₁ hvr₁ r'
          have h1 : vf₁ = vfds_k := funext hvf₁
          have h2 : vr₁ = vrecFds_k := funext hvr₁
          rw [h1, h2]; exact hrec_k r'
        exact hgen_rec c_k_tgt hck_eq _ _ (fun _ => rfl) (fun _ => rfl) r)
      (by
        have hgen_ctx : ∀ (c₁ : Fin ((S (auxIdx a)).sig.nctors (S (auxIdx a)).sort)) (hc₁ : c_k = c₁)
            (vf₁ : Slots.{u} ((S (auxIdx a)).sig.ctors (S (auxIdx a)).sort c₁).nfields),
            (∀ f, vf₁ f = vfds_k (f.cast (by rw [hc₁]))) →
            m.atoms[![]] ⊨ Fin.append (stateParams S ρ ls vps (auxIdx a)) vf₁ :
              ((E₀.get (S (auxIdx a)).head).block.params ++
                ((E₀.get (S (auxIdx a)).head).block.ctors (S (auxIdx a)).sort c₁).ordinaryTele){(S (auxIdx a)).levels{ls}} := by
          rintro _ rfl vf₁ hvf₁
          have h1 : vf₁ = vfds_k := funext hvf₁
          rw [h1]; exact hctx_k
        exact hgen_ctx c_k_tgt hck_eq _ (fun _ => rfl))
      rfl
  -- Apply the auxiliary case function with `vihs := fun _ => ∅`
  have hcase := zero_caseFn_aux_apply m hρ.atomsMap (hmins (.inr a) c) hctx_a hrec_a hihs
  -- Equate target indices and constructor value with `vis` and `v`
  have hvis_fun : (fun i : Fin (ι.auxNindices a) =>
      m.atoms[Fin.append vps_a (fun f => vfds (f.cast (aux.ctorArity_eq c).1))]⟦
        ((I_a.ctors aux.sort (c.cast aux.nctors_eq.symm)).targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧) =
      (fun i : Fin (ι.auxNindices a) =>
        vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm))) := by
    funext i
    have hgen_vis : ∀ (c₁ : Fin (aux.containerSig.nctors aux.sort)) (hc₁ : c' = c₁)
        (vf₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nfields),
        (∀ f, vf₁ f = vfds' (f.cast (by rw [hc₁]; rfl))) →
        m.atoms[Fin.append vps_a vf₁]⟦((I_a.ctors aux.sort c₁).targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧ =
          vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)) := by
      rintro _ rfl vf₁ hvf₁
      have h1 : vf₁ = vfds' := funext hvf₁
      rw [h1]; exact (hvis_a' (i.cast aux.nindices_eq.symm)).symm
    exact hgen_vis (c.cast aux.nctors_eq.symm) hc'_eq.symm _ (fun f => by dsimp only [vfds]; congr 1)
  have hv_eq : m.atoms (.ctor aux.head aux.sort (c.cast aux.nctors_eq.symm) ls_a vps_a
      (fun f => vfds (f.cast (aux.ctorArity_eq c).1))
      (fun r => vrecFds (r.cast (aux.ctorArity_eq c).2))) = v := by
    have hgen_v : ∀ (c₁ : Fin (aux.containerSig.nctors aux.sort)) (hc₁ : c' = c₁)
        (vf₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nfields)
        (vr₁ : Slots.{u} (aux.containerSig.ctors aux.sort c₁).nrecFields),
        (∀ f, vf₁ f = vfds' (f.cast (by rw [hc₁]; rfl))) →
        (∀ r, vr₁ r = vrecFds' (r.cast (by rw [hc₁]; rfl))) →
        m.atoms (.ctor aux.head aux.sort c₁ ls_a vps_a vf₁ vr₁) = v := by
      rintro _ rfl vf₁ vr₁ hvf₁ hvr₁
      have h1 : vf₁ = vfds' := funext hvf₁
      have h2 : vr₁ = vrecFds' := funext hvr₁
      rw [h1, h2]; exact hv_ctor'.symm
    exact hgen_v (c.cast aux.nctors_eq.symm) hc'_eq.symm _ _
      (fun f => by dsimp only [vfds]; congr 1) (fun r => by dsimp only [vrecFds]; congr 1)
  dsimp only at hcase
  rw [hvis_fun, hv_eq] at hcase
  -- Show the motive fibre lies in `truth` via `zero_motive_mem_truth`, and conclude `∅ ∈ ...`
  obtain ⟨hreach_B, hv_B⟩ := (auxTag_mem_BOf m S).mp hmemB
  have hvis_reach : Reachable (· = vps)
      (Ctx.denote ρ ![] (E₁.allIndexTele .here ls (.inr a) .var))
      (Fin.append vps (fun i : Fin (ι.auxNindices a) =>
        vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) := by
    have hrm : Reachable (· = vps_a)
        (Ctx.denote m.atoms ![] (I_a.indices aux.sort){ls_a})
        (Fin.append vps_a (fun i => vis (i.cast (haux a).nindices_eq.symm))) :=
      (reachable_indices_of_stateEqNoRec m hρ.atomsMap hρ.selfMem hvps (haux a) vis
        (fun i => vis (i.cast (haux a).nindices_eq.symm)) (fun _ => rfl)).mp hreach_B
    have hblk_a : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) := by
      have h1 := Env.get_map (E₁ := E₀) (E₂ := E₁) (Env.Prefix.step .refl) aux.head
      exact (congrArg Entry.block h1).trans (Entry.block_map _ _)
    have hgen_idx : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂)
        (Δ : Ctx (ζ₀.snoc (.inductive ι)) 0 ι.nparams (ι.nparams + m₁))
        (ws : Slots.{u} m₁),
        Reachable (· = vps) (Ctx.denote ρ ![] Δ) (Fin.append vps ws) →
        Reachable (· = vps) (Ctx.denote ρ ![] (Tele.castEnd (by rw [hm]) Δ))
          (Fin.append vps (fun i : Fin m₂ => ws (i.cast hm.symm))) := by
      rintro _ _ rfl Δ ws hr; simpa [Tele.castEnd_rfl] using hr
    dsimp only [Env.allIndexTele]
    refine hgen_idx _ _ aux.nindices_eq _ (fun i => vis (i.cast (haux a).nindices_eq.symm)) ?_
    have hsub : Reachable (· = vps)
        (Ctx.denote ρ ![] (Ctx.substN (I₁.auxParams .here a ls .var) _
          (((E₁.get (.there aux.head)).block.indices aux.sort){ls_a})))
        (Fin.append vps (fun i => vis (i.cast (haux a).nindices_eq.symm))) := by
      rw [hblk_a]
      have hpsa : ∀ q, ρ[vps]⟦I₁.auxParams .here a ls .var q⟧ = vps_a q := fun q => by
        simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step,
          Expr.denote_subst, vps_a]; congr 1
      have hrm_ρ : Reachable (· = vps_a)
          (Ctx.denote ρ ![] ((I_a.map (.step .refl)).indices aux.sort){ls_a})
          (Fin.append vps_a (fun i => vis (i.cast (haux a).nindices_eq.symm))) := by
        refine (SemTele.reachable_iff_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
          (Δ₁ := (I_a.indices aux.sort){ls_a})
          (Δ₂ := ((I_a.map (.step .refl)).indices aux.sort){ls_a})
          (γ₁ := vps_a) (γ₂ := vps_a) (fun j δ => ?_) _).mp hrm
        change _ = ρ[Fin.append vps_a δ]⟦(((I_a.indices aux.sort).map (.step .refl)){ls_a}).proj j⟧
        rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
          Expr.denote_map (.step .refl) hρ.atomsMap]
      exact (reachable_substN_iff (ε := ρ) (ν := ![]) hpsa).mpr hrm_ρ
    exact hsub
  have hmem_sort : v ∈ ρ[Fin.append vps (fun i : Fin (ι.auxNindices a) =>
      vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))]⟦
      I₁.sortType .here (.inr a) ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    rw [InstOf_eq_of_stateEqNoRec m S hρ hvps (haux a) vis
      (fun i => vis (i.cast (haux a).nindices_eq.symm))
      (fun _ => rfl)] at hv_B
    simp only [Inductive.sortType, Inductive.auxParams, I₁, Inductive.map, AuxSort.map,
      Expr.instSelf_liftSelf_step, Expr.denote]
    change v ∈ (ρ ∘ Atom.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.ind aux.head aux.sort ls_a _ _)
    rw [congrFun hρ.atomsMap (.ind aux.head aux.sort ls_a _ _)]
    have hps_eq : (fun q => ρ[Fin.append vps (fun i : Fin (ι.auxNindices a) =>
        vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))]⟦
        (aux.params q){ls}.subst (fun p => Expr.var (p.castAdd _))⟧) = vps_a := by
      funext q
      rw [Expr.denote_subst]
      dsimp only [vps_a]
      congr 1; funext p; simp [Expr.denote, Fin.append_left]
    have his_eq : (fun i : Fin (aux.containerSig.nindices aux.sort) =>
        Fin.append vps (fun j : Fin (ι.auxNindices a) =>
          vis (j.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))
          (Fin.natAdd ι.nparams (i.cast aux.nindices_eq))) =
        (fun i => vis (i.cast (haux a).nindices_eq.symm)) := by
      funext i; simp only [Fin.append_right]; congr 1
    rw [hps_eq, his_eq]
    exact hv_B
  have htr := zero_motive_mem_truth hl0 (hms (.inr a)) hvis_reach hmem_sort
  exact empty_mem_of_mem_truth htr hcase

include hE₀ in
/-- Core zero-level recursor soundness: by `lfp_least` on `WStar`, every primary element
`primKey s vis ∈ XStar` and every auxiliary element `v ∈ InstOf (auxIdx a) vis` inhabits
its `truth`-valued motive fibre at `∅`. -/
private theorem zero_recr_core
    (hB : InductiveBlockWF E₀ I)
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hctor : ∀ s c vps' vfds' vrecFds', ρ (.ctor .here s c ls vps' vfds' vrecFds') = ∅)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧) :
    (∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      primKey s vis ∈ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅) ∧
    (∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      Reachable (· = stateParams S ρ ls vps (auxIdx a))
        (Ctx.denote m.atoms ![] ((E₀.get (S (auxIdx a)).head).block.indices (S (auxIdx a)).sort){(S (auxIdx a)).levels{ls}})
        (Fin.append (stateParams S ρ ls vps (auxIdx a)) vis) →
      v ∈ InstOf m S ρ ls vps (auxIdx a) vis →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v) := by
  let WStar₀ := WStar m S hvalid hrecIdxNoHere auxIdx haux ls vps
  let W_P : ZFSet.{u} := WStar₀.sep fun w =>
    (∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)),
      w = pair (numeral 0) (primKey s vis) →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅) ∧
    (∀ (a : Fin ι.nnested) (vis : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort))
      (v : ZFSet.{u}),
      w = pair (numeral 1) (auxTag S (auxIdx a) vis v) →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v)
  have hW_sub : W_P ⊆ WStar₀ := fun w hw => (ZFSet.mem_sep.mp hw).1
  have hW_prim : ∀ s vis, pair (numeral 0) (primKey s vis) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅ := fun s vis hw =>
    (ZFSet.mem_sep.mp hw).2.1 s vis rfl
  have hW_aux : ∀ a vis v, pair (numeral 1) (auxTag S (auxIdx a) vis v) ∈ W_P →
      ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a))
        (fun i : Fin (ι.auxNindices a) => vis (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm)))) v :=
    fun a vis v hw => (ZFSet.mem_sep.mp hw).2.2 a vis v rfl
  have hclosed : JointOp m S hvalid hrecIdxNoHere auxIdx haux ls vps W_P ⊆ W_P := by
    intro w hw
    have hw_star : w ∈ WStar₀ := by
      dsimp only [WStar₀]
      rw [← WStar_fixed m S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux)]
      exact JointOp_mono m S hvalid hrecIdxNoHere auxIdx haux ls vps hW_sub hw
    refine ZFSet.mem_sep.mpr ⟨hw_star, ?_, ?_⟩
    · intro s vis hw_eq
      subst hw_eq
      rw [JointOp, ZFSet.mem_union] at hw
      rcases hw with hw0 | hw1
      · obtain ⟨_, s', vis', hpair, hstep⟩ := ZFSet.mem_sep.mp hw0
        obtain ⟨rfl, rfl⟩ := primKey_inj (pair_inj.mp hpair).2.symm
        exact zero_recr_tag0_step m hE₀ S hvalid hB hzeroG hzero hl0 hρ hctor hvps hms hmins
          hW_sub hW_prim hW_aux hstep
      · obtain ⟨_, k', vis', v', hpair, _⟩ := ZFSet.mem_sep.mp hw1
        exact absurd (numeral_injective (pair_inj.mp hpair).1) (by decide)
    · intro a vis v hw_eq
      subst hw_eq
      rw [JointOp, ZFSet.mem_union] at hw
      rcases hw with hw0 | hw1
      · obtain ⟨_, s', vis', hpair, _⟩ := ZFSet.mem_sep.mp hw0
        exact absurd (numeral_injective (pair_inj.mp hpair).1) (by decide)
      · obtain ⟨_, k', vis', v', hpair, hstep⟩ := ZFSet.mem_sep.mp hw1
        obtain ⟨rfl, rfl, rfl⟩ := auxTag_inj (pair_inj.mp hpair).2
        have hmemB : auxTag S (auxIdx a) vis v ∈ BOf m S ρ ls vps := by
          rw [← YStar_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps]
          exact mem_projY.mpr hw_star
        exact zero_recr_tag1_step m hE₀ S hvalid hzeroG hzero hl0 hρ hvps hms hmins
          hW_sub hW_prim hW_aux hmemB hstep
  have hstar_sub : WStar₀ ⊆ W_P :=
    lfp_least
      (fun w hw => WStar_subset m S hvalid (hrecIdxNoHere := hrecIdxNoHere) (auxIdx := auxIdx) (haux := haux) (hW_sub hw))
      hclosed
  refine ⟨fun s vis hmem => ?_, fun a vis v hreach hv => ?_⟩
  · exact hW_prim s vis (hstar_sub (mem_projX.mp hmem))
  · have hmemY : auxTag S (auxIdx a) vis v ∈ YStar m S hvalid hrecIdxNoHere auxIdx haux ls vps := by
      rw [YStar_eq_BOf m hE₀ S hvalid hzeroG hzero hρ hvps]
      exact (auxTag_mem_BOf m S).mpr ⟨hreach, hv⟩
    exact hW_aux a vis v (hstar_sub (mem_projY.mp hmemY))

/-- Any iterated lambda `Ctx.lam body Δ` whose body evaluates to `∅` under every slot
environment evaluates to `∅`. -/
private theorem denote_ctx_lam_of_eq_empty {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}
    {a b : Nat} (Δ : Ctx ζ 0 a b) (body : Expr ζ 0 b)
    (hbody : ∀ δ : Slots.{u} b, ε[δ]⟦body⟧ = ∅) (γ : Slots.{u} a) :
    ε[γ]⟦Ctx.lam body Δ⟧ = ∅ := by
  induction Δ with
  | nil => exact hbody γ
  | snoc Δ ty ih =>
    exact ih (Expr.lam ty body) (fun δ => by
      simp only [Expr.denote]
      exact Aczel.lam_eq_empty fun x _ => hbody (Fin.snoc δ x))

include hE₀ in
/-- Unified primary + auxiliary consequence of `zero_recr_core` stated in terms of
`E₁.allIndexTele` and `I₁.sortType`. -/
private theorem zero_recr_sort
    (hB : InductiveBlockWF E₀ I)
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    {vps : Slots.{u} ι.nparams} {ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hρ : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    (hctor : ∀ s c vps' vfds' vrecFds', ρ (.ctor .here s c ls vps' vfds' vrecFds') = ∅)
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧)
    (t : ι.SortIdx) (vis : Slots.{u} (ι.allNindices t)) (v : ZFSet.{u})
    (hreach : Reachable (· = vps)
      (Ctx.denote ρ ![] ((E₀.snoc (.inductive I)).allIndexTele .here ls t .var)) (Fin.append vps vis))
    (hv : v ∈ ρ[Fin.append vps vis]⟦(I.map (.step (sig := .inductive ι) .refl)).sortType .here t ls
      (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧) :
    ∅ ∈ Aczel.app (Aczel.apps (vms t) vis) v := by
  have hcore := zero_recr_core m hE₀ S hvalid hB hzeroG hzero hl0 hρ hctor hvps hms hmins
  cases t with
  | inl s =>
    simp only [Inductive.sortType, Expr.denote] at hv
    have hps_id : (fun p : Fin ι.nparams => Fin.append vps vis (p.castAdd (ι.nindices s))) = vps :=
      funext fun p => Fin.append_left vps vis p
    have his_id : (fun i : Fin (ι.nindices s) => Fin.append vps vis (Fin.natAdd ι.nparams i)) = vis :=
      funext fun i => Fin.append_right vps vis i
    rw [hps_id, his_id, hρ.atTuple s vis] at hv
    obtain ⟨hkey, rfl⟩ := mem_sortOf_iff.mp hv
    exact hcore.1 s vis hkey
  | inr a =>
    let E₁ := E₀.snoc (.inductive I)
    let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let ls_a := aux.levels{ls}
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
    have hblk_a : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) :=
      Entry.block_map (E₀.get aux.head) (.step .refl)
    let vis' : Slots.{u} ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort) :=
      fun i => vis (i.cast ((haux a).nindices_eq.trans aux.nindices_eq))
    have hreach_aux : Reachable (· = vps_a) (Ctx.denote m.atoms ![] (I_a.indices aux.sort){ls_a})
        (Fin.append vps_a (fun i => vis (i.cast aux.nindices_eq))) := by
      have htele_eq : E₁.allIndexTele .here ls (.inr a) .var =
          Tele.castEnd (b' := ι.nparams + ι.auxNindices a) (by rw [aux.nindices_eq])
            (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var)) := by
        simp only [Env.allIndexTele, Inductive.indexTele, E₁]
        change Tele.castEnd _ (Ctx.substN _ _ ((((E₀.snoc (.inductive I)).get (.there aux.head)).block.indices aux.sort){ls_a})) = _
        rw [hblk_a]; rfl
      rw [htele_eq] at hreach
      have hreach_cast : Reachable (· = vps)
          (Ctx.denote ρ ![] (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var)))
          (Fin.append vps (fun i => vis (i.cast aux.nindices_eq))) := by
        have hgen : ∀ (k : Nat) (hk : aux.containerSig.nindices aux.sort = k) (vis₀ : Slots.{u} k),
            Reachable (· = vps)
              (Ctx.denote ρ ![] (Tele.castEnd (b' := ι.nparams + k) (by rw [hk])
                (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var))))
              (Fin.append vps vis₀) →
            Reachable (· = vps)
              (Ctx.denote ρ ![] (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var)))
              (Fin.append vps (fun i => vis₀ (i.cast hk))) := by
          rintro _ rfl vis₀ h; simpa [Tele.castEnd_rfl] using h
        exact hgen (ι.auxNindices a) aux.nindices_eq vis hreach
      have hpsa : ∀ q, ρ[vps]⟦I₁.auxParams .here a ls .var q⟧ = vps_a q := fun q => by
        simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step]
        change ρ[vps]⟦((aux.params q){ls}).subst Subst.id⟧ = vps_a q
        rw [Expr.subst_id]
      have hreach_ρ := (reachable_substN_iff (ε := ρ) (ν := ![]) hpsa).mp hreach_cast
      refine (SemTele.reachable_iff_of_proj_eq (ε₁ := ρ) (ε₂ := m.atoms)
        (Δ₁ := ((I_a.indices aux.sort).map (.step .refl)){ls_a})
        (Δ₂ := (I_a.indices aux.sort){ls_a})
        (γ₁ := vps_a) (γ₂ := vps_a) (fun j δ => ?_) _).mp hreach_ρ
      rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
        Expr.denote_map (.step .refl) hρ.atomsMap]
    have hreach' : Reachable (· = stateParams S ρ ls vps (auxIdx a))
        (Ctx.denote m.atoms ![] ((E₀.get (S (auxIdx a)).head).block.indices (S (auxIdx a)).sort){(S (auxIdx a)).levels{ls}})
        (Fin.append (stateParams S ρ ls vps (auxIdx a)) vis') :=
      (reachable_indices_of_stateEqNoRec m hρ.atomsMap hρ.selfMem hvps (haux a) vis'
        (fun i => vis (i.cast aux.nindices_eq)) (fun _ => rfl)).mpr hreach_aux
    have hv' : v ∈ InstOf m S ρ ls vps (auxIdx a) vis' := by
      rw [InstOf_eq_of_stateEqNoRec m S hρ hvps (haux a) vis'
        (fun i => vis (i.cast aux.nindices_eq)) (fun i => by dsimp only [vis']; congr 1)]
      simp only [Inductive.sortType, Inductive.auxParams, Inductive.map, AuxSort.map,
        Expr.instSelf_liftSelf_step, Expr.denote] at hv
      change v ∈ (ρ ∘ Atom.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.ind aux.head aux.sort ls_a _ _) at hv
      rw [congrFun hρ.atomsMap (.ind aux.head aux.sort ls_a _ _)] at hv
      have hps_eq : (fun q => ρ[Fin.append vps vis]⟦(aux.params q){ls}.subst (fun p => Expr.var (p.castAdd _))⟧) =
          vps_a := by
        funext q; rw [Expr.denote_subst]; dsimp only [vps_a]
        congr 1; funext p; simp [Expr.denote, Fin.append_left]
      have his_eq : (fun i : Fin (aux.containerSig.nindices aux.sort) =>
          Fin.append vps vis (Fin.natAdd ι.nparams (i.cast aux.nindices_eq))) =
          (fun i => vis (i.cast aux.nindices_eq)) := by
        funext i; simp [Fin.append_right]
      rw [hps_eq, his_eq] at hv
      exact hv
    have hres := hcore.2 a vis' v hreach' hv'
    have hvis_back : (fun i : Fin (ι.auxNindices a) =>
        vis' (i.cast ((I.auxSorts a).nindices_eq.symm.trans (haux a).nindices_eq.symm))) = vis := by
      funext i; dsimp only [vis']; congr 1
    rwa [hvis_back] at hres

end ZeroConstruction

/-! ### Public Step 2.5 Entrypoints: `zero_rulesSound` and `zero_publicSound` -/

private theorem zero_rulesSound_auxIota_fields {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hB : InductiveBlockWF E₀ I)
    {ls : Fin ι.nlevels → Level 0}
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ρ ε₂)
    {n : Nat} {γ : Slots.{u} n}
    {ps : Fin ι.nparams → Expr ζ₂ 0 n}
    (hvps : m.atoms[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : I.params{ls})
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₂ 0 n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₂ 0 n}
    (hfds :
      let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let η₂ := Head.here.map pre.sigs
      let aux₂ := (I₁.map pre.sigs).auxSorts a
      ∀ f : Fin (ι.auxCtors a c).ctorNfields,
        ε₂[![]; γ] ⊨ fds f ≡ fds f :
          (((E₂.get aux₂.head).block.ctors aux₂.sort (c.cast aux₂.nctors_eq.symm)).ordinary
            (f.cast (aux₂.ctorArity_eq c).1.symm)).type{(I₁.map pre.sigs).auxLevels a ls}.subst
            (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
              fun prev : Fin f.val => fds (prev.castLE f.isLt.le)))
    (hrecs :
      let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let η₂ := Head.here.map pre.sigs
      let aux₂ := (I₁.map pre.sigs).auxSorts a
      ∀ r : Fin (ι.auxCtors a c).ctorNrecFields,
        ε₂[![]; γ] ⊨ recFds r ≡ recFds r :
          (((E₂.get aux₂.head).block.ctors aux₂.sort (c.cast aux₂.nctors_eq.symm)).recursive
            (r.cast (aux₂.ctorArity_eq c).2.symm)).instantiatedType
            (E₂.get aux₂.head).block aux₂.head ((I₁.map pre.sigs).auxLevels a ls)
            ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
              fun f => fds (f.cast (aux₂.ctorArity_eq c).1))) :
    let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
    let η₂ := Head.here.map pre.sigs
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let hAr := aux.ctorArity_eq c
    let ls_a := aux.levels{ls}
    let vps := fun p => ε₂[γ]⟦ps p⟧
    let vfds := fun f => ε₂[γ]⟦fds f⟧
    let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
    (∀ q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams,
      ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧ = vps_a q) ∧
    ((E₂.get ((I₁.map pre.sigs).auxSorts a).head).block =
      (I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs) ∧
    (m.atoms[![]] ⊨ vps_a : I_a.params{ls_a}) ∧
    (m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast hAr.1)) :
      (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a}) ∧
    (∀ r : Fin (aux.containerSig.ctors aux.sort c').nrecFields,
      vrecFds (r.cast hAr.2) ∈ m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
        ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id⟧) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let η₂ := Head.here.map pre.sigs
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let hAr := aux.ctorArity_eq c
  let ls_a := aux.levels{ls}
  let vps := fun p => ε₂[γ]⟦ps p⟧
  let vfds := fun f => ε₂[γ]⟦fds f⟧
  let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  have hps_a_eq : ∀ q : Fin ((I₁.map pre.sigs).auxSorts a).containerSig.nparams,
      ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧ = vps_a q := fun q => by
    have h1 : (I₁.map pre.sigs).auxParams η₂ a ls ps q =
        ((I₁.auxParams .here a ls Expr.var q).map pre.sigs).subst ps := by
      symm
      have hm1 := Inductive.auxParams_map (pre := pre.sigs) (I := I₁) .here a (ls := ls) (ps := Expr.var) q
      have hs1 := Inductive.auxParams_subst (I := I₁.map pre.sigs) (η := η₂) (ls := ls)
        (ps := fun p => (Expr.var p).map pre.sigs) a q ps
      simpa [Expr.map.var, Expr.subst_var] using (congrArg (Expr.subst ps) hm1).trans hs1
    rw [h1, Expr.denote_subst, Expr.denote_map pre.sigs hatoms]
    simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step]
    change ρ[vps]⟦((aux.params q){ls}).subst Subst.id⟧ = vps_a q
    rw [Expr.subst_id]
  have hblk_a : (E₂.get ((I₁.map pre.sigs).auxSorts a).head).block =
      (I_a.map (.step (sig := .inductive ι) .refl)).map pre.sigs := by
    have hhd : ((I₁.map pre.sigs).auxSorts a).head = (Head.there aux.head).map pre.sigs := rfl
    rw [hhd]
    exact (congrArg Entry.block (Env.get_map pre (.there aux.head))).trans
      (by rw [Entry.block_map]; exact congrArg (Inductive.map pre.sigs) (Entry.block_map (E₀.get aux.head) (.step .refl)))
  have hvps_a : m.atoms[![]] ⊨ vps_a : I_a.params{ls_a} := by
    have hps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := fun p => by
      rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL]
      exact hvps p
    intro q
    have hdq := ((hB.auxSorts a).params q).instLevel ls
    have hsem := (soundness_noRec m hatoms_m hself hdq vps hps_ρ).mem
    have hblk1 : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) :=
      Entry.block_map (E₀.get aux.head) (.step .refl)
    change ρ[vps]⟦(aux.params q){ls}⟧ ∈
      ρ[vps]⟦((E₁.get (.there aux.head)).block.paramType aux.levels aux.params q){ls}⟧ at hsem
    rw [hblk1, Inductive.paramType_instL, ← Inductive.paramType_eq_get_subst, Expr.denote_subst] at hsem
    dsimp only [Inductive.map] at hsem
    rw [Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m] at hsem
    rw [← Ctx.get_instL]; exact hsem
  have hctx_a : m.atoms[![]] ⊨ Fin.append vps_a (fun f => vfds (f.cast hAr.1)) :
      (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} := by
    rw [Ctx.instL_append]
    refine SemCtx.of_reachable_denote hvps_a ?_
    have hordR : ∀ (k : Nat) (hk : k ≤ (aux.containerSig.ctors aux.sort c').nfields),
        Reachable (· = vps_a)
          (Ctx.denote m.atoms ![] (((I_a.ctors aux.sort c').ordinaryTeleAux k hk){ls_a}))
          (Fin.append vps_a (fun f : Fin k => vfds ((f.castLE hk).cast hAr.1))) := by
      intro k hk
      induction k with
      | zero => exact .nil (funext fun q => Fin.append_left _ _ q)
      | succ k ihk =>
        have hinit : Fin.init (α := fun _ => ZFSet.{u})
            (Fin.append (m := aux.containerSig.nparams) (n := k + 1) vps_a
              (fun f : Fin (k + 1) => vfds ((f.castLE hk).cast hAr.1))) =
            Fin.append vps_a (fun f : Fin k => vfds ((f.castLE (Nat.le_of_succ_le hk)).cast hAr.1)) := by
          funext x; cases x using Fin.addCases with
          | left q =>
            have hcast : (Fin.castAdd k q).castSucc = Fin.castAdd (k + 1) q := by ext; rfl
            simp [Fin.init, hcast, Fin.append_left]
          | right f =>
            have hcast : (Fin.natAdd aux.containerSig.nparams f).castSucc =
                Fin.natAdd aux.containerSig.nparams f.castSucc := by ext; rfl
            simp [Fin.init, hcast, Fin.append_right]
        refine .snoc (hinit ▸ ihk (Nat.le_of_succ_le hk)) ?_
        rw [hinit]
        have hf := (hfds ⟨k, hAr.1 ▸ hk⟩).mem
        dsimp only at hf
        rw [hblk_a] at hf
        have hty : (((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a}) =
            (((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a}).map (.step .refl)).map pre.sigs) := by
          simp [Inductive.map, Ctor.map, Field.map, Expr.map_instL]
        change vfds ⟨k, hAr.1 ▸ hk⟩ ∈ ε₂[γ]⟦((((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a}).subst
            (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
              (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk))))))⟧ at hf
        rw [hty] at hf
        have hds := Expr.denote_subst (ε := ε₂) (ν := ![]) (γ := γ)
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))))
          (((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a}).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        have hdm₁ := Expr.denote_map pre.sigs hatoms (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧)
          ((((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a}).map (.step (sig := .inductive ι) .refl))
        have hdm₂ := Expr.denote_map (.step (sig := .inductive ι) .refl) hatoms_m (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧)
          (((I_a.ctors aux.sort c').ordinary ⟨k, hk⟩).type{ls_a})
        rw [hds.trans (hdm₁.trans hdm₂)] at hf
        have hlast_eq : Fin.append vps_a (fun f : Fin (k + 1) => vfds ((f.castLE hk).cast hAr.1))
            (Fin.last (aux.containerSig.nparams + k)) = vfds ⟨k, hAr.1 ▸ hk⟩ := by
          rw [← Fin.natAdd_last, Fin.append_right, show (Fin.castLE hk (Fin.last k)).cast hAr.1 = ⟨k, hAr.1 ▸ hk⟩ from Fin.ext rfl]
        rw [hlast_eq]
        have hsub_eq : (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
            (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le (hAr.1 ▸ hk)))) x⟧) =
            Fin.append vps_a (fun f : Fin k => vfds ((f.castLE (Nat.le_of_succ_le hk)).cast hAr.1)) := by
          funext x; cases x using Fin.addCases with
          | left q =>
            exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_left _ _ q)).trans
              ((hps_a_eq q).trans (Fin.append_left vps_a _ q).symm)
          | right f =>
            exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_right _ _ f)).trans
              ((congrArg vfds (Fin.ext rfl)).trans
                (Fin.append_right vps_a (fun f : Fin k => vfds ((f.castLE (Nat.le_of_succ_le hk)).cast hAr.1)) f).symm)
        rwa [hsub_eq] at hf
    exact hordR (aux.containerSig.ctors aux.sort c').nfields le_rfl
  have hrec_a : ∀ r : Fin (aux.containerSig.ctors aux.sort c').nrecFields,
      vrecFds (r.cast hAr.2) ∈ m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
        ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    intro r
    have hr := (hrecs (r.cast hAr.2)).mem
    rw [hblk_a] at hr
    have hhd_a : ((I₁.map pre.sigs).auxSorts a).head = (Head.there aux.head).map pre.sigs := rfl
    have hinst : (((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').recursive r).instantiatedType
          ((I_a.map (.step .refl)).map pre.sigs) ((I₁.map pre.sigs).auxSorts a).head ls_a
          ((I₁.map pre.sigs).auxParams η₂ a ls ps)
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)))) =
        (((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl)).map pre.sigs).subst
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1))) := by
      symm
      rw [RecField.instantiatedType_map, RecField.instantiatedType_map]
      have hsub := RecField.instantiatedType_subst
        ((((I_a.ctors aux.sort c').recursive r).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        ((I_a.map (.step .refl)).map pre.sigs) ((Head.there aux.head).map pre.sigs) ls_a
        (fun p => .var (p.castAdd _)) Subst.id
        (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)))
      exact hsub.trans (by
        rw [hhd_a]
        congr 1; funext q
        simp only [Expr.subst_var]
        exact Fin.append_left ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)) q)
    have hr' : vrecFds (r.cast hAr.2) ∈ ε₂[γ]⟦
        (((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').recursive r).instantiatedType
          ((I_a.map (.step .refl)).map pre.sigs) ((I₁.map pre.sigs).auxSorts a).head ls_a
          ((I₁.map pre.sigs).auxParams η₂ a ls ps)
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1))))⟧ := by
      exact (congrArg (fun e => vrecFds (r.cast hAr.2) ∈ ε₂[γ]⟦e⟧) (by congr 1)).mp hr
    rw [hinst] at hr'
    have hds := Expr.denote_subst (ε := ε₂) (ν := ![]) (γ := γ)
      (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)))
      ((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl) |>.map pre.sigs)
    have hdm₁ := Expr.denote_map pre.sigs hatoms (ν := ![])
      (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)) x⟧)
      ((((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
        (fun p => .var (p.castAdd _)) Subst.id).map (.step (sig := .inductive ι) .refl))
    have hdm₂ := Expr.denote_map (.step (sig := .inductive ι) .refl) hatoms_m (ν := ![])
      (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)) x⟧)
      (((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
        (fun p => .var (p.castAdd _)) Subst.id)
    rw [hds.trans (hdm₁.trans hdm₂)] at hr'
    have hsub_a : (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps)
        (fun f => fds (f.cast hAr.1)) x⟧) =
        Fin.append vps_a (fun f => vfds (f.cast hAr.1)) := by
      funext x; cases x using Fin.addCases with
      | left q =>
        exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_left _ _ q)).trans
          ((hps_a_eq q).trans (Fin.append_left vps_a (fun f => vfds (f.cast hAr.1)) q).symm)
      | right f =>
        exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_right _ _ f)).trans
          (Fin.append_right vps_a (fun f => vfds (f.cast hAr.1)) f).symm
    rwa [hsub_a] at hr'
  exact ⟨hps_a_eq, hblk_a, hvps_a, hctx_a, hrec_a⟩

private theorem zero_rulesSound_auxIota_hvis {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀)
    {ls : Fin ι.nlevels → Level 0}
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    {vps : Slots.{u} ι.nparams}
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (hctx_a : m.atoms[![]] ⊨ Fin.append
      (fun q : Fin (I.auxSorts a).containerSig.nparams => ρ[vps]⟦((I.auxSorts a).params q){ls}⟧)
      (fun f => vfds (f.cast ((I.auxSorts a).ctorArity_eq c).1)) :
      ((E₀.get (I.auxSorts a).head).block.params ++
        ((E₀.get (I.auxSorts a).head).block.ctors (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm)).ordinaryTele){(I.auxSorts a).levels{ls}}) :
    let E₁ := E₀.snoc (.inductive I)
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let hAr := aux.ctorArity_eq c
    let ls_a := aux.levels{ls}
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
    let vis_a : Slots.{u} (ι.auxNindices a) :=
      fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
        ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧
    Reachable (· = vps)
      (Ctx.denote ρ ![] (E₁.allIndexTele .here ls (.inr a) .var)) (Fin.append vps vis_a) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let hAr := aux.ctorArity_eq c
  let ls_a := aux.levels{ls}
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  let vis_a : Slots.{u} (ι.auxNindices a) :=
    fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
      ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧
  dsimp only
  have hidx_a_m : Reachable (· = vps_a) (Ctx.denote m.atoms ![] (I_a.indices aux.sort){ls_a})
      (Fin.append vps_a (fun i => vis_a (i.cast aux.nindices_eq))) := by
    obtain ⟨ζ₁, E_pre, I_pre, pre₁, hhead_eq, _, hI_pre, -, -⟩ := hE₀.inductiveWF aux.head
    let pre_all : E_pre.as ⟶ E₀.as := Env.Prefix.step .refl ≫ pre₁
    have hI_eq : I_a = I_pre.map pre_all.sigs := by
      have h1 := Env.get_map pre₁ (Head.here (sig := .inductive aux.containerSig))
      rw [← hhead_eq] at h1
      have h2 : I_a = ((E_pre.snoc (.inductive I_pre)).get .here).block.map pre₁.sigs := by
        dsimp only [I_a]; rw [h1, Entry.block_map]
      rw [show ((E_pre.snoc (.inductive I_pre)).get .here).block = I_pre.map (.step .refl) from rfl] at h2
      rw [show pre_all.sigs = Sigs.Prefix.step (sig := .inductive aux.containerSig) .refl ≫ pre₁.sigs from
        Env.forget.map_comp _ _]
      simpa [Inductive.map_comp] using h2
    refine reachable_of_proj_mem m.atoms (I_a.indices aux.sort){ls_a} vps_a
      (fun i => vis_a (i.cast aux.nindices_eq)) (fun i => ?_)
    rw [← Ctx.proj_instL]
    have hti := (hI_pre.ctors aux.sort c').targetIndices i
    have hmap := Defeq.instLevel ls_a (Defeq.map pre_all hti)
    have hsem := soundness m.semDecls m.semDeclRules hE₀ hmap
      (Fin.append vps_a (fun f => vfds (f.cast hAr.1))) (by
        have hctx_eq : (Ctx.map pre_all.sigs
            (I_pre.params ++ (I_pre.ctors aux.sort c').ordinaryTele)){ls_a} =
            (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} := by
          rw [Ctx.map_append, hI_eq]; congr 1; congr 1
          exact (Ctor.ordinaryTele_map pre_all.sigs (I_pre.ctors aux.sort c')).symm
        rwa [hctx_eq])
    have hm := hsem.mem
    rw [Inductive.indexType_map, Inductive.indexType_instL] at hm
    have hti_eq : (Expr.map pre_all.sigs ((I_pre.ctors aux.sort c').targetIndices i)){ls_a} =
        ((I_a.ctors aux.sort c').targetIndices i){ls_a} := by
      rw [hI_eq]; simp [Inductive.map, Ctor.map]
    rw [hti_eq] at hm
    simp only [Inductive.indexType] at hm
    rw [Expr.denote_subst] at hm
    have hblk_idx : (I_pre.map pre_all.sigs).indices aux.sort = I_a.indices aux.sort := by rw [hI_eq]
    have hsub : (fun x => m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
        Fin.append
          (InstLevel.inst ls_a fun p : Fin aux.containerSig.nparams =>
            Expr.map pre_all.sigs (Expr.var (ζ := ζ₁) (ℓ := aux.containerSig.nlevels)
              (n := aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c').nfields) ⟨p.val, by omega⟩))
          (fun prev : Fin i.val =>
            InstLevel.inst ls_a (fun j => Expr.map pre_all.sigs ((I_pre.ctors aux.sort c').targetIndices j))
              (prev.castLE i.isLt.le)) x⟧) =
        Fin.append vps_a (fun prev : Fin i.val => vis_a ((prev.castLE i.isLt.le).cast aux.nindices_eq)) := by
      funext x; cases x using Fin.addCases with
      | left q =>
        rw [Fin.append_left, Fin.append_left]
        change Fin.append vps_a (fun f => vfds (f.cast hAr.1)) (q.castAdd _) = vps_a q
        exact Fin.append_left vps_a _ q
      | right prev =>
        rw [Fin.append_right, Fin.append_right]
        have hp_eq : (Expr.map pre_all.sigs
            ((I_pre.ctors aux.sort c').targetIndices (prev.castLE i.isLt.le))){ls_a} =
            ((I_a.ctors aux.sort c').targetIndices (prev.castLE i.isLt.le)){ls_a} := by
          rw [hI_eq]; simp [Inductive.map, Ctor.map]
        dsimp only [vis_a]
        exact (congrArg (m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦·⟧) hp_eq).trans
          (congrArg (fun j => m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦((I_a.ctors aux.sort c').targetIndices j){ls_a}⟧) (Fin.ext rfl))
    rw [hsub, hblk_idx] at hm
    have hi_eq : vis_a (i.cast aux.nindices_eq) =
        m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦((I_a.ctors aux.sort c').targetIndices i){ls_a}⟧ := by
      dsimp only [vis_a]; congr 1
    rwa [← hi_eq] at hm
  have hblk1 : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) :=
    Entry.block_map (E₀.get aux.head) (.step .refl)
  have htele_eq : E₁.allIndexTele .here ls (.inr a) .var =
      Tele.castEnd (b' := ι.nparams + ι.auxNindices a) (by rw [aux.nindices_eq])
        (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var)) := by
    simp only [Env.allIndexTele, Inductive.indexTele, E₁]
    change Tele.castEnd _ (Ctx.substN _ _ ((((E₀.snoc (.inductive I)).get (.there aux.head)).block.indices aux.sort){ls_a})) = _
    rw [hblk1]; rfl
  rw [htele_eq]
  have hpsa : ∀ q, ρ[vps]⟦I₁.auxParams .here a ls .var q⟧ = vps_a q := fun q => by
    simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step]
    change ρ[vps]⟦((aux.params q){ls}).subst Subst.id⟧ = vps_a q
    rw [Expr.subst_id]
  have hrm_ρ : Reachable (· = vps_a) (Ctx.denote ρ ![] (((I_a.indices aux.sort).map (.step .refl)){ls_a}))
      (Fin.append vps_a (fun i => vis_a (i.cast aux.nindices_eq))) := by
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
      (Δ₁ := (I_a.indices aux.sort){ls_a})
      (Δ₂ := ((I_a.indices aux.sort).map (.step .refl)){ls_a})
      (γ₁ := vps_a) (γ₂ := vps_a) (fun j δ => ?_) _).mp hidx_a_m
    rw [← Ctx.proj_instL, ← Ctx.proj_instL, ctx_proj_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) hatoms_m]
  have hsub := (reachable_substN_iff (ε := ρ) (ν := ![]) hpsa).mpr hrm_ρ
  have hgen : ∀ (k : Nat) (hk : aux.containerSig.nindices aux.sort = k) (vis₀ : Slots.{u} k),
      Reachable (· = vps)
        (Ctx.denote ρ ![] (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var)))
        (Fin.append vps (fun i => vis₀ (i.cast hk))) →
      Reachable (· = vps)
        (Ctx.denote ρ ![] (Tele.castEnd (b' := ι.nparams + k) (by rw [hk])
          (((I_a.indices aux.sort).map (.step .refl)){ls_a}.substN (I₁.auxParams .here a ls .var))))
        (Fin.append vps vis₀) := by
    rintro _ rfl vis₀ h; simpa [Tele.castEnd_rfl] using h
  exact hgen (ι.auxNindices a) aux.nindices_eq vis_a hsub

private theorem zero_rulesSound_auxIota_hctxF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ls : Fin ι.nlevels → Level 0}
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hvps_a : m.atoms[![]] ⊨
      (fun q : Fin (I.auxSorts a).containerSig.nparams => ρ[vps]⟦((I.auxSorts a).params q){ls}⟧) :
      (E₀.get (I.auxSorts a).head).block.params{(I.auxSorts a).levels{ls}})
    (hctx_a : m.atoms[![]] ⊨ Fin.append
      (fun q : Fin (I.auxSorts a).containerSig.nparams => ρ[vps]⟦((I.auxSorts a).params q){ls}⟧)
      (fun f => vfds (f.cast ((I.auxSorts a).ctorArity_eq c).1)) :
      ((E₀.get (I.auxSorts a).head).block.params ++
        ((E₀.get (I.auxSorts a).head).block.ctors (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm)).ordinaryTele){(I.auxSorts a).levels{ls}})
    (hrec_a : ∀ r : Fin ((I.auxSorts a).containerSig.ctors (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm)).nrecFields,
      vrecFds (r.cast ((I.auxSorts a).ctorArity_eq c).2) ∈
      m.atoms[Fin.append
        (fun q : Fin (I.auxSorts a).containerSig.nparams => ρ[vps]⟦((I.auxSorts a).params q){ls}⟧)
        (fun f => vfds (f.cast ((I.auxSorts a).ctorArity_eq c).1))]⟦
        (((E₀.get (I.auxSorts a).head).block.ctors (I.auxSorts a).sort (c.cast (I.auxSorts a).nctors_eq.symm)).recursive r).instantiatedType
          (E₀.get (I.auxSorts a).head).block (I.auxSorts a).head ((I.auxSorts a).levels{ls})
          (fun p => .var (p.castAdd _)) Subst.id⟧) :
    ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls} := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let aux := I.auxSorts a
  let I_a := (E₀.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  let hAr := aux.ctorArity_eq c
  let ls_a := aux.levels{ls}
  let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
  rw [Ctx.instL_append]
  have hvps_ρ : ρ[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := fun p => by
    rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL]
    exact hvps p
  refine SemCtx.of_reachable_denote hvps_ρ ?_
  have hft_instL : (E₁.allFieldTele .here Level.param .var (.inr a) c){ls} =
      E₁.allFieldTele .here ls .var (.inr a) c := by
    rw [Env.allFieldTele_instL]; rfl
  rw [hft_instL]
  have hblk1 : (E₁.get (.there aux.head)).block = I_a.map (.step .refl) :=
    Entry.block_map (E₀.get aux.head) (.step .refl)
  have hgen_ft : ∀ (nf nr : Nat)
      (hnf : (aux.containerSig.ctors aux.sort c').nfields = nf)
      (hnr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (vf : Slots.{u} nf) (vr : Slots.{u} nr),
      m.atoms[![]] ⊨ Fin.append vps_a (fun f => vf (f.cast hnf)) :
        (I_a.params ++ (I_a.ctors aux.sort c').ordinaryTele){ls_a} →
      (∀ r, vr (r.cast hnr) ∈ m.atoms[Fin.append vps_a (fun f => vf (f.cast hnf))]⟦
        ((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
          (fun p => .var (p.castAdd _)) Subst.id⟧) →
      Reachable (· = vps)
        (Ctx.denote ρ ![] (Tele.castEnd (b' := ι.nparams + nf + nr) (by rw [hnf, hnr])
          (((E₁.get (.there aux.head)).block.ctors aux.sort c').fieldTele
            (E₁.get (.there aux.head)).block (.there aux.head) ls_a (I₁.auxParams .here a ls .var))))
        (Fin.append (Fin.append vps vf) vr) := by
    rintro _ _ rfl rfl vf vr hctx_v hrec_v
    rw [Tele.castEnd_rfl]
    have hpsa_v : ∀ q, ρ[vps]⟦I₁.auxParams .here a ls .var q⟧ = vps_a q := fun q => by
      simp only [Inductive.auxParams, I₁, Inductive.map, AuxSort.map, Expr.instSelf_liftSelf_step]
      change ρ[vps]⟦((aux.params q){ls}).subst Subst.id⟧ = vps_a q
      rw [Expr.subst_id]
    have hhvps_ρ : ρ[![]] ⊨ vps_a : (E₁.get (.there aux.head)).block.params{ls_a} := fun q => by
      rw [hblk1, ← Ctx.get_instL]
      change vps_a q ∈ ρ[vps_a]⟦((I_a.params.map (.step .refl)).get q){ls_a}⟧
      rw [Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL]
      exact hvps_a q
    rw [reachable_fieldTele_iff hhvps_ρ hpsa_v]
    refine ⟨?_, ?_⟩
    · intro x
      rw [hblk1, ← Ctx.get_instL]
      have hord_map : ((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').ordinaryTele =
          (I_a.ctors aux.sort c').ordinaryTele.map (.step .refl) :=
        Ctor.ordinaryTele_map _ _
      rw [hord_map]
      change Fin.append vps_a vf x ∈ ρ[Fin.append vps_a vf]⟦
        (Ctx.get x (I_a.params.map (.step .refl) ++ (I_a.ctors aux.sort c').ordinaryTele.map (.step .refl))){ls_a}⟧
      rw [← Ctx.map_append, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL]
      exact hctx_v x
    · intro r
      have hr := hrec_v r
      rw [hblk1]
      have hinst : (((I_a.map (.step (sig := .inductive ι) .refl)).ctors aux.sort c').recursive r).instantiatedType
          (I_a.map (.step .refl)) (.there aux.head) ls_a (fun p => .var (p.castAdd _)) Subst.id =
          (((I_a.ctors aux.sort c').recursive r).instantiatedType I_a aux.head ls_a
            (fun p => .var (p.castAdd _)) Subst.id).map (.step .refl) := by
        symm
        exact RecField.instantiatedType_map (pre := .step (sig := .inductive ι) .refl)
          ((I_a.ctors aux.sort c').recursive r) I_a aux.head ls_a (fun p => .var (p.castAdd _)) Subst.id
      rw [hinst, Expr.denote_map (.step .refl) hatoms_m]
      exact hr
  exact hgen_ft (ι.auxCtors a c).ctorNfields (ι.auxCtors a c).ctorNrecFields hAr.1 hAr.2 vfds vrecFds hctx_a hrec_a

private theorem zero_rulesSound_extract_primary_ctor {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀)
    {ls : Fin ι.nlevels → Level 0}
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (pre : (E₀.snoc (.inductive I)).as ⟶ E₂.as)
    {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    (hatoms : AtomsMap pre.sigs ρ ε₂)
    {n : Nat} {γ : Slots.{u} n} {s c}
    {ps : Fin ι.nparams → Expr ζ₂ 0 n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n}
    (hvps : m.atoms[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : I.params{ls})
    (hfds : ∀ f, ε₂[![]; γ] ⊨ fds f ≡ fds f : (((E₂.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun prev : Fin f.val => fds (prev.castLE f.isLt.le)))
    (hrecs : ∀ r, ε₂[![]; γ] ⊨ recFds r ≡ recFds r :
      (((E₂.get (Head.here.map pre.sigs)).block.ctors s c).recursive r).instantiatedType
        (E₂.get (Head.here.map pre.sigs)).block (Head.here.map pre.sigs) ls ps (Fin.append ps fds)) :
    let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
    let vps := fun p => ε₂[γ]⟦ps p⟧
    let vfds := fun f => ε₂[γ]⟦fds f⟧
    let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
    (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
    (∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦
      ((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let η₂ : Head ζ₂ (.inductive ι) := Head.here.map pre.sigs
  have hblk₂ : (E₂.get η₂).block = I₁.map pre.sigs := by
    have h := Env.get_map pre (Head.here (sig := .inductive ι))
    change (E₂.get η₂).block = (E₁.get .here).block.map pre.sigs
    rw [h]; rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Ctx.instL_append]
    refine SemCtx.of_reachable_denote hvps ?_
    have hordR : ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
        Reachable (· = fun p => ε₂[γ]⟦ps p⟧)
          (Ctx.denote m.atoms ![] (((I.ctors s c).ordinaryTeleAux k hk){ls}))
          (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin k => ε₂[γ]⟦fds (f.castLE hk)⟧)) := by
      intro k hk
      induction k with
      | zero => exact .nil (funext fun p => Fin.append_left _ _ p)
      | succ k ihk =>
        have hinit : Fin.init (α := fun _ => ZFSet.{u})
            (Fin.append (m := ι.nparams) (n := k + 1) (fun p => ε₂[γ]⟦ps p⟧)
              (fun f : Fin (k + 1) => ε₂[γ]⟦fds (f.castLE hk)⟧)) =
            Fin.append (fun p => ε₂[γ]⟦ps p⟧)
              (fun f : Fin k => ε₂[γ]⟦fds (f.castLE (Nat.le_of_succ_le hk))⟧) := by
          funext x; cases x using Fin.addCases with
          | left p =>
            have hcast : (Fin.castAdd k p).castSucc = Fin.castAdd (k + 1) p := by ext; rfl
            simp [Fin.init, hcast, Fin.append_left]
          | right f =>
            have hcast : (Fin.natAdd ι.nparams f).castSucc =
                Fin.natAdd ι.nparams f.castSucc := by ext; rfl
            simp [Fin.init, hcast, Fin.append_right]
        refine .snoc (hinit ▸ ihk (Nat.le_of_succ_le hk)) ?_
        rw [hinit]
        have hf := (hfds ⟨k, hk⟩).mem
        rw [hblk₂] at hf
        have hty : ((((I₁.map pre.sigs).ctors s c).ordinary ⟨k, hk⟩).type{ls}) =
            (((((I.ctors s c).ordinary ⟨k, hk⟩).type{ls}).map (.step .refl)).map pre.sigs) := by
          simp [I₁, Inductive.map, Ctor.map, Field.map, Expr.map_instL]
        rw [hty, Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hatoms_m] at hf
        have hlast_eq : Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin (k + 1) => ε₂[γ]⟦fds (f.castLE hk)⟧)
            (Fin.last (ι.nparams + k)) = ε₂[γ]⟦fds ⟨k, hk⟩⟧ := by
          rw [← Fin.natAdd_last, Fin.append_right, show Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ from Fin.ext rfl]
        rw [hlast_eq]
        have hsub_eq : (fun x => ε₂[γ]⟦Fin.append ps (fun prev : Fin k => fds (prev.castLE (Nat.le_of_succ_le hk))) x⟧) =
            Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f : Fin k => ε₂[γ]⟦fds (f.castLE (Nat.le_of_succ_le hk))⟧) := by
          funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
        rwa [hsub_eq] at hf
    exact hordR (ι.ctors s c).nfields le_rfl
  · intro r
    have hr := (hrecs r).mem
    rw [hblk₂] at hr
    have hinst : (((I₁.map pre.sigs).ctors s c).recursive r).instantiatedType (I₁.map pre.sigs) η₂ ls ps (Fin.append ps fds) =
        ((((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id).map pre.sigs).subst
          (Fin.append ps fds) := by
      symm
      rw [RecField.instantiatedType_map]
      have hsub := RecField.instantiatedType_subst
        (((I₁.ctors s c).recursive r).map pre.sigs) (I₁.map pre.sigs) η₂ ls
        (fun p => .var (p.castAdd _)) Subst.id (Fin.append ps fds)
      exact hsub.trans (by congr 1; funext p; simp [Fin.append_left])
    rw [hinst, Expr.denote_subst, Expr.denote_map pre.sigs hatoms] at hr
    have hsub : (fun v => ε₂[γ]⟦Fin.append ps fds v⟧) =
        Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun f => ε₂[γ]⟦fds f⟧) := by
      funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    rwa [hsub] at hr

private theorem zero_rulesSound_iota_ih {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    (hctor : ∀ s c vps vfds vrecFds, ρ (.ctor .here s c ls vps vfds vrecFds) = ∅)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (hρ_at : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms' : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins' : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vfds : Slots.{u} (ι.ctors s c).nfields)
    (vrecFds : Slots.{u} (ι.ctors s c).nrecFields)
    (hctx : m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls})
    (hrec_mem : ∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦(((I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).ctors s c).recursive r).instantiatedType
        (I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    ∀ r, ∅ ∈ SemTele.pi
      (fun δ => Aczel.app
        (Aczel.apps (vms ((ι.ctors s c).recursiveTarget r))
          (fun i => ρ[δ]⟦(((I.ctors s c).recursive r).indices i){ls}⟧))
        (Aczel.apps (vrecFds r) (fun j => δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j))))
      (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele){ls}) (Fin.append vps vfds) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  intro r
  refine empty_mem_pi_of fun δ hreach_δ => ?_
  generalize hvd_eq : (fun j : Fin ((ι.ctors s c).recursiveArity r) =>
      δ (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) j)) = vd
  have hδ_eq : δ = Fin.append (Fin.append vps vfds) vd := by
    have hpre := Realizes.denote.reachable_iff _ |>.mp hreach_δ |>.1
    funext x; cases x using Fin.addCases with
    | left u => exact (congrFun hpre u).trans (Fin.append_left _ _ u).symm
    | right j => exact (congrFun hvd_eq j).trans (Fin.append_right (Fin.append vps vfds) vd j).symm
  subst hδ_eq
  have hrec_r := hrec_mem r
  have hreach_ρ : Reachable (· = Fin.append vps vfds)
      (Ctx.denote ρ ![] ((((I₁.ctors s c).recursive r).tele){ls}))
      (Fin.append (Fin.append vps vfds) vd) := by
    refine (SemTele.reachable_iff_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
      (Δ₁ := (((I.ctors s c).recursive r).tele){ls})
      (Δ₂ := ((((I₁.ctors s c).recursive r).tele){ls}))
      (γ₁ := Fin.append vps vfds) (γ₂ := Fin.append vps vfds) (fun j δ' => ?_) vd).mp hreach_δ
    rw [← Ctx.proj_instL, ← Ctx.proj_instL]
    change m.atoms[Fin.append (Fin.append vps vfds) δ']⟦(((I.ctors s c).recursive r).tele.proj j){ls}⟧ =
      ρ[Fin.append (Fin.append vps vfds) δ']⟦((((I.ctors s c).recursive r).tele.map (.step .refl)).proj j){ls}⟧
    rw [ctx_proj_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m]
  have happ : Aczel.apps (vrecFds r) vd ∈
      ρ[Fin.append (Fin.append vps vfds) vd]⟦I₁.sortType .here ((ι.ctors s c).recursiveTarget r) ls
        (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _))
        (fun i => ((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls})⟧ := by
    have hpi : ρ[Fin.append vps vfds]⟦((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls
          (fun p => .var (p.castAdd _)) Subst.id⟧ =
        SemTele.pi
          (fun δ' => ρ[δ']⟦I₁.sortType .here ((ι.ctors s c).recursiveTarget r) ls
            (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _))
            (fun i => ((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls})⟧)
          (Ctx.denote ρ ![] ((((I₁.ctors s c).recursive r).tele){ls})) (Fin.append vps vfds) := by
      rw [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id]
      exact Realizes.denotes_pi rfl (fun _ _ => by congr 2; funext p; simp) Realizes.denote
    rw [hpi] at hrec_r
    have hres := Reachable.apps_mem_of_base (reach := (· = Fin.append vps vfds)) hreach_ρ
      (fun x => Fin.append_left _ _ x) hrec_r
    simpa [Fin.append_right] using hres
  have hctx_δ : ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vd :
      ((I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive r).tele).map (.step .refl)){ls} := by
    rw [Ctx.map_append, Ctx.instL_append]
    have hctx_ρ : ρ[![]] ⊨ Fin.append vps vfds : ((I.params ++ (I.ctors s c).ordinaryTele).map (.step .refl)){ls} := by
      intro x
      rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL]
      exact hctx x
    exact SemCtx.of_reachable_denote hctx_ρ hreach_ρ
  let vis_r : Slots.{u} (ι.allNindices ((ι.ctors s c).recursiveTarget r)) :=
    fun i => ρ[Fin.append (Fin.append vps vfds) vd]⟦(((I.ctors s c).recursive r).indices i){ls}⟧
  have hidx_reach : Reachable (· = vps)
      (Ctx.denote ρ ![] (E₁.allIndexTele .here ls ((ι.ctors s c).recursiveTarget r) .var))
      (Fin.append vps vis_r) := by
    rw [reachable_allIndexTele_iff]
    intro i
    have hwf := ((hB.ctors s c).recursive r).indices i
    have hsem := (soundness_noRec m hatoms_m hself (hwf.instLevel ls) _ hctx_δ).mem
    have heq_t : (E₁.allIndexType .here Level.param ((ι.ctors s c).recursiveTarget r)
        (fun p => .var ⟨p.val, by omega⟩)
        (fun j => ((I.ctors s c).recursive r).indices j) i){ls} =
        (E₁.allIndexType .here ls ((ι.ctors s c).recursiveTarget r)
          (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩)
            (fun j => (((I.ctors s c).recursive r).indices j){ls})) := by
      rw [Env.allIndexType_instL, Env.allIndexType_subst]
      have hl : InstLevel.inst ls Level.param = ls := funext fun p => (InstLevel.inst_apply ls Level.param p).trans (Level.inst_param ls p)
      have hp : InstLevel.inst ls (fun p : Fin ι.nparams => Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
          (n := ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) ⟨p.val, by omega⟩) =
          (fun p => Expr.subst
            (Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun j => (((I.ctors s c).recursive r).indices j){ls}))
            (Expr.var (p.castAdd (ι.allNindices ((ι.ctors s c).recursiveTarget r))))) := by
        funext p; rw [Expr.subst_var, Fin.append_left]; rfl
      have hj : InstLevel.inst ls (fun j : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r)) => ((I.ctors s c).recursive r).indices j) =
          (fun j => Expr.subst
            (Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun j => (((I.ctors s c).recursive r).indices j){ls}))
            (Expr.var (Fin.natAdd ι.nparams j))) := by
        funext j; rw [Expr.subst_var, Fin.append_right]; rfl
      rw [hl, hp, hj]
    rw [heq_t, Expr.denote_subst] at hsem
    have hsub_r : (fun x => ρ[Fin.append (Fin.append vps vfds) vd]⟦
        Fin.append (fun p => Expr.var ⟨p.val, by omega⟩)
          (fun j => (((I.ctors s c).recursive r).indices j){ls}) x⟧) =
        Fin.append vps vis_r := by
      funext x; cases x using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, Expr.denote]
        have hp : (⟨p.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)) =
            (p.castAdd _).castAdd _ := by ext; rfl
        rw [hp, Fin.append_left, Fin.append_left]
      | right j => simp [Fin.append_right, vis_r]
    rwa [hsub_r] at hsem
  have hmem_sort_r : Aczel.apps (vrecFds r) vd ∈
      ρ[Fin.append vps vis_r]⟦I₁.sortType .here ((ι.ctors s c).recursiveTarget r) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    have hst_gen : ∀ (t : ι.SortIdx)
        (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) 0
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
        I₁.sortType .here t ls (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) is_t =
        (I₁.sortType .here t ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
          (Fin.append (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) is_t) := by
      intro t is_t
      cases t with
      | inl s' => simp [Inductive.sortType, Expr.subst_ind, Expr.subst_var, Fin.append_left, Fin.append_right]
      | inr a' =>
        simp only [Inductive.sortType, Expr.subst_ind]
        have hp : I₁.auxParams .here a' ls (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) =
            (fun q => (I₁.auxParams .here a' ls (fun p => Expr.var (p.castAdd (ι.auxNindices a'))) q).subst
              (Fin.append (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) is_t)) := by
          funext q
          have hs1 := Inductive.auxParams_subst (I := I₁) (η := .here) (ls := ls)
            (ps := fun p => Expr.var (p.castAdd (ι.auxNindices a'))) a' q
            (Fin.append (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) is_t)
          rw [hs1]; simp [Expr.subst_var, Fin.append_left]
        have hi : (fun i : Fin ((I₁.auxSorts a').containerSig.nindices (I₁.auxSorts a').sort) =>
            is_t (i.cast (I₁.auxSorts a').nindices_eq)) =
            (fun i => Expr.subst
              (Fin.append (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd _)) is_t)
              (Expr.var (Fin.natAdd ι.nparams (i.cast (I₁.auxSorts a').nindices_eq)))) := by
          funext i; rw [Expr.subst_var, Fin.append_right]
        rw [hp, hi]
    have hst_eq := hst_gen ((ι.ctors s c).recursiveTarget r)
      (fun i => ((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls})
    rw [hst_eq, Expr.denote_subst] at happ
    have hsub_r : (fun x => ρ[Fin.append (Fin.append vps vfds) vd]⟦
        Fin.append (fun p => Expr.var ((p.castAdd (ι.ctors s c).nfields).castAdd _))
          (fun i => ((((I₁.ctors s c).recursive r).indices i).instSelf .here){ls}) x⟧) =
        Fin.append vps vis_r := by
      funext x; cases x using Fin.addCases with
      | left p => simp [Fin.append_left, Expr.denote]
      | right i =>
        simp only [Fin.append_right, vis_r, I₁, Inductive.map, Ctor.map, RecField.map,
          Expr.instSelf_liftSelf_step]
    rwa [hsub_r] at happ
  simpa [Fin.append_right, vis_r] using
    zero_recr_sort m hE₀ S hvalid hB hzeroG hzero hl0 hρ_at hctor hvps hms' hmins'
      ((ι.ctors s c).recursiveTarget r) vis_r (Aczel.apps (vrecFds r) vd) hidx_reach hmem_sort_r

private theorem zero_rulesSound_auxIota_ih {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    {l : Level 0} (hl0 : l.eval ![] = 0)
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    (hctor : ∀ s c vps vfds vrecFds, ρ (.ctor .here s c ls vps vfds vrecFds) = ∅)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (hρ_at : LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ)
    {vms : ι.SortIdx → ZFSet.{u}}
    (hms' : ∀ t, vms t ∈ ρ[vps]⟦(E₀.snoc (.inductive I)).allMotiveType .here ls .var l t⟧)
    {vmins : (t : ι.SortIdx) → Fin (ι.allNctors t) → ZFSet.{u}}
    (hmins' : ∀ t c, vmins t c ∈ ρ[pmSlots₀ vps vms]⟦(E₀.snoc (.inductive I)).allCaseFnType .here ls psVar₀ msVar₀ t c⟧)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (vfds : Slots.{u} (ι.auxCtors a c).ctorNfields)
    (vrecFds : Slots.{u} (ι.auxCtors a c).ctorNrecFields)
    (hctx_F : ρ[![]] ⊨ Fin.append (Fin.append vps vfds) vrecFds :
      (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c){ls}) :
    ∀ f : Fin (ι.auxCtors a c).nIhs,
      ∅ ∈ SemTele.pi
        (fun δ => Aczel.app
          (Aczel.apps (vms ((ι.auxCtors a c).ihTarget f))
            (fun i => ρ[δ]⟦(((I.auxSorts a).ctors c).ihIndices f i){ls}⟧))
          (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f))
            (fun j => δ (Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) j))))
        (Ctx.denote ρ ![] (((I.auxSorts a).ctors c).ihTele f){ls})
        (Fin.append (Fin.append vps vfds) vrecFds) := by
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let aux := I.auxSorts a
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      E₁.allFieldTele .here Level.param .var (.inr a) c
  let γ_F : Slots.{u} nF := Fin.append (Fin.append vps vfds) vrecFds
  intro f
  refine empty_mem_pi_of fun δ hreach_δ => ?_
  generalize hvd_eq : (fun j : Fin ((ι.auxCtors a c).ihArity f) => δ (Fin.natAdd nF j)) = vd
  have hδ_eq : δ = Fin.append γ_F vd := by
    have hpre := (Realizes.denote.reachable_iff _).mp hreach_δ |>.1
    funext x; cases x using Fin.addCases with
    | left u => exact (congrFun hpre u).trans (Fin.append_left _ _ u).symm
    | right j => exact (congrFun hvd_eq j).trans (Fin.append_right γ_F vd j).symm
  subst hδ_eq
  have hty_eq := typeEq_noRec_denote m hatoms_m hself
    (((hB.auxSorts a).ctors c).ihConv f |>.instLevel ls) γ_F hctx_F
  have hfld_mem : Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f) ∈
      ρ[γ_F]⟦(Ctx.get ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val,
        by omega⟩ Γ_F){ls}⟧ := by
    have hidx_gen : ∀ (j : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)),
        Fin.append vfds vrecFds j = γ_F ⟨ι.nparams + j.val, by dsimp only [nF]; omega⟩ := fun j => by
      cases j using Fin.addCases with
      | left fd =>
        have hp : (⟨ι.nparams + (Fin.castAdd (ι.auxCtors a c).ctorNrecFields fd).val,
            by dsimp only [nF]; omega⟩ : Fin nF) =
            (Fin.natAdd ι.nparams fd).castAdd _ := by ext; rfl
        rw [hp]; simp [γ_F, Fin.append_left, Fin.append_right]
      | right r =>
        have hp : (⟨ι.nparams + (Fin.natAdd (ι.auxCtors a c).ctorNfields r).val,
            by dsimp only [nF]; omega⟩ : Fin nF) =
            Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields) r := by ext; dsimp [Fin.natAdd]; omega
        rw [hp]; simp [γ_F, Fin.append_right]
    rw [hidx_gen ((ι.auxCtors a c).ihFieldPos f), Ctx.get_instL]
    exact hctx_F ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val, by omega⟩
  rw [hty_eq, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hfld_mem
  have happ := Reachable.apps_mem_of_base (reach := (· = γ_F)) hreach_δ
    (fun x => Fin.append_left γ_F vd x) hfld_mem
  simp only [Fin.append_right] at happ
  have hctx_δ : ρ[![]] ⊨ Fin.append γ_F vd : (Γ_F ++ (aux.ctors c).ihTele f){ls} := by
    rw [Ctx.instL_append]; exact SemCtx.of_reachable_denote hctx_F hreach_δ
  let vis_f : Slots.{u} (ι.allNindices ((ι.auxCtors a c).ihTarget f)) :=
    fun i => ρ[Fin.append γ_F vd]⟦((aux.ctors c).ihIndices f i){ls}⟧
  have hidx_reach : Reachable (· = vps)
      (Ctx.denote ρ ![] (E₁.allIndexTele .here ls ((ι.auxCtors a c).ihTarget f) .var))
      (Fin.append vps vis_f) := by
    rw [reachable_allIndexTele_iff]
    intro i
    have hwf := (((hB.auxSorts a).ctors c).ihIndices f i).instLevel ls
    have hsem := (soundness_noRec m hatoms_m hself hwf _ hctx_δ).mem
    have heq_t : (E₁.allIndexType .here Level.param ((ι.auxCtors a c).ihTarget f)
        (fun p => .var ⟨p.val, by omega⟩) ((aux.ctors c).ihIndices f) i){ls} =
        (E₁.allIndexType .here ls ((ι.auxCtors a c).ihTarget f)
          (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun j => ((aux.ctors c).ihIndices f j){ls})) := by
      rw [Env.allIndexType_instL, Env.allIndexType_subst]
      have hl : InstLevel.inst ls Level.param = ls := funext fun p => (InstLevel.inst_apply ls Level.param p).trans (Level.inst_param ls p)
      have hp : InstLevel.inst ls (fun p : Fin ι.nparams => Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
          (n := nF + (ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
          (fun p => Expr.subst
            (Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun j => ((aux.ctors c).ihIndices f j){ls}))
            (Expr.var (p.castAdd (ι.allNindices ((ι.auxCtors a c).ihTarget f))))) := by
        funext p; rw [Expr.subst_var, Fin.append_left]; rfl
      have hj : InstLevel.inst ls ((aux.ctors c).ihIndices f) =
          (fun j => Expr.subst
            (Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun j => ((aux.ctors c).ihIndices f j){ls}))
            (Expr.var (Fin.natAdd ι.nparams j))) := by
        funext j; rw [Expr.subst_var, Fin.append_right]; rfl
      rw [hl, hp, hj]
    rw [heq_t, Expr.denote_subst] at hsem
    have hsub_f : (fun x => ρ[Fin.append γ_F vd]⟦
        Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun j => ((aux.ctors c).ihIndices f j){ls}) x⟧) =
        Fin.append vps vis_f := by
      funext x; cases x using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, Expr.denote]
        have hp : (⟨p.val, by omega⟩ : Fin (nF + (ι.auxCtors a c).ihArity f)) =
            ((p.castAdd _).castAdd _).castAdd _ := by ext; rfl
        rw [hp]; simp [γ_F, Fin.append_left]
      | right j => simp [Fin.append_right, vis_f]
    rwa [hsub_f] at hsem
  have hmem_sort_f : Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd ∈
      ρ[Fin.append vps vis_f]⟦I₁.sortType .here ((ι.auxCtors a c).ihTarget f) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    have hst_gen : ∀ (t : ι.SortIdx)
        (is_t : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (nF + (ι.auxCtors a c).ihArity f)),
        (I₁.sortType .here t Level.param (fun p => .var ⟨p.val, by omega⟩) is_t){ls} =
        (I₁.sortType .here t ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun i => (is_t i){ls})) := by
      intro t is_t
      cases t with
      | inl s' =>
        simp only [Inductive.sortType, Expr.subst_ind, Expr.subst_var, Fin.append_left, Fin.append_right]
        change Expr.ind .here s' (fun p => (Level.param p){ls})
          (fun p => Expr.var ⟨p.val, by omega⟩) (fun i => (is_t i){ls}) = _
        have hl : (fun p => (Level.param p){ls}) = ls := funext fun p => Level.inst_param ls p
        rw [hl]
      | inr a' =>
        simp only [Inductive.sortType, Expr.subst_ind]
        change Expr.ind (I₁.auxSorts a').head (I₁.auxSorts a').sort
          (InstLevel.inst ls (I₁.auxLevels a' Level.param))
          (fun q => (I₁.auxParams .here a' Level.param (fun p => .var ⟨p.val, by omega⟩) q){ls})
          (fun i => (is_t (i.cast (I₁.auxSorts a').nindices_eq)){ls}) = _
        have hl : InstLevel.inst ls (I₁.auxLevels a' Level.param) = I₁.auxLevels a' ls := by
          funext k; simp [Inductive.auxLevels, InstLevel.inst_apply]
        have hp : (fun q => (I₁.auxParams .here a' Level.param (fun p => .var ⟨p.val, by omega⟩) q){ls}) =
            (fun q => (I₁.auxParams .here a' ls (fun p => Expr.var (p.castAdd (ι.auxNindices a'))) q).subst
              (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun i => (is_t i){ls}))) := by
          funext q
          have hi1 := Inductive.auxParams_instL (I := I₁) (η := .here) (ls := Level.param)
            (ps := fun p : Fin ι.nparams => Expr.var (n := nF + (ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩)
            a' ls q
          have hs1 := Inductive.auxParams_subst (I := I₁) (η := .here) (ls := ls)
            (ps := fun p => Expr.var (p.castAdd (ι.auxNindices a'))) a' q
            (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun i => (is_t i){ls}))
          have hl0' : InstLevel.inst ls Level.param = ls := funext fun p => (InstLevel.inst_apply ls Level.param p).trans (Level.inst_param ls p)
          have hps' : InstLevel.inst ls (fun p : Fin ι.nparams => Expr.var (ζ := ζ₀.snoc (.inductive ι)) (ℓ := ι.nlevels)
              (n := nF + (ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
              (fun p => Expr.subst
                (Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun i => (is_t i){ls}))
                (Expr.var (p.castAdd (ι.auxNindices a')))) := by
            funext p; rw [Expr.subst_var, Fin.append_left]; rfl
          rw [hs1, hi1, hl0', hps']
        have hi : (fun i : Fin ((I₁.auxSorts a').containerSig.nindices (I₁.auxSorts a').sort) =>
            (is_t (i.cast (I₁.auxSorts a').nindices_eq)){ls}) =
            (fun i => Expr.subst
              (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun i => (is_t i){ls}))
              (Expr.var (Fin.natAdd ι.nparams (i.cast (I₁.auxSorts a').nindices_eq)))) := by
          funext i; rw [Expr.subst_var, Fin.append_right]
        rw [hl, hp, hi]
    have hst_eq : ((E₁.get .here).block.sortType .here ((ι.auxCtors a c).ihTarget f)
        Level.param (fun p => .var ⟨p.val, by omega⟩) ((aux.ctors c).ihIndices f)){ls} =
        (I₁.sortType .here ((ι.auxCtors a c).ihTarget f) ls
          (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).subst
          (Fin.append (fun p => .var ⟨p.val, by omega⟩) (fun i => ((aux.ctors c).ihIndices f i){ls})) :=
      hst_gen ((ι.auxCtors a c).ihTarget f) ((aux.ctors c).ihIndices f)
    rw [hst_eq, Expr.denote_subst] at happ
    have hsub_f : (fun x => ρ[Fin.append γ_F vd]⟦
        Fin.append (fun p => Expr.var ⟨p.val, by omega⟩) (fun i => ((aux.ctors c).ihIndices f i){ls}) x⟧) =
        Fin.append vps vis_f := by
      funext x; cases x using Fin.addCases with
      | left p =>
        simp only [Fin.append_left, Expr.denote]
        have hp : (⟨p.val, by omega⟩ : Fin (nF + (ι.auxCtors a c).ihArity f)) =
            ((p.castAdd _).castAdd _).castAdd _ := by ext; rfl
        rw [hp]; simp [γ_F, Fin.append_left]
      | right i => simp [Fin.append_right, vis_f]
    rwa [hsub_f] at happ
  exact zero_recr_sort m hE₀ S hvalid hB hzeroG hzero hl0 hρ_at hctor hvps hms' hmins'
    ((ι.auxCtors a c).ihTarget f) vis_f
    (Aczel.apps (Fin.append vfds vrecFds ((ι.auxCtors a c).ihFieldPos f)) vd)
    hidx_reach hmem_sort_f

/-- `Inductive.RulesSound` for a level-0 instantiation `ls` of a nested inductive block `I`
satisfying `NestedStateValid₀` and `NestedZeroGraph`.

Every primary sort evaluates to `zeroSort`, and every primary constructor and recursor
at `ls` evaluates to `∅`. -/
theorem zero_rulesSound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I) (hne : ι.nnested ≠ 0)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    (hsort : ∀ s vps vis, ρ (.ind .here s ls vps vis) =
      zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis)
    (hctor : ∀ s c vps vfds vrecFds, ρ (.ctor .here s c ls vps vfds vrecFds) = ∅)
    (hrecr : ∀ s l vps vms vmins vis vmaj, ρ (.recr .here s ls l vps vms vmins vis vmaj) = ∅) :
    Inductive.RulesSound (E₀.snoc (.inductive I)) ρ .here ls := by
  intro ζ₂ E₂ ε₂ pre hatoms
  let E₁ := E₀.snoc (.inductive I)
  let I₁ := I.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
  let η₂ := Head.here.map pre.sigs
  have hatoms_ind : ∀ {ι'} (η : Head _ (.inductive ι')) s ls' vps vis,
      ε₂ (.ind (η.map pre.sigs) s ls' vps vis) = ρ (.ind η s ls' vps vis) :=
    fun _ _ _ _ _ => congrFun hatoms (.ind _ _ _ _ _)
  have hatoms_ctor : ∀ {ι'} (η : Head _ (.inductive ι')) s c ls' vps vfds vrecFds,
      ε₂ (.ctor (η.map pre.sigs) s c ls' vps vfds vrecFds) = ρ (.ctor η s c ls' vps vfds vrecFds) :=
    fun _ _ _ _ _ _ _ => congrFun hatoms (.ctor _ _ _ _ _ _ _)
  have hatoms_recr : ∀ {ι'} (η : Head _ (.inductive ι')) s ls' l vps vms vmins vis vmaj,
      ε₂ (.recr (η.map pre.sigs) s ls' l vps vms vmins vis vmaj) = ρ (.recr η s ls' l vps vms vmins vis vmaj) :=
    fun _ _ _ _ _ _ _ _ _ => congrFun hatoms (.recr _ _ _ _ _ _ _ _ _)
  have hatoms_m_ind : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s ls' vps vis,
      ρ (.ind (.there η) s ls' vps vis) = m.atoms (.ind η s ls' vps vis) :=
    fun _ _ _ _ _ => congrFun hatoms_m (.ind _ _ _ _ _)
  have hatoms_m_ctor : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s c ls' vps vfds vrecFds,
      ρ (.ctor (.there η) s c ls' vps vfds vrecFds) = m.atoms (.ctor η s c ls' vps vfds vrecFds) :=
    fun _ _ _ _ _ _ _ => congrFun hatoms_m (.ctor _ _ _ _ _ _ _)
  have hblk₂ : (E₂.get η₂).block = I₁.map pre.sigs := by
    rw [Env.get_map pre Head.here, Entry.block_map]; rfl
  have hρ_at : ∀ {vps}, m.atoms[![]] ⊨ vps : I.params{ls} →
      LevelSortedAt m I ls vps (XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps) ρ :=
    fun hvps => ⟨hatoms_m, hself, fun s vis =>
      (hsort s _ vis).trans (zeroSort_eq_of_mem m S hvalid hrecIdxNoHere auxIdx haux hvps s vis)⟩
  -- Helper: extract `m.atoms[![]] ⊨ vps : I.params{ls}` from `hps` in `E₂`
  have extract_vps : ∀ {n : Nat} {γ : Slots.{u} n} {ps : Fin ι.nparams → Expr ζ₂ 0 n},
      (∀ p, ε₂[![]; γ] ⊨ ps p ≡ ps p : (E₂.get η₂).block.paramType ls ps p) →
      m.atoms[![]] ⊨ (fun p => ε₂[γ]⟦ps p⟧) : I.params{ls} := by
    intro n γ ps hps p
    have hp := (hps p).mem
    rw [hblk₂, ← Inductive.paramType_eq_get_subst, Expr.denote_subst] at hp
    have hget : (((I₁.map pre.sigs).params.get p){ls}) =
        (((I.params.get p){ls}).map (.step .refl)).map pre.sigs := by
      simp [I₁, Inductive.map, Ctx.get_map, Expr.map_instL]
    rw [hget, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hatoms_m, Ctx.get_instL] at hp
    exact hp
  -- Helper: extract `allMotiveType` in `E₁` under `ρ`
  have extract_ms : ∀ {n : Nat} {γ : Slots.{u} n} {l : Level 0}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} {ms : ι.SortIdx → Expr ζ₂ 0 n},
      (∀ t, ε₂[![]; γ] ⊨ ms t ≡ ms t : E₂.allMotiveType η₂ ls ps l t) →
      ∀ t, ε₂[γ]⟦ms t⟧ ∈ ρ[fun p => ε₂[γ]⟦ps p⟧]⟦E₁.allMotiveType .here ls .var l t⟧ := by
    intro n γ l ps ms hms t
    have hmt := (hms t).mem
    have hmeq : E₂.allMotiveType η₂ ls ps l t =
        ((E₁.allMotiveType .here ls .var l t).map pre.sigs).subst ps := by
      rw [Env.allMotiveType_map pre, Env.allMotiveType_subst]; rfl
    rw [hmeq, Expr.denote_subst, Expr.denote_map pre.sigs hatoms] at hmt
    exact hmt
  -- Helper: extract `allCaseFnType` in `E₁` under `ρ`
  have extract_mins : ∀ {n : Nat} {γ : Slots.{u} n}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} {ms : ι.SortIdx → Expr ζ₂ 0 n}
      {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ 0 n},
      (∀ t c, ε₂[![]; γ] ⊨ mins t c ≡ mins t c : E₂.allCaseFnType η₂ ls ps ms t c) →
      ∀ t c, ε₂[γ]⟦mins t c⟧ ∈ ρ[pmSlots₀ (fun p => ε₂[γ]⟦ps p⟧) (fun t => ε₂[γ]⟦ms t⟧)]⟦
        E₁.allCaseFnType .here ls psVar₀ msVar₀ t c⟧ := by
    intro n γ ps ms mins hmins t c
    have hmc := (hmins t c).mem
    let σ : Subst ζ₂ 0 ι.motivesEnd n :=
      Fin.append (Fin.append ps (fun s => ms (.inl s))) (fun a => ms (.inr a))
    have hcaseEq : E₂.allCaseFnType η₂ ls ps ms t c =
        ((E₁.allCaseFnType .here ls psVar₀ msVar₀ t c).map pre.sigs).subst σ := by
      rw [Env.allCaseFnType_map pre, Env.allCaseFnType_subst]
      congr 1
      · funext p; simp [σ, psVar₀, Fin.append_left]
      · funext t'; cases t' <;> simp [σ, msVar₀, Fin.append_left, Fin.append_right]
    rw [hcaseEq, Expr.denote_subst, Expr.denote_map pre.sigs hatoms] at hmc
    have hσ_den : (fun v => ε₂[γ]⟦σ v⟧) = pmSlots₀ (fun p => ε₂[γ]⟦ps p⟧) (fun t => ε₂[γ]⟦ms t⟧) := by
      funext v
      cases v using Fin.addCases with
      | left v0 => cases v0 using Fin.addCases with
        | left p => simp [σ, pmSlots₀, Fin.append_left]
        | right s => simp [σ, pmSlots₀, Fin.append_left, Fin.append_right]
      | right a => simp [σ, pmSlots₀, Fin.append_right]
    rwa [hσ_den] at hmc
  -- Helper: extract `Reachable` on `E₁.allIndexTele` from `his` in `E₂`
  have extract_vis : ∀ {n : Nat} {γ : Slots.{u} n}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} (t : ι.SortIdx)
      {is : Fin (ι.allNindices t) → Expr ζ₂ 0 n},
      (∀ i, ε₂[![]; γ] ⊨ is i ≡ is i : E₂.allIndexType η₂ ls t ps is i) →
      Reachable (· = fun p => ε₂[γ]⟦ps p⟧)
        (Ctx.denote ρ ![] (E₁.allIndexTele .here ls t .var))
        (Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun i => ε₂[γ]⟦is i⟧)) := by
    intro n γ ps t is his
    rw [reachable_allIndexTele_iff]
    intro i
    have hi := (his i).mem
    have heq : E₂.allIndexType η₂ ls t ps is i =
        ((E₁.allIndexType .here ls t (fun p => .var (p.castAdd _)) (fun j => .var (Fin.natAdd _ j)) i).map pre.sigs).subst
          (Fin.append ps is) := by
      rw [Env.allIndexType_map pre, Env.allIndexType_subst]
      congr 1
      · funext p; simp [Expr.map.var, Expr.subst_var, Fin.append_left]
      · funext j; simp [Expr.map.var, Expr.subst_var, Fin.append_right]
    rw [heq, Expr.denote_subst, Expr.denote_map pre.sigs hatoms] at hi
    have hsub : (fun x => ε₂[γ]⟦Fin.append ps is x⟧) =
        Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun i => ε₂[γ]⟦is i⟧) := by
      funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    rwa [hsub] at hi
  -- Helper: evaluate `(E₂.get η₂).block.sortType` in `ρ`
  have eval_sortType : ∀ {n : Nat} {γ : Slots.{u} n}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n} (t : ι.SortIdx)
      {is : Fin (ι.allNindices t) → Expr ζ₂ 0 n},
      ε₂[γ]⟦(E₂.get η₂).block.sortType η₂ t ls ps is⟧ =
        ρ[Fin.append (fun p => ε₂[γ]⟦ps p⟧) (fun i => ε₂[γ]⟦is i⟧)]⟦
          I₁.sortType .here t ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
    intro n γ ps t is
    rw [hblk₂]
    have heq : (I₁.map pre.sigs).sortType η₂ t ls ps is =
        ((I₁.sortType .here t ls (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))).map pre.sigs).subst
          (Fin.append ps is) := by
      cases t with
      | inl s =>
        simp [Inductive.sortType, Expr.map.ind, Expr.map.var, Expr.subst_ind, Expr.subst_var,
          Fin.append_left, Fin.append_right, η₂]
      | inr a =>
        simp only [Inductive.sortType, Expr.map.ind, Expr.subst_ind, η₂]
        congr 1
        · funext q
          have hm1 := Inductive.auxParams_map (pre := pre.sigs) (I := I₁) .here a (ls := ls)
            (ps := fun p => Expr.var (p.castAdd (ι.auxNindices a))) q
          have hs1 := Inductive.auxParams_subst (I := I₁.map pre.sigs) (η := Head.here.map pre.sigs)
            (ls := ls) (ps := fun p => (Expr.var (p.castAdd (ι.auxNindices a))).map pre.sigs) a q
            (Fin.append ps is)
          simpa [Expr.map.var, Expr.subst_var, Fin.append_left] using (congrArg (Expr.subst (Fin.append ps is)) hm1).trans hs1 |>.symm
        · funext i; simp only [Expr.map.var, Expr.subst_var, Fin.append_right]; congr 1
    rw [heq, Expr.denote_subst, Expr.denote_map pre.sigs hatoms]
    congr 1; funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  -- Helper: extract primary constructor fields in `m.atoms` and `ρ`
  have extract_primary_ctor : ∀ {n : Nat} {γ : Slots.{u} n} {s c}
      {ps : Fin ι.nparams → Expr ζ₂ 0 n}
      {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n},
      (∀ p, ε₂[![]; γ] ⊨ ps p ≡ ps p : (E₂.get η₂).block.paramType ls ps p) →
      (∀ f, ε₂[![]; γ] ⊨ fds f ≡ fds f : (((E₂.get η₂).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) →
      (∀ r, ε₂[![]; γ] ⊨ recFds r ≡ recFds r :
        (((E₂.get η₂).block.ctors s c).recursive r).instantiatedType (E₂.get η₂).block η₂ ls ps (Fin.append ps fds)) →
      let vps := fun p => ε₂[γ]⟦ps p⟧
      let vfds := fun f => ε₂[γ]⟦fds f⟧
      let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
      (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      (∀ r, vrecFds r ∈ ρ[Fin.append vps vfds]⟦
        ((I₁.ctors s c).recursive r).instantiatedType I₁ .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) :=
    fun hps hfds hrecs => zero_rulesSound_extract_primary_ctor m ρ hatoms_m pre hatoms (extract_vps hps) hfds hrecs
  -- Assemble all 6 fields of `Inductive.SemRules`
  refine
    { ind := fun {n γ s ps₁ ps₂ is₁ is₂} hps his => ?_
      ctor := fun {n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} hps hfds hrecs => ?_
      recr := fun {n γ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂} hallowed hps hms hmins his hmaj => ?_
      iota := fun {n γ l ps ms mins s c fds recFds} hallowed hps hms hmins hfds hrecs => ?_
      auxIota := fun {n γ l ps ms mins a c fds recFds} hallowed hps hms hmins hfds hrecs => ?_
      etaStruct := fun h => (hne h.no_nested).elim }
  · -- `ind`
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun i => (his i).eq]
    · simp only [Expr.denote]
      rw [hatoms_ind .here s ls _ _, hblk₂]
      exact hself s ls _ _
  · -- `ctor`
    have hps_refl : ∀ p, ε₂[![]; γ] ⊨ ps₁ p ≡ ps₁ p : (E₂.get η₂).block.paramType ls ps₁ p :=
      fun p => ⟨rfl, (hps p).mem⟩
    have hfds_refl : ∀ f, ε₂[![]; γ] ⊨ fds₁ f ≡ fds₁ f : (((E₂.get η₂).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun prev : Fin f.val => fds₁ (prev.castLE f.isLt.le)) :=
      fun f => ⟨rfl, (hfds f).mem⟩
    have hrecs_refl : ∀ r, ε₂[![]; γ] ⊨ recFds₁ r ≡ recFds₁ r :
        (((E₂.get η₂).block.ctors s c).recursive r).instantiatedType (E₂.get η₂).block η₂ ls ps₁ (Fin.append ps₁ fds₁) :=
      fun r => ⟨rfl, (hrecs r).mem⟩
    obtain ⟨hctx, hrec_mem⟩ := extract_primary_ctor hps_refl hfds_refl hrecs_refl
    have hvps := extract_vps hps_refl
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun f => (hfds f).eq,
        funext fun r => (hrecs r).eq]
    · simp only [Expr.denote]
      rw [hatoms_ctor .here s c ls _ _ _, hatoms_ind .here s ls _ _, hctor, hsort]
      have htgt : (fun i => ε₂[γ]⟦((E₂.get η₂).block.ctors s c).targetIndex ls ps₁ fds₁ i⟧) =
          (fun i => m.atoms[Fin.append (fun p => ε₂[γ]⟦ps₁ p⟧) (fun f => ε₂[γ]⟦fds₁ f⟧)]⟦
            ((I.ctors s c).targetIndices i){ls}⟧) := by
        funext i
        rw [hblk₂]
        simp only [Ctor.targetIndex, I₁, Inductive.map, Ctor.map, ← Expr.map_instL,
          Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hatoms_m]
        congr 1; funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
      rw [htgt]
      have hkey := zero_ctor_mem_XStar m hE₀ S hvalid hB hzeroG hzero (hρ_at hvps) hvps hctx hrec_mem
      rw [zeroSort_eq_of_mem m S hvalid hrecIdxNoHere auxIdx haux hvps s _]
      exact mem_sortOf_iff.mpr ⟨hkey, rfl⟩
  · -- `recr`
    have hallowed' : I₁.RecAllowed ls l := by
      rw [hblk₂] at hallowed
      exact (Inductive.recAllowed_map I₁ pre.sigs ls l).mp hallowed
    have hl0 : l.eval ![] = 0 := recAllowed_level_zero hne hzero hallowed'
    have hvps := extract_vps (fun p => ⟨rfl, (hps p).mem⟩)
    have hms' := extract_ms (fun t => ⟨rfl, (hms t).mem⟩)
    have hmins' := extract_mins (fun t c => ⟨rfl, (hmins t c).mem⟩)
    have hvis_reach := extract_vis s (fun i => ⟨rfl, (his i).mem⟩)
    have hmaj' := hmaj.mem
    rw [eval_sortType s] at hmaj'
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote, funext fun p => (hps p).eq, funext fun t => (hms t).eq,
        funext fun t => funext fun c => (hmins t c).eq, funext fun i => (his i).eq, hmaj.eq]
    · simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here s ls l _ _ _ _ _, hrecr]
      exact zero_recr_sort m hE₀ S hvalid hB hzeroG hzero hl0 (hρ_at hvps) hctor hvps hms' hmins'
        s _ _ hvis_reach hmaj'
  · -- `iota`
    have hallowed' : I₁.RecAllowed ls l := by
      rw [hblk₂] at hallowed
      exact (Inductive.recAllowed_map I₁ pre.sigs ls l).mp hallowed
    have hl0 : l.eval ![] = 0 := recAllowed_level_zero hne hzero hallowed'
    obtain ⟨hctx, hrec_mem⟩ := extract_primary_ctor hps hfds hrecs
    have hvps := extract_vps hps
    have hms' := extract_ms hms
    have hmins' := extract_mins hmins
    let vps := fun p => ε₂[γ]⟦ps p⟧
    let vfds := fun f => ε₂[γ]⟦fds f⟧
    let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
    let vms := fun t => ε₂[γ]⟦ms t⟧
    let vmins := fun t c => ε₂[γ]⟦mins t c⟧
    let vis : Slots.{u} (ι.nindices s) :=
      fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧
    have htgt : (fun i => ε₂[γ]⟦((E₂.get η₂).block.ctors s c).targetIndex ls ps fds i⟧) = vis := by
      funext i; rw [hblk₂]
      simp only [Ctor.targetIndex, I₁, Inductive.map, Ctor.map, ← Expr.map_instL,
        Expr.denote_subst, Expr.denote_map pre.sigs hatoms, Expr.denote_map (.step .refl) hatoms_m]
      congr 1; funext x; cases x using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, vps, vfds]
    have hkey : primKey s vis ∈ XStar m S hvalid hrecIdxNoHere auxIdx haux ls vps :=
      zero_ctor_mem_XStar m hE₀ S hvalid hB hzeroG hzero (hρ_at hvps) hvps hctx hrec_mem
    have hcore := zero_recr_core m hE₀ S hvalid hB hzeroG hzero hl0 (hρ_at hvps) hctor hvps hms' hmins'
    have hlhs_mem : ∅ ∈ Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅ := hcore.1 s vis hkey
    have hih_zero : ∀ r : Fin (ι.ctors s c).nrecFields,
        ε₂[γ]⟦Inductive.iotaIHs (E₂.get η₂).block η₂ ls l ps ms mins s c fds recFds r⟧ = ∅ := fun r => by
      simp only [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH]
      refine denote_ctx_lam_of_eq_empty _ _ (fun δ => ?_) γ
      simp only [Expr.denote]
      rw [hatoms_recr .here ((ι.ctors s c).recursiveTarget r) ls l _ _ _ _ _, hrecr]
    have hrhs_mem : Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c) vfds) vrecFds)
        (fun _ : Fin (ι.ctors s c).nrecFields => ∅) ∈
        Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅ := by
      have hihs := zero_rulesSound_iota_ih m hE₀ hB S hvalid hzeroG hzero hl0
        ρ hatoms_m hself hctor hvps (hρ_at hvps) hms' hmins' s c vfds vrecFds hctx hrec_mem
      have hcase := zero_caseFn_prim_apply m (hρ_at hvps).atomsMap hvps (hmins' (.inl s) c) hctx hrec_mem
        (fun r => by simpa only [Inductive.map, Ctor.map, RecField.map, Expr.instSelf_liftSelf_step] using hihs r)
      simpa [hctor, vis, Expr.denote_instL] using hcase
    have hvis_reach : Reachable (· = vps)
        (Ctx.denote ρ ![] (E₁.allIndexTele .here ls (.inl s) .var)) (Fin.append vps vis) := by
      have hctx_m := prim_targetIndices_mem_PrimaryKeys m hE₀ hB hctx
      rw [mem_PrimaryKeys] at hctx_m
      obtain ⟨s', vis', hreach_m, hpk⟩ := hctx_m
      obtain ⟨rfl, rfl⟩ := primKey_inj hpk
      rw [Env.allIndexTele_inl, Inductive.indexTele, ctx_substN_id]
      refine (SemTele.reachable_iff_of_proj_eq (ε₁ := m.atoms) (ε₂ := ρ)
        (Δ₁ := (I.indices s){ls}) (Δ₂ := (I₁.indices s){ls})
        (γ₁ := vps) (γ₂ := vps) (fun j δ => ?_) vis).mp hreach_m
      rw [← Ctx.proj_instL, ← Ctx.proj_instL]
      change m.atoms[Fin.append vps δ]⟦((I.indices s).proj j){ls}⟧ =
        ρ[Fin.append vps δ]⟦(((I.indices s).map (.step .refl)).proj j){ls}⟧
      rw [ctx_proj_map, ← Expr.map_instL, Expr.denote_map (.step .refl) hatoms_m]
    have hmem_sort : ∅ ∈ ρ[Fin.append vps vis]⟦I₁.sortType .here (.inl s) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
      simp only [Inductive.sortType, Expr.denote]
      have hps_id : (fun p : Fin ι.nparams => Fin.append vps vis (p.castAdd (ι.nindices s))) = vps :=
        funext fun p => Fin.append_left vps vis p
      have his_id : (fun i : Fin (ι.nindices s) => Fin.append vps vis (Fin.natAdd ι.nparams i)) = vis :=
        funext fun i => Fin.append_right vps vis i
      rw [hps_id, his_id, hsort s vps vis, zeroSort_eq_of_mem m S hvalid hrecIdxNoHere auxIdx haux hvps s vis]
      exact mem_sortOf_iff.mpr ⟨hkey, rfl⟩
    have htr : Aczel.app (Aczel.apps (vms (.inl s)) vis) ∅ ∈ truth :=
      zero_motive_mem_truth hl0 (hms' (.inl s)) hvis_reach hmem_sort
    have hrhs_eq : Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inl s) c) vfds) vrecFds) (fun _ => ∅) = ∅ :=
      mem_truth_eq_empty htr hrhs_mem
    refine ⟨?_, ?_⟩
    · simp only [Inductive.iotaLhs, Inductive.iotaRhs, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inl s) ls l _ _ _ _ _, hrecr]
      have hih_fun : (fun r => ε₂[γ]⟦Inductive.iotaIHs (E₂.get η₂).block η₂ ls l ps ms mins s c fds recFds r⟧) =
          fun _ => ∅ := funext hih_zero
      rw [hih_fun]
      exact hrhs_eq.symm
    · simp only [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inl s) ls l _ _ _ _ _, hatoms_ctor .here s c ls _ _ _,
        hrecr, hctor, htgt]
      exact hlhs_mem
  · -- `auxIota`
    have hallowed' : I₁.RecAllowed ls l := by
      rw [hblk₂] at hallowed
      exact (Inductive.recAllowed_map I₁ pre.sigs ls l).mp hallowed
    have hl0 : l.eval ![] = 0 := recAllowed_level_zero hne hzero hallowed'
    let aux := I.auxSorts a
    let I_a := (E₀.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let hAr := aux.ctorArity_eq c
    let ls_a := aux.levels{ls}
    let vps := fun p => ε₂[γ]⟦ps p⟧
    let vfds := fun f => ε₂[γ]⟦fds f⟧
    let vrecFds := fun r => ε₂[γ]⟦recFds r⟧
    let vms := fun t => ε₂[γ]⟦ms t⟧
    let vmins := fun t c => ε₂[γ]⟦mins t c⟧
    have hvps := extract_vps hps
    have hms' := extract_ms hms
    have hmins' := extract_mins hmins
    rw [hblk₂] at hfds hrecs
    let vps_a : Slots.{u} aux.containerSig.nparams := fun q => ρ[vps]⟦(aux.params q){ls}⟧
    obtain ⟨hps_a_eq, hblk_a, hvps_a, hctx_a, hrec_a⟩ :=
      zero_rulesSound_auxIota_fields m hB ρ hatoms_m hself pre hatoms hvps a c hfds hrecs
    let vis_a : Slots.{u} (ι.auxNindices a) :=
      fun i => m.atoms[Fin.append vps_a (fun f => vfds (f.cast hAr.1))]⟦
        ((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}⟧
    let v_ctor : ZFSet.{u} :=
      m.atoms (.ctor aux.head aux.sort c' ls_a vps_a (fun f => vfds (f.cast hAr.1)) (fun r => vrecFds (r.cast hAr.2)))
    -- Equate `auxIotaLhs`'s constructor and target indices to `v_ctor` and `vis_a`
    have hv_ctor_eq : ε₂[γ]⟦.ctor ((E₂.get η₂).block.auxSorts a).head ((E₂.get η₂).block.auxSorts a).sort
        (c.cast ((E₂.get η₂).block.auxSorts a).nctors_eq.symm) ((E₂.get η₂).block.auxLevels a ls)
        ((E₂.get η₂).block.auxParams η₂ a ls ps)
        (fun f => fds (f.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).1))
        (fun r => recFds (r.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).2))⟧ = v_ctor := by
      rw [hblk₂]
      simp only [Expr.denote]
      have h1 : ε₂ (.ctor ((Head.there aux.head).map pre.sigs) aux.sort c' ls_a
          (fun q => ε₂[γ]⟦(I₁.map pre.sigs).auxParams η₂ a ls ps q⟧)
          (fun f => vfds (f.cast hAr.1)) (fun r => vrecFds (r.cast hAr.2))) = v_ctor := by
        exact (congrFun hatoms (.ctor (.there aux.head) aux.sort c' ls_a _ _ _)).trans
          ((congrFun hatoms_m (.ctor aux.head aux.sort c' ls_a _ _ _)).trans (by
            congr 2; funext q; exact hps_a_eq q))
      exact h1
    have htgt_a : (fun i : Fin (ι.auxNindices a) =>
        ε₂[γ]⟦((E₂.get ((E₂.get η₂).block.auxSorts a).head).block.ctors
          ((E₂.get η₂).block.auxSorts a).sort (c.cast ((E₂.get η₂).block.auxSorts a).nctors_eq.symm)).targetIndex
            ((E₂.get η₂).block.auxLevels a ls) ((E₂.get η₂).block.auxParams η₂ a ls ps)
            (fun f => fds (f.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).1))
            (i.cast ((E₂.get η₂).block.auxSorts a).nindices_eq.symm)⟧) = vis_a := by
      funext i
      rw [hblk₂, hblk_a]
      unfold Ctor.targetIndex
      have hti : ((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').targetIndices
          (i.cast aux.nindices_eq.symm)){ls_a} =
          ((((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}).map
            (.step (sig := .inductive ι) .refl)).map pre.sigs := by
        simp [Inductive.map, Ctor.map, Expr.map_instL]
      have hti' : ε₂[γ]⟦Expr.subst
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)))
          (((((I_a.map (.step .refl)).map pre.sigs).ctors aux.sort c').targetIndices
            (i.cast aux.nindices_eq.symm)){ls_a})⟧ = vis_a i := by
        rw [hti]
        have hds := Expr.denote_subst (ε := ε₂) (ν := ![]) (γ := γ)
          (Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)))
          (((((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}).map (.step (sig := .inductive ι) .refl)).map pre.sigs)
        have hdm₁ := Expr.denote_map pre.sigs hatoms (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)) x⟧)
          ((((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a}).map (.step (sig := .inductive ι) .refl))
        have hdm₂ := Expr.denote_map (.step (sig := .inductive ι) .refl) hatoms_m (ν := ![])
          (fun x => ε₂[γ]⟦Fin.append ((I₁.map pre.sigs).auxParams η₂ a ls ps) (fun f => fds (f.cast hAr.1)) x⟧)
          (((I_a.ctors aux.sort c').targetIndices (i.cast aux.nindices_eq.symm)){ls_a})
        refine (hds.trans (hdm₁.trans hdm₂)).trans ?_
        congr 1; funext x; cases x using Fin.addCases with
        | left q =>
          exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_left _ _ q)).trans
            ((hps_a_eq q).trans (Fin.append_left vps_a (fun f => vfds (f.cast hAr.1)) q).symm)
        | right f =>
          exact (congrArg (ε₂[γ]⟦·⟧) (Fin.append_right _ _ f)).trans
            (Fin.append_right vps_a (fun f => vfds (f.cast hAr.1)) f).symm
      exact hti'
    -- Container constructor membership + target index reachability
    have hv_ctor_mem_a : v_ctor ∈ m.atoms (.ind aux.head aux.sort ls_a vps_a
        (fun i => vis_a (i.cast aux.nindices_eq))) := by
      have hcm := (m.sound.inductivePublic aux.head ls_a).ctor_mem
        aux.sort c' vps_a (fun f => vfds (f.cast hAr.1)) (fun r => vrecFds (r.cast hAr.2)) hctx_a hrec_a
      exact (congrArg (fun is => v_ctor ∈ m.atoms (.ind aux.head aux.sort ls_a vps_a is))
        (funext fun i => by dsimp only [vis_a]; congr 1)).mp hcm
    have hvis_a_reach : Reachable (· = vps)
        (Ctx.denote ρ ![] (E₁.allIndexTele .here ls (.inr a) .var)) (Fin.append vps vis_a) :=
      zero_rulesSound_auxIota_hvis m hE₀ ρ hatoms_m a c vfds hctx_a
    have hv_sort_a : v_ctor ∈ ρ[Fin.append vps vis_a]⟦I₁.sortType .here (.inr a) ls
        (fun p => .var (p.castAdd _)) (fun i => .var (Fin.natAdd _ i))⟧ := by
      simp only [Inductive.sortType, Inductive.auxParams, I₁, Inductive.map, AuxSort.map,
        Expr.instSelf_liftSelf_step, Expr.denote]
      change v_ctor ∈ (ρ ∘ Atom.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.ind aux.head aux.sort ls_a _ _)
      rw [congrFun hatoms_m (.ind aux.head aux.sort ls_a _ _)]
      have hps_eq : (fun q => ρ[Fin.append vps vis_a]⟦(aux.params q){ls}.subst (fun p => Expr.var (p.castAdd _))⟧) =
          vps_a := by
        funext q; rw [Expr.denote_subst]; dsimp only [vps_a]
        congr 1; funext p; simp [Expr.denote, Fin.append_left]
      have his_eq : (fun i : Fin (aux.containerSig.nindices aux.sort) =>
          Fin.append vps vis_a (Fin.natAdd ι.nparams (i.cast aux.nindices_eq))) =
          (fun i => vis_a (i.cast aux.nindices_eq)) := by
        funext i; simp [Fin.append_right]
      rw [hps_eq, his_eq]
      exact hv_ctor_mem_a
    have hlhs_mem : ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a)) vis_a) v_ctor :=
      zero_recr_sort m hE₀ S hvalid hB hzeroG hzero hl0 (hρ_at hvps) hctor hvps hms' hmins'
        (.inr a) vis_a v_ctor hvis_a_reach hv_sort_a
    have hih_zero : ∀ f : Fin (ι.auxCtors a c).nIhs,
        ε₂[γ]⟦Inductive.auxIotaIHs (E₂.get η₂).block η₂ ls l ps ms mins a c fds recFds f⟧ = ∅ := fun f => by
      simp only [Inductive.auxIotaIHs, AuxCtor.iotaIH]
      refine denote_ctx_lam_of_eq_empty _ _ (fun δ => ?_) γ
      simp only [Expr.denote]
      rw [hatoms_recr .here ((ι.auxCtors a c).ihTarget f) ls l _ _ _ _ _, hrecr]
    -- Show `RHS ∈ Aczel.app (Aczel.apps (vms (.inr a)) vis_a) v_ctor` via `zero_caseFn_aux_apply` + `AuxCtorWF`
    let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
    let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
      I.params.map (.step (sig := .inductive ι) .refl) ++
        E₁.allFieldTele .here Level.param .var (.inr a) c
    let γ_F : Slots.{u} nF := Fin.append (Fin.append vps vfds) vrecFds
    have hctx_F : ρ[![]] ⊨ γ_F : Γ_F{ls} :=
      zero_rulesSound_auxIota_hctxF m ρ hatoms_m hvps a c vfds vrecFds hvps_a hctx_a hrec_a
    have hihs_aux := zero_rulesSound_auxIota_ih m hE₀ hB S hvalid hzeroG hzero hl0
      ρ hatoms_m hself hctor hvps (hρ_at hvps) hms' hmins' a c vfds vrecFds hctx_F
    have hrhs_mem : Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds) (fun _ => ∅) ∈
        Aczel.app (Aczel.apps (vms (.inr a)) vis_a) v_ctor :=
      zero_caseFn_aux_apply m hatoms_m (hmins' (.inr a) c) hctx_a hrec_a hihs_aux
    have htr : Aczel.app (Aczel.apps (vms (.inr a)) vis_a) v_ctor ∈ truth :=
      zero_motive_mem_truth hl0 (hms' (.inr a)) hvis_a_reach hv_sort_a
    have hrhs_eq : Aczel.apps (Aczel.apps (Aczel.apps (vmins (.inr a) c) vfds) vrecFds) (fun _ => ∅) = ∅ :=
      mem_truth_eq_empty htr hrhs_mem
    refine ⟨?_, ?_⟩
    · simp only [Env.auxIotaLhs, Inductive.auxIotaRhs, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inr a) ls l _ _ _ _ _, hrecr]
      have hih_fun : (fun f => ε₂[γ]⟦Inductive.auxIotaIHs (E₂.get η₂).block η₂ ls l ps ms mins a c fds recFds f⟧) =
          fun _ => ∅ := funext hih_zero
      rw [hih_fun]
      exact hrhs_eq.symm
    · simp only [Env.auxIotaLhs, Env.auxIotaType, Inductive.motiveResult, Env.allTargetIndex,
        Inductive.auxCtorTerm, Expr.denote, Expr.denote_apps]
      rw [hatoms_recr .here (.inr a) ls l _ _ _ _ _, hrecr]
      have h1 : (fun x : Fin (ι.auxNindices a) =>
          ε₂[γ]⟦((E₂.get ((E₂.get η₂).block.auxSorts a).head).block.ctors
            ((E₂.get η₂).block.auxSorts a).sort (c.cast ((E₂.get η₂).block.auxSorts a).nctors_eq.symm)).targetIndex
              ((E₂.get η₂).block.auxLevels a ls) ((E₂.get η₂).block.auxParams η₂ a ls ps)
              (fun f => fds (f.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).1))
              (x.cast ((E₂.get η₂).block.auxSorts a).nindices_eq.symm)⟧) = vis_a := htgt_a
      have h2 : ε₂[γ]⟦.ctor ((E₂.get η₂).block.auxSorts a).head ((E₂.get η₂).block.auxSorts a).sort
          (c.cast ((E₂.get η₂).block.auxSorts a).nctors_eq.symm) ((E₂.get η₂).block.auxLevels a ls)
          ((E₂.get η₂).block.auxParams η₂ a ls ps)
          (fun f => fds (f.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).1))
          (fun r => recFds (r.cast (((E₂.get η₂).block.auxSorts a).ctorArity_eq c).2))⟧ = v_ctor := hv_ctor_eq
      simp only [Expr.denote] at h2
      change ∅ ∈ Aczel.app (Aczel.apps (vms (.inr a)) _) _
      rw [h1, h2]
      exact hlhs_mem

/-- `Inductive.PublicSound` for a level-0 instantiation `ls` of a nested inductive block `I`
satisfying `NestedStateValid₀` and `NestedZeroGraph`.

At `I.level{ls}.eval ![] = 0`, `ctorPack` and `posDecode` are vacuously satisfied,
`emptySort` follows from `zeroSort_eq_empty_of_empty`, `ordSmall`/`recSmall` transfer
directly, and `rules` is given by `zero_rulesSound`. -/
theorem zero_publicSound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I) (hne : ι.nnested ≠ 0)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    {hrecIdxNoHere : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)}
    {auxIdx : Fin ι.nnested → Fin nStates} {haux : ∀ a, StateEqNoRec E₀ I (S (auxIdx a)) (NestedState.ofAux I a)}
    (hzeroG : NestedZeroGraph S auxIdx hvalid haux)
    (hordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecSmall : ∀ s c r, TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele)
    {ls : Fin ι.nlevels → Level 0} (hzero : I.level{ls}.eval ![] = 0)
    (ρ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u})
    (hatoms_m : AtomsMap (.step .refl) m.atoms ρ)
    (hself : ∀ s ls' vps' vis', ρ (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]))
    (hsort : ∀ s vps vis, ρ (.ind .here s ls vps vis) =
      zeroSort m S hvalid hrecIdxNoHere auxIdx haux s ls vps vis)
    (hctor : ∀ s c vps vfds vrecFds, ρ (.ctor .here s c ls vps vfds vrecFds) = ∅)
    (hrecr : ∀ s l vps vms vmins vis vmaj, ρ (.recr .here s ls l vps vms vmins vis vmaj) = ∅) :
    Inductive.PublicSound (E₀.snoc (.inductive I)) ρ .here ls where
  rules := zero_rulesSound m hE₀ hB hne S hvalid hzeroG hzero ρ hatoms_m hself hsort hctor hrecr
  ordSmall := fun s c f => hordSmall s c f
  recSmall := fun s c r => by
    change TeleWF (E₀.snoc (.inductive I)) (I.map (.step (sig := .inductive ι) .refl)).LevelOK
      ((I.map (.step (sig := .inductive ι) .refl)).params ++
        ((I.map (.step (sig := .inductive ι) .refl)).ctors s c).ordinaryTele)
      (((I.map (.step (sig := .inductive ι) .refl)).ctors s c).recursive r).tele
    have h' := TeleWF.map (E₂ := E₀.snoc (.inductive I)) (.step .refl) (hrecSmall s c r)
    rw [Ctx.map_append, ← Ctor.ordinaryTele_map] at h'
    exact h'
  emptySort := fun s h0 vps vis =>
    (hsort s vps vis).trans (zeroSort_eq_empty_of_empty m S hvalid hrecIdxNoHere auxIdx haux s h0 ls vps vis)
  ctorPack := fun _ _ _ _ _ hne0 _ _ => (hne0 hzero).elim
  posDecode := fun _ _ _ _ hne0 _ _ => (hne0 hzero).elim

end NestedZero

end Metalean
