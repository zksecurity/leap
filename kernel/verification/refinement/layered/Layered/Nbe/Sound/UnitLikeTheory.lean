import Metalean.Typing.Structure
import Metalean.Typing.TypeEq
import Metalean.Typing.Inversion

/-!
# Definitional Uniqueness for Dependent Unit-Like Types

Pure Metalean derived lemmas over `Metalean.Typing.Defeq` and `Metalean.Inductive.IsStructure`:
- `UnitLikeProp E Γ T`: substitution-stable definitional uniqueness at `T`.
- Closure under typed substitution, `TypeEq`, propositions (`Prop`), dependent products (`Π`),
  and arbitrary dependent structures (`I.IsStructure s c`).
- `UnitLikeCert E Γ T`: finite positive certificate tree and its soundness `UnitLikeCert.sound`.
-/

set_option autoImplicit false

open Metalean

namespace Layered.Nbe.Sound

section Helpers

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- Composition of well-formed substitutions. -/
theorem substWF_comp {n m k : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {Γ₃ : Ctx ζ ℓ 0 k}
    {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m k}
    (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) (hτ : E[Γ₃] ⊢ τ ⊣ Γ₂) :
    E[Γ₃] ⊢ σ.comp τ ⊣ Γ₁ := by
  intro v
  simpa [Subst.comp, Expr.subst_subst] using (hσ v).substitution hτ

/-- Identity substitution is well-formed in any well-formed context. -/
theorem substWF_id {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ Subst.id ⊣ Γ := by
  intro v
  rw [Expr.subst_id]
  exact hΓ.var v

/-- Applying a function of Π-type to the fresh last variable in `Γ.snoc D`. -/
theorem app_wk_last {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v : Level ℓ}
    {D f : Expr ζ ℓ n} {H : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok)
    (hD : E[Γ] ⊢ D : .sort u)
    (hH : E[Γ.snoc D] ⊢ H : .sort v)
    (hf : E[Γ] ⊢ f : .forallE D H) :
    E[Γ.snoc D] ⊢ .app f.wk (.var (Fin.last n)) : H := by
  have hΓD : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨u, hD⟩
  have hDw : E[Γ.snoc D] ⊢ D.wk : .sort u := hD.wk D
  have hHw : E[(Γ.snoc D).snoc D.wk] ⊢ H.wkFrom n : .sort v := by
    have h := Defeq.wkFrom Γ (Ctx.snoc .nil D) D hH
    simpa [Ctx.insert, Ctx.wkFrom, Tele.append, Expr.wk] using h
  have hfw : E[Γ.snoc D] ⊢ f.wk : .forallE D.wk (H.wkFrom n) := by
    simpa [Expr.wk] using hf.wk D
  have hz : E[Γ.snoc D] ⊢ .var (Fin.last n) : D.wk := by
    simpa [Ctx.get_last] using hΓD.var (Fin.last n)
  have hinst : E[Γ.snoc D] ⊢ (H.wkFrom n).inst (.var (Fin.last n)) : .sort v := by
    simpa [Expr.inst_wkFrom_last] using hH
  simpa [Expr.inst_wkFrom_last] using Defeq.appDF hDw hHw hfw hz hinst

/-- Eta-closing an equality of weakened applications `f.wk #last ≡ g.wk #last : H` to `f ≡ g : Π D, H`. -/
theorem pi_eta_eq {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v : Level ℓ}
    {D f g : Expr ζ ℓ n} {H : Expr ζ ℓ (n + 1)}
    (hD : E[Γ] ⊢ D : .sort u)
    (hH : E[Γ.snoc D] ⊢ H : .sort v)
    (hf : E[Γ] ⊢ f : .forallE D H)
    (hg : E[Γ] ⊢ g : .forallE D H)
    (happ : E[Γ.snoc D] ⊢ .app f.wk (.var (Fin.last n)) ≡ .app g.wk (.var (Fin.last n)) : H) :
    E[Γ] ⊢ f ≡ g : .forallE D H := by
  have hDw : E[Γ.snoc D] ⊢ D.wk : .sort u := hD.wk D
  have hfw : E[Γ.snoc D] ⊢ f.wk : .forallE D.wk (H.wkFrom n) := by
    simpa [Expr.wk] using hf.wk D
  have hgw : E[Γ.snoc D] ⊢ g.wk : .forallE D.wk (H.wkFrom n) := by
    simpa [Expr.wk] using hg.wk D
  have hlam : E[Γ] ⊢ .lam D (.app f.wk (.var (Fin.last n))) ≡
      .lam D (.app g.wk (.var (Fin.last n))) : .forallE D H :=
    Defeq.lamDF hD hH hH happ happ
  have hetaF : E[Γ] ⊢ .lam D (.app f.wk (.var (Fin.last n))) ≡ f : .forallE D H :=
    Defeq.eta hD hH hDw hfw hf
  have hetaG : E[Γ] ⊢ .lam D (.app g.wk (.var (Fin.last n))) ≡ g : .forallE D H :=
    Defeq.eta hD hH hDw hgw hg
  exact hetaF.symm.trans (hlam.trans hetaG)

end Helpers

/-! ### 1. Substitution-Stable Definitional Uniqueness (`UnitLikeProp`) -/

/-- Substitution-stable definitional uniqueness at type `T` in `Γ`:
`T` is a well-formed type, and for every well-formed `Δ` and well-typed substitution `σ : Δ ⊢ σ ⊣ Γ`,
any two inhabitants of `T.subst σ` in `Δ` are definitionally equal at `T.subst σ`. -/
def UnitLikeProp {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (T : Expr ζ ℓ n) : Prop :=
  (E[Γ] ⊢ T typ) ∧
  ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {x y : Expr ζ ℓ m},
    (E[Δ] ⊢ ok) →
    (E[Δ] ⊢ σ ⊣ Γ) →
    (E[Δ] ⊢ x : T.subst σ) →
    (E[Δ] ⊢ y : T.subst σ) →
    E[Δ] ⊢ x ≡ y : T.subst σ

namespace UnitLikeProp

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- Direct instantiation of `UnitLikeProp` at the identity substitution in `Γ`. -/
theorem eq_at_id {T x y : Expr ζ ℓ n}
    (hU : UnitLikeProp E Γ T) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x : T) (hy : E[Γ] ⊢ y : T) :
    E[Γ] ⊢ x ≡ y : T := by
  simpa [Expr.subst_id] using
    hU.2 hΓ (substWF_id hΓ) (by simpa [Expr.subst_id] using hx) (by simpa [Expr.subst_id] using hy)

/-- Lemma 1a: `UnitLikeProp` is preserved by typed substitution. -/
theorem subst {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {T : Expr ζ ℓ n}
    (hσ : E[Δ] ⊢ σ ⊣ Γ) (hU : UnitLikeProp E Γ T) :
    UnitLikeProp E Δ (T.subst σ) := by
  refine ⟨hU.1.substitution hσ, ?_⟩
  intro k Δ' τ x y hΔ' hτ hx hy
  have hcomp := substWF_comp hσ hτ
  have hx' : E[Δ'] ⊢ x : T.subst (σ.comp τ) := by simpa [Expr.subst_subst] using hx
  have hy' : E[Δ'] ⊢ y : T.subst (σ.comp τ) := by simpa [Expr.subst_subst] using hy
  simpa [Expr.subst_subst] using hU.2 hΔ' hcomp hx' hy'

/-- Lemma 1b: `UnitLikeProp` is preserved by type equality (`TypeEq`). -/
theorem of_typeEq {T T' : Expr ζ ℓ n}
    (hEq : E[Γ] ⊢ T ≡ T' typ) (hU : UnitLikeProp E Γ T) :
    UnitLikeProp E Γ T' := by
  refine ⟨hEq.right, ?_⟩
  intro m Δ σ x y hΔ hσ hx hy
  have hEqσ : E[Δ] ⊢ T.subst σ ≡ T'.subst σ typ := hEq.substitution hσ
  exact hEqσ.conv (hU.2 hΔ hσ (hEqσ.symm.conv hx) (hEqσ.symm.conv hy))

/-- Lemma 1b (single-sort variant): preserved by `E[Γ] ⊢ T ≡ T' : .sort u`. -/
theorem of_defeq {u : Level ℓ} {T T' : Expr ζ ℓ n}
    (hEq : E[Γ] ⊢ T ≡ T' : .sort u) (hU : UnitLikeProp E Γ T) :
    UnitLikeProp E Γ T' :=
  hU.of_typeEq (.ofDefEq hEq)

/-- Lemma 1c: every proposition (`T : Prop`) satisfies `UnitLikeProp`. -/
theorem of_prop {T : Expr ζ ℓ n} (hT : E[Γ] ⊢ T : .prop) :
    UnitLikeProp E Γ T := by
  refine ⟨⟨.zero, hT⟩, ?_⟩
  intro m Δ σ x y _ hσ hx hy
  exact Defeq.proofIrrel (by simpa using hT.substitution hσ) hx hy

/-- Lemma 2: dependent products into a unit-like codomain are unit-like. -/
theorem forallE {u : Level ℓ} {A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hA : E[Γ] ⊢ A : .sort u) (hB : UnitLikeProp E (Γ.snoc A) B) :
    UnitLikeProp E Γ (.forallE A B) := by
  obtain ⟨v, hBv⟩ := hB.1
  refine ⟨⟨.imax u v, .forallEDF hA hBv hBv⟩, ?_⟩
  intro m Δ σ x y hΔ hσ hx hy
  have hD : E[Δ] ⊢ A.subst σ : .sort u := hA.substitution hσ
  have hσl : E[Δ.snoc (A.subst σ)] ⊢ σ.lift ⊣ Γ.snoc A := SubstWF.lift ⟨u, hA⟩ hσ
  have hΔD : E[Δ.snoc (A.subst σ)] ⊢ ok := hΔ.snoc ⟨u, hD⟩
  have hH : E[Δ.snoc (A.subst σ)] ⊢ B.subst σ.lift : .sort v := hBv.substitution hσl
  have hx' : E[Δ] ⊢ x : .forallE (A.subst σ) (B.subst σ.lift) := by
    simpa [Expr.subst_forallE] using hx
  have hy' : E[Δ] ⊢ y : .forallE (A.subst σ) (B.subst σ.lift) := by
    simpa [Expr.subst_forallE] using hy
  have hxApp := app_wk_last hΔ hD hH hx'
  have hyApp := app_wk_last hΔ hD hH hy'
  have hAppEq : E[Δ.snoc (A.subst σ)] ⊢
      .app x.wk (.var (Fin.last m)) ≡ .app y.wk (.var (Fin.last m)) : B.subst σ.lift :=
    hB.2 hΔD hσl hxApp hyApp
  simpa [Expr.subst_forallE] using pi_eta_eq hD hH hx' hy' hAppEq

end UnitLikeProp

/-! ### 2. Dependent Structure Field Telescope & Lemma 3–4 -/

section StructureTelescope

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

/-- Weakening a parameter vector across `k` field binders. -/
def wkParamsN (ps : Fin ι.nparams → Expr ζ ℓ n) (k : Nat) :
    Fin ι.nparams → Expr ζ ℓ (n + k) :=
  fun p => (ps p).wkN k

/-- The `k` field variables `n, n+1, ..., n+k-1` in declaration order at depth `n + k`. -/
def fieldVars (n k : Nat) : Fin k → Expr ζ ℓ (n + k) :=
  fun i => .var ⟨n + i.val, by omega⟩

/-- The `f`-th field domain type at depth `n + f.val`: parameters weakened across `f.val`
binders and earlier fields given by `fieldVars n f.val`. -/
def structFieldTy (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (f : Fin (ι.ctors s c).nfields) :
    Expr ζ ℓ (n + f.val) :=
  Inductive.IsStructure.projTypeWith I ls (wkParamsN ps f.val) f (fieldVars n f.val)

/-- The telescope prefix `Γ_k` extending `Γ` with the first `k` field domains of `c`. -/
def structFieldCtx (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    (Γ : Ctx ζ ℓ 0 n) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    (k : Nat) → k ≤ (ι.ctors s c).nfields → Ctx ζ ℓ 0 (n + k)
  | 0, _ => Γ
  | k + 1, hk =>
    (structFieldCtx I ls Γ ps k (Nat.le_of_succ_le hk)).snoc
      (structFieldTy I ls ps ⟨k, hk⟩)

/-- Extending a substitution `σ : Subst ζ ℓ n m` by `k` field terms `q : Fin k → Expr ζ ℓ m`. -/
def extendFields {m : Nat} (σ : Subst ζ ℓ n m) :
    (k : Nat) → (Fin k → Expr ζ ℓ m) → Subst ζ ℓ (n + k) m
  | 0, _ => σ
  | k + 1, q =>
    (extendFields σ k (fun i => q i.castSucc)).extend (q (Fin.last k))

private theorem extendFields_left {m : Nat} (σ : Subst ζ ℓ n m) (k : Nat)
    (q : Fin k → Expr ζ ℓ m) (v : Var n) :
    extendFields σ k q ⟨v.val, by omega⟩ = σ v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((extendFields σ k (fun i => q i.castSucc)).extend (q (Fin.last k)))
      (Fin.castSucc ⟨v.val, by omega⟩) = σ v
    rw [Subst.extend_castSucc]
    exact ih (fun i => q i.castSucc)

private theorem extendFields_right {m : Nat} (σ : Subst ζ ℓ n m) (k : Nat)
    (q : Fin k → Expr ζ ℓ m) (i : Fin k) :
    extendFields σ k q ⟨n + i.val, by omega⟩ = q i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      have hlast : (⟨n + (Fin.last k).val, by omega⟩ : Var (n + (k + 1))) = Fin.last (n + k) :=
        Fin.ext (by simp [Fin.last])
      rw [hlast]
      simp [extendFields]
    | cast i =>
      have hcast : (⟨n + i.castSucc.val, by omega⟩ : Var (n + (k + 1))) =
          Fin.castSucc ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩ :=
        Fin.ext (by simp [Fin.castSucc])
      rw [hcast]
      change ((extendFields σ k (fun j => q j.castSucc)).extend (q (Fin.last k)))
        (Fin.castSucc ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩) = q i.castSucc
      rw [Subst.extend_castSucc]
      exact ih (fun j => q j.castSucc) i

private theorem wkN_subst_extendFields {m : Nat} (e : Expr ζ ℓ n)
    (σ : Subst ζ ℓ n m) (k : Nat) (q : Fin k → Expr ζ ℓ m) :
    (e.wkN k).subst (extendFields σ k q) = e.subst σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((e.wkN k).wk).subst ((extendFields σ k (fun i => q i.castSucc)).extend (q (Fin.last k))) =
      e.subst σ
    rw [Expr.wk_subst_extend]
    exact ih (fun i => q i.castSucc)

/-- Lemma 3 (substitution identity): `A_k[σ_k] = F(k, ps[σ], q)`. -/
theorem structFieldTy_subst_extendFields {m : Nat} (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (σ : Subst ζ ℓ n m) (f : Fin (ι.ctors s c).nfields)
    (q : Fin f.val → Expr ζ ℓ m) :
    (structFieldTy I ls ps f).subst (extendFields σ f.val q) =
      Inductive.IsStructure.projTypeWith I ls (fun p => (ps p).subst σ) f q := by
  simp only [structFieldTy, Inductive.IsStructure.projTypeWith, Expr.subst_subst]
  congr 1
  funext v
  simp only [Subst.comp]
  cases v using Fin.addCases with
  | left p =>
    simp only [Fin.append_left, wkParamsN]
    exact wkN_subst_extendFields (ps p) σ f.val q
  | right i =>
    simp only [Fin.append_right, fieldVars, Expr.subst_var]
    exact extendFields_right σ f.val q i

/-- Lemma 3 (substitution typing): extending `σ : Δ ⊢ σ ⊣ Γ` by field terms `q_j : F(j, ps[σ], q_{<j})`
yields a well-formed substitution `Δ ⊢ σ_k ⊣ Γ_k`. -/
theorem extendFields_substWF {E : Env ζ} {m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    {η : Head ζ (.inductive ι)} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (σ : Subst ζ ℓ n m)
    (hσ : E[Δ] ⊢ σ ⊣ Γ)
    (k : Nat) (hk : k ≤ (ι.ctors s c).nfields)
    (q : Fin k → Expr ζ ℓ m)
    (hq : ∀ j : Fin k, E[Δ] ⊢ q j :
      Inductive.IsStructure.projTypeWith (E.get η).block ls (fun p => (ps p).subst σ)
        (j.castLE hk) (fun earlier => q (earlier.castLE j.isLt.le))) :
    E[Δ] ⊢ extendFields σ k q ⊣ structFieldCtx (E.get η).block ls Γ ps k hk := by
  induction k with
  | zero => exact hσ
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk) (fun i => q i.castSucc) (fun j => hq j.castSucc)
    have hlast : E[Δ] ⊢ q (Fin.last k) :
        (structFieldTy (E.get η).block ls ps ⟨k, hk⟩).subst
          (extendFields σ k (fun i => q i.castSucc)) := by
      rw [structFieldTy_subst_extendFields (f := ⟨k, hk⟩)]
      exact hq (Fin.last k)
    exact SubstEq.extend hlast ih'

/-- Lemma 4 (dependent structure): if every field domain `A_j` satisfies `UnitLikeProp` in `Γ_j`,
then the structure type `S = .ind η s ls ps h.indices` satisfies `UnitLikeProp` in `Γ`. -/
theorem UnitLikeProp.structure {E : Env ζ} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hB : InductiveWF E η)
    (h : (E.get η).block.IsStructure s c)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hfields : ∀ f : Fin (ι.ctors s c).nfields,
      UnitLikeProp E
        (structFieldCtx (E.get η).block ls Γ ps f.val (Nat.le_of_lt f.isLt))
        (structFieldTy (E.get η).block ls ps f)) :
    UnitLikeProp E Γ (.ind η s ls ps h.indices) := by
  refine ⟨⟨(E.get η).block.level{ls}, h.indType hps⟩, ?_⟩
  intro m Δ σ x y hΔ hσ hx hy
  have hpsσ : ∀ p, E[Δ] ⊢ (ps p).subst σ :
      (E.get η).block.paramType ls (fun p => (ps p).subst σ) p := fun p => by
    simpa [Inductive.paramType_subst] using (hps p).substitution hσ
  have hIndSub : (.ind η s ls ps h.indices : Expr ζ ℓ n).subst σ =
      .ind η s ls (fun p => (ps p).subst σ) h.indices := by
    rw [Expr.subst_ind, h.indices_eq fun i => Expr.subst σ (h.indices i)]
  rw [hIndSub] at hx hy ⊢
  let p := fun i => (ps i).subst σ
  let X : Fin (ι.ctors s c).nfields → Expr ζ ℓ m := fun f => h.projTerm η ls p f x
  let Y : Fin (ι.ctors s c).nfields → Expr ζ ℓ m := fun f => h.projTerm η ls p f y
  have hXty : ∀ f, E[Δ] ⊢ X f :
      Inductive.IsStructure.projTypeWith (E.get η).block ls p f
        (fun prior => X (prior.castLE f.isLt.le)) := fun f => by
    have ht := h.projTerm_hasType hB f hΔ hpsσ hx
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at ht
    exact ht
  have hYty : ∀ f, E[Δ] ⊢ Y f :
      Inductive.IsStructure.projTypeWith (E.get η).block ls p f
        (fun prior => Y (prior.castLE f.isLt.le)) := fun f => by
    have ht := h.projTerm_hasType hB f hΔ hpsσ hy
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at ht
    exact ht
  -- Prefix induction: X_j ≡ Y_j at F(j, p, X_{<j}) for all j < k.
  have hprefix : ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
      ∀ j : Fin k, E[Δ] ⊢ X (j.castLE hk) ≡ Y (j.castLE hk) :
        Inductive.IsStructure.projTypeWith (E.get η).block ls p (j.castLE hk)
          (fun prior => X (prior.castLE (j.isLt.le.trans hk))) := by
    intro k hk
    induction k with
    | zero => intro j; exact j.elim0
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      intro j
      cases j using Fin.lastCases with
      | cast j => exact hprev j
      | last =>
        let f : Fin (ι.ctors s c).nfields := ⟨k, hk⟩
        have hdomEq : E[Δ] ⊢
            Inductive.IsStructure.projTypeWith (E.get η).block ls p f
              (fun prior => X (prior.castLE f.isLt.le)) ≡
            Inductive.IsStructure.projTypeWith (E.get η).block ls p f
              (fun prior => Y (prior.castLE f.isLt.le)) :
            .sort (((E.get η).block.ctors s c).ordinary f).level{ls} :=
          Inductive.IsStructure.projTypeWith_congr hB hpsσ (fun prior => hprev prior)
        have hYconv : E[Δ] ⊢ Y f :
            Inductive.IsStructure.projTypeWith (E.get η).block ls p f
              (fun prior => X (prior.castLE f.isLt.le)) :=
          Defeq.defeqDF hdomEq.symm (hYty f)
        have hσk : E[Δ] ⊢ extendFields σ f.val (fun prior => X (prior.castLE f.isLt.le)) ⊣
            structFieldCtx (E.get η).block ls Γ ps f.val (Nat.le_of_lt f.isLt) :=
          extendFields_substWF (η := η) ls ps σ hσ f.val (Nat.le_of_lt f.isLt)
            (fun prior => X (prior.castLE f.isLt.le)) (fun prior => hXty (prior.castLE f.isLt.le))
        have hEqSubst := (hfields f).2 hΔ hσk
          (by rw [structFieldTy_subst_extendFields]; exact hXty f)
          (by rw [structFieldTy_subst_extendFields]; exact hYconv)
        rw [structFieldTy_subst_extendFields] at hEqSubst
        exact hEqSubst
  have hall : ∀ f : Fin (ι.ctors s c).nfields, E[Δ] ⊢ X f ≡ Y f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append p fun prior : Fin f.val => X (prior.castLE f.isLt.le)) :=
    fun f => hprefix (ι.ctors s c).nfields (Nat.le_refl _) f
  have hdomAll : ∀ f : Fin (ι.ctors s c).nfields, E[Δ] ⊢
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls p X f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls p Y f :
      .sort (((E.get η).block.ctors s c).ordinary f).level{ls} :=
    fun f => Inductive.IsStructure.projTypeWith_congr hB hpsσ
      (fun prior => hall (prior.castLE f.isLt.le))
  have hctorEq : E[Δ] ⊢ h.rebuildTerm η ls p x ≡ h.rebuildTerm η ls p y :
      .ind η s ls p h.indices := by
    have hraw := Defeq.ctorDF
      (recFds₁ := h.recursive) (recFds₂ := h.recursive)
      (recFieldLevels := (h.no_recursive s c).elim)
      hpsσ hall (h.no_recursive s c).elim hdomAll (h.no_recursive s c).elim
      (Defeq.indDF hpsσ h.no_indices.elim)
    have hidx : ((E.get η).block.ctors s c).targetIndex ls p X = h.indices := h.indices_eq _
    rw [hidx] at hraw
    exact hraw
  have hrebX := h.rebuildTerm_hasType hB h.indices hΔ hpsσ hx
  have hrebY := h.rebuildTerm_hasType hB h.indices hΔ hpsσ hy
  have hetaX : E[Δ] ⊢ h.rebuildTerm η ls p x ≡ x : .ind η s ls p h.indices :=
    Defeq.etaStruct h hpsσ hx hrebX
  have hetaY : E[Δ] ⊢ h.rebuildTerm η ls p y ≡ y : .ind η s ls p h.indices :=
    Defeq.etaStruct h hpsσ hy hrebY
  exact hetaX.symm.trans (hctorEq.trans hetaY)

end StructureTelescope

/-! ### 3. Finite Positive Certificate (`UnitLikeCert`) & Soundness (Lemma 5) -/

/-- Finite positive certificate establishing that `T` in `Γ` is unit-like. -/
inductive UnitLikeCert {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop where
  | propNode {n : Nat} {Γ : Ctx ζ ℓ 0 n} {T : Expr ζ ℓ n} :
      (E[Γ] ⊢ T : .prop) →
      UnitLikeCert E Γ T
  | eqEdge {n : Nat} {Γ : Ctx ζ ℓ 0 n} {T T' : Expr ζ ℓ n} :
      (E[Γ] ⊢ T ≡ T' typ) →
      UnitLikeCert E Γ T' →
      UnitLikeCert E Γ T
  | piNode {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} :
      (E[Γ] ⊢ A : .sort u) →
      UnitLikeCert E (Γ.snoc A) B →
      UnitLikeCert E Γ (.forallE A B)
  | structNode {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
      {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
      {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
      (hB : InductiveWF E η)
      (h : (E.get η).block.IsStructure s c)
      (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
      (hfields : ∀ f : Fin (ι.ctors s c).nfields,
        UnitLikeCert E
          (structFieldCtx (E.get η).block ls Γ ps f.val (Nat.le_of_lt f.isLt))
          (structFieldTy (E.get η).block ls ps f)) :
      UnitLikeCert E Γ (.ind η s ls ps h.indices)

/-- Lemma 5: every finite positive `UnitLikeCert` entails `UnitLikeProp`. -/
theorem UnitLikeCert.sound {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {T : Expr ζ ℓ n}
    (hc : UnitLikeCert E Γ T) : UnitLikeProp E Γ T := by
  induction hc with
  | propNode hprop => exact UnitLikeProp.of_prop hprop
  | eqEdge hEq _ ih => exact ih.of_typeEq hEq.symm
  | piNode hA _ ih => exact UnitLikeProp.forallE hA ih
  | structNode hB h hps _ ih => exact UnitLikeProp.structure hB h hps ih

end Layered.Nbe.Sound
