import Layered.Nbe.Sound.MetaleanHelpers

/-!
# The Public Recursor Head Is Well Typed

`recrHeadSpecWithPerm` presents a block's recursor with each minor premise's fields in the source order
`IndBlockDecor.ctorPerm` gives, and its inductive hypotheses in `publicIhOrder`. Its telescope is well formed
and its body has its return type whenever the source field telescopes are well formed and match the canonical
field telescopes along the permutations: the canonical recursor (`recrHeadSpec_wf`) substitutes into the public
telescope, each canonical minor premise becoming the adaptor that reorders the public minor's arguments.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value
open Leap.EndStatement (IndBlockDecor publicCaseTele publicCaseType publicPrimaryCaseBinders
  publicAuxCaseBinders publicRecrTele recrHeadSpecWithPerm allIhType publicIhCoreIdx publicIhOrder)

namespace Layered.Check

variable {ζ : Sigs} {ℓ : Nat}

private theorem rename_var {m n : Nat} (ρ : Ren m n) (v : Var m) :
    (Expr.var v : Expr ζ ℓ m).rename ρ = .var (ρ v) := by
  rw [← Expr.subst_vars, Expr.subst_var]

/-! ### Substitutions under binders -/

theorem subst_liftN_apply_lt {a n k : Nat} (σ : Subst ζ ℓ a n) (v : Fin (a + k)) (h : v.val < a) :
    σ.liftN k v = (σ ⟨v.val, h⟩).wkN k := by
  exact Subst.liftN_castAdd σ ⟨v.val, h⟩ k

theorem subst_liftN_apply_ge {a n k : Nat} (σ : Subst ζ ℓ a n) (v : Fin (a + k)) (h : a ≤ v.val) :
    σ.liftN k v = .var ⟨n + (v.val - a), by omega⟩ := by
  obtain ⟨v, hv⟩ := v
  simp only at h
  obtain ⟨i, rfl⟩ : ∃ i, v = a + i := ⟨v - a, by omega⟩
  have := Subst.liftN_var σ (⟨i, by omega⟩ : Fin k)
  simpa [Fin.natAdd] using this

theorem subst_liftN_eq {a n k : Nat} (σ : Subst ζ ℓ a n) (v : Fin (a + k)) :
    σ.liftN k v = if h : v.val < a then (σ ⟨v.val, h⟩).rename (fun w => ⟨w.val, by omega⟩)
      else .var ⟨n + (v.val - a), by omega⟩ := by
  split
  · rename_i h
    rw [subst_liftN_apply_lt σ v h, Expr.wkN_eq_rename]
    rfl
  · rename_i h
    exact subst_liftN_apply_ge σ v (by omega)

/-! ### Context lookups outside a replaced segment -/

theorem ctx_get_append_left_irrel {a b : Nat} (Γ : Ctx ζ ℓ 0 a) (Δ Δ' : Ctx ζ ℓ a b) (v : Var b)
    (hv : v.val < a) : Ctx.get v (Γ ++ Δ) = Ctx.get v (Γ ++ Δ') := by
  rw [Ctx.get_eq_entry_rename (Γ ++ Δ) v v.val v.isLt rfl,
    Ctx.get_eq_entry_rename (Γ ++ Δ') v v.val v.isLt rfl,
    Ctx.entry_append_left Γ Δ (Nat.zero_le _) hv v.isLt,
    Ctx.entry_append_left Γ Δ' (Nat.zero_le _) hv v.isLt]

theorem ctx_get_append_right_irrel {a b : Nat} (Γ Γ' : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a b) (v : Var b)
    (hv : a ≤ v.val) : Ctx.get v (Γ ++ Δ) = Ctx.get v (Γ' ++ Δ) := by
  rw [Ctx.get_eq_entry_rename (Γ ++ Δ) v v.val v.isLt rfl,
    Ctx.get_eq_entry_rename (Γ' ++ Δ) v v.val v.isLt rfl,
    Ctx.entry_append_right Γ Δ (Nat.zero_le _) hv v.isLt,
    Ctx.entry_append_right Γ' Δ (Nat.zero_le _) hv v.isLt]

/-! ### Permutation matches under substitution -/

theorem perm_toRen_lt {a k : Nat} (p : Perm k) (v : Fin (a + k)) (h : v.val < a) : p.toRen v = v := by
  unfold Perm.toRen
  exact dite_eq_left_of_eq_true (eq_true h)

/-- A permutation match of two telescopes survives substituting the same terms for their base. -/
theorem teleMatch_substN {a n k : Nat} (p : Perm k) {Δ Δ' : Ctx ζ ℓ a (a + k)} (σ : Subst ζ ℓ a n)
    (h : p.TeleMatch Δ Δ') : p.TeleMatch (Ctx.substN σ k Δ) (Ctx.substN σ k Δ') := by
  intro j
  have hj := congrArg (fun e => e.subst (σ.liftN k)) (h j)
  simp only [Expr.rename_subst] at hj
  rw [Ctx.entry_substN (j := j.val) (hb' := by omega) (hp' := by omega),
    Ctx.entry_substN (j := (p.toMeta j).val) (hb' := by omega) (hp' := by omega)]
  simp only [Expr.subst_rename]
  have hL : (σ.liftN k).precomp (fun v : Fin (a + j.val) => (⟨v.val, by omega⟩ : Fin (a + k))) =
      Subst.rename (fun v : Fin (n + j.val) => (⟨v.val, by omega⟩ : Fin (n + k))) (σ.liftN j.val) := by
    funext v
    simp only [Subst.precomp, Subst.rename]
    by_cases hv : v.val < a
    · rw [subst_liftN_apply_lt (k := k) σ _ hv, subst_liftN_apply_lt (k := j.val) σ _ hv,
        Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
      rfl
    · rw [subst_liftN_apply_ge (k := k) σ _ (by simp; omega), subst_liftN_apply_ge (k := j.val) σ _ (by omega)]
      simp only [rename_var]
  have hR : ((σ.liftN k).precomp p.toRen).precomp
        (fun v : Fin (a + (p.toMeta j).val) => (⟨v.val, by omega⟩ : Fin (a + k))) =
      Subst.rename p.toRen (Subst.rename
        (fun v : Fin (n + (p.toMeta j).val) => (⟨v.val, by omega⟩ : Fin (n + k)))
        (σ.liftN (p.toMeta j).val)) := by
    funext v
    simp only [Subst.precomp, Subst.rename]
    by_cases hv : v.val < a
    · have hr : (p.toRen (a := a) ⟨v.val, by omega⟩ : Fin (a + k)) = ⟨v.val, by omega⟩ := by
        simp [Perm.toRen, hv]
      rw [hr, subst_liftN_apply_lt (k := k) σ _ hv, subst_liftN_apply_lt (k := (p.toMeta j).val) σ _ hv,
        Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
      congr 1
      funext w
      apply Fin.ext
      simp only [Ren.comp]
      rw [perm_toRen_lt p _ (by simp [Ren.wkN])]
      simp [Ren.wkN]
    · have hr : (p.toRen (a := a) ⟨v.val, by omega⟩ : Fin (a + k)) =
          ⟨a + (p.toLean ⟨v.val - a, by omega⟩).val, by omega⟩ := by
        simp [Perm.toRen, hv]
      rw [hr, subst_liftN_apply_ge (k := k) σ _ (by simp),
        subst_liftN_apply_ge (k := (p.toMeta j).val) σ _ (by omega)]
      simp only [rename_var]
      congr 1
      apply Fin.ext
      simp [Perm.toRen]
  rw [hL, hR] at hj
  exact hj

/-! ### Public minor premises under substitution -/

/-- The substitution `publicCaseTele` reads a canonical-order field telescope's terms through: the base stays,
and the `i`-th canonical field is the `p.toLean i`-th source field. -/
def fieldPermSubst {n nf nr : Nat} (p : Perm (nf + nr)) : Subst ζ ℓ (n + nf + nr) (n + (nf + nr)) :=
  fun v => if hlt : v.val < n then .var ⟨v.val, by omega⟩
    else .var ⟨n + (p.toLean ⟨v.val - n, by omega⟩).val, by have := (p.toLean ⟨v.val - n, by omega⟩).isLt; omega⟩

theorem fieldPermSubst_lt {n nf nr : Nat} (p : Perm (nf + nr)) (v : Var (n + nf + nr)) (h : v.val < n) :
    fieldPermSubst (ζ := ζ) (ℓ := ℓ) p v = .var ⟨v.val, by omega⟩ := by
  unfold fieldPermSubst
  exact dite_eq_left_of_eq_true (eq_true h)

theorem fieldPermSubst_comp {n m nf nr : Nat} (p : Perm (nf + nr)) (σ : Subst ζ ℓ n m) :
    (fieldPermSubst (n := n) p).comp (σ.liftN (nf + nr)) =
      ((σ.liftN nf).liftN nr).comp (fieldPermSubst (n := m) p) := by
  funext v
  simp only [Subst.comp]
  by_cases hv : v.val < n
  · have h1 : fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := n) p v = .var ⟨v.val, by omega⟩ := by
      simp [fieldPermSubst, hv]
    rw [h1]
    simp only [Expr.subst_var]
    rw [subst_liftN_apply_lt σ _ hv, subst_liftN_apply_lt _ _ (show v.val < n + nf by omega),
      subst_liftN_apply_lt σ _ (show (⟨v.val, by omega⟩ : Fin (n + nf)).val < n from hv)]
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_subst,
      ← Expr.subst_vars]
    congr 1
    funext w
    simp only [Subst.precomp, Ren.comp, Ren.wkN]
    rw [fieldPermSubst_lt p _ (by simp)]
    congr 1
  · have h1 : fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := n) p v =
        .var ⟨n + (p.toLean ⟨v.val - n, by omega⟩).val, by have := (p.toLean ⟨v.val - n, by omega⟩).isLt; omega⟩ := by
      simp [fieldPermSubst, hv]
    rw [h1]
    simp only [Expr.subst_var]
    rw [subst_liftN_apply_ge σ _ (by simp)]
    have h2 : (σ.liftN nf).liftN nr v = .var ⟨m + (v.val - n), by omega⟩ := by
      by_cases hv2 : v.val < n + nf
      · rw [subst_liftN_apply_lt _ _ hv2, subst_liftN_apply_ge σ _ (by simp; omega)]
        simp only [Expr.wkN_eq_rename, rename_var]
        congr 1
      · rw [subst_liftN_apply_ge _ _ (by omega)]
        congr 1
        apply Fin.ext
        simp
        omega
    rw [h2]
    simp only [Expr.subst_var, fieldPermSubst, show ¬ (m + (v.val - n) < m) by omega, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp only [Nat.add_sub_cancel_left]

theorem publicCaseTele_subst_inl (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n m : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) (σ : Subst ζ ℓ n m) :
    Ctx.substN₂ σ (ι.allCtorArity (.inl s₀) c) (ι.allCtorNIhs (.inl s₀) c) (publicCaseTele E η ls ps ms d (.inl s₀) c) =
      publicCaseTele E η ls (fun i => (ps i).subst σ) (fun t => (ms t).subst σ) d (.inl s₀) c := by
  unfold publicCaseTele
  rw [Ctx.substN₂_append]
  congr 1
  · let _ := Subst.category ζ ℓ
    exact ((Ctx.substFunctor (ι.allCtorArity (.inl s₀) c)).map_comp_apply (X := ι.nparams) ps σ _).symm
  · rw [Ctx.ofTypes_substN]
    congr 1
    funext k
    have hfp : ∀ {n' : Nat}, (fun v : Var (n' + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) =>
        if hlt : v.val < n' then (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ (n' + ι.allCtorArity (.inl s₀) c))
        else .var ⟨n' + ((d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n', by dsimp [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n', by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩) =
        fieldPermSubst (n := n') (d.ctorPerm (.inl s₀) c) := fun {n'} => rfl
    simp only [hfp, Expr.subst_subst, fieldPermSubst_comp]
    rw [← Expr.subst_subst]
    congr 1
    exact ((E.get η).block.ctors s₀ c).ihType_subst η ls ps ms _ σ

theorem publicCaseType_subst_inl (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n m : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) (σ : Subst ζ ℓ n m) :
    (publicCaseType E η ls ps ms d (.inl s₀) c).subst σ =
      publicCaseType E η ls (fun i => (ps i).subst σ) (fun t => (ms t).subst σ) d (.inl s₀) c := by
  unfold publicCaseType
  rw [Ctx.pi_subst₂, publicCaseTele_subst_inl]
  congr 1
  have hvar : ∀ (j : Fin (ι.allCtorArity (.inl s₀) c)),
      (σ.liftN (ι.allCtorArity (.inl s₀) c)).liftN (ι.allCtorNIhs (.inl s₀) c)
        (⟨n + j.val, by omega⟩ : Var (n + ι.allCtorArity (.inl s₀) c + ι.allCtorNIhs (.inl s₀) c)) =
        .var ⟨m + j.val, by omega⟩ := by
    intro j
    rw [subst_liftN_apply_lt _ _ (by simp), subst_liftN_apply_ge σ _ (by simp)]
    simp only [Expr.wkN_eq_rename, rename_var]
    congr 1
    apply Fin.ext
    simp [Ren.wkN]
  simp only [Expr.subst_app, Expr.subst_ctor, Expr.subst_var, Expr.subst_apps, Expr.wkN_subst,
    Env.allTargetIndex_subst, hvar]

/-- A primary minor premise's slot of the public recursor telescope holds its public minor type at the
telescope's parameter and motive variables, under any substitution. -/
theorem publicRecrTele_get_case_subst (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η) (s₀ : Fin ι.nsorts)
    (c : Fin (ι.nctors s₀)) {k : Nat} (τ : Subst ζ ℓ (ι.recrEnd s) k) :
    (Ctx.get (IndSig.RecrBinder.case (s := s) (.inl s₀) c).resolve (publicRecrTele E η s ls l d)).subst τ =
      publicCaseType E η ls (fun p => τ (IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => τ (IndSig.RecrBinder.motive (s := s) t).resolve) d (.inl s₀) c := by
  dsimp only [IndSig.RecrBinder.resolve, IndSig.motivesEnd, IndSig.casesEnd]
  unfold publicRecrTele
  rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt (by
      simpa [Fin.val_castSucc] using (Fin.castAdd (ι.allNindices s)
        (Fin.castAdd (Fin.sum ι.auxNctors)
          (Fin.natAdd (ι.nparams + ι.nsorts + ι.nnested) (Fin.encodeSigma ι.nctors ⟨s₀, c⟩)))).isLt)),
    Fin.castLT_castSucc, Ctx.get_append, Ctx.get_append, publicPrimaryCaseBinders, Ctx.get_append_ofTypes,
    Fin.decodeSigma_encodeSigma]
  simp only [Expr.wk_subst, Expr.wkN_eq_subst, Expr.subst_subst, publicCaseType_subst_inl]
  congr 1
  funext t
  cases t <;> simp [Subst.comp, Expr.subst_var, Ren.wkN, Subst.wk]

/-! ### Reading source-order fields at their canonical positions -/

/-- In a context `G` whose entries at `n + o` are the canonical field telescope `Fc`'s, the `j`-th entry of a
source-order telescope `Pf` matching `Fc` along `p`, read with the earlier source fields at their canonical
variables `n + p.toMeta i`, is the type of the canonical variable `n + p.toMeta j`. -/
theorem teleMatch_entry_at_canonical {a n N : Nat} (p : Perm a) {Fc Pf : Ctx ζ ℓ n (n + a)}
    (hm : p.TeleMatch Fc Pf) (G : Ctx ζ ℓ 0 N) (hN : n + a ≤ N)
    (hG : ∀ o : Fin a, G.get ⟨n + o.val, by omega⟩ =
      (Fc.entry (p := n + o.val) (by omega) (by omega)).rename fun v => ⟨v.val, by omega⟩) (j : Fin a) :
    (Pf.entry (p := n + j.val) (by omega) (by omega)).subst
        (Fin.append (fun v : Fin n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ N))
          fun i : Fin j.val => .var ⟨n + (p.toMeta ⟨i.val, by omega⟩).val, by omega⟩) =
      G.get ⟨n + (p.toMeta j).val, by omega⟩ := by
  have hj := hm j
  let Θ : Subst ζ ℓ (n + a) N :=
    Fin.append (fun v : Fin n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ N))
      fun i : Fin a => .var ⟨n + (p.toMeta i).val, by omega⟩
  have hL : (Fin.append (fun v : Fin n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ N))
        fun i : Fin j.val => (.var ⟨n + (p.toMeta ⟨i.val, by omega⟩).val, by omega⟩ : Expr ζ ℓ N)) =
      Θ.precomp (fun v : Fin (n + j.val) => (⟨v.val, by omega⟩ : Fin (n + a))) := by
    funext v
    cases v using Fin.addCases with
    | left v =>
      simp only [Fin.append_left, Subst.precomp, Θ]
      have : (⟨(Fin.castAdd j.val v).val, by omega⟩ : Fin (n + a)) = Fin.castAdd a v := Fin.ext rfl
      rw [this, Fin.append_left]
    | right i =>
      simp only [Fin.append_right, Subst.precomp, Θ]
      have : (⟨(Fin.natAdd n i).val, by omega⟩ : Fin (n + a)) = Fin.natAdd n ⟨i.val, by omega⟩ :=
        Fin.ext rfl
      rw [this, Fin.append_right]
  rw [hL, ← Expr.rename_subst, hj, Expr.rename_subst, Expr.rename_subst,
    hG (p.toMeta j), ← Expr.subst_vars]
  congr 1
  funext v
  simp only [Subst.precomp, Θ]
  by_cases hv : v.val < n
  · have h1 : (p.toRen (a := n) ⟨v.val, by omega⟩ : Fin (n + a)) = Fin.castAdd a ⟨v.val, hv⟩ := by
      apply Fin.ext; simp [Perm.toRen, hv]
    rw [h1, Fin.append_left]
  · have h1 : (p.toRen (a := n) ⟨v.val, by omega⟩ : Fin (n + a)) =
        Fin.natAdd n (p.toLean ⟨v.val - n, by omega⟩) := by
      apply Fin.ext; simp [Perm.toRen, hv]
    rw [h1, Fin.append_right]
    congr 1
    apply Fin.ext
    simp only [p.right_inv]
    omega

theorem ctx_entry_castEnd' {a b₁ b₂ q : Nat} (h : b₁ = b₂) (Δ : Ctx ζ ℓ a b₁) (ha : a ≤ q) (hq : q < b₂) :
    Ctx.entry (Δ.castEnd h) ha hq = Ctx.entry Δ ha (h ▸ hq) := by
  subst h; rfl

theorem ctx_pi_append' {a b c : Nat} (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi e = Δ₁.pi (Δ₂.pi e) := by
  simp only [Ctx.pi, Tele.foldr_append]

/-- A slot of a context extended by a substituted telescope holds the substituted type of the telescope's slot. -/
theorem get_append_substN {a b k : Nat} (Γ₀ : Ctx ζ ℓ 0 a) (Γ : Ctx ζ ℓ 0 b) (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + k)) (v : Fin k) :
    (Γ ++ Ctx.substN σ k Δ).get (Fin.natAdd b v) = ((Γ₀ ++ Δ).get (Fin.natAdd a v)).subst (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact v.elim0
  | snoc k Δ t ih =>
    cases v using Fin.lastCases with
    | last =>
      have h1 : (Fin.natAdd b (Fin.last k) : Fin (b + (k + 1))) = Fin.last (b + k) := Fin.ext rfl
      have h2 : (Fin.natAdd a (Fin.last k) : Fin (a + (k + 1))) = Fin.last (a + k) := Fin.ext rfl
      rw [h1, h2]
      change ((Γ ++ Ctx.substN σ k Δ).snoc (t.subst (σ.liftN k))).get (Fin.last (b + k)) =
        (((Γ₀ ++ Δ).snoc t).get (Fin.last (a + k))).subst (σ.liftN k).lift
      rw [Ctx.get_last, Ctx.get_last, Expr.wk_subst_lift]
    | cast w =>
      have h1 : (Fin.natAdd b w.castSucc : Fin (b + (k + 1))) = (Fin.natAdd b w).castSucc := Fin.ext rfl
      have h2 : (Fin.natAdd a w.castSucc : Fin (a + (k + 1))) = (Fin.natAdd a w).castSucc := Fin.ext rfl
      rw [h1, h2]
      change ((Γ ++ Ctx.substN σ k Δ).snoc (t.subst (σ.liftN k))).get (Fin.natAdd b w).castSucc =
        (((Γ₀ ++ Δ).snoc t).get (Fin.natAdd a w).castSucc).subst (σ.liftN k).lift
      rw [Ctx.get_castSucc, Ctx.get_castSucc, ih w, Expr.wk_subst_lift]

theorem subst_wkN_comp {a b k : Nat} (σ : Subst ζ ℓ a b) (e : Expr ζ ℓ a) :
    e.subst (fun v => (σ v).wkN k) = (e.subst σ).wkN k := by
  rw [Expr.wkN_eq_subst (e.subst σ), Expr.subst_subst]
  congr 1
  funext v
  simp only [Subst.comp]
  rw [Expr.wkN_eq_subst]

/-- The canonical field slots of a context extended by a primary constructor's field telescope over the parameters
`ps`, and then by any telescope `X`, hold the field telescope's slots over the parameter context. -/
theorem fieldTele_ext_get (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n k : Nat}
    (Γ : Ctx ζ ℓ 0 n) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (X : Ctx ζ ℓ (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
      (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + k))
    (o : Fin ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) :
    (Γ ++ ((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls ps ++ X).get ⟨n + o.val, by omega⟩ =
      (((E.get η).block.params{ls} ++ ((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).get
          ⟨ι.nparams + o.val, by
            change ι.nparams + o.val < ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega⟩).subst
        fun v => ((((Subst.liftN ps (ι.ctors s₀ c).nfields).liftN (ι.ctors s₀ c).nrecFields) v).wkN k) := by
  rw [subst_wkN_comp]
  have hO : ((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls ps =
      Ctx.substN ps (ι.ctors s₀ c).nfields (((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls .var) := by
    unfold Ctor.ordinaryFieldTele
    rw [Ctor.ordinaryFieldTeleAux_subst]
    rfl
  have hR : ((E.get η).block.ctors s₀ c).recursiveFieldTeleAux (E.get η).block η ls
        (fun i => (ps i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars n (ι.ctors s₀ c).nfields 0)
        (ι.ctors s₀ c).nrecFields le_rfl =
      Ctx.substN (Subst.liftN ps (ι.ctors s₀ c).nfields) (ι.ctors s₀ c).nrecFields
        (((E.get η).block.ctors s₀ c).recursiveFieldTeleAux (E.get η).block η ls
          (fun i => (Expr.var i).wkN (ι.ctors s₀ c).nfields) (Expr.boundVars ι.nparams (ι.ctors s₀ c).nfields 0)
          (ι.ctors s₀ c).nrecFields le_rfl) := by
    rw [Ctor.recursiveFieldTeleAux_subst]
    congr 1
    · funext i; rw [Expr.wkN_subst]; rfl
    · have h := Expr.boundVars_subst (σ := ps) (ι.ctors s₀ c).nfields 0
      simpa [Subst.liftN] using h.symm
  simp only [Ctor.fieldTele]
  rw [hO, hR, ← Tele.append_assoc, ← Tele.append_assoc]
  by_cases ho : o.val < (ι.ctors s₀ c).nfields
  · have h1 : (⟨n + o.val, by omega⟩ : Fin (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + k)) =
        Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd n ⟨o.val, ho⟩)) := Fin.ext rfl
    have h2 : (⟨ι.nparams + o.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) =
        Fin.castAdd _ (Fin.natAdd ι.nparams ⟨o.val, ho⟩) := Fin.ext rfl
    rw [h1, h2, Ctx.get_append, Ctx.get_append, Ctx.get_append,
      get_append_substN (E.get η).block.params{ls}]
    rw [Expr.wkN_subst]
  · have hr : o.val - (ι.ctors s₀ c).nfields < (ι.ctors s₀ c).nrecFields := by omega
    have h1 : (⟨n + o.val, by omega⟩ : Fin (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + k)) =
        Fin.castAdd _ (Fin.natAdd (n + (ι.ctors s₀ c).nfields) ⟨o.val - (ι.ctors s₀ c).nfields, hr⟩) :=
      Fin.ext (by simp; omega)
    have h2 : (⟨ι.nparams + o.val, by omega⟩ : Fin (ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) =
        Fin.natAdd (ι.nparams + (ι.ctors s₀ c).nfields) ⟨o.val - (ι.ctors s₀ c).nfields, hr⟩ :=
      Fin.ext (by simp; omega)
    rw [h1, h2, Ctx.get_append, get_append_substN ((E.get η).block.params{ls} ++
      ((E.get η).block.ctors s₀ c).ordinaryFieldTele η ls .var)]

/-- The canonical field slots of a context extended by a primary constructor's field telescope over the parameters
`ps`, and then by any telescope, hold the entries of the canonical field telescope with the parameters substituted
(the canonical side of `teleMatch_entry_at_canonical`). -/
theorem fieldTele_ext_get_entry (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n k : Nat}
    (Γ : Ctx ζ ℓ 0 n) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (X : Ctx ζ ℓ (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
      (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + k))
    (o : Fin ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) :
    (Γ ++ ((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls ps ++ X).get ⟨n + o.val, by omega⟩ =
      ((Ctx.substN ps ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
        ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))).entry
          (p := n + o.val) (by omega) (by omega)).rename fun v => ⟨v.val, by have := v.isLt; omega⟩ := by
  rw [fieldTele_ext_get, Ctx.get_eq_entry_rename _ _ (ι.nparams + o.val) (by
      change ι.nparams + o.val < ι.nparams + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _),
    Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := by omega), ctx_entry_castEnd']
  rw [Expr.rename_subst, Expr.subst_rename]
  congr 1
  funext v
  simp only [Subst.precomp, Subst.rename, subst_liftN_eq, Fin.val_castLE]
  by_cases hv : v.val < ι.nparams
  · simp only [hv, show v.val < ι.nparams + (ι.ctors s₀ c).nfields by omega, ↓reduceDIte,
      Expr.wkN_eq_rename, Expr.rename_rename]
    congr 1
  · by_cases hf : v.val < ι.nparams + (ι.ctors s₀ c).nfields
    · simp only [hv, hf, ↓reduceDIte, Expr.wkN_eq_rename, rename_var]
      rfl
    · simp only [hv, hf, ↓reduceDIte, Expr.wkN_eq_rename, rename_var]
      congr 1
      apply Fin.ext
      simp [Ren.wkN]
      omega

/-- The canonical field slots of a primary minor premise's case context hold the entries of the canonical field
telescope with the parameters substituted. -/
theorem caseTele_field_get_entry (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n) (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (o : Fin ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)) :
    (Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c).get ⟨n + o.val, by
      change n + o.val < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields; omega⟩ =
      ((Ctx.substN ps ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)
        ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))).entry
          (p := n + o.val) (by omega) (by omega)).rename fun v => ⟨v.val, by
            have := v.isLt
            change v.val < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
            omega⟩ := by
  simp only [Env.allCaseTele_inl, Inductive.caseTele]
  rw [← Tele.append_assoc]
  exact fieldTele_ext_get_entry E η Γ ls ps s₀ c _ o

/-- A context extended by any telescope types the variables of the context at their weakened types. -/
theorem substWF_append_weaken {E : Env ζ} {n m : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m)
    (h : E[Γ ++ Δ] ⊢ ok) :
    E[Γ ++ Δ] ⊢ (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le Δ; omega⟩ : Expr ζ ℓ m)) ⊣ Γ := by
  intro v
  have hv := h.var ⟨v.val, by have := Tele.le Δ; omega⟩
  rw [Ctx.get_eq_entry_rename (Γ ++ Δ) ⟨v.val, by have := Tele.le Δ; omega⟩ v.val
      (by have := Tele.le Δ; omega) rfl,
    Ctx.entry_append_left Γ Δ (Nat.zero_le _) v.isLt] at hv
  change E[Γ ++ Δ] ⊢ Expr.var ⟨v.val, _⟩ : _
  rw [Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl, Expr.rename_subst, ← Expr.subst_vars] at *
  exact hv

/-- A term of a Π type over a telescope, applied to arguments typed at the telescope's entries, has the
instantiated body type, which is a type. -/
theorem pi_apps_typed {E : Env ζ} {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)} {t e : Expr ζ ℓ _}
    {xs : Fin k → Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : Δ.pi t)
    (hxs : ∀ p : Fin k, E[Γ] ⊢ xs p :
      (Δ.entry (p := n + p.val) (by omega) (by omega)).subst
        (Fin.append Subst.id fun previous : Fin p.val => xs (previous.castLE p.isLt.le))) :
    E[Γ] ⊢ e.apps xs : t.subst (Fin.append Subst.id xs) := by
  obtain ⟨_, hT⟩ := he.regular
  obtain ⟨hΓΔ, hty⟩ := Ctx.pi_isType_inv Δ hΓ hT
  have hTW : TeleWF E (fun _ => True) Γ Δ := by
    have h := (CtxWF.teleWF hΓΔ).of_append
    simpa using h.2
  exact Ctx.pi_applyFamily (P := fun _ => True) hΓ hTW hty hxs he

/-- The inline field permutation of `publicCaseTele` is `fieldPermSubst`. -/
theorem publicFieldPerm_eq {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) (n' : Nat) :
    (fun v : Var (n' + ι.allCtorNfields (.inl s₀) c + ι.allCtorNrecFields (.inl s₀) c) =>
        if hlt : v.val < n' then (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ (n' + ι.allCtorArity (.inl s₀) c))
        else .var ⟨n' + ((d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n', by dsimp [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n', by dsimp [IndSig.allCtorArity]; omega⟩).isLt
             omega⟩) =
      fieldPermSubst (n := n') (d.ctorPerm (.inl s₀) c) := rfl

theorem fin_append_apply_lt {a b : Nat} {α : Type*} (f : Fin a → α) (g : Fin b → α) (v : Fin (a + b))
    (h : v.val < a) : Fin.append f g v = f ⟨v.val, h⟩ :=
  Fin.append_left f g ⟨v.val, h⟩

theorem fin_append_apply_ge {a b : Nat} {α : Type*} (f : Fin a → α) (g : Fin b → α) (v : Fin (a + b))
    (h : a ≤ v.val) : Fin.append f g v = g ⟨v.val - a, by omega⟩ := by
  obtain ⟨v, hv⟩ := v
  simp only at h
  obtain ⟨i, rfl⟩ : ∃ i, v = a + i := ⟨v - a, by omega⟩
  have := Fin.append_right f g ⟨i, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  exact this

/-- A canonical field slot read through the field permutation and then at the canonical field variables in source
order is that canonical field variable. -/
theorem fieldPermSubst_read {n N nf nr : Nat} (p : Perm (nf + nr)) (hN : n + (nf + nr) ≤ N) (i : Fin (nf + nr)) :
    (fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := N) p ⟨N + i.val, by omega⟩).subst
        (Fin.append Subst.id fun j : Fin (nf + nr) => (Expr.var ⟨n + (p.toMeta j).val, by omega⟩ : Expr ζ ℓ N)) =
      .var ⟨n + i.val, by omega⟩ := by
  unfold fieldPermSubst
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ (N + i.val < N) by omega))]
  simp only [Expr.subst_var]
  rw [fin_append_apply_ge _ _ _ (by simp)]
  congr 1
  apply Fin.ext
  have h : (⟨N + (p.toLean ⟨N + i.val - N, by omega⟩).val - N, by omega⟩ : Fin (nf + nr)) =
      p.toLean i := Fin.ext (by simp)
  simp only [h, p.right_inv]

/-- A public field variable of a minor premise's return type, read at the canonical field variables in source order
and then at any inductive hypotheses, is its canonical field variable. -/
theorem publicField_read {n N a k : Nat} (p : Perm a) (hN : n + a ≤ N) (ys : Fin k → Expr ζ ℓ N) (i : Fin a) :
    Expr.subst (Fin.append Subst.id ys)
        (Subst.liftN (Fin.append Subst.id fun j : Fin a => (Expr.var ⟨n + (p.toMeta j).val, by omega⟩ : Expr ζ ℓ N)) k
          ⟨N + (p.toLean i).val, by omega⟩) =
      .var ⟨n + i.val, by omega⟩ := by
  rw [subst_liftN_apply_lt _ _ (by simp), fin_append_apply_ge _ _ _ (by simp)]
  simp only [Expr.wkN_eq_rename, rename_var, Expr.subst_var]
  rw [fin_append_apply_lt _ _ _ (by simp [Ren.wkN]; omega)]
  simp only [Subst.id]
  congr 1
  apply Fin.ext
  simp [Ren.wkN, p.right_inv]

/-- The weakening of a context's variables into a primary minor premise's case context. -/
def caseWk (n nf nr : Nat) : Subst ζ ℓ n (n + nf + nr + nr) := fun v => .var ⟨v.val, by omega⟩

/-- **A public minor premise adapts to the canonical one.** In a context typing the parameters `ps` and motives
`ms`, a term `mn` of the public minor type of the primary constructor `(s₀, c)` (fields in source order),
weakened into the canonical case context and applied to the canonical field variables in source order and to
the inductive hypotheses in public order, has the canonical minor premise's result type. -/
theorem publicMinor_adapt_typed {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (hB : InductiveWF E η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n} (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t)
    (hmatch : (d.ctorPerm (.inl s₀) c).TeleMatch
      ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      ((d.srcFields (.inl s₀) c){ls}))
    {mn : Expr ζ ℓ n} (hm : E[Γ] ⊢ mn : publicCaseType E η ls ps ms d (.inl s₀) c) :
    E[Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c] ⊢
      ((mn.subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)).apps
          (fun j : Fin (ι.allCtorArity (.inl s₀) c) =>
            (.var ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta j).val, by
              have := ((d.ctorPerm (.inl s₀) c).toMeta j).isLt
              change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩ : Expr ζ ℓ (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
                (ι.ctors s₀ c).nrecFields)))).apps
        (fun k : Fin (ι.allCtorNIhs (.inl s₀) c) =>
          .var ⟨n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
            (publicIhCoreIdx d (.inl s₀) c k).val, by
              have := (publicIhCoreIdx d (.inl s₀) c k).isLt
              change _ < (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩) :
      E.allCaseType η ls ps ms (.inl s₀) c := by
  have hC := hB.allCaseTele (.inl s₀) c hΓ hps hms
  have hG := hC.appendCtxWF hΓ
  have hw : E[Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c] ⊢
      (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields) ⊣ Γ :=
    substWF_append_weaken Γ (E.allCaseTele η ls ps ms (.inl s₀) c) hG
  have hmw := hm.substitution hw
  rw [publicCaseType_subst_inl] at hmw
  unfold publicCaseType publicCaseTele at hmw
  simp only [publicFieldPerm_eq] at hmw
  rw [ctx_pi_append'] at hmw
  have hmatch' := teleMatch_substN (d.ctorPerm (.inl s₀) c) ps hmatch
  have hxs1 : ∀ j : Fin (ι.allCtorArity (.inl s₀) c),
      E[Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c] ⊢
        (Expr.var ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta j).val, by
              have := ((d.ctorPerm (.inl s₀) c).toMeta j).isLt
              change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩) :
        ((Ctx.substN (fun i => (ps i).subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)) (ι.allCtorArity (.inl s₀) c)
            ((d.srcFields (.inl s₀) c){ls})).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)).subst
          (Fin.append Subst.id fun previous : Fin j.val =>
            (Expr.var ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta (previous.castLE j.isLt.le)).val, by
              have := ((d.ctorPerm (.inl s₀) c).toMeta (previous.castLE j.isLt.le)).isLt
              change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩)) := by
    intro j
    have hv := hG.var ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta j).val, by
      have := ((d.ctorPerm (.inl s₀) c).toMeta j).isLt
      change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
      change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
      omega⟩
    have key := teleMatch_entry_at_canonical (d.ctorPerm (.inl s₀) c) hmatch'
      (Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c) (by
        change n + ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) ≤
          n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
        omega)
      (fun o => caseTele_field_get_entry E η Γ ls ps ms s₀ c o) j
    rw [← key] at hv
    convert hv using 1
    have hcomp : Ctx.substN (fun i => (ps i).subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)) (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls}) =
        Ctx.substN ((caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)) (ι.allCtorArity (.inl s₀) c)
          (Ctx.substN ps (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})) := by
      let _ := Subst.category ζ ℓ
      exact (Ctx.substFunctor (ι.allCtorArity (.inl s₀) c)).map_comp_apply (X := ι.nparams) ps _ _
    rw [hcomp, Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := by omega), Expr.subst_subst,
      Subst.liftN_comp_append, Subst.comp_id]
    rfl
  have hstep1 := pi_apps_typed hG hmw hxs1
  rw [Ctx.pi_subst, Ctx.ofTypes_substN] at hstep1
  have hts : ∀ k : Fin (ι.allCtorNIhs (.inl s₀) c),
      ((allIhType E η ls (fun i => (ps i).subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)) (fun t => (ms t).subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields)) (.inl s₀) c (publicIhCoreIdx d (.inl s₀) c k)).subst
          (fieldPermSubst (d.ctorPerm (.inl s₀) c))).subst
        (Fin.append Subst.id fun p => Expr.var ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta p).val, by
              have := ((d.ctorPerm (.inl s₀) c).toMeta p).isLt
              change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩) =
      (Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c).get ⟨n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
            (publicIhCoreIdx d (.inl s₀) c k).val, by
              have := (publicIhCoreIdx d (.inl s₀) c k).isLt
              change _ < (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩ := by
    intro k
    have hget : (Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c).get ⟨n + (ι.ctors s₀ c).nfields +
          (ι.ctors s₀ c).nrecFields + (publicIhCoreIdx d (.inl s₀) c k).val, by
              have := (publicIhCoreIdx d (.inl s₀) c k).isLt
              change _ < (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩ =
        (((E.get η).block.ctors s₀ c).ihType η ls ps ms (publicIhCoreIdx d (.inl s₀) c k)).wkN
          (ι.ctors s₀ c).nrecFields := by
      simp only [Env.allCaseTele_inl, Inductive.caseTele]
      rw [← Tele.append_assoc]
      have hidx : (⟨n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
            (publicIhCoreIdx d (.inl s₀) c k).val, by
              have := (publicIhCoreIdx d (.inl s₀) c k).isLt
              change _ < (ι.ctors s₀ c).nrecFields at this
              omega⟩ : Fin (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)) =
          Fin.natAdd (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) (publicIhCoreIdx d (.inl s₀) c k) :=
        Fin.ext rfl
      rw [hidx]
      exact Ctx.get_append_ofTypes _ _ _
    rw [hget]
    have hih := ((E.get η).block.ctors s₀ c).ihType_subst η ls ps ms (publicIhCoreIdx d (.inl s₀) c k)
      ((caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields))
    change ((((E.get η).block.ctors s₀ c).ihType η ls _ _ _).subst _).subst _ = _
    rw [← hih, Expr.subst_subst, Expr.subst_subst, Expr.wkN_eq_subst]
    congr 1
    funext v
    simp only [Subst.comp, CtorSig.liftFieldSubst, subst_liftN_eq, caseWk]
    have hN : n + ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) ≤
        n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields := by omega
    have hvlt : v.val < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields := v.isLt
    by_cases hv : v.val < n
    · simp only [hv, show v.val < n + (ι.ctors s₀ c).nfields by omega, ↓reduceDIte, rename_var, Expr.subst_var,
        Subst.comp]
      rw [fieldPermSubst_lt _ _ (by simp; omega)]
      simp only [Expr.subst_var]
      rw [fin_append_apply_lt _ _ _ (by simp; omega)]
      rfl
    · have hr := fieldPermSubst_read (ζ := ζ) (ℓ := ℓ) (nf := (ι.ctors s₀ c).nfields)
        (nr := (ι.ctors s₀ c).nrecFields) (d.ctorPerm (.inl s₀) c) hN ⟨v.val - n, by omega⟩
      by_cases hf : v.val < n + (ι.ctors s₀ c).nfields
      · simp only [hv, hf, ↓reduceDIte, rename_var, Expr.subst_var]
        convert hr using 2; apply Fin.ext; simp [Ren.wkN]; omega
      · simp only [hf, ↓reduceDIte, Expr.subst_var]
        convert hr using 2 <;> (apply Fin.ext; simp [Ren.wkN]; omega)
  simp only [hts] at hstep1
  have hys : ∀ k : Fin (ι.allCtorNIhs (.inl s₀) c),
      E[Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c] ⊢
        (Expr.var ⟨n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
            (publicIhCoreIdx d (.inl s₀) c k).val, by
              have := (publicIhCoreIdx d (.inl s₀) c k).isLt
              change _ < (ι.ctors s₀ c).nrecFields at this
              change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
              omega⟩) :
        ((Ctx.ofTypes fun k : Fin (ι.allCtorNIhs (.inl s₀) c) =>
            (Γ ++ E.allCaseTele η ls ps ms (.inl s₀) c).get ⟨n + (ι.ctors s₀ c).nfields +
              (ι.ctors s₀ c).nrecFields + (publicIhCoreIdx d (.inl s₀) c k).val, by
                have := (publicIhCoreIdx d (.inl s₀) c k).isLt
                change _ < (ι.ctors s₀ c).nrecFields at this
                change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
                omega⟩).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left k.isLt _)).subst
          (Fin.append Subst.id fun previous : Fin k.val =>
            (Expr.var ⟨n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields +
              (publicIhCoreIdx d (.inl s₀) c (previous.castLE k.isLt.le)).val, by
                have := (publicIhCoreIdx d (.inl s₀) c (previous.castLE k.isLt.le)).isLt
                change _ < (ι.ctors s₀ c).nrecFields at this
                change _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields
                omega⟩)) := by
    intro k
    rw [Ctx.entry_ofTypes, Expr.wkN_subst_append, Expr.subst_id]
    exact hG.var _
  have hstep2 := pi_apps_typed hG hstep1 hys
  convert hstep2 using 1
  simp only [Env.allCaseType_inl, Inductive.caseType, Inductive.motiveResult, Expr.subst_app, Expr.subst_ctor,
    Expr.subst_var, Expr.subst_apps,
    Env.allTargetIndex_subst, Expr.wkN_subst_append, Expr.subst_id, Expr.wkN_subst]
  have hN : n + ι.allCtorArity (.inl s₀) c ≤
      n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields := by
    change n + ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) ≤ _
    omega
  simp only [publicField_read (d.ctorPerm (.inl s₀) c) hN]
  have hW : ∀ e : Expr ζ ℓ n, ((e.wkN (ι.ctors s₀ c).nfields).wkN (ι.ctors s₀ c).nrecFields).wkN
      (ι.ctors s₀ c).nrecFields = e.subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields) := by
    intro e
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename,
      ← Expr.subst_vars]
    rfl
  have hP : (CtorSig.caseParams (ι.ctors s₀ c) ps : Fin ι.nparams → Expr ζ ℓ
      (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)) =
      fun q => (ps q).subst (caseWk n (ι.ctors s₀ c).nfields (ι.ctors s₀ c).nrecFields) := funext fun q => hW (ps q)
  have hO : (CtorSig.caseOrdinary (ι.ctors s₀ c) : Fin (ι.ctors s₀ c).nfields → Expr ζ ℓ
      (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)) =
      fun f => Expr.var ⟨n + f.val, by omega⟩ := by
    funext f
    simp only [CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.wkN_eq_rename, rename_var]
    rfl
  have hR : (CtorSig.caseRecursive (ι.ctors s₀ c) : Fin (ι.ctors s₀ c).nrecFields → Expr ζ ℓ
      (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields + (ι.ctors s₀ c).nrecFields)) =
      fun r => Expr.var ⟨n + ((ι.ctors s₀ c).nfields + r.val), by omega⟩ := by
    funext r
    simp only [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.wkN_eq_rename, rename_var]
    congr 1
    apply Fin.ext
    simp only [Ren.wkN, Fin.val_castAdd, Fin.val_natAdd]
    omega
  rw [hW, hP, hO, hR]
  rfl

/-- The source-order field telescope reads the canonical field context through the field permutation: in a context
extended by the source-order fields `Pf`, `fieldPermSubst` is a well-formed substitution for the context extended by
the canonical fields. -/
theorem fieldPermSubst_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀))
    (hmatch : (d.ctorPerm (.inl s₀) c).TeleMatch
      ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      ((d.srcFields (.inl s₀) c){ls}))
    (hΓP : E[Γ ++ Ctx.substN ps (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢ ok) :
    E[Γ ++ Ctx.substN ps (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls})] ⊢
      fieldPermSubst (n := n) (d.ctorPerm (.inl s₀) c) ⊣
        Γ ++ ((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls ps := by
  have hm := teleMatch_substN (d.ctorPerm (.inl s₀) c) ps hmatch
  intro v
  by_cases hv : v.val < n
  · let w : Fin (n + ι.allCtorArity (.inl s₀) c) := ⟨v.val, by omega⟩
    have hvar := hΓP.var w
    rw [Ctx.get_eq_entry_rename _ w v.val (by omega) rfl, Ctx.entry_append_left _ _ (Nat.zero_le _) hv] at hvar
    rw [fieldPermSubst_lt _ _ hv]
    rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Ctx.entry_append_left _ _ (Nat.zero_le _) hv,
      Expr.rename_subst]
    rw [← Expr.subst_vars] at hvar
    convert hvar using 2
    funext w'
    simp only [Subst.precomp]
    rw [fieldPermSubst_lt _ _ (by simp; omega)]
    rfl
  · have ho : v.val - n < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields := by
      have := v.isLt; omega
    let j := (d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n, ho⟩
    have hj := hm j
    let w : Fin (n + ι.allCtorArity (.inl s₀) c) := ⟨n + j.val, by have := j.isLt; omega⟩
    have hvar := hΓP.var w
    rw [Ctx.get_eq_entry_rename _ w (n + j.val) (by have := j.isLt; omega) rfl,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _)] at hvar
    erw [hj] at hvar
    have hget := fieldTele_ext_get_entry E η Γ ls ps s₀ c (k := 0) .nil ((d.ctorPerm (.inl s₀) c).toMeta j)
    have hv' : v = ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta j).val, by
        have := ((d.ctorPerm (.inl s₀) c).toMeta j).isLt
        change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
        change n + _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields
        omega⟩ :=
      Fin.ext (by
        have h := congrArg Fin.val ((d.ctorPerm (.inl s₀) c).right_inv ⟨v.val - n, ho⟩)
        change v.val = n + ((d.ctorPerm (.inl s₀) c).toMeta ((d.ctorPerm (.inl s₀) c).toLean ⟨v.val - n, ho⟩)).val
        simp only at h
        omega)
    rw [hv']
    erw [hget]
    have hfp : fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := n) (d.ctorPerm (.inl s₀) c)
        ⟨n + ((d.ctorPerm (.inl s₀) c).toMeta j).val, by
          have := ((d.ctorPerm (.inl s₀) c).toMeta j).isLt
          change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
          change n + _ < n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields
          omega⟩ = .var w := by
      unfold fieldPermSubst
      rw [dite_eq_right_of_eq_false (eq_false (show ¬ (n + ((d.ctorPerm (.inl s₀) c).toMeta j).val < n) by omega))]
      congr 1
      apply Fin.ext
      simp [w, (d.ctorPerm (.inl s₀) c).left_inv]
    rw [hfp]
    rw [Expr.rename_rename, Expr.rename_subst, ← Expr.subst_vars] at *
    convert hvar using 2
    funext w'
    simp only [Subst.precomp, Ren.comp, fieldPermSubst, Perm.toRen]
    split <;> rfl

theorem wk_fieldPermSubst {n nf nr k : Nat} (p : Perm (nf + nr)) (e : Expr ζ ℓ n) :
    ((e.wkN nf).wkN nr).subst (fun v => (fieldPermSubst (n := n) p v).wkN k) = (e.wkN (nf + nr)).wkN k := by
  rw [Expr.wkN_eq_rename (e.wkN nf), Expr.wkN_eq_rename e, Expr.rename_rename, Expr.rename_subst,
    Expr.wkN_eq_rename (e.wkN (nf + nr)), Expr.wkN_eq_rename e, Expr.rename_rename, ← Expr.subst_vars]
  congr 1
  funext v
  simp only [Subst.precomp, Ren.comp]
  rw [fieldPermSubst_lt _ _ (by simp [Ren.wkN])]
  simp only [Expr.wkN_eq_rename, rename_var]
  congr 1

theorem var_fieldPermSubst {n nf nr k : Nat} (p : Perm (nf + nr)) (i : Fin (nf + nr)) :
    (Expr.var ⟨n + i.val, by omega⟩ : Expr ζ ℓ (n + nf + nr)).subst
        (fun v => (fieldPermSubst (n := n) p v).wkN k) =
      .var ⟨n + (p.toLean i).val, by have := (p.toLean i).isLt; omega⟩ := by
  simp only [Expr.subst_var]
  unfold fieldPermSubst
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ (n + i.val < n) by omega))]
  simp only [Expr.wkN_eq_rename, rename_var]
  congr 1
  apply Fin.ext
  simp [Ren.wkN]

/-- **The public minor type is a type.** In a context typing the parameters `ps` and motives `ms`, the public minor
type of the primary constructor `(s₀, c)` is a type when the source-order field telescope is well formed and
matches the canonical one along the constructor's permutation. -/
theorem publicCaseType_isType {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (hB : InductiveWF E η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n} (d : IndBlockDecor E η)
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t)
    (hsrc : E[(E.get η).block.params{ls} ++ (d.srcFields (.inl s₀) c){ls}] ⊢ ok)
    (hmatch : (d.ctorPerm (.inl s₀) c).TeleMatch
      ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      ((d.srcFields (.inl s₀) c){ls})) :
    E[Γ] ⊢ publicCaseType E η ls ps ms d (.inl s₀) c typ := by
  have hsrcW : TeleWF E (fun _ => True) (E.get η).block.params{ls} ((d.srcFields (.inl s₀) c){ls}) := by
    have h := (CtxWF.teleWF hsrc).of_append
    simpa using h.2
  have hpsW : E[Γ] ⊢ ps ⊣ (E.get η).block.params{ls} := Inductive.paramSubstEq hps
  have hPf := hsrcW.substitution hpsW
  have hΓP := hPf.appendCtxWF hΓ
  have hσ := fieldPermSubst_wf Γ ls ps d s₀ c hmatch hΓP
  have hΓF := (hB.fieldTele s₀ c hΓ hps).appendCtxWF hΓ
  have hIH : TeleWF E (fun _ => True)
      (Γ ++ Ctx.substN ps (ι.allCtorArity (.inl s₀) c) ((d.srcFields (.inl s₀) c){ls}))
      (Ctx.ofTypes fun k => (allIhType E η ls ps ms (.inl s₀) c (publicIhCoreIdx d (.inl s₀) c k)).subst
        (fieldPermSubst (n := n) (d.ctorPerm (.inl s₀) c))) := by
    apply TeleWF.ofTypes
    intro k
    have ⟨u, ht⟩ := hB.recField_ihType s₀ c (publicIhCoreIdx d (.inl s₀) c k) (by simp) hΓF
      (InductiveWF.primaryFieldParams s₀ c · hps) (InductiveWF.primaryFieldMotive s₀ c · hms) (hB.primaryFieldTargetSubst s₀ c hps)
      (hB.primaryFieldRecursive s₀ c _ hΓ hps)
    exact ⟨u, trivial, ht.substitution hσ⟩
  have hΓPI := hIH.appendCtxWF hΓP
  have hpsF := fun p => InductiveWF.primaryFieldParams s₀ c p hps
  have hmsF := InductiveWF.primaryFieldMotive s₀ c (.inl s₀) hms
  have hfields := fun f => hB.primaryFieldOrdinary s₀ c f hps
  have hrecFields := fun f => hB.primaryFieldRecursive s₀ c f hΓ hps
  have his := fun i => hB.targetIndex_congr s₀ c i hpsF hfields
  have htarget := Defeq.indDF hpsF his
  have hordinary := fun f => hB.ordinaryFieldExpr_congr s₀ c f hpsF (fun g _ => hfields g)
  have hrecursive := fun f => hB.recursiveFieldExpr_congr s₀ c f hpsF hfields
  have hmaj := Defeq.ctorDF hpsF hfields hrecFields hordinary (fun f => (hrecursive f).choose_spec) htarget
  have hX := (hB.motiveResult_congr (.inl s₀) hΓF hpsF hmsF his hmaj).substitution (SubstWF.wkN (Δ := Ctx.ofTypes
    fun k => (allIhType E η ls ps ms (.inl s₀) c (publicIhCoreIdx d (.inl s₀) c k)).subst
      (fieldPermSubst (n := n) (d.ctorPerm (.inl s₀) c))) hσ)
  have hX' := (show E[_] ⊢ _ : Expr.sort l from hX)
  rw [Tele.append_assoc] at hΓPI hX'
  obtain ⟨l₁, hT⟩ := Ctx.pi_isType hΓPI hX'
  refine ⟨l₁, ?_⟩
  unfold publicCaseType publicCaseTele
  simp only [publicFieldPerm_eq]
  have hO : ∀ f : Fin (ι.ctors s₀ c).nfields,
      ((ι.ctors s₀ c).fieldOrdinary f : Expr ζ ℓ (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)).subst
        (fun v => (fieldPermSubst (n := n) (d.ctorPerm (.inl s₀) c) v).wkN (ι.allCtorNIhs (.inl s₀) c)) =
      .var ⟨n + ((d.ctorPerm (.inl s₀) c).toLean ⟨f.val, by change f.val < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega⟩).val, by
        have := ((d.ctorPerm (.inl s₀) c).toLean ⟨f.val, by change f.val < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega⟩).isLt
        change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
        change _ < n + ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) + (ι.ctors s₀ c).nrecFields
        omega⟩ := by
    intro f
    have h := var_fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := n) (k := ι.allCtorNIhs (.inl s₀) c)
      (nf := (ι.ctors s₀ c).nfields) (nr := (ι.ctors s₀ c).nrecFields)
      (d.ctorPerm (.inl s₀) c) ⟨f.val, by omega⟩
    simp only [CtorSig.fieldOrdinary]
    convert h using 2
    simp only [Expr.wkN_eq_rename, rename_var]
    congr 1
  have hR : ∀ r : Fin (ι.ctors s₀ c).nrecFields,
      ((ι.ctors s₀ c).fieldRecursive r : Expr ζ ℓ (n + (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields)).subst
        (fun v => (fieldPermSubst (n := n) (d.ctorPerm (.inl s₀) c) v).wkN (ι.allCtorNIhs (.inl s₀) c)) =
      .var ⟨n + ((d.ctorPerm (.inl s₀) c).toLean ⟨(ι.ctors s₀ c).nfields + r.val, by
          change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega⟩).val, by
        have := ((d.ctorPerm (.inl s₀) c).toLean ⟨(ι.ctors s₀ c).nfields + r.val, by
          change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields; omega⟩).isLt
        change _ < (ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields at this
        change _ < n + ((ι.ctors s₀ c).nfields + (ι.ctors s₀ c).nrecFields) + (ι.ctors s₀ c).nrecFields
        omega⟩ := by
    intro r
    have h := var_fieldPermSubst (ζ := ζ) (ℓ := ℓ) (n := n) (k := ι.allCtorNIhs (.inl s₀) c)
      (nf := (ι.ctors s₀ c).nfields) (nr := (ι.ctors s₀ c).nrecFields)
      (d.ctorPerm (.inl s₀) c) ⟨(ι.ctors s₀ c).nfields + r.val, by
          omega⟩
    simp only [CtorSig.fieldRecursive]
    convert h using 3
    apply Fin.ext
    simp
    omega
  convert hT using 2
  all_goals
    rw [Inductive.motiveResult_subst]
    simp only [Inductive.motiveResult, Ctor.targetIndex_subst, CtorSig.fieldParams, wk_fieldPermSubst, hO, hR,
      Expr.subst_ctor]
    rfl

/-- **The public recursor telescope is well formed** when every primary constructor's source-order field telescope is
well formed and matches the canonical one along its permutation, and the block is not nested. -/
theorem publicRecrTele_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (hB : InductiveWF E η)
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η) (hnest : ι.nnested = 0)
    (hsrc : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      E[(E.get η).block.params{ls} ++ (d.srcFields (.inl s₀) c){ls}] ⊢ ok)
    (hmatch : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)), (d.ctorPerm (.inl s₀) c).TeleMatch
      ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      ((d.srcFields (.inl s₀) c){ls})) :
    TeleWF E (fun _ => True) .nil (publicRecrTele E η s ls l d) := by
  have hpsTele : TeleWF E (fun _ => True) .nil (E.get η).block.params{ls} := by
    simpa using hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓparams : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using hpsTele.appendCtxWF .nil
  have hparamVars (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls}] ⊢ Expr.var p :
        (E.get η).block.paramType ls Expr.var p := by
    simpa using hΓparams.var p
  have hms₁ : TeleWF E (fun _ => True) (E.get η).block.params{ls}
      (E.primaryMotiveBinders η ls l) := by
    apply TeleWF.ofTypes
    intro s₀
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inl s₀) hΓparams hparamVars).appendCtxWF hΓparams)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓms₁ := hms₁.appendCtxWF hΓparams
  have hparamMs₁ (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l] ⊢
        Expr.var (p.castAdd ι.nsorts) :
        (E.get η).block.paramType ls (fun p => Expr.var (p.castAdd ι.nsorts)) p := by
    simpa using (hparamVars p).wkN (Δ := E.primaryMotiveBinders η ls l)
  have hms₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l)
      (E.auxMotiveBinders η ls l) := by
    apply TeleWF.ofTypes
    intro a
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inr a) hΓms₁ hparamMs₁).appendCtxWF hΓms₁)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓmotives := hms₂.appendCtxWF hΓms₁
  have hparamMotives (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested) :
        (E.get η).block.paramType ls
          (fun p => Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested)) p := by
    simpa using (hparamMs₁ p).wkN (Δ := E.auxMotiveBinders η ls l)
  have hmotiveVars (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        (match t with
          | .inl s₀ => Expr.var ((s₀.natAdd ι.nparams).castAdd ι.nnested)
          | .inr a => Expr.var (a.natAdd (ι.nparams + ι.nsorts))) :
        E.allMotiveType η ls (fun p => Expr.var ((p.castAdd ι.nsorts).castAdd ι.nnested)) l t := by
    cases t with
    | inl s₀ =>
      have hv := (hΓms₁.var (Fin.natAdd ι.nparams s₀)).wkN (Δ := E.auxMotiveBinders η ls l)
      simpa [Env.primaryMotiveBinders] using hv
    | inr a =>
      have hv := hΓmotives.var (Fin.natAdd (ι.nparams + ι.nsorts) a)
      simpa [Env.auxMotiveBinders] using hv
  have hmins₁ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l)
      (publicPrimaryCaseBinders E η ls d) := by
    apply TeleWF.ofTypes
    intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := publicCaseType_isType hB d s₀ c hΓmotives (fun p => hparamMotives p) hmotiveVars
      (hsrc s₀ c) (hmatch s₀ c)
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases₁ := hmins₁.appendCtxWF hΓmotives
  have hparamCases₁ (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d] ⊢
        Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)) :
        (E.get η).block.paramType ls
          (fun p => Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) p := by
    simpa using (hparamMotives p).wkN (Δ := publicPrimaryCaseBinders E η ls d)
  have hmotiveCases₁ (t : ι.SortIdx) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d] ⊢
        (match t with
          | .inl s₀ => Expr.var (((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
          | .inr a => Expr.var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))) :
        E.allMotiveType η ls
          (fun p => Expr.var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) l t := by
    have h := (hmotiveVars t).wkN (Δ := publicPrimaryCaseBinders E η ls d)
    cases t <;> simpa using h
  have hmins₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d)
      (publicAuxCaseBinders E η ls d) := by
    apply TeleWF.ofTypes
    intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    exact absurd a.isLt (by omega)
  have hΓcases := hmins₂.appendCtxWF hΓcases₁
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have hparamCases (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d] ⊢
        ps p : (E.get η).block.paramType ls ps p := by
    simpa [ps, Fin.castAdd, Fin.castLE] using (hparamCases₁ p).wkN (Δ := publicAuxCaseBinders E η ls d)
  have his := hB.allIndexTele s hparamCases
  have hΓindices := his.appendCtxWF hΓcases
  have hparamIndices (p : Fin ι.nparams) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d ++
          E.allIndexTele η ls s ps] ⊢ (ps p).wkN (ι.allNindices s) :
        (E.get η).block.paramType ls (fun p => (ps p).wkN (ι.allNindices s)) p := by
    simpa using (hparamCases p).wkN
  have hindexVars (i : Fin (ι.allNindices s)) :
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++
          E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d ++
          E.allIndexTele η ls s ps] ⊢ Expr.var ⟨ι.casesEnd + i.val, by omega⟩ :
        E.allIndexType η ls s (fun p => (ps p).wkN (ι.allNindices s))
          (fun i => Expr.var ⟨ι.casesEnd + i.val, by omega⟩) i := by
    have hv := hΓindices.var (Fin.natAdd ι.casesEnd i)
    rw [Env.allIndexTele_get] at hv
    simpa [Fin.natAdd] using hv
  have hmaj := hB.sortType_congr s hparamIndices hindexVars
  have h1 := hpsTele.append (by simpa using hms₁)
  have h2 := h1.append (by simpa using hms₂)
  have h3 := h2.append (by simpa using hmins₁)
  have h4 := h3.append (by simpa using hmins₂)
  have h5 := h4.append (by simpa using his)
  exact .snoc h5 ⟨E.viewLevel η ls s, trivial, by simpa [ps] using hmaj⟩


/-- In a context `Q ++ PC ++ AC ++ IT` closed by `m`, the slots outside the segment `PC ++ AC` do not depend on it. -/
theorem get_cases_irrel {a b c e : Nat} (Q : Ctx ζ ℓ 0 a) (PC PC' : Ctx ζ ℓ a b) (AC AC' : Ctx ζ ℓ b c)
    (IT : Ctx ζ ℓ c e) (m : Expr ζ ℓ e) (v : Var (e + 1)) (hv : v.val < a ∨ c ≤ v.val) :
    ((Q ++ PC ++ AC ++ IT).snoc m).get v = ((Q ++ PC' ++ AC' ++ IT).snoc m).get v := by
  have hab : a ≤ b := Tele.le PC
  have hbc : b ≤ c := Tele.le AC
  have hce : c ≤ e := Tele.le IT
  by_cases hl : v.val = e
  · have hv' : v = Fin.last e := Fin.ext hl
    rw [hv', Ctx.get_last, Ctx.get_last]
  · rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Ctx.get_eq_entry_rename _ v v.val v.isLt rfl]
    have hlt : v.val < e := by have := v.isLt; omega
    rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt, Ctx.entry_snoc_of_lt _ _ _ _ hlt]
    rcases hv with hv | hv
    · rw [Ctx.entry_append_left _ IT _ (by omega) (by omega), Ctx.entry_append_left _ AC _ (by omega) (by omega),
        Ctx.entry_append_left _ PC _ (by omega) (by omega), Ctx.entry_append_left _ IT _ (by omega) (by omega),
        Ctx.entry_append_left _ AC' _ (by omega) (by omega), Ctx.entry_append_left _ PC' _ (by omega) (by omega)]
    · rw [Ctx.entry_append_right _ IT _ hv hlt, Ctx.entry_append_right _ IT _ hv hlt]

/-- **The public recursor head is well typed.** For a non-nested block whose primary constructors' source-order
field telescopes are well formed and match the canonical ones along their permutations, the public recursor
telescope of `recrHeadSpecWithPerm` is well formed and its body has its return type, whenever the canonical
recursor is allowed at the levels. The canonical recursor (`recrHeadSpec_wf`) substitutes into the public
telescope, each canonical minor premise becoming the adaptor of the public one. -/
theorem recrHeadSpecWithPerm_wf {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η) (hE : EnvWF E)
    (hallow : (E.get η).block.RecAllowed ls l) (hnest : ι.nnested = 0)
    (hsrc : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      E[(E.get η).block.params{ls} ++ (d.srcFields (.inl s₀) c){ls}] ⊢ ok)
    (hmatch : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)), (d.ctorPerm (.inl s₀) c).TeleMatch
      ((((E.get η).block.ctors s₀ c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))
      ((d.srcFields (.inl s₀) c){ls})) :
    let H := recrHeadSpecWithPerm E η s ls l d
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret := by
  intro H
  have hB := hE.inductiveWF η
  have hTele : E[publicRecrTele E η s ls l d] ⊢ ok := by
    simpa using (publicRecrTele_wf hB s ls l d hnest hsrc hmatch).appendCtxWF .nil
  refine ⟨hTele, ?_⟩
  obtain ⟨-, hBody⟩ := recrHeadSpec_wf (s := s) (ls := ls) (l := l) hE hallow
  let psV : Fin ι.nparams → Expr ζ ℓ (ι.recrEnd s) := fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve
  let msV : ι.SortIdx → Expr ζ ℓ (ι.recrEnd s) := fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve
  let isV : Fin (ι.allNindices s) → Expr ζ ℓ (ι.recrEnd s) := fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve
  let majV : Expr ζ ℓ (ι.recrEnd s) := .var (IndSig.RecrBinder.major (s := s)).resolve
  let adapt (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ (ι.recrEnd s) :=
    let base := ι.recrEnd s
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let caseTele : Ctx ζ ℓ base (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      E.allCaseTele η ls psV msV t c
    let minorVar : Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val, by
        have h := (IndSig.RecrBinder.case (s := s) t c).resolve.isLt; omega⟩
    let p := d.ctorPerm t c
    let pubFieldArgs : Fin arity → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun j =>
        let pos := p.toMeta j
        .var ⟨base + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs : Fin nIhs → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun k =>
        let coreIdx := publicIhCoreIdx d t c k
        .var ⟨base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + coreIdx.val,
          by have := coreIdx.isLt; omega⟩
    caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)
  have hHbody : H.body = .recr η s ls l psV msV adapt isV majV := rfl
  have hshared : ∀ b : IndSig.RecrBinder ι s, (∀ t c, b ≠ .case t c) →
      E[publicRecrTele E η s ls l d] ⊢ .var b.resolve : E.recrBinderType η ls l psV msV isV b := by
    intro b hb
    have hv := hTele.var b.resolve
    have hirr : Ctx.get b.resolve (publicRecrTele E η s ls l d) = Ctx.get b.resolve (E.allRecrTele η s ls l) := by
      dsimp only [publicRecrTele, Env.allRecrTele]
      apply get_cases_irrel
      cases b with
      | param p => left; simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
      | motive t =>
        left
        cases t with
        | inl t => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]; omega
        | inr a => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
      | case t c => exact absurd rfl (hb t c)
      | index i => right; simp [IndSig.RecrBinder.resolve]
      | major => right; simp [IndSig.RecrBinder.resolve]
    have hcan := E.allRecrTele_get_subst η ls l psV msV (fun t c => .var (IndSig.RecrBinder.case (s := s) t c).resolve)
      isV majV b
    rw [Inductive.recrSubst_vars, Expr.subst_id] at hcan
    rwa [hirr, hcan] at hv
  have hpsT : ∀ p, E[publicRecrTele E η s ls l d] ⊢ psV p : (E.get η).block.paramType ls psV p :=
    fun p => hshared (.param p) (fun _ _ h => by cases h)
  have hmsT : ∀ t, E[publicRecrTele E η s ls l d] ⊢ msV t : E.allMotiveType η ls psV l t :=
    fun t => hshared (.motive t) (fun _ _ h => by cases h)
  have hcase : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      E[publicRecrTele E η s ls l d] ⊢ adapt (.inl s₀) c : E.allCaseFnType η ls psV msV (.inl s₀) c := by
    intro s₀ c
    have hm : E[publicRecrTele E η s ls l d] ⊢ .var (IndSig.RecrBinder.case (s := s) (.inl s₀) c).resolve :
        publicCaseType E η ls psV msV d (.inl s₀) c := by
      have hv := hTele.var (IndSig.RecrBinder.case (s := s) (.inl s₀) c).resolve
      have hg := publicRecrTele_get_case_subst E η s ls l d s₀ c Subst.id
      rw [Expr.subst_id] at hg
      rw [hg] at hv
      exact hv
    have hadapt := publicMinor_adapt_typed hB d s₀ c hTele hpsT hmsT (hmatch s₀ c) hm
    have hC := (hB.allCaseTele (.inl s₀) c hTele hpsT hmsT).appendCtxWF hTele
    exact Ctx.lam_congr hC hadapt
  have hσ : E[publicRecrTele E η s ls l d] ⊢ Inductive.recrSubst psV msV adapt isV majV ⊣
      E.allRecrTele η s ls l := by
    intro v
    obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
    rw [E.allRecrTele_get_subst η ls l psV msV adapt isV majV b]
    cases b with
    | param p => rw [Inductive.recrSubst_param]; exact hshared (.param p) (fun _ _ h => by cases h)
    | motive t => rw [Inductive.recrSubst_motive]; exact hshared (.motive t) (fun _ _ h => by cases h)
    | case t c =>
      rw [Inductive.recrSubst_case]
      cases t with
      | inl s₀ => exact hcase s₀ c
      | inr a => exact absurd a.isLt (by omega)
    | index i => rw [Inductive.recrSubst_index]; exact hshared (.index i) (fun _ _ h => by cases h)
    | major => rw [Inductive.recrSubst_major]; exact hshared .major (fun _ _ h => by cases h)
  have hsub := hBody.substitution hσ
  change E[publicRecrTele E η s ls l d] ⊢ Expr.recr η s ls l psV msV adapt isV majV : ι.recrBody s
  have hp : ∀ i, Inductive.recrSubst psV msV adapt isV majV (IndSig.RecrBinder.param (s := s) i).resolve = psV i :=
    fun i => Inductive.recrSubst_param psV msV adapt isV majV i
  have hi : ∀ i, Inductive.recrSubst psV msV adapt isV majV (IndSig.RecrBinder.index (s := s) i).resolve = isV i :=
    fun i => Inductive.recrSubst_index psV msV adapt isV majV i
  have hj : Inductive.recrSubst psV msV adapt isV majV (IndSig.RecrBinder.major (s := s)).resolve = majV :=
    Inductive.recrSubst_major psV msV adapt isV majV
  have hm : ∀ t, Inductive.recrSubst psV msV adapt isV majV (IndSig.RecrBinder.motive (s := s) t).resolve = msV t :=
    fun t => Inductive.recrSubst_motive psV msV adapt isV majV t
  convert hsub using 1
  · simp only [recrHeadSpec, Expr.subst_recr, Expr.subst_var, hp, hi, hj, hm, Inductive.recrSubst_case]
  · simp only [recrHeadSpec, Expr.subst_recr, Expr.subst_var, hp, hi, hj, hm, Inductive.recrSubst_case]
  · simp only [recrHeadSpec, IndSig.recrBody, Inductive.motiveResult_subst, Expr.subst_var, hi, hj, hm]
    rfl


end Layered.Check
