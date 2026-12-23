/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Eval
import Metalean.Typing.Env
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Metatheory.SubjectReduction

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Higher-order collection soundness lemmas -/

theorem array_foldlM_eq_some {α β : Type} {f : α → β → Option α} {xs : Array β}
    {init res : α} (h : xs.foldlM f init = some res) :
    ∃ steps : Fin (xs.size + 1) → α,
      steps 0 = init ∧ steps (Fin.last xs.size) = res ∧
      ∀ i : Fin xs.size, f (steps i.castSucc) xs[i.val] = some (steps i.succ) := by
  cases xs with | mk l =>
  have hl : l.foldlM f init = some res := by simpa [Array.foldlM_toList] using h
  have hlist : ∀ (l : List β) (init res : α), l.foldlM f init = some res →
      ∃ steps : Fin (l.length + 1) → α,
        steps 0 = init ∧ steps (Fin.last l.length) = res ∧
        ∀ i : Fin l.length, f (steps i.castSucc) l[i.val] = some (steps i.succ) := by
    intro l
    induction l with
    | nil =>
      intro init res h'
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h'
      subst h'
      exact ⟨fun _ => init, rfl, rfl, fun i => Fin.elim0 i⟩
    | cons x xs ih =>
      intro init res h'
      rw [List.foldlM_cons] at h'
      cases hfx : f init x with
      | none => simp [hfx, Bind.bind] at h'
      | some mid =>
        simp only [hfx, Bind.bind, Option.bind_some] at h'
        obtain ⟨steps, h0, hlast, hstep⟩ := ih mid res h'
        refine ⟨fun i => Fin.cases init steps i, rfl, ?_, fun i => ?_⟩
        · change Fin.cases init steps (Fin.last (xs.length + 1)) = res
          rw [← Fin.succ_last, Fin.cases_succ]
          exact hlast
        · cases i using Fin.cases with
          | zero =>
            change f init x = some (Fin.cases init steps (Fin.succ 0))
            rw [Fin.cases_succ, h0]
            exact hfx
          | succ j => simpa using hstep j
  exact hlist l init res hl

theorem array_mapM_eq_some {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ys.size = xs.size ∧
      ∀ (i : Nat) (hi : i < xs.size) (hi' : i < ys.size), f xs[i] = some ys[i] := by
  have hgo : ∀ (i : Nat) (acc : Array β),
      i ≤ xs.size →
      acc.size = i →
      (∀ (j : Nat) (hj : j < i) (hj1 : j < xs.size) (hj2 : j < acc.size), f xs[j] = some acc[j]) →
      Array.mapM.map f xs i acc = some ys →
      ys.size = xs.size ∧
        ∀ (j : Nat) (hj1 : j < xs.size) (hj2 : j < ys.size), f xs[j] = some ys[j] := by
    intro i
    induction hk : xs.size - i generalizing i with
    | zero =>
      intro acc hle hacc hpre hm
      unfold Array.mapM.map at hm
      have hnot : ¬ (i < xs.size) := by omega
      simp only [hnot, ↓reduceDIte, pure, Option.some.injEq] at hm
      subst hm
      exact ⟨by omega, fun j hj1 hj2 => hpre j (by omega) hj1 hj2⟩
    | succ rem ih =>
      intro acc hle hacc hpre hm
      have hi : i < xs.size := by omega
      unfold Array.mapM.map at hm
      simp only [hi, ↓reduceDIte] at hm
      cases hfi : f xs[i] with
      | none => simp [hfi, Bind.bind] at hm
      | some y =>
        simp only [hfi, Bind.bind, Option.bind_some] at hm
        refine ih (i + 1) (by omega) (acc.push y) (by omega) (by simp [hacc]) (fun j hj hj1 hj2 => ?_) hm
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (by omega)]
          exact hpre j hji hj1 (by omega)
        · have hjeq : j = i := by omega
          subst hjeq
          have hpush : (acc.push y)[j]'hj2 = y := by
            simpa [hacc] using Array.getElem_push_eq (xs := acc) (x := y)
          simpa [hpush] using hfi
  exact hgo 0 (Array.mkEmpty xs.size) (Nat.zero_le _) rfl (fun _ hj _ _ => by omega) h

/-! ### `KInductive` index-offset alignment with `IndSig` -/

theorem KInductive.Denotes.nsorts_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) : kI.nsorts = ι.nsorts :=
  h.ctorsSize

theorem KInductive.Denotes.nnested_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) : kI.nnested = ι.nnested :=
  h.auxSize

theorem KInductive.Denotes.motiveCount_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) : kI.motiveCount = ι.motiveCount := by
  simp [KInductive.motiveCount, IndSig.motiveCount, h.nsorts_eq, h.nnested_eq]

theorem KInductive.Denotes.motiveIdx_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) (t : ι.SortIdx) :
    kI.motiveIdx (IndSig.sortIdxToSum t) = ι.motiveIdx t := by
  cases t <;> simp [KInductive.motiveIdx, IndSig.motiveIdx, IndSig.sortIdxToSum, h.nsorts_eq]

theorem KInductive.Denotes.primaryMinorOffset_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) :
    ∀ k, k ≤ ι.nsorts → kI.primaryMinorOffset k = ι.primaryMinorOffset k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < ι.nsorts := by omega
    have hlt' : k < kI.ctors.size := by rw [h.ctorsSize]; exact hlt
    simp only [KInductive.primaryMinorOffset, IndSig.primaryMinorOffset,
      Array.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some,
      hlt, ↓reduceDIte]
    rw [h.primaryMinorOffset_eq k (by omega), h.ctorsRow ⟨k, hlt⟩]

theorem KInductive.Denotes.auxMinorOffset_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) :
    ∀ k, k ≤ ι.nnested → kI.auxMinorOffset k = ι.auxMinorOffset k
  | 0, _ => by
    simp only [KInductive.auxMinorOffset, IndSig.auxMinorOffset, h.nsorts_eq]
    exact h.primaryMinorOffset_eq ι.nsorts (Nat.le_refl _)
  | k + 1, hk => by
    have hlt : k < ι.nnested := by omega
    have hlt' : k < kI.auxSorts.size := by rw [h.auxSize]; exact hlt
    simp only [KInductive.auxMinorOffset, IndSig.auxMinorOffset,
      Array.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some,
      hlt, ↓reduceDIte]
    rw [h.auxMinorOffset_eq k (by omega), (h.auxSorts ⟨k, hlt⟩).ctorsSize]

theorem KInductive.Denotes.minorCount_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) : kI.minorCount = ι.minorCount := by
  simp only [KInductive.minorCount, IndSig.minorCount, h.nnested_eq]
  exact h.auxMinorOffset_eq ι.nnested (Nat.le_refl _)

theorem KInductive.Denotes.minorIdx_eq {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (h : KInductive.Denotes E η kI I) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    kI.minorIdx (IndSig.sortIdxToSum t) c.val = ι.minorIdx t c := by
  cases t with
  | inl s =>
    simp only [KInductive.minorIdx, IndSig.minorIdx, IndSig.sortIdxToSum]
    rw [h.primaryMinorOffset_eq s.val (Nat.le_of_lt s.isLt)]
  | inr a =>
    simp only [KInductive.minorIdx, IndSig.minorIdx, IndSig.sortIdxToSum]
    rw [h.auxMinorOffset_eq a.val (Nat.le_of_lt a.isLt)]

/-! ### `EnvRep` construction helpers -/

theorem EnvRep.of_reverse_append {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ m₁ m₂ : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {v₁ : Array Val} {σ₁ : Subst ζ ℓ m₁ n}
    {v₂ : Array Val} {σ₂ : Subst ζ ℓ m₂ n}
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (h₁ : v₁.size = m₁)
    (hd₁ : ∀ i : Fin m₁, Val.Rep E Γ (v₁[i.val]'(h₁.symm ▸ i.isLt)) (σ₁ i))
    (h₂ : v₂.size = m₂)
    (hd₂ : ∀ i : Fin m₂, Val.Rep E Γ (v₂[i.val]'(h₂.symm ▸ i.isLt)) (σ₂ i)) :
    EnvRep E Γ (VEnv.mk fls (v₂.toList.reverse ++ v₁.toList.reverse)) rls
      (Fin.append σ₁ σ₂) := by
  refine .mk (by simpa using hls) (fun j => by simpa using hdls j) (by simp [h₁, h₂]; omega) fun idx hidx => ?_
  simp only [VEnv.values_mk]
  have hlen₂ : v₂.toList.reverse.length = m₂ := by simp [h₂]
  by_cases hlt : idx < m₂
  · have hlt' : idx < v₂.toList.reverse.length := by omega
    rw [List.getElem_append_left hlt', List.getElem_reverse]
    have hv : (⟨m₁ + m₂ - 1 - idx, by omega⟩ : Var (m₁ + m₂)) =
        Fin.natAdd m₁ ⟨m₂ - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    rw [hv, Fin.append_right]
    simpa [h₂] using hd₂ ⟨m₂ - 1 - idx, by omega⟩
  · have hge : v₂.toList.reverse.length ≤ idx := by omega
    rw [List.getElem_append_right hge, List.getElem_reverse]
    have hv : (⟨m₁ + m₂ - 1 - idx, by omega⟩ : Var (m₁ + m₂)) =
        Fin.castAdd m₂ ⟨m₁ - 1 - (idx - m₂), by omega⟩ := Fin.ext (by simp; omega)
    rw [hv, Fin.append_left]
    simpa [h₁, hlen₂] using hd₁ ⟨m₁ - 1 - (idx - m₂), by omega⟩

theorem EnvRep.of_array {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {vs : Array Val} {σ : Subst ζ ℓ m n}
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hvs : vs.size = m)
    (hdvs : ∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(hvs.symm ▸ i.isLt)) (σ i)) :
    EnvRep E Γ (VEnv.mk fls vs.toList.reverse) rls σ := by
  refine .mk (by simpa using hls) (fun j => by simpa using hdls j) (by simp [hvs]) fun idx hidx => ?_
  simp only [VEnv.values_mk]
  rw [List.getElem_reverse]
  simpa [hvs] using hdvs ⟨m - 1 - idx, by omega⟩

theorem EnvRep.of_nil {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) :
    EnvRep E Γ (VEnv.mk fls []) rls Fin.elim0 :=
  .mk (by simpa using hls) (fun j => by simpa using hdls j) rfl (fun _ hi => absurd hi (by omega))

theorem EnvRep.push_fresh {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    (D : Expr ζ ℓ n) (hρ : EnvRep E Γ ρ ls σ) :
    EnvRep E (Γ.snoc D) (ρ.push (.neutral (.var n) [])) ls σ.lift := by
  have hvar : Val.Rep E (Γ.snoc D) (.neutral (.var n) []) (.var (Fin.last n)) :=
    .neutral (sp' := []) (.var (Nat.lt_succ_self n)) rfl (fun _ hi => absurd hi (by simp))
  have h1 := (EnvRep.wk D hρ).push hvar
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext w
    cases w using Fin.lastCases with
    | last => simp [Subst.lift]
    | cast v => simp [Subst.lift]
  rwa [heq] at h1

theorem EnvTyped.lift_fresh {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} {D : Expr ζ ℓ n} {u : Level ℓ}
    (hΓ : E[Γ] ⊢ ok) (hσ : EnvTyped E Γ σ) (hD : E[Γ] ⊢ D : .sort u) :
    EnvTyped E (Γ.snoc D) σ.lift := by
  intro w
  cases w using Fin.lastCases with
  | last =>
    rw [Subst.lift_last]
    have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨u, hD⟩
    exact ⟨(Γ.snoc D).get (Fin.last n), hΓ'.var (Fin.last n)⟩
  | cast v =>
    rw [Subst.lift_castSucc]
    obtain ⟨T, hT⟩ := hσ v
    exact ⟨T.wk, hT.wk D⟩

/-! ### Primary structure η reduction theorem (counterpart of `WHRed.structAuxIota_defeq`) -/

theorem WHRed.structIota_defeq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hs : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj t : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hrec : E[Γ] ⊢ .recr η (.inl s) ls l ps ms mins is maj : t) :
    E[Γ] ⊢ .recr η (.inl s) ls l ps ms mins is maj ≡
      (E.get η).block.iotaRhs η ls l ps ms mins s c
        (fun f => hs.projTerm η ls ps f maj) hs.recursive : t := by
  have hB := hE.inductiveWF η
  have ⟨ps', _, _, is', _, _, hps, _, _, _, hmaj, _, _⟩ := Defeq.recr_inv hrec
  have hpsu p := hB.paramType_conv p hps
  have hind : E[Γ] ⊢ (E.get η).block.sortType η (.inl s) ls ps' is' ≡
      .ind η s ls ps hs.indices typ := by
    have his' : is' = hs.indices := funext hs.no_indices.elim
    rw [Inductive.sortType_inl, his']
    exact .ofDefEq (Defeq.indDF hps fun i => hs.no_indices.elim i)
  have hmaj_ty : E[Γ] ⊢ maj : .ind η s ls ps hs.indices := hind.conv hmaj.right
  have hreb : E[Γ] ⊢ hs.rebuildTerm η ls ps maj : .ind η s ls ps hs.indices :=
    hs.rebuildTerm_hasType hB hs.indices hΓ hpsu hmaj_ty
  have heta : E[Γ] ⊢ hs.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps hs.indices :=
    .etaStruct hs hpsu hmaj_ty hreb
  have hr := (Frame.recr η (.inl s) ls l ps ms mins is).plug_defeq hE hΓ
    (heta.symm.retype hE hΓ) hrec
  have hiota := WHRed.iota_defeq (c := c) hE hΓ hr.right
  exact hr.trans hiota

/-! ### `KEnv.Denotes` lookup lemmas -/

theorem KEnv.Denotes.getConst {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    (hkE : KEnv.Denotes kE E) {pos nlevels : Nat} {ty : KExpr}
    (h : getConstType kE pos = some (nlevels, ty)) :
    ∃ (kind : ConstKind) (η : Head ζ (.const kind nlevels)),
      ζ.lookup pos = some ⟨.const kind nlevels, η⟩ ∧
      KExpr.Denotes E nlevels 0 ty (E.get η).constType := by
  unfold getConstType at h
  cases hget : kE[pos]? with
  | none => rw [hget] at h; cases h
  | some entry =>
    rw [hget] at h
    have hlt : pos < kE.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (by omega)] at hget
      cases hget
    have hent := hkE.entries pos hlt
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [hget] at hent
    cases entry with
    | «axiom» nl t =>
      cases h; cases hent with | «axiom» hlu ht => exact ⟨.axiom, _, hlu, ht⟩
    | «theorem» nl t =>
      cases h; cases hent with | «theorem» hlu ht _ => exact ⟨.opaque, _, hlu, ht⟩
    | «opaque» nl t =>
      cases h; cases hent with | «opaque» hlu ht => exact ⟨.opaque, _, hlu, ht⟩
    | «def» nl t v ht' =>
      cases h; cases hent with | «def» hlu ht _ => exact ⟨.def, _, hlu, ht⟩
    | «inductive» _ => cases h
    | quot _ _ => cases h

theorem KEnv.Denotes.getDef {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    (hkE : KEnv.Denotes kE E) {pos nlevels height : Nat} {ty val : KExpr}
    (h : kE[pos]? = some (.def nlevels ty val height)) :
    ∃ (η : Head ζ (.const .def nlevels)),
      ζ.lookup pos = some ⟨.const .def nlevels, η⟩ ∧
      KExpr.Denotes E nlevels 0 ty (E.get η).constType ∧
      KExpr.Denotes E nlevels 0 val (E.get η).defValue := by
  have hlt : pos < kE.size := by
    by_contra hge; rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have hent := hkE.entries pos hlt
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at h
  rw [h] at hent
  cases hent with | «def» hlu ht hv => exact ⟨_, hlu, ht, hv⟩

theorem KEnv.Denotes.getInd {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    (hkE : KEnv.Denotes kE E) {pos : Nat} {kI : KInductive}
    (h : kE[pos]? = some (.inductive kI)) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)),
      ζ.lookup pos = some ⟨.inductive ι, η⟩ ∧
      KInductive.Denotes E η kI (E.get η).block := by
  have hlt : pos < kE.size := by
    by_contra hge; rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have hent := hkE.entries pos hlt
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at h
  rw [h] at hent
  cases hent with | «inductive» hlu hI => exact ⟨_, _, hlu, hI⟩

private theorem sigs_lookup_lt : ∀ {ζ : Sigs} {pos : Nat} {r : (s : Sig) × Head ζ s},
    ζ.lookup pos = some r → pos < ζ.length
  | .nil, _, _, h => by simp [Sigs.lookup] at h
  | .snoc ζ _, pos, r, h => by
    simp only [Sigs.lookup, Sigs.length] at h ⊢
    split at h
    · omega
    · cases hlu : ζ.lookup pos with
      | none => rw [hlu] at h; simp at h
      | some r' => have := sigs_lookup_lt hlu; omega

theorem KEnv.Denotes.getInd_of_lookup {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    (hkE : KEnv.Denotes kE E) {pos : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩) :
    ∃ kI : KInductive,
      kE[pos]? = some (.inductive kI) ∧
      KInductive.Denotes E η kI (E.get η).block := by
  have hlt : pos < kE.size := by rw [hkE.size]; exact sigs_lookup_lt hlu
  have hent := hkE.entries pos hlt
  generalize hke : kE[pos] = ent at hent
  cases hent with
  | «axiom» hlu' => rw [hlu] at hlu'; cases hlu'
  | «theorem» hlu' => rw [hlu] at hlu'; cases hlu'
  | «opaque» hlu' => rw [hlu] at hlu'; cases hlu'
  | «def» hlu' => rw [hlu] at hlu'; cases hlu'
  | quot hlu' => rw [hlu] at hlu'; cases hlu'
  | «inductive» hlu' hI =>
    rw [hlu] at hlu'
    cases hlu'
    exact ⟨_, by rw [Array.getElem?_eq_getElem hlt, hke], hI⟩

theorem KEnv.Denotes.getQuot {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    (hkE : KEnv.Denotes kE E) {pos eqPos : Nat}
    {qr : QuotRule} (h : kE[pos]? = some (.quot eqPos qr)) :
    ∃ (η : Head ζ (.quot qr)),
      ζ.lookup pos = some ⟨.quot qr, η⟩ ∧
      ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩ := by
  have hlt : pos < kE.size := by
    by_contra hge; rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have hent := hkE.entries pos hlt
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at h
  rw [h] at hent
  cases hent with | quot hlu heq => exact ⟨_, hlu, heq⟩

/-! ### Level weakening (`wkLevel`), left-context weakening (`wkLeft`), and `snocFn` -/

/-- Non-dependent snoc on `Fin n → α`. -/
def snocFn {n : Nat} {α : Type _} (f : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.lastCases a f

@[simp] theorem snocFn_last {n : Nat} {α : Type _} (f : Fin n → α) (a : α) :
    snocFn f a (Fin.last n) = a := by
  simp [snocFn]

@[simp] theorem snocFn_castSucc {n : Nat} {α : Type _} (f : Fin n → α) (a : α) (i : Fin n) :
    snocFn f a i.castSucc = f i := by
  simp [snocFn]

/-- Helper: `FLevel.Denotes` on `fls.push fl` with `snocFn rls rl`. -/
theorem denotes_push_level {ℓ ℓ₀ : Nat} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ℓ₀ → RawLevel ℓ} {rl : RawLevel ℓ}
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl) :
    ∀ j : Fin (ℓ₀ + 1),
      FLevel.Denotes ((fls.push fl)[j.val]'(by simp [hls])) (snocFn rls rl j) := by
  intro j
  cases j using Fin.lastCases with
  | last =>
    have hget : (fls.push fl)[ℓ₀]'(by simp [hls]) = fl := by
      simpa [hls] using Array.getElem_push_eq (xs := fls) (x := fl)
    simpa [hget, snocFn_last] using hdl
  | cast i =>
    have hlt : i.val < fls.size := by omega
    simpa [Array.getElem_push_lt hlt, snocFn_castSucc] using hdls i

theorem flevel_denotes_wkLevel {ℓ : Nat} {fl : FLevel} {rl : RawLevel ℓ}
    (h : FLevel.Denotes fl rl) :
    FLevel.Denotes fl (rl.inst fun j : Param ℓ => RawLevel.param j.castSucc) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | max _ _ ih₁ ih₂ => exact .max ih₁ ih₂
  | imax _ _ ih₁ ih₂ => exact .imax ih₁ ih₂
  | param hp => exact .param (Nat.lt_succ_of_lt hp)

private theorem level_wkLevel_mk {ℓ : Nat} (rl : RawLevel ℓ) :
    Level.inst (fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))) (⟦rl⟧ : Level ℓ) =
      (⟦rl.inst fun j : Param ℓ => RawLevel.param j.castSucc⟧ : Level (ℓ + 1)) :=
  (Level.mk_inst (fun j : Param ℓ => RawLevel.param j.castSucc) rl).symm

private theorem mk_wkLevel_fn {ℓ k : Nat} (ls : Fin k → RawLevel ℓ) :
    (fun j => Level.inst (fun i : Param ℓ => (Level.param i.castSucc : Level (ℓ + 1))) (⟦ls j⟧ : Level ℓ)) =
      (fun j => (⟦(ls j){fun i : Param ℓ => RawLevel.param i.castSucc}⟧ : Level (ℓ + 1))) := by
  funext j
  exact level_wkLevel_mk (ls j)

private theorem khead_denotes_wkLevel {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {kh : KHead} {H : HeadSpec ζ ℓ}
    (hd : KHead.Denotes E ℓ kh H) :
    KHead.Denotes E (ℓ + 1) kh (H.instL fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))) := by
  have hinst := hd.instL (fls := FLevel.params ℓ) (rls := fun j : Param ℓ => RawLevel.param j.castSucc)
    (by simp [FLevel.params]) (fun j => by
      simpa [FLevel.params, Fin.castSucc, Fin.castAdd, Fin.castLE] using
        (FLevel.Denotes.param (ℓ := ℓ + 1) (p := j.val) (by omega)))
  have hfl_id : ∀ {fl : FLevel} {rl : RawLevel ℓ}, FLevel.Denotes fl rl →
      fl.inst (FLevel.params ℓ) = fl := by
    intro fl rl hfl
    induction hfl with
    | zero => rfl
    | succ _ ih => simp [FLevel.inst, ih]
    | max _ _ ih₁ ih₂ => simp [FLevel.inst, ih₁, ih₂]
    | imax _ _ ih₁ ih₂ => simp [FLevel.inst, ih₁, ih₂]
    | param hlt => simp [FLevel.inst, FLevel.params, hlt]
  have hkh : kh.instLevels (FLevel.params ℓ) = kh := by
    cases hd with
    | ind _ _ hls hdls =>
      simp only [KHead.instLevels]; congr 1
      apply Array.ext (by simp) fun i hi₁ hi₂ => by
        simpa using hfl_id (hdls ⟨i, by omega⟩)
    | ctor _ _ _ hls hdls =>
      simp only [KHead.instLevels]; congr 1
      apply Array.ext (by simp) fun i hi₁ hi₂ => by
        simpa using hfl_id (hdls ⟨i, by omega⟩)
    | recr _ _ hls hdls hdl =>
      simp only [KHead.instLevels]; congr 1
      · apply Array.ext (by simp) fun i hi₁ hi₂ => by
          simpa using hfl_id (hdls ⟨i, by omega⟩)
      · exact hfl_id hdl
    | quot _ hls hdls _ =>
      simp only [KHead.instLevels]; congr 1
      apply Array.ext (by simp) fun i hi₁ hi₂ => by
        simpa using hfl_id (hdls i (by omega))
  rw [hkh] at hinst
  exact hinst

private theorem strLit_wkLevel {ζ : Sigs} {ℓ k' : Nat}
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (ηOfList : Head ζ (.const .def 0)) (str : String) :
    Expr.instL (fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1)))
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ k') =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
  dsimp only [Expr.strLit, Expr.stringOfList]
  change ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ k'){fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))} = _
  rw [Expr.instL_app, Expr.charList_instL]
  congr 1; dsimp only [InstLevel.inst, Expr.instL]; congr 1; funext j; exact j.elim0

theorem KExpr.Denotes.wkLevel {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {e : KExpr} {e' : Expr ζ ℓ k}
    (h : KExpr.Denotes E ℓ k e e') :
    KExpr.Denotes E (ℓ + 1) k e
      (e'.instL fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))) := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | sort hl =>
    dsimp only [Expr.instL]; rw [level_wkLevel_mk]
    exact .sort (flevel_denotes_wkLevel hl)
  | const hlu hsz hls =>
    dsimp only [Expr.instL]; rw [mk_wkLevel_fn]
    exact .const hlu hsz (fun j => flevel_denotes_wkLevel (hls j))
  | @head _ kh H hd =>
    change KExpr.Denotes E (ℓ + 1) _ _ ((_ : Expr ζ ℓ _){fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))})
    rw [Expr.wkClosed_instL, ← HeadSpec.term_instL]
    exact .head (khead_denotes_wkLevel hd)
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    dsimp only [Expr.instL]; rw [mk_wkLevel_fn]
    exact .ind hs hlu hls (fun j => flevel_denotes_wkLevel (hdls j)) hps ihps his ihis
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    dsimp only [Expr.instL]; rw [mk_wkLevel_fn]
    exact .ctor hs hc hlu hls (fun j => flevel_denotes_wkLevel (hdls j)) hps ihps hfds ihfds hrec ihrec
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    dsimp only [Expr.instL]; rw [mk_wkLevel_fn, level_wkLevel_mk]
    exact .recr hlu hs hls (fun j => flevel_denotes_wkLevel (hdls j)) (flevel_denotes_wkLevel hdl)
      hps ihps hms ihms hmins ihmins his ihis ihmaj
  | quot hlu hl _ _ ihα ihr =>
    dsimp only [Expr.instL]; rw [level_wkLevel_mk]
    exact .quot hlu (flevel_denotes_wkLevel hl) ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    dsimp only [Expr.instL]; rw [level_wkLevel_mk]
    exact .quotMk hlu (flevel_denotes_wkLevel hl) ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.instL]; rw [level_wkLevel_mk, level_wkLevel_mk]
    exact .quotLift hlu (flevel_denotes_wkLevel hl₁) (flevel_denotes_wkLevel hl₂)
      ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    dsimp only [Expr.instL]; rw [level_wkLevel_mk]
    exact .quotInd hlu (flevel_denotes_wkLevel hl) ihα ihr ihβ ihf iha
  | @natLit _ _ num ηNat hlu =>
    rw [show Expr.instL (fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))) (Expr.natLit ηNat num) =
      Expr.natLit ηNat num from Expr.natLit_instL _ ηNat num]
    exact KExpr.Denotes.natLit hlu
  | @strLit _ _ str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
    rw [strLit_wkLevel ηNat ηList ηChar ηOfNat ηOfList str]
    exact KExpr.Denotes.strLit hN hL hC hON hOL
  | @proj _ _ _ _ _ η ηU hs _ hi _ _ _ _ _ _ _ hluU hlu hfi hOK _ ihe =>
    rw [show Expr.instL (fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1)))
        (canonicalProjTerm E η ηU ⟨_, hs⟩ _ hi _ _ _ _ _) =
        canonicalProjTerm E η ηU ⟨_, hs⟩ _ hi _ _ _ _ _ from canonicalProjTerm_instL ..]
    exact .proj hs hi hluU hlu hfi (hOK.instL _) ihe
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

theorem KTele.Denotes.wkLevel {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {kt : Array KExpr}
    {Δ : Ctx ζ ℓ a b} (h : KTele.Denotes E ℓ a b kt Δ) :
    KTele.Denotes E (ℓ + 1) a b kt
      (Δ{fun j : Param ℓ => (Level.param j.castSucc : Level (ℓ + 1))}) :=
  ⟨h.size, fun j hj => by
    rw [← Ctx.entry_instL]
    exact (h.entries j hj).wkLevel⟩

private theorem ren_lift_natAdd (m k : Nat) :
    Ren.lift (Fin.natAdd (m := k) m) = Fin.natAdd (m := k + 1) m := by
  funext v; cases v using Fin.lastCases <;> (apply Fin.ext; simp)

/-- Adding `m` outermost variables to the context leaves de Bruijn indices unchanged! -/
theorem KExpr.Denotes.wkLeft {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} (m : Nat)
    {e : KExpr} {e' : Expr ζ ℓ k}
    (h : KExpr.Denotes E ℓ k e e') :
    KExpr.Denotes E ℓ (m + k) e (e'.rename (Fin.natAdd m)) := by
  induction h with
  | @bvar k idx hlt =>
    have hfin : (Fin.natAdd m ⟨k - 1 - idx, by omega⟩ : Var (m + k)) =
        ⟨m + k - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    dsimp only [Expr.rename]; rw [hfin]
    exact .bvar (by omega)
  | sort hl => exact .sort hl
  | const hlu hsz hls => exact .const hlu hsz hls
  | head hd =>
    rw [Expr.wkClosed_rename]
    exact .head hd
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    exact .ind hs hlu hls hdls hps ihps his ihis
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    exact .ctor hs hc hlu hls hdls hps ihps hfds ihfds hrec ihrec
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    exact .recr hlu hs hls hdls hdl hps ihps hms ihms hmins ihmins his ihis ihmaj
  | quot hlu hl _ _ ihα ihr => exact .quot hlu hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha => exact .quotMk hlu hl ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLift hlu hl₁ hl₂ ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd hlu hl ihα ihr ihβ ihf iha
  | natLit hlu =>
    rw [Expr.natLit_rename]; exact KExpr.Denotes.natLit hlu
  | strLit hN hL hC hON hOL =>
    dsimp only [Expr.strLit, Expr.stringOfList, Expr.rename]
    rw [Expr.charList_rename]
    exact KExpr.Denotes.strLit hN hL hC hON hOL
  | proj hs hi hluU hlu hfi hOK _ ihe =>
    rw [canonicalProjTerm_rename]
    exact .proj hs hi hluU hlu hfi hOK ihe
  | app _ _ ihf iha => exact .app ihf iha
  | @lam k _ _ _ _ _ _ iht ihb =>
    dsimp only [Expr.rename]; rw [ren_lift_natAdd]
    exact KExpr.Denotes.lam iht ihb
  | @forallE k _ _ _ _ _ _ iht ihb =>
    dsimp only [Expr.rename]; rw [ren_lift_natAdd]
    exact KExpr.Denotes.forallE iht ihb
  | @letE k _ _ _ _ _ _ _ _ _ iht ihv ihb =>
    dsimp only [Expr.rename]; rw [ren_lift_natAdd]
    exact KExpr.Denotes.letE iht ihv ihb

/-! ### Denotation + instantiation specs for `kRecFieldTypeExpr` and `kMotiveTypeExpr` -/

theorem subst_liftN_apply_bd {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (c : Nat)
    (v : Var (m + c)) :
    σ.liftN c v =
      if h : v.val < m then (σ ⟨v.val, h⟩).wkN c else .var ⟨n + (v.val - m), by omega⟩ := by
  induction c with
  | zero =>
    have hlt : v.val < m := v.isLt
    simp only [Subst.liftN, hlt, ↓reduceDIte, Expr.wkN]; rfl
  | succ c ih =>
    cases v using Fin.lastCases with
    | last =>
      change (σ.liftN c).lift (Fin.last (m + c)) = _
      rw [Subst.lift_last, dite_eq_right (fun h => absurd h (by simp))]
      congr 1; apply Fin.ext; simp
    | cast v =>
      change (σ.liftN c).lift v.castSucc = _
      simp only [Subst.lift_castSucc, ih v, Fin.val_castSucc]
      split
      · rfl
      · have hlt : n + (v.val - m) < n + c := by omega
        dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
        rw [dite_eq_left hlt]; rfl

private theorem recField_ret_spec {ζ : Sigs} {E : Env ζ} {ℓ n pos nfields arity : Nat}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    {target : ι.SortIdx} {krf : KRecField} {rf : RecField ζ ι nfields arity target}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI I)
    (hrfden : KRecField.Denotes E η krf rf)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin nfields → Expr ζ ℓ n) :
    ∃ ret' : Expr ζ ι.nlevels (ι.nparams + nfields + arity),
      KExpr.Denotes E ι.nlevels (ι.nparams + nfields + arity)
        (match krf.target with
        | .inl s₀ => .ind pos s₀ (FLevel.params kI.nlevels)
            (kBlockVars (krf.tele.size + nfields) kI.params.size) krf.indices
        | .inr a =>
            if _ : a < kI.auxSorts.size then
              let kaux := kI.auxSorts[a]
              .ind kaux.containerPos kaux.sort kaux.levels
                (kaux.params.map (·.lift 0 (krf.tele.size + nfields))) krf.indices
            else .sort .zero) ret' ∧
      ret'{ls}.subst (Subst.liftN (Fin.append ps fds) arity) =
        I.sortType η target ls (fun i => (ps i).wkN arity)
          (rf.instantiatedIndices η ls (Fin.append ps fds)) := by
  have harity : krf.tele.size = arity := by have := hrfden.tele.size; omega
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  rw [hrfden.targetEq]
  cases target with
  | inl s₀ =>
    refine ⟨.ind η s₀ (fun j => (⟦RawLevel.param j⟧ : Level ι.nlevels))
      (fun p => .var ⟨p.val, by omega⟩)
      (fun i => (rf.indices i).instSelf η), ?_, ?_⟩
    · simp only [IndSig.sortIdxToSum]
      refine .ind s₀.isLt hlu (by simp [hden.nlevelsEq])
        (fun j => by simpa [hden.nlevelsEq] using FLevel.denotes_params j)
        (by simp [kBlockVars, hnp])
        (fun p => by
          have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels)
            (k := ι.nparams + nfields + arity)
            (base := arity + nfields) (count := ι.nparams) (by omega) p
          have hidx : ι.nparams + nfields + arity - (arity + nfields) - ι.nparams + p.val = p.val := by
            omega
          simpa [harity, hnp, hidx] using h)
        hrfden.indicesSize (fun i => hrfden.indices i)
    · rw [Expr.inst_ind]
      dsimp only [Expr.subst, Inductive.sortType_inl, InstLevel.inst_tuple]
      congr 1
      funext p
      rw [Expr.inst_var]
      dsimp only [Expr.subst]
      rw [subst_liftN_apply_bd, dite_eq_left (show p.val < ι.nparams + nfields by omega)]
      have : (⟨p.val, by omega⟩ : Fin (ι.nparams + nfields)) = Fin.castAdd _ p := rfl
      rw [this, Fin.append_left]
  | inr a =>
    have ha : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
    have hauxden := hden.auxSorts a
    let aux := I.auxSorts a
    choose rlsAux hrlsAux hrlEq using hauxden.levels
    refine ⟨.ind aux.head aux.sort (fun j => ⟦rlsAux j⟧)
      (fun q => (((aux.params q).instSelf η).wkN nfields).wkN arity)
      (fun i => (rf.indices (i.cast aux.nindices_eq)).instSelf η), ?_, ?_⟩
    · simp only [IndSig.sortIdxToSum, ha, ↓reduceDIte]
      have hsort_lt : (kI.auxSorts[a.val]'ha).sort < aux.containerSig.nsorts := by
        rw [hauxden.sortEq]; exact aux.sort.isLt
      have hsort_eq : (⟨(kI.auxSorts[a.val]'ha).sort, hsort_lt⟩ : Fin aux.containerSig.nsorts) =
          aux.sort := Fin.ext hauxden.sortEq
      have hret_ind : KExpr.Denotes E ι.nlevels (ι.nparams + nfields + arity)
          (.ind (kI.auxSorts[a.val]'ha).containerPos (kI.auxSorts[a.val]'ha).sort
            (kI.auxSorts[a.val]'ha).levels
            ((kI.auxSorts[a.val]'ha).params.map (·.lift 0 (krf.tele.size + nfields)))
            krf.indices)
          (.ind aux.head ⟨(kI.auxSorts[a.val]'ha).sort, hsort_lt⟩ (fun j => ⟦rlsAux j⟧)
            (fun q => (((aux.params q).instSelf η).wkN nfields).wkN arity)
            (fun i => (rf.indices (i.cast (by rw [hsort_eq, aux.nindices_eq]))).instSelf η)) := by
        refine .ind hsort_lt hauxden.containerLookup hauxden.levelsSize hrlsAux
          (by simpa using hauxden.paramsSize)
          (fun q => by
            simp only [Array.getElem_map]
            have hd := KExpr.lift0_denotes (d := nfields + arity) (hauxden.params q)
            have hshift : krf.tele.size + nfields = nfields + arity := by omega
            have hwk : (((aux.params q).instSelf η).wkN nfields).wkN arity ≍
                ((aux.params q).instSelf η).wkN (nfields + arity) := by
              rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
              have hren : (Ren.wkN arity).comp (Ren.wkN nfields) ≍
                  (Ren.wkN (nfields + arity) : Ren ι.nparams (ι.nparams + (nfields + arity))) :=
                Function.hfunext rfl fun v₁ v₂ hv => by
                  cases eq_of_heq hv
                  exact (Fin.heq_ext_iff (by omega)).2 rfl
              exact congr(Expr.rename (target := $(by omega)) $hren $rfl)
            rw [hshift]
            exact (eq_of_heq (congr(KExpr.Denotes E ι.nlevels $(by omega) $rfl $hwk))).mpr hd)
          (by
            rw [hrfden.indicesSize]
            change ι.auxNindices a = aux.containerSig.nindices ⟨_, hsort_lt⟩
            rw [hsort_eq, aux.nindices_eq])
          (fun i => hrfden.indices (i.cast (by rw [hsort_eq, aux.nindices_eq])))
      have hfinal : ∀ (s' : Fin aux.containerSig.nsorts) (heq : s' = aux.sort),
          KExpr.Denotes E ι.nlevels (ι.nparams + nfields + arity)
            (.ind (kI.auxSorts[a.val]'ha).containerPos (kI.auxSorts[a.val]'ha).sort
              (kI.auxSorts[a.val]'ha).levels
              ((kI.auxSorts[a.val]'ha).params.map (·.lift 0 (krf.tele.size + nfields)))
              krf.indices)
            (.ind aux.head s' (fun j => ⟦rlsAux j⟧)
              (fun q => (((aux.params q).instSelf η).wkN nfields).wkN arity)
              (fun i => (rf.indices (i.cast (by rw [heq, aux.nindices_eq]))).instSelf η)) →
          KExpr.Denotes E ι.nlevels (ι.nparams + nfields + arity)
            (.ind (kI.auxSorts[a.val]'ha).containerPos (kI.auxSorts[a.val]'ha).sort
              (kI.auxSorts[a.val]'ha).levels
              ((kI.auxSorts[a.val]'ha).params.map (·.lift 0 (krf.tele.size + nfields)))
              krf.indices)
            (.ind aux.head aux.sort (fun j => ⟦rlsAux j⟧)
              (fun q => (((aux.params q).instSelf η).wkN nfields).wkN arity)
              (fun i => (rf.indices (i.cast aux.nindices_eq)).instSelf η)) := by
        rintro _ rfl h; exact h
      exact hfinal _ hsort_eq hret_ind
    · rw [Expr.inst_ind]
      dsimp only [Expr.subst, Inductive.sortType_inr, InstLevel.inst_tuple]
      congr 1
      · funext j; dsimp only [Inductive.auxLevels]; exact congrArg (InstLevel.inst ls) (hrlEq j)
      · funext q
        dsimp only [Inductive.auxParams]
        rw [Expr.wkN_instL, Expr.wkN_instL, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename,
          ← Expr.subst_vars, Expr.subst_subst]
        congr 1
        funext p
        dsimp only [Subst.comp, Expr.subst, Ren.comp, Ren.wkN]
        rw [subst_liftN_apply_bd, dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
        have : (⟨(Fin.castAdd arity (Fin.castAdd nfields p)).val, by simp only [Fin.val_castAdd]; omega⟩ : Fin (ι.nparams + nfields)) =
            Fin.castAdd _ p := Fin.ext rfl
        rw [this, Fin.append_left]

/-- Specification of `kRecFieldTypeExpr` for a primary constructor's recursive field. -/
theorem kRecFieldTypeExpr_spec {ζ : Sigs} {E : Env ζ} {ℓ n pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI I)
    (f : Fin (ι.ctors s c).nrecFields)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) :
    ∃ e' : Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields),
      KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
        (kRecFieldTypeExpr pos kI (ι.ctors s c).nfields
          (((kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'(
            (hden.ctorsRow s).symm ▸ c.isLt)).recursive[f.val]'(
            ((hden.ctors s c).recursiveSize).symm ▸ f.isLt))) e' ∧
      e'{ls}.subst (Fin.append ps fds) =
        (I.ctors s c).recursiveFieldExpr I η ls ps fds f := by
  have hrfden := (hden.ctors s c).recursive f
  obtain ⟨ret', hretDen, hretEq⟩ := recField_ret_spec hlu hden hrfden ls ps fds
  refine ⟨((I.ctors s c).recursive f).tele.pi ret', ?_, ?_⟩
  · unfold kRecFieldTypeExpr
    exact kPiTele_denotes hrfden.tele hretDen
  · rw [Ctor.recursiveFieldExpr_eq, Ctx.pi_instL, Ctx.pi_subst]
    exact congrArg₂ Ctx.pi hretEq rfl

/-- Specification of `kMotiveTypeExpr` for a primary sort `s`. -/
theorem kMotiveTypeExpr_spec {ζ : Sigs} {E : Env ζ} {ℓ n pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI I)
    (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) :
    ∃ e' : Expr ζ (ι.nlevels + 1) ι.nparams,
      KExpr.Denotes E (ι.nlevels + 1) ι.nparams
        (kMotiveTypeExpr pos s.val kI.nlevels kI.params.size
          (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt))) e' ∧
      (e'.instL (snocFn ls l)).subst ps = I.motiveType η ls ps l s := by
  have hidxDen := hden.indices s
  have hidxSz : (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt)).size = ι.nindices s := by
    have := hidxDen.size; omega
  have hnp : kI.params.size = ι.nparams := by
    have := hden.params.size; omega
  let liftLvl : Param ι.nlevels → Level (ι.nlevels + 1) := fun j => .param j.castSucc
  have hteleDen : KTele.Denotes E (ι.nlevels + 1) ι.nparams (ι.nparams + ι.nindices s)
      (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt))
      ((I.indices s){liftLvl}) := hidxDen.wkLevel
  let majTy' : Expr ζ (ι.nlevels + 1) (ι.nparams + ι.nindices s) :=
    .ind η s (fun j => (⟦RawLevel.param j.castSucc⟧ : Level (ι.nlevels + 1)))
      (fun p => .var ⟨p.val, by omega⟩)
      (fun i => .var ⟨ι.nparams + i.val, by omega⟩)
  have hmajDen : KExpr.Denotes E (ι.nlevels + 1) (ι.nparams + ι.nindices s)
      (KExpr.ind pos s.val (FLevel.params kI.nlevels)
        (kBlockVars (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt)).size kI.params.size)
        (kBlockVars 0 (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt)).size))
      majTy' := by
    refine .ind s.isLt hlu (by simp [hden.nlevelsEq])
      (fun j => by
        simp only [FLevel.params, Array.getElem_ofFn]
        exact .param (Nat.lt_succ_of_lt j.isLt))
      (by simp [kBlockVars, hnp])
      (fun p => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.nparams + ι.nindices s)
          (base := ι.nindices s) (count := ι.nparams) (by omega) p
        have hidx : ι.nparams + ι.nindices s - ι.nindices s - ι.nparams + p.val = p.val := by omega
        simpa [hidxSz, hnp, hidx] using h)
      (by simp [kBlockVars, hidxSz])
      (fun i => by
        have h := kBlockVars_denotes (E := E) (ℓ := ι.nlevels + 1) (k := ι.nparams + ι.nindices s)
          (base := 0) (count := ι.nindices s) (by omega) i
        have hidx : ι.nparams + ι.nindices s - 0 - ι.nindices s + i.val = ι.nparams + i.val := by omega
        simpa [hidxSz, hidx] using h)
  have hbodyDen : KExpr.Denotes E (ι.nlevels + 1) (ι.nparams + ι.nindices s)
      (.forallE
        (KExpr.ind pos s.val (FLevel.params kI.nlevels)
          (kBlockVars (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt)).size kI.params.size)
          (kBlockVars 0 (kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt)).size))
        (.sort (.param kI.nlevels)))
      (.forallE majTy' (.sort (.param (Fin.last ι.nlevels)))) :=
    .forallE hmajDen (by rw [hden.nlevelsEq]; exact .sort (.param (Nat.lt_succ_self _)))
  refine ⟨((I.indices s){liftLvl}).pi (.forallE majTy' (.sort (.param (Fin.last ι.nlevels)))),
    kPiTele_denotes hteleDen hbodyDen, ?_⟩
  change (((I.indices s){liftLvl}).pi _){snocFn ls l}.subst ps = _
  rw [Ctx.pi_instL, Ctx.pi_subst]
  have hteleEq : Ctx.substN ps (ι.nindices s) (((I.indices s){liftLvl}){snocFn ls l}) =
      I.indexTele ls s ps := by
    unfold Inductive.indexTele
    congr 1
    rw [Ctx.instL_instL]
    congr 1
    funext j
    simp [liftLvl, Level.inst_param, snocFn_castSucc]
  rw [hteleEq]
  unfold Inductive.motiveType Inductive.motiveTele
  change ((I.indexTele ls s ps).pi _) = ((I.indexTele ls s ps).snoc _).pi (.sort l)
  simp only [Ctx.pi, Tele.foldr]
  congr 1
  rw [Expr.inst_forallE, Expr.inst_sort]
  dsimp only [Expr.subst]
  rw [Level.inst_param, snocFn_last]
  congr 1
  dsimp only [majTy']
  rw [Expr.inst_ind]
  dsimp only [Expr.subst, InstLevel.inst_tuple]
  congr 1
  · funext j
    change (Level.param j.castSucc){snocFn ls l} = ls j
    rw [Level.inst_param, snocFn_castSucc]
  · funext p
    rw [Expr.inst_var]; dsimp only [Expr.subst]
    rw [subst_liftN_apply_bd, dite_eq_left p.isLt]
  · funext i
    rw [Expr.inst_var]; dsimp only [Expr.subst]
    rw [subst_liftN_apply_bd, dite_eq_right (show ¬ (ι.nparams + i.val < ι.nparams) by omega)]
    congr 1; apply Fin.ext; simp

private theorem tele_castEnd_heq {α : Nat → Type _} {a b b' : Nat} (h : b = b')
    (Δ : Tele α a b) : Δ.castEnd h ≍ Δ := by
  subst h; rfl

/-- Corollary: `Env.allMotiveType` for an auxiliary sort `a` equals the container's `motiveType`! -/
theorem allMotiveType_inr_eq_motiveType {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (l : Level ℓ) (a : Fin ι.nnested) :
    E.allMotiveType η ls ps l (.inr a) =
      (E.get ((E.get η).block.auxSorts a).head).block.motiveType
        ((E.get η).block.auxSorts a).head
        ((E.get η).block.auxLevels a ls)
        ((E.get η).block.auxParams η a ls ps)
        l ((E.get η).block.auxSorts a).sort := by
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  unfold Env.allMotiveType Env.allMotiveTele Env.allIndexTele Inductive.motiveType Inductive.motiveTele
  have hni : aux.containerSig.nindices aux.sort = ι.auxNindices a := aux.nindices_eq
  have hbody :
      Expr.forallE
        (I.sortType η (.inr a) ls (fun i => (ps i).wkN (ι.auxNindices a))
          (fun index => .var ⟨n + index.val, by dsimp [IndSig.allNindices]; omega⟩))
        (.sort l) ≍
      Expr.forallE
        (.ind aux.head aux.sort (I.auxLevels a ls)
          (fun i => (I.auxParams η a ls ps i).wkN (aux.containerSig.nindices aux.sort))
          (fun index => .var ⟨n + index.val, by omega⟩))
        (.sort l) := by
    have hps_eq : ∀ q,
        I.auxParams η a ls (fun i => (ps i).wkN (ι.auxNindices a)) q ≍
          (I.auxParams η a ls ps q).wkN (aux.containerSig.nindices aux.sort) := by
      intro q
      have h1 : I.auxParams η a ls (fun i => (ps i).wkN (ι.auxNindices a)) q =
          (I.auxParams η a ls ps q).wkN (ι.auxNindices a) := by
        unfold Inductive.auxParams
        rw [Expr.wkN_eq_rename, Expr.subst_rename]
        congr 1; funext p; exact Expr.wkN_eq_rename (ps p) _
      rw [h1]
      exact congr(Expr.wkN (n := n) (I.auxParams η a ls ps q) $hni.symm)
    have hps_fn : I.auxParams η a ls (fun i => (ps i).wkN (ι.auxNindices a)) ≍
        (fun q => (I.auxParams η a ls ps q).wkN (aux.containerSig.nindices aux.sort)) :=
      Function.hfunext rfl fun q₁ q₂ hq => by cases eq_of_heq hq; exact hps_eq q₁
    have his_fn :
        (fun i : Fin (aux.containerSig.nindices aux.sort) =>
          (Expr.var ⟨n + (i.cast hni).val, by omega⟩ : Expr ζ ℓ (n + ι.auxNindices a))) ≍
        (fun i : Fin (aux.containerSig.nindices aux.sort) =>
          (Expr.var ⟨n + i.val, by omega⟩ : Expr ζ ℓ (n + aux.containerSig.nindices aux.sort))) :=
      Function.hfunext rfl fun i₁ i₂ hi => by
        cases eq_of_heq hi
        have hv : (⟨n + (i₁.cast hni).val, by omega⟩ : Var (n + ι.auxNindices a)) ≍
            (⟨n + i₁.val, by omega⟩ : Var (n + aux.containerSig.nindices aux.sort)) :=
          (Fin.heq_ext_iff (by omega)).2 rfl
        exact congr(Expr.var (n := $(by omega)) $hv)
    have hind_heq :
        I.sortType η (.inr a) ls (fun i => (ps i).wkN (ι.auxNindices a))
          (fun index => .var ⟨n + index.val, by dsimp [IndSig.allNindices]; omega⟩) ≍
        Expr.ind aux.head aux.sort (I.auxLevels a ls)
          (fun i => (I.auxParams η a ls ps i).wkN (aux.containerSig.nindices aux.sort))
          (fun index => .var ⟨n + index.val, by omega⟩) := by
      rw [Inductive.sortType_inr]
      exact congr(Expr.ind (n := $(by omega)) $rfl $rfl $rfl $hps_fn $his_fn)
    have hsort_heq : (Expr.sort l : Expr ζ ℓ (n + ι.auxNindices a + 1)) ≍
        (Expr.sort l : Expr ζ ℓ (n + aux.containerSig.nindices aux.sort + 1)) :=
      congr(Expr.sort (n := $(by omega)) $rfl)
    exact congr(Expr.forallE (n := $(by omega)) $hind_heq $hsort_heq)
  have htele_heq :
      (I_a.indexTele (I.auxLevels a ls) aux.sort (I.auxParams η a ls ps)).castEnd
        (by rw [hni]) ≍
      I_a.indexTele (I.auxLevels a ls) aux.sort (I.auxParams η a ls ps) :=
    tele_castEnd_heq (by rw [hni])
      (I_a.indexTele (I.auxLevels a ls) aux.sort (I.auxParams η a ls ps))
  exact eq_of_heq (by
    change Tele.foldr Expr.forallE _ _ ≍ Tele.foldr Expr.forallE _ _
    exact congr(Tele.foldr (b := $(by omega)) $rfl $hbody $htele_heq))

/-! ### Denotation specs for `kRecFieldTypeExpr` (base) and `kProjMotiveBody` -/

theorem kRecFieldTypeExpr_denotes_base {ζ : Sigs} {E : Env ζ} {pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (r : Fin (ι.ctors s c).nrecFields) :
    KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
      (kRecFieldTypeExpr pos kI (ι.ctors s c).nfields
        (((kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'(
          (hden.ctorsRow s).symm ▸ c.isLt)).recursive[r.val]'(
          ((hden.ctors s c).recursiveSize).symm ▸ r.isLt)))
      (recFieldBaseType E η s c r) := by
  obtain ⟨e', hde', heq⟩ := kRecFieldTypeExpr_spec hlu hden r Level.param
    (fun p => .var (p.castAdd (ι.ctors s c).nfields))
    (fun f => .var (f.natAdd ι.nparams))
  have hsub : (Fin.append
      (fun p : Fin ι.nparams => (Expr.var (p.castAdd (ι.ctors s c).nfields) : Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)))
      (fun f : Fin (ι.ctors s c).nfields => .var (f.natAdd ι.nparams))) = Subst.id := by
    funext v; cases v using Fin.addCases with
    | left p => simp [Subst.id]
    | right f => simp [Subst.id]
  have hrec : ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η Level.param
      (fun p => .var (p.castAdd (ι.ctors s c).nfields))
      (fun f => .var (f.natAdd ι.nparams)) r = recFieldBaseType E η s c r := by
    simp [Ctor.recursiveFieldExpr, recFieldBaseType, hsub]
  rw [Expr.instL_param, hsub, Expr.subst_id, hrec] at heq
  exact heq ▸ hde'

/-- Soundness of `kProjMotiveBody`: given `GenericProjOK` for all mentioned earlier ordinary
fields, `kProjMotiveBody` denotes `canonicalProjMotive ... Subst.id fieldIdx`. -/
theorem kProjMotiveBody_denotes {ζ : Sigs} {E : Env ζ} {ℓ punitPos pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {kI : KInductive} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))}
    {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {kc : KCtor} {mb : KExpr}
    (hluU : ζ.lookup punitPos = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hkc : kc = (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'((hden.ctorsRow s).symm ▸ c.isLt))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hmb : kProjMotiveBody punitPos pos s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) = some mb)
    (hearlier : match fieldIdx with
      | .inl f =>
        ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
          ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
            (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j)
      | .inr r =>
        ∀ (j : Fin (ι.ctors s c).nfields),
          ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
          GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
            (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j)) :
    KExpr.Denotes E ℓ (ι.nparams + 1) mb
      (canonicalProjMotive E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id fieldIdx) := by
  subst hkc
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hcden := hden.ctors s c
  set kc := ((kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'((hden.ctorsRow s).symm ▸ c.isLt))
  have hvarLast : KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar 0) (.var (Fin.last ι.nparams)) := by
    have hfin : (Fin.last ι.nparams : Var (ι.nparams + 1)) = ⟨ι.nparams + 1 - 1 - 0, by omega⟩ :=
      Fin.ext (by simp)
    rw [hfin]; exact .bvar (by omega)
  have hpsDen : ∀ p : Fin ι.nparams,
      KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar (kI.params.size - p.val))
        ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk := by
    intro p
    have hwk : ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk =
        .var ⟨ι.nparams + 1 - 1 - (kI.params.size - p.val), by omega⟩ := by
      dsimp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      rw [dite_eq_left (by omega)]
      congr 1; apply Fin.ext; simp; omega
    rw [hwk]; exact .bvar (by omega)
  cases fieldIdx with
  | inl f =>
    have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
    simp only [kProjMotiveBody, Sum.map_inl, Array.getElem?_eq_getElem hf_lt, Option.map_some,
      Option.bind_some] at hmb
    split at hmb
    · cases hmb
    · rename_i hnoProj
      simp only [Bool.not_eq_true', Option.some.injEq] at hnoProj hmb
      have hnoProj' : kc.ordinary[f.val].type.noProj = true := Bool.eq_true_of_not_eq_false hnoProj
      subst hmb
      have hfdDen : KExpr.Denotes E ι.nlevels (ι.nparams + f.val)
          kc.ordinary[f.val].type (((E.get η).block.ctors s c).ordinary f).type :=
        (hcden.ordinary f).type
      have hsubSz : ((Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)) ++
          (Array.ofFn fun j : Fin f.val =>
            if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
              KExpr.proj punitPos pos s.val (.inl j.val) (.bvar 0)
            else .bvar 0)).size = ι.nparams + f.val := by
        simp [hnp]
      have hsubDen : ∀ i : Fin (ι.nparams + f.val),
          KExpr.Denotes E ℓ (ι.nparams + 1)
            (((Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)) ++
              (Array.ofFn fun j : Fin f.val =>
                if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
                  KExpr.proj punitPos pos s.val (.inl j.val) (.bvar 0)
                else .bvar 0))[i.val]'(by omega))
            (Fin.append (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk)
              (fun j : Fin f.val =>
                if (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ then
                  canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                    (((E.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level{fun k => (⟦rls k⟧ : Level ℓ)}
                    (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk)
                    (.inl ⟨j.val, by omega⟩) (.var (Fin.last ι.nparams))
                else .var (Fin.last ι.nparams)) i) := by
        intro i
        cases i using Fin.addCases with
        | left p =>
          have hlt : p.val < (Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)).size := by
            simp [hnp]
          simp only [Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
          exact hpsDen p
        | right j =>
          have hge : (Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)).size ≤
              ι.nparams + j.val := by simp [hnp]
          simp only [Fin.append_right, Fin.val_natAdd]
          rw [Array.getElem_append_right hge]
          simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
          have hmentEq : kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) =
              (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ := by
            have hm := KExpr.mentions_denotes hnoProj' hfdDen (show f.val - 1 - j.val < ι.nparams + f.val by omega)
            have hfin : (⟨ι.nparams + f.val - 1 - (f.val - 1 - j.val), by omega⟩ : Var (ι.nparams + f.val)) =
                ⟨ι.nparams + j.val, by omega⟩ := Fin.ext (by simp; omega)
            rwa [hfin] at hm
          rw [hmentEq]
          split
          · rename_i hment
            exact .proj s.isLt hi hluU hlu rfl (hearlier ⟨j.val, by omega⟩ j.isLt hment) hvarLast
          · exact hvarLast
      have hres := KExpr.instSubst_denotes hls hdls hsubSz hsubDen (c := 0) hfdDen
      rw [canonicalProjMotive, canonicalOrdProjMotive]
      simpa only [canonicalProjTerm, canonicalProjMotive, Subst.liftN, InstLevel.inst, Nat.add_zero] using hres
  | inr r =>
    have hr_lt : r.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact r.isLt
    simp only [kProjMotiveBody, Sum.map_inr, Array.getElem?_eq_getElem hr_lt, Option.map_some,
      Option.bind_some] at hmb
    split at hmb
    · cases hmb
    · rename_i hnoProj
      simp only [Bool.not_eq_true', Option.some.injEq] at hnoProj hmb
      have hnoProj' : (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r.val]).noProj = true :=
        Bool.eq_true_of_not_eq_false hnoProj
      subst hmb
      have hordSz : kc.ordinary.size = (ι.ctors s c).nfields := hcden.ordinarySize
      have hbaseDen : KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
          (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r.val])
          (recFieldBaseType E η s c r) := by
        rw [hordSz]
        exact kRecFieldTypeExpr_denotes_base hlu hden r
      have hsubSz : ((Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)) ++
          (Array.ofFn fun j : Fin kc.ordinary.size =>
            if (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
              KExpr.proj punitPos pos s.val (.inl j.val) (.bvar 0)
            else .bvar 0)).size = ι.nparams + (ι.ctors s c).nfields := by
        simp [hnp, hordSz]
      have hsubDen : ∀ i : Fin (ι.nparams + (ι.ctors s c).nfields),
          KExpr.Denotes E ℓ (ι.nparams + 1)
            (((Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)) ++
              (Array.ofFn fun j : Fin kc.ordinary.size =>
                if (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
                  KExpr.proj punitPos pos s.val (.inl j.val) (.bvar 0)
                else .bvar 0))[i.val]'(by omega))
            (Fin.append (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk)
              (fun j : Fin (ι.ctors s c).nfields =>
                if (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ then
                  canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                    (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)}
                    (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wk)
                    (.inl j) (.var (Fin.last ι.nparams))
                else .var (Fin.last ι.nparams)) i) := by
        intro i
        cases i using Fin.addCases with
        | left p =>
          have hlt : p.val < (Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)).size := by
            simp [hnp]
          simp only [Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
          exact hpsDen p
        | right j =>
          have hge : (Array.ofFn fun p : Fin kI.params.size => KExpr.bvar (kI.params.size - p.val)).size ≤
              ι.nparams + j.val := by simp [hnp]
          simp only [Fin.append_right, Fin.val_natAdd]
          rw [Array.getElem_append_right hge]
          simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
          have hmentEq : (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[r.val]).mentions
              (kc.ordinary.size - 1 - j.val) =
              (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ := by
            have hm := KExpr.mentions_denotes hnoProj' hbaseDen
              (show kc.ordinary.size - 1 - j.val < ι.nparams + (ι.ctors s c).nfields by omega)
            have hfin : (⟨ι.nparams + (ι.ctors s c).nfields - 1 - (kc.ordinary.size - 1 - j.val), by omega⟩ :
                Var (ι.nparams + (ι.ctors s c).nfields)) = ⟨ι.nparams + j.val, by omega⟩ :=
              Fin.ext (by simp; omega)
            rwa [hfin] at hm
          rw [hmentEq]
          split
          · rename_i hment
            exact .proj s.isLt hi hluU hlu rfl (hearlier j hment) hvarLast
          · exact hvarLast
      have hres := KExpr.instSubst_denotes hls hdls hsubSz hsubDen (c := 0) hbaseDen
      rw [canonicalProjMotive, canonicalRecProjMotive]
      simpa only [canonicalProjTerm, canonicalProjMotive, Subst.liftN, InstLevel.inst, Nat.add_zero] using hres

end Metalean.Checker.Value
