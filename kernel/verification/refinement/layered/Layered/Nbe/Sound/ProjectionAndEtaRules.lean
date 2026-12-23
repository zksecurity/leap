import Layered.Nbe.FieldExchange
import Layered.Nbe.Sound.SpinesAndCheckRules
import Layered.Nbe.Sound.BuiltinAndConvRules
import Metalean.Semantics.Inversion

/-!
# Soundness Preservation — Group C: Projections, Structure η, and Telescope Helpers

Proves `SoundnessMotive` preservation for the provable Group C rules against the definitions in
`Judgments.lean` and `Motives.lean`:
- `repC_unique_defeq` & `cHeadRep_unique_defeq` (uniqueness of `RepC`/`CHeadRep` up to `Defeq`)
- `sound_ctorProj` (constructor projections under both owner rules)
- `sound_inferProj` (`Derives.inferProj` at both `.io` and `.full` → `MotiveInferIO` / `MotiveInferFull`)
- `sound_projFieldsDone` (`Derives.projFieldsDone` → `MotiveProjFields`)
- `sound_propGuardSkip`, `sound_propGuardCheck`, `sound_projPropIO`, `sound_projPropDeclared`,
  `sound_projPropCheck`
- `sound_etaNotProp`, `sound_etaProofOnly`, `sound_etaFieldsDone`, `sound_etaFieldsNext`,
  `sound_instManyNil`, `sound_instManyCons`, `sound_fieldsStep`, `sound_proofOnly`
- `sound_structEta_conditional` (complete proof of both `isProp = true` via `Defeq.proofIrrel`
  and `isProp = false` via `Defeq.etaStruct`, parameterized explicitly by the exact
  `LogicalWorld`/`RowReadsAsC`/`NonrecStructure` stop-rule hypotheses).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   litU8List litB StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (ctxEquiv_toLeft substEquiv_symm canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

theorem litL_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    {cs : List Char} {t : Expr ζ ℓ₁ 0}
    (h : litL E B cs = some t) : litL E B cs = some (t{ls}) := by
  induction cs generalizing t with
  | nil =>
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h ⊢
    obtain ⟨n0, hn0, ch, hch, rfl⟩ := h
    exact ⟨n0{ls}, by simpa using litC_instL ls hn0, ch{ls}, by simpa using litC_instL ls hch, rfl⟩
  | cons c cs ih =>
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h ⊢
    obtain ⟨co, hco, ch, hch, cn, hcn, nv, hnv, tl, htl, rfl⟩ := h
    exact ⟨co{ls}, by simpa using litC_instL ls hco,
      ch{ls}, by simpa using litC_instL ls hch,
      cn{ls}, by simpa using litC_instL ls hcn,
      nv{ls}, litN_instL ls hnv,
      tl{ls}, ih htl, rfl⟩

theorem litS_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    {s : String} {t : Expr ζ ℓ₁ 0}
    (h : litS E B s = some t) : litS E B s = some (t{ls}) := by
  simp only [litS, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h ⊢
  obtain ⟨ol, hol, l, hl, rfl⟩ := h
  exact ⟨ol{ls}, by simpa using litC_instL ls hol, l{ls}, litL_instL ls hl, rfl⟩

/-! ### 1. Cross-Scope `ExprDenotes` Uniqueness & Mutual `RepC`/`CHeadRep` Uniqueness -/

private theorem rawUnivDenotes_subst_eq {L : LogicalWorld}
    {ps₁ ps₂ : List Std.U32} {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup}
    {s : Assign → Assign}
    {ls₁ : Param ps₁.length → Level L.ps.length}
    {ls₂ : Param ps₂.length → Level L.ps.length}
    (hs₁ : SubstDenotesC ps₁ L.ps s ls₁)
    (hs₂ : SubstDenotesC ps₂ L.ps s ls₂)
    {l : Std.U32} {r₁ : RawLevel ps₁.length} {r₂ : RawLevel ps₂.length}
    (hr₁ : RawUnivDenotes L.srcLevels ps₁ hnd₁ l r₁)
    (hr₂ : RawUnivDenotes L.srcLevels ps₂ hnd₂ l r₂) :
    (⟦r₁⟧ : Level ps₁.length){ls₁} = (⟦r₂⟧ : Level ps₂.length){ls₂} := by
  ext ν
  obtain ⟨φ, hφ⟩ := AssignMatches.exists_assign L.hnodup ν
  have hφ₁ := hs₁ ν φ hφ
  have hφ₂ := hs₂ ν φ hφ
  have haux : ∀ {l : Std.U32} {r₁ : RawLevel ps₁.length} {r₂ : RawLevel ps₂.length},
      RawUnivDenotes L.srcLevels ps₁ hnd₁ l r₁ →
      RawUnivDenotes L.srcLevels ps₂ hnd₂ l r₂ →
      Level.eval (fun i => (ls₁ i).eval ν) (⟦r₁⟧ : Level ps₁.length) =
        Level.eval (fun i => (ls₂ i).eval ν) (⟦r₂⟧ : Level ps₂.length) := by
    intro l r₁ r₂ h1 h2
    induction h1 generalizing r₂ with
    | zero hz =>
      cases h2 with
      | zero _ => rfl
      | param h | succ h _ | max h _ _ | imax h _ _ => rw [hz] at h; cases h
    | @param _ p i hp hget =>
      cases h2 with
      | @param _ p2 i2 hp2 hget2 =>
        rw [hp] at hp2; cases hp2
        have h1' := hφ₁ i
        have h2' := hφ₂ i2
        dsimp only at h1' h2'
        change (ls₁ i).eval ν = (ls₂ i2).eval ν
        rw [← h1', ← h2', hget, hget2]
      | zero h | succ h _ | max h _ _ | imax h _ _ => rw [hp] at h; cases h
    | succ hs _ iha =>
      cases h2 with
      | succ hs2 hb2 =>
        rw [hs] at hs2; cases hs2
        have h := iha hb2
        change Nat.succ (Level.eval _ (⟦_⟧ : Level ps₁.length)) =
          Nat.succ (Level.eval _ (⟦_⟧ : Level ps₂.length))
        rw [h]
      | zero h | param h | max h _ _ | imax h _ _ => rw [hs] at h; cases h
    | max hm _ _ iha ihb =>
      cases h2 with
      | max hm2 ha2 hb2 =>
        rw [hm] at hm2; cases hm2
        have ha := iha ha2
        have hb := ihb hb2
        change Nat.max (Level.eval _ (⟦_⟧ : Level ps₁.length)) (Level.eval _ (⟦_⟧ : Level ps₁.length)) =
          Nat.max (Level.eval _ (⟦_⟧ : Level ps₂.length)) (Level.eval _ (⟦_⟧ : Level ps₂.length))
        rw [ha, hb]
      | zero h | param h | succ h _ | imax h _ _ => rw [hm] at h; cases h
    | imax hm _ _ iha ihb =>
      cases h2 with
      | imax hm2 ha2 hb2 =>
        rw [hm] at hm2; cases hm2
        have ha := iha ha2
        have hb := ihb hb2
        change RawLevel.eval (fun i => (ls₁ i).eval ν) (RawLevel.imax _ _) =
          RawLevel.eval (fun i => (ls₂ i).eval ν) (RawLevel.imax _ _)
        simp only [RawLevel.eval]
        change (if Level.eval _ (⟦_⟧ : Level ps₁.length) = 0 then 0
          else max (Level.eval _ (⟦_⟧ : Level ps₁.length)) (Level.eval _ (⟦_⟧ : Level ps₁.length))) =
          (if Level.eval _ (⟦_⟧ : Level ps₂.length) = 0 then 0
          else max (Level.eval _ (⟦_⟧ : Level ps₂.length)) (Level.eval _ (⟦_⟧ : Level ps₂.length)))
        rw [ha, hb]
      | zero h | param h | succ h _ | max h _ _ => rw [hm] at h; cases h
  rw [Level.eval_inst, Level.eval_inst]
  exact haux hr₁ hr₂

private theorem univDenotes_subst_eq {L : LogicalWorld}
    {ps₁ ps₂ : List Std.U32} {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup}
    {s : Assign → Assign}
    {ls₁ : Param ps₁.length → Level L.ps.length}
    {ls₂ : Param ps₂.length → Level L.ps.length}
    (hs₁ : SubstDenotesC ps₁ L.ps s ls₁)
    (hs₂ : SubstDenotesC ps₂ L.ps s ls₂)
    {l : Std.U32} {u₁ : Level ps₁.length} {u₂ : Level ps₂.length}
    (hu₁ : UnivDenotes L.srcLevels ps₁ hnd₁ l u₁)
    (hu₂ : UnivDenotes L.srcLevels ps₂ hnd₂ l u₂) :
    u₁{ls₁} = u₂{ls₂} := by
  obtain ⟨r₁, hr₁, rfl⟩ := hu₁
  obtain ⟨r₂, hr₂, rfl⟩ := hu₂
  exact rawUnivDenotes_subst_eq hs₁ hs₂ hr₁ hr₂

private theorem not_avoids_of_node_bound {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e : Std.U32} {i : Std.U32} (hnd : L.nodes e.val = some (.Bound i)) :
    ¬ Avoids W e i.val := by
  intro hav
  cases hav with
  | bound hw hne =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact hne rfl
  | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | app hw _ _ | lam hw _ _
  | pi hw _ _ | letE hw _ _ _ | proj hw _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem avoids_app_of_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e f a : Std.U32} {i : Nat} (hnd : L.nodes e.val = some (.App f a))
    (hav : Avoids W e i) : Avoids W f i ∧ Avoids W a i := by
  cases hav with
  | app hw hf ha =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact ⟨hf, ha⟩
  | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | lam hw _ _
  | pi hw _ _ | letE hw _ _ _ | proj hw _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem avoids_lam_of_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e d b : Std.U32} {i : Nat} (hnd : L.nodes e.val = some (.Lam d b))
    (hav : Avoids W e i) : Avoids W d i ∧ Avoids W b (i + 1) := by
  cases hav with
  | lam hw hd hb =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact ⟨hd, hb⟩
  | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | app hw _ _
  | pi hw _ _ | letE hw _ _ _ | proj hw _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem avoids_pi_of_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e d b : Std.U32} {i : Nat} (hnd : L.nodes e.val = some (.Pi d b))
    (hav : Avoids W e i) : Avoids W d i ∧ Avoids W b (i + 1) := by
  cases hav with
  | pi hw hd hb =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact ⟨hd, hb⟩
  | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | app hw _ _
  | lam hw _ _ | letE hw _ _ _ | proj hw _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem avoids_let_of_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e t v b : Std.U32} {i : Nat} (hnd : L.nodes e.val = some (.Let t v b))
    (hav : Avoids W e i) : Avoids W t i ∧ Avoids W v i ∧ Avoids W b (i + 1) := by
  cases hav with
  | letE hw ht hv hb =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact ⟨ht, hv, hb⟩
  | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | app hw _ _
  | lam hw _ _ | pi hw _ _ | proj hw _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem avoids_proj_of_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e owner s : Std.U32} {idx : Std.U32} {i : Nat} (hnd : L.nodes e.val = some (.Proj owner idx s))
    (hav : Avoids W e i) : Avoids W s i := by
  cases hav with
  | proj hw hs =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'
    exact hs
  | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | byteArray hw | app hw _ _
  | lam hw _ _ | pi hw _ _ | letE hw _ _ _ =>
    have hL' := hL.nodesAgree e _ hw
    rw [hnd] at hL'; cases hL'

private theorem extended_bound_agreement {W : World} {L : LogicalWorld} {n k1 k₂ : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {x y T : Expr L.ζ L.ps.length n}
    {sub₁ : Subst L.ζ L.ps.length k1 n} {sub₂ : Subst L.ζ L.ps.length k₂ n}
    {b : Std.U32} (hvEq : L.E[Γ] ⊢ x ≡ y : T)
    (hsub : ∀ i (hi₁ : i < k1) (hi₂ : i < k₂), ¬ Avoids W b (i + 1) →
      ∃ Tv, L.E[Γ] ⊢ sub₁ ⟨k1 - 1 - i, by omega⟩ ≡ sub₂ ⟨k₂ - 1 - i, by omega⟩ : Tv) :
    ∀ i (hi1 : i < k1 + 1) (hi2 : i < k₂ + 1), ¬ Avoids W b i →
    ∃ Tv, L.E[Γ] ⊢ (sub₁.extend x) ⟨k1 + 1 - 1 - i, by omega⟩ ≡
      (sub₂.extend y) ⟨k₂ + 1 - 1 - i, by omega⟩ : Tv := by
  intro i hi1 hi2 hnav
  cases i with
  | zero =>
    have hv1 : (⟨k1 + 1 - 1 - 0, by omega⟩ : Var (k1 + 1)) = Fin.last k1 := Fin.ext (by simp)
    have hv2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp)
    rw [hv1, hv2, Subst.extend_last, Subst.extend_last]
    exact ⟨_, hvEq⟩
  | succ i' =>
    obtain ⟨Tv, hEq⟩ := hsub i' (by omega) (by omega) hnav
    have hv1 : (⟨k1 + 1 - 1 - (i' + 1), by omega⟩ : Var (k1 + 1)) =
        Fin.castSucc ⟨k1 - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
    have hv2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
        Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
    rw [hv1, hv2, Subst.extend_castSucc, Subst.extend_castSucc]
    exact ⟨Tv, hEq⟩

private theorem lifted_free_agreement {L : LogicalWorld} {n k1 k₂ : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} (D : Expr L.ζ L.ps.length n)
    {φ1 : Std.U32 → Option (Var k1)} {φ₂ : Std.U32 → Option (Var k₂)}
    {sub₁ : Subst L.ζ L.ps.length k1 n} {sub₂ : Subst L.ζ L.ps.length k₂ n}
    (hfree : ∀ fv v₁ v₂, φ1 fv = some v₁ → φ₂ fv = some v₂ →
      sub₁ v₁ = sub₂ v₂ ∨ ∃ Tv, L.E[Γ] ⊢ sub₁ v₁ ≡ sub₂ v₂ : Tv)
    : ∀ fv v₁ v₂,
    Leap.EndStatement.liftFree φ1 fv = some v₁ →
    Leap.EndStatement.liftFree φ₂ fv = some v₂ →
    sub₁.lift v₁ = sub₂.lift v₂ ∨
    ∃ Tv, L.E[Γ.snoc D] ⊢ sub₁.lift v₁ ≡ sub₂.lift v₂ : Tv := by
  intro fv v₁ v₂ hv₁ hv₂
  simp only [Leap.EndStatement.liftFree, Option.map_eq_some_iff] at hv₁ hv₂
  obtain ⟨w₁, hw₁, rfl⟩ := hv₁
  obtain ⟨w₂, hw₂, rfl⟩ := hv₂
  rcases hfree fv w₁ w₂ hw₁ hw₂ with heq | ⟨Tv, hEq⟩
  · exact .inl (by simp [Subst.lift_castSucc, heq])
  · exact .inr ⟨Tv.wk, by simpa [Subst.lift_castSucc] using hEq.wk _⟩

private theorem lifted_bound_agreement {W : World} {L : LogicalWorld} {n k1 k₂ : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {sub₁ : Subst L.ζ L.ps.length k1 n} {sub₂ : Subst L.ζ L.ps.length k₂ n}
    {b : Std.U32} (hΓd1 : L.E[Γ.snoc D] ⊢ ok)
    (hsub : ∀ i (hi₁ : i < k1) (hi₂ : i < k₂), ¬ Avoids W b (i + 1) →
      ∃ Tv, L.E[Γ] ⊢ sub₁ ⟨k1 - 1 - i, by omega⟩ ≡ sub₂ ⟨k₂ - 1 - i, by omega⟩ : Tv) :
    ∀ i (hi1 : i < k1 + 1) (hi2 : i < k₂ + 1), ¬ Avoids W b i →
    ∃ Tv, L.E[Γ.snoc D] ⊢
      sub₁.lift ⟨k1 + 1 - 1 - i, by omega⟩ ≡ sub₂.lift ⟨k₂ + 1 - 1 - i, by omega⟩ : Tv := by
  intro i hi1 hi2 hnav
  cases i with
  | zero =>
    refine ⟨D.wk, ?_⟩
    have hv1 : (⟨k1 + 1 - 1 - 0, by omega⟩ : Var (k1 + 1)) = Fin.last k1 := Fin.ext (by simp)
    have hv2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp)
    rw [hv1, hv2, Subst.lift_last, Subst.lift_last]
    simpa using hΓd1.var (Fin.last n)
  | succ i' =>
    obtain ⟨Tv, hEq⟩ := hsub i' (by omega) (by omega) hnav
    refine ⟨Tv.wk, ?_⟩
    have hv1 : (⟨k1 + 1 - 1 - (i' + 1), by omega⟩ : Var (k1 + 1)) =
        Fin.castSucc ⟨k1 - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
    have hv2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
        Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
    rw [hv1, hv2, Subst.lift_castSucc, Subst.lift_castSucc]
    exact hEq.wk _

/-- Cross-scope uniqueness of `ExprDenotes`: two readings of the same frozen AST node `e`
under possibly different universe parameter lists `(ps₁, ls₁)`, `(ps₂, ls₂)` (representing the
same `SubstDenotesC` substitution `s`) and different binder depths `(k₁, sub₁)`, `(k₂, sub₂)`
(agreeing up to `Defeq` on all non-avoided de Bruijn indices) produce definitionally equal
expressions whenever both are well-typed in `Γ`. -/
theorem exprDenotes_cross_unique_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {ps₁ ps₂ : List Std.U32} {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup}
    {s : Assign → Assign}
    {ls₁ : Param ps₁.length → Level L.ps.length}
    {ls₂ : Param ps₂.length → Level L.ps.length}
    (hs₁ : SubstDenotesC ps₁ L.ps s ls₁)
    (hs₂ : SubstDenotesC ps₂ L.ps s ls₂)
    {k₁ m₁ k₂ m₂ n : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext L.ζ ps₁.length k₁ m₁}
    {Ξ₂ : Leap.EndStatement.LocalContext L.ζ ps₂.length k₂ m₂}
    {φ₁ : Std.U32 → Option (Var k₁)} {φ₂ : Std.U32 → Option (Var k₂)}
    {e : Std.U32} {e₁' : Expr L.ζ ps₁.length k₁} {e₂' : Expr L.ζ ps₂.length k₂}
    (hd₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ Ξ₁ φ₁ e e₁')
    (hd₂ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₂ hnd₂ Ξ₂ φ₂ e e₂')
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {sub₁ : Subst L.ζ L.ps.length k₁ n} {sub₂ : Subst L.ζ L.ps.length k₂ n}
    {T₁ T₂ : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hfree : ∀ fv v₁ v₂, φ₁ fv = some v₁ → φ₂ fv = some v₂ →
      sub₁ v₁ = sub₂ v₂ ∨ ∃ Tv, L.E[Γ] ⊢ sub₁ v₁ ≡ sub₂ v₂ : Tv)
    (hsub : ∀ i (hi₁ : i < k₁) (hi₂ : i < k₂), ¬ Avoids W e i →
      ∃ Tv, L.E[Γ] ⊢ sub₁ ⟨k₁ - 1 - i, by omega⟩ ≡ sub₂ ⟨k₂ - 1 - i, by omega⟩ : Tv)
    (h1 : L.E[Γ] ⊢ (e₁'{ls₁}).subst sub₁ : T₁)
    (h2 : L.E[Γ] ⊢ (e₂'{ls₂}).subst sub₂ : T₂) :
    L.E[Γ] ⊢ (e₁'{ls₁}).subst sub₁ ≡ (e₂'{ls₂}).subst sub₂ : T₁ := by
  induction hd₁ generalizing k₂ m₂ Ξ₂ φ₂ e₂' n Γ sub₂ T₁ T₂ with
  | @bound k1 _ _ _ _ i hi hnd =>
    cases hd₂ with
    | bound hi2 hnd2 =>
      rw [hnd] at hnd2; cases hnd2
      have hnav := not_avoids_of_node_bound hL hnd
      obtain ⟨Tv, hEq⟩ := hsub i.val hi hi2 hnav
      exact Defeq.retype L.hE hΓ hEq h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | free hnd hφx =>
    cases hd₂ with
    | free hnd2 hφx2 =>
      rw [hnd] at hnd2; cases hnd2
      rcases hfree _ _ _ hφx hφx2 with heq | ⟨Tv, hEq⟩
      · simpa [Expr.inst_var, Expr.subst_var, heq] using h1
      · exact Defeq.retype L.hE hΓ hEq h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @sort _ _ _ _ _ l u hnd hu =>
    cases hd₂ with
    | sort hnd2 hu2 =>
      rw [hnd] at hnd2; cases hnd2
      have huEq := univDenotes_subst_eq hs₁ hs₂ hu hu2
      have h1' : L.E[Γ] ⊢ .sort (Level.inst ls₁ u) : T₁ := h1
      exact Eq.mp (congrArg (fun lv => L.E[Γ] ⊢ .sort (Level.inst ls₁ u) ≡ .sort lv : T₁) huEq) h1'
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @const _ _ _ _ _ cname us lv₁ occ rc t₁ hnd hres hco hlv₁ hden₁ =>
    cases hd₂ with
    | @const _ _ _ _ _ _ _ lv₂ occ₂ rc₂ t₂ hnd2 hres2 hco2 hlv₂ hden₂ =>
      rw [hnd] at hnd2; cases hnd2
      rw [hres] at hres2; cases hres2
      rw [hco] at hco2; cases hco2
      have hlen1 := List.Forall₂.length_eq hlv₁
      have hlen2 := List.Forall₂.length_eq hlv₂
      have hlvEq : lv₁.map (·{ls₁}) = lv₂.map (·{ls₂}) := by
        apply List.ext_getElem (by simp [hlen1.symm.trans hlen2])
        intro idx h1i h2i
        simp only [List.getElem_map]
        have hu1 := (List.forall₂_iff_get.mp hlv₁).2 idx (by simp at h1i; omega) (by simpa using h1i)
        have hu2 := (List.forall₂_iff_get.mp hlv₂).2 idx (by simp at h1i; omega) (by simpa using h2i)
        exact univDenotes_subst_eq hs₁ hs₂ hu1 hu2
      have hd1 := denoteCoord_instL ls₁ hden₁
      have hd2 := denoteCoord_instL ls₂ hden₂
      rw [hlvEq] at hd1
      have htEq : t₁{ls₁} = t₂{ls₂} := Option.some.inj (hd1.symm.trans hd2)
      have heq : (t₁.wkClosed{ls₁}).subst sub₁ = (t₂.wkClosed{ls₂}).subst sub₂ := by
        rw [Expr.instL_wkClosed, Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.wkClosed_subst, htEq]
      rw [← heq]; exact h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @natLit _ _ _ _ _ k t₁ hnd hlit₁ =>
    cases hd₂ with
    | natLit hnd2 hlit2 =>
      rw [hnd] at hnd2; cases hnd2
      have htEq := Option.some.inj ((litN_instL ls₁ hlit₁).symm.trans (litN_instL ls₂ hlit2))
      rw [Expr.instL_wkClosed, Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.wkClosed_subst, ← htEq]
      simpa [Expr.instL_wkClosed, Expr.wkClosed_subst] using h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @strLit _ _ _ _ _ sv t₁ hnd hlit₁ =>
    cases hd₂ with
    | strLit hnd2 hlit2 =>
      rw [hnd] at hnd2; cases hnd2
      have htEq := Option.some.inj ((litS_instL ls₁ hlit₁).symm.trans (litS_instL ls₂ hlit2))
      rw [Expr.instL_wkClosed, Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.wkClosed_subst, ← htEq]
      simpa [Expr.instL_wkClosed, Expr.wkClosed_subst] using h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @byteArrayLit _ _ _ _ _ bs t₁ hnd hlit₁ =>
    cases hd₂ with
    | byteArrayLit hnd2 hlit2 =>
      rw [hnd] at hnd2; cases hnd2
      have htEq := Option.some.inj ((litB_instL ls₁ hlit₁).symm.trans (litB_instL ls₂ hlit2))
      rw [Expr.instL_wkClosed, Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.wkClosed_subst, ← htEq]
      simpa [Expr.instL_wkClosed, Expr.wkClosed_subst] using h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @app _ _ _ _ _ f a f₁' a₁' hnd _ _ ihf iha =>
    cases hd₂ with
    | @app _ _ _ _ _ _ _ f₂' a₂' hnd2 hf2 ha2 =>
      rw [hnd] at hnd2; cases hnd2
      obtain ⟨D₁, B₁, hf1T, ha1T, _⟩ := Defeq.app_inv h1
      obtain ⟨D₂, B₂, hf2T, ha2T, _⟩ := Defeq.app_inv h2
      have hfEq := ihf hf2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_app_of_L hL hnd hav).1))
        hf1T hf2T
      have haEq := iha ha2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_app_of_L hL hnd hav).2))
        ha1T ha2T
      exact Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfEq haEq) h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @lam k1 _ _ φ1 _ d b d₁' b₁' hnd _ _ ihd ihb =>
    cases hd₂ with
    | @lam _ _ _ _ _ _ _ d₂' b₂' hnd2 hd2 hb2 =>
      rw [hnd] at hnd2; cases hnd2
      obtain ⟨B₁, hb1T, hT1⟩ := Defeq.lam_inv h1 hΓ
      obtain ⟨B₂, hb2T, hT2⟩ := Defeq.lam_inv h2 hΓ
      have ⟨_, hPi1⟩ := hT1.right
      have ⟨⟨uD₁, hd1Sort⟩, ⟨uB₁, hB₁Sort⟩⟩ := Defeq.forallE_inv hPi1
      have ⟨_, hPi2⟩ := hT2.right
      have ⟨⟨uD₂, hd2Sort⟩, ⟨uB₂, _⟩⟩ := Defeq.forallE_inv hPi2
      have hdEq := ihd hd2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_lam_of_L hL hnd hav).1))
        hd1Sort hd2Sort
      have hΓd1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨_, hd1Sort⟩
      have hb2T1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ (b₂'{ls₂}).subst sub₂.lift : B₂ :=
        Defeq.snocConv hdEq.symm hb2T
      have hbEq := ihb hb2 hΓd1 (lifted_free_agreement _ hfree)
        (lifted_bound_agreement hΓd1
          (fun i hi1 hi2 hn => hsub i hi1 hi2 (fun hav => hn (avoids_lam_of_L hL hnd hav).2))) hb1T hb2T1
      have hlamEq : L.E[Γ] ⊢ .lam ((d₁'{ls₁}).subst sub₁) ((b₁'{ls₁}).subst sub₁.lift) ≡
          .lam ((d₂'{ls₂}).subst sub₂) ((b₂'{ls₂}).subst sub₂.lift) :
          .forallE ((d₁'{ls₁}).subst sub₁) B₁ :=
        Defeq.lamDF hdEq hB₁Sort (Defeq.snocConv hdEq hB₁Sort) hbEq (Defeq.snocConv hdEq hbEq)
      exact hT1.symm.conv hlamEq
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @pi k1 _ _ φ1 _ d b d₁' b₁' hnd _ _ ihd ihb =>
    cases hd₂ with
    | @pi _ _ _ _ _ _ _ d₂' b₂' hnd2 hd2 hb2 =>
      rw [hnd] at hnd2; cases hnd2
      have ⟨⟨uD₁, hd1Sort⟩, ⟨uB₁, hb1Sort⟩⟩ := Defeq.forallE_inv h1
      have ⟨⟨uD₂, hd2Sort⟩, ⟨uB₂, hb2Sort⟩⟩ := Defeq.forallE_inv h2
      have hdEq := ihd hd2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_pi_of_L hL hnd hav).1))
        hd1Sort hd2Sort
      have hΓd1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨_, hd1Sort⟩
      have hb2Sort1 : L.E[Γ.snoc ((d₁'{ls₁}).subst sub₁)] ⊢ (b₂'{ls₂}).subst sub₂.lift : .sort uB₂ :=
        Defeq.snocConv hdEq.symm hb2Sort
      have hbEq := ihb hb2 hΓd1 (lifted_free_agreement _ hfree)
        (lifted_bound_agreement hΓd1
          (fun i hi1 hi2 hn => hsub i hi1 hi2 (fun hav => hn (avoids_pi_of_L hL hnd hav).2))) hb1Sort hb2Sort1
      have hpiEq : L.E[Γ] ⊢ .forallE ((d₁'{ls₁}).subst sub₁) ((b₁'{ls₁}).subst sub₁.lift) ≡
          .forallE ((d₂'{ls₂}).subst sub₂) ((b₂'{ls₂}).subst sub₂.lift) : .sort (uD₁.imax uB₁) :=
        Defeq.forallEDF hdEq hbEq (Defeq.snocConv hdEq hbEq)
      exact Defeq.retype L.hE hΓ hpiEq h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @letE k1 _ _ φ1 _ t v b t₁' v₁' b₁' hnd _ _ _ iht ihv ihb =>
    cases hd₂ with
    | @letE _ _ _ _ _ _ _ _ t₂' v₂' b₂' hnd2 ht2 hv2 hb2 =>
      rw [hnd] at hnd2; cases hnd2
      obtain ⟨r₁, ⟨_, ht1S⟩, hv1T, hb1Inst, hEq1⟩ := Defeq.letE_inv h1 hΓ
      obtain ⟨r₂, ⟨_, ht2S⟩, hv2T, hb2Inst, _⟩ := Defeq.letE_inv h2 hΓ
      have ⟨_, hr1S⟩ := hb1Inst.regular
      have htEq := iht ht2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_let_of_L hL hnd hav).1))
        ht1S ht2S
      have hvEq := ihv hv2 hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_let_of_L hL hnd hav).2.1))
        hv1T hv2T
      have hfree' : ∀ fv w₁ w₂,
          Leap.EndStatement.liftFree φ1 fv = some w₁ →
          Leap.EndStatement.liftFree φ₂ fv = some w₂ →
          (sub₁.extend ((v₁'{ls₁}).subst sub₁)) w₁ = (sub₂.extend ((v₂'{ls₂}).subst sub₂)) w₂ ∨
          ∃ Tv, L.E[Γ] ⊢ (sub₁.extend ((v₁'{ls₁}).subst sub₁)) w₁ ≡
            (sub₂.extend ((v₂'{ls₂}).subst sub₂)) w₂ : Tv := by
        intro fv w₁ w₂ hw₁ hw₂
        simp only [Leap.EndStatement.liftFree, Option.map_eq_some_iff] at hw₁ hw₂
        obtain ⟨u₁, hu₁, rfl⟩ := hw₁
        obtain ⟨u₂, hu₂, rfl⟩ := hw₂
        simpa [Subst.extend_castSucc] using hfree fv u₁ u₂ hu₁ hu₂
      have hb1Sub : L.E[Γ] ⊢ (b₁'{ls₁}).subst (sub₁.extend ((v₁'{ls₁}).subst sub₁)) : r₁ := by
        simpa [InstLevel.inst, Expr.subst_lift_inst] using hb1Inst
      have hb2Sub : L.E[Γ] ⊢ (b₂'{ls₂}).subst (sub₂.extend ((v₂'{ls₂}).subst sub₂)) : r₂ := by
        simpa [InstLevel.inst, Expr.subst_lift_inst] using hb2Inst
      have hbEq := ihb hb2 hΓ hfree' (extended_bound_agreement hvEq
        (fun i hi1 hi2 hn => hsub i hi1 hi2 (fun hav => hn (avoids_let_of_L hL hnd hav).2.2))) hb1Sub hb2Sub
      have hTEq : L.E[Γ] ⊢ r₁ ≡ r₂ typ := Defeq.uniqTy L.hE hΓ hbEq.right hb2Sub
      have hb2Inst' : L.E[Γ] ⊢ ((b₂'{ls₂}).subst sub₂.lift).inst ((v₂'{ls₂}).subst sub₂) : r₁ :=
        hTEq.symm.conv hb2Inst
      have hz1 : L.E[Γ] ⊢ ((Expr.letE t₁' v₁' b₁'){ls₁}).subst sub₁ ≡
          ((b₁'{ls₁}).subst sub₁.lift).inst ((v₁'{ls₁}).subst sub₁) : r₁ :=
        Defeq.zeta ht1S hv1T hr1S hb1Inst
      have hz2 : L.E[Γ] ⊢ ((Expr.letE t₂' v₂' b₂'){ls₂}).subst sub₂ ≡
          ((b₂'{ls₂}).subst sub₂.lift).inst ((v₂'{ls₂}).subst sub₂) : r₁ :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hr1S hb2Inst'
      have hbInstEq : L.E[Γ] ⊢ ((b₁'{ls₁}).subst sub₁.lift).inst ((v₁'{ls₁}).subst sub₁) ≡
          ((b₂'{ls₂}).subst sub₂.lift).inst ((v₂'{ls₂}).subst sub₂) : r₁ := by
        simpa [InstLevel.inst, Expr.subst_lift_inst] using hbEq
      exact hEq1.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @proj ι₁ η₁ _ _ _ _ _ _ _ _ s₁ occ₁ sSort₁ c₁ hi₁ ls_p₁ v₁ ps_raw₁ fieldIdx₁ d₁
      hnd hres₁ hco₁ hdec₁ hc₁ _ hfi₁ _ _ _ hgp₁ ihs =>
    cases hd₂ with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ _ s₂ occ₂ sSort₂ c₂ hi₂ ls_p₂ v₂ ps_raw₂ fieldIdx₂ d₂
        hnd2 hres₂ hco₂ hdec₂ _ _ hfi₂ hs₂ _ _ hgp₂ =>
      rw [hnd] at hnd2; cases hnd2
      rw [hres₁] at hres₂; cases hres₂
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      obtain rfl : c₁ = c₂ := (hc₁ c₂).symm
      obtain rfl : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm
      obtain rfl : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      rw [Metalean.Checker.Value.canonicalProjTerm_instL,
          Metalean.Checker.Value.canonicalProjTerm_subst] at h1 ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_instL,
          Metalean.Checker.Value.canonicalProjTerm_subst] at h2 ⊢
      obtain ⟨hps1, hs1⟩ := canonicalProjTerm_typing_inv L.hE h1
      obtain ⟨hps2, hs2⟩ := canonicalProjTerm_typing_inv L.hE h2
      have hsEq := ihs hs₂ hΓ hfree
        (fun i hi1 hi2 hnav => hsub i hi1 hi2 (fun hav => hnav (avoids_proj_of_L hL hnd hav)))
        hs1 hs2
      have hindTEq := Defeq.uniqTy L.hE hΓ hsEq.right hs2
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η₁ sSort₁ (fun q => (ls_p₁ q){ls₁})
          (fun p => ((ps_raw₁ p){ls₁}).subst sub₁) hi₁.elim :
          .sort (L.E.get η₁).block.level{fun q => (ls_p₁ q){ls₁}} :=
        Defeq.indDF hps1 (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      have hgp1' := (hfi₁ ▸ hgp₁.1).instL ls₁
      have hgp2' := (hfi₂ ▸ hgp₂.1).instL ls₂
      have hgp2'' : Metalean.Checker.Value.GenericProjOK L.E η₁ (Head.here.map L.pre.sigs)
          sSort₁ c₁ hi₁ (fun q => (ls_p₁ q){ls₁}) (v₂{ls₂}) fieldIdx₁ := hlsEq ▸ hgp2'
      have hvEq : v₁{ls₁} = v₂{ls₂} := hgp1'.level_unique L.hE hgp2''
      have hpsCongr : ∀ p, L.E[Γ] ⊢ ((ps_raw₁ p){ls₁}).subst sub₁ ≡ ((ps_raw₂ p){ls₂}).subst sub₂ :
          (L.E.get η₁).block.paramType (fun q => (ls_p₁ q){ls₁})
            (fun q => ((ps_raw₁ q){ls₁}).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps1 p)
      have hcongr := hgp1'.congr L.hE hpsCongr hsEq
      have hrhs : Metalean.Checker.Value.canonicalProjTerm L.E η₁ (Head.here.map L.pre.sigs)
          sSort₁ c₁ hi₁ (fun q => (ls_p₁ q){ls₁}) (v₁{ls₁})
          (fun p => ((ps_raw₂ p){ls₂}).subst sub₂) fieldIdx₁ ((s₂{ls₂}).subst sub₂) =
          Metalean.Checker.Value.canonicalProjTerm L.E η₁ (Head.here.map L.pre.sigs)
          sSort₁ c₁ hi₁ (fun q => (ls_p₂ q){ls₂}) (v₂{ls₂})
          (fun p => ((ps_raw₂ p){ls₂}).subst sub₂) fieldIdx₁ ((s₂{ls₂}).subst sub₂) := by
        rw [hlsEq, hvEq]
      rw [hrhs] at hcongr
      exact Defeq.retype L.hE hΓ hcongr h1
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

private theorem hfree_of_sound {L : LogicalWorld} : ∀ {n' k₁ k₂ : Nat} {γ : Nat → Option (Expr L.ζ L.ps.length n')}
    {φ₁ : Std.U32 → Option (Var k₁)} {φ₂ : Std.U32 → Option (Var k₂)}
    {sub₁ : Subst L.ζ L.ps.length k₁ n'} {sub₂ : Subst L.ζ L.ps.length k₂ n'}
    {Γ' : Metalean.Ctx L.ζ L.ps.length 0 n'},
    FreeMapSound γ φ₁ sub₁ → FreeMapSound γ φ₂ sub₂ →
    ∀ fv v₁ v₂, φ₁ fv = some v₁ → φ₂ fv = some v₂ →
      sub₁ v₁ = sub₂ v₂ ∨ ∃ Tv, L.E[Γ'] ⊢ sub₁ v₁ ≡ sub₂ v₂ : Tv := by
  intro n' k₁ k₂ γ φ₁ φ₂ sub₁ sub₂ Γ' hfm₁ hfm₂ fv v₁ v₂ h1 h2
  have hx₁ := hfm₁ fv v₁ h1
  have hx₂ := hfm₂ fv v₂ h2
  rw [hx₁] at hx₂
  exact .inl (Option.some.inj hx₂)

private def uniqueVal {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
     (v : CVal) (e₁ : Expr L.ζ L.ps.length n) (_ : RepC W L Γ ρ v e₁) : Prop :=
  ∀ {e₂ T₁ T₂ : Expr L.ζ L.ps.length n},
    RepC W L Γ ρ v e₂ → (L.E[Γ] ⊢ e₁ : T₁) → (L.E[Γ] ⊢ e₂ : T₂) → L.E[Γ] ⊢ e₁ ≡ e₂ : T₁

private theorem uniqueLamType {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok) :
    ∀ {dom body σ ps₁ hnd₁ k₁ m₁'} {Ξ₁' : Leap.EndStatement.LocalContext L.ζ ps₁.length (k₁ + 1) m₁'}
    {φ₁ : Std.U32 → Option (Var k₁)} {ls₁ sub₁ D₁ b₁ B₁} (vals₁ : Fin k₁ → CVal)
    (hdom1 : RepC W L Γ ρ dom D₁) (hs₁ : SubstDenotesC ps₁ L.ps σ.subst ls₁)
    (hET₁ : Metalean.Checker.Value.EnvTyped L.E Γ sub₁)
    (hfm₁ : FreeMapSound ρ.loc φ₁ sub₁)
    (hcb₁ : ∀ j v, σ.cell j = some v → j < k₁)
    (hcell₁ : ∀ i (hi : i < k₁), ¬ Avoids W body (i + 1) → σ.cell i = some (vals₁ ⟨i, hi⟩))
    (hrep₁ : ∀ i (hi : i < k₁), ¬ Avoids W body (i + 1) →
      RepC W L Γ ρ (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩))
    (hb₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ Ξ₁'
      (Leap.EndStatement.liftFree φ₁) body b₁)
    (hbpt₁ : ExprProjTeleOK L.E L.B L.nodes body b₁)
    (hb1Ty : L.E[Γ.snoc D₁] ⊢ (b₁{ls₁}).subst sub₁.lift : B₁),
    uniqueVal dom D₁ hdom1 →
    (∀ i (hi : i < k₁) (hsupp : ¬ Avoids W body (i + 1)),
      uniqueVal (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩) (hrep₁ i hi hsupp)) →
    uniqueVal (.lamType dom σ body) (.forallE D₁ B₁)
      (.lamType vals₁ hdom1 hs₁ hET₁ hfm₁ hcb₁ hcell₁ hrep₁ hb₁ hbpt₁ hb1Ty) := by
  intro dom body σ ps₁ hnd₁ k₁ m₁' Ξ₁' φ₁ ls₁ sub₁ D₁ b₁ B₁ vals₁ _ hs₁ hET₁ hfm₁ _ hcell₁ _ hb₁ _ hb1Ty
    ihDom ihVals e₂ T₁ T₂ hr2 h1 h2
  cases hr2 with
  | @lamType _ _ _ ps₂ hnd₂ k₂ m₂' Ξ₂' φ₂ ls₂ sub₂ D₂ b₂ B₂ vals₂ hdom2 hs₂ hET₂ hfm₂ _ hcell₂ hrep₂ hb₂ _ hb2Ty =>
    have ⟨⟨uD₁, hD₁Sort⟩, ⟨uB₁, hB₁Sort⟩⟩ := Defeq.forallE_inv h1
    have ⟨⟨uD₂, hD₂Sort⟩, ⟨uB₂, _⟩⟩ := Defeq.forallE_inv h2
    have hDEq := ihDom hdom2 hD₁Sort hD₂Sort
    have hΓd1 : L.E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨_, hD₁Sort⟩
    have hb2Ty1 : L.E[Γ.snoc D₁] ⊢ (b₂{ls₂}).subst sub₂.lift : B₂ :=
      Defeq.snocConv hDEq.symm hb2Ty
    have hsubBody : ∀ i (hi1 : i < k₁ + 1) (hi2 : i < k₂ + 1), ¬ Avoids W body i →
        ∃ Tv, L.E[Γ.snoc D₁] ⊢
          sub₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩ ≡ sub₂.lift ⟨k₂ + 1 - 1 - i, by omega⟩ : Tv := by
      intro i hi1 hi2 hnav
      cases i with
      | zero =>
        refine ⟨D₁.wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp)
        have hv2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp)
        rw [hv1, hv2, Subst.lift_last, Subst.lift_last]
        simpa using hΓd1.var (Fin.last n)
      | succ i' =>
        have hval : vals₁ ⟨i', by omega⟩ = vals₂ ⟨i', by omega⟩ :=
          Option.some.inj ((hcell₁ i' (by omega) hnav).symm.trans (hcell₂ i' (by omega) hnav))
        obtain ⟨T1v, ht1v⟩ := hET₁ ⟨k₁ - 1 - i', by omega⟩
        obtain ⟨T2v, ht2v⟩ := hET₂ ⟨k₂ - 1 - i', by omega⟩
        have hEq := ihVals i' (by omega) hnav (hval ▸ hrep₂ i' (by omega) hnav) ht1v ht2v
        refine ⟨T1v.wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₁ + 1)) =
            Fin.castSucc ⟨k₁ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        have hv2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
            Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        rw [hv1, hv2, Subst.lift_castSucc, Subst.lift_castSucc]
        exact hEq.wk _
    have hbEq := exprDenotes_cross_unique_defeq hL hs₁ hs₂ hb₁ hb₂ hΓd1
      (hfree_of_sound hfm₁.lift hfm₂.lift) hsubBody hb1Ty hb2Ty1
    have hBTEq : L.E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ typ := Defeq.uniqTy L.hE hΓd1 hbEq.right hb2Ty1
    obtain ⟨_, hBEq⟩ := hBTEq.sort_uniq L.hE hΓd1
    have hBEq' := Defeq.retype L.hE hΓd1 hBEq hB₁Sort
    have hpiEq : L.E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ : .sort (uD₁.imax uB₁) :=
      Defeq.forallEDF hDEq hBEq' (Defeq.snocConv hDEq hBEq')
    exact Defeq.retype L.hE hΓ hpiEq h1

private theorem uniqueLam {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok) :
    ∀ {dom body σ ps₁ hnd₁ k₁ m₁} {Ξ₁ : Leap.EndStatement.LocalContext L.ζ ps₁.length k₁ m₁}
    {φ₁ : Std.U32 → Option (Var k₁)} {ls₁ sub₁ d₁ b₁}
    (vals₁ : Fin k₁ → CVal)
    (hs₁ : SubstDenotesC ps₁ L.ps σ.subst ls₁)
    (hET₁ : Metalean.Checker.Value.EnvTyped L.E Γ sub₁)
    (hfm₁ : FreeMapSound ρ.loc φ₁ sub₁)
    (hcb₁ : ∀ j v, σ.cell j = some v → j < k₁)
    (hcell₁ : ∀ i (hi : i < k₁), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) → σ.cell i = some (vals₁ ⟨i, hi⟩))
    (hrep₁ : ∀ i (hi : i < k₁), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
      RepC W L Γ ρ (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩))
    (hd₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ Ξ₁ φ₁ dom d₁)
    (hdpt₁ : ExprProjTeleOK L.E L.B L.nodes dom d₁)
    (hb₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ (Ξ₁.snocVar d₁)
      (Leap.EndStatement.liftFree φ₁) body b₁)
    (hbpt₁ : ExprProjTeleOK L.E L.B L.nodes body b₁),
    (∀ i (hi : i < k₁) (hsupp : ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)),
      uniqueVal (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩) (hrep₁ i hi hsupp)) →
    uniqueVal (.lam dom σ body) (.lam ((d₁{ls₁}).subst sub₁) ((b₁{ls₁}).subst sub₁.lift))
      (.lam vals₁ hs₁ hET₁ hfm₁ hcb₁ hcell₁ hrep₁ hd₁ hdpt₁ hb₁ hbpt₁) := by
  intro dom body σ ps₁ hnd₁ k₁ m₁ Ξ₁ φ₁ ls₁ sub₁ d₁ b₁ vals₁ hs₁ hET₁ hfm₁ _ hcell₁ _ hd₁ _ hb₁ _ ihVals
    e₂ T₁ T₂ hr2 h1 h2
  cases hr2 with
  | @lam _ _ _ ps₂ hnd₂ k₂ m₂ Ξ₂ φ₂ ls₂ sub₂ d₂ b₂ vals₂ hs₂ hET₂ hfm₂ _ hcell₂ hrep₂ hd₂ _ hb₂ _ =>
    obtain ⟨B₁, hb1T, hT1⟩ := Defeq.lam_inv h1 hΓ
    obtain ⟨B₂, hb2T, hT2⟩ := Defeq.lam_inv h2 hΓ
    have ⟨_, hPi1⟩ := hT1.right
    have ⟨⟨uD₁, hd1Sort⟩, ⟨uB₁, hB₁Sort⟩⟩ := Defeq.forallE_inv hPi1
    have ⟨_, hPi2⟩ := hT2.right
    have ⟨⟨uD₂, hd2Sort⟩, ⟨uB₂, _⟩⟩ := Defeq.forallE_inv hPi2
    have hsubDom : ∀ i (hi1 : i < k₁) (hi2 : i < k₂), ¬ Avoids W dom i →
        ∃ Tv, L.E[Γ] ⊢ sub₁ ⟨k₁ - 1 - i, by omega⟩ ≡ sub₂ ⟨k₂ - 1 - i, by omega⟩ : Tv := by
      intro i hi1 hi2 hnav
      have hval : vals₁ ⟨i, hi1⟩ = vals₂ ⟨i, hi2⟩ :=
        Option.some.inj ((hcell₁ i hi1 (Or.inl hnav)).symm.trans (hcell₂ i hi2 (Or.inl hnav)))
      obtain ⟨T1v, ht1v⟩ := hET₁ ⟨k₁ - 1 - i, by omega⟩
      obtain ⟨T2v, ht2v⟩ := hET₂ ⟨k₂ - 1 - i, by omega⟩
      exact ⟨T1v, ihVals i hi1 (Or.inl hnav) (hval ▸ hrep₂ i hi2 (Or.inl hnav)) ht1v ht2v⟩
    have hdEq := exprDenotes_cross_unique_defeq hL hs₁ hs₂ hd₁ hd₂ hΓ
      (hfree_of_sound hfm₁ hfm₂) hsubDom hd1Sort hd2Sort
    have hΓd1 : L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨_, hd1Sort⟩
    have hb2T1 : L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢ (b₂{ls₂}).subst sub₂.lift : B₂ :=
      Defeq.snocConv hdEq.symm hb2T
    have hsubBody : ∀ i (hi1 : i < k₁ + 1) (hi2 : i < k₂ + 1), ¬ Avoids W body i →
        ∃ Tv, L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢
          sub₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩ ≡ sub₂.lift ⟨k₂ + 1 - 1 - i, by omega⟩ : Tv := by
      intro i hi1 hi2 hnav
      cases i with
      | zero =>
        refine ⟨((d₁{ls₁}).subst sub₁).wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp)
        have hv2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp)
        rw [hv1, hv2, Subst.lift_last, Subst.lift_last]
        simpa using hΓd1.var (Fin.last n)
      | succ i' =>
        have hval : vals₁ ⟨i', by omega⟩ = vals₂ ⟨i', by omega⟩ :=
          Option.some.inj ((hcell₁ i' (by omega) (Or.inr hnav)).symm.trans (hcell₂ i' (by omega) (Or.inr hnav)))
        obtain ⟨T1v, ht1v⟩ := hET₁ ⟨k₁ - 1 - i', by omega⟩
        obtain ⟨T2v, ht2v⟩ := hET₂ ⟨k₂ - 1 - i', by omega⟩
        have hEq := ihVals i' (by omega) (Or.inr hnav) (hval ▸ hrep₂ i' (by omega) (Or.inr hnav)) ht1v ht2v
        refine ⟨T1v.wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₁ + 1)) =
            Fin.castSucc ⟨k₁ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        have hv2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
            Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        rw [hv1, hv2, Subst.lift_castSucc, Subst.lift_castSucc]
        exact hEq.wk _
    have hbEq := exprDenotes_cross_unique_defeq hL hs₁ hs₂ hb₁ hb₂ hΓd1
      (hfree_of_sound hfm₁.lift hfm₂.lift) hsubBody hb1T hb2T1
    have hlamEq : L.E[Γ] ⊢ .lam ((d₁{ls₁}).subst sub₁) ((b₁{ls₁}).subst sub₁.lift) ≡
        .lam ((d₂{ls₂}).subst sub₂) ((b₂{ls₂}).subst sub₂.lift) :
        .forallE ((d₁{ls₁}).subst sub₁) B₁ :=
      Defeq.lamDF hdEq hB₁Sort (Defeq.snocConv hdEq hB₁Sort) hbEq (Defeq.snocConv hdEq hbEq)
    exact hT1.symm.conv hlamEq

private theorem uniquePi {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok) :
    ∀ {dom body σ ps₁ hnd₁ k₁ m₁} {Ξ₁ : Leap.EndStatement.LocalContext L.ζ ps₁.length k₁ m₁}
    {φ₁ : Std.U32 → Option (Var k₁)} {ls₁ sub₁ d₁ b₁}
    (vals₁ : Fin k₁ → CVal)
    (hs₁ : SubstDenotesC ps₁ L.ps σ.subst ls₁)
    (hET₁ : Metalean.Checker.Value.EnvTyped L.E Γ sub₁)
    (hfm₁ : FreeMapSound ρ.loc φ₁ sub₁)
    (hcb₁ : ∀ j v, σ.cell j = some v → j < k₁)
    (hcell₁ : ∀ i (hi : i < k₁), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) → σ.cell i = some (vals₁ ⟨i, hi⟩))
    (hrep₁ : ∀ i (hi : i < k₁), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
      RepC W L Γ ρ (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩))
    (hd₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ Ξ₁ φ₁ dom d₁)
    (hdpt₁ : ExprProjTeleOK L.E L.B L.nodes dom d₁)
    (hb₁ : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₁ hnd₁ (Ξ₁.snocVar d₁)
      (Leap.EndStatement.liftFree φ₁) body b₁)
    (hbpt₁ : ExprProjTeleOK L.E L.B L.nodes body b₁),
    (∀ i (hi : i < k₁) (hsupp : ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)),
      uniqueVal (vals₁ ⟨i, hi⟩) (sub₁ ⟨k₁ - 1 - i, by omega⟩) (hrep₁ i hi hsupp)) →
    uniqueVal (.pi dom σ body) (.forallE ((d₁{ls₁}).subst sub₁) ((b₁{ls₁}).subst sub₁.lift))
      (.pi vals₁ hs₁ hET₁ hfm₁ hcb₁ hcell₁ hrep₁ hd₁ hdpt₁ hb₁ hbpt₁) := by
  intro dom body σ ps₁ hnd₁ k₁ m₁ Ξ₁ φ₁ ls₁ sub₁ d₁ b₁ vals₁ hs₁ hET₁ hfm₁ _ hcell₁ _ hd₁ _ hb₁ _ ihVals
    e₂ T₁ T₂ hr2 h1 h2
  cases hr2 with
  | @pi _ _ _ ps₂ hnd₂ k₂ m₂ Ξ₂ φ₂ ls₂ sub₂ d₂ b₂ vals₂ hs₂ hET₂ hfm₂ _ hcell₂ hrep₂ hd₂ _ hb₂ _ =>
    have ⟨⟨uD₁, hd1Sort⟩, ⟨uB₁, hb1Sort⟩⟩ := Defeq.forallE_inv h1
    have ⟨⟨uD₂, hd2Sort⟩, ⟨uB₂, hb2Sort⟩⟩ := Defeq.forallE_inv h2
    have hsubDom : ∀ i (hi1 : i < k₁) (hi2 : i < k₂), ¬ Avoids W dom i →
        ∃ Tv, L.E[Γ] ⊢ sub₁ ⟨k₁ - 1 - i, by omega⟩ ≡ sub₂ ⟨k₂ - 1 - i, by omega⟩ : Tv := by
      intro i hi1 hi2 hnav
      have hval : vals₁ ⟨i, hi1⟩ = vals₂ ⟨i, hi2⟩ :=
        Option.some.inj ((hcell₁ i hi1 (Or.inl hnav)).symm.trans (hcell₂ i hi2 (Or.inl hnav)))
      obtain ⟨T1v, ht1v⟩ := hET₁ ⟨k₁ - 1 - i, by omega⟩
      obtain ⟨T2v, ht2v⟩ := hET₂ ⟨k₂ - 1 - i, by omega⟩
      exact ⟨T1v, ihVals i hi1 (Or.inl hnav) (hval ▸ hrep₂ i hi2 (Or.inl hnav)) ht1v ht2v⟩
    have hdEq := exprDenotes_cross_unique_defeq hL hs₁ hs₂ hd₁ hd₂ hΓ
      (hfree_of_sound hfm₁ hfm₂) hsubDom hd1Sort hd2Sort
    have hΓd1 : L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢ ok := hΓ.snoc ⟨_, hd1Sort⟩
    have hb2Sort1 : L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢ (b₂{ls₂}).subst sub₂.lift : .sort uB₂ :=
      Defeq.snocConv hdEq.symm hb2Sort
    have hsubBody : ∀ i (hi1 : i < k₁ + 1) (hi2 : i < k₂ + 1), ¬ Avoids W body i →
        ∃ Tv, L.E[Γ.snoc ((d₁{ls₁}).subst sub₁)] ⊢
          sub₁.lift ⟨k₁ + 1 - 1 - i, by omega⟩ ≡ sub₂.lift ⟨k₂ + 1 - 1 - i, by omega⟩ : Tv := by
      intro i hi1 hi2 hnav
      cases i with
      | zero =>
        refine ⟨((d₁{ls₁}).subst sub₁).wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ := Fin.ext (by simp)
        have hv2 : (⟨k₂ + 1 - 1 - 0, by omega⟩ : Var (k₂ + 1)) = Fin.last k₂ := Fin.ext (by simp)
        rw [hv1, hv2, Subst.lift_last, Subst.lift_last]
        simpa using hΓd1.var (Fin.last n)
      | succ i' =>
        have hval : vals₁ ⟨i', by omega⟩ = vals₂ ⟨i', by omega⟩ :=
          Option.some.inj ((hcell₁ i' (by omega) (Or.inr hnav)).symm.trans (hcell₂ i' (by omega) (Or.inr hnav)))
        obtain ⟨T1v, ht1v⟩ := hET₁ ⟨k₁ - 1 - i', by omega⟩
        obtain ⟨T2v, ht2v⟩ := hET₂ ⟨k₂ - 1 - i', by omega⟩
        have hEq := ihVals i' (by omega) (Or.inr hnav) (hval ▸ hrep₂ i' (by omega) (Or.inr hnav)) ht1v ht2v
        refine ⟨T1v.wk, ?_⟩
        have hv1 : (⟨k₁ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₁ + 1)) =
            Fin.castSucc ⟨k₁ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        have hv2 : (⟨k₂ + 1 - 1 - (i' + 1), by omega⟩ : Var (k₂ + 1)) =
            Fin.castSucc ⟨k₂ - 1 - i', by omega⟩ := Fin.ext (by simp; omega)
        rw [hv1, hv2, Subst.lift_castSucc, Subst.lift_castSucc]
        exact hEq.wk _
    have hbEq := exprDenotes_cross_unique_defeq hL hs₁ hs₂ hb₁ hb₂ hΓd1
      (hfree_of_sound hfm₁.lift hfm₂.lift) hsubBody hb1Sort hb2Sort1
    have hpiEq : L.E[Γ] ⊢ .forallE ((d₁{ls₁}).subst sub₁) ((b₁{ls₁}).subst sub₁.lift) ≡
        .forallE ((d₂{ls₂}).subst sub₂) ((b₂{ls₂}).subst sub₂.lift) : .sort (uD₁.imax uB₁) :=
      Defeq.forallEDF hdEq hbEq (Defeq.snocConv hdEq hbEq)
    exact Defeq.retype L.hE hΓ hpiEq h1

/-- Mutual uniqueness of `CHeadRep` and `RepC` up to `Defeq` on well-typed terms in `L.E[Γ]`. -/
theorem cHeadRep_and_repC_unique_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok) :
    (∀ {h : CHead} {h₁' h₂' T₁ T₂ : Expr L.ζ L.ps.length n},
      CHeadRep W L Γ ρ h h₁' → CHeadRep W L Γ ρ h h₂' →
      (L.E[Γ] ⊢ h₁' : T₁) → (L.E[Γ] ⊢ h₂' : T₂) → L.E[Γ] ⊢ h₁' ≡ h₂' : T₁) ∧
    (∀ {v : CVal} {e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n},
      RepC W L Γ ρ v e₁ → RepC W L Γ ρ v e₂ →
      (L.E[Γ] ⊢ e₁ : T₁) → (L.E[Γ] ⊢ e₂ : T₂) → L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) := by
  let P_h (h : CHead) (h₁' : Expr L.ζ L.ps.length n) (_ : CHeadRep W L Γ ρ h h₁') : Prop :=
    ∀ {h₂' T₁ T₂ : Expr L.ζ L.ps.length n},
      CHeadRep W L Γ ρ h h₂' → (L.E[Γ] ⊢ h₁' : T₁) → (L.E[Γ] ⊢ h₂' : T₂) → L.E[Γ] ⊢ h₁' ≡ h₂' : T₁
  let P_v := @uniqueVal W L n Γ ρ
  have c_rigid : ∀ {lvl ty x} (hβ : ρ.rigid lvl = some x) (hrep : RepC W L Γ ρ ty (Γ.get x)),
      P_v ty (Γ.get x) hrep → P_h (.rigid lvl ty) (.var x) (.rigid hβ hrep) := by
    intro lvl ty x hβ _ _ h₂' T₁ T₂ hr2 h1 _
    cases hr2 with
    | rigid hβ2 _ => rw [hβ] at hβ2; cases hβ2; exact h1
  have c_loc : ∀ {lid idx ty val e₀ T₀} (hγ : ρ.loc idx = some e₀) (hrep : RepC W L Γ ρ ty T₀)
      (heT : L.E[Γ] ⊢ e₀ : T₀),
      P_v ty T₀ hrep → P_h (.loc lid idx ty val) e₀ (.loc hγ hrep heT) := by
    intro lid idx ty val e₀ T₀ hγ _ _ _ h₂' T₁ T₂ hr2 h1 _
    cases hr2 with
    | loc hγ2 _ _ => rw [hγ] at hγ2; cases hγ2; exact h1
  have c_const : ∀ {cname us cls occ rc ls t}
      (hres : L.B.resolve cname = some occ) (hco : L.B.coord occ = some rc)
      (hls : List.Forall₂ (LvlDenotes L.ps) us ls) (hden : denoteCoord L.E L.B rc ls = some t),
      P_h (.const cname us cls) t.wkClosed (.const hres hco hls hden) := by
    intro cname us cls occ rc ls t hres hco hls hden h₂' T₁ T₂ hr2 h1 _
    cases hr2 with
    | @const _ _ _ occ2 rc2 ls2 t2 hres2 hco2 hls2 hden2 =>
      rw [hres] at hres2; cases hres2
      rw [hco] at hco2; cases hco2
      have hlsEq : ls = ls2 := by
        have hlen1 := List.Forall₂.length_eq hls
        have hlen2 := List.Forall₂.length_eq hls2
        apply List.ext_getElem (hlen1.symm.trans hlen2)
        intro i hi1 hi2
        have h1i := (List.forall₂_iff_get.mp hls).2 i (by omega) hi1
        have h2i := (List.forall₂_iff_get.mp hls2).2 i (by omega) hi2
        exact LvlDenotes.unique L.hnodup h1i h2i
      rw [← hlsEq, hden] at hden2; cases hden2
      exact h1
  have c_proj : ∀ {ι : IndSig} {η : Head L.ζ (.inductive ι)}
      {owner field recv recv₁' occ sSort c hi ls₁ v₁ ps₁ fieldIdx dec}
      (hres : L.B.resolve owner = some occ) (hco : L.B.coord occ = some (.ind η sSort))
      (hdec : L.B.indDecor η = some dec) (hc : ∀ c' : Fin (ι.nctors sSort), c' = c)
      (hlt : field < ι.allCtorArity (.inl sSort) c)
      (hfi : fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩))
      (hrecv₁ : RepC W L Γ ρ recv recv₁')
      (hrecv₁Ty : L.E[Γ] ⊢ recv₁' : .ind η sSort ls₁ ps₁ hi.elim)
      (hSO : StageOwnerOK .all η)
      (hgp₁ : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls₁ v₁ fieldIdx)
      (hpt₁ : PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi ls₁ dec field),
      P_v recv recv₁' hrecv₁ →
      P_h (.proj owner field recv)
        (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi ls₁ v₁ ps₁ fieldIdx recv₁')
        (.proj hres hco hdec hc hlt hfi hrecv₁ hrecv₁Ty hSO hgp₁ hpt₁) := by
    intro ι η owner field recv recv₁' occ sSort c hi ls₁ v₁ ps₁ fieldIdx dec
      hres hco hdec hc hlt hfi _ hrecv₁Ty _ hgp₁ _ ihRecv h₂' T₁ T₂ hr2 h1 h2
    cases hr2 with
    | @proj ι₂ η₂ _ _ _ recv₂' occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ dec₂
        hres₂ hco₂ hdec₂ _ _ hfi₂ hrecv₂ hrecv₂Ty _ hgp₂ _ =>
      rw [hres] at hres₂; cases hres₂
      rw [hco] at hco₂; cases hco₂
      rw [hdec] at hdec₂; cases hdec₂
      obtain rfl : c = c₂ := (hc c₂).symm
      subst hfi; subst hfi₂
      obtain ⟨hps1, _⟩ := canonicalProjTerm_typing_inv L.hE h1
      have hsEq := ihRecv hrecv₂ hrecv₁Ty hrecv₂Ty
      have hindTEq := Defeq.uniqTy L.hE hΓ hsEq.right hrecv₂Ty
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η sSort ls₁ ps₁ hi.elim :
          .sort (L.E.get η).block.level{ls₁} :=
        Defeq.indDF hps1 (fun i => hi.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      have hgp2' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₁ v₂ _ := hlsEq ▸ hgp₂
      have hvEq : v₁ = v₂ := hgp₁.level_unique L.hE hgp2'
      have hpsCongr : ∀ p, L.E[Γ] ⊢ ps₁ p ≡ ps₂ p :
          (L.E.get η).block.paramType ls₁ ps₁ p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps1 p)
      have hcongr := hgp₁.congr L.hE hpsCongr hsEq
      have hrhs : Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₁ v₁ ps₂ (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩)) recv₂' =
          Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₂ v₂ ps₂ (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩)) recv₂' := by
        rw [hlsEq, hvEq]
      rw [hrhs] at hcongr
      exact Defeq.retype L.hE hΓ hcongr h1
  have c_stuck : ∀ {fn e} (hr : RepC W L Γ ρ fn e), P_v fn e hr →
      P_h (.stuck fn) e (.stuck hr) := by
    intro fn e _ ih h₂' T₁ T₂ hr2 h1 h2
    cases hr2 with
    | stuck hr2' => exact ih hr2' h1 h2
  have c_letVal : ∀ {v ty e T} (hrv : RepC W L Γ ρ v e) (hrt : RepC W L Γ ρ ty T)
      (heT : L.E[Γ] ⊢ e : T), P_v v e hrv → P_v ty T hrt →
      P_h (.letVal v ty) e (.letVal hrv hrt heT) := by
    intro v ty e T _ _ _ ihv _ h₂' T₁ T₂ hr2 h1 h2
    cases hr2 with
    | letVal hrv2 _ _ => exact ihv hrv2 h1 h2
  have c_sort : ∀ {u lv} (hlv : LvlDenotes L.ps u lv), P_v (.sort u) (.sort lv) (.sort hlv) := by
    intro u lv hlv e₂ T₁ T₂ hr2 h1 _
    cases hr2 with
    | sort hlv2 =>
      have hEq := LvlDenotes.unique L.hnodup hlv hlv2
      subst hEq; exact h1
  have c_nat : ∀ {k t} (hlit : litN L.E L.B k = some t), P_v (.nat k) t.wkClosed (.nat hlit) := by
    intro k t hlit e₂ T₁ T₂ hr2 h1 _
    cases hr2 with
    | nat hlit2 => rw [hlit] at hlit2; cases hlit2; exact h1
  have c_str : ∀ {e s t} (hnd : W.node e = some (.Str s)) (hlit : litS L.E L.B s = some t),
      P_v (.str e) t.wkClosed (.str hnd hlit) := by
    intro e s t hnd hlit e₂ T₁ T₂ hr2 h1 _
    cases hr2 with
    | str hnd2 hlit2 =>
      rw [hnd] at hnd2; cases hnd2
      rw [hlit] at hlit2; cases hlit2; exact h1
  have c_byteArray : ∀ {bs t} (hlit : litB L.E L.B bs = some t),
      P_v (.byteArray bs) t.wkClosed (.byteArray hlit) := by
    intro bs t hlit e₂ T₁ T₂ hr2 h1 _
    cases hr2 with
    | byteArray hlit2 =>
      rw [hlit] at hlit2; cases hlit2; exact h1
  have c_neutral : ∀ {h args h₁' args₁'} (hh1 : CHeadRep W L Γ ρ h h₁')
      (hlen₁ : args.length = args₁'.length)
      (hargs1 : ∀ (i : Nat) (hi : i < args.length), RepC W L Γ ρ (args[i]'hi) (args₁'[i]'(hlen₁ ▸ hi))),
      P_h h h₁' hh1 →
      (∀ (i : Nat) (hi : i < args.length), P_v (args[i]'hi) (args₁'[i]'(hlen₁ ▸ hi)) (hargs1 i hi)) →
      P_v (.neutral h args) (applyArgs h₁' args₁') (.neutral hh1 hlen₁ hargs1) := by
    intro h args h₁' args₁' _ hlen₁ _ ihH ihArgs e₂ T₁ T₂ hr2 h1 h2
    cases hr2 with
    | @neutral _ _ h₂' args₂' hh2 hlen₂ hargs2 =>
      have hlenEq : args₁'.length = args₂'.length := hlen₁.symm.trans hlen₂
      have hstep : ∀ (xs₁ xs₂ : List (Expr L.ζ L.ps.length n)),
          xs₁.length = xs₂.length →
          (∀ (i : Nat) (hi1 : i < xs₁.length) (hi2 : i < xs₂.length) (Ta Tb : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ xs₁[i]'hi1 : Ta) → (L.E[Γ] ⊢ xs₂[i]'hi2 : Tb) →
            L.E[Γ] ⊢ xs₁[i]'hi1 ≡ xs₂[i]'hi2 : Ta) →
          ∀ {f₁ f₂ U₁ U₂ : Expr L.ζ L.ps.length n},
            (∀ Tf1 Tf2, (L.E[Γ] ⊢ f₁ : Tf1) → (L.E[Γ] ⊢ f₂ : Tf2) → L.E[Γ] ⊢ f₁ ≡ f₂ : Tf1) →
            (L.E[Γ] ⊢ applyArgs f₁ xs₁ : U₁) → (L.E[Γ] ⊢ applyArgs f₂ xs₂ : U₂) →
            L.E[Γ] ⊢ applyArgs f₁ xs₁ ≡ applyArgs f₂ xs₂ : U₁ := by
        intro xs₁
        induction xs₁ with
        | nil =>
          intro xs₂ hlen _ f₁ f₂ U₁ U₂ hf h1' h2'
          cases xs₂ with
          | nil => exact hf U₁ U₂ h1' h2'
          | cons _ _ => simp at hlen
        | cons a₁ rest₁ ih =>
          intro xs₂ hlen harg f₁ f₂ U₁ U₂ hf h1' h2'
          cases xs₂ with
          | nil => simp at hlen
          | cons a₂ rest₂ =>
            refine ih rest₂ (by simpa using hlen)
              (fun i hi1 hi2 Ta Tb hta htb => harg (i + 1) (by simpa using hi1) (by simpa using hi2) Ta Tb hta htb)
              (fun Tfa1 Tfa2 hfa1 hfa2 => ?_) h1' h2'
            obtain ⟨D₁, B₁, hf1T, ha1T, _⟩ := Defeq.app_inv hfa1
            obtain ⟨D₂, B₂, hf2T, ha2T, _⟩ := Defeq.app_inv hfa2
            have hfEq := hf _ _ hf1T hf2T
            have haEq := harg 0 (by simp) (by simp) D₁ D₂ ha1T ha2T
            exact Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfEq haEq) hfa1
      exact hstep args₁' args₂' hlenEq
        (fun i hi1 hi2 Ta Tb hta htb =>
          ihArgs i (hlen₁ ▸ hi1) (hargs2 i (hlen₁ ▸ hi1)) hta htb)
        (fun Tf1 Tf2 hf1 hf2 => ihH hh2 hf1 hf2) h1 h2
  have c_lam := @uniqueLam W g K L hL n Γ ρ hΓ
  have c_pi := @uniquePi W g K L hL n Γ ρ hΓ
  have c_lamType := @uniqueLamType W g K L hL n Γ ρ hΓ
  refine ⟨fun hr1 hr2 h1 h2 => ?_, fun hr1 hr2 h1 h2 => ?_⟩
  · exact (@CHeadRep.rec W L n Γ ρ P_h P_v c_rigid c_loc c_const c_proj c_stuck c_letVal c_sort c_nat c_str c_byteArray c_neutral c_lam c_pi c_lamType _ _ hr1) hr2 h1 h2
  · exact (@RepC.rec W L n Γ ρ P_h P_v c_rigid c_loc c_const c_proj c_stuck c_letVal c_sort c_nat c_str c_byteArray c_neutral c_lam c_pi c_lamType _ _ hr1) hr2 h1 h2

theorem cHeadRep_unique_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    {h : CHead} {h₁' h₂' T₁ T₂ : Expr L.ζ L.ps.length n}
    (hr1 : CHeadRep W L Γ ρ h h₁') (hr2 : CHeadRep W L Γ ρ h h₂')
    (h1 : L.E[Γ] ⊢ h₁' : T₁) (h2 : L.E[Γ] ⊢ h₂' : T₂) :
    L.E[Γ] ⊢ h₁' ≡ h₂' : T₁ :=
  (cHeadRep_and_repC_unique_defeq hL hΓ).1 hr1 hr2 h1 h2

theorem repC_unique_defeq {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    {v : CVal} {e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n}
    (hr1 : RepC W L Γ ρ v e₁) (hr2 : RepC W L Γ ρ v e₂)
    (h1 : L.E[Γ] ⊢ e₁ : T₁) (h2 : L.E[Γ] ⊢ e₂ : T₂) :
    L.E[Γ] ⊢ e₁ ≡ e₂ : T₁ :=
  (cHeadRep_and_repC_unique_defeq hL hΓ).2 hr1 hr2 h1 h2

/-! ### 2. `ctorProjNever` and `ctorProjChecked` (`MotiveProject`) -/

theorem applyArgs_eq_apps {ζ : Sigs} {ℓ n k : Nat}
    (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) (hlen : args.length = k) :
    applyArgs h args = h.apps (fun i : Fin k => args[i.val]'(by omega)) := by
  induction args using List.reverseRecOn generalizing k with
  | nil =>
    cases hlen; simp [applyArgs, Expr.apps]
  | append_singleton init last ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hinit : init.length = k' := by simp at hlen; omega
      rw [applyArgs_append, applyArgs, Expr.apps_last]
      dsimp only [List.foldl]
      rw [ih hinit]
      congr 1
      · congr 1; funext i
        have hi : i.val < init.length := by omega
        simp [List.getElem_append_left hi]
      · simp [List.getElem_append_right (Nat.le_of_eq hinit), hinit]

/-- Shared core for `ctorProjNever` and `ctorProjChecked`: `CHeadRep.proj` already carries
`GenericProjOK`, so `HeadSpec.term_saturate_defeq` + `Defeq.ctor_inv` + `Defeq.ind_inj` +
`GenericProjOK.congr` + `GenericProjOK.iota` prove `MotiveProject` directly. -/
theorem sound_ctorProj {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {c : Std.U32} {us : List Lvl} {args : List CVal} {n : Std.U32} {i : Nat}
    {d : DeclInfo} {p f : Std.Usize} {r : CVal}
    (hdecl : W.decl c = some d)
    (hkind : d.kind = .Constructor n p f)
    (hlen : args.length = p.val + f.val)
    (hget : args[p.val + i]? = some r) :
    SoundnessMotiveP BInv W g Δ (.project (.neutral (.const c us .Constructor) args) n i r) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hmem : r ∈ args := List.mem_of_getElem? hget
    exact .ofKey (.inr (.inl (.neuSpine hmem hx)))
  · intro L hL dep m Γ ρ hΓ _ _ hsB
    have hltIdx : p.val + i < args.length := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩; exact hlt
    have hrEq : args[p.val + i]'hltIdx = r := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨_, h⟩; exact h
    have hrB : r.Below dep := by
      cases hsB with
      | neutral _ hargsB =>
        exact hargsB r (hrEq ▸ List.getElem_mem hltIdx)
    refine ⟨fun _ _ _ => hrB, fun p' hhRep hpTy => ?_⟩
    cases hhRep with
    | @proj ι η _ _ _ recv' occ_n sSort c₀ hi ls v ps_raw fieldIdx dec
        hres_n hco_n hdec hc_uniq hlt_i hfi hrecvRep hrecvTy _ hgp _ =>
      cases hrecvRep with
      | @neutral _ _ h_c' args' hcRep hlenArgs hargsRep =>
        cases hcRep with
        | @const _ _ _ occ_c rc_c ls_c t_c hres_c hco_c _ hden_c =>
          obtain ⟨rc_c', _, _, _, hco_c', _, _, _, _, _, _, hctorInfo, _, _⟩ :=
            hL.declSound c d occ_c hdecl hres_c
          rw [hco_c] at hco_c'; cases hco_c'
          obtain ⟨ι', η', sSort', c', occInd', rfl, hres_n', hco_n', hpEq, hfEq, _⟩ :=
            hctorInfo n p f hkind
          rw [hres_n] at hres_n'; cases hres_n'
          rw [hco_n] at hco_n'; cases hco_n'
          rcases hc_uniq c' with rfl
          simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff, Pure.pure,
            Option.some.injEq] at hden_c
          obtain ⟨dec', hdec', ls_c_fn, _, rfl⟩ := hden_c
          rw [hdec] at hdec'; cases hdec'
          set perm := dec.ctorPerm (.inl sSort) c'
          set H := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c' ls_c_fn perm
            (dec.srcFields (.inl sSort) c'){ls_c_fn}
          have hargsLen : args'.length = H.arity := by
            have h1 : ι.allCtorArity (.inl sSort) c' =
                (ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields := rfl
            change args'.length = ι.nparams + ((ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields)
            omega
          let xs : Fin H.arity → Expr L.ζ L.ps.length m := fun j => args'[j.val]'(by omega)
          have happsEq : applyArgs H.term.wkClosed args' = H.term.wkClosed.apps xs :=
            applyArgs_eq_apps H.term.wkClosed args' hargsLen
          have hrecvTy' : L.E[Γ] ⊢ H.term.wkClosed.apps xs : .ind η sSort ls ps_raw hi.elim := by
            simpa [happsEq] using hrecvTy
          have hbeta : L.E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs :
              .ind η sSort ls ps_raw hi.elim :=
            H.term_saturate_defeq L.hE hΓ hrecvTy'
          let ps_c : Fin ι.nparams → Expr L.ζ L.ps.length m :=
            fun q => xs ⟨q.val, by change q.val < ι.nparams + _; omega⟩
          have harity_eq : ι.allCtorArity (.inl sSort) c' =
              (ι.ctors sSort c').nfields + (ι.ctors sSort c').nrecFields := rfl
          let fds_c : Fin (ι.ctors sSort c').nfields → Expr L.ζ L.ps.length m :=
            fun f₀ => xs ⟨ι.nparams + (perm.toLean (f₀.castAdd (ι.ctors sSort c').nrecFields)).val,
              by have := (perm.toLean (f₀.castAdd (ι.ctors sSort c').nrecFields)).isLt
                 change ι.nparams + _ < ι.nparams + _; omega⟩
          let rec_c : Fin (ι.ctors sSort c').nrecFields → Expr L.ζ L.ps.length m :=
            fun r₀ => xs ⟨ι.nparams + (perm.toLean (Fin.natAdd (ι.ctors sSort c').nfields r₀)).val,
              by have := (perm.toLean (Fin.natAdd (ι.ctors sSort c').nfields r₀)).isLt
                 change ι.nparams + _ < ι.nparams + _; omega⟩
          have hbodySub : H.body.subst xs = .ctor η sSort c' ls_c_fn ps_c fds_c rec_c := rfl
          rw [hbodySub] at hbeta
          have hctorTy : L.E[Γ] ⊢ .ctor η sSort c' ls_c_fn ps_c fds_c rec_c :
              .ind η sSort ls ps_raw hi.elim := hbeta.right
          obtain ⟨ps₁, fds₁, _, hps₁Eq, _, _, hind₁Eq, htIndEq⟩ := Defeq.ctor_inv hctorTy
          have hps_c_ty : ∀ q, L.E[Γ] ⊢ ps_c q : (L.E.get η).block.paramType ls_c_fn ps_c q := fun q => by
            have hTEq := (L.hE.inductiveWF η).paramType_congr q hps₁Eq
            exact hTEq.conv (hps₁Eq q).right
          have hindTarget1 : (fun idx : Fin (ι.nindices sSort) =>
              ((L.E.get η).block.ctors sSort c').targetIndex ls_c_fn ps₁ fds₁ idx) = hi.elim :=
            funext fun idx => hi.elim idx
          have hindTarget2 : (fun idx : Fin (ι.nindices sSort) =>
              ((L.E.get η).block.ctors sSort c').targetIndex ls_c_fn ps_c fds_c idx) = hi.elim :=
            funext fun idx => hi.elim idx
          rw [hindTarget1] at htIndEq hind₁Eq
          rw [hindTarget2] at hind₁Eq
          have hindTEq : L.E[Γ] ⊢ .ind η sSort ls ps_raw hi.elim ≡
              .ind η sSort ls_c_fn ps_c hi.elim typ :=
            htIndEq.trans (.ofDefEq hind₁Eq)
          obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
          obtain ⟨_, hpTy'⟩ := hpTy
          obtain ⟨hpsRaw, _⟩ := canonicalProjTerm_typing_inv L.hE hpTy'
          have hindSortRaw : L.E[Γ] ⊢ .ind η sSort ls ps_raw hi.elim :
              .sort (L.E.get η).block.level{ls} :=
            Defeq.indDF hpsRaw (fun idx => hi.elim idx)
          have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSortRaw
          obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
          subst hlsEq
          have hpsCongr : ∀ q, L.E[Γ] ⊢ ps_raw q ≡ ps_c q :
              (L.E.get η).block.paramType ls ps_raw q := fun q => by
            obtain ⟨_, hq⟩ := hpsRawEq q
            exact Defeq.retype L.hE hΓ hq (hpsRaw q)
          have hctorTyC : L.E[Γ] ⊢ .ctor η sSort c' ls ps_c fds_c rec_c :
              .ind η sSort ls ps_c hi.elim := hindTEq.conv hctorTy
          have hrecvBeta : L.E[Γ] ⊢ applyArgs H.term.wkClosed args' ≡
              .ctor η sSort c' ls ps_c fds_c rec_c : .ind η sSort ls ps_raw hi.elim := by
            simpa [happsEq] using hbeta
          have hcongr := hgp.congr L.hE hpsCongr hrecvBeta
          have hiota := hgp.iota L.hE hΓ hps_c_ty hctorTyC
          have hfieldEq : fieldIdx.elim fds_c rec_c = args'[p.val + i]'(hlenArgs ▸ hltIdx) := by
            subst hfi
            have hnf_def : ι.allCtorNfields (.inl sSort) c' = (ι.ctors sSort c').nfields := rfl
            have hnr_def : ι.allCtorNrecFields (.inl sSort) c' = (ι.ctors sSort c').nrecFields := rfl
            simp only [splitFields]
            split
            · rename_i hlt_f
              simp only [Sum.elim_inl, fds_c, xs]
              congr 1
              have hcast : (⟨(perm.toMeta ⟨i, hlt_i⟩).val, hlt_f⟩ : Fin (ι.ctors sSort c').nfields).castAdd
                  (ι.ctors sSort c').nrecFields = perm.toMeta ⟨i, hlt_i⟩ := Fin.ext rfl
              rw [hcast, perm.left_inv]
              simp [hpEq]
            · rename_i hge_f
              simp only [Sum.elim_inr, rec_c, xs]
              congr 1
              have hnat : Fin.natAdd (ι.ctors sSort c').nfields
                  ⟨(perm.toMeta ⟨i, hlt_i⟩).val - (ι.ctors sSort c').nfields, by
                    have := (perm.toMeta ⟨i, hlt_i⟩).isLt
                    omega⟩ = perm.toMeta ⟨i, hlt_i⟩ := by
                apply Fin.ext; simp only [Fin.val_natAdd]; omega
              rw [hnat, perm.left_inv]
              simp [hpEq]
          rw [hfieldEq] at hiota
          have hrepR : RepC W L Γ ρ r (args'[p.val + i]'(hlenArgs ▸ hltIdx)) := by
            have := hargsRep (p.val + i) hltIdx
            simpa [hrEq] using this
          refine ⟨hrB, args'[p.val + i]'(hlenArgs ▸ hltIdx), hrepR, fun U hU => ?_⟩
          have hchain := hcongr.trans (Defeq.retype L.hE hΓ hiota hcongr.right)
          exact Defeq.retype L.hE hΓ hchain hU

/-! ### 3. `inferProj` (`.io` and `.full`) -/

private theorem sound_inferProj_io_core {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {gr : Grade} {σ : CEnv} {e n : Std.U32} {i : Std.U32} {s : Std.U32} {st sv τ : CVal}
    (hnd : W.node e = some (.Proj n i s))
    (ihInf : MotiveInferIOP BInv W g Δ σ s st)
    (ihEv : MotiveEvalP BInv W g Δ σ s sv)
    (ihPT : MotiveProjTypeP BInv W g Δ gr sv st n i.val τ) :
    MotiveInferIOP BInv W g Δ σ e τ := by
  have hfoot_s : ∀ x, Form.inputNames W Δ (.infer .io σ s st) x →
      Form.inputNames W Δ (.infer .io σ e τ) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.projRecv hnd hx))
  have hfoot_ev : ∀ x, Form.inputNames W Δ (.eval σ s sv) x →
      Form.inputNames W Δ (.infer .io σ e τ) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.projRecv hnd hx))
  have hfoot_pt : ∀ x, Form.inputNames W Δ (.projType gr sv st n i.val τ) x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := by
    intro x hx
    rcases hx with hx | hx | hx | rfl
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_ev (ihEv.1 x hx)
    · exact cFootprint_mono hfoot_s (ihInf.1 x hx)
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  refine ⟨fun x hx => cFootprint_bind hfoot_pt (ihPT.1 x hx), ?_⟩
  intro L hL dep m Γ ρ ps₀ hnd₀ k k_m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσRep heDen hePT hTy
  have hLnd := hL.nodesAgree e _ hnd
  cases heDen with
  | @proj ι η _ _ _ _ _ _ _ _ s' occ sSort c hi ls_p v_p ps_raw fieldIdx dec
      hndL hres hco hdec hc hlt hfi hsDen _ hSO hgp =>
    rw [hLnd] at hndL; cases hndL
    obtain ⟨hsPT, hpt⟩ := ExprProjTeleOK.proj_inv hLnd hres hco hdec hc hePT
    have hσRepS : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun j => ¬ Avoids W s j) :=
      ⟨hσRep.1, hσRep.2.1, hσRep.2.2.1, fun j hj hnav => hσRep.2.2.2 j hj (fun hav => hnav (avoids_proj_of_L hL.toWorldAgreesC hLnd hav))⟩
    obtain ⟨T₀, hT₀⟩ := hTy
    rw [Metalean.Checker.Value.canonicalProjTerm_instL,
        Metalean.Checker.Value.canonicalProjTerm_subst] at hT₀
    obtain ⟨hpsTy, hsIndTy⟩ := canonicalProjTerm_typing_inv L.hE hT₀
    have hLs : WorldAgreesP BInv W g (Form.inputNames W Δ (.infer .io σ s st)) L := hL.of_sub hfoot_s
    have hLev : WorldAgreesP BInv W g (Form.inputNames W Δ (.eval σ s sv)) L := hL.of_sub hfoot_ev
    have hLpt : WorldAgreesP BInv W g (Form.inputNames W Δ (.projType gr sv st n i.val τ)) L :=
      hL.mono hfoot_pt
    obtain ⟨hstB, st', hstRep, hs_st⟩ :=
      ihInf.2 L hLs dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub s' hΓ hρ hloc hσB hfm hσRepS hsDen hsPT ⟨_, hsIndTy⟩
    obtain ⟨hsvB, sv', hsvRep, hs_sv⟩ :=
      ihEv.2 L hLev dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub s' hΓ hρ hloc hσB hfm hσRepS hsDen hsPT ⟨_, hsIndTy⟩
    have hs_sv_ind := hs_sv _ hsIndTy
    have hs_sv_st := hs_sv _ hs_st
    have hgp' := (hfi ▸ hgp.1).instL ls
    let p' := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi (fun p => (ls_p p){ls}) (v_p{ls}) (fun p => ((ps_raw p){ls}).subst sub)
      fieldIdx sv'
    have hpRep : CHeadRep W L Γ ρ (.proj n i.val sv) p' :=
      .proj hres hco hdec hc hlt hfi hsvRep hs_sv_ind.right hSO hgp' (PropProjTelescopeOK.instLevel ls hpt)
    have hpCongr : L.E[Γ] ⊢ ((Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
        sSort c hi ls_p v_p ps_raw fieldIdx s'){ls}).subst sub ≡ p' :
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi (fun p => (ls_p p){ls}) (fun p => ((ps_raw p){ls}).subst sub) fieldIdx).inst
          ((s'{ls}).subst sub) := by
      rw [Metalean.Checker.Value.canonicalProjTerm_instL,
          Metalean.Checker.Value.canonicalProjTerm_subst]
      exact hgp'.congr L.hE hpsTy hs_sv_ind
    obtain ⟨hτB, p'', T', hp''Rep, hτRep, hp''Ty⟩ :=
      ihPT.2 L hLpt dep Γ ρ sv' st' hΓ hρ hloc hsvB hstB hsvRep hstRep hs_sv_st.right
        (fun _ => ⟨p', _, hpRep, hpCongr.right⟩)
    have hppEq : L.E[Γ] ⊢ p' ≡ p'' : _ :=
      cHeadRep_unique_defeq hLpt.toWorldAgreesC hΓ hpRep hp''Rep hpCongr.right hp''Ty
    have hTEq := Defeq.uniqTy L.hE hΓ hppEq.right hp''Ty
    have hresTy : L.E[Γ] ⊢ ((Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
        sSort c hi ls_p v_p ps_raw fieldIdx s'){ls}).subst sub : T' :=
      hTEq.conv hpCongr.left
    exact ⟨hτB, T', hτRep, hresTy⟩
  | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

theorem sound_inferProj {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {gr : Grade} {σ : CEnv} {e n i s : Std.U32} {st sv τ : CVal}
    (hnd : W.node e = some (.Proj n i s))
    (ihInf : SoundnessMotiveP BInv W g Δ (.infer gr σ s st))
    (ihEv : SoundnessMotiveP BInv W g Δ (.eval σ s sv))
    (ihPT : SoundnessMotiveP BInv W g Δ (.projType gr sv st n i.val τ)) :
    SoundnessMotiveP BInv W g Δ (.infer gr σ e τ) := by
  cases gr with
  | io =>
    exact sound_inferProj_io_core hnd ihInf ihEv ihPT
  | full =>
    refine ⟨sound_inferProj_io_core hnd ihInf.1 ihEv ihPT, ?_⟩
    intro hsafe L hL hps hLu dep m k Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hρ hloc hσB hσId hfm hσRep
    have hfoot_s : ∀ x, Form.inputNames W Δ (.infer .full σ s st) x →
        Form.inputNames W Δ (.infer .full σ e τ) x := by
      intro x hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.projRecv hnd hx))
    have hfoot_ev : ∀ x, Form.inputNames W Δ (.eval σ s sv) x →
        Form.inputNames W Δ (.infer .full σ e τ) x := by
      intro x hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.projRecv hnd hx))
    have hfoot_pt : ∀ x, Form.inputNames W Δ (.projType .full sv st n i.val τ) x →
        CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) x := by
      intro x hx
      rcases hx with hx | hx | hx | rfl
      · exact .ofKey (.inl hx)
      · exact cFootprint_mono hfoot_ev (ihEv.1 x hx)
      · exact cFootprint_mono hfoot_s (ihInf.1.1 x hx)
      · exact .ofKey (.inr (.inr (.projOwner hnd)))
    have hLs : WorldAgreesP BInv W g (Form.inputNames W Δ (.infer .full σ s st)) L := hL.of_sub hfoot_s
    have hLev : WorldAgreesP BInv W g (Form.inputNames W Δ (.eval σ s sv)) L := hL.of_sub hfoot_ev
    have hLpt : WorldAgreesP BInv W g (Form.inputNames W Δ (.projType .full sv st n i.val τ)) L :=
      hL.mono hfoot_pt
    have hLnd := hL.nodesAgree e _ hnd
    have hσRepS : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun j => ¬ Avoids W s j) :=
      ⟨hσRep.1, hσRep.2.1, hσRep.2.2.1, fun j hj hnav => hσRep.2.2.2 j hj (fun hav => hnav (avoids_proj_of_L hL.toWorldAgreesC hLnd hav))⟩
    obtain ⟨hstB, s', st', hsDen, hsPT, hstRep, hs'Ty, _⟩ :=
      ihInf.2 hsafe L hLs hps hLu dep Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hρ hloc hσB hσId hfm hσRepS
    have hs'TyL : L.E[Γ] ⊢ (s'{(Level.param : Param L.ps.length → Level L.ps.length)}).subst sub : st' := by
      simpa [Expr.instL_param] using hs'Ty
    obtain ⟨hsvB, sv', hsvRep, hs_sv⟩ :=
      ihEv.2 L hLev dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub s' hΓ hρ hloc.2 hσB hfm.1 hσRepS hsDen hsPT ⟨st', hs'TyL⟩
    have hs_sv' : L.E[Γ] ⊢ s'.subst sub ≡ sv' : st' := by
      simpa [Expr.instL_param] using hs_sv st' hs'TyL
    obtain ⟨hτB, p', T', hp'Rep, hτRep, hp'Ty⟩ :=
      ihPT.2 L hLpt dep Γ ρ sv' st' hΓ hρ hloc.2 hsvB hstB hsvRep hstRep hs_sv'.right (fun h => by cases h)
    cases hp'Rep with
    | @proj ι η _ _ _ sv'' occ sSort c hi ls₀ v₀ ps_raw fieldIdx dec
        hres hco hdec hc hlt hfi hsv''Rep hsv''Ty hSO hgp hpt =>
      have hsvEq : L.E[Γ] ⊢ sv' ≡ sv'' : st' :=
        repC_unique_defeq hLpt.toWorldAgreesC hΓ hsvRep hsv''Rep hs_sv'.right hsv''Ty
      have hindTEq : L.E[Γ] ⊢ st' ≡ .ind η sSort ls₀ ps_raw hi.elim typ :=
        Defeq.uniqTy L.hE hΓ hsvEq.right hsv''Ty
      have hs_sv''_ind : L.E[Γ] ⊢ s'.subst sub ≡ sv'' : .ind η sSort ls₀ ps_raw hi.elim :=
        hindTEq.conv (hs_sv'.trans hsvEq)
      -- Lift `ps_raw` from `Γ` into `Ξ` using `localTeleEmb Ξ`
      let emb : Ren m k := localTeleEmb Ξ
      let ps_Ξ : Fin ι.nparams → Expr L.ζ L.ps.length k := fun p => (ps_raw p).rename emb
      have hps_let : ∀ p, (ps_Ξ p).subst Ξ.letSubst = ps_raw p := fun p =>
        localTele_subst_rename_emb Ξ (ps_raw p)
      have hs_let_Γ : L.E[Γ] ⊢ s'.subst Ξ.letSubst : .ind η sSort ls₀ ps_raw hi.elim :=
        (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hSubEq hs_sv''_ind.left).right
      have hs_let_Ξ : L.E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
          .ind η sSort ls₀ (fun p => (ps_Ξ p).subst Ξ.letSubst) hi.elim := by
        have h1 := ctxEquiv_toLeft hCtxEq hs_let_Γ
        simpa [hps_let] using h1
      let e' : Expr L.ζ L.ps.length k :=
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi ls₀ v₀ ps_Ξ fieldIdx s'
      have heDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' :=
        .proj hLnd hres hco hdec hc hlt hfi hsDen hs_let_Ξ hSO ⟨hfi ▸ hgp, hpt⟩
      have hePT : ExprProjTeleOK L.E L.B L.nodes e e' :=
        .proj hLnd hres hco hdec hc hlt hfi hsPT hpt
      -- Show `p' ≡ e'.subst sub : T'` via `GenericProjOK.congr`
      obtain ⟨hps_raw_ty, _⟩ := canonicalProjTerm_typing_inv L.hE hp'Ty
      have hps_raw_sub_eq : ∀ p, L.E[Γ] ⊢ ps_raw p ≡ (ps_Ξ p).subst sub :
          (L.E.get η).block.paramType ls₀ ps_raw p := fun p => by
        have h1 := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ
          (substEquiv_symm hSubEq) (by rw [hps_let p]; exact hps_raw_ty p)
        simpa [hps_let p] using h1
      have hcongr := hgp.congr L.hE hps_raw_sub_eq hs_sv''_ind.symm
      have he'SubEq := Defeq.retype L.hE hΓ hcongr hp'Ty
      have he'Ty : L.E[Γ] ⊢ e'.subst sub : T' := by
        simpa [e', Metalean.Checker.Value.canonicalProjTerm_subst] using he'SubEq.right
      refine ⟨hτB, e', T', heDen, hePT, hτRep, he'Ty, fun e₂ he₂Den => ?_⟩
      exact exprDenotes_unique_defeq hΓ hCtxEq hSubEq heDen he₂Den he'Ty

/-! ### 4. `projFieldsDone` & All 5 `propGuard` / `projProp` Rules -/

theorem sound_projFieldsDone {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {i : Nat} {T : CVal} :
    SoundnessMotiveP BInv W g Δ (.projFields s n i i T T) := by
  refine ⟨fun c hc => .ofKey (.inr (.inr (.inr hc))), ?_⟩
  intro L _ d _ Γ ρ T' Post _ _ _ _ hTB _ _ hTRep _ hperm
  exact ⟨hTB, T', hTRep, by simpa [ProjFieldsPerm, ProjFieldsPermAux] using hperm.2⟩

/-! ### 5. Structure-η & Telescope Helper Rules -/

theorem sound_etaFieldsDone {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {m : CVal} {induct : Std.U32} {f : Nat} {acc : CVal} :
    SoundnessMotiveP BInv W g Δ (.etaFields m induct f f acc acc) := by
  refine ⟨fun c hc => .ofKey (.inr (.inr (.inr hc))), ?_⟩
  intro L _ d _ Γ ρ acc' projs _ _ _ _ haccB haccRep hlen _ _
  have hnil : projs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  exact ⟨haccB, acc', haccRep, fun _ hT => hT⟩

theorem sound_etaFieldsNext {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {m : CVal} {induct : Std.U32} {f fields : Nat} {acc p acc' r : CVal}
    (hlt : f < fields)
    (ihProj : SoundnessMotiveP BInv W g Δ (.project m induct f p))
    (ihApp : SoundnessMotiveP BInv W g Δ (.apply acc p acc'))
    (ihRest : SoundnessMotiveP BInv W g Δ (.etaFields m induct (f + 1) fields acc' r)) :
    SoundnessMotiveP BInv W g Δ (.etaFields m induct f fields acc r) := by
  have hfoot_proj : ∀ x, Form.inputNames W Δ (.project m induct f p) x →
      Form.inputNames W Δ (.etaFields m induct f fields acc r) x := by
    intro x hx
    rcases hx with hx | hx | rfl
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl rfl))
  have hfoot_app : ∀ x, Form.inputNames W Δ (.apply acc p acc') x →
      CFootprint W g (Form.inputNames W Δ (.etaFields m induct f fields acc r)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr (.inr hx)))
    · exact cFootprint_mono hfoot_proj (ihProj.1 x hx)
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.etaFields m induct (f + 1) fields acc' r) x →
      CFootprint W g (Form.inputNames W Δ (.etaFields m induct f fields acc r)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · exact cFootprint_bind hfoot_app (ihApp.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL d _ Γ ρ acc₀' projs hΓ hρ hloc hmB haccB haccRep hlen hprojs hTy
  cases projs with
  | nil => simp at hlen; omega
  | cons p₀' rest' =>
    have hLproj := hL.of_sub hfoot_proj
    have hLapp := hL.mono hfoot_app
    have hLrest := hL.mono hfoot_rest
    obtain ⟨U, hU⟩ := hTy
    have hU' : L.E[Γ] ⊢ applyArgs (.app acc₀' p₀') rest' : U := hU
    obtain ⟨⟨T0, haccpTy⟩, _⟩ := applyArgs_typed_parts hU'
    obtain ⟨D0, B0, hacc0Ty, hp₀Ty, _⟩ := Defeq.app_inv haccpTy
    have hp₀Rep : CHeadRep W L Γ ρ (.proj induct f m) p₀' := by
      have h0 := hprojs 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
    obtain ⟨hpB, p₁', hp₁Rep, hp₀Eq⟩ :=
      (ihProj.2 L hLproj d Γ ρ hΓ hρ hloc hmB).2 p₀' hp₀Rep ⟨D0, hp₀Ty⟩
    have hp₀p₁ := hp₀Eq D0 hp₀Ty
    have haccp₁ : L.E[Γ] ⊢ .app acc₀' p₀' ≡ .app acc₀' p₁' : T0 :=
      Defeq.retype L.hE hΓ (Defeq.app_typed_congr hacc0Ty hp₀p₁) haccpTy
    obtain ⟨hacc'B, acc₁', hacc₁Rep, haccpEq⟩ :=
      ihApp.2 L hLapp d Γ ρ acc₀' p₁' hΓ hρ hloc haccB hpB haccRep hp₁Rep ⟨T0, haccp₁.right⟩
    have hheadEq : L.E[Γ] ⊢ .app acc₀' p₀' ≡ acc₁' : T0 :=
      haccp₁.trans (haccpEq T0 haccp₁.right)
    have hspineHead := Defeq.applyArgs_head_congr L.hE hΓ hheadEq hU'
    have hprojsRest : ∀ j (hj : j < rest'.length),
        CHeadRep W L Γ ρ (.proj induct (f + 1 + j) m) (rest'[j]'hj) := fun j hj => by
      have := hprojs (j + 1) (by simp; omega)
      have heq : f + (j + 1) = f + 1 + j := by omega
      simpa [heq] using this
    obtain ⟨hrB, r', hrRep, hrEq⟩ :=
      ihRest.2 L hLrest d Γ ρ acc₁' rest' hΓ hρ hloc hmB hacc'B hacc₁Rep
        (by simp at hlen; omega) hprojsRest ⟨U, hspineHead.right⟩
    refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
    have hsh := Defeq.applyArgs_head_congr L.hE hΓ hheadEq hT
    exact hsh.trans (hrEq T hsh.right)

theorem sound_instManyNil {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx} {T : CVal} :
    SoundnessMotiveP BInv W g Δ (.instMany T List.nil T) := by
  refine ⟨fun c hc => .ofKey (.inr (.inl hc)), ?_⟩
  intro L _ d _ Γ ρ f' T' args' _ _ _ hTB _ hTRep hargsRep hf _
  cases hargsRep with
  | nil => exact ⟨hTB, T', hTRep, hf⟩

theorem sound_instManyCons {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T P a T' R : CVal} {args : List CVal}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P a T'))
    (ihRest : SoundnessMotiveP BInv W g Δ (.instMany T' args R)) :
    SoundnessMotiveP BInv W g Δ (.instMany T (a :: args) R) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.instMany T (a :: args) R) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P a T') x →
      CFootprint W g (Form.inputNames W Δ (.instMany T (a :: args) R)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · exact .ofKey (.inr (.inr ⟨a, List.mem_cons_self, hx⟩))
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.instMany T' args R) x →
      CFootprint W g (Form.inputNames W Δ (.instMany T (a :: args) R)) x := by
    intro x hx
    rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hvn⟩))
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL d _ Γ ρ f' T₀' args' hΓ hρ hloc hTB hargsB hTRep hargsRep hf happ
  cases hargsRep with
  | cons haRep hrestRep =>
    rename_i a' rest'
    have hLw := hL.of_sub hfoot_w
    have hLinst := hL.mono hfoot_inst
    have hLrest := hL.mono hfoot_rest
    have ⟨uT, hTSort⟩ := hf.regular
    obtain ⟨hPB, P', hPRep, hTP⟩ :=
      ihWhnf.2 L hLw d Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
    have hTP' := hTP (.sort uT) hTSort
    obtain ⟨D, B, rfl⟩ : ∃ D B, P' = .forallE D B := by
      cases P with
      | pi _ _ _ | lamType _ _ _ =>
        cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    obtain ⟨U, hU⟩ := happ
    have hU' : L.E[Γ] ⊢ applyArgs (.app f' a') rest' : U := hU
    obtain ⟨⟨Tfa, hfa⟩, _⟩ := applyArgs_typed_parts hU'
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv hfa
    have hfDB : L.E[Γ] ⊢ f' : .forallE D B := Defeq.defeqDF hTP' hf
    have hPiTEq : L.E[Γ] ⊢ .forallE D B ≡ .forallE D₁ B₁ typ := Defeq.uniqTy L.hE hΓ hfDB hf1
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiTEq
    have haD : L.E[Γ] ⊢ a' : D := hDTEq.symm.conv ha1
    have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTP'.right
    have hBInstSort : L.E[Γ] ⊢ B.subst (Subst.id.extend a') : .sort uB := by
      simpa [Expr.inst] using hBSort.substitution (SubstWF.inst hΓ haD)
    have hfaB : L.E[Γ] ⊢ .app f' a' : B.subst (Subst.id.extend a') := by
      simpa [Expr.inst] using Defeq.appDF hDSort hBSort hfDB haD (by simpa [Expr.inst] using hBInstSort)
    obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
      (ihInst.2 L hLinst d Γ ρ D B uT hΓ hρ hloc hPB (hargsB a List.mem_cons_self) hPRep hTP'.right).1
        a' haD (Or.inl haRep)
    have hBT₁' := hBT₁ uB hBInstSort
    have hfaT₁ : L.E[Γ] ⊢ .app f' a' : T₁' := Defeq.defeqDF hBT₁' hfaB
    exact ihRest.2 L hLrest d Γ ρ (.app f' a') T₁' rest' hΓ hρ hloc hT'B
      (fun x hx => hargsB x (List.mem_cons_of_mem _ hx)) hT₁Rep hrestRep hfaT₁ ⟨U, hU'⟩

/-! ### 6. Conditional `structEta` (Both `isProp = true` via `proofIrrel` and `isProp = false` via `etaStruct`) -/

open CoherentShape CodeAssignment Presheaf in
private theorem typeEq_sort_forallE_absurd {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {l : Level ℓ} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ .sort l ≡ .forallE D B typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht₁⟩, ⟨_, ht₁'⟩⟩ := hr.forallE_inv
  have hp : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') ∈
      ((rawInterpret (piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [rawInterpret_forallE _ ht₁ ht₁', RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE, rawInterpret_sort, RawFamily.sort_value] at hp
  have hle : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') :
      CoherentShape (⟨Γ, hΓ⟩ : CtxCat E ℓ)) ≤ sortAtom l := by
    simpa [principalIdeal] using hp
  cases hle with
  | collapse h => nomatch h

private theorem pi_wkClosed_apps_aux {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 (0 + k)) (ret : Expr ζ ℓ (0 + k))
    {f : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ) :
    E[Γ] ⊢ f.apps xs : ret.subst (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (fun v : Var 0 => xs ⟨v.val, by omega⟩) = Fin.elim0 := funext fun v => v.elim0
    rw [hsub, Expr.subst_closed]
    simpa [Ctx.pi, Tele.foldr, Expr.apps] using hf
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last]
    have ⟨hΔ₀, ⟨u, ht⟩⟩ : E[Δ₀] ⊢ ok ∧ E[Δ₀] ⊢ t typ := by
      cases hTele with | snoc h1 h2 => exact ⟨h1, h2⟩
    have ⟨v, hret⟩ := hRet
    have hPiRet : E[Δ₀] ⊢ .forallE t ret typ := ⟨_, .forallEDF ht hret hret⟩
    have hxs0 : E[Γ] ⊢ (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) ⊣ Δ₀ := by
      intro w
      have hw := hxs w.castSucc
      have hget : Ctx.get w.castSucc (Δ₀.snoc t) = (Ctx.get w Δ₀).wk := by
        simp [Ctx.get]; omega
      rw [hget, Expr.wk_subst] at hw
      exact hw
    have hfn := ih (Expr.forallE t ret) (fun p : Fin m => xs p.castSucc) hΔ₀ hPiRet hf hxs0
    simp only [Expr.subst_forallE] at hfn
    have hlast : E[Γ] ⊢ xs (Fin.last m) :
        t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) := by
      have hw := hxs (Fin.last (0 + m))
      rw [Ctx.get_last, Expr.wk_subst] at hw
      dsimp only at hw
      have h1 : xs ⟨(Fin.last (0 + m)).val, by omega⟩ = xs (Fin.last m) :=
        congrArg xs (Fin.ext (by simp))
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
      | last => simp only [Subst.extend_last]; congr 1; apply Fin.ext; simp
      | cast w => simp only [Subst.extend_castSucc]; congr 1
    rwa [hinst] at happ

private theorem pi_wkClosed_apps_hasType {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 k) (ret : Expr ζ ℓ k)
    {f : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ xs ⊣ Δ) :
    E[Γ] ⊢ f.apps xs : ret.subst xs := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Metalean.Ctx ζ ℓ 0 m) (ret : Expr ζ ℓ m),
      E[Δ] ⊢ ok → E[Δ] ⊢ ret typ → E[Γ] ⊢ f : (Δ.pi ret).wkClosed →
      E[Γ] ⊢ (fun v : Var m => xs ⟨v.val, by omega⟩) ⊣ Δ →
      E[Γ] ⊢ f.apps xs : ret.subst (fun v : Var m => xs ⟨v.val, by omega⟩) := by
    rintro _ rfl Δ ret hT hR hf' hxs'
    exact pi_wkClosed_apps_aux Δ ret xs hT hR hf' hxs'
  exact hgen k (Nat.zero_add k).symm Δ ret hTele hRet hf hxs

private theorem tele_append_castEnd {T : Nat → Type _} {a b c₁ c₂ : Nat}
    (h : c₁ = c₂) (Δ₁ : Tele T a b) (Δ₂ : Tele T b c₁) :
    (Δ₁ ++ Δ₂).castEnd h = Δ₁ ++ Δ₂.castEnd h := by
  subst h; rfl

private theorem defeq_castEnd_sort {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} (h : a = b)
    {Δ : Metalean.Ctx ζ ℓ 0 a} {e : Expr ζ ℓ a} {u : Level ℓ}
    (he : E[Δ] ⊢ e : .sort u) : E[Δ.castEnd h] ⊢ (h ▸ e) : .sort u := by
  subst h; exact he

private theorem defeq_get_castEnd_sort {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} (h : a = b)
    {Δ : Metalean.Ctx ζ ℓ 0 a} {v : Var a} {u : Level ℓ}
    (he : E[Δ] ⊢ Ctx.get v Δ : .sort u) :
    E[Δ.castEnd h] ⊢ Ctx.get ⟨v.val, h ▸ v.isLt⟩ (Δ.castEnd h) : .sort u := by
  subst h; exact he

private theorem ctx_substN_id_local {ζ : Sigs} {ℓ m k : Nat} (Δ : Metalean.Ctx ζ ℓ m (m + k)) :
    Ctx.substN (Subst.id : Subst ζ ℓ m m) k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k₀ Δ₀ t ih => simp only [Ctx.substN, ih, Subst.liftN_id, Expr.subst_id]

private theorem ctor_fieldTele_of_nrec_zero {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (I : Inductive ζ ι) (ctor : Ctor ζ ι s csig)
    {η : Head ζ (.inductive ι)} {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (hnr : csig.nrecFields = 0) :
    (ctor.fieldTele I η ls .var).castEnd (Nat.add_assoc ..) =
      (ctor.ordinaryTele{ls}).castEnd (by omega) := by
  have hord : ctor.ordinaryFieldTele η ls .var = ctor.ordinaryTele{ls} := ctx_substN_id_local _
  cases csig with
  | mk nf nr recs =>
    dsimp only at hnr
    subst hnr
    simp only [Ctor.fieldTele, Ctor.recursiveFieldTeleAux, hord]
    rfl

private theorem tele_snoc_of_succ {T : Nat → Type _} {a b : Nat}
    (Δ : Tele T a (b + 1)) (h : a ≤ b) :
    ∃ (Δ' : Tele T a b) (t : T b), Δ = Δ'.snoc t := by
  cases Δ with
  | nil => omega
  | snoc Δ' t => exact ⟨Δ', t, rfl⟩

theorem applyArgs_append_eq_apps {ζ : Sigs} {ℓ n a b : Nat}
    (h : Expr ζ ℓ n) (xs ys : List (Expr ζ ℓ n))
    (hx : xs.length = a) (hy : ys.length = b) :
    applyArgs (applyArgs h xs) ys =
      h.apps (Fin.append (fun i : Fin a => xs[i.val]'(by omega))
                         (fun j : Fin b => ys[j.val]'(by omega))) := by
  rw [← applyArgs_append, applyArgs_eq_apps h (xs ++ ys) (k := a + b) (by simp [hx, hy])]
  congr 1; funext i
  cases i using Fin.addCases with
  | left p =>
    have hp : p.val < xs.length := by omega
    simp [Fin.append_left, List.getElem_append_left hp]
  | right q =>
    have hq : xs.length ≤ a + q.val := by omega
    simp [Fin.append_right, List.getElem_append_right hq, hx]

private theorem canonicalMotive_inst {L : LogicalWorld} {n : Nat}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n} {m' : Expr L.ζ L.ps.length n}
    (f : Fin (ι.ctors sSort c).nfields) :
  let fds_canon : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length n := fun f =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun}
      ps_raw (.inl f) m'
  (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
    sSort c hi lsFun ps_raw (.inl f)).inst m' =
    (((L.E.get η).block.ctors sSort c).ordinary f).type{lsFun}.subst
      (Fin.append ps_raw fun prev : Fin f.val => fds_canon (prev.castLE f.isLt.le)) := by
  intro fds_canon
  rw [Metalean.Checker.Value.canonicalProjMotive,
      Metalean.Checker.Value.canonicalOrdProjMotive]
  simp only [Expr.inst, Expr.subst_subst]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro w hw
  rw [Expr.mentions_instL] at hw
  cases w using Fin.addCases with
  | left q =>
    simp only [Subst.comp, Fin.append_left]
    exact Expr.inst_wk (ps_raw q) m'
  | right j =>
    simp only [Subst.comp, Fin.append_right]
    have hment : (((L.E.get η).block.ctors sSort c).ordinary f).type.mentions
        ⟨ι.nparams + j.val, by omega⟩ = true := by
      simpa [Fin.natAdd] using hw
    simp only [hment, ↓reduceIte]
    change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
        sSort c hi lsFun (((L.E.get η).block.ctors sSort c).ordinary (j.castLE f.isLt.le)).level{lsFun}
        (fun q => (ps_raw q).wk) (.inl (j.castLE f.isLt.le)) (.var (Fin.last n))).subst
        (Subst.id.extend m') = _
    rw [Metalean.Checker.Value.canonicalProjTerm_subst]
    simp only [Expr.subst_var, Subst.extend_last]
    congr 1; funext q; exact Expr.inst_wk _ _

private theorem canonicalFields_wf {L : LogicalWorld} {n : Nat}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n} {m' : Expr L.ζ L.ps.length n}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    (hnrec0 : (ι.ctors sSort c).nrecFields = 0)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hm_ind : L.E[Γ] ⊢ m' : .ind η sSort lsFun ps_raw hi.elim)
    (hGP : ∀ f : Fin (ι.ctors sSort c).nfields,
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
        sSort c hi lsFun (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f)) :
  let fds_canon : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length n := fun f =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun}
      ps_raw (.inl f) m'
  L.E[Γ] ⊢
    (Fin.append ps_raw (fun o : Fin ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
      fds_canon ⟨o.val, by omega⟩)) ⊣
    ((L.E.get η).block.params{lsFun} ++
      ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) := by
  intro fds_canon
  have hord := Ctor.forall_ordinarySubst (Nat.le_refl (ι.ctors sSort c).nfields) hps_raw fun f => by
    have hgt := (hGP f).hasType L.hE hps_raw hm_ind
    have htyEq := canonicalMotive_inst (η := η) (hi := hi) (lsFun := lsFun) (ps_raw := ps_raw) (m' := m') f
    rwa [htyEq] at hgt
  have hcf : ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..)) =
      (((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun}).castEnd (by omega) :=
    ctor_fieldTele_of_nrec_zero (L.E.get η).block ((L.E.get η).block.ctors sSort c) lsFun hnrec0
  rw [hcf, ← tele_append_castEnd (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields))]
  intro v
  have hcastV : ∀ {a b : Nat} (hEq : a = b) (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 a)
      (σ : Fin a → Expr L.ζ L.ps.length n) (hσ : L.E[Γ] ⊢ σ ⊣ Δ₀) (w : Var b),
      L.E[Γ] ⊢ σ ⟨w.val, hEq ▸ w.isLt⟩ : (Ctx.get w (Δ₀.castEnd hEq)).subst (fun u => σ ⟨u.val, hEq ▸ u.isLt⟩) := by
    rintro _ _ rfl _ _ hσ w; exact hσ w
  have hord' : L.E[Γ] ⊢ Fin.append ps_raw fds_canon ⊣
      ((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun}) := fun w => by
    simpa [Ctx.instL_append] using hord w
  have h1 := hcastV (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields))
    ((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun})
    (Fin.append ps_raw fds_canon) hord' v
  have hfun : (fun u : Var (ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields)) =>
      Fin.append ps_raw fds_canon ⟨u.val, by omega⟩) =
      Fin.append ps_raw (fun o : Fin ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) => fds_canon ⟨o.val, by omega⟩) := by
    funext u
    cases u using Fin.addCases with
    | left q =>
      have hu1 : (⟨(Fin.castAdd ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) q).val, by omega⟩ :
          Fin (ι.nparams + (ι.ctors sSort c).nfields)) = Fin.castAdd _ q := Fin.ext rfl
      rw [hu1, Fin.append_left, Fin.append_left]
    | right q =>
      have hu1 : (⟨(Fin.natAdd ι.nparams q).val, by omega⟩ : Fin (ι.nparams + (ι.ctors sSort c).nfields)) =
          Fin.natAdd ι.nparams ⟨q.val, by omega⟩ := Fin.ext rfl
      rw [hu1, Fin.append_right, Fin.append_right]
  have h1' : L.E[Γ] ⊢ (Fin.append ps_raw (fun o : Fin ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) => fds_canon ⟨o.val, by omega⟩)) v :
      (Ctx.get v (((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun}).castEnd
        (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields)))).subst
        (Fin.append ps_raw (fun o : Fin ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) => fds_canon ⟨o.val, by omega⟩)) := by
    rw [← hfun]; exact h1
  exact h1'

theorem etaConstructor_apps {L : LogicalWorld} {n : Nat}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n} {m' : Expr L.ζ L.ps.length n}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {dec : IndBlockDecor L.E η} {fields : Std.Usize}
    (hΓ : L.E[Γ] ⊢ ok) (hnrec0 : (ι.ctors sSort c).nrecFields = 0)
    (hnfEq : fields.val = (ι.ctors sSort c).nfields)
    (hfieldsEq : fields.val = ι.allCtorArity (.inl sSort) c)
    (hEx : Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hm_ind : L.E[Γ] ⊢ m' : .ind η sSort lsFun ps_raw hi.elim)
    (hGP : ∀ f : Fin (ι.ctors sSort c).nfields,
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
        sSort c hi lsFun (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f)) :
  let perm := dec.ctorPerm (.inl sSort) c
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm
    (dec.srcFields (.inl sSort) c){lsFun}
  let projLean : Fin fields.val → Expr L.ζ L.ps.length n := fun j =>
    let jMeta : Fin (ι.ctors sSort c).nfields :=
      ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary jMeta).level{lsFun}
      ps_raw (.inl jMeta) m'
  let xs_all : Fin HC.arity → Expr L.ζ L.ps.length n :=
    fun v =>
      if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
      else projLean ⟨v.val - ι.nparams, by
        have h : HC.arity = ι.nparams + ι.allCtorArity (.inl sSort) c := rfl
        omega⟩
  (L.E[HC.tele] ⊢ ok ∧ L.E[HC.tele] ⊢ HC.body : HC.ret) →
  (L.E[Γ] ⊢ HC.term.wkClosed.apps xs_all : .ind η sSort lsFun ps_raw hi.elim) ∧
  ((L.E.get η).block.IsStructure sSort c →
    L.E[Γ] ⊢ m' ≡ HC.term.wkClosed.apps xs_all : .ind η sSort lsFun ps_raw hi.elim) := by
  intro perm HC projLean xs_all hHC_wf
  have hB := L.hE.inductiveWF η
  let fds_canon : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length n := fun f =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun}
      ps_raw (.inl f) m'
  have hHCarity : HC.arity = ι.nparams + ι.allCtorArity (.inl sSort) c := rfl
  have hcanon_wf := canonicalFields_wf hnrec0 hps_raw hm_ind hGP
  have hinvWf := Layered.Nbe.exchange_invSubst hEx lsFun
  have hxs_wf : L.E[Γ] ⊢ xs_all ⊣ HC.tele := by
    let subComp : Subst L.ζ L.ps.length HC.arity n :=
      Subst.comp perm.invSubst
        (Fin.append ps_raw (fun o : Fin ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
          fds_canon ⟨o.val, by omega⟩))
    have hcomp : L.E[Γ] ⊢ subComp ⊣ HC.tele := fun v => by
      simpa [subComp, HC, Metalean.Checker.Value.ctorHeadSpec, Subst.comp, Expr.subst_subst] using
        (hinvWf v).substitution hcanon_wf
    have hEqSub : subComp = xs_all := by
      funext v
      simp only [subComp, Subst.comp, Metalean.Checker.Value.Perm.invSubst, Metalean.Checker.Value.Perm.invRen,
        Expr.subst_var, xs_all]
      by_cases hv : v.val < ι.nparams
      · simp only [hv, ↓reduceDIte]
        have hv' : (⟨v.val, by omega⟩ : Var (ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields))) =
            Fin.castAdd _ ⟨v.val, hv⟩ := Fin.ext rfl
        rw [hv', Fin.append_left]
      · simp only [hv, ↓reduceDIte]
        have hnat : (⟨ι.nparams + (perm.toMeta ⟨v.val - ι.nparams, by omega⟩).val, by omega⟩ :
            Var (ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields))) =
            Fin.natAdd ι.nparams (perm.toMeta ⟨v.val - ι.nparams, by omega⟩) := Fin.ext rfl
        rw [hnat, Fin.append_right]
    exact hEqSub ▸ hcomp
  have hHC_appsTy : L.E[Γ] ⊢ HC.term.wkClosed.apps xs_all : .ind η sSort lsFun ps_raw hi.elim := by
    have h1 := HC.term_apps_hasType hHC_wf.1 hHC_wf.2 hxs_wf
    have hret : HC.ret.subst xs_all = .ind η sSort lsFun ps_raw hi.elim := by
      simp only [HC, Metalean.Checker.Value.ctorHeadSpec]
      erw [Expr.subst_ind]
      congr 1
      · funext q; erw [Expr.subst_var]; simp [xs_all, q.isLt]
      · funext idx; exact hi.elim idx
    rwa [hret] at h1
  refine ⟨hHC_appsTy, fun hst => ?_⟩
  have hbetaC : L.E[Γ] ⊢ HC.term.wkClosed.apps xs_all ≡ HC.body.subst xs_all :
      .ind η sSort lsFun ps_raw hi.elim :=
    HC.term_saturate_defeq L.hE hΓ hHC_appsTy
  have hbodyC : HC.body.subst xs_all = .ctor η sSort c lsFun ps_raw fds_canon hst.recursive := by
    simp only [HC, Metalean.Checker.Value.ctorHeadSpec]
    erw [Expr.subst_ctor]
    congr 1
    · funext q; erw [Expr.subst_var]; simp [xs_all, q.isLt]
    · funext f
      have hlt : ¬ (ι.nparams + (perm.toLean (f.castAdd (ι.ctors sSort c).nrecFields)).val < ι.nparams) := by omega
      erw [Expr.subst_var]
      simp only [xs_all, hlt, ↓reduceDIte, projLean, fds_canon]
      have hrm : perm.toMeta (perm.toLean (f.castAdd (ι.ctors sSort c).nrecFields)) =
          f.castAdd (ι.ctors sSort c).nrecFields := perm.right_inv _
      have hmeta : (⟨(perm.toMeta ⟨ι.nparams + (perm.toLean (f.castAdd (ι.ctors sSort c).nrecFields)).val - ι.nparams, by omega⟩).val,
          by have := (perm.toMeta ⟨ι.nparams + (perm.toLean (f.castAdd (ι.ctors sSort c).nrecFields)).val - ι.nparams, by omega⟩).isLt; omega⟩ :
          Fin (ι.ctors sSort c).nfields) = f := by
        apply Fin.ext
        simp [hrm]
      exact congrArg (fun g : Fin (ι.ctors sSort c).nfields =>
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          (((L.E.get η).block.ctors sSort c).ordinary g).level{lsFun} ps_raw (.inl g) m') hmeta
    · funext r₀; exact (hst.no_recursive sSort c).elim r₀
  rw [hbodyC] at hbetaC
  have hfds_eq : ∀ f : Fin (ι.ctors sSort c).nfields,
      L.E[Γ] ⊢ fds_canon f ≡ hst.projTerm η lsFun ps_raw f m' :
        (((L.E.get η).block.ctors sSort c).ordinary f).type{lsFun}.subst
          (Fin.append ps_raw fun prev : Fin f.val => fds_canon (prev.castLE f.isLt.le)) := fun f => by
    have h1 := (hGP f).defeq_structProj hst f L.hE hΓ hps_raw hm_ind
    have htyEq := canonicalMotive_inst (η := η) (hi := hi) (lsFun := lsFun) (ps_raw := ps_raw) (m' := m') f
    rwa [htyEq] at h1
  have hctorCongr : L.E[Γ] ⊢ .ctor η sSort c lsFun ps_raw fds_canon hst.recursive ≡
      hst.rebuildTerm η lsFun ps_raw m' : .ind η sSort lsFun ps_raw hi.elim := by
    have hindEq₁ : ((L.E.get η).block.ctors sSort c).targetIndex lsFun ps_raw fds_canon = hi.elim :=
      funext hi.elim
    have hindEq₂ : ((L.E.get η).block.ctors sSort c).targetIndex lsFun ps_raw
        (fun f => hst.projTerm η lsFun ps_raw f m') = hi.elim := funext hi.elim
    have h1 := Defeq.ctorDF
      (recFds₁ := hst.recursive) (recFds₂ := hst.recursive)
      (recFieldLevels := (hst.no_recursive sSort c).elim)
      hps_raw hfds_eq (hst.no_recursive sSort c).elim
      (fun f => hB.ordinaryFieldExpr_congr sSort c f hps_raw (fun g _ => hfds_eq g))
      (hst.no_recursive sSort c).elim
      (by rw [hindEq₁, hindEq₂]; exact Defeq.indDF hps_raw hi.elim)
    rwa [hindEq₁] at h1
  have hidxEq : (hst.indices : Fin (ι.nindices sSort) → Expr L.ζ L.ps.length n) = hi.elim :=
    funext hi.elim
  have hrebTy : L.E[Γ] ⊢ hst.rebuildTerm η lsFun ps_raw m' : .ind η sSort lsFun ps_raw hi.elim :=
    hst.rebuildTerm_hasType hB hi.elim hΓ hps_raw (by rwa [hidxEq])
  have heta := Defeq.etaStruct hst hps_raw hm_ind hrebTy
  exact heta.symm.trans (hctorCongr.symm.trans hbetaC.symm)

/-! ### 7. Unified `structEta` Soundness (`has_eta = true` → `IsStructure`) -/

theorem sound_structEta {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {m : CVal} {gr : Grade} {ty : CVal} {ls : List Lvl} {ci : nbe.Class}
    {targs : List CVal} {d : DeclInfo} {params ni : Std.Usize}
    {ctors : alloc.vec.Vec Std.U32} {rec : Bool} {nst : Std.Usize}
    {all : alloc.vec.Vec Std.U32} {res idx : Std.U32}
    {isImp isK hasProj hasLarge : Bool}
    {ctor : Std.U32} {cd : DeclInfo} {cparent : Std.U32} {cparams fields : Std.Usize}
    {cc r0 r : CVal} {ps : List Std.U32} {sc : Nat} {u pa : Bool}
    (hnonrec : NonrecStructure W induct)
    (ihVT : SoundnessMotiveP BInv W g (Δ.rescope ps sc u pa) (.vtype gr m ty))
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf ty (.neutral (.const induct ls ci) targs)))
    (hdecl : W.decl induct = some d)
    (hkind : d.kind = .Inductive params ni ctors rec nst all res idx isImp isK hasProj true hasLarge)
    (hctor : ctors.val[0]? = some ctor)
    (hdeclC : W.decl ctor = some cd)
    (hkindC : cd.kind = .Constructor cparent cparams fields)
    (hplen : targs.length = params.val)
    (hnamed : W.Named ctor ls cc)
    (ihAS : SoundnessMotiveP BInv W g Δ (.applySpine cc (targs.take params.val) r0))
    (ihEF : SoundnessMotiveP BInv W g Δ (.etaFields m induct 0 fields.val r0 r)) :
    SoundnessMotiveP BInv W g Δ (.structEta induct m r) := by
  have ihVT_io : MotiveVTypeIOP BInv W g (Δ.rescope ps sc u pa) m ty := by
    cases gr with
    | io => exact ihVT
    | full => exact ihVT.1
  have hmemCtor : ctor ∈ ctors.val := List.mem_of_getElem? hctor
  have hfoot_vt : ∀ x, Form.inputNames W (Δ.rescope ps sc u pa) (.vtype .io m ty) x →
      Form.inputNames W Δ (.structEta induct m r) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr hx)
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf ty (.neutral (.const induct ls ci) targs)) x →
      CFootprint W g (Form.inputNames W Δ (.structEta induct m r)) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_vt (ihVT_io.1 x hx)
  have hfoot_as : ∀ x, Form.inputNames W Δ (.applySpine cc (targs.take params.val) r0) x →
      CFootprint W g (Form.inputNames W Δ (.structEta induct m r)) x := by
    intro x hx
    rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · rcases hnamed with ⟨_, _, rfl⟩
      cases hx with
      | neuHead hh =>
        cases hh with
        | const => exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hmemCtor)
      | neuSpine hm _ => cases hm
    · exact cFootprint_bind hfoot_w (ihWhnf.1 x (.neuSpine (List.mem_of_mem_take hv) hvn))
  have hfoot_ef : ∀ x, Form.inputNames W Δ (.etaFields m induct 0 fields.val r0 r) x →
      CFootprint W g (Form.inputNames W Δ (.structEta induct m r)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr hx))
    · exact .ofKey (.inr (.inl rfl))
    · exact cFootprint_bind hfoot_as (ihAS.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_ef (ihEF.1 c hc), ?_⟩
  intro L hL dep n Γ ρ m' hΓ hρ hloc hmB hmRep hmTy
  have hPUnit : (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block :=
    L.punitBlock
  have hLvt := hL.of_sub hfoot_vt
  have hLw := hL.mono hfoot_w
  have hLas := hL.mono hfoot_as
  have hLef := hL.mono hfoot_ef
  obtain ⟨htyB, ty', htyRep, hm_ty⟩ := ihVT_io.2 L hLvt dep Γ ρ m' hΓ hρ hloc hmB hmRep hmTy
  have ⟨uTy, htySort⟩ := hm_ty.regular
  obtain ⟨hneuB, neu', hneuRep, hty_neu⟩ :=
    ihWhnf.2 L hLw dep Γ ρ ty' hΓ hρ hloc htyB htyRep ⟨.sort uTy, htySort⟩
  have hty_neu' := hty_neu (.sort uTy) htySort
  have hm_neu : L.E[Γ] ⊢ m' : neu' := Defeq.defeqDF hty_neu' hm_ty
  cases hneuRep with
  | @neutral _ _ hind' targs' hIndHead hlenTargs htargsRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      have _ := hnonrec
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound induct d occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, _, _, ⟨hctLen, hctRes⟩, _, hExch0, hLevelLe, _, hEtaInfo, _⟩ :=
        hindInfo params ni ctors rec nst all res idx isImp isK hasProj true hasLarge hkind
      obtain ⟨_, hIsImpF, hctors1, hni0, hnnested0, hnrec0All⟩ := hEtaInfo rfl
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun x => by have := x.isLt; omega⟩
      let c : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c := fun c' => Fin.ext (by omega)
      have hnrec0 : (ι.ctors sSort c).nrecFields = 0 := hnrec0All sSort c
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      have htargsLen : targs'.length = ι.nparams := by omega
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHIarity : HI.arity = ι.nparams := by
        change ι.nparams + ι.nindices sSort = ι.nparams; omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n :=
        fun p => targs'[p.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed targs' =
          HI.term.wkClosed.apps (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) :=
        applyArgs_eq_apps HI.term.wkClosed targs' (show targs'.length = HI.arity by omega)
      have hneuBeta : L.E[Γ] ⊢ applyArgs HI.term.wkClosed targs' ≡
          .ind η sSort lsFun ps_raw hi.elim : .sort uTy := by
        have htyHI : L.E[Γ] ⊢ HI.term.wkClosed.apps (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) : .sort uTy := by
          have h1 : L.E[Γ] ⊢ applyArgs HI.term.wkClosed targs' : .sort uTy := hty_neu'.right
          rwa [hHIapps] at h1
        have h1 := HI.term_saturate_defeq L.hE hΓ htyHI
        have hbody : HI.body.subst (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) =
            .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HI, Metalean.Checker.Value.indHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1; funext i; exact hi.elim i
        rw [hbody] at h1
        rwa [← hHIapps] at h1
      have hm_ind : L.E[Γ] ⊢ m' : .ind η sSort lsFun ps_raw hi.elim :=
        Defeq.defeqDF hneuBeta hm_neu
      obtain ⟨ps_raw0, _, hps_raw0, _, _⟩ := Defeq.ind_inv hneuBeta.right
      have hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p := fun p =>
        ((L.hE.inductiveWF η).paramType_congr p hps_raw0).conv (hps_raw0 p).right
      obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 (by omega)
      have hctor0 : ctors.val[0]'(by omega) = ctor := by
        simpa [List.getElem?_eq_getElem (show 0 < ctors.val.length by omega)] using hctor
      rw [hctor0] at hresC
      have hcoC' : L.B.coord occC = some (.ctor η sSort c) := by simpa [c] using hcoC
      obtain ⟨rcC', _, _, _, hcoC'', _, _, _, hdenCAll, _, _, hctorInfo, _, _⟩ :=
        hL.declSound ctor cd occC hdeclC hresC
      rw [hcoC'] at hcoC''; cases hcoC''
      obtain ⟨_, _, _, _, _, hrcEq, _, _, _, hfieldsEq, _⟩ := hctorInfo cparent cparams fields hkindC
      cases hrcEq
      have hnfEq : fields.val = (ι.ctors sSort c).nfields := by
        have h1 : ι.allCtorArity (.inl sSort) c =
            (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
        omega
      set perm := dec.ctorPerm (.inl sSort) c
      set HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm
        (dec.srcFields (.inl sSort) c){lsFun}
      have hdenC : denoteCoord L.E L.B (.ctor η sSort c) lvList = some HC.term := by
        simp [denoteCoord, hdec, hlsFun, HC, perm]
      obtain ⟨clsC, _, rfl⟩ := hnamed
      have hccRep : RepC W L Γ ρ (.neutral (.const ctor ls clsC) List.nil) HC.term.wkClosed :=
        .neutral (args' := List.nil) (.const hresC hcoC' hlsI hdenC) rfl (fun _ hi0 => by cases hi0)
      have hEx := hExch0 c
      have hst : (L.E.get η).block.IsStructure sSort c := {
        ctor_unique := hc_uniq
        no_nested := hnnested0
        no_indices := hi
        no_recursive := fun s' c' => ⟨fun x => by have := hnrec0All s' c'; have := x.isLt; omega⟩
        projectable := fun f ν => by
          have hle : (((L.E.get η).block.ctors sSort c).ordinary f).level.eval ν ≤
              (L.E.get η).block.level.eval ν := (hLevelLe hIsImpF).1 sSort c f ν
          simp only [Level.eval_imax, Nat.imax]
          split
          · omega
          · exact Nat.le_max_left _ _
      }
      have hHC_wf : L.E[HC.tele] ⊢ ok ∧ L.E[HC.tele] ⊢ HC.body : HC.ret := by
        have hlvLenC : lvList.length = cd.params.length := by
          obtain ⟨tRep, hdenRep, _⟩ := hdenCAll (List.replicate cd.params.length (Level.zero : Level L.ps.length)) (by simp)
          simpa using denoteCoord_length_unique hdenC hdenRep
        obtain ⟨tC', hdenC', -⟩ := hdenCAll lvList hlvLenC
        rw [hdenC] at hdenC'; cases hdenC'
        exact Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE hEx lsFun
      have hRecAll : ∀ j : Fin (ι.ctors sSort c).nfields,
          (L.E.get η).block.RecAllowed lsFun
            (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} :=
        fun j => hst.recAllowed_field lsFun j
      have hGP : ∀ f : Fin (ι.ctors sSort c).nfields,
          Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f) :=
        fun f => Metalean.Checker.Value.GenericProjOK.of_allRecAllowed L.hE hPUnit hc_uniq f
          (fun j _ => hRecAll j)
      let projLean : Fin fields.val → Expr L.ζ L.ps.length n := fun j =>
        let jMeta : Fin (ι.ctors sSort c).nfields :=
          ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsFun
          (((L.E.get η).block.ctors sSort c).ordinary jMeta).level{lsFun}
          ps_raw (.inl jMeta) m'
      let projs : List (Expr L.ζ L.ps.length n) := List.ofFn projLean
      have hprojsLen : projs.length = fields.val - 0 := by simp [projs]
      have hprojsRep : ∀ j (hj : j < projs.length),
          CHeadRep W L Γ ρ (.proj induct (0 + j) m) (projs[j]'hj) := fun j hj => by
        have hj' : j < fields.val := by simpa [projs] using hj
        have hlt_j : j < ι.allCtorArity (.inl sSort) c := by
          have : ι.allCtorArity (.inl sSort) c = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
          omega
        let jMeta : Fin (ι.ctors sSort c).nfields :=
          ⟨(perm.toMeta ⟨j, hlt_j⟩).val, by have := (perm.toMeta ⟨j, hlt_j⟩).isLt; omega⟩
        have hfi : (.inl jMeta : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields) =
            splitFields (perm.toMeta ⟨j, hlt_j⟩) := by
          simp only [splitFields]
          have hltM : (perm.toMeta ⟨j, hlt_j⟩).val < (ι.ctors sSort c).nfields := by
            have := (perm.toMeta ⟨j, hlt_j⟩).isLt; omega
          simp [hltM, jMeta]
        have hpt_j : PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi lsFun dec j := by
          intro q _ hqt _
          have hltq : (perm.toMeta ⟨q, hqt⟩).val < (ι.ctors sSort c).nfields := by
            have := (perm.toMeta ⟨q, hqt⟩).isLt; omega
          exact ⟨(((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨q, hqt⟩).val, hltq⟩).level{lsFun},
            by simpa [splitFields, perm, hltq] using hGP ⟨(perm.toMeta ⟨q, hqt⟩).val, hltq⟩⟩
        simpa [projs, projLean] using
          CHeadRep.proj hresI hcoI hdec hc_uniq hlt_j hfi hmRep hm_ind (fun _ => trivial) (hGP jMeta) hpt_j
      let pargs' : List (Expr L.ζ L.ps.length n) := targs'.take params.val
      have hpargsLen : pargs'.length = ι.nparams := by simp [pargs', htargsLen, hnpEq]
      have hpargsRep : List.Forall₂ (RepC W L Γ ρ) (targs.take params.val) pargs' := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [pargs', hlenTargs], fun q hq1 _ => ?_⟩
        simp only [pargs', List.get_eq_getElem, List.getElem_take]
        exact htargsRep q (by simp at hq1; omega)
      have hHCarity : HC.arity = ι.nparams + fields.val := by
        change ι.nparams + ((ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) = ι.nparams + fields.val
        omega
      let xs_all : Fin HC.arity → Expr L.ζ L.ps.length n :=
        fun v =>
          if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
          else projLean ⟨v.val - ι.nparams, by omega⟩
      obtain ⟨hHC_appsTy, hetaApps⟩ := etaConstructor_apps hΓ hnrec0 hnfEq hfieldsEq hEx hps_raw hm_ind hGP hHC_wf
      have hprojsLenAll : projs.length = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := by
        simp [projs]; omega
      have happsEq : applyArgs (applyArgs HC.term.wkClosed pargs') projs = HC.term.wkClosed.apps xs_all := by
        rw [applyArgs_append_eq_apps HC.term.wkClosed pargs' projs hpargsLen hprojsLenAll]
        congr 1; funext v
        by_cases hv : v.val < ι.nparams
        · have hv' : v = Fin.castAdd _ ⟨v.val, hv⟩ := Fin.ext rfl
          rw [hv', Fin.append_left]
          simp [xs_all, hv, pargs', ps_raw]
        · have hv' : v = Fin.natAdd ι.nparams ⟨v.val - ι.nparams, by omega⟩ := Fin.ext (by simp; omega)
          rw [hv', Fin.append_right]
          simp [xs_all, projs]
      have hRebuildTy : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') projs :
          .ind η sSort lsFun ps_raw hi.elim := by
        rwa [happsEq]
      obtain ⟨⟨Tr0, hr0Ty⟩, _⟩ := applyArgs_typed_parts hRebuildTy
      obtain ⟨hr0B, r0', hr0'Rep, hr0Eq⟩ :=
        ihAS.2 L hLas dep Γ ρ HC.term.wkClosed pargs' hΓ hρ hloc
          (.neutral .const (fun _ h => by cases h))
          (fun a ha => by
            cases hneuB with | neutral _ h => exact h a (List.mem_of_mem_take ha))
          hccRep hpargsRep ⟨Tr0, hr0Ty⟩
      have hr0Eq' := hr0Eq Tr0 hr0Ty
      have hheadCongr := Defeq.applyArgs_head_congr L.hE hΓ hr0Eq' hRebuildTy
      obtain ⟨hrB, r', hr'Rep, hrEq⟩ :=
        ihEF.2 L hLef dep Γ ρ r0' projs hΓ hρ hloc hmB hr0B hr0'Rep hprojsLen hprojsRep
          ⟨_, hheadCongr.right⟩
      have hFullEq : L.E[Γ] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs') projs ≡ r' :
          .ind η sSort lsFun ps_raw hi.elim :=
        hheadCongr.trans (hrEq _ hheadCongr.right)
      have hm_eq_rebuild : L.E[Γ] ⊢ m' ≡ applyArgs (applyArgs HC.term.wkClosed pargs') projs :
          .ind η sSort lsFun ps_raw hi.elim := by
        rw [happsEq]
        exact hetaApps hst
      refine ⟨hrB, r', hr'Rep, fun T hT => ?_⟩
      exact Defeq.retype L.hE hΓ (hm_eq_rebuild.trans hFullEq) hT

end Layered.Nbe.Sound
