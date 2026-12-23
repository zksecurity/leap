import Layered.Check.InductiveEndToEnd
import Model.Inductive.Admission
import Model.Inductive.Corresp

/-! Physical evidence for the predicative branch of inductive admission. -/

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement (arenaCell)
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The inferred sort and the comparison refer to the same opened domain. -/
def PredicativeField (W : World) (T : LocalTable) (Δ : Ctx) (d : U32) (ul : Lvl) : Prop :=
  ∃ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    ∀ ρ, u ρ ≤ ul ρ

theorem predicativeField_of_comparison {W : World} {T : LocalTable} {Δ : Ctx}
    {d : U32} {τ : CVal} {u ul : Lvl} {t : term.Terms} {a res : U32}
    (hi : Replays W T Δ (.infer .full CEnv.empty d τ))
    (hw : Replays W T Δ (.whnf τ (.sort u)))
    (ha : LvlEval (arenaCell t.u.levels) a u) (hr : LvlEval (arenaCell t.u.levels) res ul)
    (hc : universe.Terms.level_le t a res = Result.ok true) :
    PredicativeField W T Δ d ul :=
  ⟨τ, u, hi, hw, verified_universe_less_or_equal_sound_lvlEval ha hr hc⟩

theorem PredicativeField.fieldCert {W : World} {T : LocalTable} {Δ : Ctx}
    {d : U32} {ul : Lvl} (h : PredicativeField W T Δ d ul) : FieldCert W T Δ d ul := by
  obtain ⟨τ, u, hi, hw, hb⟩ := h
  exact ⟨τ, u, hi, hw, .inr hb⟩

theorem predicative_level_bound {ps : List U32} (hnd : ps.Nodup)
    {u ul : Lvl} {a L : Level ps.length} (hu : LvlDenotes ps u a)
    (hl : LvlDenotes ps ul L) (hb : ∀ ρ, u ρ ≤ ul ρ) : a ≤ L := by
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  rw [← hu ν φ hφ, ← hl ν φ hφ]
  exact hb φ

theorem PredicativeField.bound {W : World} {T : LocalTable} {Δ : Ctx}
    {d : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    {a L : Level ps.length} (h : PredicativeField W T Δ d ul)
    (hl : LvlDenotes ps ul L)
    (hm : ∀ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) →
      Replays W T Δ (.whnf τ (.sort u)) → LvlDenotes ps u a) : a ≤ L := by
  obtain ⟨τ, u, hi, hw, hb⟩ := h
  exact predicative_level_bound hnd (hm τ u hi hw) hl hb

variable {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}

/-- Transport the bound from the replays selected by the ordinary-field correspondence. -/
theorem PredicativeField.ordinary {W : World} {T : LocalTable} {Δ : Ctx}
    {d : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    (hlen : ι.nlevels = ps.length) {s c} (f : Fin (ι.ctors s c).nfields)
    (h : PredicativeField W T Δ d ul) (hl : LvlDenotes ps ul (levelRecast hlen I.level))
    (hm : ∀ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) →
      Replays W T Δ (.whnf τ (.sort u)) →
        LvlDenotes ps u (levelRecast hlen ((I.ctors s c).ordinary f).level)) :
    ((I.ctors s c).ordinary f).level ≤ I.level := by
  have hb := h.bound hnd hl hm
  have recast : ∀ {n m : Nat} (e : n = m) (x y : Level n),
      levelRecast e x ≤ levelRecast e y → x ≤ y := by
    intro n m e x y
    subst e
    exact id
  exact recast hlen _ _ hb

/-- Only the certified shape justifies the absence of recursive positions. -/
theorem nonrecursive_of_shapes
    (shapes : ∀ s, Fin (ι.nctors s) → List (Option (U32 × Usize)))
    (hn : ι.nnested = 0)
    (hcount : ∀ s c, (ι.ctors s c).nrecFields = (shapes s c).countP Option.isSome)
    (hcheck : ∀ s c, (shapes s c).all Option.isNone = true) :
    Model.Admission.Nonrecursive ι := by
  refine ⟨hn, ?_⟩
  intro s c
  rw [hcount]
  have h := hcheck s c
  generalize shapes s c = xs at h ⊢
  clear * - h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih (by simpa using h)
    | some x => simp at h

/-- The submitted K bit requires a single parameter-only constructor at level zero.
Indices in its return type are permitted. -/
structure KPermission (I : Inductive ζ ι) : Prop where
  zero : I.level = .zero
  one : ι.nsorts = 1
  primary : ι.nnested = 0
  ctor : ∀ s, ι.nctors s = 1
  arity : ∀ s c, ι.allCtorArity (.inl s) c = 0

theorem kPermission_of_checks {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) (hlen : ι.nlevels = ps.length)
    (hlw : LevelArenaWF t.u.levels) (he : LvlEval (arenaCell t.u.levels) res ul)
    (hd : LvlDenotes ps ul (hlen ▸ I.level))
    (hp : 0 < ι.nsorts) (hm : ι.nsorts + ι.nnested = 1)
    (hz : universe.Terms.level_eq t res 0#u32 = Result.ok true)
    (hc : ι.nctors ⟨0, hp⟩ = 1)
    (ha : ∀ h : 0 < ι.nctors ⟨0, hp⟩, ι.allCtorArity (.inl ⟨0, hp⟩) ⟨0, h⟩ = 0) :
    KPermission I := by
  have hsingle : ∀ s : Fin ι.nsorts, s = ⟨0, hp⟩ := fun s => Fin.ext (by simp; omega)
  refine ⟨?_, by omega, by omega, fun s => by rw [hsingle s]; exact hc, ?_⟩
  · have hzero := level_eq_zero_of_terms_level_eq hnd hlw he hd hz
    have cast : ∀ {n m : Nat} (e : n = m) (L : Level n),
        (∀ ν, (e ▸ L : Level m).eval ν = 0) → L = .zero := by
      intro n m e L h
      subst e
      exact Level.ext h
    exact cast hlen _ hzero
  · intro s c
    obtain rfl := hsingle s
    have hpos : 0 < ι.nctors ⟨0, hp⟩ := by omega
    have heq : c = ⟨0, hpos⟩ := Fin.ext (by
      change c.val = 0
      have := c.isLt
      change c.val < ι.nctors ⟨0, hp⟩ at this
      omega)
    rw [heq]
    exact ha hpos

theorem KPermission.large (h : KPermission I) : Model.Admission.Large I := by
  have hzero : ∀ s c, (ι.ctors s c).nfields + (ι.ctors s c).nrecFields = 0 := h.arity
  refine .inr (.inr ⟨h.one, ⟨h.primary, ?_⟩, h.ctor, ?_⟩)
  · intro s c
    have := hzero s c
    omega
  · intro s c f
    have := hzero s c
    exact Fin.elim0 (f.cast (by omega))

/-- The Value checker uses the stored field level at the same constructor coordinate. -/
theorem stored_ordinary_bound {E : Env ζ} {η : Head ζ (.inductive ι)} {kI : KInductive}
    (hd : KInductive.Denotes E η kI I) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {kc : KCtor} (hc : KCtor.Denotes E η kc (I.ctors s c))
    (f : Fin (ι.ctors s c).nfields)
    (h : kLevelLe kI.nlevels (kc.ordinary[f.val]'(hc.ordinarySize.symm ▸ f.isLt)).level
      kI.level = true) : ((I.ctors s c).ordinary f).level ≤ I.level := by
  obtain ⟨r, hr, he⟩ := (hc.ordinary f).level
  obtain ⟨l, hl, he'⟩ := hd.level
  rw [hd.nlevelsEq] at h
  rw [← he, ← he']
  exact kLevelLe_sound h hr hl

/-- Eta permission is checked per sort, with a block-wide nonrecursion witness. -/
structure EtaPermission (I : Inductive ζ ι) (s : Fin ι.nsorts) : Prop where
  ctor : ι.nctors s = 1
  indices : ι.nindices s = 0
  flat : Model.Admission.Nonrecursive ι
  bounds : Model.Admission.OrdinaryBounds I

theorem EtaPermission.isStructure {s : Fin ι.nsorts} (h : EtaPermission I s)
    (c : Fin (ι.nctors s)) : I.IsStructure s c :=
  Model.Admission.structure_of_eta h.bounds h.flat c h.ctor h.indices

theorem EtaPermission.large {s : Fin ι.nsorts} (h : EtaPermission I s)
    (hm : ι.nsorts + ι.nnested = 1) : Model.Admission.Large I := by
  have hn := h.flat.primary
  refine .inr (.inr ⟨by omega, h.flat, ?_, h.bounds⟩)
  intro t
  have he : t = s := Fin.ext (by omega)
  rw [he]
  exact h.ctor

/-- A set large bit has an independent positive-level path. Otherwise the only
possibilities are an empty family or a checked K or eta permission. -/
theorem large_of_checked_permissions {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) (hlen : ι.nlevels = ps.length)
    (he : LvlEval (arenaCell t.u.levels) res ul) (hd : LvlDenotes ps ul (hlen ▸ I.level))
    (h : term.Terms.positive t res = Result.ok true ∨
      (ι.nsorts + ι.nnested = 1 ∧ ∃ s : Fin ι.nsorts,
        ι.nctors s = 0 ∨ KPermission I ∨ EtaPermission I s)) :
    Model.Admission.Large I := by
  rcases h with hp | ⟨hm, s, hc | hk | heta⟩
  · left
    have hpos := one_le_of_terms_positive hnd he hd hp
    have cast : ∀ {n m : Nat} (e : n = m) (a : Level n),
        Level.one ≤ (e ▸ a : Level m) → Level.one ≤ a := by
      intro n m e a
      subst e
      exact id
    exact cast hlen _ hpos
  · have := s.isLt
    refine .inr (.inl ⟨by omega, by omega, ?_⟩)
    intro s'
    have heq : s' = s := Fin.ext (by omega)
    rw [heq]
    exact hc
  · exact hk.large
  · exact heta.large hm

end Layered.Check

namespace Model.Admission

open Leap.EndStatement

/-- The installed block has projection bounds for all primary fields, with the sort of
the entire recursive domain measured over the ordinary telescope. -/
theorem installed_bounds {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hb : BoundedDomains bev) :
    let I := blockOf P b syn bev
    let E := P.E.snoc (.inductive I)
    let B := (E.get .here).block
    OrdinaryBounds B ∧
      ∀ s c (r : Fin ((blockSig P b syn bev).ctors s c).nrecFields),
        ∃ u : Level syn.universes.length,
          (E[B.params ++ (B.ctors s c).ordinaryTele] ⊢ recFieldBaseType E .here s c r : .sort u) ∧
          u ≤ B.level ∧ u ≤ Level.imax u B.level := by
  intro I E B
  constructor
  · intro s c f
    exact hb.ordinary s c f
  · intro s c r
    obtain ⟨u, hty, hle⟩ := blockOf_recFieldBaseType_sort P b syn bev hlay s c r
    exact ⟨u, hty, hle, projectable hle⟩

end Model.Admission
