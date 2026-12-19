import Layered.Check.CheckSoundness
import Layered.Check.InductiveSoundness
import Layered.Check.SchemaCert

/-! Metalean typing and conversion for a verifier schema in its closed checking frame. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement (ExprDenotes)
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

private abbrev Reads (L : LogicalWorld) (e : U32) (a : Expr L.ζ L.ps.length 0) : Prop :=
  ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e a

private theorem schema_side {W : World} {g : GenContextC} {T : LocalTable} {Δ : Layered.Nbe.Ctx}
    {pi v : U32} {L : LogicalWorld}
    (typeCheck : ∃ τ u, ∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty pi τ) ∧ Derives W Δ' (.whnf τ (.sort u)))
    (valueCheck : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.checkValue true CEnv.empty v pi))
    (empty : ∀ lid, T Δ.context lid = none) (safe : Δ.unsafe_ = false)
    (params : L.ps = Δ.params) (lsafe : L.unsafe_ = false)
    (agrees : WorldAgreesC W g (fun c => CTermNames W.node pi c ∨ CTermNames W.node v c) L) :
    ∃ lv p a, Reads L pi p ∧ (L.E[.nil] ⊢ p : .sort lv) ∧ Reads L v a ∧
      ExprProjTeleOK L.E L.B L.nodes v a ∧ (L.E[.nil] ⊢ a : p) ∧
      ∀ alt, Reads L pi alt → L.E[.nil] ⊢ p ≡ alt : .sort lv := by
  let d : env.Decl := ⟨0#u32, alloc.vec.Vec.new U32, pi, .Axiom, false, false, none⟩
  obtain ⟨τ, u, checked⟩ := typeCheck
  have cert : DeclCertificate W T Δ d (some v) false :=
    ⟨τ, u, checked, (fun h => by cases h), fun _ h => Option.some.inj h ▸ valueCheck⟩
  have frame : ScopeFrame T Δ {Δ with locals := T Δ.context} :=
    ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have atD : WorldAgreesC W g (DeclInputNames W d (some v)) L := agrees.of_sub fun c h => by
    rcases h with hp | ⟨w, hw, hv⟩
    · exact .inl hp
    · cases hw; exact .inr hv
  obtain ⟨lv, p, hp, _, typed, _, uniqueTy, vals⟩ :=
    declCertificate_metalean_sound agrees.knownMatch cert frame empty safe L atD params lsafe
  obtain ⟨a, read, proj, typedValue, _⟩ := vals v rfl
  exact ⟨lv, p, a, hp, typed, read, proj, typedValue, uniqueTy⟩

/-- An empty-frame schema yields closed readings of its type and operands and equality at that type. -/
theorem schemaCert_closed {W : World} {g : GenContextC} {T : LocalTable} {Δ : Layered.Nbe.Ctx}
    {pi l r : U32} {L : LogicalWorld} (cert : SchemaCert W T Δ pi l r)
    (empty : ∀ lid, T Δ.context lid = none) (safe : Δ.unsafe_ = false)
    (params : L.ps = Δ.params) (lsafe : L.unsafe_ = false)
    (agrees : WorldAgreesC W g (fun c => CTermNames W.node pi c ∨
      CTermNames W.node l c ∨ CTermNames W.node r c) L) :
    ∃ lv p a b,
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) pi p ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) l a ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) r b ∧
      (L.E[.nil] ⊢ p : .sort lv) ∧ (L.E[.nil] ⊢ a ≡ b : p) ∧
      ∀ alt, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) pi alt →
        L.E[.nil] ⊢ p ≡ alt : .sort lv := by
  obtain ⟨typeCheck, left, tail⟩ := cert
  obtain ⟨lv, p, a, hp, typed, ha, pa, ta, uniq⟩ :=
    schema_side typeCheck left empty safe params lsafe (agrees.of_sub fun _ => Or.imp_right Or.inl)
  rcases tail with rfl | ⟨right, va, vb, evA, evB, conv⟩
  · exact ⟨lv, p, a, a, hp, ha, ha, typed, ta, uniq⟩
  · obtain ⟨_, q, b, _, _, hb, pb, tb, _⟩ :=
      schema_side typeCheck right empty safe params lsafe (agrees.of_sub fun _ => Or.imp_right Or.inr)
    have pair : WorldAgreesC W g (OpenPairNames W {Δ with locals := T Δ.context} l r) L :=
      agrees.of_sub fun c hc => by
        rcases hc with ⟨lid, loc, hl, _⟩ | hl | hr
        · change T Δ.context lid = some loc at hl
          rw [empty] at hl
          cases hl
        · exact .inr (.inl hl)
        · exact .inr (.inr hr)
    have eq := checker_defeq_sound agrees.knownMatch evA evB conv L pair 0 .nil VarMap.empty .nil
      (fun _ => none) Subst.id a b p q .nil (fun v => v.elim0) (fun _ h => absurd rfl h)
      (LocalsPartialOK.of_noLocals (Δ := {Δ with locals := T Δ.context}) empty) FreeMapSound.empty
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      ha pa hb pb (by rwa [Expr.subst_id]) (by rwa [Expr.subst_id])
    rw [Expr.subst_id, Expr.subst_id] at eq
    exact ⟨lv, p, a, b, hp, ha, hb, typed, eq.1, uniq⟩

/-- Typing and conversion at any three supplied readings, including the canonical schema builders. -/
theorem schemaCert_at_readings {W : World} {g : GenContextC} {T : LocalTable} {Δ : Layered.Nbe.Ctx}
    {pi l r : U32} {L : LogicalWorld} (cert : SchemaCert W T Δ pi l r)
    (empty : ∀ lid, T Δ.context lid = none) (safe : Δ.unsafe_ = false)
    (params : L.ps = Δ.params) (lsafe : L.unsafe_ = false)
    (agrees : WorldAgreesC W g (fun c => CTermNames W.node pi c ∨
      CTermNames W.node l c ∨ CTermNames W.node r c) L)
    {p a b : Expr L.ζ L.ps.length 0}
    (tp : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) pi p)
    (tl : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) l a)
    (tr : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) r b) :
    (∃ u, L.E[.nil] ⊢ p : .sort u) ∧ (L.E[.nil] ⊢ a ≡ b : p) := by
  obtain ⟨u, p', a', b', _, ha, hb, _, eq, types⟩ :=
    schemaCert_closed cert empty safe params lsafe agrees
  have move {h : U32} {x y ty : Expr L.ζ L.ps.length 0} (hx : Reads L h x) (hy : Reads L h y)
      (typed : L.E[.nil] ⊢ x : ty) : L.E[.nil] ⊢ x ≡ y : ty := by
    have same := exprDenotes_unique_defeq (L := L) (Γ := .nil) (Ξ := .nil) (sub := Subst.id)
      .nil CtxEquiv.nil (fun v => v.elim0) hx hy (by rwa [Expr.subst_id])
    simpa only [Expr.subst_id] using same
  have sort := types p tp
  exact ⟨⟨u, sort.right⟩, Defeq.defeqDF sort (((move ha tl eq.left).symm.trans eq).trans (move hb tr eq.right))⟩

end Layered.Check
