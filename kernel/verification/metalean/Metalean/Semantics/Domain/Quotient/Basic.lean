/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Domain.Action

@[expose] public section

namespace Metalean.CoherentShape

open CategoryTheory Presheaf

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {Γ₁ Γ₂ Γ₃ : CtxCat E ℓ}

def quotAtom (code : QuotCode Γ₁) : CoherentShape Γ₁ := ⟨.quot code, .quot code⟩

@[simp] theorem reindex_quotAtom (σ : Γ₂ ⟶ Γ₁) (code : QuotCode Γ₁) :
    reindex σ (quotAtom code) = quotAtom (code.map ((Tm E ℓ).map σ.op)) := rfl

theorem quotAtom_le_iff {code code' : QuotCode Γ₁} : quotAtom code ≤ quotAtom code' ↔ code = code' := by
  constructor
  · intro h
    cases h with
    | collapse h => nomatch h
    | quot => rfl
  · rintro rfl
    exact le_rfl

def quotMkAtom {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁) (x : CoherentShape Γ₁) :
    CoherentShape Γ₁ := ⟨.quotMk ⟨η⟩ name x.val, .quotMk x.property⟩

theorem quotMkAtom_le_iff {qr : QuotRule} {η η' : Head ζ (.quot qr)} {name name' : Tm_ Γ₁}
    {x y : CoherentShape Γ₁} :
    quotMkAtom η name x ≤ quotMkAtom η' name' y ↔ η = η' ∧ name = name' ∧ x ≤ y := by
  constructor
  · intro h
    cases h with
    | collapse h => nomatch h
    | quotMk h => exact ⟨rfl, rfl, h⟩
  · rintro ⟨rfl, rfl, h⟩
    exact .quotMk h

theorem quotMkAtom_upper {qr : QuotRule} {η : Head ζ (.quot qr)} {name : Tm_ Γ₁}
    {x y : CoherentShape Γ₁} (h : quotMkAtom η name x ≤ y) :
    ∃ z : CoherentShape Γ₁, y = quotMkAtom η name z ∧ x ≤ z := by
  have ⟨y, hy⟩ := y
  cases h with
  | collapse h => nomatch h
  | quotMk h =>
    have .quotMk hy := hy
    exact ⟨⟨_, hy⟩, rfl, h⟩

@[simp] theorem reindex_quotMkAtom {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    (x : CoherentShape Γ₁) (σ : Γ₂ ⟶ Γ₁) :
    reindex σ (quotMkAtom η name x) =
      quotMkAtom η ((Tm E ℓ).map σ.op name) (reindex σ x) := rfl

def quotMap {qr : QuotRule} (η : Head ζ (.quot qr)) (x : CoherentShape Γ₁) : CoherentShape Γ₁ :=
  match x.val with
  | .quotMk η' _ _ => if (⟨η⟩ : QuotHead ζ) = η' then x else ⊥
  | _ => ⊥

theorem quotMap_le {qr : QuotRule} (η : Head ζ (.quot qr)) (x : CoherentShape Γ₁) : quotMap η x ≤ x := by
  cases x with | mk x hx =>
    cases x <;> simp!
    split <;> simp

theorem quotMap_mono {qr : QuotRule} (η : Head ζ (.quot qr)) {x y : CoherentShape Γ₁} (h : x ≤ y) :
    quotMap η x ≤ quotMap η y := by
  have ⟨x, hx⟩ := x
  have ⟨y, hy⟩ := y
  cases h with
  | collapse h => cases h <;> exact bot_le
  | quotMk h =>
    dsimp [quotMap]
    split
    · exact .quotMk h
    · exact le_rfl
  | _ => exact le_rfl

@[simp] theorem quotMap_idempotent {qr : QuotRule} (η : Head ζ (.quot qr)) (x : CoherentShape Γ₁) :
    quotMap η (quotMap η x) = quotMap η x := by
  have ⟨x, hx⟩ := x
  cases x with
  | quotMk η' name value =>
    by_cases h : (⟨η⟩ : QuotHead ζ) = η' <;> simp! [h]
  | _ => rfl

@[simp] theorem quotMap_quotMkAtom {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    (x : CoherentShape Γ₁) : quotMap η (quotMkAtom η name x) = quotMkAtom η name x := by
  simp! [quotMkAtom]

theorem reindex_quotMap {qr : QuotRule} (η : Head ζ (.quot qr)) (σ : Γ₂ ⟶ Γ₁) (x : CoherentShape Γ₁) :
    reindex σ (quotMap η x) = quotMap η (reindex σ x) := by
  have ⟨x, hx⟩ := x
  cases x with
  | quotMk η' name value =>
    change reindex σ (if (⟨η⟩ : QuotHead ζ) = η' then _ else ⊥) = if (⟨η⟩ : QuotHead ζ) = η' then _ else ⊥
    split <;> rfl
  | _ => rfl

noncomputable def quotHom (E : Env ζ) (ℓ : Nat) {qr : QuotRule} (η : Head ζ (.quot qr)) : order E ℓ ⟶ order E ℓ where
  app _ := Preord.ofHom ⟨quotMap η, fun _ _ h => quotMap_mono η h⟩
  naturality {_ _} σ := Preord.ext fun x => (reindex_quotMap η σ.unop x).symm

namespace RawValue

@[simps app] def quotMk {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁) (X : RawValue Γ₁) : RawValue Γ₁ where
  app σ := {
    carrier := {y | ∃ x, (x ∈ X.app σ) ∧ y ≤ quotMkAtom η ((Tm E ℓ).map σ.op name) x}
    lower' := fun {_ _} hyz => fun ⟨x, hx, hz⟩ => ⟨x, hx, hyz.trans hz⟩ }
  natural σ₁ σ₂ y := fun ⟨x, hx, hy⟩ =>
    ⟨reindex σ₂ x, X.natural σ₁ σ₂ x hx, by simpa using Le.reindex σ₂ hy⟩
  bottom σ := ⟨⊥, X.bottom σ, bot_le⟩

@[simp] theorem mem_quotMk {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁) (X : RawValue Γ₁)
    (σ : Γ₂ ⟶ Γ₁) (y : CoherentShape Γ₂) :
    (y ∈ (quotMk η name X).app σ) ↔
      ∃ x, (x ∈ X.app σ) ∧ y ≤ quotMkAtom η ((Tm E ℓ).map σ.op name) x := Iff.rfl

theorem quotMk_mono {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    {X Y : RawValue Γ₁} (h : X ≤ Y) : quotMk η name X ≤ quotMk η name Y :=
  fun σ _ ⟨x, hx, hy⟩ => ⟨x, h σ x hx, hy⟩

@[simp] theorem pullback_quotMk {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    (X : RawValue Γ₁) (σ₁ : Γ₂ ⟶ Γ₁) :
    (quotMk η name X).pullback σ₁ = quotMk η ((Tm E ℓ).map σ₁.op name) (X.pullback σ₁) := by
  ext Γ₃ σ₂ y
  simp

theorem quotMk_isDirected {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    {X : RawValue Γ₁} (hX : X.IsDirected) : (quotMk η name X).IsDirected := by
  intro Γ₂ σ a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
  have ⟨z, hz, hxz, hyz⟩ := hX σ hx hy
  exact ⟨quotMkAtom η _ z, ⟨z, hz, le_rfl⟩, ha.trans (.quotMk hxz), hb.trans (.quotMk hyz)⟩

noncomputable def quotProjection {qr : QuotRule} (η : Head ζ (.quot qr)) (X : RawValue Γ₁) : RawValue Γ₁ :=
  X.map (.ofNatTrans (quotHom E ℓ η))

@[simp] theorem mem_quotProjection {qr : QuotRule} (η : Head ζ (.quot qr)) (X : RawValue Γ₁)
    (σ : Γ₂ ⟶ Γ₁) (y : CoherentShape Γ₂) :
    (y ∈ (X.quotProjection η).app σ) ↔ ∃ x, (x ∈ X.app σ) ∧ y ≤ quotMap η x :=
  ΩLower.mem_map (.ofNatTrans (quotHom E ℓ η)) X σ y

theorem quotProjection_le {qr : QuotRule} (η : Head ζ (.quot qr)) (X : RawValue Γ₁) : X.quotProjection η ≤ X := by
  intro Γ₂ σ y hy
  have ⟨x, hx, hy⟩ := (mem_quotProjection η X σ y).mp hy
  exact (X.app σ).lower (hy.trans (quotMap_le η x)) hx

@[simp] theorem pullback_quotProjection {qr : QuotRule} (η : Head ζ (.quot qr)) (X : RawValue Γ₁) (σ : Γ₂ ⟶ Γ₁) :
    (X.quotProjection η).pullback σ = quotProjection η (X.pullback σ) :=
  ΩLower.pullback_map (.ofNatTrans (quotHom E ℓ η)) X σ

@[simp] theorem quotProjection_idempotent {qr : QuotRule} (η : Head ζ (.quot qr)) (X : RawValue Γ₁) :
    (X.quotProjection η).quotProjection η = X.quotProjection η := by
  unfold quotProjection
  rw [ΩLower.map_map]
  congr 1
  ext Γ₂ σ x
  exact quotMap_idempotent η x

@[simp] theorem quotProjection_quotMk {qr : QuotRule} (η : Head ζ (.quot qr)) (name : Tm_ Γ₁)
    (X : RawValue Γ₁) : (quotMk η name X).quotProjection η = quotMk η name X := by
  apply le_antisymm
  · exact quotProjection_le η (quotMk η name X)
  intro Γ₂ σ y ⟨x, hx, hy⟩
  rw [mem_quotProjection]
  exact ⟨quotMkAtom η _ x, ⟨x, hx, le_rfl⟩, by simpa using hy⟩

end RawValue

noncomputable def quotIdeal {qr : QuotRule} (η : Head ζ (.quot qr)) (X : Domain Γ₁) : Domain Γ₁ :=
  ⟨RawValue.quotProjection η X.val, ΩLower.IsDirected.map _ X.property⟩

theorem quotIdeal_idempotent {qr : QuotRule} (η : Head ζ (.quot qr)) (X : Domain Γ₁) :
    quotIdeal η (quotIdeal η X) = quotIdeal η X :=
  Subtype.val_injective (RawValue.quotProjection_idempotent η X.val)

@[simp] theorem quotIdeal_bottom {qr : QuotRule} (η : Head ζ (.quot qr)) : quotIdeal η (⊥ : Domain Γ₁) = ⊥ :=
  le_antisymm (fun _ => RawValue.quotProjection_le η _) (@bot_le (Domain Γ₁) _ _ _)

@[simp] theorem quotIdeal_principal {qr : QuotRule} (η : Head ζ (.quot qr)) (x : CoherentShape Γ₁) :
    quotIdeal η (principalIdeal x) = principalIdeal (quotMap η x) :=
  Subtype.val_injective (ΩLower.map_principal (.ofNatTrans (quotHom E ℓ η)) x)

theorem quotIdeal_mono {qr : QuotRule} (η : Head ζ (.quot qr)) {X Y : Domain Γ₁} (h : X ≤ Y) :
    quotIdeal η X ≤ quotIdeal η Y :=
  fun σ _ ⟨x, hx, hy⟩ => ⟨x, h σ x hx, hy⟩

noncomputable def quotAction {qr : QuotRule} (η : Head ζ (.quot qr)) : IdealAction Γ₁ where
  val.app _ _ := Preord.ofHom ⟨quotIdeal η, fun _ _ h => quotIdeal_mono η h⟩
  val.naturality σ _ := Preord.ext fun X =>
    Subtype.val_injective (RawValue.pullback_quotProjection η X.val σ.unop).symm
  property _ _ _ _ := fun ⟨x, hx, hy⟩ => ⟨x, hx, x, by simp, hy⟩

noncomputable def quotCodeAction (code : QuotCode Γ₁) : IdealAction Γ₁ :=
  match code.resultLevel.rel with
  | true => quotAction code.η
  | false => .bottom

end Metalean.CoherentShape
