module

/-! The first expansion of a macro of a module the environment has no recorded use of records one (Lean's
`recordExtraModUseFromDecl` after `liftMacroM`), which as a `modifyEnv` in `MetaM` drops the instance cache: an
instance the header synthesized is synthesized again in the body, its lambda taking the body's binder name. -/

universe u v

class ExtraModUseMS (α : Type u) where
  x : Nat

@[instance_reducible] def ExtraModUseMS.pi {ι : Type u} {X : ι → Type v} [_m : ∀ a, ExtraModUseMS (X a)] :
    ExtraModUseMS (∀ i, X i) := ⟨0⟩

@[instance_reducible] def extraModUseCyl {ι : Type u} {X : ι → Type v} [_m : ∀ i, ExtraModUseMS (X i)]
    (Δ : List ι) : ExtraModUseMS (∀ i, X i) := ⟨Δ.length⟩

structure ExtraModUseFilt (Ω : Type u) (m : ExtraModUseMS Ω) where
  seq : Nat → ExtraModUseMS Ω

variable {Ω : Type u} {m : ExtraModUseMS Ω} {α : Type v}

def extraModUseCe : ExtraModUseFilt (α → Ω) (.pi (X := fun _ : α ↦ Ω)) where
  seq _ := extraModUseCyl []

/--
info: private def extraModUseCe.{u, v} : {Ω : Type u} →
  {m : ExtraModUseMS Ω} → {α : Type v} → ExtraModUseFilt (α → Ω) (@ExtraModUseMS.pi α (fun x => Ω) fun a => m) :=
fun {Ω} {m} {α} =>
  @ExtraModUseFilt.mk (α → Ω) (@ExtraModUseMS.pi α (fun x => Ω) fun a => m) fun x =>
    @extraModUseCyl α (fun a => Ω) (fun i => m) (@List.nil α)
-/
#guard_msgs in
set_option pp.explicit true in
#print extraModUseCe
