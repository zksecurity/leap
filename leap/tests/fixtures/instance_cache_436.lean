/- Lean 4.36 uses a single persistent `SynthInstanceCache` tier keyed by all local instances and
cleared whenever `env.trackedGen` changes (any instance or unification-hint registration). -/
class BaseRel (α : Type) where
  rel : α → α → Prop

class ExtRel (α : Type) extends BaseRel α

class EqDec (α : Type) : Prop

class Other (α : Type) : Prop

instance piExtRel {ι : Type} {π : ι → Type} [∀ i, ExtRel (π i)] : ExtRel (∀ i, π i) where
  rel _ _ := True

-- Control: with identical local instances and no tracked-gen change, the persistent cache hits.
theorem withBaseLocal {ι : Type} {π : ι → Type} [∀ i, ExtRel (π i)] (f g : ∀ i, π i) :
    BaseRel.rel f g → True := fun _ => trivial

theorem withSameLocal {ι : Type} {π : ι → Type} [∀ a, ExtRel (π a)] (f g : ∀ a, π a) :
    BaseRel.rel f g → True := fun _ => trivial

/--
info: @withSameLocal : ∀ {ι : Type} {π : ι → Type} [inst : (a : ι) → ExtRel (π a)] (f g : (a : ι) → π a),
  @BaseRel.rel ((a : ι) → π a) (@ExtRel.toBaseRel ((i : ι) → π i) (@piExtRel ι π inst)) f g → True
-/
#guard_msgs in
set_option pp.all true in
#check @withSameLocal

-- 1. An extra unrelated local instance misses the persistent cache in Lean 4.36.
theorem withExtraLocal {ι : Type} {π : ι → Type} [∀ a, ExtRel (π a)] [EqDec ι] (f g : ∀ a, π a) :
    BaseRel.rel f g → True := fun _ => trivial

/--
info: @withExtraLocal : ∀ {ι : Type} {π : ι → Type} [inst : (a : ι) → ExtRel (π a)] [EqDec ι] (f g : (a : ι) → π a),
  @BaseRel.rel ((a : ι) → π a) (@ExtRel.toBaseRel ((a : ι) → π a) (@piExtRel ι π inst)) f g → True
-/
#guard_msgs in
set_option pp.all true in
#check @withExtraLocal

-- 2. Registering an unrelated global instance bumps `env.trackedGen` and clears the persistent cache.
theorem beforeUnrelatedInstance {ι : Type} {π : ι → Type} [∀ i, ExtRel (π i)] (f g : ∀ i, π i) :
    BaseRel.rel f g → True := fun _ => trivial

instance otherNat : Other Nat := ⟨⟩

theorem afterUnrelatedInstance {ι : Type} {π : ι → Type} [∀ a, ExtRel (π a)] (f g : ∀ a, π a) :
    BaseRel.rel f g → True := fun _ => trivial

/--
info: @afterUnrelatedInstance : ∀ {ι : Type} {π : ι → Type} [inst : (a : ι) → ExtRel (π a)] (f g : (a : ι) → π a),
  @BaseRel.rel ((a : ι) → π a) (@ExtRel.toBaseRel ((a : ι) → π a) (@piExtRel ι π inst)) f g → True
-/
#guard_msgs in
set_option pp.all true in
#check @afterUnrelatedInstance

-- 3. Registering an unrelated unification hint also bumps `env.trackedGen` and clears the cache.
theorem beforeUnrelatedHint {ι : Type} {π : ι → Type} [∀ i, ExtRel (π i)] (f g : ∀ i, π i) :
    BaseRel.rel f g → True := fun _ => trivial

def aliasNat : Type := Nat
unif_hint aliasHint (x : Type) where
  x =?= aliasNat |- x =?= Nat

theorem afterUnrelatedHint {ι : Type} {π : ι → Type} [∀ b, ExtRel (π b)] (f g : ∀ b, π b) :
    BaseRel.rel f g → True := fun _ => trivial

/--
info: @afterUnrelatedHint : ∀ {ι : Type} {π : ι → Type} [inst : (b : ι) → ExtRel (π b)] (f g : (b : ι) → π b),
  @BaseRel.rel ((b : ι) → π b) (@ExtRel.toBaseRel ((b : ι) → π b) (@piExtRel ι π inst)) f g → True
-/
#guard_msgs in
set_option pp.all true in
#check @afterUnrelatedHint
