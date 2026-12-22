/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Level.Quot.Order

@[expose] public section

namespace Metalean

instance instDecidableForallParam {ℓ : Nat} (p : Param ℓ → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) := inferInstanceAs (Decidable (∀ x : Fin ℓ, p x))

namespace Ctor

variable {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested}

instance instDecidableEligible (ctor : Ctor ζ ι s csig)
    (l : Level ι.nlevels) : Decidable (ctor.Eligible l) :=
  decidable_of_iff
    ((∀ f, (ctor.ordinary f).level ≤ l ∨
      ∃ i, (ctor.targetIndices i).isVar = some (ι.nparams + f.val)) ∧
    ∀ _ : Fin csig.nrecFields, l = .zero)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.ordinary, h.recursive⟩⟩

end Ctor

namespace Inductive

variable {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)

instance LevelOK.instDecidable (l : Level ι.nlevels) : Decidable (I.LevelOK l) := by
  unfold Inductive.LevelOK
  infer_instance

/-- The legacy export convention permits ordinary fields that are uniformly
proof-valued or recoverable from indices. It determines recursor arity. -/
def LegacySubsingleton : Prop :=
  ι.nnested = 0 ∧ (∀ s, ∀ c c' : Fin (ι.nctors s), c = c') ∧
    ∀ s c, (∀ f, ((I.ctors s c).ordinary f).level = .zero ∨
      ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      ∀ _ : Fin (ι.ctors s c).nrecFields, I.level = .zero

instance LegacySubsingleton.instDecidable : Decidable I.LegacySubsingleton := by
  unfold LegacySubsingleton
  infer_instance

theorem LegacySubsingleton.subsingleton {I : Inductive ζ ι}
    (h : I.LegacySubsingleton) : I.Subsingleton :=
  .intro h.1 h.2.1 fun s c => .of_zero_or_index (h.2.2 s c).1 (h.2.2 s c).2

instance Subsingleton.instDecidable : Decidable I.Subsingleton :=
  decidable_of_iff
    (ι.nnested = 0 ∧ (∀ s, ∀ c c' : Fin (ι.nctors s), c = c') ∧
      ∀ s c, (I.ctors s c).Eligible I.level)
    ⟨fun h => .intro h.1 h.2.1 h.2.2, fun h => ⟨h.no_nested, h.unique, h.eligible⟩⟩

instance LargeElim.instDecidable : Decidable I.LargeElim := by
  unfold LargeElim
  infer_instance

instance IsStructure.instDecidable (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Decidable (I.IsStructure s c) :=
  decidable_of_iff
    ((∀ other : Fin (ι.nctors s), other = c) ∧
      (∀ _ : Fin (ι.nindices s), False) ∧
      (∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')), ∀ _ : Fin (ι.ctors s' c').nrecFields, False) ∧
      ι.nnested = 0 ∧
      ∀ f : Fin (ι.ctors s c).nfields,
        ((I.ctors s c).ordinary f).level ≤ Level.imax ((I.ctors s c).ordinary f).level I.level)
    ⟨fun ⟨hc, hi, hf, hn, hp⟩ =>
      { ctor_unique := hc, no_indices := ⟨hi⟩,
        no_recursive := fun s' c' => ⟨hf s' c'⟩, no_nested := hn, projectable := hp },
      fun h => ⟨h.ctor_unique, h.no_indices.elim, fun s' c' => (h.no_recursive s' c').elim,
        h.no_nested, h.projectable⟩⟩

instance RecAllowed.instDecidable {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    Decidable (I.RecAllowed ls l) := by
  unfold Inductive.RecAllowed
  infer_instance

end Inductive

end Metalean
