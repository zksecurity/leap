import Layered.Check.CtorFieldsWF
import Layered.Check.SuppliedRecs

/-!
# Masked-World Projections and Known-Name Transport

Projection lemmas for `maskWorld` fields and transport of `GenKnownMatch` across equal known-name tables.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement (fixedSpellings arenaCell termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

@[simp] theorem maskWorld_natOp (W : World) (S : U32 → Bool) : (maskWorld W S).natOp = W.natOp := rfl
@[simp] theorem maskWorld_authorized (W : World) (S : U32 → Bool) :
    (maskWorld W S).authorized = W.authorized := rfl
@[simp] theorem maskWorld_known (W : World) (S : U32 → Bool) : (maskWorld W S).known = W.known := rfl

theorem genKnownMatch_of_known {W W' : World} {g : GenContextC} (h : W'.known = W.known)
    (hk : GenKnownMatch W g) : GenKnownMatch W' g :=
  ⟨by rw [h]; exact hk.nat, by rw [h]; exact hk.nat_zero, by rw [h]; exact hk.nat_succ,
    by rw [h]; exact hk.string, by rw [h]; exact hk.string_of_list, by rw [h]; exact hk.char_,
    by rw [h]; exact hk.char_of_nat, by rw [h]; exact hk.list, by rw [h]; exact hk.list_nil,
    by rw [h]; exact hk.list_cons, by rw [h]; exact hk.array, by rw [h]; exact hk.array_mk,
    by rw [h]; exact hk.byte_array, by rw [h]; exact hk.byte_array_mk, by rw [h]; exact hk.uint8,
    by rw [h]; exact hk.uint8_of_nat, by rw [h]; exact hk.bool_true, by rw [h]; exact hk.bool_false,
    by rw [h]; exact hk.eager_reduce, by rw [h]; exact hk.and_⟩

end Layered.Check
