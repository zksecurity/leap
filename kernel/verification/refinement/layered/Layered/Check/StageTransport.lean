import Layered.Check.FreshUniverse
import Layered.Session.ValidateKind

/-!
# ASCII string display byte helpers
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Session (bv joinBytes)

namespace Layered.Check

theorem ascii_of {s : String} (h : s.toList.all (fun c => decide (c.toNat < 128)) = true) :
    ∀ c ∈ s.toList, c.toNat < 128 := fun c hc => by
  simpa using List.all_eq_true.mp h c hc

theorem bv_lit {s : String} {nm : Lean.Name} (hl : s.length ≤ 1000) (ha : ∀ c ∈ s.toList, c.toNat < 128)
    (hj : joinBytes nm = s.toList.map Char.toNat) : bv (toStr s) = joinBytes nm := by
  rw [bv, toStr_ascii (lit_fits _ hl) ha, hj]

end Layered.Check
