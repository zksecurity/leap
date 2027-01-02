module
import CompPoly.Bivariate.CMvEquiv
meta import CompPoly.Bivariate.CMvEquiv

/-! An importer sees what was replayed as if it had been declared there. -/

theorem usesShown : shown + 0 = shown := rfl
theorem usesKept : shown = 3 := (kept _).symm.trans usesHidden
/--
info: theorem usesHidden : shown = 3 :=
<not imported>
-/
#guard_msgs in
#print usesHidden
/--
info: def matching : Nat → Nat :=
<not imported>
-/
#guard_msgs in
#print matching
/--
info: def shown : Nat :=
matching 4
-/
#guard_msgs in
#print shown
/-- info: 'usesAssumed' depends on axioms: [assumed] -/
#guard_msgs in
#print axioms usesAssumed
/-- info: '_private.CompPoly.0.usesKept' does not depend on any axioms -/
#guard_msgs in
#print axioms usesKept
/-- info: 7 -/
#guard_msgs in
#eval matching 8
