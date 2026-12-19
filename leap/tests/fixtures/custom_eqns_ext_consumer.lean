module

public meta import CompPoly.Bivariate.Bytes
public meta import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Bytes.Bias

public section

add_eqns_tag "downstream-string-entry"

check_eqns_tags

theorem use_custom_eqn_rw (n : Nat) : myCustomFn n = 1 + n := by
  rw [myCustomFn]

theorem use_custom_eqn_simp (n : Nat) : myCustomFn n = 1 + n := by
  simp [myCustomFn]
