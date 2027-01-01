module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-! Simp sets of the project's own. -/

public section

/-- One simp set. -/
register_simp_attr first_set
/-- Another one. -/
register_simp_attr second_set
