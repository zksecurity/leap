module

public import Lean.Elab.Command

/-! Syntax of the project's own, whose tokens, kinds and parsers importers take up. -/

public section

namespace Interface

declare_syntax_cat outcome

syntax "done " term : outcome
syntax "again " "(" outcome ")" ("times " num)? : outcome
syntax (name := outcomeTerm) "outcome% " outcome : term

macro_rules
  | `(outcome% done $t) => `(some $t)
  | `(outcome% again ($o)) => `(outcome% $o)
  | `(outcome% again ($o) times $_) => `(outcome% $o)

infixl:65 " ⊞ " => Nat.add
notation:max "⟪" x "⟫" => (x, x)
scoped syntax "pair! " term : term
scoped macro_rules | `(pair! $t) => `(($t, $t))

macro "close_it" : tactic => `(tactic| first | rfl | omega)

example : outcome% again (done 3) times 2 = some 3 := rfl

theorem two_two : 2 ⊞ 2 = 4 := by close_it

end Interface
