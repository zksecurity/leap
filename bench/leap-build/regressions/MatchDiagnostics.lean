/-! Where the diagnostics of a `match` and of the tactic `if` are, and that each branch has its own. -/

/--
@ +1:44...45
warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
@ +1:51...53
warning: Variable name `h2` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h2

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs (positions := true) in
def unusedInTerm (a b : Nat) : Nat := match h : a, h2 : b with
  | 0, _ => 1
  | n+1, _ => n

/--
@ +2:8...9
warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs (positions := true) in
def unusedInDo (a : Nat) : Option Nat := do
  match h : a with
  | 0 => return 1
  | n+1 => return n

/--
@ +3:4...5
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs (positions := true) in
def used (a : Nat) : Fin (a + 1) := match h : a with
  | 0 => 0
  | n+1 => ⟨a, h ▸ Nat.lt_succ_self _⟩

/--
@ +3:10...+5:13
error: unsolved goals
n : Nat
⊢ 0 = 5
---
@ +3:10...+5:13
error: unsolved goals
n : Nat
⊢ 1 = 5
---
@ +5:10...13
error: Unknown identifier `foo`
-/
#guard_msgs (positions := true) in
example (n : Nat) : n = 5 := by
  match n with
  | 0 | 1 => skip
  | _ =>
    exact foo

/--
@ +3:11...18
error: unsolved goals
l : List Nat
h : l.length = 1
x : Nat
x✝ : [x].length = 1
hl : l = [x]
⊢ ∃ x_1, [x] = [x_1]
-/
#guard_msgs (positions := true) in
example (l : List Nat) (h : l.length = 1) : ∃ x, l = [x] := by
  match hl : l, h with
  | [x], _ => skip

/--
@ +2:15...24
error: unsolved goals
n : Nat
h : n = 0
⊢ n = 5
---
@ +2:25...34
error: unsolved goals
n : Nat
h : ¬n = 0
⊢ n = 5
-/
#guard_msgs (positions := true) in
example (n : Nat) : n = 5 := by
  if h : n = 0 then skip else skip

/--
@ +3:10...13
error: Unknown identifier `foo`
---
@ +4:2...+5:8
error: unsolved goals
n : Nat
h✝ : ¬n = 0
⊢ n = 5
-/
#guard_msgs (positions := true) in
example (n : Nat) : n = 5 := by
  if n = 0 then
    exact foo
  else
    skip
