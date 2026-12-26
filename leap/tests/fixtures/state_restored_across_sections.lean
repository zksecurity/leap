import Lean
open Lean Elab Command

/-! A command that closes a section and goes back to an earlier state has the section's local instances again. -/

class Mark where n : Nat
@[instance_reducible] def one : Mark := ⟨1⟩
@[instance_reducible] def two : Mark := ⟨2⟩

section
attribute [local instance] one
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  set s
/-- info: one -/
#guard_msgs in
#synth Mark
end
#guard_msgs (drop error) in
#synth Mark

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  let s ← get
  elabCommand (← `(end))
  set s
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
run_cmd do
  elabCommand (← `(open Nat))
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  set s
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
/--
info: one
---
info: two
-/
#guard_msgs in
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  let t ← get
  set s
  elabCommand (← `(#synth Mark))
  set { t with messages := (← get).messages }
  elabCommand (← `(#synth Mark))
  set { s with messages := (← get).messages }
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
run_cmd do
  elabCommand (← `(end))
  elabCommand (← `(section))
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Mark
end
