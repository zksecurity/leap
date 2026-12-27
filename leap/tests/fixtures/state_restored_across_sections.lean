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
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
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

/-! The same when the scopes that go back are changed first: the environment tells which section they are. -/

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  let s ← get
  elabCommand (← `(end))
  set s
  modifyScope fun sc => { sc with isNoncomputable := true }
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  set s
  modifyScope fun sc => { sc with isNoncomputable := true }
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  set { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
run_cmd do
  let s ← get
  elabCommand (← `(end))
  set { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
/-- info: one -/
#guard_msgs in
#synth Mark
end

/-! A section that Lean code opens itself keeps its local instances when its scope is changed. -/
section
/-- info: two -/
#guard_msgs in
run_cmd do
  withNamespace `Inner do
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    modifyScope fun sc => { sc with isNoncomputable := true }
    elabCommand (← `(#synth Mark))
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Mark
end

/-! The local instances are those of the environment, whatever list of scopes a state has with it, and however that list
was changed. -/

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  let s ← get
  let copy := { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  set copy
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  modifyScope fun sc => { sc with isNoncomputable := true }
  let s ← get
  modifyScope fun sc => { sc with isNoncomputable := false }
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  set s
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

/-- info: one -/
#guard_msgs in
run_cmd do
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  let s ← get
  let copy := { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  set copy
  elabCommand (← `(#synth Mark))
/-- info: one -/
#guard_msgs in
#synth Mark
end

/--
info: one
---
info: two
-/
#guard_msgs in
run_cmd do
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  let t ← get
  set { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
  elabCommand (← `(#synth Mark))
  set { t with messages := (← get).messages }
  modifyScope fun sc => { sc with isNoncomputable := true }
  elabCommand (← `(#synth Mark))
/-- info: two -/
#guard_msgs in
#synth Mark
end

section
/--
info: one
---
info: two
-/
#guard_msgs in
run_cmd do
  let z ← get
  elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  let s ← get
  set z
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  let t ← get
  elabCommand (← `(end))
  set s
  modifyScope fun sc => { sc with isNoncomputable := true }
  elabCommand (← `(#synth Mark))
  set { t with messages := (← get).messages }
  modifyScope fun sc => { sc with isNoncomputable := true }
  elabCommand (← `(#synth Mark))
/-- info: two -/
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
  setEnv s.env
  elabCommand (← `(#synth Mark))
  setEnv t.env
  elabCommand (← `(#synth Mark))
/-- info: two -/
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
  set { s with scopes := t.scopes }
  elabCommand (← `(#synth Mark))
  set { t with messages := (← get).messages }
  elabCommand (← `(#synth Mark))
/-- info: two -/
#guard_msgs in
#synth Mark
end

section
attribute [local instance] one
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  setEnv s.env
/-- info: one -/
#guard_msgs in
#synth Mark
end

/-! A copy of the state in a run of its own, and a section that such a run leaves open. -/

section
attribute [local instance] one
/--
info: one
---
info: two
-/
#guard_msgs in
run_cmd do
  let (_, s) ← liftCoreM <| liftExcept <| ← ((do
    elabCommand (← `(end))
    elabCommand (← `(section))
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))) : CommandElabM Unit) |>.run (← read) |>.run (← get) |>.toBaseIO
  elabCommand (← `(#synth Mark))
  setEnv s.env
  elabCommand (← `(#synth Mark))
end

/-! Scopes that Lean code opens itself: another one of the same name is another scope. -/

/--
info: one
---
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    elabCommand (← `(#synth Mark))
  withNamespace `A do
    elabCommand (← `(#synth Mark))
/--
info: one
---
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_cmd do
  withNamespace `A do
    withNamespace `B do
      elabCommand (← `(attribute [local instance] $(mkIdent `one)))
      modifyScope fun sc => { sc with isNoncomputable := true }
      elabCommand (← `(#synth Mark))
    elabCommand (← `(#synth Mark))
/-- info: in A: true -/
#guard_msgs in
run_cmd do
  let found : CommandElabM Bool := liftTermElabM do return (← Meta.trySynthInstance (mkConst `Mark)) matches .some _
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    logInfo m!"in A: {← found}"
  if ← found then throwError "after A"
  withNamespace `A do if ← found then throwError "in the second A"

/-! The section that such a command goes back to is open once: nothing of it is left after its end. -/
section
attribute [local instance] one
run_cmd do
  let s ← get
  elabCommand (← `(end))
  set { s with scopes := s.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
end
run_cmd do
  withNamespace `A do elabCommand (← `(attribute [local instance] $(mkIdent `one)))
  if ← liftTermElabM do return (← Meta.trySynthInstance (mkConst `Mark)) matches .some _ then throwError "after A"

/-! The environment tells which scope of Lean code's is open, whatever its header, its list and its state are: going back
to a state inside the scope, to its environment alone, and on a copy of the state. -/

/-- info: one -/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    let s ← get
    elabCommand (← `(#synth Mark))
    set s
    elabCommand (← `(#synth Mark))

/-- info: one -/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    let s ← get
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    set s
    elabCommand (← `(#synth Mark))

/-- info: one -/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    modifyScope fun sc => { sc with header := "Another" }
    elabCommand (← `(#synth Mark))

section
attribute [local instance] one
/--
info: two
---
info: one
-/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    let s ← get
    elabCommand (← `(open Nat))
    set s
    elabCommand (← `(#synth Mark))
  elabCommand (← `(#synth Mark))
end

/-- info: one -/
#guard_msgs in
run_cmd do
  let z ← get
  let s ← withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    get
  withNamespace `B do
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    setEnv s.env
    elabCommand (← `(#synth Mark))
  set { z with messages := (← get).messages }

/--
info: one
---
info: one
-/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    let (_, s) ← liftCoreM <| liftExcept <| ← ((do
      elabCommand (← `(#synth Mark))) : CommandElabM Unit) |>.run (← read) |>.run (← get) |>.toBaseIO
    set s
    elabCommand (← `(#synth Mark))

section
attribute [local instance] one
/--
info: one
---
info: two
---
info: one
-/
#guard_msgs in
run_cmd do
  let z ← get
  let copy := { z with scopes := z.scopes.map fun (sc : Scope) => { sc with isNoncomputable := true } }
  let (_, s) ← liftCoreM <| liftExcept <| ← ((do
    elabCommand (← `(#synth Mark))
    elabCommand (← `(end))
    elabCommand (← `(section))
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    elabCommand (← `(#synth Mark))) : CommandElabM Unit) |>.run (← read) |>.run copy |>.toBaseIO
  set { z with messages := s.messages }
  elabCommand (← `(#synth Mark))
end

/--
info: one
---
info: two
-/
#guard_msgs in
run_cmd do
  let base ← get
  let a ← withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    get
  elabCommand (← `(section A))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  let b ← get
  set a
  elabCommand (← `(#synth Mark))
  set { b with messages := (← get).messages }
  elabCommand (← `(#synth Mark))
  set { base with messages := (← get).messages }

/--
info: one
---
info: two
---
info: one
-/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    elabCommand (← `(section))
    elabCommand (← `(#synth Mark))
    elabCommand (← `(attribute [local instance] $(mkIdent `two)))
    elabCommand (← `(#synth Mark))
    elabCommand (← `(end))
    elabCommand (← `(#synth Mark))

/-- info: one -/
#guard_msgs in
run_cmd do
  withNamespace `A do
    elabCommand (← `(section))
    elabCommand (← `(attribute [local instance] $(mkIdent `one)))
    let s ← get
    elabCommand (← `(end))
    set s
    elabCommand (← `(#synth Mark))
    elabCommand (← `(end))

section
attribute [local instance] one
/-- info: one -/
#guard_msgs in
run_cmd do
  let s ← get
  elabCommand (← `(end))
  elabCommand (← `(section))
  elabCommand (← `(attribute [local instance] $(mkIdent `two)))
  elabCommand (← `(section))
  set { s with scopes := (← get).scopes }
  elabCommand (← `(#synth Mark))
  set { s with messages := (← get).messages }
end

/-! A section that a command opens and leaves open is open in the environment alone. The next `end` closes that one there, so
the local instances of the section around it last until another `end`. -/

section
attribute [local instance] one
run_meta liftCommandElabM (elabCommand (← `(section)))
end
/-- info: one -/
#guard_msgs in #synth Mark
run_cmd Lean.popScope
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in #synth Mark

elab "open_section" : tactic => do liftCommandElabM (elabCommand (← `(section)))

@[instance_reducible] def three : Mark := ⟨3⟩

section
attribute [local instance] one
def opensSection : Nat := by open_section; exact 1
attribute [local instance] two
/-- info: two -/
#guard_msgs in #synth Mark
end
/-- info: one -/
#guard_msgs in #synth Mark
section
attribute [local instance] three
/-- info: three -/
#guard_msgs in #synth Mark
end
/-- info: one -/
#guard_msgs in #synth Mark

run_cmd Lean.popScope
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in #synth Mark

section A
attribute [local instance] one
section B
def opensNestedSection : Nat := by open_section; exact 1
attribute [local instance] two
/-- info: two -/
#guard_msgs in #synth Mark
end B
/-- info: one -/
#guard_msgs in #synth Mark
end A
/-- info: one -/
#guard_msgs in #synth Mark
run_cmd Lean.popScope
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in #synth Mark

/-! Scopes that Lean code opens in one command and closes in another. -/

section
attribute [local instance] one
run_cmd Lean.pushScope
attribute [local instance] two
/-- info: two -/
#guard_msgs in #synth Mark
run_cmd Lean.popScope
/-- info: one -/
#guard_msgs in #synth Mark
end
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in #synth Mark

/-! Lean code that goes back to a state from before an `end` closes the section itself: it is still open there for Lean's
extension states too. -/

section
attribute [local instance] one
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_cmd do
  let z ← get
  elabCommand (← `(end))
  set z
  Lean.popScope
  elabCommand (← `(#synth Mark))
  set { z with messages := (← get).messages }
/-- info: one -/
#guard_msgs in #synth Mark
end

section
attribute [local instance] one
/--
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_cmd do
  let z ← get
  elabCommand (← `(end))
  set z
  Lean.popScope
  Lean.pushScope
  elabCommand (← `(#synth Mark))
  set { z with messages := (← get).messages }
/-- info: one -/
#guard_msgs in #synth Mark
end

section
attribute [local instance] one
/--
info: one
---
error: failed to synthesize
  Mark

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_cmd do
  let z ← get
  elabCommand (← `(end))
  set z
  elabCommand (← `(#synth Mark))
  Lean.popScope
  Lean.pushScope
  elabCommand (← `(#synth Mark))
  set { z with messages := (← get).messages }
end

/-! The number of scopes that Lean's instances have, in each state. -/

/-- How many scopes `Lean.Meta.instanceExtension` has. -/
def scopesOfInstances : CommandElabM Nat := do
  return (Lean.Meta.instanceExtension.ext.getState (← getEnv)).stateStack.length
section
run_cmd do
  let z ← get
  let n ← scopesOfInstances
  elabCommand (← `(end))
  let ended ← get
  elabCommand (← `(section))
  elabCommand (← `(section))
  let opened ← get
  let mut seen := [← scopesOfInstances]
  for s in [z, ended, opened, z, opened] do
    set s
    seen := seen ++ [← scopesOfInstances]
  unless seen == [n + 1, n, n - 1, n + 1, n, n + 1] do throwError "{n}: {seen}"
  -- What a command does after going back stays.
  set z
  elabCommand (← `(section))
run_cmd do unless (← scopesOfInstances) == 3 do throwError "{← scopesOfInstances}"
end
end
run_cmd do unless (← scopesOfInstances) == 1 do throwError "{← scopesOfInstances}"

instance fallback : Mark := ⟨0⟩
section
attribute [local instance] one
run_cmd do
  let z ← get
  elabCommand (← `(end))
  set z
  Lean.popScope
  elabCommand (← `(def $(mkIdent `result) := Mark.n))
end
/-- info: 0 -/
#guard_msgs in #eval result
