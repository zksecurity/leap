import Lean

open Lean Elab Command

/-! A command under `#guard_msgs in` is a top-level command of its own: its names are in a quotation context of its own,
whose macro scopes start afresh, and the command around it goes on in its own context. -/

/-- The quotation context, by its place among those with the same source, and the next macro scope. -/
elab "scope" : command => do
  let some (.str (.num _ idx) "_hygCtx") := (← read).quotContext? | throwError "no quotation context"
  let first := (hash "scope").toUInt32.toNat
  logInfo m!"{if idx < first + 10 && first ≤ idx then s!"scope #{idx - first}" else "another"}, {← withFreshMacroScope getCurrMacroScope}"

macro "auxiliary" : command => `(def aux := 1)

/-- The hygienic constants of the file, with the macro scopes of their names. -/
elab "auxiliaries" : command => do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `aux)
  logInfo m!"{names.length} constants, {names.eraseDups.length} names, {names.map fun n => (extractMacroScopes n).scopes}"

/--
info: scope #0, 3
-/
#guard_msgs in
scope

/--
info: scope #1, 3
-/
#guard_msgs in
scope

#guard_msgs in
/-- info: scope #2, 3 -/
#guard_msgs in
scope

/--
info: another, 9
-/
#guard_msgs in
set_option pp.all true in
scope

-- Two commands of the same source: their constants do not clash.
#guard_msgs in
auxiliary
#guard_msgs in
auxiliary
auxiliary

/--
info: 3 constants, 3 names, [[3], [3], [3]]
-/
#guard_msgs in
auxiliaries

#guard_msgs in
theorem guarded (p : Nat × Nat) : p = p := by
  have := p
  rfl
