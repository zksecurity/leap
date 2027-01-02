import Lean
open Lean Meta Elab Term

theorem auto (n : Nat) (h : n = n := by rfl) : n = n := h

structure Auto where
  n : Nat
  h : n = n := by rfl

def kindOf : SyntheticMVarKind → String
  | .typeClass .. => "instance" | .coe .. => "coercion" | .postponed .. => "postponed"
  | .tactic _ ctx kind _ => s!"tactic{match kind with | .term => "" | .autoParam n => s!" for {n}" | .fieldAutoParam f s => s!" for {f} of {s}"}, open {ctx.openDecls.length}, in {ctx.declName?}"

/-- Logs what of `t` is pending, as Lean code sees it. -/
elab "pending% " t:term : term <= expected => do
  let before := (← get).pendingMVars
  let e ← elabTerm t expected
  let s ← get
  let new := s.pendingMVars.take (s.pendingMVars.length - before.length)
  logInfo m!"{new.reverse.map fun m => (s.syntheticMVars.get? m).elim "unknown" (kindOf ·.kind)}"
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"{(← get).pendingMVars.length == before.length}"
  return e

/-- Takes the tactics of `t` off the list and assigns their goals with `v`, then lets the elaborator finish. -/
elab "solved% " t:term " by " v:term : term <= expected => do
  let e ← elabTerm t expected
  let v ← elabTermAndSynthesize v none
  let mut taken := 0
  for hole in ← getMVars e do
    if let some decl ← getSyntheticMVarDecl? hole then
      if decl.kind matches .tactic .. then
        modify fun s => { s with pendingMVars := s.pendingMVars.erase hole, syntheticMVars := s.syntheticMVars.erase hole }
        hole.setKind .natural
        unless ← isDefEq (mkMVar hole) v do throwError "not assigned"
        taken := taken + 1
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"took {taken}"
  return e

/-- Takes the tactics of `t` off the list and puts them back. -/
elab "again% " t:term : term <= expected => do
  let e ← elabTerm t expected
  let mut taken := #[]
  for hole in ← getMVars e do
    if let some decl ← getSyntheticMVarDecl? hole then
      if decl.kind matches .tactic .. then
        modify fun s => { s with pendingMVars := s.pendingMVars.erase hole, syntheticMVars := s.syntheticMVars.erase hole }
        taken := taken.push (hole, decl)
  synthesizeSyntheticMVarsNoPostponing
  for (hole, decl) in taken do
    logInfo m!"assigned: {← hole.isAssigned}"
    registerSyntheticMVar decl.stx hole decl.kind
  synthesizeSyntheticMVarsNoPostponing
  return e
