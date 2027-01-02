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

/-- Elaborates `t` and, if that throws, logs the holes written in it that are still open. -/
elab "holes% " t:term : term => do
  let outer := (← get).mvarErrorInfos.length
  try
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    return e
  catch _ =>
    let infos := (← get).mvarErrorInfos
    for info in (infos.take (infos.length - outer)).reverse do
      if (info.kind matches .hole) && (info.ref.getHeadInfo matches .original ..) then
        unless (← getMVars (mkMVar info.mvarId)).isEmpty do info.mvarId.withContext <| info.logError none
    logInfo "stuck"
    mkSorry (← mkFreshTypeMVar) true

class Choice (α : Type) (β : outParam Type) where
  x : α
instance : Choice (List Nat) Nat := ⟨[]⟩
structure Size where
  n : Type
def use (s : Size) {β : Type} [Choice (List s.n) β] : IO Unit := pure ()

/-- The pending tactics of `e`, which it takes off the lists. -/
def takeTactics (e : Expr) : TermElabM (Array MVarId) := do
  let mut taken := #[]
  for hole in ← getMVars e do
    if let some { kind := .tactic .., .. } ← getSyntheticMVarDecl? hole then
      modify fun s => { s with pendingMVars := s.pendingMVars.erase hole, syntheticMVars := s.syntheticMVars.erase hole }
      taken := taken.push hole
  return taken

/-- Takes the tactics of `t` off the list twice, the second time after going back to the state before the first. -/
elab "twice% " t:term : term <= expected => do
  let e ← elabTerm t expected
  let s ← Term.saveState
  discard <| takeTactics e
  synthesizeSyntheticMVarsNoPostponing
  s.restore
  let taken ← takeTactics e
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"took {taken.size}, assigned: {← taken.mapM (·.isAssigned)}"
  for hole in taken do hole.admit
  return e

/-- Goes back to the state with the tactics of `t` on the list, which then run. -/
elab "back% " t:term : term <= expected => do
  let e ← elabTerm t expected
  let s ← Term.saveState
  let taken ← takeTactics e
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"assigned: {← taken.mapM (·.isAssigned)}"
  s.restore
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"assigned: {← taken.mapM (·.isAssigned)}"
  return e

/-- Runs `u` instead of each pending tactic of `t`, under the same metavariable. -/
elab "instead% " t:term " by " u:tacticSeq : term <= expected => do
  let e ← elabTerm t expected
  for hole in ← getMVars e do
    if let some decl@{ kind := .tactic _ ctx kind delay, .. } ← getSyntheticMVarDecl? hole then
      let code ← `(by $u)
      modify fun s => { s with syntheticMVars := s.syntheticMVars.insert hole { decl with kind := .tactic code ctx kind delay } }
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"{← instantiateMVars e}"
  return e

/-- Synthesizes in a term state of its own first, then in the one with the tactics of `t`. -/
elab "apart% " t:term : term <= expected => do
  let e ← elabTerm t expected
  let holes ← getMVars e
  TermElabM.run' synthesizeSyntheticMVarsNoPostponing
  logInfo m!"assigned: {← holes.mapM (·.isAssigned)}, pending: {(← get).pendingMVars.length}"
  let inner ← withSynthesize <| elabTermEnsuringType (← `(by exact rfl)) (← mkEq (mkNatLit 2) (mkNatLit 2))
  logInfo m!"{inner.hasExprMVar}, assigned: {← holes.mapM (·.isAssigned)}, pending: {(← get).pendingMVars.length}"
  synthesizeSyntheticMVarsNoPostponing
  logInfo m!"assigned: {← holes.mapM (·.isAssigned)}"
  return e

/-- Returns with the tactics of `t` off the list and their goals assigned. -/
elab "leave% " t:term " by " v:term : term <= expected => do
  let e ← elabTerm t expected
  let v ← elabTermAndSynthesize v none
  for hole in ← takeTactics e do hole.assign v
  return e

/-- Returns with the tactics of `t` still pending. -/
elab "pass% " t:term : term <= expected => elabTerm t expected
