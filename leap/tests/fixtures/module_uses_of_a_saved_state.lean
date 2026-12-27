import Lean

/-! A proof search goes on in the last of its saved states, whose environment has the module uses recorded in the states
it was made from. -/

open Lean Meta Elab Tactic

def simpRule (g : MVarId) : MetaM (List MVarId) := do
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simprocs := #[← Simp.getSimprocs])
  return r.elim [] fun (_, g) => [g]
def inState {α} (s : Meta.SavedState) (x : MetaM α) : MetaM α := do
  let initial ← saveState
  try s.restore; x finally initial.restore
def viaTactic (stx : TSyntax `tactic) (g : MVarId) : MetaM (List MVarId) := (Tactic.run g (evalTactic stx)).run'
def image (f : α → β) (s : α → Prop) : β → Prop := fun b => ∃ a, s a ∧ f a = b
def prod (s : α → Prop) (t : β → Prop) : α × β → Prop := fun p => s p.1 ∧ t p.2
@[simp] theorem image_iff (f : α → β) (s : α → Prop) (b : β) : image f s b ↔ ∃ a, s a ∧ f a = b := Iff.rfl
@[simp] theorem prod_iff (s : α → Prop) (t : β → Prop) (p : α × β) : prod s t p ↔ s p.1 ∧ t p.2 := Iff.rfl

def attempt {α} (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try some <$> x catch _ =>
    s.restore
    return none

/-- Rules run one after the other, each in the state and on a goal of an earlier one, like a proof search's. -/
def search (seed : Nat) (g : MVarId) : MetaM (Array String) := do
  let start ← saveState
  let mut states := #[(start, g)]
  let mut n := seed
  let mut log := #[]
  for _ in [0:24] do
    n := (n * 1103515245 + 12345) % 2147483648
    let k := n / 65536
    let i := states.size - 1 - (k % 3) % states.size
    let (s, g) := states[i]?.getD (start, g)
    let rule := k / 4 % 5
    let r : Option (List MVarId × Meta.SavedState) ← attempt <| inState s do
      let gs : List MVarId ← match rule with
        | 0 => simpRule g
        | 1 => viaTactic (← `(tactic| rfl)) g
        | 2 => g.constructor
        | 3 => (fun r => [r.2]) <$> g.intro1
        | _ => viaTactic (← `(tactic| simp_all)) g
      return (gs, ← saveState)
    log := log.push s!"{i}:{rule}:{(r.map (·.1.length)).getD 99}"
    if let some (gs, s) := r then
      for g in gs do states := states.push (s, g)
  (states.back?.getD (start, g)).1.restore
  return log

elab "search " k:num : tactic => liftMetaTactic fun g => do
  logInfo (" ".intercalate (← search k.getNat g).toList)
  for m in (← getMVars (mkMVar g)) do m.admit
  return []

/-- The uses of `modules` recorded in all branches, or in this one, oldest first, and how often each was recorded in a row. -/
unsafe def showUsesImpl (modules : List Name) (branch : Bool) : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let entries : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState (asyncMode := if branch then .local else .sync) env)).private
      let mut lines : Array (String × Nat) := #[]
      for e in entries do
        unless modules.contains e.module do continue
        let line := s!"{e.module} {e.isExported} {e.isMeta}"
        if let some (last, n) := lines.back? then
          if last == line then
            lines := lines.pop.push (line, n + 1)
            continue
        lines := lines.push (line, 1)
      logInfo ("\n".intercalate (lines.map fun (line, n) => s!"{n} {line}").toList)
@[implemented_by showUsesImpl] opaque showUsesIn (modules : List Name) (branch : Bool) : CoreM Unit
def showUses (modules : List Name) (branch := false) : CoreM Unit := showUsesIn modules branch

set_option warn.sorry false
#guard_msgs (drop info) in
theorem searched1 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 213813
/--
info: 1 Init.Core false false
1 Init.Tactics false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
-/
#guard_msgs in
#eval showUses [`Init.Data.Prod, `Init.SimpLemmas, `Init.PropLemmas, `Init.Core, `Init.Prelude, `Init.Data.Bool, `Init.ByCases, `Init.Ext, `Init.Tactics]
#guard_msgs (drop info) in
theorem searched2 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 79190
/--
info: 1 Init.Core false false
1 Init.Tactics false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
-/
#guard_msgs in
#eval showUses [`Init.Data.Prod, `Init.SimpLemmas, `Init.PropLemmas, `Init.Core, `Init.Prelude, `Init.Data.Bool, `Init.ByCases, `Init.Ext, `Init.Tactics]
#guard_msgs (drop info) in
theorem searched3 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 285084
/--
info: 1 Init.Core false false
1 Init.Tactics false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
1 Init.Data.Prod false false
-/
#guard_msgs in
#eval showUses [`Init.Data.Prod, `Init.SimpLemmas, `Init.PropLemmas, `Init.Core, `Init.Prelude, `Init.Data.Bool, `Init.ByCases, `Init.Ext, `Init.Tactics]
-- A step that fails, between two in the same state.
#guard_msgs (drop info) in
theorem searched4 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 280080820
/--
info: 1 Init.Core false false
1 Init.Tactics false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
1 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
2 Init.Data.Prod false false
1 Init.PropLemmas false false
1 Init.SimpLemmas false false
-/
#guard_msgs in
#eval showUses [`Init.Data.Prod, `Init.SimpLemmas, `Init.PropLemmas, `Init.Core, `Init.Prelude, `Init.Data.Bool, `Init.ByCases, `Init.Ext, `Init.Tactics]

/-- Go back to the first of two states, with the uses recorded in the second. -/
elab "copyU " x:ident y:ident : tactic => do
  let before ← saveState
  recordExtraModUse x.getId false
  evalTactic (← `(tactic| simp only [Nat.add_zero] at *))
  let s ← saveState
  before.restore
  recordExtraModUse y.getId false
  evalTactic (← `(tactic| simp only [Nat.add_zero] at *))
  let e ← getEnv
  s.restore
  setEnv (copyExtraModUses e (← getEnv))
  evalTactic (← `(tactic| assumption))
theorem copied (p : Nat → Prop) (n : Nat) (h : p n) : p (n+0) := by copyU C D
/--
info: 1 C false false
1 D false false
-/
#guard_msgs in
#eval showUses [`C, `D]
