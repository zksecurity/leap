import Lean
open Lean Elab Command Term
set_option Elab.async false

/-! A task that ends while a later definition is elaborated leaves that definition's helpers as they are. -/

elab "startJob" : command => do
  let _ ← IO.asTask (prio := .dedicated) (IO.sleep 200)
elab "slow" : term => do
  IO.sleep 500
  return mkNatLit 3
elab "slowJob" : term => do
  let _ ← IO.asTask (prio := .dedicated) (IO.sleep 200)
  IO.sleep 500
  return mkNatLit 3
elab "nestedJob" : term => do
  liftCommandElabM (elabCommand (← `(startJob)))
  IO.sleep 500
  return mkNatLit 3

startJob
def later (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + slow
/-- info: 6 -/
#guard_msgs in
#eval later 1

def own (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + slowJob
/-- info: 6 -/
#guard_msgs in
#eval own 1

def nested (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2 + nestedJob
/-- info: 6 -/
#guard_msgs in
#eval nested 1

startJob
def proofs (n : Nat) (h : 0 < n) : Fin (n + 4) × Fin (n + 5) :=
  (⟨slow, by omega⟩, ⟨slow, by omega⟩)
/-- info: (3, 3) -/
#guard_msgs in
#eval proofs 1 (by decide)

/-! Tasks that make helpers themselves: a definition has those of the environment it goes on with, whichever task made
them and whatever ran in between, and none of the others. -/

def elabWhole (t : Syntax) (ty : Expr) : TermElabM Expr := do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- `x` as an action for a task, from the state here to its value and environment. -/
def detached (x : TermElabM Expr) : TermElabM (Unit → EIO Exception (Expr × Environment)) := do
  let (tctx, tst, mctx, mst) := (← readThe Term.Context, ← getThe Term.State, ← readThe Meta.Context, ← getThe Meta.State)
  Core.wrapAsync (cancelTk? := none) fun () => do
    let ((e, _), _) ← (x.run tctx tst).run mctx mst
    return (e, ← getEnv)

/-- The definitions `ds` each have a matcher of their own, so none reuses one that the module had. -/
elab "own_matchers " ds:ident* : command => do
  let env ← getEnv
  for d in ds do
    unless env.constants.map₂.toList.any fun (n, _) => d.getId.isPrefixOf (privateToUserName n) && Meta.isMatcherCore env n do
      throwErrorAt d "{d} has no matcher of its own"

/-- `a`, `b` and `c` in tasks of their own; goes on with the environment of number `n`. -/
elab "oneOf " n:num a:term:max b:term:max c:term:max : term <= ty => do
  let tasks ← #[a, b, c].mapM fun (t : TSyntax `term) => do EIO.asTask ((← detached (elabWhole t ty)) ())
  let results ← tasks.mapM fun (t : Task (Except Exception (Expr × Environment))) => MonadExcept.ofExcept t.get
  let some (e, env) := results[n.getNat]? | throwError "no such task"
  setEnv env
  return e

/-- `b` in a synchronous continuation that waits for the task of `a`, next to a task for `c`; goes on with that of `b`,
or of `a`. -/
elab "continued " which:ident a:term:max b:term:max c:term:max : term <= ty => do
  let runB ← detached (elabWhole b ty)
  let first ← EIO.asTask ((← detached (do IO.sleep 50; elabWhole a ty)) ())
  let next ← EIO.mapTask (sync := true) (fun _ => runB ()) first
  let other ← EIO.asTask ((← detached (elabWhole c ty)) ())
  let (e, env) ← MonadExcept.ofExcept (if which.getId == `next then next.get else first.get)
  let _ ← MonadExcept.ofExcept other.get
  let _ ← MonadExcept.ofExcept next.get
  setEnv env
  return e

def first (k : Nat) : Nat := oneOf 0 (match k with | 11 => 10 | n => n) (match k with | 12 => 20 | n => n) (match k with | 13 => 30 | n => n)
def second (k : Nat) : Nat := oneOf 1 (match k with | 21 => 10 | n => n) (match k with | 22 => 20 | n => n) (match k with | 23 => 30 | n => n)
def third (k : Nat) : Nat := oneOf 2 (match k with | 31 => 10 | n => n) (match k with | 32 => 20 | n => n) (match k with | 33 => 30 | n => n)
/-- info: (10, 20, 30, 12) -/
#guard_msgs in
#eval (first 11, second 22, third 33, first 12)
own_matchers first second third

def after (k : Nat) : Nat := continued next (match k with | 41 => 10 | n => n) (match k with | 42 => 20 | n => n) (match k with | 43 => 30 | n => n)
def before (k : Nat) : Nat := continued first (match k with | 51 => 10 | n => n) (match k with | 52 => 20 | n => n) (match k with | 53 => 30 | n => n)
/-- info: (20, 41, 10, 52) -/
#guard_msgs in
#eval (after 42, after 41, before 51, before 52)
own_matchers after before

/-! Proofs and matches around such tasks. -/
def around (k : Nat) (h : 0 < k) : Fin (k + 9) × Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  (oneOf 1 (⟨3, by omega⟩) (⟨match k with | 0 => 0 | n+1 => n, by split <;> omega⟩) (⟨4, by omega⟩),
    go 2 + match k with | 3 => 100 | n => n)
/-- info: ((2, 105), 5, 8) -/
#guard_msgs in
#eval (around 3 (by decide), around 6 (by decide) |>.1.val, around 6 (by decide) |>.2 |> (· - 6))
theorem about (k : Nat) : first k + 0 = first k := by simp
/-- info: 'about' depends on axioms: [propext] -/
#guard_msgs in
#print axioms about
