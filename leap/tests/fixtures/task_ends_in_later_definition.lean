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

def first (k : Nat) : Nat := oneOf 0 (match k with | 0 => 10 | n+1 => n) (match k with | 1 => 20 | n => n) (match k with | 2 => 30 | n => n)
def second (k : Nat) : Nat := oneOf 1 (match k with | 0 => 10 | n+1 => n) (match k with | 1 => 20 | n => n) (match k with | 2 => 30 | n => n)
def third (k : Nat) : Nat := oneOf 2 (match k with | 0 => 10 | n+1 => n) (match k with | 1 => 20 | n => n) (match k with | 2 => 30 | n => n)
/-- info: (10, 20, 30, 4) -/
#guard_msgs in
#eval (first 0, second 1, third 2, first 5)

def after (k : Nat) : Nat := continued next (match k with | 0 => 10 | n+1 => n) (match k with | 1 => 20 | n => n) (match k with | 2 => 30 | n => n)
def before (k : Nat) : Nat := continued first (match k with | 0 => 10 | n+1 => n) (match k with | 1 => 20 | n => n) (match k with | 2 => 30 | n => n)
/-- info: (20, 7, 10, 6) -/
#guard_msgs in
#eval (after 1, after 7, before 0, before 7)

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

/-! Two that go on in the environment of one ended task at the same time: both have its helpers. The promises make sure
that the other task has taken them up before the definition does, and that it still runs then. -/

elab "sharing " a:term:max : term <= ty => do
  let first ← EIO.asTask ((← detached (elabWhole a ty)) ())
  let (e, env) ← MonadExcept.ofExcept first.get
  let ready ← IO.Promise.new
  let done ← IO.Promise.new
  let take ← detached do
    setEnv env
    let x ← elabWhole (← `(match (0 : Nat) with | 0 => 10 | n+1 => n)) ty
    ready.resolve ()
    let _ ← IO.wait done.result?
    return x
  let other ← EIO.asTask (take ())
  let _ ← IO.wait ready.result?
  setEnv env
  let own ← elabWhole (← `(match (1 : Nat) with | 0 => 10 | n+1 => n)) ty
  done.resolve ()
  let _ ← MonadExcept.ofExcept other.get
  Meta.mkAppM ``Nat.add #[e, own]

/-- The same, where the definition ends while the other task still runs. -/
elab "leaving " a:term:max : term <= ty => do
  let first ← EIO.asTask ((← detached (elabWhole a ty)) ())
  let (e, env) ← MonadExcept.ofExcept first.get
  let ready ← IO.Promise.new
  let take ← detached do
    setEnv env
    let x ← elabWhole (← `(match (0 : Nat) with | 0 => 10 | n+1 => n)) ty
    ready.resolve ()
    IO.sleep 500
    return x
  let _ ← EIO.asTask (take ())
  let _ ← IO.wait ready.result?
  setEnv env
  return e

def shared (k : Nat) : Nat := sharing (match k with | 0 => 10 | n+1 => n)
def left (k : Nat) : Nat := leaving (match k with | 0 => 10 | n+1 => n)
def leftAgain (k : Nat) : Nat := leaving (match k with | 0 => 20 | n+1 => n) + match k with | 0 => 1 | n+1 => n
/-- info: (10, 4, 10, 4, 21, 8) -/
#guard_msgs in
#eval (shared 0, shared 5, left 0, left 5, leftAgain 0, leftAgain 5)
/-- info: 'left' does not depend on any axioms -/
#guard_msgs in
#print axioms left
