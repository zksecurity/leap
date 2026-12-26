import Lean
open Lean Elab Command Term
set_option Elab.async false

/-! Two that go on in the environment of one ended task at the same time: both have its helpers. The promises make sure
that the other task has taken them up before the definition does, and that it still runs then. Each definition matches on
patterns that nothing else in the file does: Lean reuses a matcher that the module has. -/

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

/-- `a` in a task that ends, `b` in one that goes on in its environment, and `c` here in that environment. -/
elab "sharing " a:term:max b:term:max c:term:max : term <= ty => do
  let first ← EIO.asTask ((← detached (elabWhole a ty)) ())
  let (e, env) ← MonadExcept.ofExcept first.get
  let ready ← IO.Promise.new
  let done ← IO.Promise.new
  let take ← detached do
    setEnv env
    let x ← elabWhole b ty
    ready.resolve ()
    let _ ← IO.wait done.result?
    return x
  let other ← EIO.asTask (take ())
  let _ ← IO.wait ready.result?
  setEnv env
  let own ← elabWhole c ty
  done.resolve ()
  let _ ← MonadExcept.ofExcept other.get
  Meta.mkAppM ``Nat.add #[e, own]

/-- The same without `c`, where the definition ends while the other task still runs. -/
elab "leaving " a:term:max b:term:max : term <= ty => do
  let first ← EIO.asTask ((← detached (elabWhole a ty)) ())
  let (e, env) ← MonadExcept.ofExcept first.get
  let ready ← IO.Promise.new
  let take ← detached do
    setEnv env
    let x ← elabWhole b ty
    ready.resolve ()
    IO.sleep 500
    return x
  let _ ← EIO.asTask (take ())
  let _ ← IO.wait ready.result?
  setEnv env
  return e

def shared (k : Nat) : Nat :=
  sharing (match k with | 61 => 10 | n => n) (match (0 : Nat) with | 61 => 1 | n => n) (match (61 : Nat) with | 61 => 2 | n => n)
def left (k : Nat) : Nat := leaving (match k with | 71 => 10 | n => n) (match (0 : Nat) with | 71 => 1 | n => n)
def leftAgain (k : Nat) : Nat :=
  leaving (match k with | 81 => 20 | n => n) (match (0 : Nat) with | 81 => 1 | n => n) + match k with | 81 => 1 | n => n
own_matchers shared left leftAgain
/-- info: (12, 7, 10, 5, 21, 10) -/
#guard_msgs in
#eval (shared 61, shared 5, left 71, left 5, leftAgain 81, leftAgain 5)
/-- info: 'left' does not depend on any axioms -/
#guard_msgs in
#print axioms left

/-! One that is given up leaves the helpers to the others. -/
def rolledBack (k : Nat) : Nat := by
  first
  | (have x : Nat := sharing (match k with | 91 => 10 | n => n) (match (0 : Nat) with | 91 => 1 | n => n) (match (91 : Nat) with | 91 => 2 | n => n)
     fail)
  | exact leaving (match k with | 91 => 30 | n => n) (match (0 : Nat) with | 91 => 1 | n => n)
own_matchers rolledBack
/-- info: (30, 4) -/
#guard_msgs in
#eval (rolledBack 91, rolledBack 4)

/-! What only a given up alternative made is not in the environment after it, and its name is free. -/
elab "working " a:term:max : term <= ty => do
  let first ← EIO.asTask ((← detached (elabWhole a ty)) ())
  let (e, env) ← MonadExcept.ofExcept first.get
  setEnv env
  return e
def backed (k : Nat) : Nat := by
  first
  | (have x : Nat := working (match k with | 101 => 10 | n => n); fail)
  | exact working (match k with | 102 => 42 | n => n)
/-- The matchers that the module has of `d`: how many. -/
elab "count_matchers " d:ident expected:num : command => do
  let env ← getEnv
  let found := env.constants.map₂.toList.filter fun (n, _) => d.getId.isPrefixOf (privateToUserName n) && Meta.isMatcherCore env n
  unless found.length == expected.getNat do throwError "matchers of {d}: {found.map (·.1)}"
count_matchers backed 1
count_matchers rolledBack 1
run_cmd do
  let mut n : Nat := 0
  for i in [1:4] do for j in [1:4] do
    let name := (`backed).str s!"match_{i}_{j}"
    unless (← getEnv).contains name do
      elabCommand (← `(def $(mkIdent name) : Nat := $(Syntax.mkNatLit (10 * i + j))))
      n := n + 1
  unless n ≥ 8 do throwError "{n} names were free"
/-- info: (42, 3) -/
#guard_msgs in
#eval (backed 102, backed 3)
