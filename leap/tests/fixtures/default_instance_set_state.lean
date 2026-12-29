import Lean

open Lean Meta Elab Term Command

class MyOrd (α : Type) where
  lt : α → α → Bool

instance : MyOrd Nat where
  lt a b := a < b

instance : MyOrd Bool where
  lt a b := !a && b

class MySet (α : Type) (s : Type) where
  empty : s

structure OrdList (α : Type) where
  elems : List α

instance instMySetOrdList [MyOrd α] : MySet α (OrdList α) where
  empty := ⟨[]⟩

def useSet {α s : Type} [MySet α s] [MyOrd α] (_x : s) : Type := α

-- 1. Temporary `defaultInstanceExtension.setState` around `synthesizeSyntheticMVarsNoPostponing`
-- (Veil's pattern): installs a default instance in `state` without touching `entries`, then restores.
elab "with_temp_default " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  try
    modifyEnv fun env => defaultInstanceExtension.setState env
      (addDefaultInstanceEntry saved {
        className := ``MySet
        instanceName := ``instMySetOrdList
        priority := 100
      })
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

def testTempAdded : Type := with_temp_default (useSet (OrdList.mk ([] : List Nat)))
#check (rfl : testTempAdded = Nat)

-- After `finally` restores `saved`, the temporary default must no longer apply.
/--
error: typeclass instance problem is stuck
  MyOrd ?m.1

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `MyOrd` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in
def testTempRestored : Type := useSet (OrdList.mk ([] : List Nat))

-- 2. Temporary `setState` replacing/clearing an existing `@[default_instance]`.
class Pick (α : Type) where
  val : α

@[default_instance 100]
instance pickNat : Pick Nat where
  val := 1

instance pickBool : Pick Bool where
  val := true

def pickVal {α : Type} [Pick α] : α := Pick.val

#check (rfl : pickVal = (1 : Nat))

elab "with_replaced_default " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  let cleared : DefaultInstances := {
    defaultInstances := saved.defaultInstances.erase ``Pick
    priorities := saved.priorities
  }
  let replaced := addDefaultInstanceEntry cleared {
    className := ``Pick
    instanceName := ``pickBool
    priority := 200
  }
  try
    modifyEnv fun env => defaultInstanceExtension.setState env replaced
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

def testReplaced : Bool := with_replaced_default pickVal
#check (rfl : testReplaced = true)

-- Original default instance is back after the temporary replacement exits.
#check (rfl : pickVal = (1 : Nat))

-- 3. Permanent `defaultInstanceExtension.setState` in a command persists for later commands in the
-- same module, and subsequent native `@[default_instance]` declarations layer on top of it.
run_meta do
  modifyEnv fun env =>
    let cur := defaultInstanceExtension.getState env
    defaultInstanceExtension.setState env
      (addDefaultInstanceEntry cur {
        className := ``MySet
        instanceName := ``instMySetOrdList
        priority := 150
      })

def testPersistentSetState : Type := useSet (OrdList.mk ([] : List Nat))
#check (rfl : testPersistentSetState = Nat)

class Pick2 (α : Type) where
  val : α

@[default_instance 120]
instance pick2Bool : Pick2 Bool where
  val := true

def pick2Val {α : Type} [Pick2 α] : α := Pick2.val
#check (rfl : pick2Val = true)

-- 4. Two default instances of one class at the same priority in a `setState`-chosen order.
class Tie (α : Type) where
  tag : Nat

instance tieNat : Tie Nat where
  tag := 1

instance tieBool : Tie Bool where
  tag := 2

def tieOf {α : Type} [Tie α] : Type := α

elab "with_tie_order_nat_first " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  let updated : DefaultInstances := {
    defaultInstances := saved.defaultInstances.insert ``Tie [(``tieNat, 100), (``tieBool, 100)]
    priorities := saved.priorities.insert 100
  }
  try
    modifyEnv fun env => defaultInstanceExtension.setState env updated
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

elab "with_tie_order_bool_first " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  let updated : DefaultInstances := {
    defaultInstances := saved.defaultInstances.insert ``Tie [(``tieBool, 100), (``tieNat, 100)]
    priorities := saved.priorities.insert 100
  }
  try
    modifyEnv fun env => defaultInstanceExtension.setState env updated
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

def testTieNat : Type := with_tie_order_nat_first tieOf
#check (rfl : testTieNat = Nat)

def testTieBool : Type := with_tie_order_bool_first tieOf
#check (rfl : testTieBool = Bool)

-- 5. A `setState` whose `priorities` set omits an instance's priority: stock never tries it.
elab "with_missing_prio " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  let updated : DefaultInstances := {
    defaultInstances := saved.defaultInstances.insert ``Tie [(``tieNat, 777)]
    priorities := saved.priorities
  }
  try
    modifyEnv fun env => defaultInstanceExtension.setState env updated
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

/--
error: typeclass instance problem is stuck
  Tie ?m.1

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Tie` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in
def testMissingPrio : Type := with_missing_prio tieOf

-- 6. A single command that calls both `addDefaultInstance` (`addEntry`) and `setState` (erasing
-- an existing class): both the added default instance and the erasure persist across commands.
class Pick3 (α : Type) where
  val : α

instance pick3Nat : Pick3 Nat where
  val := 3

def pick3Val {α : Type} [Pick3 α] : α := Pick3.val

run_meta do
  addDefaultInstance ``pick3Nat 130
  modifyEnv fun env =>
    let cur := defaultInstanceExtension.getState env
    defaultInstanceExtension.setState env {
      defaultInstances := cur.defaultInstances.erase ``Pick
      priorities := cur.priorities
    }

#check (rfl : pick3Val = (3 : Nat))

/--
error: typeclass instance problem is stuck
  Pick ?m.4

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Pick` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs in
def testErasedPick := pickVal

