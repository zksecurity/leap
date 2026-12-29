module

public meta import Lean

open Lean Meta Elab Term

public class ModPick (α : Type) where
  val : α

private instance modPickNat : ModPick Nat where
  val := 42

public def modPickVal {α : Type} [ModPick α] : α := ModPick.val

elab "with_priv_default " t:term : term => do
  let e ← elabTerm t none
  let saved := defaultInstanceExtension.getState (← getEnv)
  try
    modifyEnv fun env => defaultInstanceExtension.setState env
      (addDefaultInstanceEntry saved {
        className := ``ModPick
        instanceName := ``modPickNat
        priority := 100
      })
    synthesizeSyntheticMVarsNoPostponing
  finally
    modifyEnv fun env => defaultInstanceExtension.setState env saved
  instantiateMVars e

-- Private scope sees the private default instance added via `setState`.
def testPrivScope : Nat := with_priv_default modPickVal
#check (rfl : testPrivScope = 42)

-- Public scope skips the private default instance (public-scope filter over the override).
/--
error: failed to synthesize instance of type class
  ModPick ?m.1

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
public theorem testPubScope : (with_priv_default modPickVal) = _ := rfl
