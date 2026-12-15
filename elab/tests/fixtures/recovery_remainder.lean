import Lean.Elab.Command
import Lean.AddDecl

open Lean Meta Elab

def remainderCountdown : Nat → Nat
  | 0 => 0
  | n+1 => remainderCountdown n

-- Type validation alone fits the small budget. Repeating it to recover a
-- theorem with an invalid proof needs more than the remaining allowance.
run_meta do
  let eq ← mkEq (mkApp (mkConst ``remainderCountdown) (mkNatLit 3000)) (mkNatLit 0)
  let ty := mkApp (mkLambda `h .default eq (mkConst ``False)) (← mkEqRefl (mkNatLit 0))
  for (name, n) in [(`boundedRecovery, 60), (`ampleRecovery, 200), (`unlimitedRecovery, 0)] do
    let mut caught := false
    try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o n) false) do
        addDecl (.thmDecl { name, levelParams := [], type := ty, value := mkConst ``True.intro })
    catch _ => caught := true
    unless caught do throwError "expected refusal"
    let _ ← getConstInfo name
    let env ← getEnv
    unless (env.toKernelEnv.find? name).isSome == (n != 60) && (Kernel.check env {} (mkConst name)).isOk == (n != 60) do
      throwError "wrong checked recovery for {name}"
