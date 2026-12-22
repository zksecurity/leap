/- Acc.rec' computes by a propositional equality. The fixture generator exports
GateP and gateWitness : GateQ, then checks that gateWitness cannot inhabit GateP
by definitional equality alone. -/
import Lean
set_option maxHeartbeats 20000
open Lean

namespace Issue
def gateStep (x : Bool) (n : Nat) (ih : (m : Nat) → m < n → Bool) : Bool :=
  match n with
  | 0 => x
  | k + 1 => ih k (Nat.lt_succ_self k)
def gateRun (x : Bool) (n : Nat) (h : Acc (· < ·) n) : Bool :=
  Acc.rec' (fun m _ => gateStep x m) h
opaque gateSeed : Acc (· < ·) 1 := Nat.lt_wfRel.wf.apply 1
def gateA := gateRun false 1 gateSeed
def gateB := gateRun false 1 (Acc.intro 1 fun _ => Acc.inv gateSeed)
def gateC := gateRun false 0 (Acc.inv gateSeed (Nat.lt_succ_self 0))
theorem gateRun_eq (x : Bool) (n : Nat) (h : Acc (· < ·) n) : gateRun x n h = x := by
  induction h with
  | intro n smaller ih =>
    rw [gateRun, Acc.rec'_eq]
    cases n with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_succ_self n)
def GateP : Prop := gateA = gateB
def GateQ : Prop := gateA = gateC
opaque gateWitness : GateQ :=
  (gateRun_eq false _ _).trans (gateRun_eq false _ _).symm
end Issue

run_meta do
  let env ← getEnv
  unless (Kernel.isDefEq env {} (mkConst ``Issue.GateP) (mkConst ``Issue.GateQ)).toOption == some false do
    throwError "expected distinct accessibility propositions"
  let gate := Declaration.thmDecl {
    name := `Issue.gateT, levelParams := [], type := mkConst ``Issue.GateP
    value := mkConst ``Issue.gateWitness, all := [`Issue.gateT] }
  match env.addDeclCore 0 0 gate none with
  | .error (.declTypeMismatch ..) => pure ()
  | _ => throwError "expected a type mismatch for Issue.gateT"
