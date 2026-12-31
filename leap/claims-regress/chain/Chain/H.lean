module
public import Chain.B2
import VLean
meta import VLean
/-! A certificate that leap-kernel refuses, whose claim is for another statement. Lean code sees the refusal and goes on. -/
open Lean Meta
run_meta do
  let .ok claim ← VLean.openClaim "double_even.vclaim" none | throwError "the claim"
  let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 1))
  let value ← VLean.certificate { name := `odd, levelParams := #[], type } "double_even" claim.text #[``propext, ``Quot.sound]
  let .error _ := (← getEnv).toKernelEnv.addDecl (← getOptions) <| .thmDecl { name := `odd, levelParams := [], type, value }
    | throwError "accepted"
