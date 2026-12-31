module
public import Chain.B2
import VLean
meta import VLean
/-! A certificate that leap-kernel refuses for its form, before it looks at the claim. -/
open Lean Meta
run_meta do
  let .ok claim ← VLean.openClaim "double_even.vclaim" none | throwError "the claim"
  let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 0))
  let value ← VLean.certificate { name := `misplaced, levelParams := #[], type } "double_even" claim.text #[``Quot.sound, ``propext]
  let .error _ := (← getEnv).toKernelEnv.addDecl (← getOptions) <| .thmDecl { name := `misplaced, levelParams := [], type, value }
    | throwError "accepted"
