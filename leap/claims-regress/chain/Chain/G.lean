module
public import Chain.B2
import VLean
meta import VLean
/-! A certificate made by hand with metadata around its parts, which leap-kernel does not get to see. -/
open Lean Meta
run_meta do
  let .ok claim ← VLean.openClaim "double_even.vclaim" none | throwError "the claim"
  let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 0))
  let value ← VLean.certificate { name := `noted, levelParams := #[], type } "double_even" claim.text #[``propext, ``Quot.sound]
  let noted := value.replace fun
    | .const n us => if n == ``VLean.sound then some (.mdata (KVMap.empty.setBool `noted true) (.const n us)) else none
    | _ => none
  addDecl <| .thmDecl { name := `noted, levelParams := [], type, value := .mdata (KVMap.empty.setBool `noted true) noted }
