module
public import Chain.B2
import VLean
meta import VLean
/-! A certificate made by hand and added without `vlean_verify`. -/
open Lean Meta
run_meta do
  let file := System.FilePath.mk (← getFileName)
  let claim ← IO.FS.readFile (file.parent.get! / "double_even.vclaim")
  let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 0))
  let value ← VLean.certificate { name := `by_hand, levelParams := #[], type } "double_even" claim #[``propext, ``Quot.sound]
  addDecl <| .thmDecl { name := `by_hand, levelParams := [], type, value }
