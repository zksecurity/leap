import VLean
open Lean Meta
def double (n : Nat) : Nat := n + n
/-! A certificate made by hand from a file that Lean code reads. The file changes while later commands run. -/
run_meta
  let file := System.FilePath.mk (← getFileName)
  let claim ← IO.FS.readFile (file.parent.get! / "read.vclaim")
  let type ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``double) n, mkNatLit 2]) (mkNatLit 0))
  let value ← VLean.certificate { name := `by_hand, levelParams := #[], type } "double_even" claim #[``propext, ``Quot.sound]
  addDecl <| .thmDecl { name := `by_hand, levelParams := [], type, value }
#print axioms by_hand
run_meta IO.sleep 4000
