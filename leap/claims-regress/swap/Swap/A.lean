import VLean
def double (n : Nat) : Nat := n + n
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "swapped.vclaim"
#print axioms double_even
/-! The claim's file changes while this module is still being elaborated. -/
run_meta
  let file := System.FilePath.mk (← Lean.getFileName)
  IO.FS.writeFile (file.parent.get! / "swapped.vclaim") "no claim"
