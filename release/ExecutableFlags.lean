import Lean.Compiler.FFI
import Lean.Data.Json

open Lean Lean.Compiler.FFI

/-- All flags that Lake takes from the active Lean runtime, normalized to the same prefix. -/
def main : IO Unit := do
  let root : System.FilePath := "ROOT"
  IO.println (toJson #[getCFlags root, getInternalCFlags root, getLinkerFlags root,
    getLinkerFlags root false, getInternalLinkerFlags root]).compress
