import Lake
open Lake DSL System

/-- What this configuration finds set for Mathlib's hook. -/
def switchOfConfiguration : String := run_io return s!"{← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE"}"

package root

require mathlib from "mathlib"
require other from "other"

/-- What a target's code, and a program that it starts, find set for Mathlib's hook. -/
target seen pkg : FilePath := Job.async do
  IO.FS.writeFile (pkg.dir / "configuration.txt") switchOfConfiguration
  IO.FS.writeFile (pkg.dir / "target.txt") s!"{← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE"}"
  let child ← captureProc { cmd := "sh", args := #["-c", "echo ${MATHLIB_NO_CACHE_ON_UPDATE-none}"] }
  IO.FS.writeFile (pkg.dir / "target-child.txt") child
  return pkg.dir / "target.txt"

@[default_target]
lean_lib Root where
  extraDepTargets := #[`seen]

@[test_driver]
lean_exe app where
  root := `App
