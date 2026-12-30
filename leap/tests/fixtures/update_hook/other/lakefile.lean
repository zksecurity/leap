import Lake
open Lake DSL

package other

lean_lib Other

lean_exe «other-tool» where
  root := `OtherTool

/-- A hook that builds a program, runs it, and starts `lake` in the workspace. -/
post_update _pkg do
  let dir := (← getRootPackage).dir
  let program ← runBuild «other-tool».fetch
  let out ← IO.Process.output { cmd := program.toString }
  IO.FS.writeFile (dir / "hook-program.txt") out.stdout
  let out ← IO.Process.output { cmd := "lake", args := #["env", "sh", "-c", "echo ran"], cwd := dir }
  IO.FS.writeFile (dir / "hook-lake.txt") out.stdout
  IO.FS.writeFile (dir / "hook.txt") s!"{← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE"}"
  let child ← IO.Process.output { cmd := "sh", args := #["-c", "echo ${MATHLIB_NO_CACHE_ON_UPDATE-none}"] }
  IO.FS.writeFile (dir / "hook-child.txt") child.stdout.trimAscii.copy
