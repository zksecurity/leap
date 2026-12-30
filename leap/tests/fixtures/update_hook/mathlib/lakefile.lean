import Lake
open Lake DSL

package mathlib

@[default_target]
lean_lib Dep

lean_exe tool where
  root := `Tool

-- As Mathlib's, but for what the program does.
post_update _pkg do
  if (← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE") != some "1" then
    let program ← runBuild tool.fetch
    let out ← IO.Process.output { cmd := program.toString }
    IO.FS.writeFile ((← getRootPackage).dir / "mathlib-hook.txt") out.stdout
