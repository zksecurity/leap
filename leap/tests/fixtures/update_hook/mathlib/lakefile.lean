import Lake
open Lake DSL

package mathlib

@[default_target]
lean_lib Dep

lean_exe tool where
  root := `Tool

-- As Mathlib's, but for what the program does.
post_update _pkg do
  if (← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE").isNone then
    discard <| runBuild tool.fetch
  IO.FS.writeFile ((← getRootPackage).dir / "mathlib-hook.txt") "ran"
