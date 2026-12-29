import Lake
open Lake DSL

package other

post_update _pkg do
  let dir := (← getRootPackage).dir
  IO.FS.writeFile (dir / "hook.txt") s!"{← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE"}"
  let child ← IO.Process.output { cmd := "sh", args := #["-c", "echo ${MATHLIB_NO_CACHE_ON_UPDATE-none}"] }
  IO.FS.writeFile (dir / "hook-child.txt") child.stdout.trimAscii.copy
