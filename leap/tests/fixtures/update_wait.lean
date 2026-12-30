import Lake
open Lake DSL

package dep

lean_lib Generated

/-- A hook that runs `lake`, waits for `gate.txt`, and then makes the library's module. -/
post_update pkg do
  let dir := (← getRootPackage).dir
  IO.FS.withFile (dir / "hooks.txt") .append (·.putStrLn "hook")
  let out ← IO.Process.output { cmd := "lake", args := #["env", "true"], cwd := dir }
  unless out.exitCode == 0 do error out.stderr
  IO.FS.writeFile (dir / "nested.txt") ""
  let start ← IO.monoMsNow
  while !(← (dir / "gate.txt").pathExists) do
    if (← IO.monoMsNow) - start > 300000 then error "no gate.txt"
    IO.sleep 10
  IO.FS.writeFile (pkg.dir / "Generated.lean") "def generated : Nat := 1\n"
