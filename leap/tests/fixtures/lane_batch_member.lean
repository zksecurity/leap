module

public section

theorem laneBatchMEMBER : 1 + 1 = 2 := rfl

/-! A lane's process builds this module and two others like it one after another. With `LEAP_TEST_LANE_BATCH` set, each
records its process in that directory, and the first that finds another of them built in its process before it ends that
process with a segmentation fault, once. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_LANE_BATCH" then
    let dir := System.FilePath.mk dir
    let pid := toString (← IO.Process.getPID)
    let earlier ← (← dir.readDir).filterM fun e => do
      pure (e.fileName.endsWith ".pid" && e.fileName != "MEMBER.pid" && (← IO.FS.readFile e.path) == pid)
    IO.FS.writeFile (dir / "MEMBER.pid") pid
    if !earlier.isEmpty && !(← (dir / "crashed").pathExists) then
      IO.FS.writeFile (dir / "crashed") "MEMBER"
      discard <| IO.Process.output { cmd := "kill", args := #["-SEGV", pid] }
