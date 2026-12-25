/- Exercise the parent side of IO.Process, including cases where there is no child. -/
import Std.Internal.UV.Loop
import Std.Internal.UV.Signal
import Lean.Elab.Command

-- Elaborating a command can leave a process running when the build forks again.
run_cmd do
  discard <| IO.Process.spawn { cmd := "/bin/sleep", args := #["2"], stdin := .null, stdout := .null, stderr := .null }

private def report (args : IO.Process.SpawnArgs) : IO Unit := do
  try
    let child ← IO.Process.spawn args
    IO.println s!"exit {← child.wait}"
  catch e =>
    IO.println s!"spawn failed: {e}"

private def pipeEcho : IO Unit := do
  let child ← IO.Process.spawn { cmd := "/bin/cat", stdin := .piped, stdout := .piped }
  let (input, rest) ← child.takeStdin
  input.putStrLn "pipe"
  input.flush
  IO.println (← rest.stdout.getLine).trimAscii
  IO.println (← rest.wait)

private def signal (force : Bool) : IO Unit := do
  let child ← IO.Process.spawn { cmd := "sleep", args := #["60"], setsid := force }
  IO.println (← Std.Internal.UV.Loop.alive)
  IO.println (← child.tryWait)
  child.kill force
  IO.println (← child.wait)
  IO.println (← child.tryWait)
  IO.println (← child.wait)
  child.kill force

private def loopWait : IO Unit := do
  let child ← IO.Process.spawn { cmd := "sleep", args := #["60"] }
  try
    let listener ← Std.Internal.UV.Signal.mk 10 false
    let promise ← listener.next
    let result ← IO.mapTask (fun _ => child.wait) promise.result? (sync := true)
    discard <| IO.Process.run { cmd := "/bin/kill", args := #["-USR1", toString (← IO.Process.getPID)] }
    match result.get with
    | .error e => IO.println e
    | .ok code => IO.println code
  finally
    child.kill
    discard child.wait

def main : IO Unit := do
  report { cmd := "./missing" }
  report { cmd := "./unexecutable" }
  report { cmd := "true", cwd := some "missing" }
  report { cmd := "true", cwd := some "unexecutable" }
  report { cmd := "/bin/sh", args := #["-c", "exit 255"] }
  let bad := "a" ++ String.singleton (Char.ofNat 0) ++ "b"
  report { cmd := bad }
  report { cmd := "true", args := #[bad] }
  report { cmd := "true", cwd := some bad }
  report { cmd := "true", env := #[(bad, none)] }
  report { cmd := "true", env := #[("X", some bad)] }
  let result ← IO.Process.output {
    cmd := "script", cwd := some "dir", args := #["argument with spaces"]
    inheritEnv := false
    env := #[("PATH", some "missing:."), ("X", some "one"), ("Y", some "two"),
             ("X", some "three"), ("Y", none), ("X=bad", some "ignored"), ("", some "ignored")]
  }
  IO.println (result.exitCode, result.stdout, result.stderr)
  report { cmd := "/bin/sh", args := #["-c", "kill -PIPE $$; exit 1"] }
  let child ← IO.Process.spawn { cmd := "true", stdin := .null, stdout := .null, stderr := .null }
  IO.println (decide (child.pid > 0))
  IO.println (← child.wait)
  pipeEcho
  signal false
  signal true
  loopWait
