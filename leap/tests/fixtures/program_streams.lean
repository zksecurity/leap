-- leap runs a program that can load native code in its launcher, not as a native executable.
import Lean.LoadDynlib

partial def answer (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  unless line.isEmpty do
    output.putStrLn s!"echo: {line.trimAscii}"
    output.flush
    answer input output

/-- Ends with the status that the argument gives, or by a signal; or tells the descriptors that a program it starts has. -/
def main (args : List String) : IO UInt32 := do
  IO.eprintln "ready"
  if args == ["killed"] then
    let _ ← IO.Process.output { cmd := "sh", args := #["-c", "kill -KILL $PPID"] }
  if args == ["descriptors"] then
    let child ← IO.Process.output { cmd := "sh", args := #["-c", r#"for f in /proc/$$/fd/*; do if test -L "$f"; then echo "${f##*/}"; fi; done"#] }
    IO.print child.stdout
  answer (← IO.getStdin) (← IO.getStdout)
  if args.isEmpty then
    let _ ← IO.Process.spawn { cmd := "sleep", args := #["100"], stdin := .null, stdout := .null, stderr := .null }
  IO.println "bye"
  return ((args[0]?.bind (·.toNat?)).getD 3).toUInt32
