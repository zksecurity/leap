#!/usr/bin/env bash
# A module whose kernel check takes long: when its kernel process is ended from outside, it builds again once, as the
# module beside it does, and the terminal and the failure name the declaration. A build interrupted during it keeps its
# log, which names it too. An error in the statement of a theorem whose proof takes long is told while the proof goes on, and is in that log.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/proj/Proj"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work/proj" <<'PY'
import atexit, json, os, signal, subprocess, sys, time
from pathlib import Path

leap, proj = sys.argv[1], Path(sys.argv[2])
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\nroots = ["Proj.Heavy", "Proj.Light"]\n[[lean_lib]]\nname = "Again"\n[[lean_lib]]\nname = "Wrong"\n')
# `slow k n` is 1, by way of 2^k different calls no more than k deep.
(proj / "Proj/Heavy.lean").write_text("""import Lean
open Lean

def slow : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => bif Nat.beq (slow k (2 * n)) 0 then 0 else slow k (2 * n + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_cmd Elab.Command.liftCoreM <| addDecl <| .thmDecl {
  name := `heavy, levelParams := []
  type := mkApp3 (.const ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``slow) (mkNatLit 60) (mkNatLit 0)) (mkNatLit 1)
  value := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1) }
""")
(proj / "Proj/Light.lean").write_text("theorem light (n : Nat) : n + 0 = n := rfl\n#eval (IO.sleep 14000 : IO Unit)\ntheorem light' (n : Nat) : 0 + n = n := Nat.zero_add n\n")
(proj / "Wrong.lean").write_text("""import Lean
open Lean Elab Tactic
elab "wait" : tactic => IO.sleep 60000
#guard_msgs (drop error) in
theorem dropped (n : Nat) (h : n = ("dropped" : String)) : n = n := by
  have h : n = ("dropped too" : String) := rfl
  run_tac IO.sleep 7000
  rfl
theorem wrong (n : Nat) (h : n = ("a" : String)) : n = n := by
  first | (have h : n = ("taken back" : String) := rfl; fail) | wait
  rfl
""")
state = proj / ".lake/leap"
# Ends the kernel process that serves it, the first time it is elaborated.
(proj / "end-kernel.py").write_text("""import os, signal, sys
from pathlib import Path
if not Path("ended").exists():
    Path("ended").touch()
    for proc in Path("/proc").glob("[0-9]*"):
        try:
            if b"kernel-worker" in (proc / "cmdline").read_bytes().split(b"\\0") and os.getsid(int(proc.name)) == os.getsid(0): os.kill(int(proc.name), signal.SIGABRT)
        except (FileNotFoundError, ProcessLookupError): pass
""")
(proj / "Again.lean").write_text(f"""theorem first (n : Nat) : n + 0 = n := rfl
#eval (discard <| IO.Process.run {{ cmd := "python3", args := #["-B", "end-kernel.py"], cwd := some "{proj}" }} : IO Unit)
theorem again (n : Nat) : 0 + n = n := Nat.zero_add n
""")

def start(*targets):
    build = subprocess.Popen(["leap", "build", "--no-cache", "--offline", "-j", "2", *targets], executable=leap, cwd=proj, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    # What it starts ends with it. After a failed assertion the check would run on for hours.
    atexit.register(build.kill)
    return build

def checking(build, but=None):
    """The kernel process that checks `heavy`, by its record, once it has done so for a while: another one than `but`."""
    end = time.time() + 120
    while time.time() < end:
        assert build.poll() is None, build.communicate()[0]
        for file in state.glob("build-*/kernel/*.json"):
            try: record = json.loads(file.read_text())
            except FileNotFoundError: continue
            pid = int(file.stem.split("-")[0])
            if pid != but and record["module"] == "Proj.Heavy" and record["declarations"] == "`heavy`": return pid
        time.sleep(0.1)
    raise AssertionError("no record of the check")

# It builds again in less time than there is between two looks at what the build has to tell.
build = start("Again")
out, _ = build.communicate(timeout=120)
assert build.returncode == 0 and out.count("Again: the kernel process ended before it was done, building it again") == 1, out
print("a module that starts again just before the build ends: the terminal says so")

build = start()
shared = checking(build)
os.kill(shared, signal.SIGABRT)
os.kill(checking(build, but=shared), signal.SIGABRT)
out, _ = build.communicate(timeout=120)
assert build.returncode == 1 and "Built Proj.Light" in out, out
assert out.count("Proj.Heavy: the kernel process ended while it checked `heavy`, for ") == 1 and out.count("building it again with a kernel process of its own") == 1, out
assert "Proj.Light: the kernel process ended before it was done, building it again" in out, out
assert "and so did one started for this module alone" in out and "It ended while it checked `heavy`, for " in out, out
print("a kernel process ended from outside: its modules build again once, and the check is named")

def by_timeout(pid, sent):
    os.kill(pid, sent)
    os.killpg(pid, sent)

# As a terminal's Ctrl-C reaches it, as `kill` does, and as `timeout` does.
for sent, to in ((signal.SIGINT, os.killpg), (signal.SIGTERM, os.kill), (signal.SIGTERM, by_timeout)):
    (state / "build.log").unlink()
    build = start()
    checking(build)
    to(build.pid, sent)
    out, _ = build.communicate(timeout=60)
    assert build.returncode == 128 + sent and f"Its log: {state / 'build.log'}" in out, (build.returncode, out)
    log = (state / "build.log").read_text()
    assert "the build was interrupted" in log and "Proj.Heavy: the kernel was checking `heavy`, for " in log, log
    assert not list(state.glob("build-*/")), list(state.iterdir())
print("an interrupted build: its log is kept, and names the check")

build = start("Wrong")
told = []
for line in build.stdout:
    told.append(line)
    if "(not finished)" in line: break
assert told and "Wrong (not finished): 9:" in told[-1] and "Type mismatch" in told[-1], told
os.killpg(build.pid, signal.SIGINT)
build.communicate(timeout=60)
log = (state / "build.log").read_text()
assert "Wrong (not finished): 9:" in log and "taken back" not in log and "dropped" not in log + "".join(told), log
print("an error in the statement of a slow theorem: told before its end, and kept when the build is interrupted")
print("leap-build long-check: pass")
PY
