#!/usr/bin/env bash
# End-to-end verification of in-lane source-chain batching and process-isolation guards in `leap build`:
# - Multi-module source chains execute sequentially within the same forked lane process (identical PIDs).
# - Pre-existing `IO.Ref` mutations in an earlier module are rolled back before the next module in the same lane.
# - Non-undoable process mutations (`setCurrentDir`, `osSetenv`), local `[init]` attributes, and side-file reads
#   (`include_str`) break out of the batch so downstream importers run in a fresh lane process (distinct PIDs).
# - A mid-chain build error preserves the published prerequisite and succeeds cleanly once fixed.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }

work=$(mktemp -d)
cleanup() {
  python3 - "$work/home/.cache/leap" <<'CLEAN' || true
import os, signal, sys, time
cache_dirs = {os.path.realpath(p) for p in sys.argv[1:] if os.path.exists(p)}
if not cache_dirs:
    sys.exit(0)
def find_all():
    pids = []
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            argv = open(f"/proc/{pid}/cmdline", "rb").read().split(b"\x00")
            if len(argv) >= 2 and argv[1] == b"build-daemon" and os.path.realpath(os.readlink(f"/proc/{pid}/cwd")) in cache_dirs:
                pids.append(pid)
        except OSError:
            pass
    return pids
for pid in find_all():
    try:
        os.kill(pid, signal.SIGTERM)
    except OSError:
        pass
deadline = time.monotonic() + 2.0
while time.monotonic() < deadline and find_all():
    time.sleep(0.05)
for pid in find_all():
    try:
        os.kill(pid, signal.SIGKILL)
    except OSError:
        pass
CLEAN
  rm -rf "$work"
}
trap cleanup EXIT

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"

proj=$work/proj
mkdir -p "$proj/Chain"
cp "$here/root/lean-toolchain" "$proj/lean-toolchain"
cat > "$proj/lakefile.lean" <<'EOF'
import Lake
open Lake DSL

package chain

@[default_target]
lean_lib Chain where
  globs := #[.submodules `Chain]
EOF

printf 'hello-side\n' > "$proj/side.txt"

# 1. Clean 4-module source chain: verifies in-lane chaining runs all 4 modules in one forked process.
cat > "$proj/Chain/Pure1.lean" <<'EOF'
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
def Chain.pure1 : Nat := 10
EOF
cat > "$proj/Chain/Pure2.lean" <<'EOF'
import Chain.Pure1
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
def Chain.pure2 : Nat := Chain.pure1 + 20
EOF
cat > "$proj/Chain/Pure3.lean" <<'EOF'
import Chain.Pure2
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
def Chain.pure3 : Nat := Chain.pure2 + 30
EOF
cat > "$proj/Chain/Pure4.lean" <<'EOF'
import Chain.Pure3
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
theorem Chain.pure4 : Chain.pure3 = 60 := rfl
EOF

# 2. Pre-existing IO.Ref mutation in RefMutA must be rolled back before RefCheckB in the same lane.
cat > "$proj/Chain/RefBase.lean" <<'EOF'
initialize Chain.sharedRef : IO.Ref Nat ← IO.mkRef 0
EOF
cat > "$proj/Chain/RefMutA.lean" <<'EOF'
import Chain.RefBase
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  Chain.sharedRef.set 99
def Chain.refMutA : Nat := 1
EOF
cat > "$proj/Chain/RefCheckB.lean" <<'EOF'
import Chain.RefMutA
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  let v ← Chain.sharedRef.get
  if v != 0 then
    throw <| IO.userError s!"leaked IO.Ref value {v}"
def Chain.refCheckB : Nat := Chain.refMutA + 1
EOF

# 3. `IO.Process.setCurrentDir` in CwdA must break out of the batch so CwdB sees original cwd in a fresh lane.
cat > "$proj/Chain/CwdA.lean" <<'EOF'
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  IO.Process.setCurrentDir "/tmp"
def Chain.cwdA : Nat := 1
EOF
cat > "$proj/Chain/CwdB.lean" <<'EOF'
import Chain.CwdA
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  let cwd ← IO.currentDir
  if cwd.toString == "/tmp" then
    throw <| IO.userError s!"leaked cwd {cwd}"
def Chain.cwdB : Nat := Chain.cwdA + 1
EOF

# 4. `Std.Internal.UV.System.osSetenv` in EnvA must break out of the batch so EnvB runs in a fresh lane.
cat > "$proj/Chain/EnvA.lean" <<'EOF'
import Std.Internal.UV.System
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  Std.Internal.UV.System.osSetenv "LEAP_CHAIN_TEST_LEAK" "leaked"
def Chain.envA : Nat := 1
EOF
cat > "$proj/Chain/EnvB.lean" <<'EOF'
import Chain.EnvA
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  if let some v ← IO.getEnv "LEAP_CHAIN_TEST_LEAK" then
    throw <| IO.userError s!"leaked env var {v}"
def Chain.envB : Nat := Chain.envA + 1
EOF

# 5. Local `[init]` in InitA must break out of the batch so InitB runs fresh and sees InitA's initializer.
cat > "$proj/Chain/InitA.lean" <<'EOF'
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
initialize Chain.initVal : IO.Ref Nat ← IO.mkRef 77
def Chain.initA : Nat := 1
EOF
cat > "$proj/Chain/InitB.lean" <<'EOF'
import Chain.InitA
#eval show IO Unit from do
  IO.println s!"PID={← IO.Process.getPID}"
  let v ← Chain.initVal.get
  if v != 77 then
    throw <| IO.userError s!"missing init value {v}"
def Chain.initB : Nat := Chain.initA + 1
EOF

# 6. Side-file read (`include_str`) in SideA must break out of the batch and preserve cache invalidation.
cat > "$proj/Chain/SideA.lean" <<'EOF'
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
def Chain.sideText : String := include_str "../side.txt"
EOF
cat > "$proj/Chain/SideB.lean" <<'EOF'
import Chain.SideA
#eval show IO Unit from do IO.println s!"PID={← IO.Process.getPID}"
theorem Chain.sideLen : Chain.sideText.length > 0 := by decide
EOF

# 7. Mid-chain error in ErrB after ErrA succeeds.
cat > "$proj/Chain/ErrA.lean" <<'EOF'
def Chain.errA : Nat := 42
EOF
cat > "$proj/Chain/ErrB.lean" <<'EOF'
import Chain.ErrA
def Chain.errB : Nat := "not a nat"
EOF

python3 - "$leap" "$proj" <<'PY'
import json, os, re, subprocess, sys

leap, proj = sys.argv[1], sys.argv[2]

def run_build(*args, expect_ok=True):
    p = subprocess.run(
        ["leap", "build", *args],
        executable=leap,
        cwd=proj,
        capture_output=True,
        text=True,
        env={**os.environ, "LEAP_CACHE_URL": "http://127.0.0.1:9"},
    )
    if expect_ok and p.returncode != 0:
        raise SystemExit(f"leap build {args} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
    if not expect_ok and p.returncode == 0:
        raise SystemExit(f"leap build {args} unexpectedly succeeded:\n{p.stdout}\n{p.stderr}")
    return p

def status_rows(p=None):
    path = os.path.join(proj, ".lake/leap/build/status.jsonl")
    if not os.path.exists(path):
        extra = f"\nstdout:\n{p.stdout}\nstderr:\n{p.stderr}" if p is not None else ""
        raise SystemExit(f"missing {path}{extra}")
    out = {}
    with open(path) as f:
        for line in f:
            row = json.loads(line)
            out[row["module"]] = row
    return out

def module_pid(mod):
    path = os.path.join(proj, ".lake/leap/build", f"{mod}.messages")
    text = open(path).read()
    m = re.search(r"PID=(\d+)", text)
    assert m, f"missing PID= in {path}: {text!r}"
    return int(m.group(1))

# First build: ErrB fails while all isolation cases + Pure1..Pure4 succeed.
p1 = run_build(expect_ok=False)
st = status_rows(p1)

for mod in [
    "Chain.Pure1", "Chain.Pure2", "Chain.Pure3", "Chain.Pure4",
    "Chain.RefBase", "Chain.RefMutA", "Chain.RefCheckB",
    "Chain.CwdA", "Chain.CwdB",
    "Chain.EnvA", "Chain.EnvB",
    "Chain.InitA", "Chain.InitB",
    "Chain.SideA", "Chain.SideB",
    "Chain.ErrA",
]:
    assert st[mod]["status"] == "built", f"{mod} expected built, got {st[mod]}"
assert st["Chain.ErrB"]["status"] == "failed", f"Chain.ErrB expected failed, got {st['Chain.ErrB']}"

# Pure chain must actually run in a single forked lane process.
pure_pids = [module_pid(f"Chain.Pure{i}") for i in (1, 2, 3, 4)]
assert len(set(pure_pids)) == 1, f"expected Chain.Pure1..4 in one lane process, got PIDs {pure_pids}"

# Pre-existing IO.Ref mutation must be rolled back within the same lane process.
assert module_pid("Chain.RefMutA") == module_pid("Chain.RefCheckB"), (
    f"expected Chain.RefMutA and Chain.RefCheckB in one lane process, got "
    f"{module_pid('Chain.RefMutA')} vs {module_pid('Chain.RefCheckB')}"
)

# Isolation-breaking modules must have broken out of their batch so their successor ran in a fresh lane process.
for a, b in [
    ("Chain.CwdA", "Chain.CwdB"),
    ("Chain.EnvA", "Chain.EnvB"),
    ("Chain.InitA", "Chain.InitB"),
    ("Chain.SideA", "Chain.SideB"),
]:
    pa, pb = module_pid(a), module_pid(b)
    assert pa != pb, f"expected fresh lane process for {b} after {a}, both ran in PID {pa}"

# Fix ErrB: ErrA must come from cache and ErrB must build cleanly.
with open(os.path.join(proj, "Chain/ErrB.lean"), "w") as f:
    f.write("import Chain.ErrA\ndef Chain.errB : Nat := Chain.errA + 1\n")
run_build(expect_ok=True)
st2 = status_rows()
assert st2["Chain.ErrA"].get("cached") is True, f"expected Chain.ErrA cached after fixing ErrB, got {st2['Chain.ErrA']}"
assert st2["Chain.ErrB"]["status"] == "built" and not st2["Chain.ErrB"].get("cached"), f"expected Chain.ErrB built fresh, got {st2['Chain.ErrB']}"

# Modify side.txt: SideA must rebuild from source (not falsely cached).
with open(os.path.join(proj, "side.txt"), "w") as f:
    f.write("updated-side\n")
run_build(expect_ok=True)
st3 = status_rows()
assert st3["Chain.SideA"]["status"] == "built" and not st3["Chain.SideA"].get("cached"), f"expected Chain.SideA rebuilt after side.txt edit, got {st3['Chain.SideA']}"
assert st3["Chain.SideB"]["status"] == "built"

print("leap-build source-chains: pass")
PY
