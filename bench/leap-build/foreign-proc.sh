#!/usr/bin/env bash
# leap in a PID namespace of its own that still has the outer /proc, as sandboxes for agents set up: there /proc/N is not
# the process that leap knows as N. A build, one after an edit, `leap lean` and the language server do what they do
# outside, a build records its processes' memory, and one inside a `leap env` outside joins its run.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$(realpath "${LEAP:-$repo/leap/target/release/leap-elab}")
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
sandbox=(unshare --user --map-current-user --pid --fork)
# The shell reads its own number: in the namespace it is another one than its PID.
"${sandbox[@]}" bash -c 'read -r number _ < /proc/self/stat; [ "$number" != "$BASHPID" ]' ||
  { echo "foreign-proc: no PID namespace with the outer /proc here (where Ubuntu forbids it: sysctl kernel.apparmor_restrict_unprivileged_userns=0)" >&2; exit 2; }
work=$(mktemp -d)
# Of the directories alone: the files may be links to the toolchain set's.
trap 'find "$work" -type d -exec chmod u+w {} +; rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} HOME=$work/home
unset LEAP_BUILD_CACHE LEAP_RUN_CACHE_DIR LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/bin" "$work/proj/Proj"
ln -s "$scratch/deps/leap/$name" "$base"
ln -s "$leap" "$work/bin/leap"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
PATH=$work/bin:$PATH python3 -B - "$repo" "$work/proj" "${sandbox[@]}" <<'PY'
import json, os, subprocess, sys
from pathlib import Path

repo, proj, sandbox = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:]
sys.path.insert(0, str(repo / "bench/lsp"))
from diff import LspClient

# Its first process is a shell, as in a sandbox.
inside = [*sandbox, "bash", "-c", '"$@"; exit $?', "sandbox"]
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\n')
(proj / "Proj/A.lean").write_text("def a := 1\ntheorem a_eq : a = 1 := rfl\n")
(proj / "Proj/B.lean").write_text("import Proj.A\n#eval a + 1\ntheorem b (n : Nat) : n + a = n + 1 := rfl\n")
(proj / "Proj/C.lean").write_text("import Lean\nopen Lean\nrun_cmd logInfo \"c\"\n")
(proj / "Proj.lean").write_text("import Proj.B\nimport Proj.C\n")

def run(*command, env=None):
    done = subprocess.run(command, cwd=proj, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600)
    return done.returncode, done.stdout

code, out = run(*inside, "leap", "build", "--no-cache", "--offline", env={**os.environ, "LEAP_PROFILE_BUILD": "1"})
assert code == 0 and "Proj/B.lean:2:0: 2" in out and "Proj/C.lean:3:0: c" in out, (code, out)
samples = [json.loads(line) for file in proj.glob(".lake/leap/**/memory-samples.jsonl") for line in file.read_text().splitlines()]
# The build, its kernel process and one that elaborates. One that is ending has none.
assert any(sum(p["rss"] is not None for p in s["processes"]) >= 3 for s in samples), samples

(proj / "Proj/A.lean").write_text("def a := 1\ntheorem a_eq : a = 1 := rfl\ndef a' := 5\n")
(proj / "Proj/B.lean").write_text("import Proj.A\n#eval a' + 1\ntheorem b (n : Nat) : n + a = n + 1 := rfl\n")
code, out = run(*inside, "leap", "build", "--no-cache", "--offline")
assert code == 0 and "Proj/B.lean:2:0: 6" in out, (code, out)
(proj / "Proj/B.lean").write_text("import Proj.A\ntheorem b (n : Nat) : n + a = n + 2 := rfl\n")
code, out = run(*inside, "leap", "build", "--no-cache", "--offline")
assert code == 1 and "Proj/B.lean:2:" in out, (code, out)
code, out = run(*inside, "leap", "lean", "Proj/A.lean")
assert code == 0, (code, out)

client = LspClient([*inside, "leap", "serve"], proj)
client.start()
try:
    client.initialize(proj.as_uri())
    # The second file's worker is forked from what the first one's started.
    for name in ["A", "C"]:
        uri = (proj / f"Proj/{name}.lean").as_uri()
        text = (proj / f"Proj/{name}.lean").read_text()
        client.did_open(uri, text + "#eval 40 + 1\n", 1)
        client.wait_for_diagnostics(uri, 1)
        assert "41" in [d["message"].strip() for d in client.diagnostics.get(uri)], client.diagnostics.get(uri)
        client.did_change(uri, 2, [{"text": text + "#eval 40 + 2\n"}])
        client.wait_for_diagnostics(uri, 2)
        assert "42" in [d["message"].strip() for d in client.diagnostics.get(uri)], client.diagnostics.get(uri)
finally:
    client.close()

# The user's cache is read-only, so the outer command has a run of its own, which the one inside finds without being told.
(proj / "Proj/B.lean").write_text("import Proj.A\n")
cache = Path(os.environ["HOME"], ".cache/leap")
cache.chmod(0o555)
stripped = ["env", "-i", *(f"{v}={os.environ[v]}" for v in ("HOME", "PATH", "ELAN_HOME", "LEAP_NATIVE") if v in os.environ)]
code, out = run("leap", "env", "bash", "-c", '[ -n "$LEAP_RUN_CACHE_DIR" ] && touch "$LEAP_RUN_CACHE_DIR/outer" && "$@" && [ -f "$LEAP_RUN_CACHE_DIR/outer" ]',
                "outer", *stripped, *inside, "timeout", "300", "leap", "build", "--offline")
assert code == 0 and "waiting for another leap run" not in out, (code, out)
PY
echo "leap-build foreign-proc: pass"
