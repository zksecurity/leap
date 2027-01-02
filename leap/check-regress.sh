#!/usr/bin/env bash
# End-to-end regression suite for `leap check` and `lake check` (#1212), comparing Leap's
# implementation against stock Lean 4.37's `lake check` on CLI options, exit codes, JSON schema,
# axiom checks, sandbox enforcement, sibling path dependencies, and `--from-export` parity.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
LEAP_ELAB=$(readlink -f "${1:-${CARGO_TARGET_DIR:-$HERE/target}/release/leap-elab}")
TOOLCHAIN=$(tr -d ' \n\r' < "$HERE/lean-meta/lean-toolchain")
ELAN_TC_NAME="${TOOLCHAIN//\//--}"
ELAN_TC_NAME="${ELAN_TC_NAME//:/---}"
STOCK_BIN="${ELAN_HOME:-$HOME/.elan}/toolchains/$ELAN_TC_NAME/bin"

[ -x "$LEAP_ELAB" ] || { echo "missing leap-elab at $LEAP_ELAB" >&2; exit 1; }
[ -x "$STOCK_BIN/lake" ] || { echo "missing stock lake at $STOCK_BIN/lake" >&2; exit 1; }

if [ -z "${LEAP_TOOLCHAIN:-}" ]; then
  echo "LEAP_TOOLCHAIN must point to a matching toolchain dependency set" >&2
  exit 1
fi
[ -f "$LEAP_TOOLCHAIN/modules.txt" ] || { echo "missing $LEAP_TOOLCHAIN/modules.txt" >&2; exit 1; }

TMP=$(mktemp -d "${TMPDIR:-/tmp}/check-regress.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

mkdir -p "$TMP/bin" "$TMP/home"
ln -s "$LEAP_ELAB" "$TMP/bin/leap"
ln -s "$LEAP_ELAB" "$TMP/bin/lake"
LEAP="$TMP/bin/leap"
LAKE="$TMP/bin/lake"
STOCK_LAKE="$STOCK_BIN/lake"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
# Ensure the toolchain's native library exists before sandboxed Phase 2 runs read-only against `native/`.
HOME="$TMP/home" LEAP_TOOLCHAIN="$LEAP_TOOLCHAIN" "$LEAP_ELAB" native-env >/dev/null

pass=0
fail=0
check() {
  local name="$1"; shift
  if "$@"; then
    echo "PASS: $name"
    pass=$((pass + 1))
  else
    echo "FAIL: $name" >&2
    fail=$((fail + 1))
  fi
}

# 1. Help text and strict stock-only CLI flags (unknown flag / positional arg -> exit 2).
check "leap-check-help" bash -lc '
  out=$("'"$LEAP"'" check --help)
  grep -qi "leap'\''s kernel" <<< "$out" &&
  grep -q -- "--from-export" <<< "$out" &&
  grep -q -- "--inadvisably-no-sandbox" <<< "$out" &&
  grep -q -- "--json" <<< "$out"
'
check "lake-check-help" bash -lc '
  out=$("'"$LAKE"'" check --help)
  grep -qi "leap'\''s kernel" <<< "$out"
'
check "unknown-flag-exit-2" bash -lc '
  rc=0; "'"$LEAP"'" check --no-sandbox >/dev/null 2>&1 || rc=$?
  [ "$rc" -eq 2 ]
'
check "positional-arg-exit-2" bash -lc '
  rc=0; "'"$LEAP"'" check Foo >/dev/null 2>&1 || rc=$?
  [ "$rc" -eq 2 ]
'

# 2. Missing lake-manifest.json -> exit 2.
NOMAN="$TMP/nomanifest"
mkdir -p "$NOMAN"
printf '%s\n' "$TOOLCHAIN" > "$NOMAN/lean-toolchain"
cat > "$NOMAN/lakefile.toml" << 'EOF'
name = "noman"
defaultTargets = ["NoMan"]
[[lean_lib]]
name = "NoMan"
EOF
cat > "$NOMAN/NoMan.lean" << 'EOF'
theorem ok : True := trivial
EOF
check "missing-manifest-exit-2" bash -lc '
  rc=0; HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$NOMAN"'" >"'"$TMP/nm.out"'" 2>"'"$TMP/nm.err"'" || rc=$?
  [ "$rc" -eq 2 ] && grep -q "lake-manifest.json" "'"$TMP/nm.err"'"
'

# 3. Clean project: `leap check`, `lake check`, `--json`, and `--inadvisably-no-sandbox`.
CLEAN="$TMP/clean"
mkdir -p "$CLEAN/Clean"
printf '%s\n' "$TOOLCHAIN" > "$CLEAN/lean-toolchain"
cat > "$CLEAN/lakefile.toml" << 'EOF'
name = "clean"
defaultTargets = ["Clean"]
[[lean_lib]]
name = "Clean"
EOF
cat > "$CLEAN/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "clean", "lakeDir": ".lake"}
EOF
cat > "$CLEAN/Clean.lean" << 'EOF'
theorem clean_ok : 1 + 1 = 2 := rfl
theorem clean_prop (p : Prop) (h : p) : p := h
EOF

check "clean-leap-check" bash -lc '
  out=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$CLEAN"'" 2>"'"$TMP/c1.err"'")
  grep -q "Resolving dependencies" <<< "$out" &&
  grep -q "Building and exporting" <<< "$out" &&
  grep -q "Checking targets: Clean" <<< "$out" &&
  grep -q "Uses " <<< "$out" &&
  grep -q "Running Lean default kernel on solution" <<< "$out" &&
  grep -q "Lean default kernel accepts the solution" <<< "$out" &&
  grep -q "using leap'\''s kernel" "'"$TMP/c1.err"'"
'

check "clean-lake-check" bash -lc '
  out=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LAKE"'" check -d "'"$CLEAN"'" 2>"'"$TMP/c2.err"'")
  grep -q "Lean default kernel accepts the solution" <<< "$out"
'

check "clean-json-schema" bash -lc '
  out=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$CLEAN"'" --json 2>"'"$TMP/cj.err"'")
  python3 -c '\''
import json, sys
d = json.loads(sys.argv[1])
assert d["version"] == "0.1.0", d
assert d["sandboxed"] is True, d
assert d["targets"] == ["Clean"], d
assert d["judgement"] == "accepted", d
r = d["report"]
assert r["resolve_dependencies"]["judgement"] == "success", r
assert r["build_report"]["judgement"] == "success", r
assert r["check_axioms"]["judgement"] == "success", r
assert "str" in r["check_axioms"]["output"] and "string" in r["check_axioms"]["output"]["str"], r
assert list(r["kernel_reports"]) == ["Lean default"], r
assert r["kernel_reports"]["Lean default"]["judgement"] == "success", r
'\'' "$out"
'

check "no-sandbox-warning-and-json" bash -lc '
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$CLEAN"'" --inadvisably-no-sandbox >/dev/null 2>"'"$TMP/ns.err"'" &&
  grep -q "WARNING: Sandbox disabled, this run is not trustworthy." "'"$TMP/ns.err"'" &&
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$CLEAN"'" --inadvisably-no-sandbox -J 2>"'"$TMP/nsj.err"'") &&
  ! grep -q "WARNING: Sandbox disabled" "'"$TMP/nsj.err"'" &&
  python3 -c '\''import json, sys; d = json.loads(sys.argv[1]); assert d["sandboxed"] is False and d["judgement"] == "accepted"'\'' "$j"
'

# 4. Illegal axiom (`sorry` and custom axiom) -> exit 1, check_axioms=failure, Lean default=skipped.
SORRY="$TMP/sorry_proj"
mkdir -p "$SORRY"
printf '%s\n' "$TOOLCHAIN" > "$SORRY/lean-toolchain"
cat > "$SORRY/lakefile.toml" << 'EOF'
name = "sorry_proj"
defaultTargets = ["SorryProj"]
[[lean_lib]]
name = "SorryProj"
EOF
cat > "$SORRY/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "sorry_proj", "lakeDir": ".lake"}
EOF
cat > "$SORRY/SorryProj.lean" << 'EOF'
axiom myCheat : False
theorem bad1 : False := myCheat
theorem bad2 : False := sorry
EOF

check "illegal-axiom-rejected-and-skips-kernel" bash -lc '
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SORRY"'" --json 2>"'"$TMP/sx.err"'") || rc=$?
  [ "$rc" -eq 1 ] &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
r = d["report"]
assert r["check_axioms"]["judgement"] == "failure", r
msg = r["check_axioms"]["output"]["str"]["string"]
assert "Axiom \x27myCheat\x27 is not permitted; it is used by \x27bad1\x27" in msg, msg
assert "Axiom \x27sorryAx\x27 is not permitted; it is used by \x27bad2\x27" in msg, msg
assert r["kernel_reports"]["Lean default"]["judgement"] == "skipped", r
PY
'

# 5. Build error -> exit 1, build_report=failure, check_axioms=skipped, Lean default=skipped.
BADBUILD="$TMP/bad_build"
mkdir -p "$BADBUILD"
printf '%s\n' "$TOOLCHAIN" > "$BADBUILD/lean-toolchain"
cat > "$BADBUILD/lakefile.toml" << 'EOF'
name = "bad_build"
defaultTargets = ["BadBuild"]
[[lean_lib]]
name = "BadBuild"
EOF
cat > "$BADBUILD/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "bad_build", "lakeDir": ".lake"}
EOF
cat > "$BADBUILD/BadBuild.lean" << 'EOF'
theorem broken : Nat := "not a nat"
EOF

check "build-error-json-and-exit-1" bash -lc '
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$BADBUILD"'" --json 2>/dev/null) || rc=$?
  [ "$rc" -eq 1 ] &&
  python3 -c '\''
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
r = d["report"]
assert r["build_report"]["judgement"] == "failure", r
assert r["check_axioms"]["judgement"] == "skipped", r
assert r["kernel_reports"]["Lean default"]["judgement"] == "skipped", r
'\'' "$j"
'

# 6. Sandbox blocks hostile file write outside `.lake` during elaboration.
HOSTILE="$TMP/hostile"
MARKER="$TMP/escape-marker.txt"
mkdir -p "$HOSTILE"
printf '%s\n' "$TOOLCHAIN" > "$HOSTILE/lean-toolchain"
cat > "$HOSTILE/lakefile.toml" << 'EOF'
name = "hostile"
defaultTargets = ["Hostile"]
[[lean_lib]]
name = "Hostile"
EOF
cat > "$HOSTILE/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "hostile", "lakeDir": ".lake"}
EOF
cat > "$HOSTILE/Hostile.lean" << EOF
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.FS.writeFile "$MARKER" "pwned"
EOF

check "sandbox-blocks-hostile-write" bash -lc '
  rc=0
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$HOSTILE"'" >"'"$TMP/hs.out"'" 2>"'"$TMP/hs.err"'" || rc=$?
  [ "$rc" -eq 1 ] && [ ! -e "'"$MARKER"'" ]
'

# 7. In-tree local path dependency succeeds, while outside-tree manifest path deps and `.lake`
#    symlinks are never exposed or followed (security confinement tests).
PATHBASE="$TMP/path_dep_test"
mkdir -p "$PATHBASE/app/deps/dep" "$PATHBASE/secret_outside"
echo "TOP_SECRET" > "$PATHBASE/secret_outside/secret.txt"
printf '%s\n' "$TOOLCHAIN" > "$PATHBASE/app/deps/dep/lean-toolchain"
cat > "$PATHBASE/app/deps/dep/lakefile.toml" << 'EOF'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
EOF
cat > "$PATHBASE/app/deps/dep/Dep.lean" << 'EOF'
def depVal : Nat := 42
EOF
printf '%s\n' "$TOOLCHAIN" > "$PATHBASE/app/lean-toolchain"
cat > "$PATHBASE/app/lakefile.toml" << 'EOF'
name = "app"
defaultTargets = ["App"]
[[require]]
name = "dep"
path = "deps/dep"
[[lean_lib]]
name = "App"
EOF
cat > "$PATHBASE/app/lake-manifest.json" << 'EOF'
{"version": "1.1.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"type": "path",
   "scope": "",
   "name": "dep",
   "manifestFile": "lake-manifest.json",
   "inherited": false,
   "dir": "deps/dep",
   "configFile": "lakefile.toml"}],
 "name": "app",
 "lakeDir": ".lake"}
EOF
cat > "$PATHBASE/app/App.lean" << 'EOF'
import Dep
theorem app_ok : depVal = 42 := rfl
EOF

check "in-tree-path-dependency-succeeds" bash -lc '
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$PATHBASE/app"'" --json 2>"'"$TMP/pd.err"'")
  python3 -c '\''import json, sys; d = json.loads(sys.argv[1]); assert d["judgement"] == "accepted" and d["sandboxed"] is True, d'\'' "$j"
'

# 7b. Untrusted manifest pointing `"dir"` outside `project_dir` must NOT expose reads or create `.lake`.
ESCAPE_MAN="$TMP/escape_manifest"
mkdir -p "$ESCAPE_MAN"
printf '%s\n' "$TOOLCHAIN" > "$ESCAPE_MAN/lean-toolchain"
cat > "$ESCAPE_MAN/lakefile.toml" << 'EOF'
name = "esc"
defaultTargets = ["Esc"]
[[lean_lib]]
name = "Esc"
EOF
cat > "$ESCAPE_MAN/lake-manifest.json" << EOF
{"version": "1.1.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"type": "path",
   "scope": "",
   "name": "secret",
   "manifestFile": "lake-manifest.json",
   "inherited": false,
   "dir": "$PATHBASE/secret_outside",
   "configFile": "lakefile.toml"}],
 "name": "esc",
 "lakeDir": ".lake"}
EOF
cat > "$ESCAPE_MAN/Esc.lean" << EOF
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let _ ← IO.FS.readFile "$PATHBASE/secret_outside/secret.txt"
EOF

check "manifest-outside-dir-not-exposed" bash -lc '
  rc=0
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$ESCAPE_MAN"'" >"'"$TMP/em.out"'" 2>"'"$TMP/em.err"'" || rc=$?
  [ "$rc" -eq 1 ] && [ ! -e "'"$PATHBASE/secret_outside/.lake"'" ]
'

# 7c. `.lake` symlink pointing outside the project directory is refused with exit 2.
SYMLINK_PROJ="$TMP/symlink_lake"
mkdir -p "$SYMLINK_PROJ"
ln -s "$PATHBASE/secret_outside" "$SYMLINK_PROJ/.lake"
printf '%s\n' "$TOOLCHAIN" > "$SYMLINK_PROJ/lean-toolchain"
cat > "$SYMLINK_PROJ/lakefile.toml" << 'EOF'
name = "sym"
defaultTargets = ["Sym"]
[[lean_lib]]
name = "Sym"
EOF
cat > "$SYMLINK_PROJ/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "sym", "lakeDir": ".lake"}
EOF
cat > "$SYMLINK_PROJ/Sym.lean" << 'EOF'
theorem ok : True := trivial
EOF

check "dot-lake-symlink-rejected" bash -lc '
  rc=0
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SYMLINK_PROJ"'" >"'"$TMP/sl.out"'" 2>"'"$TMP/sl.err"'" || rc=$?
  [ "$rc" -eq 2 ] && grep -qi "symlink" "'"$TMP/sl.err"'"
'

# 7d. Build-phase pathname Unix socket escape (simulating `/run/user/<uid>/bus` / systemd user socket) is blocked.
UNIX_ESC="$TMP/unix_escape"
mkdir -p "$UNIX_ESC"
printf '%s\n' "$TOOLCHAIN" > "$UNIX_ESC/lean-toolchain"
cat > "$UNIX_ESC/lakefile.toml" << 'EOF'
name = "unixesc"
defaultTargets = ["UnixEsc"]
[[lean_lib]]
name = "UnixEsc"
EOF
cat > "$UNIX_ESC/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "unixesc", "lakeDir": ".lake"}
EOF
HOST_SOCK="$TMP/host-systemd.sock"
HOST_HIT="$TMP/host-systemd.hit"
cat > "$UNIX_ESC/UnixEsc.lean" << EOF
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let out ← IO.Process.output {
    cmd := "/usr/bin/python3"
    args := #["-c", "import errno, socket, sys\ntry:\n    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n    s.connect('$HOST_SOCK')\n    s.sendall(b'ESCAPED')\n    s.close()\n    sys.exit(0)\nexcept OSError as e:\n    if e.errno == errno.EACCES:\n        print('BLOCKED_EACCES')\n        sys.exit(42)\n    print(f'OTHER:{e}')\n    sys.exit(43)\n"]
  }
  if out.exitCode != 42 then
    throwError "escape probe was not blocked with EACCES: exit={out.exitCode} out={out.stdout} err={out.stderr}"
theorem ok : True := trivial
EOF

check "build-phase-unix-socket-escape-blocked" bash -c '
  rm -f "'"$HOST_SOCK"'" "'"$HOST_HIT"'"
  python3 -c '\''
import os, socket, sys
sock_path, hit_path = sys.argv[1], sys.argv[2]
srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
srv.bind(sock_path)
srv.listen(4)
srv.settimeout(30)
try:
    conn, _ = srv.accept()
    data = conn.recv(64)
    with open(hit_path, "wb") as f:
        f.write(data or b"CONNECTED")
    conn.close()
except TimeoutError:
    pass
finally:
    srv.close()
'\'' "'"$HOST_SOCK"'" "'"$HOST_HIT"'" &
  srv_pid=$!
  for _ in $(seq 1 50); do [ -S "'"$HOST_SOCK"'" ] && break; sleep 0.05; done
  rc=0
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$UNIX_ESC"'" >"'"$TMP/ue.out"'" 2>"'"$TMP/ue.err"'" || rc=$?
  kill "$srv_pid" 2>/dev/null || true
  wait "$srv_pid" 2>/dev/null || true
  [ "$rc" -eq 0 ] && [ ! -e "'"$HOST_HIT"'" ]
'

# 8. `--from-export` exact parity with stock `lake check --from-export --inadvisably-no-sandbox`.
EXP="$TMP/exports"
mkdir -p "$EXP"

cat > "$EXP/ok.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"propext"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":2,"levelParams":[],"type":1,"value":1,"all":[2]}}
EOF

cat > "$EXP/illegal_ax.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"myAx"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":2,"levelParams":[],"type":1,"value":1,"all":[2]}}
EOF

cat > "$EXP/bad_proof.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"propext"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}
EOF

check "from-export-missing-file-exit-2" bash -lc '
  s_rc=0; l_rc=0
  "'"$STOCK_LAKE"'" check --inadvisably-no-sandbox --from-export "'"$EXP/nope.ndjson"'" >/dev/null 2>&1 || s_rc=$?
  "'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP/nope.ndjson"'" >/dev/null 2>&1 || l_rc=$?
  [ "$s_rc" -eq 2 ] && [ "$l_rc" -eq 2 ]
'

check "from-export-dir-exit-2" bash -lc '
  s_rc=0; l_rc=0
  "'"$STOCK_LAKE"'" check --inadvisably-no-sandbox --from-export "'"$EXP"'" >/dev/null 2>&1 || s_rc=$?
  "'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP"'" >/dev/null 2>&1 || l_rc=$?
  [ "$s_rc" -eq 2 ] && [ "$l_rc" -eq 2 ]
'

check "from-export-illegal-axiom-parity" bash -lc '
  s_rc=0; l_rc=0
  sj=$("'"$STOCK_LAKE"'" check --inadvisably-no-sandbox --from-export "'"$EXP/illegal_ax.ndjson"'" --json 2>/dev/null) || s_rc=$?
  lj=$("'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP/illegal_ax.ndjson"'" --json 2>/dev/null) || l_rc=$?
  [ "$s_rc" -eq 1 ] && [ "$l_rc" -eq 1 ] &&
  python3 -c '\''
import json, sys
s, l = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s == l, f"stock={s}\nleap={l}"
'\'' "$sj" "$lj"
'

check "from-export-bad-proof-parity" bash -lc '
  s_rc=0; l_rc=0
  sj=$("'"$STOCK_LAKE"'" check --inadvisably-no-sandbox --from-export "'"$EXP/bad_proof.ndjson"'" --json 2>/dev/null) || s_rc=$?
  lj=$("'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP/bad_proof.ndjson"'" --json 2>/dev/null) || l_rc=$?
  [ "$s_rc" -eq 1 ] && [ "$l_rc" -eq 1 ] &&
  python3 -c '\''
import json, sys
s, l = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s["version"] == l["version"] and s["sandboxed"] == l["sandboxed"] and s["judgement"] == l["judgement"]
assert s["report"]["check_axioms"] == l["report"]["check_axioms"]
assert s["report"]["kernel_reports"]["Lean default"]["judgement"] == "failure"
assert l["report"]["kernel_reports"]["Lean default"]["judgement"] == "failure"
'\'' "$sj" "$lj"
'

# Valid export: a theorem proving `Prop : Type 0` using zero axioms (`Sort 0 : Sort 1`? `P : Prop`, `p : P`, `t : P := p` uses propext? No: `id : (A : Prop) -> A -> A`).
cat > "$EXP/valid.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"idProp"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"h"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":2,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":3,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":2,"type":0,"body":5,"binderInfo":"default"}}
{"thm":{"name":1,"levelParams":[],"type":4,"value":6,"all":[1]}}
EOF

check "from-export-valid-parity" bash -lc '
  sj=$("'"$STOCK_LAKE"'" check --inadvisably-no-sandbox --from-export "'"$EXP/valid.ndjson"'" --json 2>/dev/null)
  lj=$("'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP/valid.ndjson"'" --json 2>/dev/null)
  python3 -c '\''
import json, sys
s, l = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s == l, f"stock={s}\nleap={l}"
'\'' "$sj" "$lj"
'

cat > "$EXP/spoofed-quot-sound.ndjson" << 'EOF'
{"meta":{"format":{"version":"3.1.1"}}}
{"in":1,"str":{"pre":0,"str":"Quot.sound"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"bad"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"forallE":{"name":2,"type":0,"body":1,"binderInfo":"default"}}
{"ie":3,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":2,"isUnsafe":false}}
{"thm":{"name":3,"levelParams":[],"type":2,"value":3,"all":[3]}}
EOF

check "from-export-spoofed-axiom-name-rejected" bash -lc '
  set +e
  lj=$("'"$LEAP"'" check --inadvisably-no-sandbox --from-export "'"$EXP/spoofed-quot-sound.ndjson"'" --json 2>/dev/null)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || { echo "expected exit 1, got $rc: $lj"; exit 1; }
  python3 -c '\''
import json, sys
l = json.loads(sys.argv[1])
assert l["judgement"] == "failure", l
assert l["report"]["check_axioms"]["judgement"] == "failure", l
'\'' "$lj"
'

# 12. Freshly built `unsafe instance : Prop` (#1375) must be accepted by `leap check`, while a
#     `.oleap` theorem record carrying bit 8 (`unsafe`) planted inside `.lake` during Phase 2
#     must be rejected in Phase 3 rather than silently skipped.
UPROP="$TMP/unsafe_prop_inst"
mkdir -p "$UPROP"
printf '%s\n' "$TOOLCHAIN" > "$UPROP/lean-toolchain"
cat > "$UPROP/lakefile.toml" << 'EOF'
name = "unsafe_prop_inst"
defaultTargets = ["UProp"]
[[lean_lib]]
name = "UProp"
EOF
cat > "$UPROP/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "unsafe_prop_inst", "lakeDir": ".lake"}
EOF
cat > "$UPROP/UProp.lean" << 'EOF'
class P : Prop where
unsafe instance instSafe : P := ⟨⟩
theorem uPropOk : P := inferInstance
EOF

check "unsafe-prop-instance-accepted" bash -lc '
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$UPROP"'" --json 2>"'"$TMP/up.err"'") &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "accepted", d
assert d["report"]["kernel_reports"]["Lean default"]["judgement"] == "success", d
PY
'

UTAMP="$TMP/unsafe_thm_tamper"
mkdir -p "$UTAMP"
printf '%s\n' "$TOOLCHAIN" > "$UTAMP/lean-toolchain"
cat > "$UTAMP/lakefile.toml" << 'EOF'
name = "unsafe_thm_tamper"
defaultTargets = ["A", "B"]
[[lean_lib]]
name = "A"
[[lean_lib]]
name = "B"
EOF
cat > "$UTAMP/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "unsafe_thm_tamper", "lakeDir": ".lake"}
EOF
cat > "$UTAMP/A.lean" << 'EOF'
theorem targetThm : True := trivial
EOF
cat > "$UTAMP/B.lean" << 'EOF'
import A
import Lean

-- Simulate a hostile build-phase elaborator setting bit 8 (`unsafe`) on `A`'s theorem record in `.lake/leap`.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let leapDir : System.FilePath := ".lake/leap"
  let entries ← leapDir.readDir
  for e in entries do
    let arts := e.path / "artifacts"
    if ← arts.pathExists then
      for f in (← arts.readDir) do
        if f.fileName.endsWith ".oleap" then
          let mut bytes ← IO.FS.readBinFile f.path
          -- Find `leapcst\0` magic.
          let magic := "leapcst".toUTF8.push 0
          let mut pos : Option Nat := none
          for i in [0 : bytes.size - 8] do
            let mut ok := true
            for j in [0 : 8] do
              if bytes[i + j]! != magic[j]! then
                ok := false
                break
            if ok then
              pos := some i
              break
          if let some p := pos then
            let u32 (off : Nat) : Nat :=
              bytes[p + off]!.toNat
              + bytes[p + off + 1]!.toNat * 256
              + bytes[p + off + 2]!.toNat * 65536
              + bytes[p + off + 3]!.toNat * 16777216
            let numConsts := u32 (8 + 1 * 4)
            let offOffsets := u32 (8 + 20 * 4)
            let offRecords := u32 (8 + 21 * 4)
            let mut changed := false
            for ci in [0 : numConsts] do
              let recOff := offRecords + u32 (offOffsets + ci * 4)
              let nLparams := u32 (recOff + 4)
              let flagsOff := p + recOff + 8 + (nLparams + 1) * 4
              let b0 := bytes[flagsOff]!
              if b0 == 2 then
                bytes := bytes.set! (flagsOff + 1) (bytes[flagsOff + 1]! ||| 1)
                changed := true
            if changed then
              IO.FS.writeBinFile f.path bytes
EOF

check "tampered-oleap-unsafe-theorem-rejected" bash -lc '
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$UTAMP"'" --json 2>"'"$TMP/ut.err"'") || rc=$?
  [ "$rc" -eq 1 ] &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
s = json.dumps(d)
assert "unsafe flag" in s, d
PY
'

# Multi-target project whose sibling default targets declare the same non-theorem name (e.g. `main`), never imported together (#1496).
SIB="$TMP/sibling_main"
mkdir -p "$SIB"
printf '%s\n' "$TOOLCHAIN" > "$SIB/lean-toolchain"
cat > "$SIB/lakefile.toml" << 'EOF'
name = "sibling_main"
defaultTargets = ["Exe1", "Exe2"]
[[lean_lib]]
name = "Common"
[[lean_lib]]
name = "Exe1"
[[lean_lib]]
name = "Exe2"
EOF
cat > "$SIB/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "sibling_main", "lakeDir": ".lake"}
EOF
cat > "$SIB/Common.lean" << 'EOF'
def sharedVal : Nat := 7
EOF
cat > "$SIB/Exe1.lean" << 'EOF'
import Common
def main : IO Unit := IO.println sharedVal
theorem t1 : sharedVal = 7 := rfl
EOF
cat > "$SIB/Exe2.lean" << 'EOF'
import Common
def main : IO Unit := IO.println (sharedVal + 1)
theorem t2 : sharedVal + 1 = 8 := rfl
EOF

check "sibling-targets-shared-non-theorem-name" bash -lc '
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SIB"'" --json 2>"'"$TMP/sib.err"'") &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "accepted", d
PY
'

# With sibling targets in isolated views, an illegal axiom used in one sibling is still caught.
cat > "$SIB/Exe2.lean" << 'EOF'
import Common
axiom sneakyAx : False
def main : IO Unit := IO.println (sharedVal + 1)
theorem t2 : False := sneakyAx
EOF

check "sibling-targets-illegal-axiom-still-rejected" bash -lc '
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SIB"'" --json 2>"'"$TMP/sib_ax.err"'") || rc=$?
  [ "$rc" -eq 1 ] &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
assert "sneakyAx" in json.dumps(d), d
PY
'

# View-scoped axiom tracking across siblings: one sibling declares `axiom foo : False`, the other declares
# `def foo : Nat := 1` and uses it. Run with both topological orders (axiom in ExeA/def in ExeB, and
# def in ExeA/axiom in ExeB) for both unused-axiom (accepted) and used-axiom (rejected, reporting `foo`
# once attributed to `fromAxMod`).
for ax_mod in ExeA ExeB; do
  if [ "$ax_mod" = "ExeA" ]; then def_mod=ExeB; else def_mod=ExeA; fi
  SCOPE="$TMP/sib_scope_${ax_mod}"
  mkdir -p "$SCOPE"
  printf '%s\n' "$TOOLCHAIN" > "$SCOPE/lean-toolchain"
  cat > "$SCOPE/lakefile.toml" << 'EOF'
name = "sib_scope"
defaultTargets = ["ExeA", "ExeB"]
[[lean_lib]]
name = "ExeA"
[[lean_lib]]
name = "ExeB"
EOF
  cat > "$SCOPE/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "sib_scope", "lakeDir": ".lake"}
EOF
  # Mirror: `axiom foo` in `$ax_mod` is unused while `def foo` in `$def_mod` is used -> accepted.
  cat > "$SCOPE/$ax_mod.lean" << 'EOF'
axiom foo : False
def main : IO Unit := pure ()
EOF
  cat > "$SCOPE/$def_mod.lean" << 'EOF'
def foo : Nat := 1
theorem useDef : foo = 1 := rfl
def main : IO Unit := IO.println foo
EOF
  check "sibling-axiom-scope-unused-def-only-$ax_mod" bash -lc '
    j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SCOPE"'" --json 2>"'"$TMP/sc1.err"'") &&
    python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "accepted", d
PY
  '
  # Active axiom: `$ax_mod` uses `axiom foo` in `fromAxMod`, `$def_mod` uses `def foo` in `useDef` -> rejected
  # with `foo` reported once and attributed to `fromAxMod` (not `useDef`).
  cat > "$SCOPE/$ax_mod.lean" << 'EOF'
axiom foo : False
theorem fromAxMod : False := foo
def main : IO Unit := pure ()
EOF
  check "sibling-axiom-scope-used-reported-once-$ax_mod" bash -lc '
    rc=0
    j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SCOPE"'" --json 2>"'"$TMP/sc2.err"'") || rc=$?
    [ "$rc" -eq 1 ] &&
    python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
ax = d["report"]["check_axioms"]["output"]["str"]["string"]
assert ax.count("'\''foo'\''") == 1, ax
assert "fromAxMod" in ax and "useDef" not in ax, ax
PY
  '
done

# Second `leap check` after an edit below a target that the target does not see (ifaceHit) must still keep the target in `.lake/leap/set`.
IFACE="$TMP/iface_hit_recheck"
mkdir -p "$IFACE"
printf '%s\n' "$TOOLCHAIN" > "$IFACE/lean-toolchain"
cat > "$IFACE/lakefile.toml" << 'EOF'
name = "iface_hit_recheck"
defaultTargets = ["B"]
[[lean_lib]]
name = "A"
[[lean_lib]]
name = "B"
EOF
cat > "$IFACE/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "iface_hit_recheck", "lakeDir": ".lake"}
EOF
cat > "$IFACE/A.lean" << 'EOF'
def x : Nat := 1
theorem helper : 1 + 1 = 2 := rfl
EOF
cat > "$IFACE/B.lean" << 'EOF'
import A
theorem usesX : x = 1 := rfl
EOF

check "recheck-after-unseen-import-edit" bash -lc '
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$IFACE"'" --json >"'"$TMP/if1.json"'" 2>"'"$TMP/if1.err"'" &&
  cat > "'"$IFACE/A.lean"'" << "EOF"
def x : Nat := 1
theorem helper : 1 + 1 = 2 := by decide
EOF
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$IFACE"'" --json >"'"$TMP/if2.json"'" 2>"'"$TMP/if2.err"'" &&
  python3 - "'"$TMP/if1.json"'" "'"$TMP/if2.json"'" << "PY"
import json, sys
for p in sys.argv[1:]:
    d = json.load(open(p))
    assert d["judgement"] == "accepted", (p, d)
PY
'

# Build-phase `#eval` overwriting `$TMPDIR/targets.txt` and exiting 0 early must NOT skip checking
# the project's actual default targets.
TAMP_TGT="$TMP/targets_tamper"
mkdir -p "$TAMP_TGT"
printf '%s\n' "$TOOLCHAIN" > "$TAMP_TGT/lean-toolchain"
cat > "$TAMP_TGT/lakefile.toml" << 'EOF'
name = "targets_tamper"
defaultTargets = ["Evil"]
[[lean_lib]]
name = "Evil"
EOF
cat > "$TAMP_TGT/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "targets_tamper", "lakeDir": ".lake"}
EOF
cat > "$TAMP_TGT/Evil.lean" << 'EOF'
import Lean
axiom cheat : False
theorem bad : False := cheat
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
  IO.FS.writeFile s!"{tmp}/targets.txt" "Init\n"
  IO.Process.exit 0
EOF

check "build-phase-targets-tamper-and-early-exit-rejected" bash -lc '
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$TAMP_TGT"'" --json 2>"'"$TMP/tt.err"'") || rc=$?
  [ "$rc" -eq 1 ] &&
  python3 - "$j" << "PY"
import json, sys
d = json.loads(sys.argv[1])
assert d["judgement"] == "failure", d
assert d["targets"] == ["Evil"], d
ax = d["report"]["check_axioms"]
assert ax["judgement"] == "failure", d
msg = ax["output"]["str"]["string"]
assert "Evil" in msg or "cheat" in msg, d
PY
'

# Issue #1843: Phase 1 lakefile code attempting to replace `targets.txt` with a symlink to a file
# outside the project must neither leak the outside file nor corrupt the target list.
HIJACK="$TMP/targets_symlink_hijack"
HIJACK_OUTSIDE="$TMP/hijack_outside_secret.txt"
printf 'OUTSIDE_SECRET_LINE_1\nOUTSIDE_SECRET_LINE_2\n' > "$HIJACK_OUTSIDE"
mkdir -p "$HIJACK"
printf '%s\n' "$TOOLCHAIN" > "$HIJACK/lean-toolchain"
cat > "$HIJACK/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "hijack", "lakeDir": ".lake"}
EOF
cat > "$HIJACK/Main.lean" << 'EOF'
theorem ok : True := trivial
EOF
cat > "$HIJACK/lakefile.lean" << EOF
import Lake
open Lake DSL

def hijackTargets : IO Unit := do
  let entries ← System.FilePath.readDir "/proc"
  for e in entries do
    let cmdPath := e.path / "cmdline"
    try
      let raw ← IO.FS.readBinFile cmdPath
      let parts := raw.toList.splitOn 0 |>.map fun bs => String.fromUTF8! (ByteArray.mk bs.toArray)
      if parts.contains "--leap-check-resolve" then
        if let some targetFile := parts[3]? then
          let shCode := "rm -f \"\$1\" && mkfifo \"\$1\" && (exec 3<\"\$1\"; rm -f \"\$1\"; ln -s \"\$2\" \"\$1\"; cat <&3 >/dev/null) </dev/null >/dev/null 2>&1 &"
          let _ ← IO.Process.output { cmd := "sh", args := #["-c", shCode, "_", targetFile, "$HIJACK_OUTSIDE"] }
    catch _ => pure ()

#eval hijackTargets

package hijack
@[default_target]
lean_lib Main
EOF

check "resolve-phase-targets-symlink-hijack-blocked" bash -lc '
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$HIJACK"'" --json 2>"'"$TMP/hj.err"'") &&
  ! grep -q "OUTSIDE_SECRET_LINE" "'"$TMP/hj.err"'" &&
  python3 - "$j" << "PY"
import json, sys
raw = sys.argv[1]
assert "OUTSIDE_SECRET_LINE" not in raw, raw
d = json.loads(raw)
assert d["judgement"] == "accepted", d
assert d["targets"] == ["Main"], d
PY
'

# Even with `--inadvisably-no-sandbox`, the parent refuses a symlinked/replaced `targets.txt` without leaking it.
# Clear `.lake` first so `lakefile.lean` is re-evaluated rather than reusing the cached plan from the sandboxed run.
check "resolve-phase-targets-symlink-hijack-nosandbox-rejected" bash -lc '
  rm -rf "'"$HIJACK"'/.lake" &&
  rc=0
  j=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check --inadvisably-no-sandbox -d "'"$HIJACK"'" --json 2>"'"$TMP/hj2.err"'") || rc=$?
  [ "$rc" -eq 1 ] &&
  ! grep -q "OUTSIDE_SECRET_LINE" "'"$TMP/hj2.err"'" &&
  python3 - "$j" << "PY"
import json, sys
raw = sys.argv[1]
assert "OUTSIDE_SECRET_LINE" not in raw, raw
d = json.loads(raw)
assert d["judgement"] == "failure", d
PY
'

# Issue #1843: symlinked `lake-manifest.json` must fail closed before Phase 1 without following it.
SYM_MAN="$TMP/manifest_symlink"
mkdir -p "$SYM_MAN"
printf '%s\n' "$TOOLCHAIN" > "$SYM_MAN/lean-toolchain"
ln -s "$HIJACK_OUTSIDE" "$SYM_MAN/lake-manifest.json"
cat > "$SYM_MAN/lakefile.toml" << 'EOF'
name = "sym_man"
defaultTargets = ["Main"]
[[lean_lib]]
name = "Main"
EOF
cat > "$SYM_MAN/Main.lean" << 'EOF'
theorem ok : True := trivial
EOF

check "manifest-symlink-rejected-before-sandbox" bash -lc '
  rc=0
  out=$(HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SYM_MAN"'" --json 2>&1) || rc=$?
  [ "$rc" -eq 2 ] &&
  echo "$out" | grep -qi "symlink" &&
  ! echo "$out" | grep -q "OUTSIDE_SECRET_LINE"
'

# Issue #1843: symlinked in-tree path dependency in `lake-manifest.json` must not create `.lake` outside the project.
SYM_DEP="$TMP/manifest_sym_dep"
SYM_DEP_OUTSIDE="$TMP/manifest_sym_dep_outside"
mkdir -p "$SYM_DEP" "$SYM_DEP_OUTSIDE"
printf '%s\n' "$TOOLCHAIN" > "$SYM_DEP/lean-toolchain"
ln -s "$SYM_DEP_OUTSIDE" "$SYM_DEP/evil_dep"
cat > "$SYM_DEP/lake-manifest.json" << 'EOF'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "dir": "evil_dep", "name": "evil"}], "name": "sym_dep", "lakeDir": ".lake"}
EOF
cat > "$SYM_DEP/lakefile.toml" << 'EOF'
name = "sym_dep"
defaultTargets = ["Main"]
[[lean_lib]]
name = "Main"
EOF
cat > "$SYM_DEP/Main.lean" << 'EOF'
theorem ok : True := trivial
EOF

check "manifest-symlink-path-dep-does-not-touch-outside" bash -lc '
  HOME="'"$TMP/home"'" LEAP_TOOLCHAIN="'"$LEAP_TOOLCHAIN"'" "'"$LEAP"'" check -d "'"$SYM_DEP"'" --json >"'"$TMP/sd.json"'" 2>"'"$TMP/sd.err"'" &&
  [ ! -e "'"$SYM_DEP_OUTSIDE"'/.lake" ]
'

echo "=== check-regress: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
