#!/usr/bin/env bash
# End-to-end regression suite for `lake setup-file` / `leap setup-file` and `bin/lean --setup` (#1004),
# comparing field-by-field against stock Lean (of the version in lean-meta/lean-toolchain) and verifying artifact-set trust invariants.
set -euo pipefail

BIN="${1:-}"
if [ -z "$BIN" ]; then
  echo "usage: $0 PATH_TO_LEAP_ELAB" >&2
  exit 2
fi
BIN="$(realpath "$BIN")"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TOOLCHAIN="$(tr -d '[:space:]' < "$SCRIPT_DIR/lean-meta/lean-toolchain")"
STOCK_PREFIX="$(elan run "$TOOLCHAIN" lean --print-prefix)"
STOCK_LAKE="$STOCK_PREFIX/bin/lake"
STOCK_LEAN="$STOCK_PREFIX/bin/lean"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leap-setup-file-regress.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

# Create leap/lake/lean symlinked entry points matching the installed release layout.
SHIM_BIN="$TMP/bin"
mkdir -p "$SHIM_BIN"
ln -s "$BIN" "$SHIM_BIN/leap"
ln -s "$BIN" "$SHIM_BIN/lake"
ln -s "$BIN" "$SHIM_BIN/lean"
LEAP_LAKE="$SHIM_BIN/lake"
LEAP_LEAN="$SHIM_BIN/lean"

ELAN_DIR="${ELAN_HOME:-$HOME/.elan}"

PASS=0
FAIL=0

ok() {
  PASS=$((PASS + 1))
  echo "  PASS: $1"
}

fail() {
  FAIL=$((FAIL + 1))
  echo "  FAIL: $1" >&2
}

run_cmd() {
  local dir="$1"
  shift
  set +e
  (cd "$dir" && env ELAN_HOME="$ELAN_DIR" "$@") >"$TMP/out" 2>"$TMP/err"
  RC=$?
  set -e
}

echo "=== setup-file regression suite (stock $TOOLCHAIN vs leap) ==="

# ---------------------------------------------------------------------------
# 1. CLI argument & pre-workspace checks (no lakefile)
# ---------------------------------------------------------------------------
EMPTY_DIR="$TMP/empty"
mkdir -p "$EMPTY_DIR"

run_cmd "$EMPTY_DIR" "$STOCK_LAKE" setup-file
S_RC=$RC; S_ERR="$(cat "$TMP/err")"
run_cmd "$EMPTY_DIR" "$LEAP_LAKE" setup-file
L_RC=$RC; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = "$L_RC" ] && [ "$L_RC" = 1 ] && [ "$S_ERR" = "$L_ERR" ]; then
  ok "missing-file-path"
else
  fail "missing-file-path (stock rc=$S_RC '$S_ERR', leap rc=$L_RC '$L_ERR')"
fi

run_cmd "$EMPTY_DIR" "$STOCK_LAKE" setup-file a.lean '{}' extra
S_RC=$RC; S_ERR="$(cat "$TMP/err")"
run_cmd "$EMPTY_DIR" "$LEAP_LAKE" setup-file a.lean '{}' extra
L_RC=$RC; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = "$L_RC" ] && [ "$L_RC" = 1 ] && [ "$S_ERR" = "$L_ERR" ]; then
  ok "unexpected-extra-args"
else
  fail "unexpected-extra-args (stock rc=$S_RC '$S_ERR', leap rc=$L_RC '$L_ERR')"
fi

run_cmd "$EMPTY_DIR" "$STOCK_LAKE" setup-file a.lean '{bad'
S_RC=$RC; S_ERR="$(cat "$TMP/err")"
run_cmd "$EMPTY_DIR" "$LEAP_LAKE" setup-file a.lean '{bad'
L_RC=$RC; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = "$L_RC" ] && [ "$L_RC" = 1 ] && [[ "$L_ERR" == "error: failed to parse header JSON:"* ]]; then
  ok "bad-header-json-before-config"
else
  fail "bad-header-json-before-config (stock rc=$S_RC '$S_ERR', leap rc=$L_RC '$L_ERR')"
fi

run_cmd "$EMPTY_DIR" "$STOCK_LAKE" setup-file a.lean
S_RC=$RC; S_OUT="$(cat "$TMP/out")"; S_ERR="$(cat "$TMP/err")"
run_cmd "$EMPTY_DIR" "$LEAP_LAKE" setup-file a.lean
L_RC=$RC; L_OUT="$(cat "$TMP/out")"; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = "$L_RC" ] && [ "$L_RC" = 2 ] && [ -z "$L_OUT" ] && [ -z "$L_ERR" ]; then
  ok "no-lakefile-silent-exit-2"
else
  fail "no-lakefile-silent-exit-2 (stock rc=$S_RC, leap rc=$L_RC out='$L_OUT' err='$L_ERR')"
fi

# ---------------------------------------------------------------------------
# 2. Sample workspace (duplicated for stock and leap)
# ---------------------------------------------------------------------------
make_proj() {
  local dir="$1"
  mkdir -p "$dir/Pkg"
  printf '%s\n' "$TOOLCHAIN" > "$dir/lean-toolchain"
  cat > "$dir/lakefile.toml" <<'EOF'
name = "pkg"
defaultTargets = ["Pkg"]
moreServerOptions = [["pp.unicode.fun", true]]

[[lean_lib]]
name = "Pkg"
leanOptions = [["autoImplicit", false]]
moreServerOptions = [["pp.all", true]]
EOF
  cat > "$dir/Pkg/A.lean" <<'EOF'
module

public def pkgAVal : Nat := 41
def pkgAPriv : Nat := 1
EOF
  cat > "$dir/Pkg/Priv.lean" <<'EOF'
module

public import Pkg.A

public def pkgPrivVal : Nat := pkgAVal + 1
EOF
  cat > "$dir/Pkg/Mid.lean" <<'EOF'
import Pkg.A

def pkgMidVal : Nat := pkgAVal + 10
EOF
  cat > "$dir/Pkg/B.lean" <<'EOF'
import Pkg.Mid

def pkgBVal : Nat := pkgMidVal + 1
#eval pkgBVal
EOF
  cat > "$dir/Pkg/ModUser.lean" <<'EOF'
module

import Pkg.Priv
public import Pkg.A

def modUserVal : Nat := pkgPrivVal + pkgAVal
EOF
  cat > "$dir/Pkg.lean" <<'EOF'
import Pkg.A
import Pkg.Priv
import Pkg.Mid
import Pkg.B
import Pkg.ModUser
EOF
  cat > "$dir/Scratch.lean" <<'EOF'
import Pkg.A

def scratchVal : Nat := pkgAVal + 7
#check scratchVal
EOF
}

S_PROJ="$TMP/proj-stock"
L_PROJ="$TMP/proj-leap"
make_proj "$S_PROJ"
make_proj "$L_PROJ"

# 2a. Config file check (even with LAKE_INVALID_CONFIG set!)
run_cmd "$S_PROJ" env LAKE_INVALID_CONFIG=$'broken config\n' "$STOCK_LAKE" setup-file lakefile.toml
S_RC=$RC; S_JSON="$(cat "$TMP/out")"
run_cmd "$L_PROJ" env LAKE_INVALID_CONFIG=$'broken config\n' "$LEAP_LAKE" setup-file lakefile.toml
L_RC=$RC; L_JSON="$(cat "$TMP/out")"
python3 - "$S_RC" "$L_RC" "$S_JSON" "$L_JSON" <<'PY'
import json, sys
s_rc, l_rc, s_raw, l_raw = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
assert s_rc == 0 and l_rc == 0, (s_rc, l_rc)
s, l = json.loads(s_raw), json.loads(l_raw)
for k in ("name", "isModule", "importArts", "options", "dynlibs"):
    assert s[k] == l[k], (k, s[k], l[k])
assert l["name"] == "lakefile"
assert l["plugins"] == []
PY
ok "config-file-precedes-LAKE_INVALID_CONFIG"

# 2b. LAKE_INVALID_CONFIG on a regular file
run_cmd "$S_PROJ" env LAKE_INVALID_CONFIG=$'broken config\n' "$STOCK_LAKE" setup-file Pkg/B.lean
S_RC=$RC; S_ERR="$(cat "$TMP/err")"
run_cmd "$L_PROJ" env LAKE_INVALID_CONFIG=$'broken config\n' "$LEAP_LAKE" setup-file Pkg/B.lean
L_RC=$RC; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = "$L_RC" ] && [ "$L_RC" = 1 ] && [ "$S_ERR" = "$L_ERR" ]; then
  ok "LAKE_INVALID_CONFIG-stderr-and-exit"
else
  fail "LAKE_INVALID_CONFIG-stderr-and-exit (stock rc=$S_RC '$S_ERR', leap rc=$L_RC '$L_ERR')"
fi

# 2c. --no-build before building -> exit 3
run_cmd "$S_PROJ" "$STOCK_LAKE" setup-file --no-build Pkg/B.lean
S_RC=$RC
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file --no-build Pkg/B.lean
L_RC=$RC
if [ "$S_RC" = 3 ] && [ "$L_RC" = 3 ]; then
  ok "no-build-unbuilt-exit-3"
else
  fail "no-build-unbuilt-exit-3 (stock rc=$S_RC, leap rc=$L_RC)"
fi

# 2d. Field-by-field comparison on workspace module Pkg/B.lean (transitive import Pkg.Mid -> Pkg.A)
run_cmd "$S_PROJ" "$STOCK_LAKE" setup-file Pkg/B.lean
S_RC=$RC; S_B="$TMP/stock-B.json"; cp "$TMP/out" "$S_B"
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/B.lean
L_RC=$RC; L_B="$TMP/leap-B.json"; cp "$TMP/out" "$L_B"
python3 - "$S_RC" "$L_RC" "$S_B" "$L_B" <<'PY'
import json, pathlib, sys
s_rc, l_rc = int(sys.argv[1]), int(sys.argv[2])
assert s_rc == 0 and l_rc == 0, (s_rc, l_rc)
s_txt = pathlib.Path(sys.argv[3]).read_text()
l_txt = pathlib.Path(sys.argv[4]).read_text()
assert len(l_txt.splitlines()) == 1, f"expected single-line compact JSON, got: {l_txt!r}"
s, l = json.loads(s_txt), json.loads(l_txt)
for k in ("name", "package", "isModule", "options"):
    assert s.get(k) == l.get(k), (k, s.get(k), l.get(k))
assert set(s["importArts"].keys()) == set(l["importArts"].keys()) == {"Pkg.A", "Pkg.Mid"}, (s["importArts"], l["importArts"])
for mod, arts in l["importArts"].items():
    assert len(arts) == 1 and len(arts[0]) == 1 and arts[0][0].endswith(".oleap"), (mod, arts)
    assert pathlib.Path(arts[0][0]).is_file(), arts[0][0]
PY
ok "workspace-module-field-by-field"

# 2e. --no-build after building Pkg/B.lean's imports -> exit 0
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file --no-build Pkg/B.lean
if [ "$RC" = 0 ]; then
  ok "no-build-after-build-exit-0"
else
  fail "no-build-after-build-exit-0 (rc=$RC, err=$(cat "$TMP/err"))"
fi

# 2f. External scratch file (outside declared library)
run_cmd "$S_PROJ" "$STOCK_LAKE" setup-file Scratch.lean
S_RC=$RC; S_SCR="$TMP/stock-scr.json"; cp "$TMP/out" "$S_SCR"
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Scratch.lean
L_RC=$RC; L_SCR="$TMP/leap-scr.json"; cp "$TMP/out" "$L_SCR"
python3 - "$S_RC" "$L_RC" "$S_SCR" "$L_SCR" <<'PY'
import json, pathlib, sys
assert int(sys.argv[1]) == 0 and int(sys.argv[2]) == 0
s = json.loads(pathlib.Path(sys.argv[3]).read_text())
l = json.loads(pathlib.Path(sys.argv[4]).read_text())
for k in ("name", "package", "isModule", "options"):
    assert s.get(k) == l.get(k), (k, s.get(k), l.get(k))
assert l["name"] == "_unknown" and "package" not in l
assert set(s["importArts"].keys()) == set(l["importArts"].keys()) == {"Pkg.A"}
PY
ok "external-scratch-file-field-by-field"

# 2g. `module` file with private import (`import Pkg.Priv` + `public import Pkg.A`)
run_cmd "$S_PROJ" "$STOCK_LAKE" setup-file Pkg/ModUser.lean
S_RC=$RC; S_MOD="$TMP/stock-mod.json"; cp "$TMP/out" "$S_MOD"
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/ModUser.lean
L_RC=$RC; L_MOD="$TMP/leap-mod.json"; cp "$TMP/out" "$L_MOD"
python3 - "$S_RC" "$L_RC" "$S_MOD" "$L_MOD" <<'PY'
import json, pathlib, sys
assert int(sys.argv[1]) == 0 and int(sys.argv[2]) == 0
s = json.loads(pathlib.Path(sys.argv[3]).read_text())
l = json.loads(pathlib.Path(sys.argv[4]).read_text())
for k in ("name", "package", "isModule", "options"):
    assert s.get(k) == l.get(k), (k, s.get(k), l.get(k))
assert l["isModule"] is True
assert set(s["importArts"].keys()) == set(l["importArts"].keys()) == {"Pkg.A", "Pkg.Priv"}, (s["importArts"], l["importArts"])
PY
ok "module-private-import-closure"

# 2h. Explicit header JSON arg and stdin (`-`) override
HDR='{"imports":[{"module":"Pkg.A","importAll":false,"isExported":true,"isMeta":false}],"isModule":true}'
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/B.lean "$HDR"
L_RC=$RC; L_H1="$(cat "$TMP/out")"
set +e
(cd "$L_PROJ" && printf '%s\n' "$HDR" | env ELAN_HOME="$ELAN_DIR" "$LEAP_LAKE" setup-file Pkg/B.lean -) >"$TMP/out2" 2>"$TMP/err2"
L_RC2=$?
set -e
L_H2="$(cat "$TMP/out2")"
python3 - "$L_RC" "$L_RC2" "$L_H1" "$L_H2" <<'PY'
import json, sys
assert int(sys.argv[1]) == 0 and int(sys.argv[2]) == 0
h1, h2 = json.loads(sys.argv[3]), json.loads(sys.argv[4])
assert h1 == h2
assert h1["isModule"] is True
assert set(h1["importArts"].keys()) == {"Pkg.A"}
PY
ok "header-override-arg-and-stdin"

# 2i. Failure cases inside workspace: unreadable file, unknown import, self-import
run_cmd "$S_PROJ" "$STOCK_LAKE" setup-file NoSuchFile.lean
S_RC=$RC; S_ERR="$(cat "$TMP/err")"
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file NoSuchFile.lean
L_RC=$RC; L_ERR="$(cat "$TMP/err")"
if [ "$S_RC" = 1 ] && [ "$L_RC" = 1 ] && [[ "$L_ERR" == *"Failed to build module dependencies."* ]]; then
  ok "unreadable-file-failure"
else
  fail "unreadable-file-failure (stock rc=$S_RC, leap rc=$L_RC err='$L_ERR')"
fi

BAD_IMP='{"imports":[{"module":"NoSuchModule.X"}],"isModule":false}'
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/B.lean "$BAD_IMP"
if [ "$RC" = 1 ] && [[ "$(cat "$TMP/err")" == *"Failed to build module dependencies."* ]]; then
  ok "unknown-import-failure"
else
  fail "unknown-import-failure (rc=$RC err='$(cat "$TMP/err")')"
fi

SELF_IMP='{"imports":[{"module":"Pkg.B"}],"isModule":false}'
run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/B.lean "$SELF_IMP"
if [ "$RC" = 1 ] && [[ "$(cat "$TMP/err")" == *"Failed to build module dependencies."* ]]; then
  ok "self-import-failure"
else
  fail "self-import-failure (rc=$RC err='$(cat "$TMP/err")')"
fi

# ---------------------------------------------------------------------------
# 3. `lean --setup`: diagnostics parity with `leap lean`, option precedence,
#    no cache writes, and refusal of loose/incomplete/tampered artifacts
# ---------------------------------------------------------------------------

# 3a. Workspace module `Pkg/B.lean` (`lean --setup` vs `leap lean`, plus `lake env lean --setup`)
run_cmd "$L_PROJ" "$SHIM_BIN/leap" lean Pkg/B.lean
LEAP_LEAN_RC=$RC; LEAP_LEAN_OUT="$(cat "$TMP/out")"
run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$L_B" Pkg/B.lean
SETUP_RC=$RC; SETUP_OUT="$(cat "$TMP/out")"
run_cmd "$L_PROJ" "$LEAP_LAKE" env lean --setup "$L_B" Pkg/B.lean
ENV_RC=$RC; ENV_OUT="$(cat "$TMP/out")"
if [ "$LEAP_LEAN_RC" = 0 ] && [ "$SETUP_RC" = 0 ] && [ "$ENV_RC" = 0 ] && [ "$LEAP_LEAN_OUT" = "$SETUP_OUT" ] && [ "$SETUP_OUT" = "$ENV_OUT" ]; then
  ok "lean-setup-workspace-module-matches-leap-lean"
else
  fail "lean-setup-workspace-module-matches-leap-lean (rc=$LEAP_LEAN_RC/$SETUP_RC/$ENV_RC out='$LEAP_LEAN_OUT' vs '$SETUP_OUT' vs '$ENV_OUT')"
fi

# 3b. External file `Scratch.lean`
run_cmd "$L_PROJ" "$SHIM_BIN/leap" lean Scratch.lean
LEAP_LEAN_RC=$RC; LEAP_LEAN_OUT="$(cat "$TMP/out")"
run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$L_SCR" Scratch.lean
SETUP_RC=$RC; SETUP_OUT="$(cat "$TMP/out")"
if [ "$LEAP_LEAN_RC" = 0 ] && [ "$SETUP_RC" = 0 ] && [ "$LEAP_LEAN_OUT" = "$SETUP_OUT" ]; then
  ok "lean-setup-external-file-matches-leap-lean"
else
  fail "lean-setup-external-file-matches-leap-lean (rc=$LEAP_LEAN_RC/$SETUP_RC out='$LEAP_LEAN_OUT' vs '$SETUP_OUT')"
fi

# 3c. `module` file with private import `Pkg/ModUser.lean`
run_cmd "$L_PROJ" "$SHIM_BIN/leap" lean Pkg/ModUser.lean
LEAP_LEAN_RC=$RC; LEAP_LEAN_OUT="$(cat "$TMP/out")"
run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$L_MOD" Pkg/ModUser.lean
SETUP_RC=$RC; SETUP_OUT="$(cat "$TMP/out")"
if [ "$LEAP_LEAN_RC" = 0 ] && [ "$SETUP_RC" = 0 ] && [ "$LEAP_LEAN_OUT" = "$SETUP_OUT" ]; then
  ok "lean-setup-module-private-import-matches-leap-lean"
else
  fail "lean-setup-module-private-import-matches-leap-lean (rc=$LEAP_LEAN_RC/$SETUP_RC out='$LEAP_LEAN_OUT' vs '$SETUP_OUT')"
fi

# 3d. Option precedence (`Lean/Elab/Frontend.lean:306`): setup.options overrides CLI -D
cat > "$TMP/OptPrec.lean" <<'EOF'
def idAuto (x : α) : α := x
EOF
cat > "$TMP/opt-true.json" <<'EOF'
{"dynlibs":[],"importArts":{},"isModule":false,"name":"OptPrec","options":{"autoImplicit":true},"plugins":[]}
EOF
cat > "$TMP/opt-false.json" <<'EOF'
{"dynlibs":[],"importArts":{},"isModule":false,"name":"OptPrec","options":{"autoImplicit":false},"plugins":[]}
EOF

run_cmd "$TMP" "$STOCK_LEAN" -DautoImplicit=false --setup "$TMP/opt-true.json" OptPrec.lean
S_T_RC=$RC
run_cmd "$TMP" "$LEAP_LEAN" -DautoImplicit=false --setup "$TMP/opt-true.json" OptPrec.lean
L_T_RC=$RC
run_cmd "$TMP" "$STOCK_LEAN" -DautoImplicit=true --setup "$TMP/opt-false.json" OptPrec.lean
S_F_RC=$RC
run_cmd "$TMP" "$LEAP_LEAN" -DautoImplicit=true --setup "$TMP/opt-false.json" OptPrec.lean
L_F_RC=$RC
if [ "$S_T_RC" = 0 ] && [ "$L_T_RC" = 0 ] && [ "$S_F_RC" != 0 ] && [ "$L_F_RC" != 0 ]; then
  ok "lean-setup-option-precedence-matches-stock"
else
  fail "lean-setup-option-precedence-matches-stock (true: stock=$S_T_RC leap=$L_T_RC; false: stock=$S_F_RC leap=$L_F_RC)"
fi

# 3e. `--setup` writes no built modules, artifacts, or workspace set updates
CLEAN_HOME="$TMP/clean-home"
mkdir -p "$CLEAN_HOME"
WS_BEFORE="$(find "$L_PROJ/.lake/leap/set/artifacts" -type f -printf '%f %s\n' | sort; cat "$L_PROJ/.lake/leap/set/modules.txt")"
set +e
(cd "$L_PROJ" && env HOME="$CLEAN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --setup "$L_B" Pkg/B.lean) >"$TMP/out" 2>"$TMP/err"
CLEAN_RC=$?
set -e
WS_AFTER="$(find "$L_PROJ/.lake/leap/set/artifacts" -type f -printf '%f %s\n' | sort; cat "$L_PROJ/.lake/leap/set/modules.txt")"
if [ "$CLEAN_RC" = 0 ] && [ ! -e "$CLEAN_HOME/.cache/leap/modules" ] && [ ! -e "$CLEAN_HOME/.cache/leap/artifacts" ] && [ ! -e "$CLEAN_HOME/.cache/leap/sets" ] && [ "$WS_BEFORE" = "$WS_AFTER" ]; then
  ok "lean-setup-writes-no-modules-or-artifacts"
else
  fail "lean-setup-writes-no-modules-or-artifacts (rc=$CLEAN_RC, cache=$(find "$CLEAN_HOME" -maxdepth 4 2>/dev/null || true))"
fi

# 3f. Trust invariants: loose .oleap refused, incomplete closure refused, tampered artifact refused
LOOSE_DIR="$TMP/loose"
mkdir -p "$LOOSE_DIR"
python3 - "$L_B" "$LOOSE_DIR" "$TMP" <<'PY'
import json, pathlib, shutil, sys
data = json.loads(pathlib.Path(sys.argv[1]).read_text())
loose_dir = pathlib.Path(sys.argv[2])
tmp = pathlib.Path(sys.argv[3])

# Loose copy outside any DependencySet
a_path = pathlib.Path(data["importArts"]["Pkg.A"][0][0])
loose_copy = loose_dir / a_path.name
shutil.copy2(a_path, loose_copy)
bad_loose = dict(data)
bad_loose["importArts"] = dict(data["importArts"], **{"Pkg.A": [[str(loose_copy)]]})
(tmp / "bad-loose.json").write_text(json.dumps(bad_loose))

# Incomplete closure (drop Pkg.A, keep Pkg.Mid which imports Pkg.A)
bad_incomplete = dict(data)
bad_incomplete["importArts"] = {"Pkg.Mid": data["importArts"]["Pkg.Mid"]}
(tmp / "bad-incomplete.json").write_text(json.dumps(bad_incomplete))

# Wrong module name in importArts
bad_name = dict(data)
bad_name["importArts"] = {"Pkg.WrongName": data["importArts"]["Pkg.A"]}
(tmp / "bad-name.json").write_text(json.dumps(bad_name))

# Copied DependencySet with 1 flipped byte in Pkg.A's .oleap
tampered_set = tmp / "tampered-set"
shutil.copytree(a_path.parent.parent, tampered_set)
t_art = tampered_set / "artifacts" / a_path.name
raw = bytearray(t_art.read_bytes())
raw[-1] ^= 0xff
t_art.write_bytes(bytes(raw))
bad_tamper = dict(data)
bad_tamper["importArts"] = {
    "Pkg.A": [[str(t_art)]],
    "Pkg.Mid": [[str(tampered_set / "artifacts" / pathlib.Path(data["importArts"]["Pkg.Mid"][0][0]).name)]],
}
(tmp / "bad-tamper.json").write_text(json.dumps(bad_tamper))
PY

run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$TMP/bad-loose.json" Pkg/B.lean
if [ "$RC" != 0 ] && [[ "$(cat "$TMP/err")" == *"loose artifact"* ]]; then
  ok "refuse-loose-oleap"
else
  fail "refuse-loose-oleap (rc=$RC err='$(cat "$TMP/err")')"
fi

run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$TMP/bad-incomplete.json" Pkg/B.lean
if [ "$RC" != 0 ] && [[ "$(cat "$TMP/err")" == *"incomplete"* ]]; then
  ok "refuse-incomplete-closure"
else
  fail "refuse-incomplete-closure (rc=$RC err='$(cat "$TMP/err")')"
fi

run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$TMP/bad-name.json" Pkg/B.lean
if [ "$RC" != 0 ] && [[ "$(cat "$TMP/err")" == *"not listed"* ]]; then
  ok "refuse-mismatched-module-name"
else
  fail "refuse-mismatched-module-name (rc=$RC err='$(cat "$TMP/err")')"
fi

run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$TMP/bad-tamper.json" Pkg/B.lean
if [ "$RC" != 0 ] && [[ "$(cat "$TMP/err")" == *"failed integrity verification"* ]]; then
  ok "refuse-tampered-artifact-in-set"
else
  fail "refuse-tampered-artifact-in-set (rc=$RC err='$(cat "$TMP/err")')"
fi

# 3g. Bad `--load-dynlib` returns a clean error (no panic) and without `--setup` still resolves workspace imports
run_cmd "$L_PROJ" "$LEAP_LEAN" --load-dynlib "$TMP/no-such-dynlib.so" Pkg/B.lean
DYN_ERR="$(cat "$TMP/err")"
if [ "$RC" = 1 ] && [[ "$DYN_ERR" == *"error loading library"* ]] && [[ "$DYN_ERR" != *"panicked"* ]] && [[ "$DYN_ERR" != *"importArts"* ]]; then
  ok "refuse-bad-dynlib-clean-error-without-setup"
else
  fail "refuse-bad-dynlib-clean-error-without-setup (rc=$RC err='$DYN_ERR')"
fi

# 3h. Built target module in `.lake/leap/set`: after full `leap build`, an error introduced in `Pkg/B.lean`
#     must still be elaborated and reported by `lean --setup` (not skipped because `Pkg.B` is in the set).
run_cmd "$L_PROJ" "$SHIM_BIN/leap" build
if [ "$RC" != 0 ]; then
  fail "lean-setup-elaborates-built-module-with-error (full leap build failed: rc=$RC err='$(cat "$TMP/err")')"
else
  run_cmd "$L_PROJ" "$LEAP_LAKE" setup-file Pkg/B.lean
  cp "$TMP/out" "$TMP/leap-B-built.json"
  cp "$L_PROJ/Pkg/B.lean" "$TMP/B.lean.orig"
  printf '\ndef broken : Nat := "not a nat"\n' >> "$L_PROJ/Pkg/B.lean"
  run_cmd "$L_PROJ" "$LEAP_LEAN" --setup "$TMP/leap-B-built.json" Pkg/B.lean
  BUILT_RC=$RC; BUILT_OUT="$(cat "$TMP/out")$(cat "$TMP/err")"
  mv "$TMP/B.lean.orig" "$L_PROJ/Pkg/B.lean"
  if [ "$BUILT_RC" != 0 ] && [[ "$BUILT_OUT" == *"Type mismatch"* ]]; then
    ok "lean-setup-elaborates-built-module-with-error"
  else
    fail "lean-setup-elaborates-built-module-with-error (rc=$BUILT_RC out='$BUILT_OUT')"
  fi
fi

# 3i. `--load-dynlib` cache key isolation (#1231): standalone probe both directions (plain fails,
#     lib1 prints 42, lib2 prints 99, plain fails again) and cached plain file + bad dynlib.
DYN_HOME="$TMP/dyn-home"
mkdir -p "$DYN_HOME"
cat > "$TMP/dynprobe.c" <<'EOF'
#include <stdint.h>
uint64_t leap_dynprobe_val(void) { return 42; }
EOF
cat > "$TMP/dynprobe99.c" <<'EOF'
#include <stdint.h>
uint64_t leap_dynprobe_val(void) { return 99; }
EOF
cc -shared -fPIC "$TMP/dynprobe.c" -o "$TMP/libdynprobe.so"
cc -shared -fPIC "$TMP/dynprobe99.c" -o "$TMP/libdynprobe99.so"
cat > "$TMP/DynProbe.lean" <<'EOF'
@[extern "leap_dynprobe_val"] opaque dynprobeVal : Unit → UInt64
#eval dynprobeVal ()
EOF
set +e
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynProbe.lean) >"$TMP/dyn-plain0.out" 2>"$TMP/dyn-plain0.err"
DYN_PLAIN0_RC=$?
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --load-dynlib "$TMP/libdynprobe.so" DynProbe.lean) >"$TMP/dyn-with.out" 2>"$TMP/dyn-with.err"
DYN_WITH_RC=$?
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --load-dynlib "$TMP/libdynprobe99.so" DynProbe.lean) >"$TMP/dyn-with99.out" 2>"$TMP/dyn-with99.err"
DYN_WITH99_RC=$?
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynProbe.lean) >"$TMP/dyn-without.out" 2>"$TMP/dyn-without.err"
DYN_WITHOUT_RC=$?
set -e
if [ "$DYN_PLAIN0_RC" != 0 ] && [ "$DYN_WITH_RC" = 0 ] && [[ "$(cat "$TMP/dyn-with.out")" == *"42"* ]] && [ "$DYN_WITH99_RC" = 0 ] && [[ "$(cat "$TMP/dyn-with99.out")" == *"99"* ]] && [ "$DYN_WITHOUT_RC" != 0 ]; then
  ok "load-dynlib-standalone-cache-isolation"
else
  fail "load-dynlib-standalone-cache-isolation (plain0=$DYN_PLAIN0_RC with=$DYN_WITH_RC:'$(cat "$TMP/dyn-with.out")' with99=$DYN_WITH99_RC:'$(cat "$TMP/dyn-with99.out")' plain1=$DYN_WITHOUT_RC)"
fi

# Reverse direction: warm cache on a plain file, then pass a nonexistent `--load-dynlib` —
# because dynlib loading is deferred until the checked file runs, this fails only if cache is bypassed.
cat > "$TMP/DynPlain.lean" <<'EOF'
def plainVal : Nat := 7
#eval plainVal
EOF
set +e
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynPlain.lean) >"$TMP/dp1.out" 2>"$TMP/dp1.err"
DP1_RC=$?
(cd "$TMP" && env HOME="$DYN_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --load-dynlib "$TMP/no-such-lib.so" DynPlain.lean) >"$TMP/dp2.out" 2>"$TMP/dp2.err"
DP2_RC=$?
set -e
if [ "$DP1_RC" = 0 ] && [ "$DP2_RC" != 0 ] && [[ "$(cat "$TMP/dp2.err")" == *"error loading library"* ]]; then
  ok "plain-cache-not-replayed-when-load-dynlib-given"
else
  fail "plain-cache-not-replayed-when-load-dynlib-given (plain=$DP1_RC dyn=$DP2_RC err='$(cat "$TMP/dp2.err")')"
fi

# 3j. `lean --setup` LEAN_PATH fallback for modules absent from `setup.importArts` (#1231),
#     including stock-matching missing-module diagnostics (both unknown prefix and missing child).
LP_DIR="$TMP/lp-mods"
mkdir -p "$LP_DIR"
printf '%s\n' "$TOOLCHAIN" > "$LP_DIR/lean-toolchain"
cat > "$LP_DIR/LpA.lean" <<'EOF'
def lpAVal : Nat := 19
EOF
cat > "$LP_DIR/LpB.lean" <<'EOF'
import LpA
def lpBVal : Nat := lpAVal + 23
EOF
cat > "$LP_DIR/LpUse.lean" <<'EOF'
import LpB
#eval lpBVal
EOF
cat > "$LP_DIR/LpMissChild.lean" <<'EOF'
import Lean.NoSuchChild
EOF
cat > "$LP_DIR/lp-partial.json" <<'EOF'
{"dynlibs":[],"importArts":{},"isModule":false,"name":"LpUse","options":{},"plugins":[]}
EOF
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" "$STOCK_LEAN" -o "$LP_DIR/LpA.olean" LpA.lean)
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_DIR" "$STOCK_LEAN" -o "$LP_DIR/LpB.olean" LpB.lean)
set +e
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_DIR" "$STOCK_LEAN" --setup "$LP_DIR/lp-partial.json" LpUse.lean) >"$TMP/lpu-s.out" 2>"$TMP/lpu-s.err"
LPU_S_RC=$?
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_DIR" "$LEAP_LEAN" --setup "$LP_DIR/lp-partial.json" LpUse.lean) >"$TMP/lpu-l.out" 2>"$TMP/lpu-l.err"
LPU_L_RC=$?
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="" "$STOCK_LEAN" --setup "$LP_DIR/lp-partial.json" LpUse.lean) >"$TMP/lpu-smiss.out" 2>"$TMP/lpu-smiss.err"
LPU_SMISS_RC=$?
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="" "$LEAP_LEAN" --setup "$LP_DIR/lp-partial.json" LpUse.lean) >"$TMP/lpu-lmiss.out" 2>"$TMP/lpu-lmiss.err"
LPU_LMISS_RC=$?
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="" "$STOCK_LEAN" --setup "$LP_DIR/lp-partial.json" LpMissChild.lean) >"$TMP/lpc-smiss.out" 2>"$TMP/lpc-smiss.err"
LPC_SMISS_RC=$?
(cd "$LP_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="" "$LEAP_LEAN" --setup "$LP_DIR/lp-partial.json" LpMissChild.lean) >"$TMP/lpc-lmiss.out" 2>"$TMP/lpc-lmiss.err"
LPC_LMISS_RC=$?
set -e
if [ "$LPU_S_RC" = 0 ] && [ "$LPU_L_RC" = 0 ] && [ "$(cat "$TMP/lpu-s.out")" = "$(cat "$TMP/lpu-l.out")" ]; then
  ok "lean-setup-lean-path-fallback-matches-stock"
else
  fail "lean-setup-lean-path-fallback-matches-stock (stock=$LPU_S_RC:'$(cat "$TMP/lpu-s.out")' leap=$LPU_L_RC:'$(cat "$TMP/lpu-l.out")' err='$(cat "$TMP/lpu-l.err")')"
fi
# Each names the toolchain's own directory, stock's with its links resolved.
sed -i "s|$(realpath "$ELAN_DIR")/|$ELAN_DIR/|g" "$TMP"/lp{u,c}-{s,l}miss.{out,err}
if [ "$LPU_SMISS_RC" = "$LPU_LMISS_RC" ] && [ "$LPU_LMISS_RC" = 1 ] \
  && [ "$(cat "$TMP/lpu-smiss.out")" = "$(cat "$TMP/lpu-lmiss.out")" ] \
  && [ "$(cat "$TMP/lpu-smiss.err")" = "$(cat "$TMP/lpu-lmiss.err")" ] \
  && [ "$LPC_SMISS_RC" = "$LPC_LMISS_RC" ] && [ "$LPC_LMISS_RC" = 1 ] \
  && [ "$(cat "$TMP/lpc-smiss.out")" = "$(cat "$TMP/lpc-lmiss.out")" ] \
  && [ "$(cat "$TMP/lpc-smiss.err")" = "$(cat "$TMP/lpc-lmiss.err")" ]; then
  ok "lean-setup-lean-path-missing-errors-match-stock"
else
  fail "lean-setup-lean-path-missing-errors-match-stock (prefix stock=$LPU_SMISS_RC:'$(cat "$TMP/lpu-smiss.out")'/'$(cat "$TMP/lpu-smiss.err")' leap=$LPU_LMISS_RC:'$(cat "$TMP/lpu-lmiss.out")'/'$(cat "$TMP/lpu-lmiss.err")'; child stock=$LPC_SMISS_RC:'$(cat "$TMP/lpc-smiss.out")' leap=$LPC_LMISS_RC:'$(cat "$TMP/lpc-lmiss.out")')"
fi

# 3k. `lean --setup` LEAN_PATH fallback for `module` files (3 `.olean` parts + `.ir.sig`/`.ir`)
#     and refusal when `.ir` is missing alongside `.ir.sig`.
LP_MOD_DIR="$TMP/lp-module"
mkdir -p "$LP_MOD_DIR"
printf '%s\n' "$TOOLCHAIN" > "$LP_MOD_DIR/lean-toolchain"
cat > "$LP_MOD_DIR/LpModA.lean" <<'EOF'
module
public def lpModAVal : Nat := 30
def lpModAPriv : Nat := 5
EOF
cat > "$LP_MOD_DIR/LpModB.lean" <<'EOF'
module
public import LpModA
public def lpModBVal : Nat := lpModAVal + 12
EOF
cat > "$LP_MOD_DIR/LpModUse.lean" <<'EOF'
module
public meta import LpModB
#eval lpModBVal
EOF
cat > "$LP_MOD_DIR/lp-mod.json" <<'EOF'
{"dynlibs":[],"importArts":{},"isModule":true,"name":"LpModUse","options":{},"plugins":[]}
EOF
(cd "$LP_MOD_DIR" && env ELAN_HOME="$ELAN_DIR" "$STOCK_LEAN" -o "$LP_MOD_DIR/LpModA.olean" LpModA.lean)
(cd "$LP_MOD_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_MOD_DIR" "$STOCK_LEAN" -o "$LP_MOD_DIR/LpModB.olean" LpModB.lean)
set +e
(cd "$LP_MOD_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_MOD_DIR" "$STOCK_LEAN" --setup "$LP_MOD_DIR/lp-mod.json" LpModUse.lean) >"$TMP/lpm-s.out" 2>"$TMP/lpm-s.err"
LPM_S_RC=$?
(cd "$LP_MOD_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_MOD_DIR" "$LEAP_LEAN" --setup "$LP_MOD_DIR/lp-mod.json" LpModUse.lean) >"$TMP/lpm-l.out" 2>"$TMP/lpm-l.err"
LPM_L_RC=$?
mv "$LP_MOD_DIR/LpModB.ir" "$LP_MOD_DIR/LpModB.ir.bak"
(cd "$LP_MOD_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_MOD_DIR" "$LEAP_LEAN" --setup "$LP_MOD_DIR/lp-mod.json" LpModUse.lean) >"$TMP/lpm-noir.out" 2>"$TMP/lpm-noir.err"
LPM_NOIR_RC=$?
mv "$LP_MOD_DIR/LpModB.ir.bak" "$LP_MOD_DIR/LpModB.ir"
set -e
if [ "$LPM_S_RC" = 0 ] && [ "$LPM_L_RC" = 0 ] && [ "$(cat "$TMP/lpm-s.out")" = "$(cat "$TMP/lpm-l.out")" ] && [ "$LPM_NOIR_RC" != 0 ]; then
  ok "lean-setup-lean-path-module-three-parts-and-ir"
else
  fail "lean-setup-lean-path-module-three-parts-and-ir (stock=$LPM_S_RC:'$(cat "$TMP/lpm-s.out")' leap=$LPM_L_RC:'$(cat "$TMP/lpm-l.out")' err='$(cat "$TMP/lpm-l.err")' noir=$LPM_NOIR_RC)"
fi

# 3l. Stale `.olean.server`/`.olean.private`/`.ir.sig`/`.ir` beside a non-`module` `.olean`:
#     part 0's `isModule` decides which parts are loaded, matching stock `readModuleDataPartsOfMod`.
LP_STALE_DIR="$TMP/lp-stale"
mkdir -p "$LP_STALE_DIR"
printf '%s\n' "$TOOLCHAIN" > "$LP_STALE_DIR/lean-toolchain"
cat > "$LP_STALE_DIR/LpStale.lean" <<'EOF'
module
public def lpStaleVal : Nat := 11
EOF
(cd "$LP_STALE_DIR" && env ELAN_HOME="$ELAN_DIR" "$STOCK_LEAN" -o "$LP_STALE_DIR/LpStale.olean" LpStale.lean)
cat > "$LP_STALE_DIR/LpStale.lean" <<'EOF'
def lpStaleVal : Nat := 77
EOF
(cd "$LP_STALE_DIR" && env ELAN_HOME="$ELAN_DIR" "$STOCK_LEAN" -o "$LP_STALE_DIR/LpStale.olean" LpStale.lean)
cat > "$LP_STALE_DIR/LpStaleUse.lean" <<'EOF'
import LpStale
#eval lpStaleVal
EOF
cat > "$LP_STALE_DIR/lp-stale.json" <<'EOF'
{"dynlibs":[],"importArts":{},"isModule":false,"name":"LpStaleUse","options":{},"plugins":[]}
EOF
set +e
(cd "$LP_STALE_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_STALE_DIR" "$STOCK_LEAN" --setup "$LP_STALE_DIR/lp-stale.json" LpStaleUse.lean) >"$TMP/lps-s.out" 2>"$TMP/lps-s.err"
LPS_S_RC=$?
(cd "$LP_STALE_DIR" && env ELAN_HOME="$ELAN_DIR" LEAN_PATH="$LP_STALE_DIR" "$LEAP_LEAN" --setup "$LP_STALE_DIR/lp-stale.json" LpStaleUse.lean) >"$TMP/lps-l.out" 2>"$TMP/lps-l.err"
LPS_L_RC=$?
set -e
if [ "$LPS_S_RC" = 0 ] && [ "$LPS_L_RC" = 0 ] && [ "$(cat "$TMP/lps-s.out")" = "$(cat "$TMP/lps-l.out")" ] && [[ "$(cat "$TMP/lps-l.out")" == *"77"* ]]; then
  ok "lean-setup-lean-path-ignores-stale-module-parts"
else
  fail "lean-setup-lean-path-ignores-stale-module-parts (stock=$LPS_S_RC:'$(cat "$TMP/lps-s.out")' leap=$LPS_L_RC:'$(cat "$TMP/lps-l.out")' err='$(cat "$TMP/lps-l.err")')"
fi

# 3m. Workspace `--load-dynlib` cache isolation and import caching (#1231):
#     - running with `--load-dynlib` builds & caches imports (kept in `.lake/leap/set`), does not cache the checked file;
#     - plain fails before & after; two dynlibs return distinct outputs (82 vs 139);
#     - warm plain file in workspace + bad dynlib fails cleanly instead of replaying cache.
DYN_WS="$TMP/dyn-ws"
DYN_WS_HOME="$TMP/dyn-ws-home"
mkdir -p "$DYN_WS/DynWs" "$DYN_WS_HOME"
printf '%s\n' "$TOOLCHAIN" > "$DYN_WS/lean-toolchain"
cat > "$DYN_WS/lakefile.toml" <<'EOF'
name = "dynws"
defaultTargets = ["DynWs"]

[[lean_lib]]
name = "DynWs"
EOF
cat > "$DYN_WS/DynWs/Dep.lean" <<'EOF'
def dynWsDepVal : Nat := 40
EOF
cat > "$DYN_WS/DynWs/Probe.lean" <<'EOF'
import DynWs.Dep
@[extern "leap_dynprobe_val"] opaque dynprobeVal : Unit → UInt64
#eval dynWsDepVal + (dynprobeVal ()).toNat
EOF
cat > "$DYN_WS/DynWs/Plain.lean" <<'EOF'
import DynWs.Dep
#eval dynWsDepVal + 2
EOF
cat > "$DYN_WS/DynWs.lean" <<'EOF'
import DynWs.Dep
import DynWs.Plain
EOF
set +e
# Build the workspace import `DynWs.Dep` once so `lean` / `lake env lean` runs through `Workspace::run`.
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$SHIM_BIN/leap" build DynWs.Dep) >"$TMP/dws-0.out" 2>"$TMP/dws-0.err"
DWS_0_RC=$?
# Plain run before dynlib must fail.
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynWs/Probe.lean) >"$TMP/dws-plain0.out" 2>"$TMP/dws-plain0.err"
DWS_PLAIN0_RC=$?
# Run with `--load-dynlib` in workspace: reuses cached `DynWs.Dep` (not rebuilt), prints 82, keeps `DynWs.Probe` out of cache/set.
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --load-dynlib "$TMP/libdynprobe.so" DynWs/Probe.lean) >"$TMP/dws-1.out" 2>"$TMP/dws-1.err"
DWS_1_RC=$?
DWS_SET_MODS="$(cat "$DYN_WS/.lake/leap/set/modules.txt" 2>/dev/null || true)"
# Plain run after dynlib must still fail (proves `DynWs.Probe` was not cached by the dynlib run).
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynWs/Probe.lean) >"$TMP/dws-2.out" 2>"$TMP/dws-2.err"
DWS_2_RC=$?
# Second dynlib returns 99 -> 40 + 99 = 139 via `lake env lean`.
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LAKE" env lean --load-dynlib "$TMP/libdynprobe99.so" DynWs/Probe.lean) >"$TMP/dws-3.out" 2>"$TMP/dws-3.err"
DWS_3_RC=$?
# Warm plain workspace file, then pass bad dynlib -> must not replay cached plain result.
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" DynWs/Plain.lean) >"$TMP/dws-p1.out" 2>"$TMP/dws-p1.err"
DWS_P1_RC=$?
(cd "$DYN_WS" && env HOME="$DYN_WS_HOME" ELAN_HOME="$ELAN_DIR" "$LEAP_LEAN" --load-dynlib "$TMP/no-such-lib.so" DynWs/Plain.lean) >"$TMP/dws-p2.out" 2>"$TMP/dws-p2.err"
DWS_P2_RC=$?
set -e
if [ "$DWS_0_RC" = 0 ] && [ "$DWS_PLAIN0_RC" != 0 ] \
  && [ "$DWS_1_RC" = 0 ] && [[ "$(cat "$TMP/dws-1.out")" == *"82"* ]] \
  && [[ "$DWS_SET_MODS" == *"DynWs.Dep "* ]] && [[ "$DWS_SET_MODS" != *"DynWs.Probe "* ]] \
  && [ "$DWS_2_RC" != 0 ] \
  && [ "$DWS_3_RC" = 0 ] && [[ "$(cat "$TMP/dws-3.out")" == *"139"* ]] \
  && [ "$DWS_P1_RC" = 0 ] && [ "$DWS_P2_RC" != 0 ] && [[ "$(cat "$TMP/dws-p2.err")" == *"error loading library"* ]]; then
  ok "load-dynlib-workspace-cache-isolation-and-import-caching"
else
  fail "load-dynlib-workspace-cache-isolation-and-import-caching (0=$DWS_0_RC plain0=$DWS_PLAIN0_RC 1=$DWS_1_RC:'$(cat "$TMP/dws-1.out")'/'$(cat "$TMP/dws-1.err")' set_has_dep=$([[ "$DWS_SET_MODS" == *"DynWs.Dep "* ]] && echo y || echo n) set_has_probe=$([[ "$DWS_SET_MODS" == *"DynWs.Probe "* ]] && echo y || echo n) 2=$DWS_2_RC 3=$DWS_3_RC:'$(cat "$TMP/dws-3.out")' p1=$DWS_P1_RC p2=$DWS_P2_RC:'$(cat "$TMP/dws-p2.err")')"
fi

echo "=== Summary: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
