#!/usr/bin/env bash
# release/aarch64/mathlib.sh TAG OUT: all of Mathlib, at its tag of the release's Lean version, built by the release TAG of the
# site install.sh reads, installed as a user has it, from empty caches and on a machine account without stock Lean; then
# each module's artifact and messages compared with stock's (bench/file-build/mathlib-cold/mathlib-compare.sh) into OUT.
# Stock's side is made here afterwards, from the builds Mathlib publishes for the tag (`lake exe cache get`). Fails when a
# module of Mathlib's sources is not built or one differs. Runs packages' code: as unprivileged.sh runs it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tag=$1 out=$(realpath -m "$2")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
[ ! -e "$HOME/.elan" ] || { echo "release/aarch64/mathlib.sh: $HOME has stock Lean already" >&2; exit 1; }
# A checkout of its own, which the comparison writes in.
git config --global --add safe.directory '*'
repo=$HOME/leap s=$HOME/code/leap-scratch
git clone -q "$here/../.." "$repo"
cd "$repo"
source bench/lean-version.sh
sh "$here/../../install.sh" "$tag"
release=$HOME/.leap/toolchains/$LEAN_VERSION/$tag

get() { git init -q "$1"; git -C "$1" remote add origin "$2"; git -C "$1" fetch -q --depth=1 origin "$3"; git -C "$1" checkout -q --detach FETCH_HEAD; }
# Mathlib and its packages at DIR; prints the packages' names.
mathlib() {
  get "$1" https://github.com/leanprover-community/mathlib4 "refs/tags/v$LEAN_VERSION"
  mkdir -p "$1/.lake/packages"
  python3 -c 'import json, sys
for p in json.load(open(sys.argv[1]))["packages"]: print(p["name"].strip("«»"), p["url"], p["rev"])' "$1/lake-manifest.json" |
    while read -r name url rev; do get "$1/.lake/packages/$name" "$url" "$rev"; echo "$name"; done
}

echo "$(date -u +%T) leap builds Mathlib"
build=$HOME/build
mathlib "$build" > /dev/null
(cd "$build" && LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false "$HOME/.leap/bin/leap" build --no-cache) > "$work/build.log" 2>&1 ||
  { tail -n 60 "$work/build.log"; exit 1; }
tail -n 1 "$work/build.log"
# What the comparison reads of a cold build (mathlib-cold.sh's output): its inputs, plan, statuses and set.
python3 - "$build" <<'PY'
import json, subprocess, sys
from pathlib import Path
build = Path(sys.argv[1])
state = build / ".lake/leap"
plan = json.loads((state / "plan.json").read_text())
rows = {}
# The parts of the build: with Mathlib the workspace, one can hold its packages too.
for status in (state / part / "status.jsonl" for part in ("dependencies", "build")):
    for line in status.read_text().splitlines() if status.exists() else []:
        row = json.loads(line)
        # A module the dependencies' part built is the build's from the cache: built by this run once.
        if not (row.get("cached") and row["module"] in rows):
            rows[row["module"]] = row
bad = [m for m, r in rows.items() if r["status"] != "built" or r.get("cached") or r.get("standIn") or r.get("onStandIns")]
tracked = set(subprocess.check_output(["git", "-C", build, "ls-files", "--", "Mathlib.lean", "Mathlib/*.lean"], text=True).split())
planned = {str(Path(m["file"]).relative_to(build)) for m in plan["modules"] if m["name"] in rows
           and not Path(m["file"]).is_relative_to(build / ".lake")}
print(f"{len(rows)} modules built, {len(planned & tracked)} of Mathlib's {len(tracked)} sources")
if bad or {m["name"] for m in plan["modules"]} != rows.keys() or not tracked or tracked - planned:
    sys.exit(f"not built from source: {bad[:20]}; Mathlib's sources left out: {sorted(tracked - planned)[:20]}")
(build / "status.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows.values()))
(build / "plugins.jsonl").write_text("")  # Mathlib's libraries have no plugins
(build / "plan.json").write_text(json.dumps(plan))
(build / "artifact-set.txt").write_text(f"{state / 'set'}\n")
PY
key=$(python3 -B bench/leapmeta-key.py dir HEAD)
printf 'Leap %s\nMathlib %s\nToolchain %s\nWorkspace mathlib\n' "$(git rev-parse HEAD)" "$(git -C "$build" rev-parse HEAD)" "$key" > "$build/inputs.txt"

echo "$(date -u +%T) stock's side"
bash release/aarch64/elan.sh > "$work/elan.log" 2>&1 || { tail -n 20 "$work/elan.log"; exit 1; }
export PATH=$HOME/.elan/bin:$PATH
stock=$s/ml-check pinned=$s/projects/CompPoly/.lake/packages
mkdir -p "$pinned" "$HOME/scratch"
ln -s "$stock" "$pinned/mathlib"
path=
for name in $(mathlib "$stock"); do
  ln -s "$stock/.lake/packages/$name" "$pinned/$name"
  path+=$stock/.lake/packages/$name/.lake/build/lib/lean:
done
path+=$stock/.lake/build/lib/lean:$HOME/.elan/toolchains/$LEAN_ELAN/lib/lean
(cd "$stock" && lake exe cache get && lake build -q Mathlib) > "$work/stock.log" 2>&1 || { tail -n 40 "$work/stock.log"; exit 1; }
modules=$s/term-elab/mathlib-modules meta=$s/term-elab/meta
mkdir -p "$s/term-elab" "$s/verif-elab/comppoly-env"
echo "$path" > "$s/verif-elab/comppoly-env/lean-path.txt"
(cd bench/term-elab/export && lake build -q leapexport && export LEAN_PATH=$path LEAN_NUM_THREADS=2 &&
  .lake/build/bin/leapexport "--modules=$modules" Mathlib &&
  "$HOME/.elan/toolchains/$LEAN_ELAN/bin/lean" --run ../TermElab.lean meta "$meta" Mathlib) > "$work/export.log" 2>&1 ||
  { tail -n 40 "$work/export.log"; exit 1; }
python3 bench/export-format.py meta HEAD > "$meta/export-format"
cmp "$meta/modules.txt" "$modules/modules.txt"
python3 -B bench/leap-build/compare-messages.py stock "$s/verif-elab/comppoly-env/lean-path.txt" "$modules/modules.txt" "$modules/messages.jsonl"

echo "$(date -u +%T) the comparison"
# The installed release's binary, which finds its native library and tools beside itself, and its toolchain set, where the
# comparison looks for the checkout's.
mkdir -p leap/target/release "$s/deps/leap"
ln -s "$release/bin/leap-elab" leap/target/release/leap-elab
ln -s "$release/toolchain" "$s/deps/leap/$key"
bash bench/file-build/mathlib-cold/mathlib-compare.sh "$build" "$out"
python3 - "$out/summary.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
sys.exit(not (s["compared"] > 0 and s["compatible"] == s["messagesCompatible"] == s["compared"]))
PY
