#!/usr/bin/env bash
# release/aarch64/mathlib.sh RELEASE OUT: all of Mathlib, at its tag of the checkout's Lean version, built by the release
# build RELEASE (release/build.sh's output) from empty caches with stock hidden, and each module's artifact and messages
# compared with stock's (bench/file-build/mathlib-cold), into OUT. Stock's side is made here, from the builds Mathlib
# publishes for the tag (`lake exe cache get`). Fails when a module does not build or differs.
set -euo pipefail
cd "$(dirname "$0")/../.."
release=$(realpath "$1") out=$(realpath -m "$2")
source bench/lean-version.sh
repo=$PWD lean=$HOME/.elan/toolchains/$LEAN_ELAN/bin/lean
s=$HOME/code/leap-scratch
get() { git init -q "$1"; git -C "$1" remote add origin "$2"; git -C "$1" fetch -q --depth=1 origin "$3"; git -C "$1" checkout -q --detach FETCH_HEAD; }

# The CI's shared data, as far as the comparison reads it: Mathlib's checkout and its packages'.
mathlib=$s/ml-check pinned=$s/projects/CompPoly/.lake/packages
get "$mathlib" https://github.com/leanprover-community/mathlib4 "refs/tags/v$LEAN_VERSION"
mkdir -p "$pinned" "$mathlib/.lake/packages"
ln -s "$mathlib" "$pinned/mathlib"
path=
while read -r name url rev; do
  get "$mathlib/.lake/packages/$name" "$url" "$rev"
  ln -s "$mathlib/.lake/packages/$name" "$pinned/$name"
  path+=$mathlib/.lake/packages/$name/.lake/build/lib/lean:
done < <(python3 -c 'import json, sys
for p in json.load(open(sys.argv[1]))["packages"]: print(p["name"].strip("«»"), p["url"], p["rev"])' "$mathlib/lake-manifest.json")
path+=$mathlib/.lake/build/lib/lean:$HOME/.elan/toolchains/$LEAN_ELAN/lib/lean

# Stock's declarations, metadata and messages.
(cd "$mathlib" && lake exe cache get && lake build -q Mathlib) > "$RUNNER_TEMP/stock.log" 2>&1 || { tail -n 40 "$RUNNER_TEMP/stock.log"; exit 1; }
modules=$s/term-elab/mathlib-modules meta=$s/term-elab/meta
mkdir -p "$s/term-elab" "$s/verif-elab/comppoly-env"
echo "$path" > "$s/verif-elab/comppoly-env/lean-path.txt"
(cd bench/term-elab/export && lake build -q leapexport && export LEAN_PATH=$path LEAN_NUM_THREADS=2 &&
  .lake/build/bin/leapexport "--modules=$modules" Mathlib && "$lean" --run ../TermElab.lean meta "$meta" Mathlib) > "$RUNNER_TEMP/export.log" 2>&1 ||
  { tail -n 40 "$RUNNER_TEMP/export.log"; exit 1; }
python3 bench/export-format.py meta HEAD > "$meta/export-format"
cmp "$meta/modules.txt" "$modules/modules.txt"
python3 -B bench/leap-build/compare-messages.py stock "$s/verif-elab/comppoly-env/lean-path.txt" "$modules/modules.txt" "$modules/messages.jsonl"

# The release's own binaries and toolchain set, where the comparison looks for the checkout's.
work=$(mktemp -d)
tar -C "$work" -xzf "$release"/leap-*.tar.gz
root=$(ls -d "$work"/leap-*)
mkdir -p leap/target/release "$s/deps/leap"
cp "$root/bin/leap-elab" "$root/bin/leap-launch" leap/target/release/
ln -s "$root/toolchain" "$s/deps/leap/$(python3 -B bench/leapmeta-key.py dir HEAD)"
# The shared data's generation, which the build records: this job makes its own, once.
REMOTE_SHARED_GENERATION=1 bash bench/file-build/mathlib-cold/mathlib-cold.sh "$out/build" "$(git -C "$mathlib" rev-parse HEAD)"
bash bench/file-build/mathlib-cold/mathlib-compare.sh "$out/build" "$out/comparison"
python3 - "$out/comparison/summary.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
print(f"{s['compatible']} artifacts and {s['messagesCompatible']} modules' messages of {s['compared']} are stock's")
sys.exit(not (s['compared'] > 0 and s['compatible'] == s['messagesCompatible'] == s['compared']))
PY
