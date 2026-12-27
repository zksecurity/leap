#!/usr/bin/env bash
# leap-seed.sh OUT LEAN: a complete artifact toolchain set (deps/leap) over a Lean core this checkout built, inside a
# lane-run job: the first set of an artifact format, where no set of the format exists to refresh from
# (leap-refresh.sh), and the dependency lane's leap part, which makes main's set over main's own Lean core. LEAN is that
# Lean core's set (the dependency lane's lean part, over its core part); on it (LEAP_TOOLCHAIN), this checkout's LeapMeta
# is built over it (dependencies.py's leapmeta part), then this checkout's leap-elab builds its native library from the
# new set. OUT gets the part's directory (OUT/leapmeta: set, summary.json, statuses), OUT/native.log, the set's tags:
# leapmeta-key (leapmeta-key.py rev), core-key (leapmeta-key.py core), leapmeta-revision and producer-revision (both this
# checkout's HEAD), and its bin/cadical (cadical.sh, OUT/cadical.log). Exits nonzero when a step
# fails or a LeapMeta module is not compatible; the host publishes OUT/leapmeta/set as deps/leap/DIR
# (leapmeta-key.py dir).
set -euo pipefail
out=$1 lean=$2
tree=$(git rev-parse --show-toplevel)
mkdir -p "$out"
LEAP_TOOLCHAIN=$lean python3 -B "$tree/bench/file-build/dependencies.py" --deps "$lean" "$out/leapmeta" leapmeta > "$out/leapmeta.log" 2>&1
python3 - "$out/leapmeta/summary.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
if not (s.get('complete') and s.get('compatibleOnOwnImports') == s.get('expected')):
    sys.exit(f'LeapMeta not compatible: {s}')
PY
# The set holds every artifact its manifest names: LEAN's are linked into its store beside LeapMeta's.
python3 - "$lean/artifacts" "$out/leapmeta/set/artifacts" <<'PY'
import os, sys
src_root, dst_root = sys.argv[1], sys.argv[2]
if not os.path.isdir(src_root):
    sys.exit(f"leap-seed.sh: missing artifacts directory: {src_root}")
for dirpath, _, filenames in os.walk(src_root):
    rel = os.path.relpath(dirpath, src_root)
    dst_dir = dst_root if rel == '.' else os.path.join(dst_root, rel)
    os.makedirs(dst_dir, exist_ok=True)
    for name in filenames:
        target = os.path.join(dst_dir, name)
        if not os.path.lexists(target):
            os.link(os.path.join(dirpath, name), target)
PY
python3 -B "$tree/bench/leapmeta-key.py" rev HEAD > "$out/leapmeta/set/leapmeta-key"
python3 -B "$tree/bench/leapmeta-key.py" core HEAD > "$out/leapmeta/set/core-key"
git -C "$tree" rev-parse HEAD > "$out/leapmeta/set/leapmeta-revision"
cp "$out/leapmeta/set/leapmeta-revision" "$out/leapmeta/set/producer-revision"
# No set of the format to copy cadical from: it is built from source.
bash "$tree/bench/cadical.sh" "$out/leapmeta/set" /nonexistent > "$out/cadical.log" 2>&1
(cd "$tree/leap" && LEAP_TOOLCHAIN=$out/leapmeta/set ./native.sh target/release/leap-elab) > "$out/native.log" 2>&1
