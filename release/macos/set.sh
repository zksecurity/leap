#!/usr/bin/env bash
# release/macos/set.sh OUT: the artifact toolchain set of this checkout for macOS arm64, into OUT/leap/set:
# Lean core and LeapMeta built from source by the checkout's `target/measure` leap-elab (built first by
# `release/build.sh --build-cargo`, with its native library), each module of Lean core compared with stock's.
# Fails if `target/measure` binaries are missing, `target/release` already exists, or any module differs.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1")
for bin in leap-elab leap-launch leap-unpack; do
  [ -x "leap/target/measure/$bin" ] || {
    echo "release/macos/set.sh: missing leap/target/measure/$bin (run release/build.sh --build-cargo first)" >&2
    exit 1
  }
done
if [ -e leap/target/release ] || [ -L leap/target/release ]; then
  echo "release/macos/set.sh: refusing preexisting leap/target/release" >&2
  exit 1
fi
ln -s measure leap/target/release
(cd leap/lean-meta && lake build -q)
(cd leap && ./native.sh target/release/leap-elab)
mkdir -p "$out" "$HOME/code/leap-scratch/baseline-run/out" "$HOME/code/leap-scratch/deps/leap"
run_part() {
  local name=$1
  shift
  echo "$(date -u +%T) $name"
  mkdir -p "$out/$name"
  PYTHONUNBUFFERED=1 python3 -B bench/file-build/dependencies.py "$out/$name" "$@" > "$out/$name.out" 2>&1 || {
    head -n 40 "$out/$name.out" | cut -c1-400
    echo "--- tail ---"
    tail -n 60 "$out/$name.out" | cut -c1-400
    [ ! -f "$out/$name/build/status.jsonl" ] || { echo "--- status.jsonl head ---"; head -n 10 "$out/$name/build/status.jsonl" | cut -c1-400; }
    echo "release/macos/set.sh: $name failed" >&2
    exit 1
  }
}
run_part toolchain toolchain
run_part core core --parser-bootstrap "$out/toolchain/set"
run_part lean lean --deps "$out/core/set" --parser-bootstrap "$out/toolchain/set"
python3 - "$out" <<'PY'
import json, sys
for part in ('core', 'lean'):
    rows = [json.loads(line) for line in open(f'{sys.argv[1]}/{part}/build/status.jsonl')]
    bad = [r for r in rows if r['status'] != 'built' or not r.get('compatible')]
    print(f'{part}: {len(rows) - len(bad)}/{len(rows)} modules compatible with stock')
    for r in bad[:20]: print(r['module'], r['status'], str(r.get('reason'))[:300])
    if bad or not rows: sys.exit(1)
PY
echo "$(date -u +%T) leap"
mkdir -p "$out/leap"
if ! command -v nproc > /dev/null 2>&1; then
  mkdir -p "$out/bin"
  printf '#!/bin/sh\nsysctl -n hw.ncpu\n' > "$out/bin/nproc"
  chmod +x "$out/bin/nproc"
  export PATH="$out/bin:$PATH"
fi
bash bench/lanes/leap-seed.sh "$out/leap-work" "$out/lean/set" > "$out/leap.out" 2>&1 || {
  tail -n 80 "$out/leap.out" | cut -c1-400
  for log in "$out/leap-work/leapmeta.log" "$out/leap-work/cadical.log" "$out/leap-work/native.log"; do
    if [ -s "$log" ]; then
      echo "--- $(basename "$log") ---"
      tail -n 60 "$log" | cut -c1-400
    fi
  done
  echo "release/macos/set.sh: leap failed" >&2
  exit 1
}
cp -a "$out/leap-work/leapmeta/set" "$out/leap/set"
rm -rf "$out/leap-work"
echo "$(date -u +%T) done"
