#!/usr/bin/env bash
# release/aarch64/set.sh OUT: the artifact toolchain set of this checkout for the machine it runs on, into OUT/leap/set:
# Lean core and LeapMeta built from source by the checkout's leap-elab (cargo's `release` profile, with its native
# library), as the dependency lane builds them (bench/lanes/deps-part.sh), each module of Lean core compared with stock's.
# Fails when one differs.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(realpath -m "$1")
(cd leap && cargo build --release -q --bin leap-elab --bin leap-launch && cd lean-meta && lake build -q)
(cd leap && ./native.sh target/release/leap-elab)
mkdir -p "$out" "$HOME/code/leap-scratch/baseline-run/out" "$HOME/code/leap-scratch/deps/leap"
part() {
  echo "$(date -u +%T) $1"
  # In a scope of its own under the user's manager: bench/measured.sh's scopes inherit their slice from it.
  XDG_RUNTIME_DIR=/run/user/$(id -u) systemd-run --user --scope -q bash bench/lanes/deps-part.sh "$out" "$@" > "$out/$1.out" 2>&1 ||
    { tail -n 80 "$out/$1.out" | cut -c1-400; echo "release/aarch64/set.sh: $1 failed" >&2; exit 1; }
}
part toolchain
part core "" "$out/toolchain/set"
part lean "$out/core/set" "$out/toolchain/set"
python3 - "$out" <<'PY'
import json, sys
for part in ('core', 'lean'):
    rows = [json.loads(line) for line in open(f'{sys.argv[1]}/{part}/status.jsonl')]
    bad = [r for r in rows if r['status'] != 'built' or not r.get('compatible')]
    print(f'{part}: {len(rows) - len(bad)}/{len(rows)} modules compatible with stock')
    for r in bad[:20]: print(r['module'], r['status'], str(r.get('reason'))[:300])
    if bad or not rows: sys.exit(1)
PY
part leap "$out/lean/set"
echo "$(date -u +%T) done"
