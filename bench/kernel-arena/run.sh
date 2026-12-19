#!/usr/bin/env bash
# kernel-arena/run.sh OUT: leap-kernel on the Lean Kernel Arena's Mathlib test on this machine, as the arena builds and
# runs it: this checkout's kernel/ built by kernel/build.sh, KERNEL_THREADS=4, the export on standard input, whose
# meta.lean.version (4.36.0) selects the kernel rules. The export is export.sh's, kept in ~/.cache/kernel-arena and made again when it is missing or its sha256 is not the arena's
# (mathlib.ndjson.sha256). Writes OUT/result.json: leap-kernel's revision, exit status, user instructions of the whole
# process (perf stat -e instructions:u), wall time, peak resident set and this machine's processor, and when it does
# not accept, the start of its output (which names the first declaration it rejects or declines); and
# OUT/input.sha256. The check gets three hours.
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
tree=$(cd "$here/../.." && pwd)
cache=$HOME/.cache/kernel-arena
mkdir -p "$cache"
in=$cache/mathlib.ndjson
want=$(cut -d' ' -f1 "$here/mathlib.ndjson.sha256")
digest() { [ -s "$in" ] && sha256sum "$in" | cut -d' ' -f1; }
[ "$(digest)" = "$want" ] || "$here/export.sh" "$cache" > "$out/export.log" 2>&1
[ "$(digest)" = "$want" ] || { echo "kernel-arena: the Mathlib export's sha256 is not $want (see $out/export.log)" >&2; exit 1; }
cp "$here/mathlib.ndjson.sha256" "$out/input.sha256"
(cd "$tree/kernel" && ./build.sh) > "$out/build.log" 2>&1
status=0
(cd "$tree/kernel" && KERNEL_THREADS=4 /usr/bin/time -f '%e %M' -o "$out/time" timeout 10800 \
  perf stat -x, -e instructions:u -o "$out/perf" -- target/release/leap-kernel < "$in" > "$out/check.log" 2>&1) || status=$?
python3 - "$out" "$(git -C "$tree" rev-parse HEAD)" "$status" "$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -1)" <<'PY'
import json, sys
out, rev, status, cpu = sys.argv[1:]
wall, rss = open(f'{out}/time').read().split()[-2:]
instructions = next(int(l.split(',')[0]) for l in open(f'{out}/perf') if ',instructions' in l)
result = {'revision': rev, 'exit': int(status), 'instructions': instructions, 'wall': float(wall), 'maxRssKiB': int(rss),
          'processor': cpu}
if result['exit']:
    result['output'] = open(f'{out}/check.log', errors='replace').read(2000)
open(f'{out}/result.json', 'w').write(json.dumps(result) + '\n')
print(json.dumps(result))
PY
