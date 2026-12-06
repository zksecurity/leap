# validate-builds.sh, sourced by validate-part.sh: how validation measures the projects' full builds and their
# performance builds (the files-P and perf-P parts). It is the measurement that validate.sh's performance-suite hash
# covers (with the memory sampler, the guard modules and the lane count): runs measured by another version of it do not
# compare, while changes to validate-part.sh's other parts leave the history of peak memory and span comparable.
# It reads validate-part.sh's tree, s, image, bin and out.

declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
# file_build BIN P DIR [MODULE...]: BIN's file build of project P into DIR, its log in DIR.log, on CPUs 0-7 (the 8-core
# build the span models, whatever the VM's size). The build runs in a
# cgroup of its own (a scope of the user's systemd), from cold caches (dropped just before: the part is its VM's only
# job), and DIR/memory.json gets the peak of the anonymous memory charged to it, the build's processes together, as
# peakCgroup, and the peak of that anonymous memory plus the page cache the build read (every file page it fetched,
# readahead included, not the pages it wrote) as peakMemory, with its two parts then (peakMemoryAnon, peakMemoryFile),
# each with when the build reached it (peakCgroupMillis, peakMemoryMillis; bench/cgroup-anon-peak.py): unlike the
# build's own samples of its process tree, which charge each forked process the anonymous pages it shares with the
# zygote, these count each page once and miss no short peak of a child.
# The projects' dependency sets are built over our own Lean core: a file build runs on the complete artifact toolchain set
# of this checkout's LeapMeta (deps/leap/DIR, LEAP_TOOLCHAIN), which carries that core, with BIN's native library for it.
# The checkout is the source tree elab/lean-meta is in: the performance parts' tree holds only binaries and a link to it.
file_build() {
  local bin=$1 p=$2 d=$3 name src
  shift 3
  src=$(readlink -f "$tree/elab/lean-meta/../..")
  name=$(python3 -B "$src/bench/remote/leapmeta-key.py" dir "$(git -C "$src" rev-parse HEAD)")
  [[ $name =~ ^[0-9a-f]{64}$ ]] && [ -s "$s/deps/leap/$name/format" ] ||
    { echo "build failed: no artifact toolchain set deps/leap/$name for this checkout" > "$d.log"; return 0; }
  # P's set over that toolchain set's Lean core (project-set.sh): a bisection's probe of an older commit runs on an
  # older core than the published sets'.
  local deps
  deps=$(SCRATCH=$s "$(dirname "${BASH_SOURCE[0]}")/project-set.sh" "$src" "$p" 2> "$d.log") ||
    { echo "build failed: no dependency set of $p over this checkout's Lean core" >> "$d.log"; return 0; }
  LEAP_TOOLCHAIN=$s/deps/leap/$name "$src/elab/native.sh" "$bin" > "$d.native.log" 2>&1 ||
    { { echo "build failed: the native library did not build from deps/leap/$name"; cat "$d.native.log"; } > "$d.log"; return 0; }
  { sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null; } ||
    { echo "build failed: the page cache could not be dropped" > "$d.log"; return 0; }
  PEAK=$d.peak SAMPLER=$(dirname "$0")/cgroup-anon-peak.py XDG_RUNTIME_DIR=/run/user/$(id -u) \
    LEAP_TOOLCHAIN=$s/deps/leap/$name LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$image" \
    taskset -c 0-7 /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ \
    "$bin" build "${checkout[$p]}" "$deps" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" \
    "$d" "$@" > "$d.log" 2>&1 || echo "build failed: $p" >> "$d.log"
  if [ -s "$d.peak" ] && [ -s "$d/memory.json" ]; then
    python3 -c 'import json, sys; p = sys.argv[1]; m = json.load(open(p)); m["peakCgroup"], m["peakCgroupMillis"], m["peakMemory"], m["peakMemoryMillis"], m["peakMemoryAnon"], m["peakMemoryFile"], m["peakCgroupPrivate"], m["peakCgroupShmem"], m["peakCgroupMapped"] = map(int, open(sys.argv[2]).read().split()); json.dump(m, open(p, "w"))' \
      "$d/memory.json" "$d.peak"
  fi
  rm -f "$d.peak"
}

# files_part P [MODULE...]: the files-P part.
files_part() {
  local p=$1
  shift
  mkdir -p "$out/files"
  # The measured build's startup alone first makes the VM-local caches the build reads (the kernel base, the
  # dependency snapshot, the startup's indexes of the images): a VM without one would otherwise make it inside the
  # measurement, in memory (some 3 GB more peak anonymous memory on CompStark) and instructions.
  warm=$(mktemp -d)
  trap 'rm -rf "$warm"' EXIT
  file_build "$bin" "$p" "$warm/$p" --startup-only "$@"
  dest=$out/files/$p
  start=$(date +%s%N)
  file_build "$bin" "$p" "$dest" "$@"
  wall=$(( $(date +%s%N) - start ))
  if [ -d "$dest" ]; then
    python3 - "$dest/wall.json" "$wall" "$(find "$dest/lanes" -mindepth 1 -maxdepth 1 -type d -name '[0-9]*' 2>/dev/null | wc -l)" <<'PY'
import json, sys
path, wall, lanes = sys.argv[1:]
cpu = next(l.split(':', 1)[1].strip() for l in open('/proc/cpuinfo') if l.startswith('model name'))
json.dump({'wall': int(wall) / 1e9, 'lanes': int(lanes), 'cpu': cpu}, open(path, 'w'))
PY
  fi
  [ "${STOCK_WALL:-}" != 1 ] || python3 -B "$(dirname "$0")/stock-wall.py" "$p" "$out/files/$p.stock-wall.json" > "$out/files/$p.stock-wall.log" 2>&1 || true
}

# perf_part P TARGET...: the perf-P part.
perf_part() {
  local p=$1
  shift
  [ "$#" -gt 0 ] || { echo "no performance targets for $p" >&2; exit 2; }
  mkdir -p "$out/performance/files"
  dest=$out/performance/files/$p
  warm=$(mktemp -d)
  trap 'rm -rf "$warm"' EXIT
  # A warm-up build of the same closure first makes the VM-local caches the measured build reads (the kernel base, the
  # dependency snapshot, the interpreter's prepared code).
  file_build "$bin" "$p" "$warm/$p" "$@"
  if ! grep -q '^file build: ' "$warm/$p.log" || grep -q '^build failed: ' "$warm/$p.log"; then
    cp "$warm/$p.log" "$dest.log"
    exit 1
  fi
  rm -rf "$warm/$p"
  file_build "$bin" "$p" "$dest" "$@"
  grep -q '^file build: ' "$dest.log"
  ! grep -q '^build failed: ' "$dest.log"
}
