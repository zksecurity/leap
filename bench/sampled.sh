#!/usr/bin/env bash
# sampled.sh PEAK CPUS WINDOW-ARG... -- CMD...: CMD timed and sampled on the processors CPUS, in a cgroup of its own (a scope of the user's
# systemd): its window (bench/window.py --cpus CPUS WINDOW-ARG...) holds CMD and the sampler beside it, both on CPUS, and nothing of the preparation
# here. PEAK gets the peaks of the cgroup's memory, sampled every 10 ms (bench/cgroup-anon-peak.py). The measured builds of leap
# (validate-builds.sh) and of stock (stock-wall.py) both run through it.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")") peak=$1 cpus=$2 window=()
shift 2
while [ "$1" != -- ]; do window+=("$1"); shift; done
shift
slice=$(python3 -B "$here/caller_slice.py")
PEAK=$peak SAMPLER=$here/cgroup-anon-peak.py XDG_RUNTIME_DIR=/run/user/$(id -u) \
  exec python3 -B "$here/window.py" --cpus "$cpus" "${window[@]}" taskset -c "$cpus" \
    /usr/bin/systemd-run --user --scope --slice="$slice" -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ "$@"
