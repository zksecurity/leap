#!/usr/bin/env bash
# bench/ci/cache-deps.sh OUT P...: projects P (comppoly, compstark, aeneas) built through leap's public cache format,
# with this checkout's leap-elab (leap/target/release) over its artifact toolchain set (deps/leap/NAME, NAME what
# `leapmeta-key.py dir HEAD` names). For each P, in a workspace copied from its shared checkout without builds:
# - the producer, in a home of its own: `leap build --no-olean` of the workspace's default targets (every module built by
#   leap, as the CI's dependency sets are), twice more in a copy at a path one character longer after a change to one
#   of P's guard modules (bench/file-build/guards.txt), as release/cache-package.sh does, then `leap cache pack
#   OUT/served`;
# - the consumer, in a fresh home and workspace: `leap cache get` from a local HTTP server of OUT/served, then
#   `leap build` of the guard modules.
# OUT/P/*.log are the steps' logs and OUT/P/result.json their outcomes and wall times. Exits nonzero when a step fails.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
s=${SCRATCH:-$HOME/code/leap-scratch}
out=$(realpath -m "$1")
shift
bin=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
toolchain=$s/deps/leap/$name
[ -s "$toolchain/format" ] || { echo "cache-deps: no artifact toolchain set $toolchain" >&2; exit 2; }
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup} CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH LEAP_TOOLCHAIN
work=$(mktemp -d)
trap 'chmod -R u+w "$work" 2> /dev/null; rm -rf "$work"' EXIT
# OUT is made afresh: a VM keeps an earlier run's (remote-run copies outputs back and leaves them there).
rm -rf "$out"
mkdir -p "$out/served"
leap() { (exec -a leap "$bin" "$@"); }
# home DIR: a fresh home on the toolchain set.
home() {
  mkdir -p "$1/.cache/leap/toolchains"
  ln -s "$toolchain" "$1/.cache/leap/toolchains/$LEAN_ELAN"
}
# workspace P DIR: P's checkout without builds.
workspace() {
  rsync -a --exclude /.lake/build --exclude /.lake/leap --exclude '/.lake/packages/*/.lake' "${checkout[$1]}/" "$2/"
}
# step P NAME CMD...: CMD in the current directory, logged to OUT/P/NAME.log, its status and wall time recorded.
step() {
  local p=$1 n=$2 start status=0
  shift 2
  start=$(date +%s.%N)
  "$@" > "$out/$p/$n.log" 2>&1 || status=$?
  printf '{"step": "%s", "status": %d, "wall": %.1f}\n' "$n" "$status" "$(echo "$(date +%s.%N) - $start" | bc)" >> "$out/$p/steps.jsonl"
  return "$status"
}
# project P: P's producer and consumer, each step's failure ending it.
project() {
  local p=$1 dir=$work/$p-producer-ws server port status=0
  export HOME=$work/$p-producer
  home "$HOME"
  workspace "$p" "$dir"
  cd "$dir" || return 1
  # The workspace's default targets: `leap cache pack` packs the dependency modules a build of them reads.
  step "$p" producer-build leap build --no-olean || return 1
  # As release/cache-package.sh: the next builds run in a copy at a path one character longer, which verifies the
  # dependencies' path-scoped entries and makes them portable; the first makes the whole dependency set, the second
  # derives its snapshot and kernel image.
  mkdir "${dir}2"
  tar -C "$dir" --exclude=./.lake/build --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "${dir}2" -xf -
  dir=${dir}2
  cd "$dir" || return 1
  for n in 1 2; do
    printf '\n' >> "${targets[0]//.//}.lean"
    step "$p" producer-again-$n leap build --no-olean || return 1
  done
  step "$p" pack leap cache pack "$out/served" || return 1
  grep -q "with the set's snapshot and kernel image" "$out/$p/pack.log" || { echo "cache-deps: $p: the archive lacks the set's snapshot and kernel image" >&2; return 1; }
  # The consumer, from a server of OUT/served on this machine (leap reads the cache over HTTP).
  export HOME=$work/$p-consumer
  home "$HOME"
  workspace "$p" "$work/$p-consumer-ws"
  cd "$work/$p-consumer-ws" || return 1
  port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
  python3 -m http.server --bind 127.0.0.1 --directory "$out/served" "$port" > "$out/$p/server.log" 2>&1 & server=$!
  until curl -s -o /dev/null "http://127.0.0.1:$port/"; do sleep 0.2; done
  { LEAP_CACHE_URL=http://127.0.0.1:$port step "$p" get leap cache get && step "$p" consumer-build leap build "${targets[@]}"; } || status=1
  kill "$server"
  return "$status"
}
status=0
for p in "$@"; do
  mapfile -t targets < <(awk -v p="$p" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt")
  [ ${#targets[@]} != 0 ] || { echo "cache-deps: no guard modules of $p" >&2; exit 2; }
  mkdir -p "$out/$p"
  : > "$out/$p/steps.jsonl"
  (project "$p") || { status=1; echo "cache-deps: $p failed: $(tail -1 "$out/$p/steps.jsonl")" >&2; }
  python3 -c 'import json, sys; print(json.dumps([json.loads(l) for l in open(sys.argv[1])]))' "$out/$p/steps.jsonl" > "$out/$p/result.json"
done
exit "$status"
