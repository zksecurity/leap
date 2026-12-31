#!/usr/bin/env bash
# shard-cli.sh base | OUT: the CI's cli job (bench/ci/job.sh) in the merge's checkout, /home/agent/land. `base` checks out
# BASE (what the merge is compared with) beside it and builds its leap-elab, at the same time as job.sh builds the
# merge's. With OUT, once both are built and the job's data is there: the smoke test and the scripts of bench/leap-build
# at once, then, alone on the machine, the paired comparison of the merge with BASE, each over its own artifact toolchain
# set (leap-toolchain.sh: the same one when their LeapMeta and Lean core are the same).
set -euo pipefail
base=$(git rev-parse --verify "$BASE^{commit}")
# The base is built as the merge is (bench/ci/job.sh's build: CARGO_INCREMENTAL=0), in a tree beside it whose path is
# as long: a build embeds its tree's path, so the same code built under paths of two lengths is laid out differently,
# and its memory differs by whole transparent huge pages. pr-performance.py finds it at $tmp/base.
tree=${PWD%/*}/base
[ "${#tree}" = "${#PWD}" ] || { echo "shard-cli: the base's tree $tree is not as long a path as $PWD" >&2; exit 1; }
RUSTUP_TOOLCHAIN=$(cd leap && rustup show active-toolchain | cut -d' ' -f1)
export RUSTUP_TOOLCHAIN
base_crate() { [ -f "$tree/leap/Cargo.toml" ] && echo leap || echo elab; }
if [ "$1" = base ]; then
  git worktree add --quiet --detach "$tree" "$base"
  cd "$tree/$(base_crate)"
  CARGO_INCREMENTAL=0 exec cargo build --locked --release -q
fi
out=$1
# On the filesystem of the toolchain sets, for the scripts' temporary directories too: in a home there leap links a set's artifacts, and across
# filesystems it copies them, 4 GB for each home, which can keep the disk busy for longer than a script waits. The path is short, as sockets
# lie below it. A script must not change the mode or the contents of a file that leap linked: it is the set's.
TMPDIR=$(mktemp -d "$HOME/cli.XXXXXX")
export TMPDIR
trap 'find "$TMPDIR" -type d -exec chmod u+w {} +; rm -rf "$TMPDIR"' EXIT
tmp=$(mktemp -d)
ln -s "$tree" "$tmp/base"
toolchain=$(bench/leap-toolchain.sh .)
base_toolchain=$(bench/leap-toolchain.sh "$tree")
export LEAP_TOOLCHAIN="$toolchain" BASE_LEAP_TOOLCHAIN="$base_toolchain"
(cd "$tree/$(base_crate)" && LEAP_TOOLCHAIN=$base_toolchain ./native.sh)
ln -sf leap-elab "$tree/$(base_crate)/target/release/leap"
ln -sf leap-elab "$PWD/leap/target/release/leap"
# What the builds wrote has to be on the disk first. Else each script waits for it with its own first write to its cache, and one that starts
# leap with a limit of time can reach that without leap having done anything.
behind=$(awk '/^(Dirty|Writeback):/ {kb += $2} END {print int(kb / 1024)}' /proc/meminfo)
begun=$(date +%s%N)
sync
echo "shard-cli: $behind MB waited to be written to the disk, for $((($(date +%s%N) - begun) / 1000000)) ms"
# Each has directories and a HOME of its own. A failed one leaves the contributor the measurements and the others' results.
scripts=(smoke regressions early-cutoff baseline exact-manifests readonly-dist executable plan-cache process unusable-artifacts old-version long-check waiting-root artifact-changes foreign-proc lost-builds edited-files install-ahead)
pids=()
for script in "${scripts[@]}"; do
  bash "bench/leap-build/$script.sh" > "$tmp/$script.log" 2>&1 & pids+=($!)
done
scripts_ok=1
for i in "${!scripts[@]}"; do
  ended=0
  wait "${pids[i]}" || ended=$?
  echo "== ${scripts[i]}"
  cat "$tmp/${scripts[i]}.log"
  [ "$ended" = 0 ] || { echo "shard-cli: ${scripts[i]} failed (exit $ended)" >&2; scripts_ok=0; }
done
python3 -B bench/gate/pr-performance.py "$tmp" "$out"
[ "$scripts_ok" = 1 ] || exit 1
touch "$out/smoke-passed"
