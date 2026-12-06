#!/usr/bin/env bash
# bench/gate/nightly.sh SHA OUT: the nightly check of main's head SHA, the large counterpart of the CI (gate.sh): every
# module in scope, each shard a remote-run on a gate VM of its own, into OUT/NAME, then the same verdict (verdict.py:
# nothing fails but the recorded deviations), OUT/verdict.txt, exit status 0 when it passes; a line of
# $R/nightlies.jsonl. A failure the CI's selection would not have caught is a cause select.py adds when rerun.
#   mathlib-compstark  all of CompStark in its workspace, with the Mathlib and CompPoly it imports, cold, compared with
#                      stock (shard-mathlib.sh); all of Mathlib is the daily dependency run's (mathlib-all), all of
#                      CompPoly validation's (files-comppoly)
#   mathlib-aeneas     all of Aeneas in its workspace, with the Mathlib it imports
#   mathlib-clean      all of Clean in its workspace, with the Mathlib it imports
#   core-tests   all of Init and Std from source and Lean and Lake over them with IR, then every Lean test
#                (shard-core-tests.sh over full lists)
#   verus        the kernel's Verus gate (shard-verus.sh): OUT/verus
#   mathlib-NAME each Lake project of bench/gate/nightly-lake.txt (its name, workspace and targets: the projects that
#                build clean against stock, their default targets but for modules stock does not build), cold from source
#                in its workspace, compared with stock
set -euo pipefail
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
S=$HOME/code/leap-scratch
echo "$sha" > "$out/revision"
started=$(date +%s)
tree=$(mktemp -d /tmp/nightly.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
# The pin is this script's checkout's (main's), whatever revision the tree is: an older one lacks its functions.
lib=$(cd "$(dirname "$(readlink -f "$0")")/../remote" && pwd)/lib.sh
trap '(source "$lib" 2> /dev/null && shared_unpin) || true; git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
# One generation of the shared data for every shard, pinned for this process: the newest one the revision reads
# (shared_newest_for: a landing that changed the formats after the candidate merged main publishes a generation it
# cannot read), and the same for every shard (each remote-run would otherwise pin the newest when it leases).
export REMOTE_SHARED_GENERATION
REMOTE_SHARED_GENERATION=$(source "$lib" && REMOTE_SHARED_GENERATION=$(shared_newest_for "$sha") && shared_pin > /dev/null &&
  echo "$SHARED_PINNED")
# The nightly's lists, every module and test, in place of select.py's: each project's own
# modules (those its stock export lists with a source in its checkout), Init, Std, Lean and Lake, and
# every test stock passes.
python3 -B - <<'LISTS'
import importlib.util
spec = importlib.util.spec_from_file_location('gate_select', 'bench/gate/select.py')
sel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sel)
checkouts = {'compstark': sel.S / 'projects/CompStark',
             'aeneas': sel.S / 'aeneas-lib/backends/lean', 'clean': sel.S / 'projects/Clean'}
for name, checkout in checkouts.items():
    graph = sel.env_graph(name)
    own = sorted(m for m in graph if (checkout / (m.replace('.', '/') + '.lean')).is_file())
    open(f'bench/gate/nightly-{name}.txt', 'w').write(''.join(m + '\n' for m in own))
LISTS
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Init|Std)(\.|$)' > bench/gate/core-roots.txt
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Lean|Lake)(\.|$)' > bench/gate/lean-roots.txt
python3 -B -c 'import sys; sys.path.insert(0, "bench/lean-tests"); import run; print("\n".join(sorted({run.target_rel(t) for k in (0, 1) for t in run.shard_targets(run.PREP, k, 2)})))' > bench/gate/tests.txt
shard() {
  local name=$1 t=$SECONDS status=0
  shift
  # On the gate VMs, whoever calls: land runs with its caller's own VM in REMOTE_VM, which remote-run would take.
  env -u REMOTE_VM REMOTE_TYPE=xlarge bench/remote/remote-run "$@" > "$out/$name.log" 2>&1 || status=$?
  echo "$name $status $((SECONDS - t)) $(grep -q '^remote: resuming .*, stopped while idle$' "$out/$name.log" && echo cold || echo warm)" >> "$out/shards.txt"
}
# start NAME CMD...: as gate.sh's (OUT/planned.txt).
start() {
  echo "$1" >> "$out/planned.txt"
  shard "$@" &
  pids+=($!)
}
: > "$out/shards.txt"
: > "$out/planned.txt"
# The project builds' per-command heartbeats for the heartbeat report (bench/heartbeats/report.py), which remote-run
# hands each shard.
export LEAP_PROFILE_BUILD=1
pids=()
start mathlib-compstark bench/gate/shard-mathlib.sh "$out/mathlib-compstark" bench/gate/nightly-compstark.txt projects/CompStark
start mathlib-aeneas bench/gate/shard-mathlib.sh "$out/mathlib-aeneas" bench/gate/nightly-aeneas.txt aeneas-lib/backends/lean
start mathlib-clean bench/gate/shard-mathlib.sh "$out/mathlib-clean" bench/gate/nightly-clean.txt projects/Clean
start core-tests bench/gate/shard-core-tests.sh "$out"
start verus bench/gate/shard-verus.sh "$out"
while read -r name workspace targets; do
  printf '%s\n' $targets > "bench/gate/nightly-$name.txt"
  start "mathlib-$name" bench/gate/shard-mathlib.sh "$out/mathlib-$name" "bench/gate/nightly-$name.txt" "$workspace"
done < bench/gate/nightly-lake.txt
# The memory milestone: cold builds of all of Mathlib by this revision's measured build (bench/memory-milestone/run.sh,
# on a whole xlarge), as the workspace (root) and as a fresh project's dependency (user), against stock's measured for
# the same Mathlib pin, toolchain and shape (below).
REMOTE_BUILD=measure start memory-milestone bench/memory-milestone/run.sh leap root "$out/memory-milestone"
REMOTE_BUILD=measure start memory-milestone-user bench/memory-milestone/run.sh leap user "$out/memory-milestone-user"
# The heartbeat report's G3: duper's build again in one lane, whose rows must equal the default lanes'.
start heartbeat-lanes env LEAP_COLD_LANES=1 bench/gate/shard-mathlib.sh "$out/heartbeat-lanes" bench/gate/nightly-duper.txt projects/Duper
for pid in "${pids[@]}"; do wait "$pid" || true; done
cp bench/gate/tests.txt "$out/tests.txt"
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
# Stock's side of the memory milestone, measured once per Mathlib pin, toolchain and shape on a pool xlarge (for the
# dashboard; the next nightly's run compares with it): memory-milestone/stock/PIN-LEAN for root, PIN-LEAN-user for user.
pin=$(git -C "$S/ml-check" rev-parse HEAD)
for shape in root user; do
  suffix=; [ "$shape" = root ] || suffix=-$shape
  milestone=$S/memory-milestone/stock/${pin:0:12}-$(sed 's/.*:v//' "$S/ml-check/lean-toolchain")$suffix
  if ! ls "$milestone"/*/result.json > /dev/null 2>&1 && ! systemctl --user is-active -q "memory-milestone-stock-$shape"; then
    mkdir -p "$milestone"
    systemd-run --user --unit="memory-milestone-stock-$shape" --collect -E PATH="$PATH" -E HOME="$HOME" --working-directory="$HOME/code/leap" \
      bash -c 'env -u REMOTE_VM REMOTE_TYPE=xlarge bench/remote/remote-run bench/memory-milestone/run.sh stock "$2" "$1/$(date -u +%m%d-%H%M)-stock" > "$1/job.log" 2>&1' _ "$milestone" "$shape"
  fi
done
# The heartbeat report (a report, not part of the verdict), and stock's rows for the projects that lack them for their
# inputs, each made on a pool VM by a unit of its own from the main checkout, for the next nightly.
python3 -B bench/heartbeats/report.py "$out" || echo "the heartbeat report failed" >&2
while read -r name workspace targets key; do
  [ -n "$name" ] || continue
  dir=$S/hb-stock/$name/$key
  mkdir -p "$dir"
  cp "$targets" "$dir/targets.txt"
  systemctl --user is-active -q "hb-stock-$name" ||
    systemd-run --user --unit="hb-stock-$name" --collect -E PATH="$PATH" -E HOME="$HOME" --working-directory="$HOME/code/leap" \
      bash -c 'env -u REMOTE_VM REMOTE_TYPE=xlarge REMOTE_INPUT="$2" bench/remote/remote-run bench/heartbeats/stock-rows.sh "$1" "$2/targets.txt" "$2" > "$2/job.log" 2>&1' \
      _ "$workspace" "$dir"
done < "$out/heartbeats/pending.txt"
ended=$(date +%s)
seconds=$(awk '{s += $3} END {print s + 0}' "$out/shards.txt")
jq -nc --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" '{started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: ($vmSeconds / 3600 * 0.20)}' >> "$R/nightlies.jsonl"
cat "$out/verdict.txt"
exit "$status"
