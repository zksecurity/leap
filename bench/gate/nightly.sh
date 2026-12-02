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
trap 'git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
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
: > "$out/shards.txt"
pids=()
shard mathlib-compstark bench/gate/shard-mathlib.sh "$out/mathlib-compstark" bench/gate/nightly-compstark.txt projects/CompStark &
pids+=($!)
shard mathlib-aeneas bench/gate/shard-mathlib.sh "$out/mathlib-aeneas" bench/gate/nightly-aeneas.txt aeneas-lib/backends/lean &
pids+=($!)
shard mathlib-clean bench/gate/shard-mathlib.sh "$out/mathlib-clean" bench/gate/nightly-clean.txt projects/Clean &
pids+=($!)
shard core-tests bench/gate/shard-core-tests.sh "$out" &
pids+=($!)
shard verus bench/gate/shard-verus.sh "$out" &
pids+=($!)
while read -r name workspace targets; do
  printf '%s\n' $targets > "bench/gate/nightly-$name.txt"
  shard "mathlib-$name" bench/gate/shard-mathlib.sh "$out/mathlib-$name" "bench/gate/nightly-$name.txt" "$workspace" &
  pids+=($!)
done < bench/gate/nightly-lake.txt
wait "${pids[@]}"
cp bench/gate/tests.txt "$out/tests.txt"
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
ended=$(date +%s)
seconds=$(awk '{s += $3} END {print s + 0}' "$out/shards.txt")
jq -nc --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" '{started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: ($vmSeconds / 3600 * 0.20)}' >> "$R/nightlies.jsonl"
cat "$out/verdict.txt"
exit "$status"
