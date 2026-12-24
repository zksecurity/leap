#!/usr/bin/env bash
# cold.sh PROJECT: a cold `leap build` of the Lake workspace PROJECT (a checkout with its packages, as the pinned copies
# under ~/code/leap-scratch have them) with this checkout's leap-elab, on its toolchain set (deps/leap/NAME, linked as
# the lanes link it), in a new directory under $TMPDIR, the only one it writes to: a HOME of its own with an empty cache,
# and in project/ a copy of PROJECT without Lake's and leap's builds and configuration caches, where a link out of
# PROJECT is a copy of what it names. Prints the build's time and outcome, the modules' counts by status, each failure
# with the number of modules it blocks, and the directory, which stays: the build's output is in its build.out, the
# statuses in its project/.lake/leap/{dependencies,build}. Exits as the build does.
set -euo pipefail
[ $# = 1 ] || { echo "usage: cold.sh PROJECT" >&2; exit 2; }
IFS= read -r -d '' project < <(realpath -ze -- "$1") || exit 2
[ -f "$project/lakefile.lean" ] || [ -f "$project/lakefile.toml" ] || { echo "cold.sh: not a Lake workspace: $project" >&2; exit 2; }
IFS= read -r -d '' tmp < <(realpath -ze -- "${TMPDIR:-/tmp}") || exit 2
[[ $tmp/ != "$project"/* ]] || { echo "cold.sh: the temporary directory $tmp is in $project" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
root=$(mktemp -d "$tmp/leap-cold.XXXXXX")
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export HOME=$root/home
mkdir -p "$HOME/.cache/leap/toolchains"
ln -s "$scratch/deps/leap/$name" "$HOME/.cache/leap/toolchains/$LEAN_ELAN"
work=$root/project
rsync -a --copy-unsafe-links --exclude .lake/build --exclude .lake/config --exclude .lake/leap --exclude build/ "$project/" "$work/"
cd "$work"
unset LEAN_PATH LEAP_LEAN_PATH
start=$(date +%s)
status=0
(exec -a leap "$repo/leap/target/release/leap-elab" build) > "$root/build.out" 2>&1 || status=$?
echo "leap build: exit $status, $(( $(date +%s) - start )) s, in $root"
tail -5 "$root/build.out"
{ cat .lake/leap/dependencies/status.jsonl .lake/leap/build/status.jsonl 2>/dev/null || true; } | python3 -c '
import json, sys, collections
# A module both builds have is the last one'"'"'s (`leap build` reports it so).
rows = list({r["module"]: r for r in map(json.loads, sys.stdin)}.values())
print(dict(collections.Counter(r["status"] for r in rows)), "cached", sum(bool(r.get("cached")) for r in rows))
by = {r["module"]: r for r in rows}
def root(m, seen=()):
    r = by.get(m)
    return m if r is None or r["status"] != "blocked" or m in seen else root(r["by"], seen + (m,))
roots = collections.Counter(root(r["module"]) for r in rows if r["status"] == "blocked")
for r in rows:
    if r["status"] == "failed":
        print("failed", r["module"], "|", r.get("stage"), "|", (r.get("reason") or "")[:200].replace("\n", " "), "| blocks", roots.get(r["module"], 0))
'
exit "$status"
