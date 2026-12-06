#!/usr/bin/env bash
# From the Leap checkout, build Mathlib at PIN into OUT with an empty Leap cache.
# MODULES lists workspace targets, one per line. The default target is Mathlib.
# WORKSPACE is a project checkout relative to the shared data directory. PIN is `none` for a workspace without Mathlib,
# whose MODULES it then takes; its coverage is that of its root package's tracked sources.
# OLEAN `olean` gives the checkout stock's Lake builds of its packages and its root package (the shared checkouts'
# `.lake/build`, which `lake exe cache get` and `lake build` made), which the build then converts rather than builds.
# Usage: mathlib-cold.sh OUT PIN [MODULES [WORKSPACE [OLEAN]]]
set -euo pipefail
out=$(realpath -m "$1")
mathlib=$2
modules=${3:-}
workspace=${4:-}
olean=${5:-}
case "$olean" in ''|olean) ;; *) printf 'OLEAN is `olean` or empty, not %s.\n' "$olean" >&2; exit 1 ;; esac
repo=$(pwd)
source "$repo/bench/lean-version.sh"
shared=$HOME/code/leap-scratch
toolchain=$LEAN_ELAN
if [[ ! ${REMOTE_SHARED_GENERATION:-} =~ ^[0-9]+$ ]]; then
  printf 'Cold Mathlib needs a pinned shared data generation. Run it through remote-run.\n' >&2
  exit 1
fi
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir HEAD)
base=$shared/deps/leap/$key
expected=$(python3 -B "$repo/bench/remote/leapmeta-key.py" rev HEAD)
if [ ! -s "$base/format" ] || [ ! -x "$base/bin/cadical" ] ||
    [ "$(cat "$base/leapmeta-key" 2>/dev/null)" != "$expected" ]; then
  printf 'Shared generation %s needs toolchain %s with matching LeapMeta and cadical.\n' \
    "$REMOTE_SHARED_GENERATION" "$key" >&2
  exit 1
fi
if [ -e "$out/inputs.txt" ]; then
  printf 'Cold Mathlib output already exists at %s.\n' "$out" >&2
  exit 1
fi
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/mathlib-cold.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
if [ -n "$modules" ]; then
  python3 - "$modules" "$work/targets.txt" <<'TARGETS'
from pathlib import Path
import sys

source, out = map(Path, sys.argv[1:])
targets = [line.strip() for line in source.read_text().splitlines() if line.strip()]
if not targets or any(len(target.split()) != 1 for target in targets):
    raise SystemExit(f"{source}: expected one workspace target per line")
if len(set(targets)) != len(targets):
    raise SystemExit(f"{source}: duplicate workspace targets")
out.write_text("\n".join(targets) + "\n")
TARGETS
elif [ "$mathlib" = none ]; then
  printf 'A workspace without Mathlib needs its MODULES.\n' >&2
  exit 1
else
  printf 'Mathlib\n' > "$work/targets.txt"
fi
cp "$work/targets.txt" "$out/targets.txt"
case "$workspace" in
  '') reference=mathlib ;;
  projects/CompPoly) reference=comppoly ;;
  projects/CompStark) reference=compstark ;;
  aeneas-lib/backends/lean) reference=aeneas ;;
  projects/Clean) reference=clean ;;
  projects/Duper) reference=duper ;;
  projects/veil) reference=veil ;;
  projects/Strata) reference=strata ;;
  projects/Physlib) reference=physlib ;;
  projects/grh/grh) reference=grh ;;
  projects/formal-mathfin) reference=mathfin ;;
  projects/kernel-aeneas/kernel/verification/aeneas/lean) reference=kernel-aeneas ;;
  *) printf 'Unknown cold build workspace %s.\n' "$workspace" >&2; exit 1 ;;
esac

# Fetch tracked source files at each pinned commit through Git's local transport.
export GIT_ALLOW_PROTOCOL=file
if [ -z "$workspace" ]; then
  source_repo=$shared/ml-check
  project_root=$work/Mathlib
  project=$project_root
  revision=$mathlib
  packages=$shared/projects/CompPoly/.lake/packages
else
  source=$shared/$workspace
  source_repo=$(git -C "$source" rev-parse --show-toplevel)
  project_root=$work/project
  project=$(realpath -m "$project_root/$(realpath --relative-to="$source_repo" "$source")")
  revision=$(git -C "$source_repo" rev-parse HEAD)
  packages=$source/.lake/packages
fi
printf 'Leap %s\nMathlib %s\nGeneration %s\nToolchain %s\nWorkspace %s\nProject %s\nOleans %s\n' \
  "$(git rev-parse HEAD)" "$mathlib" "$REMOTE_SHARED_GENERATION" "$key" "$reference" "$revision" "${olean:-none}" |
  tee "$out/inputs.txt"
git init -q "$project_root"
git -C "$project_root" fetch -q --depth=1 "$source_repo" "$revision"
git -C "$project_root" checkout -q --detach FETCH_HEAD
git -C "$project_root" remote add origin "$(git -C "$source_repo" remote get-url origin)"
test "$(cat "$project/lean-toolchain")" = "$LEAN_TOOLCHAIN"
test ! -e "$project/.lake"
python3 - "$project" "$packages" "$olean" <<'PACKAGES'
import json
from pathlib import Path
import subprocess
import sys

project, pinned = map(Path, sys.argv[1:3])
olean = sys.argv[3] == "olean"

def git(checkout, *args):
    subprocess.run(["git", "-C", checkout, *args], check=True)

manifest = json.loads((project / "lake-manifest.json").read_text())
packages = project / manifest["packagesDir"]
packages.mkdir(parents=True)
for package in manifest["packages"]:
    if package["type"] == "path":
        continue
    name = package["name"]
    # Lake renders escaped names in the manifest and uses the unescaped name for the directory.
    if name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    revision = package["rev"]
    source = (pinned / name).resolve()
    actual = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise SystemExit(f"{source}: expected pinned revision {revision}, found {actual}")
    checkout = packages / name
    git(packages, "init", "-q", checkout)
    git(checkout, "fetch", "-q", "--depth=1", source, revision)
    git(checkout, "checkout", "-q", "--detach", "FETCH_HEAD")
    git(checkout, "remote", "add", "origin", package["url"])
    # Stock's build of the package, hard-linked (the shared data's roots are hidden from the build): nothing writes to it.
    if olean and (source / ".lake/build").is_dir():
        (checkout / ".lake").mkdir()
        subprocess.run(["cp", "-RlL", source / ".lake/build", checkout / ".lake/build"], check=True)
PACKAGES
# Stock's build of the root package.
if [ -n "$olean" ]; then
  root_build=$shared/$workspace/.lake/build
  [ -n "$workspace" ] || root_build=$source_repo/.lake/build
  test -d "$root_build"
  mkdir -p "$project/.lake"
  cp -RlL "$root_build" "$project/.lake/build"
fi
# The packages' downloaded native inputs (native-inputs.txt), which the build cannot fetch.
while read -r input_workspace input_package input_path; do
  case "$input_workspace" in ''|'#'*) continue ;; esac
  [ "$input_workspace" = "$workspace" ] || continue
  input_target=$project/.lake/packages/$input_package/$input_path
  mkdir -p "$(dirname "$input_target")"
  cp -a "$packages/$input_package/$input_path" "$input_target"
done < "$repo/bench/file-build/mathlib-cold/native-inputs.txt"
# The sources whose coverage the build's audit checks: Mathlib's, or a workspace without Mathlib's root package's.
if [ "$mathlib" = none ]; then
  if [ -e "$project/.lake/packages/mathlib" ]; then
    printf 'Workspace %s has Mathlib: give its PIN.\n' "$workspace" >&2
    exit 1
  fi
  sources=$project
  scope_sources=package
else
  sources=$project
  if [ -n "$workspace" ]; then
    sources=$project/.lake/packages/mathlib
  fi
  if [ "$(git -C "$sources" rev-parse HEAD)" != "$mathlib" ]; then
    printf 'Expected Mathlib revision %s in %s.\n' "$mathlib" "$sources" >&2
    exit 1
  fi
  scope_sources=mathlib
fi
printf '%s\n' "$project" > "$out/workspace.txt"

mkdir -p "$work/cache/toolchains" "$work/empty" "$work/tmp" "$work/bin" "$work/elan/toolchains/$toolchain"
ln -s "$base" "$work/cache/toolchains/$toolchain"
# leap, and the launcher it writes executables from (`launch::write_executable`: `leap-launch` beside it).
cp --reflink=auto "$repo/elab/target/release/leap-elab" "$repo/elab/target/release/leap-launch" "$work/bin/"
ln -s leap-elab "$work/bin/leap"
# The toolchain's native library ships with leap, as stock's libleanshared ships with its toolchain: built for this
# binary from the toolchain set before the build, next to the binary, where the build loads it.
LEAP_TOOLCHAIN=$base "$repo/elab/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
cache=$(readlink -m "$HOME/.cache/leap")
mkdir -p "$cache"
stock_elan=${ELAN_HOME:-$HOME/.elan}
printf 'Starting leap build on %s with an empty cache and stock roots hidden\n' "$(hostname)"

sandbox=("$repo/bench/file-build/mathlib-cold/sandboxed.sh" "$work" "$cache" "$stock_elan" "$shared")
status=0
mapfile -t targets < "$work/targets.txt"
/usr/bin/time -f 'wall=%e user=%U sys=%S maxrss_kib=%M' -o "$out/time.txt" \
  "${sandbox[@]}" "$project" build "${targets[@]}" > "$out/build.out" 2>&1 || status=$?
printf '%s\n' "$status" > "$out/build.exit"
tail -n 15 "$out/build.out"
state=$project/.lake/leap
# The build's log, plan and parts' status rows and messages, kept before the executable checks, whose `leap exe` runs
# write their own plan and builds (a later build over the cached dependency set removes the dependencies part's).
for name in build.log plan.json; do
  if [ -f "$state/$name" ]; then cp "$state/$name" "$out/"; fi
done
# Under LEAP_PROFILE_BUILD (the nightly's), the build's per-command heartbeats (bench/heartbeats/leap-rows.py), from its
# logs and its lanes' before anything else runs in the workspace.
[ -z "${LEAP_PROFILE_BUILD:-}" ] || python3 -B "$repo/bench/heartbeats/leap-rows.py" "$state" > "$out/heartbeats.tsv" ||
  printf 'The build'"'"'s heartbeat rows could not be read.\n' >&2
for part in dependencies build; do
  if [ -f "$state/$part/status.jsonl" ]; then
    kept=$out/.lake/leap/$part
    mkdir -p "$kept"
    cp "$state/$part/status.jsonl" "$kept/"
    find "$state/$part" -maxdepth 1 -type f -name '*.messages' -exec cp -t "$kept" {} +
  fi
done
# The workspace's executable checks (bench/gate/exe-checks/REFERENCE.tsv: an executable, an input file under
# bench/gate/exe-checks/REFERENCE/, and stock's output for it), after a build that succeeded: `leap exe` in the same
# sandbox, from the inputs' directory, each output against stock's in OUT/exe-checks.jsonl.
checks=$repo/bench/gate/exe-checks/$reference.tsv
if [ "$status" = 0 ] && [ -f "$checks" ]; then
  : > "$out/exe-checks.jsonl"
  while IFS=$'\t' read -r exe input expected; do
    actual=$("${sandbox[@]}" "$repo/bench/gate/exe-checks/$reference" -d "$project" exe "$exe" "$input" 2>&1 | tail -n 1) || true
    jq -nc --arg exe "$exe" --arg input "$input" --arg expected "$expected" --arg actual "$actual" \
      '{exe: $exe, input: $input, expected: $expected, actual: $actual, same: ($expected == $actual)}' >> "$out/exe-checks.jsonl"
  done < "$checks"
fi
if [ -s "$state/set/modules.txt" ]; then
  retained=$out/.lake
  mkdir -p "$retained"
  test ! -e "$retained/set"
  mv -T "$state/set" "$retained/set"
  printf '%s\n' "$retained/set" > "$out/artifact-set.txt"
fi
if [ -d "$out/.lake/leap" ]; then
  python3 - "$sources" "$out" "$base/modules.txt" "${modules:+closure}" "$scope_sources" "$olean" <<'PY'
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys

project, out, base_manifest = map(Path, sys.argv[1:4])
scope = sys.argv[4] or "all"
# The sources: Mathlib's (`Mathlib.lean` and `Mathlib/`), or a root package's (its files outside `.lake`).
kind = sys.argv[5]
olean = sys.argv[6] == "olean"
plan = json.loads((out / "plan.json").read_text())
graph = {row["name"]: row for row in plan["modules"]}
base = {line.split()[0] for line in base_manifest.read_text().splitlines() if line.strip()}
requested = set((out / "targets.txt").read_text().splitlines())
resolved = {row["target"] for row in plan["targets"]}

def counted(file):
    if kind == "mathlib":
        return file == project / "Mathlib.lean" or file.is_relative_to(project / "Mathlib")
    return file.is_relative_to(project) and not file.is_relative_to(project / ".lake")

def sources(names):
    files = (Path(graph[name]["file"]) for name in names)
    return {str(file.relative_to(project)) for file in files if counted(file)}

closure = set()
missing = set()
todo = [name for target in plan["targets"] for name in target["modules"]]
while todo:
    name = todo.pop()
    if name in closure:
        continue
    if name not in graph:
        missing.add(name)
        continue
    closure.add(name)
    todo.extend(
        imp["module"] for imp in graph[name]["imports"]
        if imp["module"] not in base or imp["module"] in graph
    )

pathspecs = ["Mathlib.lean", "Mathlib"] if kind == "mathlib" else ["*.lean"]
tracked = subprocess.check_output(["git", "-C", project, "ls-files", "-z", "--", *pathspecs]).decode().split("\0")
tracked_files = {name for name in tracked if name.endswith(".lean")}
planned_files = sources(graph)
expected_files = sources(closure) if scope == "closure" else tracked_files
rows = {}
message_files = {}
duplicate_rows = 0
for part in ("dependencies", "build"):
    directory = out / ".lake/leap" / part
    status = directory / "status.jsonl"
    if not status.is_file():
        continue
    part_rows = [json.loads(line) for line in status.read_text().splitlines()]
    by_module = {row["module"]: row for row in part_rows}
    duplicate_rows += len(part_rows) - len(by_module)
    # A module the dependencies' build made and the workspace's build then took from the user cache (when a dependency
    # failed, that build is over the base set) was built by this run: its row is the dependencies' build's.
    by_module = {name: row for name, row in by_module.items()
                 if not (row.get("cached") and rows.get(name, {}).get("status") == "built" and not rows[name].get("cached"))}
    rows.update(by_module)
    message_files.update({name: directory / f"{name}.messages" for name in by_module})
with (out / "status.jsonl").open("w") as status:
    for row in rows.values():
        print(json.dumps(row), file=status)
planned = set(graph)
coverage = dict(
    scope=scope,
    targets=len(requested),
    tracked_sources=len(tracked_files),
    expected_sources=len(expected_files),
    planned_sources=len(expected_files & planned_files),
    missing_sources=sorted(expected_files - planned_files),
    untracked_sources=sorted(planned_files - tracked_files),
    missing_targets=sorted(requested - resolved),
    extra_targets=sorted(resolved - requested),
    duplicate_targets=len(plan["targets"]) - len(resolved),
    empty_targets=sorted(target["target"] for target in plan["targets"] if not target["modules"]),
    missing_imports=sorted(missing),
    extra_plan_modules=sorted(planned - closure),
    planned=len(planned),
    duplicate_plan_rows=len(plan["modules"]) - len(planned),
    recorded=len(rows),
    missing_rows=sorted(planned - rows.keys()),
    extra_rows=sorted(rows.keys() - planned),
    duplicate_rows=duplicate_rows,
)
counts = Counter(row["status"] for row in rows.values())
cached = sum(bool(row.get("cached")) for row in rows.values())
# With stock's builds (OLEAN), the conversions and the modules built over them are the run's: only a stock reference's
# stand-in counts.
stand_ins = sum(bool(row.get("standIn") or (row.get("onStandIns") and not olean)) for row in rows.values())
converted = sum(bool(row.get("olean")) for row in rows.values())
roots = Counter()

def root(module):
    seen = set()
    while module in rows and rows[module]["status"] == "blocked":
        if module in seen:
            raise ValueError(f"blocked cycle at {module}")
        seen.add(module)
        module = rows[module]["by"]
    return module

for module, row in rows.items():
    if row["status"] == "blocked":
        roots[root(module)] += 1
names = {m for m, row in rows.items() if row["status"] == "failed"} | roots.keys()
report = []
for module in sorted(names, key=lambda m: (-roots[m], m)):
    row = rows.get(module, {})
    report.append(dict(module=module, blocks=roots[module], stage=row.get("stage"),
                       line=row.get("line"), reason=row.get("reason")))
    messages = message_files.get(module)
    if messages is not None and messages.is_file():
        (out / "failures").mkdir(exist_ok=True)
        shutil.copyfile(messages, out / "failures" / messages.name)
summary = dict(coverage=coverage, counts=counts, cached=cached, standIns=stand_ins, converted=converted, roots=report)
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(dict(counts), "cached", cached, "converted", converted)
print(f"plan covers {coverage['planned_sources']}/{coverage['expected_sources']} expected {kind} sources,"
      f" {coverage['recorded']}/{coverage['planned']} unique status rows")
for row in report:
    print(row["blocks"], row["module"], row["stage"], (row["reason"] or "").splitlines()[:2])
errors = (
    "missing_sources", "untracked_sources", "missing_targets", "extra_targets", "duplicate_targets", "empty_targets",
    "missing_imports", "extra_plan_modules", "duplicate_plan_rows", "missing_rows", "extra_rows", "duplicate_rows",
)
if any(coverage[key] for key in errors):
    raise SystemExit("Targets, sources, plan and build status cover different modules")
if cached or stand_ins:
    raise SystemExit(f"Cold Mathlib used {cached} cached modules and {stand_ins} stand-ins")
PY
else
  for log in "$work/cache/resolver/"*.tmp/build.log; do
    if [ -f "$log" ]; then cp "$log" "$out/resolver.log"; fi
  done
  for file in "$work/tmp/"leap-run-*/build/Leap.RunMain.run*; do
    if [ -f "$file" ]; then cp "$file" "$out/"; fi
  done
  if [ "$status" -eq 0 ]; then
    printf 'Cold Mathlib produced no build status.\n' >&2
    exit 1
  fi
fi
exit "$status"
