#!/usr/bin/env bash
# `leap build`'s plan cache (`build::plan_cache`) on a copy of the smoke workspace (root/ and dep/) with a globbed library
# `Extra` and a Git dependency `gdep` added, in an isolated HOME over the checkout's own toolchain set (as smoke.sh): the
# plan is resolved again after each change of what it was made from (a lakefile, the manifest, a globbed directory's
# listing, a module's header, a Git dependency's working tree, a variable Lake reads, the targets, the list of kept
# dependencies), and not after an edit below a module's header, a build that cloned a dependency or one with nothing
# changed. A plan resolved again writes its entry anew, so a miss shows as a changed entry and a hit as the same one.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export HOME=$work/home
mkdir -p "$HOME/.cache/leap/toolchains"
ln -s "$scratch/deps/leap/$name" "$HOME/.cache/leap/toolchains/$LEAN_ELAN"
cp -r "$here/root" "$here/dep" "$work/"
cd "$work/root"
mkdir Extra
echo "def a := 1" > Extra/A.lean
printf '\nlean_lib Extra where\n  globs := #[.submodules `Extra]\n' >> lakefile.lean
mkdir "$work/gdep"
printf 'import Lake\nopen Lake DSL\n\npackage gdep\n\nlean_lib Gdep\n' > "$work/gdep/lakefile.lean"
echo "def g := 1" > "$work/gdep/Gdep.lean"
echo "gdep" > "$work/gdep/README"
git -C "$work/gdep" init -q -b main && git -C "$work/gdep" add -A && git -C "$work/gdep" -c user.name=t -c user.email=t@t commit -qm gdep
printf '\nrequire gdep from git "%s" @ "main"\n' "$work/gdep" >> lakefile.lean
unset LEAN_PATH LEAP_LEAN_PATH LEAP_BUILD_CACHE
# The entries, each by its observations' file and inode.
entries() { find .lake/leap/plans -name observed.json -printf '%h %i\n' 2>/dev/null | sort; }
fails=0
run() { (exec -a leap "$leap" build "$@") > "$work/build.log" 2>&1 || { echo "plan-cache: leap build $* failed" >&2; cat "$work/build.log" >&2; exit 1; }; }
# expect miss|hit WHAT [VAR=VALUE…] [-- TARGET…]: one build of Extra (or the targets), with the variables set.
expect() {
  local want=$1 what=$2; shift 2
  local vars=() targets=(Extra)
  while [ $# -gt 0 ] && [ "$1" != -- ]; do vars+=("$1"); shift; done
  [ "${1:-}" = -- ] && { shift; targets=("$@"); }
  local before; before=$(entries)
  (if [ ${#vars[@]} -gt 0 ]; then export "${vars[@]}"; fi; run "${targets[@]}")
  local got=hit; [ "$(entries)" = "$before" ] || got=miss
  if [ "$got" = "$want" ]; then echo "plan-cache: $what: $got"; else echo "plan-cache: $what: $got, expected $want" >&2; fails=$((fails + 1)); fi
}
# The first build clones gdep, which changes the workspace: it resolves once more and keeps the plan of that run, which
# only queries the clone.
expect miss "first build"
[ -d .lake/packages/gdep/.git ] || { echo "plan-cache: the first build cloned no gdep" >&2; exit 1; }
python3 - .lake/leap/plans/*/observed.json <<'PY'
import json, sys
[entry] = sys.argv[1:]
o = json.load(open(entry))
started = [" ".join([s["cmd"]] + s["args"]) for s in o["spawned"]]
print("plan-cache: the resolver read the variables", " ".join(o["env"]), "and started", started)
assert started and all(s.startswith(("git rev-parse ", "git remote get-url ", "git diff --exit-code ")) for s in started), "the kept plan is of a run that changed the workspace"
PY
expect hit "after a build that cloned a dependency"
expect hit "nothing changed"
echo "-- edited" >> lakefile.lean
expect miss "root lakefile"
echo "-- edited" >> ../dep/lakefile.lean
expect miss "dependency lakefile"
expect hit "nothing changed after a miss"
echo "changed" >> .lake/packages/gdep/README
expect miss "a Git dependency's working tree"
[ -f lake-manifest.json ] || { echo "plan-cache: the resolver wrote no manifest" >&2; exit 1; }
echo >> lake-manifest.json
expect miss "manifest"
echo "def b := 2" > Extra/B.lean
expect miss "a file added to a globbed directory"
grep -q '"Extra.B"' .lake/leap/plan.json || { echo "plan-cache: the plan after the miss lacks Extra.B" >&2; fails=$((fails + 1)); }
echo "def a2 := 2" >> Extra/A.lean
expect hit "an edit below a module's header"
{ echo "import Extra.B"; cat Extra/A.lean; } > "$work/A.lean" && mv "$work/A.lean" Extra/A.lean
expect miss "a module's header"
for var in LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=0 LEAN_CC=/bin/false LEAN_AR=/bin/false; do
  expect miss "variable ${var%%=*}" "$var"
done
expect miss "variables unset again"
expect miss "the targets" -- Extra Root
# Root imports Dep, which the workspace's plans keep from here on (dependencies.txt): Extra's plan takes it in, once.
grep -qx Dep .lake/leap/dependencies.txt || { echo "plan-cache: Dep is not among the kept dependencies" >&2; fails=$((fails + 1)); }
expect miss "the kept dependencies" -- Extra
grep -q '"Dep"' .lake/leap/plan.json || { echo "plan-cache: the plan of Extra lacks the kept Dep" >&2; fails=$((fails + 1)); }
expect hit "the earlier targets' entry" -- Extra Root
expect hit "these targets' entry" -- Extra
# A TOML root with two pinned siblings. Only the reached packages are checked
# out. A plan cached after the checkouts must describe the materialized tree.
mkdir "$work/pinned"
cp lean-toolchain "$work/pinned/"
cd "$work/pinned"
printf 'name = "pinned"\n[[lean_lib]]\nname = "Pinned"\n' >lakefile.toml
for pkg in left right; do
  dir="$work/$pkg"
  git init -q -b main "$dir"
  printf 'name = "%s"\n[[lean_lib]]\nname = "%s"\n' "$pkg" "$pkg" > "$dir/lakefile.toml"
  echo "def ${pkg}Value := 1" > "$dir/$pkg.lean"
  git -C "$dir" add .
  git -C "$dir" -c user.name=t -c user.email=t@t commit -qm "$pkg"
  printf '[[require]]\nname = "%s"\ngit = "%s"\nrev = "main"\n' "$pkg" "$dir" >>lakefile.toml
done
printf 'import left\nimport right\nexample : leftValue = rightValue := rfl\n' > Pinned.lean
lake update
rm -rf .lake
python3 - <<'PY'
import json
path = "lake-manifest.json"
manifest = json.load(open(path))
manifest["packages"].append(dict(manifest["packages"][0], name="unused", url="/missing"))
with open(path, "w") as out:
    json.dump(manifest, out)
PY
for format in toml lean; do
  if [ "$format" = lean ]; then
    rm -rf .lake
    printf 'import Lake\nopen Lake DSL\npackage pinned\nlean_lib Pinned\n' >lakefile.lean
    for pkg in left right; do
      printf 'require %s from git "%s" @ "main"\n' "$pkg" "$work/$pkg" >>lakefile.lean
    done
  fi
  python3 "$here/checkout-lock.py" "$leap"
  expect miss "pinned siblings ($format)" -- --offline Pinned
  for pkg in left right; do
    test "$(git -C ".lake/packages/$pkg" rev-parse HEAD)" = "$(git -C "$work/$pkg" rev-parse HEAD)"
  done
  test ! -e .lake/packages/unused
  expect hit "after pinned checkouts ($format)" -- --offline Pinned
done
[ "$fails" = 0 ] || { echo "plan-cache: $fails failed" >&2; exit 1; }
echo "plan-cache: pass"
