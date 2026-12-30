#!/usr/bin/env bash
# `leap build`'s plan cache (`build::plan_cache`) on a copy of the smoke workspace (root/ and dep/) with a globbed library
# `Extra` and a Git dependency `gdep` added, in an isolated HOME over the checkout's own toolchain set (as smoke.sh): the
# plan is resolved again after each change of what it was made from (a lakefile, the manifest, a globbed directory's
# listing, a module's header, a Git dependency's revision, a variable Lake reads, the targets, the list of kept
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
export XDG_CONFIG_HOME=$HOME/.config
unset GIT_CONFIG_SYSTEM GIT_CONFIG_GLOBAL GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_CONFIG_NOSYSTEM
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
assert not started, started
for file in ("HEAD", "config"):
    path = next(p for p in o["read"] if p.endswith("/gdep/.git/" + file))
    snap = json.load(open(entry.replace("observed.json", "snapshot.json")))
    assert snap["stamps"][o["read"].index(path)] is not None, path
PY
expect hit "after a build that cloned a dependency"
expect hit "nothing changed"
echo "-- edited" >> lakefile.lean
expect miss "root lakefile"
echo "-- edited" >> ../dep/lakefile.lean
expect miss "dependency lakefile"
expect hit "nothing changed after a miss"
# A change in the checkout affects Lake's diagnostic on every invocation, even
# for a target that does not import the package. The diff is not a plan input.
checkout=$PWD/.lake/packages/gdep
check_warning() {
  local want=$1 ctx
  ctx=$(grep -FxA1 "warning: gdep: repository has local changes:" "$work/build.log" || true)
  if [ "$(grep -cF 'repository has local changes:' "$work/build.log" || true)" != "$want" ] ||
     { [ "$want" = 1 ] && ! grep -Fxq "  $checkout" <<< "$ctx"; }; then
    cat "$work/build.log" >&2
    exit 1
  fi
}
echo untracked > "$checkout/new"
expect hit "an untracked file"
check_warning 0
echo changed >> "$checkout/README"
expect hit "a tracked file"
check_warning 1
run -q Extra
check_warning 1
run --log-level error Extra
check_warning 0
git -C "$checkout" add README
expect hit "a staged change"
check_warning 1
run --wfail Extra
check_warning 1
run -q --reconfigure Extra
check_warning 1
run --reconfigure Extra
check_warning 1
GIT_TRACE2_EVENT="$work/git.json" run Extra
check_warning 1
python3 - "$work/git.json" <<'PY'
import json, sys
queries = [r["argv"][1:] for r in map(json.loads, open(sys.argv[1])) if r["event"] == "start"]
assert queries == [["diff", "--exit-code", "HEAD"]], queries
PY
git -C "$checkout" restore --staged --worktree README
expect hit "a restored checkout"
check_warning 0
# The index as a checkout leaves it, no newer than HEAD, is refreshed, once.
touch -r "$checkout/.git/HEAD" "$checkout/.git/index"
for want in "status diff" diff; do
  rm -f "$work/git.json"
  GIT_TRACE2_EVENT="$work/git.json" run Extra
  check_warning 0
  python3 - "$work/git.json" $want <<'PY'
import json, sys
queries = [r["argv"][1] for r in map(json.loads, open(sys.argv[1])) if r["event"] == "start"]
assert queries == sys.argv[2:], queries
PY
done
git -C "$checkout" remote set-url origin "$work/wrong"
expect miss "a changed remote"
[ "$(git -C "$checkout" remote get-url origin)" = "$work/gdep" ]
rev=$(git -C "$checkout" rev-parse HEAD)
git -C "$checkout" -c user.name=t -c user.email=t@t commit -qm local --allow-empty
expect miss "a changed revision"
[ "$(git -C "$checkout" rev-parse HEAD)" = "$rev" ]
[ -f lake-manifest.json ] || { echo "plan-cache: the resolver wrote no manifest" >&2; exit 1; }
# A rule that rewrites a dependency's URL changes git's answer, not the checkout: the plan stays. Only the diff is asked
# for, besides the refresh of an index that is no newer than HEAD.
only_diff() {
  python3 - "$work/git.json" "$1" <<'PY'
import json, sys
queries = [r["argv"][1:] for r in map(json.loads, open(sys.argv[1])) if r["event"] == "start"]
assert [q for q in queries if q[0] != "status"] == [["diff", "--exit-code", "HEAD"]], (sys.argv[2], queries)
PY
}
printf '[url "%s/./"]\n\tinsteadOf = %s/\n' "$work" "$work" > "$work/rewrite"
[ "$(GIT_CONFIG_GLOBAL="$work/rewrite" git -C "$checkout" remote get-url origin)" = "$work/./gdep" ]
expect hit "a rule that rewrites URLs" GIT_CONFIG_GLOBAL="$work/rewrite"
echo >> lake-manifest.json
expect miss "manifest, with the rule" GIT_CONFIG_GLOBAL="$work/rewrite"
rm -f "$work/git.json"
expect hit "nothing changed, with the rule" GIT_CONFIG_GLOBAL="$work/rewrite" GIT_TRACE2_EVENT="$work/git.json"
only_diff "with the rule"
expect hit "without the rule again"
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
  # Fetching a missing sibling still reports local changes in the existing one.
  echo '-- local edit' >> .lake/packages/left/left.lean
  rm -rf .lake/packages/right
  run --offline Pinned
  test "$(grep -cFx 'warning: left: repository has local changes:' "$work/build.log")" = 1 || { cat "$work/build.log" >&2; exit 1; }
done
# A TOML workspace with a package below the repository root. Lake checks
# the whole checkout, including tracked files outside the package.
mkdir -p "$work/sub/lean" "$work/toml"
cd "$work/sub"
printf 'name = "gdep"\n[[lean_lib]]\nname = "Gdep"\n' > lean/lakefile.toml
echo 'def g : Nat := 7' > lean/Gdep.lean
echo original > README
git init -q
git add .
git -c user.name=t -c user.email=t@t commit -qm sub
rev=$(git rev-parse HEAD)
cd "$work/toml"
echo "$LEAN_TOOLCHAIN" > lean-toolchain
cat >lakefile.toml <<EOF_TOML
name = "test"
defaultTargets = ["Root"]
[[require]]
name = "gdep"
git = "$work/sub"
rev = "$rev"
subDir = "lean"
[[lean_lib]]
name = "Root"
EOF_TOML
printf 'import Gdep\nexample : g = 7 := rfl\n' > Root.lean
lake update
checkout=$PWD/.lake/packages/gdep
echo changed >> "$checkout/README"
run
check_warning 1
run
check_warning 1
grep -q 'Using cached workspace plan' "$work/build.log"
rm -f "$work/git.json"
printf '\n' >> lake-manifest.json
(export GIT_CONFIG_GLOBAL="$work/rewrite" GIT_TRACE2_EVENT="$work/git.json"; run)
check_warning 1
only_diff "a TOML root resolved with the rule"
# The file command can use either a workspace plan or an exact file plan.
for args in 'lean Root.lean' 'lean --reconfigure Root.lean' 'lean Root.lean'; do
  (exec -a leap "$leap" $args) > "$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
  check_warning 1
done
# A failed diff must take Lake's materialization path, even with warnings hidden.
# Leave HEAD and config intact so the cached plan can still see them.
mv "$checkout/.git/objects" "$work/objects"
for args in '' '--log-level error'; do
  if (exec -a leap "$leap" build $args) > "$work/build.log" 2>&1; then
    echo "plan-cache: accepted a broken Git checkout" >&2
    exit 1
  fi
  check_warning 0
  grep -Fq "external command 'git' exited with code" "$work/build.log" || { cat "$work/build.log" >&2; exit 1; }
done
mv "$work/objects" "$checkout/.git/objects"
mkdir "$work/no-git"
# A missing Git must give the same error as a full workspace resolution.
for mode in cached full; do
  args=()
  if [ "$mode" = full ]; then args+=(--reconfigure); fi
  if (export PATH="$work/no-git"; exec -a leap "$leap" build "${args[@]}") > "$work/build.log" 2>&1; then
    echo "plan-cache: $mode accepted a missing Git executable" >&2
    exit 1
  fi
  check_warning 0
  grep -q "^error: .*'git'" "$work/build.log" || { cat "$work/build.log" >&2; exit 1; }
  sed -n '/^error: /,$p' "$work/build.log" > "$work/$mode.error"
done
diff -u "$work/full.error" "$work/cached.error"
git -C "$checkout" restore README
run
check_warning 0
echo 'def g : Nat := 8' > "$checkout/lean/Gdep.lean"
if (exec -a leap "$leap" build) > "$work/build.log" 2>&1; then
  echo "plan-cache: accepted a proof against a stale dependency" >&2
  exit 1
fi
grep -q 'Root.lean:.*Type mismatch' "$work/build.log"
check_warning 1
git -C "$checkout" restore lean/Gdep.lean
run
check_warning 0
# A `lakefile.lean` workspace with a local path dependency and a default custom target,
# built without a prior `lake-manifest.json`: cold build creates the manifest, runs the
# custom target inline once, and caches the plan immediately; no-op hits the plan cache
# and still runs the custom target; editing the manifest invalidates the plan.
mkdir -p "$work/custom/util"
cp "$work/toml/lean-toolchain" "$work/custom/"
cat >"$work/custom/util/lakefile.lean" <<'EOF_UTIL'
import Lake
open Lake DSL

package util

@[default_target]
lean_lib Util where
  roots := #[`Util]
EOF_UTIL
echo 'def Util.val : Nat := 7' >"$work/custom/util/Util.lean"
cat >"$work/custom/lakefile.lean" <<'EOF_APP'
import Lake
open Lake DSL

package app

require util from "util"

@[default_target]
target stamp pkg : System.FilePath := Job.async do
  let out := pkg.buildDir / "stamp.txt"
  IO.FS.createDirAll pkg.buildDir
  let leanVer ← IO.Process.output { cmd := "lean", args := #["--version"] }
  let noCache := (← IO.getEnv "LAKE_NO_CACHE").getD "<unset>"
  let prev ← if ← out.pathExists then IO.FS.readFile out else pure ""
  IO.FS.writeFile out (prev ++ s!"run {Lean.versionString} | {leanVer.stdout.trimAscii.toString} | noCache={noCache}\n")
  return out

@[default_target]
lean_lib App where
  roots := #[`App]
EOF_APP
printf 'import Util\ntheorem app_ok : Util.val = 7 := rfl\n' >"$work/custom/App.lean"
cd "$work/custom"
expect miss "cold lakefile.lean custom target (no manifest)" --
test -f lake-manifest.json || { echo "plan-cache: cold custom build wrote no lake-manifest.json" >&2; exit 1; }
test "$(wc -l < .lake/build/stamp.txt)" = 1 || { cat .lake/build/stamp.txt >&2; echo "plan-cache: cold build must run inline custom target once" >&2; exit 1; }
expect hit "noop lakefile.lean custom target after manifest creation" --
test "$(wc -l < .lake/build/stamp.txt)" = 2 || { cat .lake/build/stamp.txt >&2; echo "plan-cache: noop build must run custom target" >&2; exit 1; }
line1=$(sed -n '1p' .lake/build/stamp.txt)
line2=$(sed -n '2p' .lake/build/stamp.txt)
[ "$line1" = "$line2" ] || { printf 'plan-cache: inline vs standalone custom target env differed:\n  1: %s\n  2: %s\n' "$line1" "$line2" >&2; exit 1; }
want_ver=$( (exec -a lean "$leap" --version) )
case "$line1" in
  *" | $want_ver | noCache=<unset>") ;;
  *) echo "plan-cache: unexpected custom target stamp: $line1 (want lean --version '$want_ver')" >&2; exit 1 ;;
esac
printf '\n' >> lake-manifest.json
expect miss "edited lake-manifest.json invalidates cached plan" --
test "$(wc -l < .lake/build/stamp.txt)" = 3 || { cat .lake/build/stamp.txt >&2; echo "plan-cache: rebuild after manifest edit must run inline custom target once" >&2; exit 1; }
[ "$fails" = 0 ] || { echo "plan-cache: $fails failed" >&2; exit 1; }
echo "plan-cache: pass"
