#!/usr/bin/env bash
# Run the same IO.Process calls under stock Lean and leap's lean shim.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export HOME=$work
mkdir dir
touch unexecutable
cat > dir/script <<'SCRIPT'
printf '%s\n' "$X" "${Y-unset}" "$1" "${HOME-unset}"
printf 'err\n' >&2
exit 17
SCRIPT
chmod +x dir/script
cp "$here/Process.lean" .
echo "$LEAN_TOOLCHAIN" > lean-toolchain
ln -s "$repo/leap/target/release/leap-elab" lean
lean --run Process.lean > stock || { cat stock; exit 1; }
./lean --run Process.lean > actual || { cat actual; exit 1; }
diff -u stock actual

# A file beside another version's `lean-toolchain`, as a dependency can have one: the version is that of the directory `lean` runs in, and before it
# the one that `ELAN_TOOLCHAIN` names, which a build's jobs have.
mkdir other
echo "$LEAN_TOOLCHAIN-rc1" > other/lean-toolchain
printf 'def main : IO Unit := IO.println Lean.versionString\n#eval Lean.versionString\n' > other/Version.lean
# versions LEAN: what LEAN says of its version, in each way to ask, here and there.
versions() {
  "$1" --run other/Version.lean
  "$1" other/Version.lean | grep -o '"[0-9.]*"'
  "$1" --deps other/Version.lean > deps && echo "an import"
  cd other
  export ELAN_TOOLCHAIN=$LEAN_TOOLCHAIN
  "$1" --run Version.lean
  "$1" --version | grep -o 'version [0-9.]*[0-9]'
}
(set -e; versions lean) > stock || { cat stock; exit 1; }
(set -e; versions "$work/lean") > actual || { cat actual; exit 1; }
diff -u stock actual
# A job of a build, in the project and in the dependency.
mkdir -p job/dep
echo "$LEAN_TOOLCHAIN" > job/lean-toolchain
cp other/lean-toolchain other/Version.lean job/dep/
cat > job/lakefile.lean <<'LEAN'
import Lake
open Lake DSL

package job

target versions pkg : Unit := do
  for cwd in [pkg.dir, pkg.dir / "dep"] do
    let out ← IO.Process.output { cmd := "lean", args := #["--run", (pkg.dir / "dep" / "Version.lean").toString], cwd := cwd }
    logInfo s!"{out.exitCode}: {out.stdout}{out.stderr}"
  return .nil
LEAN
ln -s "$repo/leap/target/release/leap-elab" lake
(cd job && lake build versions | grep "info: [0-9]") > stock || { cat stock; exit 1; }
rm -rf job/.lake
(cd job && PATH=$work:$PATH lake build versions | grep "info: [0-9]") > actual || { cat actual; exit 1; }
diff -u stock actual

# What a built executable finds in ELAN_TOOLCHAIN: run by itself its caller's, run by `lake exe` the version that runs it.
mkdir exe
echo "$LEAN_TOOLCHAIN" > exe/lean-toolchain
printf 'name = "exe"\n[[lean_exe]]\nname = "show"\nroot = "Show"\n' > exe/lakefile.toml
printf 'def main : IO Unit := do IO.println s!"{← IO.getEnv "ELAN_TOOLCHAIN"}"\n' > exe/Show.lean
ln -s "$repo/leap/target/release/leap-launch" leap-launch
shown() {
  cd exe
  lake exe show 2> log || { cat log; exit 1; }
  .lake/build/bin/show
  ELAN_TOOLCHAIN=another .lake/build/bin/show
}
(set -e; shown) > stock || { cat stock; exit 1; }
rm -rf exe/.lake
(set -e; PATH=$work:$PATH; shown) > actual || { cat actual; exit 1; }
diff -u stock actual

# A `lakefile.lean` that reads its Lean's version, in one project under one patch after the other, and in another of the same text.
mkdir -p patch/a
cat > patch/a/lakefile.lean <<'LEAN'
import Lake
open Lake DSL

def named : String := run_io return ((← IO.getEnv "ELAN_TOOLCHAIN").getD "none").map fun c => if c.isAlphanum then c else '_'
def own : String := Lean.versionString.map fun c => if c.isAlphanum then c else '_'

package patch
lean_lib A where roots := #[.mkSimple s!"Of_{named}_{own}"]
LEAN
cp -r patch/a patch/b
# The root that `lake` finds missing, for each patch in turn.
patches() {
  for dir in a b a; do
    for patch in $(awk '!/^[[:space:]]*(#|$)/ {print $1}' "$repo/leap/lean-meta/lean-patches.tsv"); do
      echo "leanprover/lean4:v$patch" > patch/$dir/lean-toolchain
      echo "$dir $patch"
      (cd patch/$dir && lake build A) > log 2>&1 || true
      grep -o 'Of_[A-Za-z0-9_]*' log | sort -u || cat log
    done
  done
}
patches > stock
[ "$(grep -c '^Of_' stock)" = "$(grep -c '^[ab] ' stock)" ] || { cat stock; exit 1; }
rm -rf patch/*/.lake
(PATH=$work:$PATH; patches) > actual
diff -u stock actual
