#!/usr/bin/env bash
# release/aarch64/user.sh TAG CACHES OUT: a user's first build with the release TAG of the site install.sh reads, installed into
# the caller's HOME: a project that imports Mathlib, whose dependencies `leap cache get` takes from the release server as it
# will be once the archives under CACHES are published (serve.py), then `leap build`, and two programs that import a part of
# Mathlib, one whose root is a `module` and one whose root is not; their logs into OUT. Fails when an archive is not taken or
# not whole, or a build makes a module of the dependencies or refuses the snapshot, or a program does not print what it
# should, or when a new project does not get from its first command, `lake update` or `leap cache get`, to a finished build. Runs
# packages' code: as unprivileged.sh runs it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
tag=$1 caches=$(real_path "$2") out=$(real_path "$3")
sh "$here/../../install.sh" "$tag"
leap=$HOME/.leap/bin/leap
leans=()
while IFS= read -r l; do
  [ -n "$l" ] && leans+=("$l")
done < <(awk -v t="$tag" '$1 == t {print $2}' "$here/../tags.txt" | sort -V)
[ "${#leans[@]}" -gt 0 ] || { echo "release/aarch64/user.sh: no Lean version for $tag in release/tags.txt" >&2; exit 1; }
work=$(mktemp -d)
server=
# leap goes on completing the archives' deferred parts after a build (`leap cache complete`), in the project too.
trap 'kill "${server:-}" 2> /dev/null || true; rm -rf -- "$work" 2> /dev/null || true' EXIT
mkdir -p "$out"

for lean in "${leans[@]}"; do
  pdir=$work/$lean/project
  pout=$out/$lean
  mkdir -p "$pdir" "$pout"
  python3 -B "$here/serve.py" "$caches" "https://leap.mitscha-baude.at/cache/$lean" 0 "$lean" > "$work/$lean/port" & server=$!
  until [ -s "$work/$lean/port" ]; do kill -0 "$server"; sleep 0.2; done
  export LEAP_CACHE_URL=http://127.0.0.1:$(cat "$work/$lean/port")

  (
    cd "$pdir"
    echo "leanprover/lean4:v$lean" > lean-toolchain
    printf 'name = "first"\ndefaultTargets = ["First"]\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\nrev = "v%s"\n\n[[lean_lib]]\nname = "First"\n' "$lean" > lakefile.toml
    printf 'import Mathlib\n\nexample (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n' > First.lean
    mkdir "$work/$lean/new"
    cp lean-toolchain lakefile.toml First.lean "$work/$lean/new"
    "$HOME/.leap/front/bin/lake" update > "$pout/update.log" 2>&1 || { cat "$pout/update.log"; exit 1; }
    time "$leap" cache get 2>&1 | tee "$pout/get.log"
    packages=$(python3 -c 'import json; print(len(json.load(open("lake-manifest.json"))["packages"]))')
    taken=$(grep -cE '^downloaded [^ ]+ \([0-9]+ modules' "$pout/get.log" || true)
    [ "$taken" = "$packages" ] || { echo "release/aarch64/user.sh ($lean): took $taken archives, not those of the $packages packages" >&2; exit 1; }
    time "$leap" build 2>&1 | tee "$pout/build.log"
    if grep -h '^warning: the leap cache' "$pout/get.log" "$pout/build.log" || grep '^Building dependency set' "$pout/build.log"; then
      echo "release/aarch64/user.sh ($lean): the archives are not whole" >&2
      exit 1
    fi
    grep -q "^downloaded what a build derived from mathlib's dependency set" "$pout/get.log" "$pout/build.log" ||
      { echo "release/aarch64/user.sh ($lean): the snapshot of Mathlib's set was not taken" >&2; exit 1; }
    printf '\n[[lean_exe]]\nname = "modular"\nroot = "Modular"\n\n[[lean_exe]]\nname = "plain"\nroot = "Plain"\n' >> lakefile.toml
    printf 'module\npublic import Mathlib.Data.Rat.Defs\n\npublic def main : IO Unit := IO.println (1 / 2 : ℚ)\n' > Modular.lean
    printf 'import Mathlib.Data.Rat.Defs\n\ndef main : IO Unit := IO.println (1 / 2 : ℚ)\n' > Plain.lean
    for program in modular plain; do
      time "$leap" build "$program" 2>&1 | tee "$pout/$program.log"
      if ! grep -q '^Dependencies cached' "$pout/$program.log" || grep '^Building dependency set' "$pout/$program.log"; then
        echo "release/aarch64/user.sh ($lean): building the program $program made modules of the dependencies again" >&2
        exit 1
      fi
      if command -v timeout > /dev/null 2>&1; then
        timeout 60 ".lake/build/bin/$program" > "$pout/$program.out"
      else
        python3 -c 'import subprocess, sys; subprocess.run([sys.argv[1]], check=True, timeout=60)' ".lake/build/bin/$program" > "$pout/$program.out"
      fi ||
        { echo "release/aarch64/user.sh ($lean): the program $program ended with exit $?" >&2; exit 1; }
      diff <(echo 1/2) "$pout/$program.out" ||
        { echo "release/aarch64/user.sh ($lean): the program $program does not print 1/2" >&2; exit 1; }
    done
    # Mathlib's own cache tool works with the release too: it unpacks with the toolchain's leantar.
    "$HOME/.leap/front/bin/lake" exe cache get Mathlib.Init 2>&1 | tee "$pout/mathlib-cache.log"
    ls .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Init.olean > /dev/null
    # The same project with `leap cache get` first: Lake resolves it, as there is no manifest, and runs its packages' update hooks.
    # Then `lake update` of a project that has a manifest.
    cd "$work/$lean/new"
    time "$leap" cache get 2>&1 | tee "$pout/new-get.log"
    time "$leap" build 2>&1 | tee "$pout/new-build.log"
    "$HOME/.leap/front/bin/lake" update 2>&1 | tee "$pout/new-update.log"
    time "$leap" build 2>&1 | tee "$pout/new-build-again.log"
    if grep '^Building dependency set' "$pout/new-build.log" "$pout/new-build-again.log"; then
      echo "release/aarch64/user.sh ($lean): the new project's build made modules of the dependencies again" >&2
      exit 1
    fi
    echo "release/aarch64/user.sh ($lean): $taken archives and the snapshot of their set taken, none of their modules built, also for programs"
  )
  kill "$server" 2> /dev/null || true
  wait "$server" 2> /dev/null || true
  server=
done
