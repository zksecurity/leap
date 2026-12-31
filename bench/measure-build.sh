#!/usr/bin/env bash
# bench/measure-build.sh TREE TARGET [untrained]: the measured build of the leap checkout TREE, the one that validation, its
# bisection's probes and the qualified sessions measure and that a release ships: cargo's `measure` profile (fat LTO,
# one codegen unit) of leap-elab and leap-launch for x86-64-v3, into the target directory TARGET (TARGET/measure),
# LeapMeta's lake build, and leap-elab's native library. Each step says what it runs and how it ended (build step NAME:
# exit N after S s), so that a step that fails without a message of its own (a process killed, out of memory) still
# names itself and its status in the build's log, and a slow build its slow step. TARGET/measure/build.json says how the
# binaries were made: measurements of two builds compare only when both were made alike (bench/comparison.py). `untrained`
# leaves the commit's PGO profile out: two such builds show whether a change does more work or only fits the profile less.
# Where the profile is of other crates than the build's, so that it says nothing of them, the recipe has training=stale.
set -u
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$(cd "$1" && pwd) target=$2 training=${3:-own}
[[ $training = own || $training = untrained ]] || { echo "measure-build.sh: unknown training: $training" >&2; exit 2; }
cd "$tree/leap"
step() {
  local name=$1 status=0 start=$SECONDS
  shift
  echo "build step $name: $*"
  "$@" || status=$?
  echo "build step $name: exit $status after $((SECONDS - start)) s"
  return "$status"
}
cargo_args=(build --profile measure -q --bin leap-elab --bin leap-launch --target-dir "$target")
flags=-Ctarget-cpu=x86-64-v3
# Validation also runs this script against revisions predating the training profile: those are untrained.
[[ -d pgo ]] || training=untrained
recipe="profile=measure flags=$flags training=$training"
if [[ $training = own ]]; then
  source pgo/profile.sh || exit 1
  pgo_kernel || exit 1
  profile=$(pgo_profile "$target") || exit 1
  flags+=" -Cprofile-use=$profile"
fi
# The compiler and the training are the commit's own (rust-toolchain.toml, leap/pgo), the recipe this script's.
record() {
  python3 -B - "$tree" "$target/measure" "$recipe" "$(rustc -V)" <<'RECORD'
import hashlib, json, subprocess, sys
from pathlib import Path
tree, measure, recipe, compiler = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], sys.argv[4]
git = lambda *a: subprocess.run(['git', '-C', str(tree), *a], capture_output=True, text=True, check=True).stdout.strip()
training = tree / 'leap/pgo/training.txt'
recipe = dict(x.split('=', 1) for x in recipe.split())
(measure / 'build.json').write_text(json.dumps({
    'commit': git('rev-parse', 'HEAD'), 'changed': bool(git('status', '--porcelain', '--', 'leap', 'kernel')),
    'recipe': recipe, 'compiler': compiler,
    'training': training.read_text().split('\n')[2] if recipe['training'] == 'own' else None,
    'binaries': {b: hashlib.sha256((measure / b).read_bytes()).hexdigest() for b in ('leap-elab', 'leap-launch')},
}, indent=1) + '\n')
RECORD
}
# Whether the profile $1 is of the crates in the binary $2. LLVM looks its counts up by symbol, and says nothing when it finds none. Every
# symbol has its crate's identity, which another compiler changes (and another dependency, without pgo/rustc): `Cs…_9leap_elab`, the crate's own where it is most often.
fits() {
  local bin crate identity
  bin=$(rustc --print sysroot)/lib/rustlib/$(pgo_host)/bin || return 1
  most() { grep -oE "Cs[0-9A-Za-z]+_$1" | sort | uniq -c | sort -rn | awk 'NR == 1 {print $2}'; }
  for crate in 9leap_elab 7lean_rt 11leap_kernel; do
    identity=$("$bin/llvm-nm" "$2" | most "$crate")
    [[ -n $identity && $identity = "$("$bin/llvm-profdata" show --all-functions "$1" | most "$crate")" ]] ||
      { echo "measure-build.sh: the PGO profile (leap/pgo) is of another ${crate##*[0-9]} than this build's, which is compiled without counts for it. bench/pgo.sh makes a new one." >&2; return 1; }
  done
}
rm -f "$target/measure/build.json"
# Cargo reads these before RUSTFLAGS and the profile in Cargo.toml: the build would not be the recipe's.
unset CARGO_ENCODED_RUSTFLAGS $(compgen -e CARGO_PROFILE_)
step cargo env RUSTFLAGS="$flags" cargo "${cargo_args[@]}" &&
  { [[ $training != own ]] || fits "$profile" "$target/measure/leap-elab" || recipe=${recipe/training=own/training=stale}; } &&
  step lean-meta bash -c 'cd lean-meta && lake build -q' &&
  step native ./native.sh "$target/measure/leap-elab" &&
  step record record
