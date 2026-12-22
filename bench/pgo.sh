#!/usr/bin/env bash
# bench/pgo.sh COMMIT OUT trains on seven files from the pinned Lean distribution.
# Run in a clean checkout of COMMIT with its LEAP_TOOLCHAIN. Commit the two files
# in OUT under leap/pgo/ as the only changes on top of COMMIT.
set -euo pipefail
repo=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
revision=$(git -C "$repo" rev-parse --verify "$1^{commit}")
dest=$(realpath -m "$2")
[[ -d $(dirname "$dest") ]] || { echo "missing training output parent: $dest" >&2; exit 1; }
[[ ! -e $dest ]] || { echo "training output already exists: $dest" >&2; exit 1; }
[[ $(git -C "$repo" rev-parse HEAD) = "$revision" ]] ||
  { echo "training needs a checkout of $revision" >&2; exit 1; }
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
LEAP_TOOLCHAIN=$(realpath "${LEAP_TOOLCHAIN:?set LEAP_TOOLCHAIN to the artifact toolchain set}")
export LEAP_TOOLCHAIN
cd "$repo/leap"
test -f "$LEAP_TOOLCHAIN/modules.txt"
test -z "$(git status --porcelain --untracked-files=no)" || { echo "training needs a clean checkout" >&2; exit 1; }
[[ $(cat "$LEAP_TOOLCHAIN/leapmeta-key") = "$(python3 -B ../bench/leapmeta-key.py rev HEAD)" ]] || {
  echo "LEAP_TOOLCHAIN does not match this checkout's LeapMeta" >&2
  exit 1
}
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out"/{home,raw,discard,bin,train/Train}
source pgo/profile.sh
cargo_args=(build --locked -v --profile measure --bin leap-elab --bin leap-launch --target-dir "$out/target")
pgo_kernel
host=$(pgo_host)
llvm=$(rustc --print sysroot)/lib/rustlib/$host/bin
SOURCE_DATE_EPOCH=$(git log -1 --format=%ct)
export LEAP_COMMIT=${revision:0:10} SOURCE_DATE_EPOCH
export LLVM_PROFILE_FILE="$out/discard/%m.profraw"
RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Cprofile-generate=$out/discard" cargo "${cargo_args[@]}" 2>"$out/cargo-build.log" ||
  { tail -40 "$out/cargo-build.log" >&2; exit 1; }
python3 -B pgo/metadata.py "$out/cargo-build.log" "-Cprofile-generate=$out/discard" >"$out/crates"
cp "$out"/target/measure/{leap-launch,leap-elab} "$out/bin/"
ln -s leap-elab "$out/bin/leap"
"$out/bin/leap-elab" native-env
"$out/bin/leap-elab" bundle-programs "$out/programs"

cp lean-meta/lean-toolchain "$out/train/"
src=$(cd lean-meta && lean --print-prefix)/src/lean
files=(
  Std/Data/DTreeMap/Internal/Lemmas.lean
  Std/Data/DHashMap/Internal/RawLemmas.lean
  Std/Data/HashMap/Lemmas.lean
  Std/Data/TreeMap/Lemmas.lean
  Lean/PrettyPrinter/Formatter.lean
  Lean/Meta/Tactic/Simp/Main.lean
  Lean/Elab/Deriving/Basic.lean
)
targets=()
for f in "${files[@]}"; do
  name=${f//\//_}
  cp "$src/$f" "$out/train/Train/$name"
  targets+=("Train.${name%.lean}")
done
(
  cd "$out/train"
  printf 'name = "train"\nversion = "0.1.0"\n[[lean_lib]]\nname = "Train"\n' >lakefile.toml
  printf 'import %s\n' "${targets[@]}" >Train.lean
  export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
  HOME="$out/home" LLVM_PROFILE_FILE="$out/raw/%m.profraw" "$out/bin/leap" build --offline --no-olean -j 4 "${targets[@]}"
  python3 - "${targets[@]}" <<'CHECK'
import json, sys
from pathlib import Path
rows = list(map(json.loads, Path(".lake/leap/build/status.jsonl").read_text().splitlines()))
if sorted(r["module"] for r in rows) != sorted(sys.argv[1:]) or any(
    r["status"] != "built" or not r.get("artifact") or any(
        r.get(k) for k in ("cached", "standIn", "onStandIns", "olean", "runtimeDeferred", "runtimeSwallowed")
    ) for r in rows
):
    sys.exit("training did not build the requested files from source")
CHECK
)
"$llvm/llvm-profdata" merge --failure-mode=any -o "$out/leap.profdata" "$out/raw"
"$llvm/llvm-profdata" show --topn=40 "$out/leap.profdata"
zstd -19 -q "$out/leap.profdata" -o "$out/leap.profdata.zst"
{
  sha256sum "$out/leap.profdata" | cut -d' ' -f1
  rustc -V
  echo "$revision"
  echo "$host"
  cat "$out/crates"
  printf '%s\n' "${files[@]}"
} >"$out/training.txt"
mkdir "$dest"
mv "$out/leap.profdata.zst" "$out/training.txt" "$dest/"
