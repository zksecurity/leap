#!/usr/bin/env bash
# The separate download for executable builds. Check the stock installation
# used to build the kit against the exact runtime and set going into the release.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
stock=$1
release=$2
dest=$3
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
kit=$stage/kit
mkdir -p "$kit/bin" "$kit/lib/lean" "$stage/home"
cp -a "$stock"/{LICENSE,LICENSES,include} "$kit/"
cp -a "$stock"/bin/{clang,ld.lld,llvm-ar} "$kit/bin/"
cp "$(rustc --print sysroot)/lib/rustlib/$(uname -m)-unknown-linux-gnu/bin/llvm-nm" "$kit/bin/"
libs=$(LD_LIBRARY_PATH="$release/sysroot/lib/rustlib/$(uname -m)-unknown-linux-gnu/lib" ldd "$kit/bin/llvm-nm")
if [[ $libs == *"not found"* ]]; then
  echo "llvm-nm cannot run with the packaged libraries: $libs" >&2
  exit 1
fi
cp -a "$stock"/lib/{*.o,*.a,*.so*,glibc,clang} "$kit/lib/"
cp -a "$stock"/lib/lean/{libleancpp,libLean,libStd,libInit,libleanrt,libcadical,libLake,libLeanExport}.a "$kit/lib/lean/"
cd "$stage"
export HOME=$stage/home LEAP_TOOLCHAIN=$release/toolchain
patch=${stock##*---v}
echo "leanprover/lean4:v$patch" >lean-toolchain
cp "$repo/release/ExecutableFlags.lean" .
"$stock/bin/lean" --run ExecutableFlags.lean >stock.flags
"$release/bin/lean" --run ExecutableFlags.lean >leap.flags
diff -u stock.flags leap.flags
"$release/bin/leap-elab" executable-abi "$patch" "$stock" "$kit/loaders.tsv" >"$kit/abi.tsv"
diff -u "$repo/release/executable-abi/$(basename "$stock").tsv" "$kit/abi.tsv"
diff -u "$repo/release/executable-loaders/$(basename "$stock").tsv" "$kit/loaders.tsv"
python3 - "$release/metadata.json" "$kit" "$patch" <<'PYTHON'
import hashlib, json, sys
from pathlib import Path
meta, kit = map(Path, sys.argv[1:3])
identity = json.loads(meta.read_bytes())
identity.pop("executableKits", None)
identity.update(
    patch=sys.argv[3],
    abi=hashlib.sha256((kit / "abi.tsv").read_bytes()).hexdigest(),
    loaders=hashlib.sha256((kit / "loaders.tsv").read_bytes()).hexdigest(),
)
(kit / "identity.json").write_text(json.dumps(identity, indent=1) + "\n")
PYTHON
tar --sort=name --mtime="@${SOURCE_DATE_EPOCH:?}" --owner=0 --group=0 --numeric-owner -cf - kit | zstd -q -3 -T1 -o "$dest"
python3 - "$release/metadata.json" "$kit/identity.json" "$dest" <<'PYTHON'
import hashlib, json, sys
from pathlib import Path
meta, identity, archive = map(Path, sys.argv[1:])
data, kit = json.loads(meta.read_bytes()), json.loads(identity.read_bytes())
with archive.open("rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
data.setdefault("executableKits", {})[kit["patch"]] = {
    "sha256": digest,
    "abi": kit["abi"],
    "loaders": kit["loaders"],
}
meta.write_text(json.dumps(data, indent=1) + "\n")
PYTHON
