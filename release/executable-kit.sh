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
cp "$repo/leap/lean-meta/lean-toolchain" "$repo/release/ExecutableFlags.lean" .
"$stock/bin/lean" --run ExecutableFlags.lean >stock.flags
"$release/bin/lean" --run ExecutableFlags.lean >leap.flags
diff -u stock.flags leap.flags
"$release/bin/leap-elab" executable-abi "$stock" >"$kit/abi.tsv"
diff -u "$repo/release/executable-abi/$(basename "$stock").tsv" "$kit/abi.tsv"
python3 - "$release/metadata.json" "$kit" <<'PYTHON'
import hashlib, json, sys
from pathlib import Path
meta, kit = map(Path, sys.argv[1:])
digest = hashlib.sha256((kit / "abi.tsv").read_bytes()).hexdigest()
meta.write_text(json.dumps({**json.loads(meta.read_text()), "executableAbi": digest}, indent=1) + "\n")
(kit / "identity.json").write_bytes(meta.read_bytes())
PYTHON
tar --sort=name --mtime="@${SOURCE_DATE_EPOCH:?}" --owner=0 --group=0 --numeric-owner -cf - kit | zstd -q -3 -T1 -o "$dest"
