#!/usr/bin/env bash
# bench/installed.sh TREE OUT: the measured build of the leap checkout TREE (bench/measure-build.sh TREE TREE/leap/target)
# laid out in the new directory OUT as a release's installation (release/build.sh): OUT/bin with the native library;
# OUT/toolchain, the commit's published artifact toolchain set (bench/leap-toolchain.sh); OUT/elan, the empty
# installations of the Lean versions it serves, whose prefixes leap gives Lake; and OUT/programs, the helper programs and
# startup data that a release brings along. leap works differently without them: in a small project over the toolchain
# alone, the first build then writes a pack of the whole toolchain's data, which an installed leap reads as it is. So a
# small or new project is measured with this. Run OUT/bin/leap with LEAP_TOOLCHAIN=OUT/toolchain.
set -euo pipefail
tree=$(cd "$1" && pwd) out=$2
set=$("$tree/bench/leap-toolchain.sh" "$tree")
mkdir "$out" "$out/bin"
out=$(cd "$out" && pwd)
for patch in $(awk '!/^[[:space:]]*(#|$)/ {print $1}' "$tree/leap/lean-meta/lean-patches.tsv"); do
  mkdir -p "$out/elan/toolchains/leanprover--lean4---v$patch"
done
cp "$tree/leap/target/measure/leap-elab" "$tree/leap/target/measure/leap-launch" "$out/bin/"
# Without debug information, as shipped: a first build reads the whole binary for its native library's key.
objcopy --strip-debug "$out/bin/leap-elab"
cp "$tree/release/commands.txt" "$out/commands.txt"
while IFS= read -r name; do
  case $name in ''|'#'*) continue ;; esac
  ln -s leap-elab "$out/bin/$name"
done < "$tree/release/commands.txt"
ln -s "$set" "$out/toolchain"
export LEAP_TOOLCHAIN=$out/toolchain
"$out/bin/leap-elab" native-env > /dev/null
# With a home of its own, so that nothing of the caller's caches is in it.
home=$(mktemp -d)
trap 'rm -rf "$home"' EXIT
HOME=$home "$out/bin/leap-elab" bundle-programs "$out/programs"
# Without the startup data, whose absence `bundle-programs` does not report, leap would write the pack after all.
[ -s "$out/programs/startup-files.bin" ] || { echo "installed.sh: no startup data in $out/programs" >&2; exit 1; }
