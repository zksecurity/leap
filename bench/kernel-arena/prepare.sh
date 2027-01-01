#!/usr/bin/env bash
# kernel-arena/prepare.sh: what run.sh measures, made before: this checkout's kernel/, built by kernel/build.sh, and the Lean Kernel
# Arena's Mathlib export, which is export.sh's, kept in ~/.cache/kernel-arena and made again when it is missing or its sha256 is not
# the arena's (mathlib.ndjson.sha256). kernel/target/arena-build names the revision that was built and
# the sha256 of its executable.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tree=$(cd "$here/../.." && pwd)
cache=$HOME/.cache/kernel-arena
mkdir -p "$cache"
made() { (cd "$cache" && sha256sum --quiet -c "$here/mathlib.ndjson.sha256"); }
made 2> /dev/null || { "$here/export.sh" "$cache"; made; }
rm -f "$tree/kernel/target/arena-build"
"$tree/kernel/build.sh"
revision=$(git -C "$tree" rev-parse HEAD)
built=$(sha256sum < "$tree/kernel/target/release/leap-kernel")
echo "$revision $built" > "$tree/kernel/target/arena-build"
