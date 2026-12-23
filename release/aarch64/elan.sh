#!/usr/bin/env bash
# release/aarch64/elan.sh: Lean's toolchain manager in the caller's HOME, with this checkout's stock toolchain as its default. A
# download that fails is tried again: a release's run of hours starts with these.
set -euo pipefail
cd "$(dirname "$0")/../.."
again() {
  local n
  for n in 1 2 3 4; do
    "$@" && return
    echo "release/aarch64/elan.sh: try $n failed: $*" >&2
    sleep $((n * 15))
  done
  "$@"
}
installer=$(mktemp)
trap 'rm -f "$installer"' EXIT
again curl -sSfL https://raw.githubusercontent.com/leanprover/elan/36ddaff586712bd1b667caf5ee2a55137eb5a89a/elan-init.sh -o "$installer"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $installer" | sha256sum -c --quiet
again sh "$installer" -y --default-toolchain none
toolchain=$(cat leap/lean-meta/lean-toolchain)
again "$HOME/.elan/bin/elan" toolchain install "$toolchain"
"$HOME/.elan/bin/elan" default "$toolchain"
