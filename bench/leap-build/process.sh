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
