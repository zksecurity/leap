#!/usr/bin/env bash
# Translate the whole leap-kernel crate to Lean with Aeneas (zksecurity/aeneas-pp, the revision refinement/lakefile.toml
# pins for its Lean library) and the Charon revision that Aeneas revision pins (its charon-pin). The items it selects
# are in selection.txt; its output is the final generated image: nothing rewrites it afterwards.
#
# Usage:
#   CHARON=<charon> AENEAS=<aeneas> DEST=<out-dir> LLBC=<file> KERNEL_DIR=<kernel-dir> translate.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
kernel=${KERNEL_DIR:?}
dest=${DEST:?}
llbc=${LLBC:?}
mkdir -p "$(dirname "$llbc")" "$dest"

aeneas_rev=$("${AENEAS:?}" -version | awk '{print $2}')
pinned_rev=$(sed -n 's/^rev = "\([0-9a-f]\{40\}\)"$/\1/p' "$here/../refinement/lakefile.toml")
if ! [[ "$pinned_rev" =~ ^[0-9a-f]{40}$ && "$aeneas_rev" =~ ^[0-9a-f]{7,40}$ && "$pinned_rev" == "$aeneas_rev"* ]]; then
  echo "translate.sh: Aeneas is at $aeneas_rev, refinement/lakefile.toml pins $pinned_rev" >&2
  exit 1
fi
# Lake checks out the pinned Aeneas repository as the refinement workspace's `aeneas` package.
charon_pin=$(git -C "$here/../metalean/.lake/packages/aeneas" show "$pinned_rev:charon-pin" | grep -v '^#' |
  tr -d '[:space:]')
charon_rev=$("${CHARON:?}" version | sed -n 's/.*(\([0-9a-f]*\)).*/\1/p')
if ! [[ "$charon_pin" =~ ^[0-9a-f]{40}$ && "$charon_rev" =~ ^[0-9a-f]{7,40}$ && "$charon_pin" == "$charon_rev"* ]]; then
  echo "translate.sh: Charon is at '$charon_rev', Aeneas $pinned_rev pins $charon_pin" >&2
  exit 1
fi

charon_selection=()
seals=()
while read -r directive item; do
  case "$directive" in
    ''|'#'*) ;;
    include) charon_selection+=("--include=$item") ;;
    opaque) charon_selection+=("--opaque=$item") ;;
    seal) seals+=(-lean-seal "$item") ;;
    *) echo "translate.sh: unknown directive '$directive' in selection.txt" >&2; exit 1 ;;
  esac
done < "$here/selection.txt"

cd "$kernel"
"${CHARON:?}" cargo --preset=aeneas --no-code-duplication --monomorphize-mut=except-types \
  --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
  "${charon_selection[@]}" --dest-file "$llbc"

# Every returning path hands its MutexGuard to page_cache::unlock: checked on the drop-elaborated MIR.
"${CHARON:?}" cargo --mir elaborated --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
  --dest-file "$llbc.elaborated"
python3 "$here/check-guard-drops-identity.py"
"$here/check-guard-drops-control.sh"
python3 "$here/check-guard-drops.py" "$llbc.elaborated"
python3 "$here/check-session-drops-control.py"
python3 "$here/check-session-drops.py" "$llbc.elaborated"
python3 "$here/check-staged-drops-control.py"
python3 "$here/check-staged-drops.py" "$llbc.elaborated"
python3 "$here/check-staging-lock-control.py"
python3 "$here/check-staging-lock.py" "$llbc.elaborated"
"$here/check-opaque-mapped-control.sh" "$kernel"
python3 "$here/check-opaque-sources-control.py"
python3 "$here/check-opaque-sources.py" "$llbc"

# Aeneas translates function bodies sequentially: in parallel the translation takes several times longer
# and uses significantly more memory (~6 GB RSS single-process).
"${AENEAS:?}" -backend lean -max-recdepth 512 -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential \
  -subdir Kernel -namespace Kernel -lean-factor-mutual Kernel.Monotonicity "${seals[@]}" \
  -dest "$dest" "$llbc"
