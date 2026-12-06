#!/usr/bin/env bash
# sandboxed.sh WORK CACHE STOCK_ELAN SHARED DIR ARG...: leap ARG... (WORK/bin/leap) in the directory DIR, as the cold
# build runs it (mathlib-cold.sh): without network, with stock's toolchains (STOCK_ELAN) and the shared data's roots
# (SHARED) hidden, on the cold build's empty cache (WORK/cache over CACHE), as the calling user; in LEAP_COLD_LANES lanes
# when set (the nightly's heartbeat-lanes shard), else the build's default.
set -euo pipefail
exec sudo -n -E unshare --mount --net --propagation private bash -euc '
work=$1
cache=$2
stock_elan=$3
shared=$4
uid=$5
gid=$6
mount --bind "$work/cache" "$cache"
for root in "$stock_elan/toolchains" "$stock_elan/bin" \
    "$shared/ml-check" "$shared/projects" "$shared/aeneas-lib" \
    "$shared/parse" "$shared/term-elab" "$shared/verif-elab" "$shared/snap"; do
  if [ -d "$root" ]; then mount --bind "$work/empty" "$root"; fi
done
cd "$7"
shift 7
exec setpriv --reuid "$uid" --regid "$gid" --init-groups --no-new-privs \
  env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT \
    -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE -u LEAP_BUILD_LANES -u LAKE_OVERRIDE_LEAN \
    ELAN_HOME="$work/elan" ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= \
    LEAP_BUILD_CACHE="$work/build-cache" TMPDIR="$work/tmp" ${LEAP_COLD_LANES:+LEAP_BUILD_LANES=$LEAP_COLD_LANES} \
    PATH="/home/agent/.cargo/bin:/usr/local/bin:/usr/bin:/bin" \
    "$work/bin/leap" "$@"
' _ "$1" "$2" "$3" "$4" "$(id -u)" "$(id -g)" "${@:5}"
