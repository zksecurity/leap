#!/usr/bin/env bash
# bench/ci/elan.sh: elan, Lean's toolchain manager, at the version below in the caller's HOME, with this checkout's stock
# toolchain installed. What HOME has already (a CI cache's) is kept. The version is pinned with its archives' SHA-256: elan's
# own installer asks GitHub for the latest release on every run. A download that fails is tried again for about five
# minutes, as GitHub refuses or drops one now and then.
set -euo pipefail
cd "$(dirname "$0")/../.."
version=4.5.0
declare -A sums=(
  [x86_64]=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
  [aarch64]=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695
)
again() {
  local n
  for n in 1 2 3 4 5; do
    "$@" && return
    echo "bench/ci/elan.sh: try $n failed: $*" >&2
    sleep $((n * 20))
  done
  "$@"
}
elan=$HOME/.elan/bin/elan
if [[ $("$elan" --version 2> /dev/null) != "elan $version "* ]]; then
  arch=$(uname -m)
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  fetch() {
    curl -sSfL "https://github.com/leanprover/elan/releases/download/v$version/elan-$arch-unknown-linux-gnu.tar.gz" -o "$work/elan.tar.gz" &&
      echo "${sums[$arch]}  $work/elan.tar.gz" | sha256sum -c --quiet
  }
  again fetch
  tar -xzf "$work/elan.tar.gz" -C "$work"
  "$work/elan-init" -y --default-toolchain none
fi
again "$elan" toolchain install "$(cat leap/lean-meta/lean-toolchain)"
