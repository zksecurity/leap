#!/usr/bin/env bash
# release/aarch64/elan.sh: Lean's toolchain manager in the caller's HOME (bench/ci/elan.sh), with this checkout's stock
# toolchain as its default.
set -euo pipefail
cd "$(dirname "$0")/../.."
bash bench/ci/elan.sh
"$HOME/.elan/bin/elan" default "$(cat leap/lean-meta/lean-toolchain)"
