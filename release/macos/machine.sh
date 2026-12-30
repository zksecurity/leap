#!/usr/bin/env bash
# release/macos/machine.sh: prepares a hosted macOS arm64 runner (.github/workflows/release-macos.yml) to build this
# checkout: its stock Lean toolchain (bench/ci/elan.sh), its Rust toolchain as the default, and zstd.
set -euo pipefail
cd "$(dirname "$0")/../.."
bash bench/ci/elan.sh
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
(cd leap && rustc -V)
rustup default "$(sed -n 's/^channel = "\(.*\)"/\1/p' leap/rust-toolchain.toml)"
command -v zstd > /dev/null || brew install zstd
