#!/usr/bin/env bash
# release/aarch64/machine.sh: makes a hosted arm64 runner (.github/workflows/release-aarch64.yml) ready to build this checkout:
# its stock Lean toolchain (elan.sh), its Rust toolchain as the default (scripts run rustc outside leap/ too), and the
# user's systemd manager, whose scopes bench/measured.sh runs its commands in.
set -euo pipefail
cd "$(dirname "$0")/../.."
bash release/aarch64/elan.sh
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
(cd leap && rustc -V)
rustup default "$(sed -n 's/^channel = "\(.*\)"/\1/p' leap/rust-toolchain.toml)"
sudo loginctl enable-linger "$(id -un)"
