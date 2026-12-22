#!/usr/bin/env bash
# release/aarch64/machine.sh: makes a hosted arm64 runner (.github/workflows/release-aarch64.yml) ready for a job on this
# checkout: Lean's toolchain manager with the checkout's stock toolchain, the checkout's Rust toolchain as the default
# (scripts run rustc outside leap/ too), and the paths and permissions the bench scripts take for granted.
set -euo pipefail
cd "$(dirname "$0")/../.."
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/36ddaff586712bd1b667caf5ee2a55137eb5a89a/elan-init.sh -o "$RUNNER_TEMP/elan-init.sh"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $RUNNER_TEMP/elan-init.sh" | sha256sum -c
sh "$RUNNER_TEMP/elan-init.sh" -y --default-toolchain none
toolchain=$(cat leap/lean-meta/lean-toolchain)
"$HOME/.elan/bin/elan" toolchain install "$toolchain"
"$HOME/.elan/bin/elan" default "$toolchain"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
(cd leap && rustc -V)
rustup default "$(sed -n 's/^channel = "\(.*\)"/\1/p' leap/rust-toolchain.toml)"
# The cold build's sandbox (bench/file-build/mathlib-cold/sandboxed.sh) names the CI machines' home.
[ -e /home/agent ] || sudo ln -s "$HOME" /home/agent
# The user's systemd manager, whose scopes bench/measured.sh runs its commands in.
sudo loginctl enable-linger "$(id -un)"
