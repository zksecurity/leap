#!/usr/bin/env bash
# release/macos/unprivileged.sh RELEASE INPUT OUT SCRIPT [ARG...]: release/SCRIPT TAG ARG... OUT of this checkout, which
# runs packages' code, as an unprivileged user of its own on a hosted macOS runner: `ci`, with an empty home and
# environment, no sudo, and nothing of the runner's to read or change. TAG is the release build RELEASE's
# (release/build.sh's output) on a release site (release/aarch64/site.sh) that install.sh reads; INPUT, a directory or
# empty, is at /opt/leap/input. The checkout, the site and INPUT are root's copies under /opt/leap. OUT gets what the
# script wrote, regular files and directories only. Exits with the script's status.
set -euo pipefail
cd "$(dirname "$0")/../.."
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
release=$(real_path "$1") input=$2 out=$(real_path "$3") script=$4
shift 4
if id ci > /dev/null 2>&1; then
  echo "release/macos/unprivileged.sh: refusing existing user 'ci'" >&2
  exit 1
fi
if sudo test -e /Users/ci; then
  echo "release/macos/unprivileged.sh: refusing existing /Users/ci" >&2
  exit 1
fi
used_uids=$(dscl . -list /Users UniqueID | awk '{print $2}')
ci_uid=
for candidate in $(seq 599 699); do
  if ! printf '%s\n' "$used_uids" | grep -qx "$candidate"; then
    ci_uid=$candidate
    break
  fi
done
if [ -z "$ci_uid" ]; then
  echo "release/macos/unprivileged.sh: no unused UID in 599..699" >&2
  exit 1
fi
sudo dscl . -create /Users/ci
sudo dscl . -create /Users/ci UserShell /bin/bash
sudo dscl . -create /Users/ci RealName "CI"
sudo dscl . -create /Users/ci UniqueID "$ci_uid"
sudo dscl . -create /Users/ci PrimaryGroupID 20
sudo dscl . -create /Users/ci NFSHomeDirectory /Users/ci
sudo rm -rf /opt/leap
sudo mkdir -p /Users/ci /opt/leap
sudo chown ci:staff /Users/ci
sudo chmod 700 /Users/ci
sudo chmod 700 "$HOME"
site=$(mktemp -d)
tag=$(bash release/aarch64/site.sh "$release" "$site")
sudo cp -R . /opt/leap/checkout
sudo mv "$site" /opt/leap/site
[ -z "$input" ] || sudo cp -R "$input" /opt/leap/input
sudo chown -R root:wheel /opt/leap
sudo chmod -R a+rX,go-w /opt/leap
status=0
(cd / && sudo -u ci env -i HOME=/Users/ci USER=ci PATH=/opt/leap/site/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin \
  LEAP_RELEASE_URL=file:///opt/leap/site LEAP_DOWNLOAD_URL=file:///opt/leap/site/download \
  bash "/opt/leap/checkout/release/$script" "$tag" "$@" /Users/ci/out) || status=$?
# Stop the user's processes before reading what it wrote.
sudo pkill -KILL -u ci || true
if sudo test -d /Users/ci/out; then
  other=$(sudo find /Users/ci/out ! -type f ! -type d | head -5)
  [ -z "$other" ] || { echo "release/macos/unprivileged.sh: $script wrote more than files: $other" >&2; exit 1; }
  sudo cp -R /Users/ci/out "$out"
  sudo chown -R "$(id -u):$(id -g)" "$out"
fi
exit "$status"
