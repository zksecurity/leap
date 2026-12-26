#!/usr/bin/env bash
# release/aarch64/unprivileged.sh RELEASE INPUT OUT SCRIPT [ARG...]: release/SCRIPT TAG ARG... OUT of this checkout, which runs
# packages' code, as a user of its own on a hosted runner: `ci`, with an empty home and environment, no sudo, and nothing
# of the runner's to read or change. TAG is the release build RELEASE's (release/build.sh's output) on a release site
# (site.sh) that install.sh reads; INPUT, a directory or empty, is at /opt/leap/input. The checkout, the site and INPUT
# are root's copies under /opt/leap. OUT gets what the script wrote, regular files and directories only. Exits with the
# script's status.
set -euo pipefail
cd "$(dirname "$0")/../.."
release=$(realpath "$1") input=$2 out=$(realpath -m "$3") script=$4
shift 4
sudo useradd --create-home --shell /bin/bash ci
sudo chmod 700 "$HOME"
sudo mkdir /opt/leap
site=$(mktemp -d)
tag=$(bash release/aarch64/site.sh "$release" "$site")
sudo cp -r . /opt/leap/checkout
sudo mv "$site" /opt/leap/site
[ -z "$input" ] || sudo cp -r "$input" /opt/leap/input
sudo chown -R root:root /opt/leap
sudo chmod -R a+rX,go-w /opt/leap
status=0
(cd / && sudo -u ci env -i HOME=/home/ci USER=ci PATH=/usr/local/bin:/usr/bin:/bin \
  LEAP_RELEASE_URL=file:///opt/leap/site LEAP_DOWNLOAD_URL=file:///opt/leap/site/download \
  bash "/opt/leap/checkout/release/$script" "$tag" "$@" /home/ci/out) || status=$?
# The user's processes, before what it wrote is read.
sudo pkill -KILL -u ci || true
if sudo test -d /home/ci/out; then
  other=$(sudo find /home/ci/out ! -type f ! -type d | head -5)
  [ -z "$other" ] || { echo "release/aarch64/unprivileged.sh: $script wrote more than files: $other" >&2; exit 1; }
  sudo cp -r /home/ci/out "$out"
  sudo chown -R "$(id -u):$(id -g)" "$out"
fi
exit "$status"
