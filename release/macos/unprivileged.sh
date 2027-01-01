#!/usr/bin/env bash
# release/macos/unprivileged.sh RELEASE INPUT OUT SCRIPT [ARG...]: release/SCRIPT TAG ARG... OUT of this checkout, which
# runs packages' code, as an unprivileged user of its own on a hosted macOS runner: `ci`, with an empty home and
# environment, no sudo, and nothing of the runner's to read or change. TAG is the release build RELEASE's
# (release/build.sh's output) on a release site (release/aarch64/site.sh) that install.sh reads; INPUT, a directory or
# empty, is at /opt/leap/input. The checkout, the site and INPUT are root's copies under /opt/leap. OUT gets what the
# script wrote, regular files and directories only.
#
# Each invocation uses a fresh, never-recycled UID recorded in $HOME/.leap-unprivileged-uids, confirms all processes of
# that UID have exited before copying OUT, and removes `ci`, `/Users/ci`, `/opt/leap`, `/private/tmp` and
# `/private/var/tmp` entries owned by that UID, and `ci`'s `DARWIN_USER_{DIR,TEMP_DIR,CACHE_DIR}` directories before
# returning (distinct UIDs keep any other per-UID state separate). Refuses to copy OUT or succeed if process inspection,
# stopping, or cleanup fails. Exits with the script's status (or non-zero on isolation/cleanup failure).
set -euo pipefail
cd "$(dirname "$0")/../.."
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
release=$(real_path "$1") input=$2 out=$(real_path "$3") script=$4
shift 4

uid_state=$HOME/.leap-unprivileged-uids

if id ci > /dev/null 2>&1 || dscl . -read /Users/ci > /dev/null 2>&1; then
  echo "release/macos/unprivileged.sh: refusing existing user 'ci'" >&2
  exit 1
fi
if sudo test -e /Users/ci; then
  echo "release/macos/unprivileged.sh: refusing existing /Users/ci" >&2
  exit 1
fi
if sudo test -e /opt/leap; then
  echo "release/macos/unprivileged.sh: refusing existing /opt/leap" >&2
  exit 1
fi

used_uids=$(dscl . -list /Users UniqueID | awk '{print $2}')
if [ -f "$uid_state" ]; then
  used_uids=$(printf '%s\n%s\n' "$used_uids" "$(cat "$uid_state")")
fi
ci_uid=
for candidate in $(seq 599 699); do
  if ! grep -qx "$candidate" <<< "$used_uids"; then
    ci_uid=$candidate
    break
  fi
done
if [ -z "$ci_uid" ]; then
  echo "release/macos/unprivileged.sh: no unused UID in 599..699" >&2
  exit 1
fi

stop_ci() {
  local attempt rc
  for attempt in $(seq 1 25); do
    sudo pkill -KILL -u "$ci_uid" 2>/dev/null || true
    rc=0
    sudo pgrep -u "$ci_uid" >/dev/null 2>&1 || rc=$?
    if [ "$rc" -eq 1 ]; then
      return 0
    elif [ "$rc" -ne 0 ]; then
      echo "release/macos/unprivileged.sh: pgrep -u $ci_uid failed with exit $rc" >&2
      return 1
    fi
    sleep 0.2
  done
  echo "release/macos/unprivileged.sh: processes for UID $ci_uid still alive after SIGKILL" >&2
  return 1
}

clean_temp_files() {
  local root remaining dir
  for root in /private/tmp /private/var/tmp; do
    sudo test -d "$root" || continue
    sudo find "$root" -mindepth 1 -user "$ci_uid" -prune -exec rm -rf -- {} + || {
      echo "release/macos/unprivileged.sh: find cleanup failed under $root for UID $ci_uid" >&2
      return 1
    }
    remaining=$(sudo find "$root" -mindepth 1 -user "$ci_uid" -print) || {
      echo "release/macos/unprivileged.sh: find verification failed under $root for UID $ci_uid" >&2
      return 1
    }
    if [ -n "$remaining" ]; then
      echo "release/macos/unprivileged.sh: failed to remove temp files for UID $ci_uid under $root: $remaining" >&2
      return 1
    fi
  done
  for dir in ${ci_darwin_dirs[@]+"${ci_darwin_dirs[@]}"}; do
    [ -n "$dir" ] && sudo test -e "$dir" || continue
    sudo rm -rf -- "$dir" || return 1
    if sudo test -e "$dir"; then
      echo "release/macos/unprivileged.sh: failed to remove $dir" >&2
      return 1
    fi
  done
}

strict_cleanup() {
  local attempt
  stop_ci || return 1
  sudo dscl . -delete /Users/ci || return 1
  if dscl . -read /Users/ci > /dev/null 2>&1; then
    echo "release/macos/unprivileged.sh: /Users/ci still exists in dscl after deletion" >&2
    return 1
  fi
  # opendirectoryd can serve a deleted user briefly from its lookup cache after dscl -delete; flush and wait for id to clear.
  for attempt in $(seq 1 50); do
    sudo dscacheutil -flushcache 2>/dev/null || true
    id ci > /dev/null 2>&1 || break
    sleep 0.2
  done
  if id ci > /dev/null 2>&1; then
    echo "release/macos/unprivileged.sh: user 'ci' still exists after deletion" >&2
    return 1
  fi
  sudo rm -rf -- /Users/ci /opt/leap || return 1
  if sudo test -e /Users/ci || sudo test -e /opt/leap; then
    echo "release/macos/unprivileged.sh: failed to remove /Users/ci or /opt/leap" >&2
    return 1
  fi
  clean_temp_files || return 1
}

cleaned=0
ci_darwin_dirs=()
site=
emergency_cleanup() {
  [ "$cleaned" = 1 ] && return 0
  [ -z "${site:-}" ] || rm -rf -- "$site" 2>/dev/null || true
  stop_ci || true
  sudo dscl . -delete /Users/ci 2>/dev/null || true
  sudo dscacheutil -flushcache 2>/dev/null || true
  sudo rm -rf -- /Users/ci /opt/leap 2>/dev/null || true
  clean_temp_files || true
}

sudo chmod 700 "$HOME"
printf '%s\n' "$ci_uid" >> "$uid_state"
chmod 600 "$uid_state"
trap emergency_cleanup EXIT

sudo dscl . -create /Users/ci
sudo dscl . -create /Users/ci UserShell /bin/bash
sudo dscl . -create /Users/ci RealName "CI"
sudo dscl . -create /Users/ci UniqueID "$ci_uid"
sudo dscl . -create /Users/ci PrimaryGroupID 20
sudo dscl . -create /Users/ci NFSHomeDirectory /Users/ci
sudo mkdir -p /Users/ci /opt/leap
sudo chown ci:staff /Users/ci
sudo chmod 700 /Users/ci
site=$(mktemp -d)
tag=$(bash release/aarch64/site.sh "$release" "$site")
sudo cp -R . /opt/leap/checkout
sudo mv "$site" /opt/leap/site
site=
[ -z "$input" ] || sudo cp -R "$input" /opt/leap/input
sudo chown -R root:wheel /opt/leap
sudo chmod -R a+rX,go-w /opt/leap

# Record ci's per-user Darwin directories if present (without scanning SIP-protected /private/var/folders/zz).
for darwin_var in DARWIN_USER_DIR DARWIN_USER_TEMP_DIR DARWIN_USER_CACHE_DIR; do
  dir=$(sudo -u ci env -i HOME=/Users/ci USER=ci PATH=/usr/bin:/bin getconf "$darwin_var" 2>/dev/null || true)
  case "$dir" in
    /var/folders/*/* | /private/var/folders/*/*) ci_darwin_dirs+=("$dir") ;;
  esac
done

status=0
(cd / && sudo -u ci env -i HOME=/Users/ci USER=ci PATH=/opt/leap/site/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin \
  LEAP_RELEASE_URL=file:///opt/leap/site LEAP_DOWNLOAD_URL=file:///opt/leap/site/download \
  bash "/opt/leap/checkout/release/$script" "$tag" "$@" /Users/ci/out) || status=$?

# Confirm every process of ci_uid has exited before inspecting or copying its output.
if ! stop_ci; then
  echo "release/macos/unprivileged.sh: refusing to copy output while UID $ci_uid is not confirmed stopped" >&2
  exit 1
fi

copy_failed=0
if sudo test -d /Users/ci/out; then
  other=$(sudo find /Users/ci/out ! -type f ! -type d -print)
  if [ -n "$other" ]; then
    echo "release/macos/unprivileged.sh: $script wrote more than files: $other" >&2
    copy_failed=1
  else
    sudo cp -R /Users/ci/out "$out"
    sudo chown -R "$(id -u):$(id -g)" "$out"
  fi
fi

if ! strict_cleanup; then
  echo "release/macos/unprivileged.sh: cleanup failed after $script" >&2
  exit 1
fi
cleaned=1

[ "$copy_failed" = 0 ] || exit 1
exit "$status"
