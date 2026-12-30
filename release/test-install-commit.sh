#!/usr/bin/env bash
# Run with two gzip releases for different Lean versions from test-front.sh.
set -euo pipefail
installer=$1 old=$2 new=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export HOME=$tmp/home LEAP_HOME=$tmp/install
mkdir -p "$HOME" "$tmp/bin"
export PATH=$tmp/bin:/usr/bin:/bin
sh "$installer" "$old" > /dev/null
old_link=$(readlink "$LEAP_HOME/current")
links=$HOME/.cache/leap/toolchains
mv "$links" "$tmp/original"
if [ "$(uname -s)" = Linux ]; then
  # procfs refuses new entries even when the test user is root.
  ln -s /proc "$links"
else
  mkdir "$links"
  chmod 555 "$links"
fi
failed=0
if sh "$installer" "$new" > "$tmp/cache.log" 2>&1 ||
   [ "$(readlink "$LEAP_HOME/current")" != "$old_link" ] ||
   compgen -G "$LEAP_HOME/toolchains/*/$new" >/dev/null; then
  echo "installer changed the release with an unwritable cache" >&2
  failed=1
fi
if [ -L "$links" ]; then
  rm "$links"
else
  chmod 755 "$links"
  rmdir "$links"
fi
mv "$tmp/original" "$links"
export LEAP_HOME=$tmp/concurrent

if [ "$(uname -s)" != Linux ]; then
  # On macOS (no /usr/bin/flock), exercise concurrent installers against the perl fd-8 flock.
  # Hold the first installer between elan uninstall and link, assert it still holds the
  # kernel flock on .install-lock (positive marker only on exact contention exit 75), and
  # verify that without -f both installers serialize cleanly with zero overlap.
  cat > "$tmp/bin/elan" <<'STUB'
#!/bin/sh
set -eu
case $2 in
  uninstall)
    rm -f "$HOME/elan-link"
    touch "$HOME/$ORDER"
    if [ "$ORDER" = first ]; then
      # Confirm the shell still holds the kernel flock on .install-lock after perl exited.
      # install.sh ignores elan uninstall's exit status, so record a positive marker only on
      # the exact lock-contention exit code (75) rather than relying on `exit 1`.
      rc=0
      /usr/bin/perl -MFcntl=:flock -MErrno -e 'open(my $fh, "<", $ARGV[0]) or exit 2; exit(0) if flock($fh, LOCK_EX | LOCK_NB); exit(($!{EWOULDBLOCK} || $!{EAGAIN}) ? 75 : 3);' "$LEAP_HOME/.install-lock" || rc=$?
      if [ "$rc" = 75 ]; then
        touch "$HOME/first-lock-held"
      else
        echo "unexpected perl flock probe exit code: $rc" > "$HOME/lock-probe-err"
      fi
      i=0
      while [ ! -e "$HOME/second-started" ] && [ "$i" -lt 200 ]; do
        sleep 0.05
        i=$((i + 1))
      done
      if [ -e "$HOME/second-started" ]; then
        touch "$HOME/first-reached-rendezvous"
      fi
      # Give the second installer time to reach the lock and block; it must not enter elan yet.
      sleep 0.4
      if [ -e "$HOME/second" ]; then
        touch "$HOME/overlap-detected"
      fi
    fi
    ;;
  link) ln -s "$4" "$HOME/elan-link" ;;
esac
STUB
  chmod +x "$tmp/bin/elan"
  ORDER=first sh "$installer" "$old" > "$tmp/first.log" 2>&1 &
  first=$!
  i=0
  while [ ! -e "$HOME/first" ] && [ "$i" -lt 200 ]; do
    sleep 0.05
    i=$((i + 1))
  done
  ORDER=second sh "$installer" "$new" > "$tmp/second.log" 2>&1 &
  second=$!
  touch "$HOME/second-started"
  status=0
  wait "$first" || status=1
  wait "$second" || status=1
  if [ "$status" != 0 ] ||
     [ ! -e "$HOME/first-lock-held" ] ||
     [ ! -e "$HOME/first-reached-rendezvous" ] ||
     [ ! -e "$HOME/second" ] ||
     [ -e "$HOME/overlap-detected" ] ||
     [ "$(readlink "$HOME/elan-link")" != "$LEAP_HOME/front" ] ||
     [ "$(basename "$(readlink "$LEAP_HOME/current")")" != "$new" ]; then
    cat "$tmp/first.log" "$tmp/second.log" >&2
    [ -e "$HOME/lock-probe-err" ] && cat "$HOME/lock-probe-err" >&2
    echo "concurrent installers failed lock/rendezvous/serialization check" >&2
    failed=1
  fi
  exit "$failed"
fi

# Hold the first installer between elan uninstall and link. Start the second
# and release the first when the second reaches the lock or enters elan.
# Without serialization both uninstall before either links, so one link fails.
cat > "$tmp/bin/flock" <<'STUB'
#!/bin/sh
if [ "$ORDER" = second ]; then touch "$HOME/second"; fi
exec /usr/bin/flock "$@"
STUB
cat > "$tmp/bin/elan" <<'STUB'
#!/bin/sh
set -eu
case $2 in
  uninstall)
    rm -f "$HOME/elan-link"
    touch "$HOME/$ORDER"
    if [ "$ORDER" = first ]; then
      timeout 15 sh -c 'until test -e "$HOME/second"; do sleep 0.02; done'
    fi
    ;;
  link) ln -sT "$4" "$HOME/elan-link" ;;
esac
STUB
chmod +x "$tmp/bin/"*
ORDER=first sh "$installer" "$old" > "$tmp/first.log" 2>&1 &
first=$!
timeout 15 sh -c 'until test -e "$HOME/first"; do sleep 0.02; done'
ORDER=second sh "$installer" "$new" > "$tmp/second.log" 2>&1 &
second=$!
status=0
wait "$first" || status=1
wait "$second" || status=1
if [ "$status" != 0 ] || [ "$(readlink "$HOME/elan-link")" != "$LEAP_HOME/front" ] ||
   [ "$(basename "$(readlink "$LEAP_HOME/current")")" != "$new" ]; then
  cat "$tmp/first.log" "$tmp/second.log" >&2
  echo "concurrent installers did not both finish with the newer line selected" >&2
  failed=1
fi
exit "$failed"
