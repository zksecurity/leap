#!/usr/bin/env bash
# release/test-front.sh LEAP_ELAB: tests install.sh, the version-free front (leap-launch) and leap's `update` and
# `toolchain` commands (LEAP_ELAB, a built leap-elab with leap-launch and leap-unpack beside it) against stub releases at file:// URLs,
# laid out as the repository's files and GitHub's release downloads, in a scratch HOME: an install of the layout before
# the Lean version was in it moving over, each project running its Lean version's newest release, a missing one
# installed on first use, an unsupported one refused, `leap update` and `--prune` across Lean versions, and
# `leap toolchain remove` moving `current`.
set -euo pipefail
elab=$(realpath "$1")
launch=$(dirname "$elab")/leap-launch
[ -x "$launch" ] || { echo "release/test-front.sh: missing leap-launch beside $elab" >&2; exit 1; }
unpack=$(dirname "$elab")/leap-unpack
[ -x "$unpack" ] || { echo "release/test-front.sh: missing leap-unpack beside $elab" >&2; exit 1; }
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/test-unpack.py" "$unpack"
os=$(uname -s)
arch=$(uname -m)
case "$os-$arch" in
  Linux-*) platform=linux-$arch ;;
  Darwin-arm64) platform=darwin-aarch64 ;;
  *) echo "release/test-front.sh: unsupported platform $os-$arch" >&2; exit 1 ;;
esac
sha256_sum() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum "$@"
  else
    shasum -a 256 "$@"
  fi
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
site=$tmp/site
export HOME=$tmp/home LEAP_RELEASE_URL=file://$site LEAP_DOWNLOAD_URL=file://$site/download LEAP_TEST_ELAB=$elab
if [ "$os" = Darwin ]; then
  export PATH=/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin
else
  export PATH=/usr/local/bin:/usr/bin:/bin
fi
unset LEAP_HOME ELAN_HOME ELAN_TOOLCHAIN LEAP_GITHUB_TOKEN
mkdir -p "$site/release" "$site/download" "$HOME"
cp "$here/../install.sh" "$site/"

fail() { echo "release/test-front.sh: $*" >&2; exit 1; }
expect() { [ "$1" = "$2" ] || fail "$3: got '$1', expected '$2'"; }

# A stub release, published and listed: its commands print their name, their release's tag and their arguments;
# `leap`'s `update` and `toolchain` run LEAP_ELAB.
stub() {
  local tag=$1 lean=$2 name=leap-$1-$platform
  local root=$tmp/build/$name dir=$site/download/$tag
  mkdir -p "$root/bin" "$root/toolchain" "$dir"
  cat > "$root/bin/leap" <<'STUB'
#!/usr/bin/env bash
name=${0##*/}
if [ "$name" = leap ]; then
  for arg in "$@"; do
    case $arg in
      update | self-update | toolchain) exec -a leap "$LEAP_TEST_ELAB" "$@" ;;
      -*) ;;
      *) break ;;
    esac
  done
fi
root=$(cd "$(dirname "$0")/.." && pwd -P)
echo "$name ${root##*/} $*"
STUB
  chmod 755 "$root/bin/leap"
  cp "$here/commands.txt" "$root/commands.txt"
  while IFS= read -r command; do
    case $command in ''|'#'*|leap) continue ;; esac
    cp "$root/bin/leap" "$root/bin/$command"
  done < "$here/commands.txt"
  cp "$launch" "$root/bin/leap-launch"
  printf 'debug info for %s\n' "$name" > "$dir/$name.debug"
  if [ "$tag" = 4.35-0.7 ]; then
    cp "$unpack" "$root/bin/leap-unpack"
    cp "$unpack" "$dir/leap-unpack-$tag-$platform"
    COPYFILE_DISABLE=1 tar -C "$tmp/build" -cf - "$name" | zstd -q -o "$dir/$name.tar.zst"
    (cd "$dir" && sha256_sum "$name.tar.zst" "leap-unpack-$tag-$platform" "$name.debug" > SHA256SUMS)
  else
    COPYFILE_DISABLE=1 tar -C "$tmp/build" -czf "$dir/$name.tar.gz" "$name"
    (cd "$dir" && sha256_sum "$name.tar.gz" "$name.debug" > SHA256SUMS)
  fi
  # Neither installation nor update needs to fetch this asset.
  rm "$dir/$name.debug"
  bash "$here/index.sh" "$site/release" "$tag" "$lean"
}
project() { mkdir -p "$tmp/$1/sub" && echo "leanprover/lean4:v$2" > "$tmp/$1/lean-toolchain"; }

active=$(awk '!/^[[:space:]]*(#|$)/ {v = $1} END {print v}' "$here/../leap/lean-meta/lean-patches.tsv")
[ -n "$active" ] || fail "could not read Lean version from leap/lean-meta/lean-patches.tsv"
active_series=${active%.*}

# Multi-patch stub release helper: one tarball listed for two patches of the same X.Y line.
stub_multi() {
  local tag=$1
  shift
  local name=leap-$tag-$platform
  local root=$tmp/build/$name dir=$site/download/$tag
  mkdir -p "$root/bin" "$root/toolchain" "$dir"
  cat > "$root/bin/leap" <<'STUB'
#!/usr/bin/env bash
name=${0##*/}
if [ "$name" = leap ]; then
  for arg in "$@"; do
    case $arg in
      update | self-update | toolchain) exec -a leap "$LEAP_TEST_ELAB" "$@" ;;
      -*) ;;
      *) break ;;
    esac
  done
fi
root=$(cd "$(dirname "$0")/.." && pwd -P)
echo "$name ${root##*/} $*"
STUB
  chmod 755 "$root/bin/leap"
  cp "$here/commands.txt" "$root/commands.txt"
  while IFS= read -r command; do
    case $command in ''|'#'*|leap) continue ;; esac
    cp "$root/bin/leap" "$root/bin/$command"
  done < "$here/commands.txt"
  cp "$launch" "$root/bin/leap-launch"
  COPYFILE_DISABLE=1 tar -C "$tmp/build" -czf "$dir/$name.tar.gz" "$name"
  (cd "$dir" && sha256_sum "$name.tar.gz" > SHA256SUMS)
  bash "$here/index.sh" "$site/release" "$tag" "$@"
}

# Publish the active Lean version first so release/index.sh's active-release check passes on every stub.
stub_multi "$active_series-0.6" "$active_series.0" "$active"
stub v0.1.5 4.35.0
stub 4.35-0.6 4.35.0
# A login zsh reads both profiles. Each also needs to work on its own.
(
  export HOME="$tmp/Example Home" SHELL=/bin/zsh
  export LEAP_HOME="$HOME/Leap's [1]"
  mkdir -p "$HOME"
  touch "$HOME/.zprofile" "$HOME/.zshrc"
  # Leave a previous installer's line alone.
  printf '\n# leap\nexport PATH="%s/bin:$PATH"\n' "$LEAP_HOME" > "$HOME/.profile"
  cp "$HOME/.profile" "$tmp/previous"
  sh "$site/install.sh" 4.35-0.6 > /dev/null
  sh "$site/install.sh" 4.35-0.6 > /dev/null
  cmp "$tmp/previous" "$HOME/.profile"
  shell=sh
  if [ "$os" = Darwin ]; then shell=/bin/zsh; fi
  profiles() { "$shell" -fc 'for file; do . "$HOME/$file"; done; printf "%s" "$PATH"' sh "$@"; }
  expect "$(profiles .zprofile)" "$LEAP_HOME/bin:$PATH" ".zprofile alone"
  expect "$(profiles .zshrc)" "$LEAP_HOME/bin:$PATH" ".zshrc alone"
  expect "$(profiles .zprofile .zshrc)" "$LEAP_HOME/bin:$PATH" "both zsh profiles"
  expect "$(PATH="$PATH:$LEAP_HOME/bin" profiles .zshrc)" "$PATH:$LEAP_HOME/bin" "inherited PATH"
)
bash "$here/test-install-commit.sh" "$site/install.sh" 4.35-0.6 "$active_series-0.6"
project p35 4.35.0
project p_base "$active_series.0"
project p_active "$active"
project p30 4.30.0

# An install of the layout before the Lean version was in it: releases/TAG, bin/leap a link into current.
mkdir -p "$HOME/.leap/releases" "$HOME/.leap/bin" "$HOME/.cache/leap/toolchains"
tar -C "$HOME/.leap/releases" -xzf "$site/download/v0.1.5/leap-v0.1.5-$platform.tar.gz"
mv "$HOME/.leap/releases/leap-v0.1.5-$platform" "$HOME/.leap/releases/v0.1.5"
ln -s releases/v0.1.5 "$HOME/.leap/current"
ln -s ../current/bin/leap "$HOME/.leap/bin/leap"

# Installing the first release under the `<Lean version>-0.<n>` scheme migrates releases/v0.1.5 and installs the front.
sh "$site/install.sh" 4.35-0.6 > /dev/null
leap=$HOME/.leap/bin/leap
[ -f "$leap" ] && [ ! -L "$leap" ] || fail "bin/leap is not the front"
if [ "$os" = Linux ]; then
  [ "$(head -c 4 "$leap" | od -An -c | tr -d ' ')" = '177ELF' ] || fail "bin/leap is not an ELF binary"
else
  [ "$(head -c 4 "$leap" | od -An -tx1 | tr -d ' \n')" = 'cffaedfe' ] || fail "bin/leap is not a Mach-O 64-bit binary"
fi
[ ! -e "$HOME/.leap/releases" ] && [ -x "$HOME/.leap/toolchains/4.35.0/v0.1.5/bin/leap" ] || fail "releases/ did not move"
expect "$(readlink "$HOME/.leap/current")" toolchains/4.35.0/4.35-0.6 "current after the update"
while IFS= read -r command; do
  case $command in ''|'#'*) continue ;; esac
  expect "$(readlink "$HOME/.leap/front/bin/$command")" ../../bin/leap "front/bin/$command"
  expect "$(cd "$tmp/p35" && "$HOME/.leap/front/bin/$command" --probe)" "$command 4.35-0.6 --probe" "$command in a Lean 4.35.0 project"
done < "$here/commands.txt"

# Each project runs its Lean version's newest release, under the name the front is run as.
expect "$(cd "$tmp/p35" && "$leap" build X)" "leap 4.35-0.6 build X" "leap in a Lean 4.35.0 project"
expect "$(cd "$tmp/p35/sub" && "$HOME/.leap/front/bin/lake" serve)" "lake 4.35-0.6 serve" "lake below a Lean 4.35.0 project"
expect "$(cd "$tmp/p35" && "$HOME/.leap/front/bin/lean" --version)" "lean 4.35-0.6 --version" "lean in a Lean 4.35.0 project"
expect "$(cd "$tmp/p35" && "$HOME/.leap/front/bin/leanchecker" --fresh Foo)" "leanchecker 4.35-0.6 --fresh Foo" "leanchecker in a Lean 4.35.0 project"
expect "$(cd "$tmp/p35" && "$HOME/.leap/front/bin/leanchecker" -d ignored Foo)" "leanchecker 4.35-0.6 -d ignored Foo" "leanchecker ignores -d"
expect "$(cd "$tmp" && "$leap" -d p35 build)" "leap 4.35-0.6 -d p35 build" "leap -d"
expect "$(cd "$tmp" && "$leap" -q --dir=p35/sub build)" "leap 4.35-0.6 -q --dir=p35/sub build" "leap --dir="
expect "$(cd "$tmp" && "$leap" --version)" "leap 4.35-0.6 --version" "leap outside a project"

# A Lean version without its toolchain installed: installed on first use. Its line is newer: current moves to it.
expect "$(cd "$tmp/p35" && "$leap" -j 4 -d ../p_active build 2> /dev/null)" "leap $active_series-0.6 -j 4 -d ../p_active build" "first use of Lean $active"
expect "$(readlink "$HOME/.leap/current")" "toolchains/$active/$active_series-0.6" "current after installing Lean $active"
expect "$(readlink "$HOME/.cache/leap/toolchains/leanprover--lean4---v$active")" "$HOME/.leap/toolchains/$active/$active_series-0.6/toolchain" "toolchain link"
if [ "$active" != "$active_series.0" ]; then
  expect "$(readlink "$HOME/.leap/toolchains/$active_series.0/$active_series-0.6")" "../$active/$active_series-0.6" "older patch symlink"
  expect "$(readlink "$HOME/.cache/leap/toolchains/leanprover--lean4---v$active_series.0")" "$HOME/.leap/toolchains/$active_series.0/$active_series-0.6/toolchain" "older patch cache link"
  expect "$(cd "$tmp/p_base" && "$leap" build)" "leap $active_series-0.6 build" "older patch runs shared release"
  # Reinstalling the multi-patch tag keeps both patch directories valid with no dangling links.
  sh "$site/install.sh" "$active_series-0.6" > /dev/null
  expect "$(readlink "$HOME/.leap/toolchains/$active_series.0/$active_series-0.6")" "../$active/$active_series-0.6" "older patch symlink after reinstall"
fi

# A path in lean-toolchain names no Lean version. Both fronts must run current, never the release in the checkout.
project p_path 4.35.0/../../../../p_path
cp -R "$HOME/.leap/toolchains/4.35.0/4.35-0.6" "$tmp/p_path/4.35-0.99"
for command in leap lake; do
  out=$(cd "$tmp" && "$HOME/.leap/front/bin/$command" -d p_path check)
  expect "$out" "$command $active_series-0.6 -d p_path check" "$command ignoring a path in lean-toolchain"
done

# A Lean version leap has no release for: refused with the ones it has.
if out=$(cd "$tmp/p30" && "$leap" build 2>&1); then fail "Lean 4.30.0 was not refused: $out"; fi
case $out in *"leap has no release for Lean 4.30.0: it supports Lean 4.35.0, "*"$active"*) ;; *) fail "refusal: $out" ;; esac

# The version that ELAN_TOOLCHAIN names comes before the directory's, also when leap has none for that; one that leap has no release for, or that
# is no version, leaves the directory's.
named() { (cd "$tmp/$2" && ELAN_TOOLCHAIN=$1 "$HOME/.leap/front/bin/lean" --run X 2> /dev/null); }
expect "$(named "leanprover/lean4:v$active" p30)" "lean $active_series-0.6 --run X" "ELAN_TOOLCHAIN over an unsupported lean-toolchain"
expect "$(named leanprover/lean4:v4.35.0 p_active)" "lean 4.35-0.6 --run X" "ELAN_TOOLCHAIN over another lean-toolchain"
for same in 4.35.0 v4.35.0 4.35.0-leap leanprover/lean4:v4.35.0-leap; do expect "$(named "$same" p_active)" "lean 4.35-0.6 --run X" "ELAN_TOOLCHAIN=$same"; done
for other in leanprover/lean4:v4.30.0 leap ''; do expect "$(named "$other" p35)" "lean 4.35-0.6 --run X" "ELAN_TOOLCHAIN=$other"; done
if out=$(named leanprover/lean4:v4.30.0 p30); then fail "Lean 4.30.0 was not refused: $out"; fi
(
  # Not installed yet: on its first use, as a lean-toolchain's.
  export HOME=$tmp/named
  mkdir "$HOME"
  sh "$site/install.sh" "$active_series-0.6" > /dev/null
  # A release that can't be had is no reason to run the directory's version.
  for file in "download/4.35-0.6/SHA256SUMS" release/versions.txt; do
    mv "$site/$file" "$site/$file.good"
    if out=$(named leanprover/lean4:v4.35.0 p_active); then fail "a failed install of ELAN_TOOLCHAIN's Lean 4.35.0 was ignored: $out"; fi
    expect "$out" "" "a failed install of ELAN_TOOLCHAIN's Lean 4.35.0"
    mv "$site/$file.good" "$site/$file"
  done
  expect "$(named leanprover/lean4:v4.35.0 p30)" "lean 4.35-0.6 --run X" "first use of ELAN_TOOLCHAIN's Lean 4.35.0"
)

# `leap update` updates each installed Lean version; `--prune` keeps the newest of each and current.
stub 4.35-0.7 4.35.0
# Both downloads must verify before the unpacker runs. A refused upgrade
# must leave the existing toolchain and the active line alone.
bad=$site/download/4.35-0.7
refused() {
  if sh "$site/install.sh" 4.35-0.7 > "$tmp/log" 2>&1; then fail "accepted broken release"; fi
  expect "$(cd "$tmp/p35" && "$leap" build)" "leap 4.35-0.6 build" "after failed install"
  [ ! -e "$HOME/.leap/toolchains/4.35.0/4.35-0.7" ] || fail "published a partial install"
  [ ! -e "$tmp/executed" ] || fail "executed a damaged decoder"
  ! compgen -G "$HOME/.leap/.install.*" > /dev/null || fail "left staging files"
}
for file in "$bad/leap-unpack-4.35-0.7-$platform" "$bad/leap-4.35-0.7-$platform.tar.zst"; do
  mv "$file" "$file.good"
  refused
  printf '#!/bin/sh\ntouch "%s"\n' "$tmp/executed" > "$file"
  refused
  mv "$file.good" "$file"
done
cp "$bad/SHA256SUMS" "$tmp/original"
grep -v 'leap-unpack' "$tmp/original" > "$bad/SHA256SUMS"
refused
cat "$tmp/original" "$tmp/original" > "$bad/SHA256SUMS"
refused
mv "$tmp/original" "$bad/SHA256SUMS"
out=$(cd "$tmp/p35" && "$leap" update)
case $out in *"Lean 4.35.0: updated leap from 4.35-0.6 to 4.35-0.7."*"Lean $active: leap is up to date ($active_series-0.6)."*) ;; *) fail "update: $out" ;; esac
expect "$(readlink "$HOME/.leap/current")" "toolchains/$active/$active_series-0.6" "current after the update of Lean 4.35.0"
expect "$(cd "$tmp/p35" && "$leap" build)" "leap 4.35-0.7 build" "leap after the update"
"$leap" update --prune > /dev/null
expect "$(ls "$HOME/.leap/toolchains/4.35.0")" 4.35-0.7 "Lean 4.35.0 after --prune"

# `leap toolchain remove` of current's Lean version moves current to the newest left (promoting shared patch dirs).
out=$("$leap" toolchain list)
case $out in *"Lean 4.35.0: 4.35-0.7"*"Lean $active: $active_series-0.6 (current)"*"Lean $active: $active_series-0.6 (default)"*) ;; *) fail "list: $out" ;; esac
"$leap" toolchain remove "$active" > /dev/null
if [ "$active" != "$active_series.0" ]; then
  expect "$(readlink "$HOME/.leap/current")" "toolchains/$active_series.0/$active_series-0.6" "current promoted to older patch"
  expect "$(cd "$tmp/p_base" && "$leap" build)" "leap $active_series-0.6 build" "older patch still works after removing newer patch"
  "$leap" toolchain remove "$active_series.0" > /dev/null
fi
expect "$(readlink "$HOME/.leap/current")" toolchains/4.35.0/4.35-0.7 "current after removing Lean $active"
expect "$(cd "$tmp" && "$leap" --version)" "leap 4.35-0.7 --version" "leap outside a project after the removal"
if "$leap" toolchain remove 4.35.0 2> /dev/null; then fail "the only Lean version was removed"; fi
# Return to a gzip release, then install the zstd release into a fresh home.
sh "$site/install.sh" 4.35-0.6 > /dev/null
expect "$(cd "$tmp" && "$leap" --version)" "leap 4.35-0.6 --version" "switch to gzip"
HOME=$tmp/fresh sh "$site/install.sh" 4.35-0.7 > /dev/null
expect "$(cd "$tmp" && HOME=$tmp/fresh "$tmp/fresh/.leap/bin/leap" --version)" "leap 4.35-0.7 --version" "fresh install"
echo "release/test-front.sh: ok"
