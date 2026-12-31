#!/bin/sh
# install.sh [TAG]: install leap, the release TAG (the latest one by default), into $LEAP_HOME (~/.leap):
#   curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
#   curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- 4.36-0.8
# A release is a leap toolchain for one Lean version, published as the GitHub Release TAG of zksecurity/leap. The
# repository's release/tags.txt lists each release and its Lean version (LEAN, e.g. 4.36.0), and release/versions.txt
# names the latest release, that of the default Lean version. It downloads
# the release's tarball, checks it against the release's SHA256SUMS, unpacks it into $LEAP_HOME/toolchains/LEAN/TAG, makes
# it $LEAP_HOME/current when LEAN is the newest line installed, and links its toolchain set where leap reads it
# (~/.cache/leap/toolchains/leanprover--lean4---vLEAN). It installs the version-free front (leap-launch) as
# $LEAP_HOME/bin/leap, which runs each project's Lean version's toolchain, and links it as the `lean`, `lake`, `leanchecker` and `leap` of
# $LEAP_HOME/front/bin; puts $LEAP_HOME/bin on PATH in new shells (the user's POSIX shell profiles, and fish's conf.d),
# and, with elan installed, links $LEAP_HOME/front as the elan toolchain `leap`. Then `leap build` in a project on a
# Lean version leap has builds it, as `lake build` does. Releases an earlier install put
# in $LEAP_HOME/releases/TAG (all of Lean 4.35.0) move to $LEAP_HOME/toolchains/4.35.0/TAG.
# The repository's files are read at LEAP_RELEASE_URL (its main branch on raw.githubusercontent.com) and the releases'
# files at LEAP_DOWNLOAD_URL/TAG (GitHub's release downloads). LEAP_GITHUB_TOKEN, a GitHub token that can read
# zksecurity/leap, authorizes every request, and the release files then come through GitHub's API: a private
# repository's releases have no public download URL.
# leap needs Linux (x86_64 with AVX2 / x86-64-v3, or aarch64) or macOS (Apple silicon), git, a C compiler (`cc`, for projects with C code) and `nm`.
set -eu
repo=${LEAP_RELEASE_URL:-https://raw.githubusercontent.com/zksecurity/leap/main}
download=${LEAP_DOWNLOAD_URL:-https://github.com/zksecurity/leap/releases/download}
home=${LEAP_HOME:-$HOME/.leap}

fail() { echo "install.sh: $*" >&2; exit 1; }
os=$(uname -s)
arch=$(uname -m)
case "$os-$arch" in
  Linux-x86_64)
    grep -qw avx2 /proc/cpuinfo || fail "leap needs a CPU with AVX2 (x86-64-v3)"
    platform=linux-x86_64
    ;;
  Linux-aarch64)
    platform=linux-aarch64
    ;;
  Darwin-arm64)
    platform=darwin-aarch64
    ;;
  *)
    fail "leap runs on Linux (x86_64, aarch64) and macOS (Apple silicon) only, not on $os $arch"
    ;;
esac
for tool in curl tar git cc nm; do
  command -v "$tool" > /dev/null || fail "leap needs $tool; install it first"
done
if [ "$os" = Darwin ]; then
  xcode-select -p > /dev/null 2>&1 || fail "leap needs Xcode Command Line Tools; run \`xcode-select --install\` first"
fi
if command -v sha256sum > /dev/null; then
  hash_tool=sha256sum
elif command -v shasum > /dev/null; then
  hash_tool=shasum
else
  fail "leap needs sha256sum or shasum; install it first"
fi
if [ "$os" = Linux ]; then
  command -v flock > /dev/null || fail "leap needs flock; install it first"
fi
replace() {
  if [ "$os" = Linux ]; then
    mv -fT "$1" "$2"
  else
    /usr/bin/perl -e 'rename($ARGV[0], $ARGV[1]) or die "$!\n"' "$1" "$2"
  fi
}

# get URL FILE CURL_ARGS...: URL into FILE (- for stdout), with LEAP_GITHUB_TOKEN's authorization when it is set (the
# header goes through stdin, not the command line).
get() {
  get_url=$1 get_out=$2
  shift 2
  { [ -z "${LEAP_GITHUB_TOKEN:-}" ] || printf 'Authorization: Bearer %s\n' "$LEAP_GITHUB_TOKEN"; } |
    curl -fL -H @- "$@" -o "$get_out" "$get_url"
}
# asset NAME FILE CURL_ARGS...: release $tag's file NAME into FILE.
asset() {
  asset_name=$1 asset_out=$2
  shift 2
  if [ -n "${LEAP_GITHUB_TOKEN:-}" ]; then
    asset_url=$(get "https://api.github.com/repos/zksecurity/leap/releases/tags/$tag" - -sS | awk -v n="\"name\": \"$asset_name\"," '
      /"url": "https:\/\/api\.github\.com\/repos\/[^"]*\/releases\/assets\/[0-9]+"/ {u = $2}
      index($0, n) && u != "" && !found {gsub(/[",]/, "", u); print u; found = 1}')
    [ -n "$asset_url" ] || fail "release $tag has no $asset_name on GitHub"
    set -- -H 'Accept: application/octet-stream' "$@"
  else
    asset_url=$download/$tag/$asset_name
  fi
  get "$asset_url" "$asset_out" "$@" || fail "could not download $asset_name of leap $tag"
}

tags=$(get "$repo/release/tags.txt" - -sS) || fail "could not read the list of releases, $repo/release/tags.txt"
if [ -n "${1:-}" ]; then
  tag=$1
else
  versions=$(get "$repo/release/versions.txt" - -sS) || fail "could not read the list of Lean versions, $repo/release/versions.txt"
  tag=$(printf '%s\n' "$versions" | awk '$3 == "default" || $3 == "active" {print $2}')
fi
case $tag in v[0-9]* | [0-9]*.*-[0-9]*.*) ;; *) fail "not a release tag: $tag" ;; esac
leans=$(printf '%s\n' "$tags" | awk -v t="$tag" '$1 == t {print $2}' | sort -V)
[ -n "$leans" ] || fail "no release $tag in $repo/release/tags.txt"
lean=$(printf '%s\n' "$leans" | tail -n 1)
name=leap-$tag-$platform
# Stage on the installation filesystem. The temporary directory is private,
# executable even with a noexec /tmp, and invisible to the toolchain selector.
mkdir -p "$home"
tmp=$(mktemp -d "$home/.install.XXXXXXXX")
link_stage=
cleanup() {
  if [ -n "$link_stage" ]; then rm -rf "$link_stage"; fi
  if [ -d "$tmp/old" ] && [ ! -e "$dir" ]; then
    replace "$tmp/old" "$dir" || { echo "install.sh: previous release saved in $tmp/old" >&2; return 1; }
  fi
  rm -rf "$tmp"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
asset SHA256SUMS "$tmp/SHA256SUMS" -sS
unpack=leap-unpack-$tag-$platform
# A release offers exactly one archive for this platform. Older releases
# have gzip alone. A partial zstd listing must never select gzip.
archive=$(awk -v n="$name" -v u="$unpack" '
  $2 == n ".tar.gz" { gz++ }
  $2 == n ".tar.zst" { zst++ }
  $2 == u { decoder++ }
  END {
    if (gz == 1 && !zst && !decoder) print n ".tar.gz"
    else if (!gz && zst == 1 && decoder == 1) print n ".tar.zst"
    else exit 1
  }' "$tmp/SHA256SUMS") || fail "leap $tag has no complete build for $platform"

checked_asset() {
  awk -v n="$1" '$2 == n && NF == 2 && length($1) == 64 && $1 ~ /^[[:xdigit:]]+$/ {print $1 "  " n}' \
    "$tmp/SHA256SUMS" > "$tmp/sum"
  [ -s "$tmp/sum" ] || fail "missing checksum for $1"
  asset "$1" "$tmp/$1" --progress-bar
  if [ "$hash_tool" = sha256sum ]; then
    (cd "$tmp" && sha256sum -c --quiet sum) || fail "$1 does not match the release's SHA256SUMS"
  else
    expected=$(awk '{print $1}' "$tmp/sum")
    actual=$(shasum -a 256 "$tmp/$1" | awk '{print $1}')
    [ "$actual" = "$expected" ] || fail "$1 does not match the release's SHA256SUMS"
  fi
}

echo "Downloading leap $tag"
checked_asset "$archive"
mkdir "$tmp/stage"
case $archive in
  *.tar.zst)
    checked_asset "$unpack"
    chmod 700 "$tmp/$unpack"
    "$tmp/$unpack" "$tmp/$archive" "$tmp/stage"
    ;;
  *.tar.gz) tar -C "$tmp/stage" -xzf "$tmp/$archive" ;;
esac
staged=$tmp/stage/$name
[ -x "$staged/bin/leap" ] && [ -x "$staged/bin/leap-launch" ] && [ -d "$staged/toolchain" ] ||
  fail "incomplete toolchain in $archive"

# Stage the toolchain link on the cache filesystem, which may be separate
# from LEAP_HOME. An unwritable cache must fail before any release changes.
dir=$home/toolchains/$lean/$tag
links=$HOME/.cache/leap/toolchains
mkdir -p "$links"
link_stage=$(mktemp -d "$links/.install.XXXXXXXX")
for patch in $leans; do
  ln -s "$home/toolchains/$patch/$tag/toolchain" "$link_stage/$patch"
done

# Serialize the release choice, replacement and elan registration. The front
# may hold .toolchain-install.lock while it invokes this installer.
exec 8>"$home/.install-lock"
if [ "$os" = Linux ]; then
  flock -x 8
else
  /usr/bin/perl -MFcntl=:flock -e 'open(my $fh, ">&=", 8) or die "$!\n"; flock($fh, LOCK_EX) or die "$!\n";'
fi

# An earlier install's releases (releases/TAG, before the layout named the Lean version: all Lean 4.35.0) move to
# toolchains/4.35.0/TAG, with current and the toolchain link following them. Only a whole release moves, and never over
# one there already: an older leap left running by `leap update` may write a stub releases/TAG back after the move.
if [ -d "$home/releases" ]; then
  mkdir -p "$home/toolchains/4.35.0"
  for old in "$home"/releases/v*; do
    [ -d "$old" ] || continue
    if [ -x "$old/bin/leap" ] && [ ! -e "$home/toolchains/4.35.0/${old##*/}" ]; then
      mv "$old" "$home/toolchains/4.35.0/${old##*/}"
    else
      rm -rf "$old"
    fi
  done
  case $(readlink "$home/current" 2> /dev/null) in
    releases/*) ln -sfn "toolchains/4.35.0/$(readlink "$home/current" | cut -d/ -f2)" "$home/current"
      ln -sfn "$home/current/toolchain" "$HOME/.cache/leap/toolchains/leanprover--lean4---v4.35.0" ;;
  esac
  rm -rf "$home/releases"
fi

mkdir -p "$home/toolchains/$lean" "$home/bin"
# Prepare the launcher and links before changing the installed release.
# current follows the newest Lean line, even when installing an older one.
current_lean=$(readlink "$home/current" 2> /dev/null | cut -d/ -f2)
front=$home/current/bin/leap-launch
if [ -z "$current_lean" ] || [ "$(printf '%s\n%s\n' "$current_lean" "$lean" | sort -V | tail -n 1)" = "$lean" ]; then
  front=$staged/bin/leap-launch
  ln -s "toolchains/$lean/$tag" "$tmp/current"
fi
cp "$front" "$tmp/leap"
chmod 755 "$tmp/leap"

# A reinstall holds the old directory's lock until the replacement is in place.
if [ -L "$dir" ]; then
  rm -f "$dir"
  replace "$staged" "$dir"
elif [ -d "$dir" ]; then
  if [ "$os" = Linux ]; then
    (
      flock -xn 9 || fail "$dir is in use; retry after its commands finish"
      replace "$dir" "$tmp/old"
      replace "$staged" "$dir"
    ) 9< "$dir"
  else
    /usr/bin/perl -MFcntl=:DEFAULT,:flock -e '
      my ($dir, $old, $staged) = @ARGV;
      sysopen(my $fh, $dir, O_RDONLY) or die "open $dir: $!\n";
      flock($fh, LOCK_EX | LOCK_NB) or exit 75;
      rename($dir, $old) or die "rename $dir -> $old: $!\n";
      rename($staged, $dir) or die "rename $staged -> $dir: $!\n";
    ' "$dir" "$tmp/old" "$staged" || {
      status=$?
      [ "$status" -eq 75 ] && fail "$dir is in use; retry after its commands finish"
      exit "$status"
    }
  fi
else
  replace "$staged" "$dir"
fi
# Older patch versions of a multi-patch release link into the newest patch's directory so one unpack serves all of them.
for patch in $leans; do
  [ "$patch" = "$lean" ] && continue
  mkdir -p "$home/toolchains/$patch"
  link=$home/toolchains/$patch/$tag
  ln -s "../$lean/$tag" "$tmp/patch-$patch"
  if [ -d "$link" ] && [ ! -L "$link" ]; then
    if [ "$os" = Linux ]; then
      (
        flock -xn 9 || fail "$link is in use; retry after its commands finish"
        rm -rf "$link"
      ) 9< "$link"
    else
      /usr/bin/perl -MFcntl=:DEFAULT,:flock -e '
        sysopen(my $fh, $ARGV[0], O_RDONLY) or die "open $ARGV[0]: $!\n";
        flock($fh, LOCK_EX | LOCK_NB) or exit 75;
        if (system("rm", "-rf", "--", $ARGV[0]) != 0) {
          warn "install.sh: failed to remove $ARGV[0]\n";
          exit 1;
        }
      ' "$link" || {
        status=$?
        [ "$status" -eq 75 ] && fail "$link is in use; retry after its commands finish"
        exit "$status"
      }
    fi
  fi
  replace "$tmp/patch-$patch" "$link"
done
if [ -L "$tmp/current" ]; then
  replace "$tmp/current" "$home/current"
fi
for patch in $leans; do
  replace "$link_stage/$patch" "$links/leanprover--lean4---v$patch"
done
replace "$tmp/leap" "$home/bin/leap"
mkdir -p "$home/front/bin"
if [ -f "$dir/commands.txt" ]; then
  while IFS= read -r command; do
    case $command in ''|'#'*) continue ;; esac
    ln -sfn ../../bin/leap "$home/front/bin/$command"
  done < "$dir/commands.txt"
else
  for command in leap lean lake; do
    ln -sfn ../../bin/leap "$home/front/bin/$command"
  done
fi

# leap's bin on PATH in new shells: a line in each POSIX shell profile the user has (~/.profile, or ~/.zprofile when
# SHELL is zsh, only when there is no other profile and no fish), and fish's own conf.d file when fish is the login
# shell or configured. A shell can read several profiles or inherit PATH, so match the literal directory first.
bin="'$(printf '%s\n' "$home/bin" | sed "s/'/'\\\\''/g")'"
line=$(printf 'case :${PATH-}: in *:%s:*) ;; *) export PATH=%s"${PATH:+:$PATH}" ;; esac' "$bin" "$bin")
old_line="export PATH=\"$home/bin:\$PATH\""
changed=
for profile in "$HOME/.bash_profile" "$HOME/.bashrc" "$HOME/.zprofile" "$HOME/.zshrc" "$HOME/.profile"; do
  [ -e "$profile" ] || continue
  grep -qxF -e "$line" -e "$old_line" "$profile" || printf '\n# leap\n%s\n' "$line" >> "$profile"
  changed="$changed ~/${profile#"$HOME/"}"
done
fish=
case ${SHELL:-} in *fish) fish=1 ;; esac
[ -d "$HOME/.config/fish" ] && fish=1
if [ -n "$fish" ]; then
  mkdir -p "$HOME/.config/fish/conf.d"
  printf '# leap\nfish_add_path %s\n' "$home/bin" > "$HOME/.config/fish/conf.d/leap.fish"
  changed="$changed ~/.config/fish/conf.d/leap.fish"
fi
if [ -z "$changed" ]; then
  case ${SHELL:-} in
    *zsh)
      printf '\n# leap\n%s\n' "$line" >> "$HOME/.zprofile"
      changed=" ~/.zprofile"
      ;;
    *)
      printf '\n# leap\n%s\n' "$line" >> "$HOME/.profile"
      changed=" ~/.profile"
      ;;
  esac
fi
case ${SHELL:-} in *fish) now="fish_add_path $home/bin" ;; *) now=$line ;; esac

# The front is an elan toolchain: linked as `leap`, so that editors run leap's language server, of the project's Lean
# version, in a project whose active elan toolchain is `leap`.
# `leap update` runs this under leap's launcher, whose ELAN_HOME is the release's own elan directory (for Lake): the
# user's elan is the one outside $LEAP_HOME.
case ${ELAN_HOME:-} in "$home"/*) unset ELAN_HOME ;; esac
elan=$(command -v elan 2> /dev/null || true)
if [ -z "$elan" ] && [ -x "${ELAN_HOME:-$HOME/.elan}/bin/elan" ]; then
  elan="${ELAN_HOME:-$HOME/.elan}/bin/elan"
fi
if [ -n "$elan" ]; then
  # An earlier install's link (an upgrade, a re-run) is replaced: elan refuses to link over one.
  "$elan" toolchain uninstall leap > /dev/null 2>&1 || true
  "$elan" toolchain link leap "$home/front" > /dev/null
  echo "Linked it as the elan toolchain \`leap\`: \`elan override set leap\` in a project makes its editor use leap."
fi
exec 8>&-
if [ -x "$dir/bin/leap-elab" ] && [ -f "$dir/toolchain/modules.txt" ]; then
  LEAP_TOOLCHAIN="$dir/toolchain" "$dir/bin/leap-elab" prewarm-pack "$dir/toolchain" > /dev/null 2>&1 || true
fi
echo "Installed leap $tag in $dir: \`leap build\` in a Lean $lean project builds it."
echo "Added leap to PATH for new shells in$changed; for this shell, run: $now"
