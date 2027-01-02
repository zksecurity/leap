#!/usr/bin/env bash
# release/cache-dependency.sh TAG LEAN NAME URL REV SUBDIR OUT: the binary cache archive of package NAME at commit REV
# of the git repository URL (its package directory SUBDIR there, `.` for the root), a dependency of a package of
# release/cached-packages.txt (release/cache-package.sh's OUT/dependencies.tsv), for the published release TAG and Lean
# version LEAN (listed together in release/tags.txt), into OUT/LEAN/FORMAT/ as cache-package.sh writes its archive: TAG
# installed into a HOME of its own, a workspace that requires NAME at REV alone, so that NAME's own code alone runs and
# NAME's own manifest pins the packages it depends on (the packages its archive's key names), every module of `@NAME`
# built, by leap and then by stock Lean (release/cache-stock-build.sh), and NAME's modules packed (`leap cache pack OUT/LEAN NAME`). Fails with exit status 4, NAME's failure, when
# the workspace resolves a package NAME depends on at another revision than NAME's own manifest pins, or when it does
# not build or pack or the pack leaves out a module as path-dependent; any other failure exits 1. When the server has
# the archive already, nothing is built.
set -euo pipefail
tag=$1 lean=$2 name=$3 url=$4 rev=$5 subdir=$6
out=$(python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$7")
here=$(cd "$(dirname "$0")" && pwd)
awk -v t="$tag" -v l="$lean" '$1 == t && $2 == l {found=1} END {exit !found}' "$here/tags.txt" ||
  { echo "release/cache-dependency.sh: $tag for Lean $lean is not in release/tags.txt" >&2; exit 1; }
[[ $name =~ ^[A-Za-z0-9_.-]+$ && $url =~ ^https://[A-Za-z0-9./_-]+$ && $rev =~ ^[0-9a-f]{40}$ && $subdir =~ ^[A-Za-z0-9._/-]+$ && $subdir != *..* ]] ||
  { echo "release/cache-dependency.sh: not a package name, git URL, commit and directory: $name $url $rev $subdir" >&2; exit 1; }
[ ! -e "$out" ] || { echo "release/cache-dependency.sh: $out exists" >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export HOME=$work/home ELAN_HOME=$work/home/.elan
mkdir -p "$HOME" "$out"
log=$out/$name.log
sh "$here/../install.sh" "$tag" > "$log" 2>&1 || { tail -20 "$log" >&2; exit 1; }
leap=$HOME/.leap/bin/leap lake=$HOME/.leap/front/bin/lake
dir=$work/workspace
mkdir -p "$dir"
echo "leanprover/lean4:v$lean" > "$dir/lean-toolchain"
{
  printf 'name = "cache"\n\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' "$name" "$url" "$rev"
  [ "$subdir" = . ] || printf 'subDir = "%s"\n' "$subdir"
} > "$dir/lakefile.toml"
(cd "$dir" && MATHLIB_NO_CACHE_ON_UPDATE=1 "$lake" update) >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name at $rev did not resolve ($log)" >&2; exit 1; }
# The packages NAME depends on, as the workspace resolved them, are those NAME's own manifest pins: the ones its key names.
python3 - "$dir/lake-manifest.json" "$dir/.lake/packages/$name/$subdir/lake-manifest.json" "$name" <<'PY' >> "$log" 2>&1 ||
import json, os, sys
resolved = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[1]))["packages"] if p["name"] != sys.argv[3]}
own = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[2]))["packages"]} if os.path.exists(sys.argv[2]) else {}
wrong = sorted(n for n in resolved if own.get(n) != resolved[n])
if wrong:
    sys.exit(f"resolved at other revisions than {sys.argv[3]}'s manifest pins: {', '.join(wrong)}")
PY
  { echo "release/cache-dependency.sh: $name's dependencies resolve to other revisions than its manifest pins ($log)" >&2; exit 4; }
archive=$(cd "$dir" && "$leap" cache key | awk -v n="$name" '$1 == n {print $2}')
[ -n "$archive" ] || { echo "release/cache-dependency.sh: the workspace has no archive of $name ($log)" >&2; exit 4; }
# What the server has once the package is published: its manifest, or for a release before manifests its archive's
# .sha256, which release/cache-publish.sh no longer publishes: such a release's cache is what the server has.
case $archive in */manifests/*.json.zst) published=$archive legacy= ;; *) published=$archive.sha256 legacy=1 ;; esac
served=$(curl -sI -o /dev/null -w '%{http_code}' "https://leap.mitscha-baude.at/cache/$lean/$published" || true)
case $served in
  200) echo "release/cache-dependency.sh: $name at $rev for $tag is cached already ($lean/$archive)"; exit 0 ;;
  404) [ -z "$legacy" ] || { echo "release/cache-dependency.sh: $tag predates manifests, and release/cache-publish.sh adds nothing to such a release's cache: $name is not built ($lean/$archive)"; exit 0; } ;;
  *) echo "release/cache-dependency.sh: the server answered ${served:-nothing} for $lean/$published" >&2; exit 1 ;;
esac
start=$SECONDS
(cd "$dir" && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name did not build with $tag ($log)" >&2; exit 4; }
# Up to leap 0.16 again at a path one character longer, the packages' sources without any build, as cache-package.sh does.
if [ "$(printf '%s\n' "${tag##*-}" 0.16 | sort -V | tail -n 1)" = 0.16 ]; then
  mkdir "${dir}2"
  COPYFILE_DISABLE=1 tar -C "$dir" --exclude=./.lake/build --exclude='./.lake/packages/*/.lake' -cf - . | tar -C "${dir}2" -xf -
  dir=${dir}2
  (cd "$dir" && "$leap" build "@$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: $name did not build again ($log)" >&2; exit 4; }
fi
# leap up to 0.14 keeps a module to its path for reading its package's files by absolute paths, which later ones compare.
if [ "$(printf '%s\n' "${tag##*-}" 0.14 | sort -V | tail -n 1)" = 0.14 ]; then
  python3 -B "$here/cache-portable.py" "$HOME/.cache/leap" "$name" "${dir%2}" "$dir" >> "$log" 2>&1 ||
    { echo "release/cache-dependency.sh: comparing the two builds of $name failed ($log)" >&2; exit 4; }
fi
# Stock's builds beside leap's, as cache-package.sh has them.
if [ "$(printf '%s\n' "${tag##*-}" 0.20 | sort -V | tail -n 1)" != 0.20 ]; then
  "$here/cache-stock-build.sh" "$dir" "$name" >> "$log" 2>&1 || echo "release/cache-dependency.sh: stock Lean did not build $name: its archive records less of stock's builds ($log)" >&2
fi
mkdir -p "$out/$lean"
(cd "$dir" && "$leap" cache pack "$out/$lean" "$name") >> "$log" 2>&1 || { echo "release/cache-dependency.sh: packing $name failed ($log)" >&2; exit 4; }
omitted=$(sed -n 's/.*, \([0-9][0-9]*\) path-dependent omitted.*/\1/p' "$log" | tail -1)
# A module left out here is one a user's leap lacks of the listed package's set, whose snapshot it then refuses.
[ "${omitted:-0}" = 0 ] || { echo "release/cache-dependency.sh: $name's cache leaves out $omitted modules ($log):" >&2
  grep -E '^left out as path-dependent|^release/cache-portable.py: .* stays at its path: ' "$log" >&2 || true; exit 4; }
[ -e "$out/$lean/$published" ] || { echo "release/cache-dependency.sh: the pack wrote no $archive ($log)" >&2; exit 4; }
recorded=$(sed -n "s/^$name: stock's builds of \(.*\) modules recorded$/, stock's builds of \1 modules recorded/p" "$log" | tail -1)
echo "release/cache-dependency.sh: $name at $rev for $tag built and packed in $((SECONDS - start)) s: $lean/$archive$recorded"
