#!/usr/bin/env bash
# release/publish.sh DIST ROOT: publish the release that release/build.sh made in DIST into the web root ROOT, by the
# Lean version it builds (LEAN, e.g. 4.35.0, from its metadata's toolchain): ROOT/releases/LEAN/TAG/ (the tarball,
# SHA256SUMS, metadata.json, and build.json, the record of how its binaries were built, which release/build.sh writes),
# its binary cache into ROOT/cache/LEAN/FORMAT/ (release/cache.sh's DIST/cache), the
# indexes: ROOT/tags.txt (each published tag and its Lean version), ROOT/versions.txt (each Lean version, its newest
# tag and its status: `active` for the newest tag's Lean version, `maintenance` for the others) and ROOT/latest (the
# newest tag, by version order), then the site's own files (release/site.sh). A tag's files never change: publishing a published tag checks that they are the same,
# and refreshes the site's files.
set -euo pipefail
dist=$(realpath "$1")
root=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
lean=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].removeprefix("leanprover/lean4:v"))' "$dist/metadata.json")
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] || { echo "release/publish.sh: not a Lean version: $lean" >&2; exit 1; }
rel=$root/releases/$lean
name=leap-$tag-linux-x86_64
(cd "$dist" && sha256sum -c --quiet SHA256SUMS)
if [ -e "$rel/$tag" ]; then
  # A tag published before build.json existed has none on either side.
  cmp -s "$dist/SHA256SUMS" "$rel/$tag/SHA256SUMS" && cmp -s "$dist/metadata.json" "$rel/$tag/metadata.json" &&
    { [ ! -e "$dist/build.json" ] && [ ! -e "$rel/$tag/build.json" ] || cmp -s "$dist/build.json" "$rel/$tag/build.json"; } ||
    { echo "release/publish.sh: $tag is published with other files" >&2; exit 1; }
else
  mkdir -p "$rel"
  chmod a+rX "$root/releases" "$rel"
  rm -rf "$rel/$tag.tmp"
  mkdir "$rel/$tag.tmp"
  cp "$dist/$name.tar.gz" "$dist/SHA256SUMS" "$dist/metadata.json" "$dist/build.json" "$rel/$tag.tmp/"
  chmod -R a+rX "$rel/$tag.tmp"
  mv "$rel/$tag.tmp" "$rel/$tag"
fi

# The release's binary cache (release/cache.sh's DIST/cache/FORMAT/KEY.tar.zst and .sha256) into ROOT/cache/LEAN/FORMAT/,
# each archive checked, written beside its place and renamed into it, its .sha256 last (the client reads an archive
# only with it). A key published already stays as it is. ROOT/cache/LEAN/FORMAT/index.txt lists the keys.
for dir in "$dist"/cache/*/; do
  [ -d "$dir" ] || continue
  format=$lean/$(basename "$dir")
  mkdir -p "$root/cache/$format"
  chmod a+rX "$root/cache/$lean"
  for sum in "$dir"*.tar.zst.sha256; do
    [ -e "$sum" ] || continue
    archive=${sum%.sha256}
    key=$(basename "$archive" .tar.zst)
    [ ! -e "$root/cache/$format/$key.tar.zst.sha256" ] || continue
    (cd "$dir" && sha256sum -c --quiet "$(basename "$sum")")
    cp "$archive" "$root/cache/$format/$key.tar.zst.tmp" && chmod 644 "$root/cache/$format/$key.tar.zst.tmp"
    mv "$root/cache/$format/$key.tar.zst.tmp" "$root/cache/$format/$key.tar.zst"
    cp "$sum" "$root/cache/$format/$key.tar.zst.sha256.tmp" && chmod 644 "$root/cache/$format/$key.tar.zst.sha256.tmp"
    mv "$root/cache/$format/$key.tar.zst.sha256.tmp" "$root/cache/$format/$key.tar.zst.sha256"
  done
  (cd "$root/cache/$format" && ls | sed -n 's/\.tar\.zst\.sha256$//p' | sort) > "$root/cache/$format/index.txt.tmp"
  chmod 644 "$root/cache/$format/index.txt.tmp" && mv "$root/cache/$format/index.txt.tmp" "$root/cache/$format/index.txt"
done

put() { chmod 644 "$root/$1.tmp" && mv "$root/$1.tmp" "$root/$1"; }
# The indexes, from the published releases (ROOT/releases/LEAN/TAG).
(cd "$root/releases" && for d in */v[0-9]*/; do d=${d%/}; [[ $d == *.tmp ]] || echo "${d#*/} ${d%%/*}"; done) | sort -V > "$root/tags.txt.tmp" && put tags.txt
tail -1 "$root/tags.txt" | cut -d' ' -f1 > "$root/latest.tmp" && put latest
active=$(tail -1 "$root/tags.txt" | cut -d' ' -f2)
awk '{newest[$2] = $1} END {for (v in newest) print v, newest[v]}' "$root/tags.txt" | sort -V |
  awk -v active="$active" '{print $1, $2, ($1 == active ? "active" : "maintenance")}' > "$root/versions.txt.tmp" && put versions.txt
bash "$here/site.sh" "$root"
echo "release/publish.sh: $tag published in $root (latest: $(cat "$root/latest"))"
