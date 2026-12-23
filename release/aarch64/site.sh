#!/usr/bin/env bash
# release/aarch64/site.sh RELEASE SITE: the release build RELEASE (release/build.sh's output) as a release site at SITE,
# laid out as install.sh reads it (SITE/release/tags.txt, SITE/download/TAG/), so that the binary cache's scripts
# (release/cache-package.sh, release/cache-dependency.sh) install it before it is published. Prints the TAG it has there,
# X.Y-999.0, which no release has and which those scripts take for a newer one than all; the checkout's release/tags.txt lists it too, for those scripts.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
release=$(realpath "$1") site=$(realpath -m "$2")
(cd "$release" && sha256sum -c --quiet SHA256SUMS)
field() { python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$release/metadata.json" "$1"; }
revision=$(field revision) platform=$(field platform) lean=$(field toolchain | sed 's/^leanprover\/lean4:v//')
tag=${lean%.*}-999.0
from=leap-${revision:0:10}-$platform name=leap-$tag-$platform
mkdir -p "$site/release" "$site/download/$tag"
work=$(mktemp -d -p "$site")
tar -C "$work" -xzf "$release/$from.tar.gz"
mv "$work/$from" "$work/$name"
tar -C "$work" -I 'gzip -1' -cf "$site/download/$tag/$name.tar.gz" "$name"
rm -rf "$work"
(cd "$site/download/$tag" && sha256sum "$name.tar.gz" > SHA256SUMS)
echo "$tag $lean" > "$site/release/tags.txt"
echo "$tag $lean" >> "$here/../tags.txt"
echo "$tag"
