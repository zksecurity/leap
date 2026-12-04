#!/usr/bin/env bash
# release/site.sh ROOT: the release site's own files from this directory into the web root ROOT: ROOT/install.sh,
# ROOT/CHANGELOG.md, and ROOT/README.md with ROOT/index.html rendering it (pandoc). README.md's sizes are the measured
# release's (ROOT/footprint.json, release/footprint.sh's report on a published release, its tag in tags.txt): @TAG@,
# @COMPRESSED@ (its tarball), @UNPACKED@ (its installation), @DOWNLOAD@ (the binary cache archive a Mathlib project's
# first build downloads) and @CACHE@ (~/.cache/leap after that build), in decimal units.
set -euo pipefail
root=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
# Each site file is written beside its place and renamed into it.
put() { chmod 644 "$root/$1.tmp" && mv "$root/$1.tmp" "$root/$1"; }
cp "$here/install.sh" "$root/install.sh.tmp" && put install.sh
cp "$here/CHANGELOG.md" "$root/CHANGELOG.md.tmp" && put CHANGELOG.md
python3 - "$root" "$here/README.md" > "$root/README.md.tmp" <<'SIZES'
import json, os, sys
root, readme = sys.argv[1:]
f = json.load(open(os.path.join(root, "footprint.json")))
tag = f["tag"]
lean = {t: v for t, v in (line.split() for line in open(os.path.join(root, "tags.txt")))}[tag]
def size(n):
    return f"{n / 1e6:.0f} MB" if n < 1e9 else f"{n / 1e9:.1f} GB"
text = open(readme).read()
for k, v in {
    "@TAG@": tag,
    "@COMPRESSED@": size(os.path.getsize(os.path.join(root, "releases", lean, tag, f"leap-{tag}-linux-x86_64.tar.gz"))),
    "@UNPACKED@": size(f["installBytes"]),
    "@DOWNLOAD@": size(os.path.getsize(os.path.join(root, "cache", lean, f["cacheArchive"]))),
    "@CACHE@": size(f["cacheBytes"]),
}.items():
    assert k in text, f"release/site.sh: README.md has no {k}"
    text = text.replace(k, v)
sys.stdout.write(text)
SIZES
put README.md
pandoc --standalone --from gfm --to html5 --metadata title=leap --metadata pagetitle=leap \
  --include-in-header=<(cat <<'STYLE'
<style>
body { max-width: 46rem; margin: 2rem auto; padding: 0 1rem; font: 16px/1.55 system-ui, sans-serif; color: #1f2328; background: #fff; }
header#title-block-header { display: none; }
pre, code { font: 14px/1.45 ui-monospace, monospace; background: #f6f8fa; }
pre { padding: .8rem 1rem; overflow-x: auto; border-radius: 6px; }
code { padding: .1em .3em; border-radius: 4px; }
pre code { padding: 0; }
a { color: #0969da; }
@media (prefers-color-scheme: dark) {
  body { color: #e6edf3; background: #0d1117; }
  pre, code { background: #161b22; }
  a { color: #4493f8; }
}
</style>
STYLE
) "$root/README.md" -o "$root/index.html.tmp" && put index.html
