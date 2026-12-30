#!/usr/bin/env bash
# release/aarch64/site.sh RELEASE SITE: the release build RELEASE (release/build.sh's output) as a release site at SITE,
# laid out as install.sh reads it (SITE/release/tags.txt, SITE/download/TAG/), so that the binary cache's scripts
# (release/cache-package.sh, release/cache-dependency.sh) install it before it is published, with the kits for native
# executables beside it and the tag in its metadata.json, as release/publish.py puts them. SITE/bin/curl, first on the PATH of
# what uses the site, stands for GitHub's page of the release, from which leap takes a kit. Prints the TAG it has there,
# X.Y-999.0, which no release has and those scripts take for one newer than all; the checkout's release/tags.txt lists it
# too, for them.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
real_path() { python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"; }
sha256_check() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum -c --quiet "$1"
  else
    shasum -a 256 -c "$1" > /dev/null
  fi
}
sha256_sum() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum "$@"
  else
    shasum -a 256 "$@"
  fi
}
release=$(real_path "$1") site=$(real_path "$2")
(cd "$release" && sha256_check SHA256SUMS)
field() { python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$release/metadata.json" "$1"; }
revision=$(field revision) platform=$(field platform) lean=$(field toolchain | sed 's/^leanprover\/lean4:v//')
patches=()
while IFS= read -r p; do
  [ -n "$p" ] && patches+=("$p")
done < <(python3 -c 'import json, sys
m = json.load(open(sys.argv[1]))
ps = m.get("patches") or [m["toolchain"].removeprefix("leanprover/lean4:v")]
print("\n".join(ps))' "$release/metadata.json")
tag=${lean%.*}-999.0
from=leap-${revision:0:10}-$platform name=leap-$tag-$platform
mkdir -p "$site/release" "$site/download/$tag"
work=$(mktemp -d "$site/.work.XXXXXXXX")
tar -C "$work" -xzf "$release/$from.tar.gz"
mv "$work/$from" "$work/$name"
python3 - "$work/$name/metadata.json" "$tag" <<'PY'
import json, sys
from pathlib import Path
metadata = Path(sys.argv[1])
metadata.write_text(json.dumps({"tag": sys.argv[2], **json.loads(metadata.read_text())}, indent=1) + "\n")
PY
if [ "$(uname -s)" = Linux ]; then
  tar -C "$work" -I 'gzip -1' -cf "$site/download/$tag/$name.tar.gz" "$name"
else
  COPYFILE_DISABLE=1 tar -C "$work" --options gzip:compression-level=1 -czf "$site/download/$tag/$name.tar.gz" "$name"
fi
rm -rf "$work"
cp "$release/$from.debug" "$site/download/$tag/$name.debug"
(cd "$site/download/$tag" && sha256_sum "$name.tar.gz" "$name.debug" > SHA256SUMS)
: > "$site/release/tags.txt"
for patch in "${patches[@]}"; do
  cp "$release/leap-kit-${revision:0:10}-$patch-$platform.tar.zst" "$site/download/$tag/leap-kit-$tag-$patch-$platform.tar.zst"
  echo "$tag $patch" >> "$site/release/tags.txt"
  echo "$tag $patch" >> "$here/../tags.txt"
done
mkdir "$site/bin"
cat > "$site/bin/curl" <<'CURL'
#!/usr/bin/env bash
page=https://github.com/zksecurity/leap/releases/download/
url=${!#}
[[ $url = "$page"* ]] || exec /usr/bin/curl "$@"
if [ "$#" -ge 3 ]; then
  opt=$(( $# - 2 ))
  dst=$(( $# - 1 ))
  [ "${!opt}" = --output ] && exec cp "$(dirname "$0")/../download/${url#"$page"}" "${!dst}"
fi
echo "curl: not a download of leap's kit: $*" >&2
exit 2
CURL
chmod +x "$site/bin/curl"
echo "$tag"
