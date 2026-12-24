#!/usr/bin/env bash
# release/index.sh DIR TAG LEAN...: add the release TAG, for Lean version(s) LEAN..., to the lists of releases in DIR:
# tags.txt (each published tag and its Lean version, one line per patch, in version order, the newest last) and
# versions.txt, written from it (each Lean version, its newest tag and its status: `active` for the newest patch this
# checkout builds, from leap/lean-meta/lean-patches.tsv or lean-toolchain, `maintenance` for the others). The active
# version's newest tag is the latest release.
set -euo pipefail
dir=$1 tag=$2
shift 2
[ "$#" -ge 1 ] || { echo "usage: release/index.sh DIR TAG LEAN..." >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
put() { chmod 644 "$dir/$1.tmp" && mv "$dir/$1.tmp" "$dir/$1"; }
# Tags before the `<Lean version>-<leap version>` scheme (v0.1.x) sort first.
{ [ ! -e "$dir/tags.txt" ] || cat "$dir/tags.txt"; for lean in "$@"; do echo "$tag $lean"; done; } |
  sort -u | awk '{print ($1 ~ /^v/ ? 0 : 1), $0}' | sort -V | cut -d' ' -f2- > "$dir/tags.txt.tmp"
# A tag may list multiple patches of one X.Y line (e.g. 4.37.0 and 4.37.1), never two different X.Y lines.
bad=$(awk '{split($2, v, "."); key = v[1] "." v[2]; if ($1 in seen && seen[$1] != key) print $1; seen[$1] = key}' "$dir/tags.txt.tmp")
[ -z "$bad" ] || { echo "release/index.sh: $bad is listed with another Lean minor line" >&2; exit 1; }
if [ -f "$here/../leap/lean-meta/lean-patches.tsv" ]; then
  active=$(awk '!/^[[:space:]]*(#|$)/ {v = $1} END {print v}' "$here/../leap/lean-meta/lean-patches.tsv")
else
  active=$(sed -n 's/^leanprover\/lean4:v//p' "$here/../leap/lean-meta/lean-toolchain")
fi
grep -q " $active\$" "$dir/tags.txt.tmp" ||
  { echo "release/index.sh: Lean $active, the version this checkout builds, has no release: publish one first" >&2; exit 1; }
put tags.txt
awk '{newest[$2] = $1} END {for (v in newest) print v, newest[v]}' "$dir/tags.txt" | sort -V |
  awk -v active="$active" '{print $1, $2, ($1 == active ? "active" : "maintenance")}' > "$dir/versions.txt.tmp"
put versions.txt
