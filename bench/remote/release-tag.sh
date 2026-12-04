#!/usr/bin/env bash
# bench/remote/release-tag.sh TAG VM: release TAG of leap: release/build.sh on TAG's commit (a worktree of it, with this
# checkout's release/ beside its sources as .release/), run on the Boat VM VM (remote-run's REMOTE_VM) over the shared
# data's artifact toolchain set of TAG's LeapMeta, then release/cache.sh (its binary cache) on a pool xlarge, into
# ~/artifacts/leap-releases/TAG, then release/publish.sh into the release site's web root (~/sites/leap-release/current),
# then release/footprint.sh on a pool VM (the published release installed and a Mathlib project built from its cache)
# into the web root's footprint.json, whose sizes release/site.sh writes into the site's README.
# TAG is a commit with a clean nightly that passed the CI; trying the published release (dogfooding) informs the next one.
# Its entry in this checkout's release/CHANGELOG.md (a `## TAG` section: one short list of what changed for users) comes
# first: the release step writes it on main before the tag.
set -euo pipefail
tag=$1 vm=$2
repo=$(cd "$(dirname "$0")/../.." && pwd)
grep -qx "## $tag" "$repo/release/CHANGELOG.md" ||
  { echo "release-tag.sh: release/CHANGELOG.md has no entry for $tag: write it (what changed for users) on main first" >&2; exit 1; }
revision=$(git -C "$repo" rev-parse "$tag^{commit}")
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$revision")
source "$repo/bench/remote/lib.sh"
generation=$(shared_generation)
[ -s "$GENERATIONS/$generation/deps/leap/$key/format" ] ||
  { echo "release-tag.sh: shared data generation $generation has no toolchain set deps/leap/$key for $tag" >&2; exit 1; }
tree=$HOME/scratch/release-$tag
dist=$HOME/artifacts/leap-releases/$tag
[ ! -e "$dist" ] || { echo "release-tag.sh: $dist exists" >&2; exit 1; }
git -C "$repo" worktree add -q --detach "$tree" "$revision"
trap 'git -C "$repo" worktree remove --force "$tree"' EXIT
# This checkout's release scripts, untracked beside TAG's sources (TAG may have release/ of its own).
cp -r "$repo/release" "$tree/.release"
(cd "$tree" && REMOTE_VM=$vm "$repo/bench/remote/remote-run" bash .release/build.sh "$tag" . \
  "$HOME/code/leap-scratch/deps/leap/$key" "$tree/dist")
# The release's binary cache: its workspaces built on a pool xlarge (network, room and cores for Mathlib).
(cd "$tree" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$repo/bench/remote/remote-run" bash .release/cache.sh "$tree/dist")
[ "$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$tree/dist/metadata.json")" = "$revision" ]
mkdir -p "$(dirname "$dist")"
mv "$tree/dist" "$dist"
site=$HOME/sites/leap-release/current
bash "$repo/release/publish.sh" "$dist" "$site"
(cd "$repo" && env -u REMOTE_VM "$repo/bench/remote/remote-run" bash release/footprint.sh https://leap.mitscha-baude.at) \
  > "$dist/footprint.json"
python3 -c 'import json, sys; assert json.load(open(sys.argv[1]))["tag"] == sys.argv[2]' "$dist/footprint.json" "$tag"
cp "$dist/footprint.json" "$site/footprint.json.tmp" && chmod 644 "$site/footprint.json.tmp" &&
  mv "$site/footprint.json.tmp" "$site/footprint.json"
bash "$repo/release/site.sh" "$site"
