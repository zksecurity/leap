# Sourced in leap/ by every build that makes the PGO profile or uses it: they give leap's crates the same identities.
export RUSTC_WRAPPER=$PWD/pgo/rustc

# Run in leap/. Cargo includes the absolute path of an out-of-tree dependency in
# its crate identities, of which release/build.sh requires that they are the
# training's (training.txt). Keep the kernel's path relative so that they are the
# same in the training checkout and in a release checkout.
pgo_kernel() {
  mkdir -p target
  [[ ! -e target/kernel || -L target/kernel ]] || { echo "unexpected kernel source at target/kernel" >&2; return 1; }
  # Absolute, as target itself may be a link to a directory elsewhere.
  ln -sfnT "$(realpath ../kernel)" target/kernel || return 1
  cargo_args+=(--config 'paths=["target/kernel"]')
}

pgo_host() {
  local host
  host=$(rustc -vV | sed -n 's/^host: //p')
  [[ $host = x86_64-unknown-linux-gnu && ${CARGO_BUILD_TARGET:-$host} = "$host" ]] ||
    { echo "PGO requires native x86_64-unknown-linux-gnu, found ${CARGO_BUILD_TARGET:-$host}" >&2; return 1; }
  printf '%s\n' "$host"
}

# A retained Cargo target directory must see a new flag when the profile changes.
# Cargo starts rustc in each dependency's own directory, so the path must be absolute.
pgo_profile() (
  set -euo pipefail
  local sha compiler revision host target profile tmp
  { read -r sha; read -r compiler; read -r revision; read -r host; } <pgo/training.txt
  [[ $sha =~ ^[0-9a-f]{64}$ && $revision =~ ^[0-9a-f]{40}$ ]] || { echo "invalid training record" >&2; exit 1; }
  [[ $(pgo_host) = "$host" && $(rustc -V) = "$compiler" ]] ||
    { echo "profile trained by $compiler for $host. Run bench/pgo.sh to retrain." >&2; exit 1; }
  target=$(realpath -m "$1")
  mkdir -p "$target"
  profile=$target/$sha.profdata
  tmp=$(mktemp "$target/.profdata.XXXXXXXX")
  trap 'rm -f -- "$tmp"' EXIT
  zstd -qd -c pgo/leap.profdata.zst >"$tmp" || exit 1
  echo "$sha  $tmp" | sha256sum --check --status || { echo "profile digest mismatch" >&2; exit 1; }
  if ! cmp -s "$tmp" "$profile"; then mv -fT "$tmp" "$profile"; fi
  printf '%s\n' "$profile"
)
