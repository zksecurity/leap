#!/usr/bin/env bash
# The digest of the inputs of the translation: the kernel's sources and manifests, and translate.sh.
set -euo pipefail
kernel=$(cd "$(dirname "$0")/../.." && pwd)
cd "$kernel"
{ find src -name '*.rs'; echo Cargo.toml; echo Cargo.lock; echo verification/aeneas/translate.sh; echo verification/aeneas/normalize-image.py; } \
  | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1
