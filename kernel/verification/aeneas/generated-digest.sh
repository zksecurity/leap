#!/usr/bin/env bash
# The digest of the generated Lean files produced by translate.sh.
# Usage: generated-digest.sh [kernel-dir]
set -euo pipefail
dir=${1:-"$(dirname "$0")/../refinement/generated/Kernel"}
cd "$dir"
sha256sum Types.lean Funs.lean | sha256sum | cut -d' ' -f1
