#!/usr/bin/env bash
# The digest of the kernel image: the Lean files translate.sh generates and the monotonicity prelude their recursive
# definitions are proved with.
# Usage: generated-digest.sh [kernel-dir]
set -euo pipefail
dir=${1:-"$(dirname "$0")/../refinement/generated/Kernel"}
cd "$dir"
sha256sum Types.lean Funs.lean Monotonicity.lean | sha256sum | cut -d' ' -f1
