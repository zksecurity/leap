#!/usr/bin/env bash
# Check that the committed translation (lean/Kernel/Types.lean, Funs.lean) is the one translate.sh generated from the
# current sources: the digests of the sources and of the generated files must be the ones translate.sh recorded in
# lean/Kernel/Generated.stamp. Regenerating with translate.sh and finding no difference (`git diff --exit-code
# lean/Kernel`) checks the translation itself.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/check-heartbeats.py"
recorded=$(sed -n 's/^sources //p' "$here/lean/Kernel/Generated.stamp")
current=$("$here/sources-digest.sh")
if [ "$recorded" != "$current" ]; then
  echo "check.sh: the kernel sources changed since the translation; run translate.sh" >&2
  exit 1
fi
recorded=$(sed -n 's/^generated //p' "$here/lean/Kernel/Generated.stamp")
current=$("$here/generated-digest.sh")
if [ "$recorded" != "$current" ]; then
  echo "check.sh: lean/Kernel/Types.lean or Funs.lean differ from what translate.sh generated; run translate.sh" >&2
  exit 1
fi
